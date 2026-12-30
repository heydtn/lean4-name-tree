import Lean
import Lean.Server.References
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# `NameTreeRename` — Semantic, Comment-Preserving Lean 4 Reference & Rename Engine

Performs exact UTF-8 byte-range identifier inspection (`refs`) and renaming (`rename`, `--batch`)
backed by Lean 4's compiler:
1. **Global declarations** (structures, classes, inductives, constructors, fields, abbrevs, defs,
   theorems, instances): auto-discovers all workspace `.ilean` semantic reference maps
   (`Lean.Server.Ilean.load`) with `.lean` vs `.ilean` mtime staleness detection, `--exclude`
   filtering, collision checking, and CST `namespace`/`end`/`open` header edits.
2. **Local parameters & variables**: invokes Lean's elaborator (`Elab.IO.processCommands` +
   `Server.findModuleRefs (localVars := true)`) on the single owning file to obtain exact
   `FVarId`-grouped definition + usage spans, supporting `@<line>` disambiguation for shadowed
   binders and rejecting variable-capture collisions.
3. **Byte-exact all-or-nothing splicing**: validates zero overlapping byte edits across every
   target file before writing a single byte, preserving all `--`, `/- ... -/`, and `/-- ... -/`
   comments, whitespace, and formatting 100% verbatim.
-/

open Lean

namespace NameTree

/-- A single byte-range replacement `[startByte, endByte) ↦ replacement` in a UTF-8 source file. -/
structure ByteEdit where
  startByte : Nat
  endByte : Nat
  replacement : String
  deriving DecidableEq, Repr

/-- Container of `ByteEdit`s targeting a single `.lean` file. -/
structure FileRenamePlan where
  filePath : String
  edits : Array ByteEdit
  deriving Repr

/-- Summary of a completed or dry-run rename operation. -/
structure RenameReport where
  filesTouched : Nat
  editsApplied : Nat
  deriving Repr

/-- Loaded `.ilean` paired with its resolved workspace `.lean` source path and staleness flag. -/
structure LoadedModuleIlean where
  sourcePath : String
  ileanPath : String
  isStale : Bool
  ilean : Server.Ilean

/-- Workspace `.ilean` snapshot with any stale source files whose mtime exceeds their `.ilean`. -/
structure WorkspaceIleans where
  modules : Array LoadedModuleIlean
  staleFiles : Array String

/-- A single semantic reference site for `name-tree refs`. -/
structure ReferenceSite where
  filePath : String
  line : Nat
  column : Nat
  isDefinition : Bool
  text : String
  deriving Repr

/-- Return `true` iff `candidate` is a valid non-keyword single-component Lean identifier. -/
def isValidLeanIdentifier (candidate : String) : Bool :=
  match candidate.toList with
  | [] => false
  | first :: rest =>
    let isIdentChar (ch : Char) : Bool :=
      let code := ch.val
      ch.isAlphanum || ch == '_' || ch == '\'' || ch == '?' || ch == '!' ||
        (0x0370 ≤ code && code ≤ 0x03FF) || (0x2070 ≤ code && code ≤ 0x209F) ||
        (0x00B2 ≤ code && code ≤ 0x00B9)
    let reserved :=
      candidate == "_" || candidate == "def" || candidate == "theorem" || candidate == "structure" ||
      candidate == "class" || candidate == "inductive" || candidate == "abbrev" ||
      candidate == "instance" || candidate == "namespace" || candidate == "end" ||
      candidate == "where" || candidate == "with" || candidate == "match" || candidate == "let" ||
      candidate == "fun" || candidate == "if" || candidate == "then" || candidate == "else" ||
      candidate == "by" || candidate == "do" || candidate == "return" || candidate == "import" ||
      candidate == "module" || candidate == "public" || candidate == "private"
    !reserved && (first.isAlpha || first == '_' || (0x0370 ≤ first.val && first.val ≤ 0x03FF)) &&
      rest.all isIdentChar

theorem isValidLeanIdentifier_empty_false : isValidLeanIdentifier "" = false := by
  rfl

/-- Replace the final `.`-separated component of `slice` if it equals `oldShort`, preserving any
    leading qualification prefix (`Ardent.Foo.old` → `Ardent.Foo.new`, `old` → `new`). -/
def replaceLastIdentifierComponent (slice oldShort newShort : String) : Option String :=
  match (slice.splitOn ".").reverse with
  | [] => none
  | last :: revPrefix =>
    if last == oldShort then
      some (String.intercalate "." (revPrefix.reverse ++ [newShort]))
    else
      none

/-- Replace an exact `.`-separated component equal to `oldShort` anywhere inside `slice`. -/
def replaceDottedComponent (slice oldShort newShort : String) : Option String :=
  let parts := slice.splitOn "."
  if parts.contains oldShort then
    some (String.intercalate "." (parts.map fun part => if part == oldShort then newShort else part))
  else
    none

theorem replaceDottedComponent_none_of_not_contains (slice oldShort newShort : String)
    (hNotMember : (slice.splitOn ".").contains oldShort = false) :
    replaceDottedComponent slice oldShort newShort = none := by
  unfold replaceDottedComponent
  simp only [hNotMember, Bool.false_eq_true, ↓reduceIte]

/-- Check whether two sorted-ascending `ByteEdit`s overlap (`left.endByte > right.startByte`). -/
def hasOverlappingEdits : List ByteEdit → Bool
  | [] | [_] => false
  | first :: second :: rest =>
    first.endByte > second.startByte || hasOverlappingEdits (second :: rest)

theorem hasOverlappingEdits_cons_cons_iff (first second : ByteEdit) (rest : List ByteEdit) :
    hasOverlappingEdits (first :: second :: rest) = false ↔
      first.endByte ≤ second.startByte ∧ hasOverlappingEdits (second :: rest) = false := by
  simp [hasOverlappingEdits, Bool.or_eq_false_iff, Nat.not_lt]

/-- Deduplicate identical `(startByte, endByte, replacement)` edits and sort ascending. -/
def normalizeByteEdits (edits : Array ByteEdit) : List ByteEdit :=
  let sorted := edits.toList.mergeSort fun left right =>
    if left.startByte != right.startByte then left.startByte < right.startByte
    else left.endByte ≤ right.endByte
  let rec dedup : List ByteEdit → List ByteEdit
    | [] => []
    | [single] => [single]
    | first :: second :: rest =>
      if first == second then dedup (first :: rest)
      else first :: dedup (second :: rest)
  dedup sorted

/-- Merge multiple `FileRenamePlan`s targeting the same file into one plan per file. -/
def mergeFileRenamePlans (plans : Array FileRenamePlan) : Array FileRenamePlan :=
  let grouped := plans.foldl (init := ({} : Std.HashMap String (Array ByteEdit))) fun acc plan =>
    let existing := acc.getD plan.filePath #[]
    acc.insert plan.filePath (existing ++ plan.edits)
  let sortedPaths := (grouped.toList.map Prod.fst).mergeSort (· ≤ ·)
  sortedPaths.foldl (init := #[]) fun acc path =>
    match grouped.get? path with
    | some edits => acc.push { filePath := path, edits }
    | none => acc

/-- Apply non-overlapping `edits` (sorted ascending) to `source` right-to-left using exact UTF-8
    byte offsets, preserving all surrounding text, whitespace, and comments verbatim. -/
def applyByteEdits (source : String) (sortedAscending : List ByteEdit) : String :=
  sortedAscending.reverse.foldl (init := source) fun current edit =>
    if edit.startByte ≤ edit.endByte && edit.endByte ≤ current.utf8ByteSize then
      let before := String.Pos.Raw.extract current ⟨0⟩ ⟨edit.startByte⟩
      let after := String.Pos.Raw.extract current ⟨edit.endByte⟩ ⟨current.utf8ByteSize⟩
      before ++ edit.replacement ++ after
    else
      current

theorem applyByteEdits_empty (source : String) : applyByteEdits source [] = source := by
  rfl

/-- Convert an `Lsp.RefInfo.Location` to a UTF-8 `(startByte, endByte)` pair via `fileMap`. -/
def locationToByteRange (fileMap : FileMap) (location : Lsp.RefInfo.Location) : Nat × Nat :=
  let startPos := fileMap.lspPosToUtf8Pos ⟨location.startPosLine, location.startPosCharacter⟩
  let endPos := fileMap.lspPosToUtf8Pos ⟨location.endPosLine, location.endPosCharacter⟩
  (startPos.byteIdx, endPos.byteIdx)

/-- Return `true` iff `path` is excluded by any prefix in `excludes`. -/
def isExcludedPath (excludes : List String) (path : String) : Bool :=
  excludes.any fun rawPrefix =>
    let cleaned :=
      if rawPrefix.length > 1 && rawPrefix.endsWith "/" then
        String.ofList (rawPrefix.toList.take (rawPrefix.length - 1))
      else rawPrefix
    path == cleaned || path.startsWith (cleaned ++ "/")

/-- Dynamically discover Lean search paths from `LEAN_PATH`, `.lake/build/lib/lean`, and
    all `.lake/packages/*/.lake/build/lib/lean` directories in the current workspace. -/
def discoverLeanSearchPaths : IO (List System.FilePath) := do
  let mut paths : List System.FilePath := []
  if let some envPath ← IO.getEnv "LEAN_PATH" then
    for part in envPath.splitOn ":" do
      if !part.isEmpty then paths := paths ++ [⟨part⟩]
  let localBuild : System.FilePath := ".lake/build/lib/lean"
  if ← localBuild.pathExists then paths := paths ++ [localBuild]
  let pkgRoot : System.FilePath := ".lake/packages"
  if ← pkgRoot.isDir then
    let entries ← pkgRoot.readDir
    for entry in entries do
      let pkgLib := entry.path / ".lake" / "build" / "lib" / "lean"
      if ← pkgLib.pathExists then paths := paths ++ [pkgLib]
  return paths

/-- Discover candidate workspace `srcDir` prefixes (`""` plus non-hidden 1- and 2-level subdirs). -/
def discoverWorkspaceSourcePrefixes : IO (List String) := do
  let mut prefixes : List String := [""]
  let cwd : System.FilePath := "."
  let entries ← cwd.readDir
  for entry in entries do
    let name := entry.fileName
    if !name.startsWith "." && name != "build" && name != "result" then
      if ← entry.path.isDir then
        prefixes := prefixes ++ [s!"{name}/"]
        let subEntries ← entry.path.readDir
        for sub in subEntries do
          if !sub.fileName.startsWith "." then
            if ← sub.path.isDir then
              prefixes := prefixes ++ [s!"{name}/{sub.fileName}/"]
  return prefixes

/-- Resolve a Lean module `Name` to its workspace `.lean` file path across discovered `srcDir`s. -/
def resolveModuleSourcePath (prefixes excludes : List String) (moduleName : Name) : IO (Option String) := do
  let parts := moduleName.components.map Name.toString
  let relPath := String.intercalate "/" parts ++ ".lean"
  for prefixDir in prefixes do
    let candidate := prefixDir ++ relPath
    if !isExcludedPath excludes candidate then
      let filePath : System.FilePath := candidate
      if ← filePath.pathExists then
        return some candidate
  return none

/-- Recursively discover all `.ilean` files under `rootDir`. -/
def discoverIleanFiles (rootDir : System.FilePath) (fuel : Nat := 32) : IO (List System.FilePath) := do
  match fuel with
  | 0 => return []
  | remaining + 1 =>
    if ← rootDir.isDir then
      let entries ← rootDir.readDir
      let subLists ← entries.toList.mapM fun entry => discoverIleanFiles entry.path remaining
      return subLists.flatten
    else
      return if rootDir.toString.endsWith ".ilean" then [rootDir] else []

/-- Return `true` iff `sourcePath`'s modification time is strictly newer than `ileanPath`'s. -/
def isIleanStale (sourcePath ileanPath : System.FilePath) : IO Bool := do
  try
    let srcMeta ← sourcePath.metadata
    let ileanMeta ← ileanPath.metadata
    return srcMeta.modified > ileanMeta.modified
  catch _ =>
    return false

/-- Load all workspace `.ilean` files under `.lake/build/lib/lean`, reporting any stale files. -/
def loadWorkspaceIleans (excludes : List String) : IO WorkspaceIleans := do
  let ileanDir : System.FilePath := ".lake/build/lib/lean"
  if !(← ileanDir.pathExists) then
    return { modules := #[], staleFiles := #[] }
  let prefixes ← discoverWorkspaceSourcePrefixes
  let ileanPaths ← discoverIleanFiles ileanDir
  let mut loaded : Array LoadedModuleIlean := #[]
  let mut stale : Array String := #[]
  for ileanPath in ileanPaths do
    try
      let ilean ← Server.Ilean.load ileanPath
      if let some sourcePath ← resolveModuleSourcePath prefixes excludes ilean.module then
        let isStale ← isIleanStale sourcePath ileanPath
        if isStale then stale := stale.push sourcePath
        loaded := loaded.push { sourcePath, ileanPath := ileanPath.toString, isStale, ilean }
    catch _ =>
      pure ()
  return { modules := loaded, staleFiles := stale }

/-- Check if an `.ilean` constant name matches `targetConst` (accounting for `_private.<Mod>.0.` keys). -/
def matchesIleanConstName (constName targetModule targetConst : String) : Bool :=
  constName == targetConst ||
    constName == s!"_private.{targetModule}.0.{targetConst}"

/-- Check if an `.ilean` constant name is a child of `targetConst` (`<targetConst>.<child>`). -/
def isChildOfIleanConstName (constName targetModule targetConst : String) : Bool :=
  constName.startsWith (targetConst ++ ".") ||
    constName.startsWith s!"_private.{targetModule}.0.{targetConst}."

/-- Collect byte edits from `locations` in `source` by replacing the matching identifier component. -/
def collectEditsFromLocations (source : String) (fileMap : FileMap)
    (locations : Array Lsp.RefInfo.Location) (oldShort newShort : String)
    (replaceAnyComponent : Bool) : Array ByteEdit :=
  locations.foldl (init := #[]) fun edits location =>
    let (startByte, endByte) := locationToByteRange fileMap location
    if startByte < endByte && endByte ≤ source.utf8ByteSize then
      let slice := String.Pos.Raw.extract source ⟨startByte⟩ ⟨endByte⟩
      let replaced? :=
        if replaceAnyComponent then replaceDottedComponent slice oldShort newShort
        else replaceLastIdentifierComponent slice oldShort newShort
      match replaced? with
      | some replacement =>
        if replacement != slice then edits.push { startByte, endByte, replacement }
        else edits
      | none => edits
    else edits

/-- Return `true` iff namespace/export identifier `slice` refers to `targetConst` (e.g., `EqRel`,
    `Ardent.EqRel`, or a suffix of `targetConst`), preventing false matches on unrelated namespaces
    like `ArdentProofs.Core.EqRel` when renaming `Ardent.EqRel`. -/
def matchesNamespaceTarget (slice targetConst oldShort : String) : Bool :=
  slice == oldShort || slice == targetConst || targetConst.endsWith ("." ++ slice)

/-- Collect `namespace`/`end`/`open`/`export` header edits matching `targetConst` in `source` via `Lean.Parser`. -/
def collectNamespaceCommandEdits (environment : Environment) (source filePath targetConst : String)
    (oldShort newShort : String) : IO (Array ByteEdit) := do
  let inputCtx := Parser.mkInputContext source filePath
  let (_, parserState, _) ← Parser.parseHeader inputCtx
  let pmctx : Parser.ParserModuleContext := { env := environment, options := {} }
  let rec walkSyntax : Syntax → Array ByteEdit → Array ByteEdit
    | .ident (.original _ startPos _ endPos) _ _ _, acc =>
      let slice := String.Pos.Raw.extract source startPos endPos
      if matchesNamespaceTarget slice targetConst oldShort then
        match replaceLastIdentifierComponent slice oldShort newShort with
        | some replacement =>
          if replacement != slice then
            acc.push { startByte := startPos.byteIdx, endByte := endPos.byteIdx, replacement }
          else acc
        | none => acc
      else acc
    | .node _ _ args, acc => args.foldl (fun current child => walkSyntax child current) acc
    | _, acc => acc
  let rec scanCommands (fuel : Nat) (state : Parser.ModuleParserState) (acc : Array ByteEdit) : Array ByteEdit :=
    match fuel with
    | 0 => acc
    | remaining + 1 =>
      let (stx, nextState, _) := Parser.parseCommand inputCtx pmctx state {}
      if Parser.isTerminalCommand stx then acc
      else
        let kind := stx.getKind
        let isNsCmd :=
          kind == ``Parser.Command.namespace || kind == ``Parser.Command.end ||
          kind == ``Parser.Command.open || kind == ``Parser.Command.export
        let nextAcc := if isNsCmd then walkSyntax stx acc else acc
        if nextState.pos == state.pos then nextAcc
        else scanCommands remaining nextState nextAcc
  return scanCommands (source.length + 1) parserState #[]

/-- Collect qualified identifier edits inside Lean syntax quotations `` `(...) `` and double-backtick
    name quotations ``` ``... ``` matching `targetConst` or `targetConst.<child>`. -/
def collectSyntaxQuotationEdits (environment : Environment) (source filePath targetConst : String)
    (oldShort newShort : String) : IO (Array ByteEdit) := do
  if !source.contains '`' || (source.splitOn targetConst).length ≤ 1 then
    return #[]
  let inputCtx := Parser.mkInputContext source filePath
  let (_, parserState, _) ← Parser.parseHeader inputCtx
  let pmctx : Parser.ParserModuleContext := { env := environment, options := {} }
  let rec walkQuoted (inQuot : Bool) : Syntax → Array ByteEdit → Array ByteEdit
    | .ident (.original _ startPos _ endPos) _ _ _, acc =>
      if !inQuot then acc
      else
        let slice := String.Pos.Raw.extract source startPos endPos
        let isExact := slice == targetConst
        let isChild := slice.startsWith (targetConst ++ ".")
        if isExact || isChild then
          let replaced? :=
            if isExact then replaceLastIdentifierComponent slice oldShort newShort
            else replaceDottedComponent slice oldShort newShort
          match replaced? with
          | some replacement =>
            if replacement != slice then
              acc.push { startByte := startPos.byteIdx, endByte := endPos.byteIdx, replacement }
            else acc
          | none => acc
        else acc
    | .node _ kind args, acc =>
      let kindStr := kind.toString
      let nowInQuot :=
        inQuot || kindStr.endsWith ".quot" || kindStr == "Lean.Parser.Term.doubleQuotedName"
      args.foldl (fun current child => walkQuoted nowInQuot child current) acc
    | _, acc => acc
  let rec scanCommands (fuel : Nat) (state : Parser.ModuleParserState) (acc : Array ByteEdit) : Array ByteEdit :=
    match fuel with
    | 0 => acc
    | remaining + 1 =>
      let (stx, nextState, _) := Parser.parseCommand inputCtx pmctx state {}
      if Parser.isTerminalCommand stx then acc
      else
        let nextAcc := walkQuoted false stx acc
        if nextState.pos == state.pos then nextAcc
        else scanCommands remaining nextState nextAcc
  return scanCommands (source.length + 1) parserState #[]

/-- Collect all semantic `ReferenceSite`s for global constant `targetModule`/`targetConst`. -/
def collectGlobalReferenceSites (ileans : Array LoadedModuleIlean)
    (targetModule targetConst : String) : IO (Array ReferenceSite) := do
  let mut sites : Array ReferenceSite := #[]
  for entry in ileans do
    let mut defLocs : Array Lsp.RefInfo.Location := #[]
    let mut useLocs : Array Lsp.RefInfo.Location := #[]
    for (ident, refInfo) in entry.ilean.references do
      match ident with
      | .const modName constName =>
        if modName == targetModule && matchesIleanConstName constName targetModule targetConst then
          if let some defLoc := refInfo.definition? then defLocs := defLocs.push defLoc
          useLocs := useLocs ++ refInfo.usages
      | .fvar _ _ => pure ()
    if !defLocs.isEmpty || !useLocs.isEmpty then
      let source ← IO.FS.readFile entry.sourcePath
      let fileMap := FileMap.ofString source
      for loc in defLocs do
        let (s, e) := locationToByteRange fileMap loc
        let text := if s < e && e ≤ source.utf8ByteSize then String.Pos.Raw.extract source ⟨s⟩ ⟨e⟩ else ""
        sites := sites.push { filePath := entry.sourcePath, line := loc.startPosLine + 1, column := loc.startPosCharacter, isDefinition := true, text }
      for loc in useLocs do
        let (s, e) := locationToByteRange fileMap loc
        let text := if s < e && e ≤ source.utf8ByteSize then String.Pos.Raw.extract source ⟨s⟩ ⟨e⟩ else ""
        sites := sites.push { filePath := entry.sourcePath, line := loc.startPosLine + 1, column := loc.startPosCharacter, isDefinition := false, text }
  return sites

/-- Compute the renamed full constant name by replacing the final dot-separated component of `targetConst`. -/
def renamedFullConstName (targetConst newShort : String) : String :=
  match (targetConst.splitOn ".").reverse with
  | [] => newShort
  | _ :: revPrefix => String.intercalate "." (revPrefix.reverse ++ [newShort])

/-- Check if renaming `targetConst` to `newShort` collides with an existing declaration in `targetModule`
    or any other workspace module (ignoring constants vacated in the same atomic batch). -/
def findGlobalNameCollision? (ileans : Array LoadedModuleIlean)
    (targetModule targetConst newShort : String)
    (vacatedGlobals : Std.HashSet String := {}) : Option String :=
  let newFull := renamedFullConstName targetConst newShort
  if newFull == targetConst then none
  else
    ileans.foldl (init := none) fun found entry =>
      match found with
      | some msg => some msg
      | none =>
        let entryMod := entry.ilean.module.toString
        entry.ilean.references.foldl (init := none) fun innerFound ident refInfo =>
          match innerFound with
          | some msg => some msg
          | none =>
            match ident with
            | .const modName constName =>
              if modName == entryMod && refInfo.definition?.isSome then
                let collidesSameMod :=
                  entryMod == targetModule &&
                    matchesIleanConstName constName targetModule newFull &&
                    !vacatedGlobals.contains s!"{entryMod}:{newFull}"
                let collidesOtherMod :=
                  entryMod != targetModule &&
                    constName == newFull &&
                    !vacatedGlobals.contains s!"{entryMod}:{newFull}"
                if collidesSameMod then
                  some s!"Collision: `{newFull}` already exists in module `{targetModule}`."
                else if collidesOtherMod then
                  some s!"Collision: `{newFull}` already exists in workspace module `{entryMod}`."
                else none
              else none
            | .fvar _ _ => none

/-- Collect all cross-file `FileRenamePlan`s for renaming global constant `targetModule`/`targetConst`. -/
def collectGlobalRenamePlans (environment : Environment) (ileans : Array LoadedModuleIlean)
    (targetModule targetConst oldShort newShort : String) : IO (Array FileRenamePlan) := do
  let mut plans : Array FileRenamePlan := #[]
  for entry in ileans do
    let mut directLocs : Array Lsp.RefInfo.Location := #[]
    let mut childLocs : Array Lsp.RefInfo.Location := #[]
    for (ident, refInfo) in entry.ilean.references do
      match ident with
      | .const modName constName =>
        if modName == targetModule && matchesIleanConstName constName targetModule targetConst then
          if let some defLoc := refInfo.definition? then directLocs := directLocs.push defLoc
          directLocs := directLocs ++ refInfo.usages
        else if isChildOfIleanConstName constName modName targetConst then
          if let some defLoc := refInfo.definition? then childLocs := childLocs.push defLoc
          childLocs := childLocs ++ refInfo.usages
      | .fvar _ _ => pure ()
    let source ← IO.FS.readFile entry.sourcePath
    let hasQuotCandidate := source.contains '`' && (source.splitOn targetConst).length > 1
    if !directLocs.isEmpty || !childLocs.isEmpty || hasQuotCandidate then
      let fileMap := FileMap.ofString source
      let directEdits := collectEditsFromLocations source fileMap directLocs oldShort newShort false
      let childEdits := collectEditsFromLocations source fileMap childLocs oldShort newShort true
      let nsEdits ←
        if childLocs.isEmpty && directLocs.isEmpty then pure #[]
        else collectNamespaceCommandEdits environment source entry.sourcePath targetConst oldShort newShort
      let quotEdits ←
        if !hasQuotCandidate then pure #[]
        else collectSyntaxQuotationEdits environment source entry.sourcePath targetConst oldShort newShort
      let allEdits := directEdits ++ childEdits ++ nsEdits ++ quotEdits
      if !allEdits.isEmpty then
        plans := plans.push { filePath := entry.sourcePath, edits := allEdits }
  return plans

/-- One `FVarId`-grouped local binder with its definition span and all semantic usage spans. -/
structure LocalFVarGroup where
  name : String
  defLine : Nat
  defStart : Nat
  defEnd : Nat
  usages : Array (Nat × Nat)

/-- Parse TSV lines emitted by `queryLocalFVarsViaLean` into `Array LocalFVarGroup`. -/
def parseLocalFVarOutput (output : String) : Array LocalFVarGroup :=
  (output.splitOn "\n").foldl (init := #[]) fun groups rawLine =>
    match rawLine.splitOn "\t" with
    | ["DEF", name, lineStr, startStr, endStr] =>
      match lineStr.toNat?, startStr.toNat?, endStr.toNat? with
      | some defLine, some defStart, some defEnd =>
        groups.push { name, defLine, defStart, defEnd, usages := #[] }
      | _, _, _ => groups
    | ["USE", startStr, endStr] =>
      match startStr.toNat?, endStr.toNat? with
      | some uStart, some uEnd =>
        if h : groups.size > 0 then
          let lastIdx := groups.size - 1
          let last := groups[lastIdx]'(by omega)
          groups.set lastIdx { last with usages := last.usages.push (uStart, uEnd) } (by omega)
        else groups
      | _, _ => groups
    | _ => groups

/-- Query Lean's elaborator (in a zero-`unsafe` subprocess with full notation/macro initializers)
    for all `FVarId`-grouped local binders inside `[declStartLine..declEndLine]` of `filePath`. -/
def queryLocalFVarsViaLean (filePath : String) (moduleName : Name)
    (declStartLine declEndLine : Nat) : IO (Except String (Array LocalFVarGroup)) := do
  let searchPaths ← discoverLeanSearchPaths
  let searchListLiteral :=
    "[" ++ String.intercalate ", " (searchPaths.map fun p => s!"⟨\"{p}\"⟩") ++ "]"
  let script :=
    "import Lean.Elab.Frontend\nimport Lean.Server.References\nopen Lean\n" ++
    "unsafe def mainCheck : IO Unit := do\n" ++
    "  Lean.enableInitializersExecution\n" ++
    "  let cur ← Lean.searchPathRef.get\n" ++
    s!"  Lean.searchPathRef.set ({searchListLiteral} ++ cur)\n" ++
    s!"  let source ← IO.FS.readFile \"{filePath}\"\n" ++
    "  let fileMap := FileMap.ofString source\n" ++
    s!"  let inputCtx := Parser.mkInputContext source \"{filePath}\"\n" ++
    "  let opts := ({} : Options).setBool `Elab.async false\n" ++
    "  let (header, parserState, messages) ← Parser.parseHeader inputCtx\n" ++
    "  let (env, messages) ← Elab.processHeader header opts messages inputCtx\n" ++
    s!"  let env := env.setMainModule `{moduleName}\n" ++
    "  let cmdState := { Elab.Command.mkState env messages opts with infoState := { enabled := true } }\n" ++
    "  let st ← Elab.IO.processCommands inputCtx parserState cmdState\n" ++
    "  let refs := Server.findModuleRefs fileMap st.commandState.infoState.trees.toArray (localVars := true)\n" ++
    "  for (ident, info) in refs do\n" ++
    "    match ident with\n" ++
    "    | .fvar _ _ =>\n" ++
    "      if let some d := info.definition then\n" ++
    "        let dLine := d.range.start.line + 1\n" ++
    s!"        if {declStartLine} ≤ dLine && dLine ≤ {declEndLine} then\n" ++
    "          let ds := (fileMap.lspPosToUtf8Pos d.range.start).byteIdx\n" ++
    "          let de := (fileMap.lspPosToUtf8Pos d.range.end).byteIdx\n" ++
    "          if ds < de && de ≤ source.utf8ByteSize then\n" ++
    "            let name := String.Pos.Raw.extract source ⟨ds⟩ ⟨de⟩\n" ++
    "            IO.println s!\"DEF\\t{name}\\t{dLine}\\t{ds}\\t{de}\"\n" ++
    "            for u in info.usages do\n" ++
    "              let us := (fileMap.lspPosToUtf8Pos u.range.start).byteIdx\n" ++
    "              let ue := (fileMap.lspPosToUtf8Pos u.range.end).byteIdx\n" ++
    "              if us < ue && ue ≤ source.utf8ByteSize && String.Pos.Raw.extract source ⟨us⟩ ⟨ue⟩ == name then\n" ++
    "                IO.println s!\"USE\\t{us}\\t{ue}\"\n" ++
    "    | .const _ _ => pure ()\n" ++
    "#eval mainCheck\n"
  let child ← IO.Process.spawn {
    cmd := "lean", args := #["--stdin"]
    stdin := .piped, stdout := .piped, stderr := .piped
  }
  child.stdin.putStr script
  child.stdin.flush
  let (_, child) ← child.takeStdin
  let stdout ← child.stdout.readToEnd
  let stderr ← child.stderr.readToEnd
  let code ← child.wait
  if code != 0 then
    return .error s!"Lean elaboration subprocess failed on `{filePath}`: {stderr.trimAscii.toString}"
  return .ok (parseLocalFVarOutput stdout)

/-- Select the unique `LocalFVarGroup` matching `oldLocal` (and optional `lineFilter?`), rejecting
    ambiguous shadowed binders with an explicit `@<line>` suggestion. -/
def selectUniqueLocalGroup (groups : Array LocalFVarGroup) (oldLocal : String)
    (lineFilter? : Option Nat) (filePath : String) : Except String LocalFVarGroup :=
  let matching := groups.filter fun group =>
    group.name == oldLocal && (match lineFilter? with | none => true | some l => group.defLine == l)
  if h0 : matching.size = 0 then
    .error s!"Local variable/parameter `{oldLocal}` not found in `{filePath}`."
  else if h1 : matching.size = 1 then
    .ok (matching[0]'(by omega))
  else
    let lines := String.intercalate ", " (matching.toList.map fun g => s!"{oldLocal}@{g.defLine}")
    .error s!"Ambiguous shadowed local `{oldLocal}` in `{filePath}`; disambiguate with one of: {lines}"

/-- Collect `ReferenceSite`s for a local parameter/variable. -/
def collectLocalReferenceSites (filePath : String) (moduleName : Name)
    (declStartLine declEndLine : Nat) (oldLocal : String)
    (lineFilter? : Option Nat) : IO (Except String (Array ReferenceSite)) := do
  match ← queryLocalFVarsViaLean filePath moduleName declStartLine declEndLine with
  | .error msg => return .error msg
  | .ok groups =>
    match selectUniqueLocalGroup groups oldLocal lineFilter? filePath with
    | .error msg => return .error msg
    | .ok group =>
      let source ← IO.FS.readFile filePath
      let fileMap := FileMap.ofString source
      let defPos := fileMap.toPosition ⟨group.defStart⟩
      let initial := #[({ filePath, line := defPos.line, column := defPos.column, isDefinition := true, text := oldLocal } : ReferenceSite)]
      let all := group.usages.foldl (init := initial) fun acc (uStart, _) =>
        let pos := fileMap.toPosition ⟨uStart⟩
        acc.push { filePath, line := pos.line, column := pos.column, isDefinition := false, text := oldLocal }
      return .ok all

/-- Collect exact `FVarId`-scoped byte edits for renaming a local parameter/variable, rejecting
    shadowing ambiguity and local capture collisions (ignoring locals vacated in the same batch). -/
def collectLocalRenamePlan (filePath : String) (moduleName : Name)
    (declStartLine declEndLine : Nat) (oldLocal newLocal : String)
    (lineFilter? : Option Nat) (vacatedLocals : Std.HashSet String := {}) :
    IO (Except String FileRenamePlan) := do
  match ← queryLocalFVarsViaLean filePath moduleName declStartLine declEndLine with
  | .error msg => return .error msg
  | .ok groups =>
    if newLocal != oldLocal && !vacatedLocals.contains newLocal &&
        groups.any (fun g => g.name == newLocal) then
      return .error s!"Collision: local binder `{newLocal}` already exists in this declaration in `{filePath}`."
    match selectUniqueLocalGroup groups oldLocal lineFilter? filePath with
    | .error msg => return .error msg
    | .ok group =>
      let initial := #[({ startByte := group.defStart, endByte := group.defEnd, replacement := newLocal } : ByteEdit)]
      let edits := group.usages.foldl (init := initial) fun acc (uStart, uEnd) =>
        acc.push { startByte := uStart, endByte := uEnd, replacement := newLocal }
      return .ok { filePath, edits }

/-- Collect `import <oldModule>` byte edits in `source` using Lean's real header parser. -/
def collectModuleImportEditsInSource (source filePath oldModule newModule : String) : IO (Array ByteEdit) := do
  let inputCtx := Parser.mkInputContext source filePath
  let (header, _, _) ← Parser.parseHeader inputCtx
  let rec walk : Syntax → Array ByteEdit → Array ByteEdit
    | .ident (.original _ startPos _ endPos) _ _ _, acc =>
      let slice := String.Pos.Raw.extract source startPos endPos
      if slice == oldModule then
        acc.push { startByte := startPos.byteIdx, endByte := endPos.byteIdx, replacement := newModule }
      else acc
    | .node _ _ args, acc => args.foldl (fun current child => walk child current) acc
    | _, acc => acc
  return walk header.raw #[]

/-- Collect all workspace `import <oldModule>` plans across `ileans`. -/
def collectModuleImportPlans (ileans : Array LoadedModuleIlean)
    (oldModule newModule : String) : IO (Array FileRenamePlan) := do
  let mut plans : Array FileRenamePlan := #[]
  for entry in ileans do
    let source ← IO.FS.readFile entry.sourcePath
    let edits ← collectModuleImportEditsInSource source entry.sourcePath oldModule newModule
    if !edits.isEmpty then
      plans := plans.push { filePath := entry.sourcePath, edits }
  return plans

/-- Format a concise dry-run preview of all edits in `plans`. -/
def printRenamePreview (plans : Array FileRenamePlan) : IO RenameReport := do
  let merged := mergeFileRenamePlans plans
  let mut totalEdits : Nat := 0
  for plan in merged do
    let source ← IO.FS.readFile plan.filePath
    let fileMap := FileMap.ofString source
    let sorted := normalizeByteEdits plan.edits
    totalEdits := totalEdits + sorted.length
    IO.println s!"--- {plan.filePath} ({sorted.length} edit(s))"
    for edit in sorted do
      let pos := fileMap.toPosition ⟨edit.startByte⟩
      let before := String.Pos.Raw.extract source ⟨edit.startByte⟩ ⟨edit.endByte⟩
      IO.println s!"  line {pos.line}:{pos.column}: `{before}` -> `{edit.replacement}`"
  return { filesTouched := merged.size, editsApplied := totalEdits }

/-- Two-phase all-or-nothing file writer: validates zero overlapping byte edits across ALL files
    before modifying any file on disk. -/
def applyRenamePlans (plans : Array FileRenamePlan) : IO (Except String RenameReport) := do
  let merged := mergeFileRenamePlans plans
  let mut validated : Array (String × List ByteEdit) := #[]
  for plan in merged do
    let sorted := normalizeByteEdits plan.edits
    if hasOverlappingEdits sorted then
      return .error s!"Refusing to write any files: overlapping byte edits in `{plan.filePath}`."
    validated := validated.push (plan.filePath, sorted)
  let mut totalEdits : Nat := 0
  for (filePath, sorted) in validated do
    let source ← IO.FS.readFile filePath
    IO.FS.writeFile filePath (applyByteEdits source sorted)
    totalEdits := totalEdits + sorted.length
  return .ok { filesTouched := validated.size, editsApplied := totalEdits }

end NameTree
