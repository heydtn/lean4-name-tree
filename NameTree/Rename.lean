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

/-- Return `true` iff `stx` is any Lean antiquotation AST node (`$x`, `$(e)`, `$[xs]*`, etc.). -/
def syntaxIsAntiquot (stx : Syntax) : Bool :=
  stx.isAntiquot || stx.isAntiquotSplice || stx.isAntiquotSuffixSplice || stx.isTokenAntiquot

/-- Return `true` iff `stx` is a Lean syntax quotation AST node (`` `(...) ``, `` ``foo ``). -/
def syntaxIsQuot (stx : Syntax) : Bool :=
  stx.isQuot || stx.isOfKind ``Parser.Term.doubleQuotedName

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

/-- Replace the exact `.`-separated component at 0-based index `idx` if it equals `oldShort`. -/
def replaceComponentAt (slice : String) (idx : Nat) (oldShort newShort : String) : Option String :=
  let parts := slice.splitOn "."
  match parts[idx]? with
  | some part =>
    if part == oldShort then
      some (String.intercalate "." (parts.set idx newShort))
    else none
  | none => none

theorem replaceComponentAt_none_of_oob (slice oldShort newShort : String) (idx : Nat)
    (hOob : (slice.splitOn ".").length ≤ idx) :
    replaceComponentAt slice idx oldShort newShort = none := by
  unfold replaceComponentAt
  simp [List.getElem?_eq_none hOob]

/-- Coalesce two simultaneous punned struct-field edits at the exact same span
    (`newField := oldSlice` and `oldSlice := newLocal`) into `newField := newLocal`,
    independent of edit order. -/
def coalescePunnedEdits? (oldSlice : String) (first second : ByteEdit) : Option ByteEdit :=
  if first.startByte == second.startByte && first.endByte == second.endByte then
    match first.replacement.splitOn " := ", second.replacement.splitOn " := " with
    | [f1, v1], [f2, v2] =>
      if v1 == oldSlice && f2 == oldSlice then some { first with replacement := s!"{f1} := {v2}" }
      else if f1 == oldSlice && v2 == oldSlice then some { first with replacement := s!"{f2} := {v1}" }
      else none
    | _, _ => none
  else none

theorem coalescePunnedEdits?_none_of_diff_span (oldSlice : String) (first second : ByteEdit)
    (hDiff : first.startByte ≠ second.startByte) :
    coalescePunnedEdits? oldSlice first second = none := by
  unfold coalescePunnedEdits?
  have hBeq : (first.startByte == second.startByte) = false := beq_false_of_ne hDiff
  simp [hBeq]

/-- Deduplicate identical `(startByte, endByte, replacement)` edits in a first pass, then coalesce
    dual struct-punning edits at the same span in a second pass, sorted ascending. -/
def normalizeByteEdits (source : String) (edits : Array ByteEdit) : List ByteEdit :=
  let sorted := edits.toList.mergeSort fun left right =>
    if left.startByte != right.startByte then left.startByte < right.startByte
    else if left.endByte != right.endByte then left.endByte < right.endByte
    else left.replacement ≤ right.replacement
  let rec dedupExact : List ByteEdit → List ByteEdit
    | [] => []
    | [single] => [single]
    | first :: second :: rest =>
      if first == second then dedupExact (first :: rest)
      else first :: dedupExact (second :: rest)
  let rec coalescePunned (xs : List ByteEdit) : List ByteEdit :=
    match xs with
    | [] => []
    | [single] => [single]
    | first :: second :: rest =>
      let oldSlice :=
        if first.startByte ≤ first.endByte && first.endByte ≤ source.utf8ByteSize then
          String.Pos.Raw.extract source ⟨first.startByte⟩ ⟨first.endByte⟩
        else ""
      match coalescePunnedEdits? oldSlice first second with
      | some merged => coalescePunned (merged :: rest)
      | none => first :: coalescePunned (second :: rest)
  termination_by xs.length
  coalescePunned (dedupExact sorted)

/-- Merge multiple `FileRenamePlan`s targeting the same file into one plan per file,
    omitting any file whose merged edit array is empty. -/
def mergeFileRenamePlans (plans : Array FileRenamePlan) : Array FileRenamePlan :=
  let grouped := plans.foldl (init := ({} : Std.HashMap String (Array ByteEdit))) fun acc plan =>
    if plan.edits.isEmpty then acc
    else
      let existing := acc.getD plan.filePath #[]
      acc.insert plan.filePath (existing ++ plan.edits)
  let sortedPaths := (grouped.toList.map Prod.fst).mergeSort (· ≤ ·)
  sortedPaths.foldl (init := #[]) fun acc path =>
    match grouped.get? path with
    | some edits => if edits.isEmpty then acc else acc.push { filePath := path, edits }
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

/-- Normalize a relative file/directory path by stripping repeated leading `"./"` prefixes
    (preserving `"."` for `"./"` / `"././"`) and repeated trailing `"/"` (when length > 1). -/
def normalizeRelativePath (p : String) : String :=
  let rec stripSlashes (fuel : Nat) (s : String) : String :=
    match fuel with
    | 0 => s
    | remaining + 1 =>
      if s.startsWith "/" then stripSlashes remaining (s.drop 1).toString
      else s
  let rec stripLeading (fuel : Nat) (s : String) : String :=
    match fuel with
    | 0 => s
    | remaining + 1 =>
      if s.startsWith "./" then
        let rest := (s.drop 2).toString
        stripLeading remaining (stripSlashes rest.length rest)
      else s
  let rec stripTrailing (fuel : Nat) (s : String) : String :=
    match fuel with
    | 0 => s
    | remaining + 1 =>
      if s.length > 1 && s.endsWith "/" then
        stripTrailing remaining (String.ofList (s.toList.take (s.length - 1)))
      else s
  let noLead := stripLeading p.length p
  let base := if !p.isEmpty && noLead.isEmpty then "." else noLead
  stripTrailing base.length base

theorem normalizeRelativePath_of_clean (p : String)
    (hNoLead : p.startsWith "./" = false) (hNoTrail : (p.length > 1 && p.endsWith "/") = false) :
    normalizeRelativePath p = p := by
  unfold normalizeRelativePath
  have hStrip : normalizeRelativePath.stripLeading p.length p = p := by
    cases hLen : p.length with
    | zero => rfl
    | succ n =>
      unfold normalizeRelativePath.stripLeading
      simp [hNoLead]
  have hTrail : normalizeRelativePath.stripTrailing p.length p = p := by
    cases hLen : p.length with
    | zero => rfl
    | succ n =>
      unfold normalizeRelativePath.stripTrailing
      simp [hNoTrail]
  simp [hStrip, hTrail]

/-- Return `true` iff `path` is excluded by any prefix in `excludes`. -/
def isExcludedPath (excludes : List String) (path : String) : Bool :=
  let normPath := normalizeRelativePath path
  excludes.any fun rawPrefix =>
    let cleaned := normalizeRelativePath rawPrefix
    cleaned == "." || normPath == cleaned || normPath.startsWith (cleaned ++ "/")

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

/-- Per-process cache of imported `Environment`s keyed by module name string, so `--batch`
    renames touching many declarations in the same module import it only once. -/
initialize modEnvCache : IO.Ref (Std.HashMap String Environment) ← IO.mkRef {}

/-- Per-process cache of `Parser.parseCommand` syntax trees keyed by `(filePath, mainModule)`. -/
initialize parsedCommandsCache : IO.Ref (Std.HashMap String (Array Syntax)) ← IO.mkRef {}

/-- Hook populated once in `main` with `Lean.enableInitializersExecution` so `loadModuleEnvironmentCached`
    and every rename helper stay completely safe (only `main` is `unsafe`). -/
initialize enableInitRef : IO.Ref (IO Unit) ← IO.mkRef (pure ())

/-- Load (or fetch from cache) the compiled `Environment` for `moduleNameStr` with `loadExts := true`
    so `Parser.parseCommand` has `parserExtension` (all notations and custom `syntax` rules). -/
def loadModuleEnvironmentCached (moduleNameStr : String) : IO Environment := do
  let cached ← modEnvCache.get
  match cached[moduleNameStr]? with
  | some env => return env
  | none =>
    let searchPaths ← discoverLeanSearchPaths
    initSearchPath (← findSysroot) searchPaths
    (← enableInitRef.get)
    let loaded ← importModules #[{ module := moduleNameStr.toName, importAll := true }] {} (loadExts := true) (level := .private)
    modEnvCache.modify fun m => m.insert moduleNameStr loaded
    return loaded

/-- Single centralized Lean AST parsing entrypoints (`Parser.parseHeader`, `Parser.parseCommand`,
    and `Parser.runParserCategory`). Every Lean source string parsed anywhere in `name-tree` goes
    through these functions to produce real Lean `Syntax` ASTs. -/
def parseFileHeader (source filePath : String) : IO Syntax := do
  let inputCtx := Parser.mkInputContext source filePath
  let (header, _, _) ← Parser.parseHeader inputCtx
  return header.raw

/-- Parse a single Lean term string into a Lean `Syntax` AST using `environment`. -/
def parseLeanTermSyntax (environment : Environment) (input : String) : Option Syntax :=
  (Parser.runParserCategory environment `term input).toOption

/-- Return `true` iff `candidate` parses as a non-keyword single-component Lean identifier AST node
    with no leading/trailing whitespace or comments and a non-empty component name. -/
def isValidLeanIdentifier (environment : Environment) (candidate : String) : Bool :=
  match parseLeanTermSyntax environment candidate with
  | some (.ident (.original leading _ trailing _) _ (.str .anonymous component) _) =>
    leading.isEmpty && trailing.isEmpty && !component.isEmpty
  | _ => false

/-- Return `true` iff `slice` parses as a Lean identifier AST node (single or dotted) with no
    leading/trailing whitespace or comments, rejecting compound `.ilean` spans. -/
def isDottedIdentifierSlice (environment : Environment) (slice : String) : Bool :=
  match parseLeanTermSyntax environment slice with
  | some (.ident (.original leading _ trailing _) _ _ _) =>
    leading.isEmpty && trailing.isEmpty
  | some (.node _ `Lean.Parser.Term.dotIdent
      #[.atom (.original dotLeading _ dotTrailing _) ".",
        .ident (.original idLeading _ idTrailing _) _ _ _]) =>
    dotLeading.isEmpty && dotTrailing.isEmpty && idLeading.isEmpty && idTrailing.isEmpty
  | _ => false

/-- Parse all top-level commands in `source` using Lean's real `Parser.parseHeader` and
    `Parser.parseCommand` with `environment`, cached per `(filePath, mainModule)`. -/
def parseFileCommandsCached (environment : Environment) (source filePath : String) : IO (Array Syntax) := do
  let cacheKey := s!"{filePath}::{environment.header.mainModule}"
  let cached ← parsedCommandsCache.get
  match cached[cacheKey]? with
  | some cmds => return cmds
  | none =>
    let inputCtx := Parser.mkInputContext source filePath
    let (_, parserState, _) ← Parser.parseHeader inputCtx
    let pmctx : Parser.ParserModuleContext := { env := environment, options := {} }
    let rec scan (fuel : Nat) (state : Parser.ModuleParserState) (acc : Array Syntax) : Array Syntax :=
      match fuel with
      | 0 => acc
      | remaining + 1 =>
        let (stx, nextState, _) := Parser.parseCommand inputCtx pmctx state {}
        if Parser.isTerminalCommand stx then acc
        else
          let nextAcc := acc.push stx
          if nextState.pos == state.pos then nextAcc
          else scan remaining nextState nextAcc
    let cmds := scan (source.length + 1) parserState #[]
    parsedCommandsCache.modify fun m => m.insert cacheKey cmds
    return cmds

/-- Collect exact `(startByte, endByte)` spans of all punned struct instance fields `{ x }`
    (where `structInstField`'s value slot `args[1]` is empty) from parsed commands. -/
def collectPunnedStructFieldRanges (cmds : Array Syntax) : Std.HashSet (Nat × Nat) :=
  let rec walk : Syntax → Std.HashSet (Nat × Nat) → Std.HashSet (Nat × Nat)
    | .node _ kind args, acc =>
      let acc' :=
        if kind == ``Parser.Term.structInstField then
          match args[0]?, args[1]? with
          | some lval, some rhs =>
            if rhs.getArgs.isEmpty then
              match lval.getArgs[0]? with
              | some (Syntax.ident (.original _ s _ e) _ _ _) => acc.insert (s.byteIdx, e.byteIdx)
              | _ => acc
            else acc
          | _, _ => acc
        else acc
      args.foldl (fun current child => walk child current) acc'
    | _, acc => acc
  cmds.foldl (fun acc cmd => walk cmd acc) {}

/-- Collect exact `(startByte, endByte)` spans of all `.const` usages in `ilean` (optionally
    excluding `(targetModule, targetConst)`), used to distinguish true punned struct fields
    `{ x }` (which always carry a `.const` field reference at `(s, e)`) from set literals `{ x }`. -/
def collectConstUsageRanges (ilean : Server.Ilean) (fileMap : FileMap)
    (excludeTarget? : Option (String × String) := none) : Std.HashSet (Nat × Nat) :=
  Std.TreeMap.foldl (init := ({} : Std.HashSet (Nat × Nat))) (fun acc ident refInfo =>
    match ident with
    | .const modName constName =>
      let excluded :=
        match excludeTarget? with
        | some (tMod, tConst) => modName == tMod && matchesIleanConstName constName tMod tConst
        | none => false
      if excluded then acc
      else
        refInfo.usages.foldl (init := acc) fun cur u =>
          cur.insert (locationToByteRange fileMap u)
    | .fvar _ _ => acc) ilean.references

/-- Compute a `ByteEdit` targeting ONLY the exact UTF-8 byte subrange of dot-separated component
    `compIdx` inside `slice` (starting at `startByte`), returning `some edit` iff that component
    equals `oldShort` and `oldShort != newShort`. Emitting per-component subranges keeps parent and
    child renames in `--batch` strictly disjoint on qualified names like `Foo.bar`. -/
def componentByteEdit? (startByte : Nat) (slice : String) (compIdx : Nat)
    (oldShort newShort : String) : Option ByteEdit :=
  if oldShort == newShort then none
  else
    let rec go : List String → Nat → Nat → Option ByteEdit
      | [], _, _ => none
      | part :: rest, idx, byteOff =>
        let partBytes := part.utf8ByteSize
        if idx == compIdx then
          if part == oldShort then
            some { startByte := startByte + byteOff, endByte := startByte + byteOff + partBytes, replacement := newShort }
          else none
        else
          go rest (idx + 1) (byteOff + partBytes + 1)
    go (slice.splitOn ".") 0 0

/-- Collect byte edits from `locations` in `source` by replacing the matching identifier component,
    expanding punned struct fields `{ oldName }` to `{ newShort := oldShort }` when renaming a
    structure field (`isStructField = true`) or `{ oldShort := newShort }` when renaming a non-field
    global value (`isStructField = false`). -/
def collectEditsFromLocations (environment : Environment) (source : String) (fileMap : FileMap)
    (locations : Array Lsp.RefInfo.Location) (oldShort newShort : String)
    (replaceAnyComponent : Bool) (punnedRanges : Std.HashSet (Nat × Nat) := {})
    (isStructField : Bool := false) : Array ByteEdit :=
  locations.foldl (init := #[]) fun edits location =>
    let (startByte, endByte) := locationToByteRange fileMap location
    if startByte < endByte && endByte ≤ source.utf8ByteSize then
      let slice := String.Pos.Raw.extract source ⟨startByte⟩ ⟨endByte⟩
      if !isDottedIdentifierSlice environment slice then edits
      else if !replaceAnyComponent then
        if slice == oldShort && oldShort != newShort && punnedRanges.contains (startByte, endByte) then
          let repl := if isStructField then s!"{newShort} := {oldShort}" else s!"{oldShort} := {newShort}"
          edits.push { startByte, endByte, replacement := repl }
        else
          let parts := slice.splitOn "."
          if parts.length > 0 then
            match componentByteEdit? startByte slice (parts.length - 1) oldShort newShort with
            | some edit => edits.push edit
            | none => edits
          else edits
      else
        let parts := slice.splitOn "."
        (List.range parts.length).foldl (init := edits) fun acc idx =>
          match componentByteEdit? startByte slice idx oldShort newShort with
          | some edit => acc.push edit
          | none => acc
    else edits

/-- A scope frame pushed by `namespace` (`isNamespace = true`) or `section` (`isNamespace = false`). -/
abbrev ScopeStack := List (Bool × List String)

/-- Flatten all active `(true, parts)` namespace frames in `stack` in outermost-to-innermost order. -/
def activeNamespaceParts (stack : ScopeStack) : List String :=
  stack.foldl (init := []) fun acc (isNs, parts) => if isNs then acc ++ parts else acc

theorem activeNamespaceParts_section_noop (stack : ScopeStack) (parts : List String) :
    activeNamespaceParts (stack ++ [(false, parts)]) = activeNamespaceParts stack := by
  simp [activeNamespaceParts]

/-- Pop a named `end <parts>` from a reversed `ScopeStack`, handling single-part, multi-part,
    and split namespace/section frames cleanly. -/
def popNamedEnd : ScopeStack → List String → ScopeStack
  | revStack, [] => revStack
  | [], _ => []
  | (isNs, frameParts) :: rest, revParts =>
    let rf := frameParts.reverse
    if rf == revParts then rest
    else if !rf.isEmpty && rf.isPrefixOf revParts then
      popNamedEnd rest (revParts.drop rf.length)
    else if revParts.isPrefixOf rf then
      (isNs, frameParts.take (frameParts.length - revParts.length)) :: rest
    else
      rest

/-- Update active `ScopeStack` for a `namespace <id>`, `section <id?>`, or `end <id?>` command. -/
def stepNamespaceStack (source : String) (stack : ScopeStack) (stx : Syntax) : ScopeStack :=
  let kind := stx.getKind
  if kind == ``Parser.Command.namespace then
    match stx.getArgs[1]? with
    | some (Syntax.ident (.original _ s _ e) _ _ _) =>
      stack ++ [(true, (String.Pos.Raw.extract source s e).splitOn ".")]
    | _ => stack
  else if kind == ``Parser.Command.section then
    let parts :=
      match stx.getArgs[1]? with
      | some optId =>
        match optId.getArgs[0]? with
        | some (Syntax.ident (.original _ s _ e) _ _ _) =>
          (String.Pos.Raw.extract source s e).splitOn "."
        | _ => []
      | none => []
    stack ++ [(false, parts)]
  else if kind == ``Parser.Command.end then
    match stx.getArgs[1]? with
    | some optId =>
      match optId.getArgs[0]? with
      | some (Syntax.ident (.original _ s _ e) _ _ _) =>
        let parts := (String.Pos.Raw.extract source s e).splitOn "."
        (popNamedEnd stack.reverse parts.reverse).reverse
      | _ => stack.dropLast
    | none => stack.dropLast
  else stack

/-- Find the 0-based component index in `slice.splitOn "."` corresponding to `targetConst`'s final
    component when `slice` resolves to `targetConst` or a child `targetConst.<sub...>` under
    `activeNs`. When `isRelativeOnly = true` (`namespace`/`end`), resolution is strictly relative to
    `activeNs` (never root when non-empty). When `isRelativeOnly = false` (`open`/`export`), handles
    `_root_.` prefix stripping and checks all prefixes of `activeNs` from longest to root. -/
def findNamespaceComponentIdx? (activeNs : List String) (slice targetConst : String)
    (isRelativeOnly : Bool) : Option Nat :=
  let tParts := targetConst.splitOn "."
  let tLen := tParts.length
  let sliceParts := slice.splitOn "."
  if tLen == 0 then none
  else if !isRelativeOnly && slice.startsWith "_root_." then
    let rawParts := sliceParts.drop 1
    if tParts.isPrefixOf rawParts then some tLen else none
  else if isRelativeOnly then
    let fullParts := activeNs ++ sliceParts
    if tParts.isPrefixOf fullParts && tLen > activeNs.length then
      some (tLen - 1 - activeNs.length)
    else none
  else
    let rec checkPrefix (k : Nat) : Option Nat :=
      let prefixParts := activeNs.take k
      let fullParts := prefixParts ++ sliceParts
      if tParts.isPrefixOf fullParts && tLen > prefixParts.length then
        some (tLen - 1 - prefixParts.length)
      else
        match k with
        | 0 => none
        | k' + 1 => checkPrefix k'
    checkPrefix activeNs.length

/-- Count total nested scope depth of `stack` (counting each component of multi-part
    `namespace A.B` as a separate scope level, matching Lean 4's `end B` semantics). -/
def scopeDepth (stack : ScopeStack) : Nat :=
  stack.foldl (init := 0) fun acc (_, parts) => acc + max 1 parts.length

/-- Record a single opened namespace identifier `identStx` into `cur`, resolving relative to both
    prefixes of `activeNamespaceParts stack` and already-opened namespaces in `cur` (handling
    chained opens such as `open A; open B` and `open A B`). -/
def addOpenedNamespaceIdent (source : String) (stack : ScopeStack)
    (cur : List (Nat × List String)) (identStx : Syntax) : List (Nat × List String) :=
  match identStx with
  | .ident (.original _ s _ e) _ _ _ =>
    let depth := scopeDepth stack
    let slice := String.Pos.Raw.extract source s e
    let parts := slice.splitOn "."
    if slice.startsWith "_root_." then
      (depth, parts.drop 1) :: cur
    else
      let activeNs := activeNamespaceParts stack
      let withActive := (List.range (activeNs.length + 1)).foldl (init := cur) fun acc k =>
        (depth, activeNs.take k ++ parts) :: acc
      cur.foldl (init := withActive) fun acc (_, openParts) =>
        (depth, openParts ++ parts) :: acc
  | _ => cur

/-- Record opened namespaces from a `Parser.Command.open` (or `Parser.Term.open`) AST node
    scoped to `scopeDepth stack`. -/
def stepOpenNamespaces (source : String) (stack : ScopeStack)
    (opened : List (Nat × List String)) (stx : Syntax) : List (Nat × List String) :=
  if stx.getKind != ``Parser.Command.open && stx.getKind != ``Parser.Term.open &&
      stx.getKind != ``Parser.Tactic.open then opened
  else
    match stx.getArgs[1]? with
    | some openDecl =>
      let k := openDecl.getKind
      if k == ``Parser.Command.openSimple then
        match openDecl.getArgs[0]? with
        | some idList => idList.getArgs.foldl (addOpenedNamespaceIdent source stack) opened
        | none => opened
      else if k == ``Parser.Command.openHiding then
        match openDecl.getArgs[0]? with
        | some nsId => addOpenedNamespaceIdent source stack opened nsId
        | none => opened
      else opened
    | none => opened

/-- Collect `namespace`/`end`/`open`/`export` header edits matching `targetConst` (or a child
    namespace `targetConst.<sub...>`) in `source` via Lean's cached `Parser.parseCommand` AST,
    tracking active `ScopeStack` and chained `open` sets, recursing into `open ... in ...`,
    and inspecting ONLY namespace-position identifiers (never member lists). -/
def collectNamespaceCommandEdits (environment : Environment) (source filePath targetConst : String)
    (oldShort newShort : String) : IO (Array ByteEdit) := do
  let cmds ← parseFileCommandsCached environment source filePath
  let tParts := targetConst.splitOn "."
  let checkNsIdent (stack : ScopeStack) (opened : List (Nat × List String))
      (isRelativeOnly : Bool) (identStx : Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
    match identStx with
    | .ident (.original _ startPos _ endPos) _ _ _ =>
      let slice := String.Pos.Raw.extract source startPos endPos
      let compIdx? :=
        match findNamespaceComponentIdx? (activeNamespaceParts stack) slice targetConst isRelativeOnly with
        | some idx => some idx
        | none =>
          if isRelativeOnly || slice.startsWith "_root_." then none
          else
            let sliceParts := slice.splitOn "."
            opened.findSome? fun (_, openParts) =>
              let full := openParts ++ sliceParts
              if tParts.isPrefixOf full && tParts.length > openParts.length then
                some (tParts.length - 1 - openParts.length)
              else none
      match compIdx? with
      | some compIdx =>
        match componentByteEdit? startPos.byteIdx slice compIdx oldShort newShort with
        | some edit => acc.push edit
        | none => acc
      | none => acc
    | _ => acc
  let checkOpenDecl (stack : ScopeStack) (opened : List (Nat × List String))
      (openDecl : Syntax) (acc : Array ByteEdit) : List (Nat × List String) × Array ByteEdit :=
    let k := openDecl.getKind
    if k == ``Parser.Command.openSimple then
      match openDecl.getArgs[0]? with
      | some idList =>
        idList.getArgs.foldl (init := (opened, acc)) fun (curOpened, curAcc) idStx =>
          let nextAcc := checkNsIdent stack curOpened false idStx curAcc
          let nextOpened := addOpenedNamespaceIdent source stack curOpened idStx
          (nextOpened, nextAcc)
      | none => (opened, acc)
    else if k == ``Parser.Command.openScoped then
      match openDecl.getArgs[1]? with
      | some idList =>
        let nextAcc := idList.getArgs.foldl (init := acc) fun curAcc idStx =>
          checkNsIdent stack opened false idStx curAcc
        (opened, nextAcc)
      | none => (opened, acc)
    else if k == ``Parser.Command.openHiding then
      match openDecl.getArgs[0]? with
      | some nsId =>
        let nextAcc := checkNsIdent stack opened false nsId acc
        let nextOpened := addOpenedNamespaceIdent source stack opened nsId
        (nextOpened, nextAcc)
      | none => (opened, acc)
    else if k == ``Parser.Command.openOnly || k == ``Parser.Command.openRenaming then
      match openDecl.getArgs[0]? with
      | some nsId =>
        let nextAcc := checkNsIdent stack opened false nsId acc
        (opened, nextAcc)
      | none => (opened, acc)
    else (opened, acc)
  let rec walkTermOpens (inQuot : Bool) (stack : ScopeStack) (opened : List (Nat × List String))
      (stx : Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
    match stx with
    | .node _ kind args =>
      if kind == ``Parser.Term.dynamicQuot then
        if h : 3 < args.size then
          walkTermOpens true stack opened (args[3]'h) acc
        else acc
      else
        let nowInQuot :=
          if syntaxIsAntiquot stx then false
          else inQuot || syntaxIsQuot stx
        if !nowInQuot && (kind == ``Parser.Term.open || kind == ``Parser.Tactic.open) then
          let (nextOpened, acc') :=
            match args[1]? with
            | some openDecl => checkOpenDecl stack opened openDecl acc
            | none => (opened, acc)
          if h : 3 < args.size then
            walkTermOpens false stack nextOpened (args[3]'h) acc'
          else acc'
        else
          args.attach.foldl (fun current ⟨child, _⟩ => walkTermOpens nowInQuot stack opened child current) acc
    | _ => acc
  termination_by sizeOf stx
  decreasing_by
    · have := Array.sizeOf_lt_of_mem (Array.getElem_mem h)
      simp_wf; omega
    · have := Array.sizeOf_lt_of_mem (Array.getElem_mem h)
      simp_wf; omega
    · have := Array.sizeOf_lt_of_mem ‹_›
      simp_wf; omega
  let rec walkCmd (fuel : Nat) (stack : ScopeStack) (opened : List (Nat × List String))
      (stx : Syntax) (acc : Array ByteEdit) :
      ScopeStack × List (Nat × List String) × Array ByteEdit :=
    match fuel with
    | 0 => (stack, opened, acc)
    | remaining + 1 =>
      let kind := stx.getKind
      if kind == ``Parser.Command.in then
        match stx.getArgs[0]?, stx.getArgs[2]? with
        | some hdr, some body =>
          let (stack1, opened1, acc1) := walkCmd remaining stack opened hdr acc
          let (_, _, acc2) := walkCmd remaining stack1 opened1 body acc1
          (stack, opened, acc2)
        | _, _ => (stack, opened, acc)
      else if kind == ``Parser.Command.namespace then
        let acc' :=
          match stx.getArgs[1]? with
          | some nsId => checkNsIdent stack opened true nsId acc
          | none => acc
        (stepNamespaceStack source stack stx, opened, acc')
      else if kind == ``Parser.Command.section then
        (stepNamespaceStack source stack stx, opened, acc)
      else if kind == ``Parser.Command.end then
        let nextStack := stepNamespaceStack source stack stx
        let nextOpened := opened.filter fun (d, _) => d ≤ scopeDepth nextStack
        let closedNamespace := activeNamespaceParts stack != activeNamespaceParts nextStack
        let acc' :=
          if closedNamespace then
            match stx.getArgs[1]? with
            | some optId =>
              match optId.getArgs[0]? with
              | some nsId => checkNsIdent nextStack nextOpened true nsId acc
              | none => acc
            | none => acc
          else acc
        (nextStack, nextOpened, acc')
      else if kind == ``Parser.Command.open then
        let (nextOpened, acc') :=
          match stx.getArgs[1]? with
          | some openDecl => checkOpenDecl stack opened openDecl acc
          | none => (opened, acc)
        (stack, nextOpened, acc')
      else if kind == ``Parser.Command.export then
        let acc' :=
          match stx.getArgs[1]? with
          | some nsId => checkNsIdent stack opened false nsId acc
          | none => acc
        (stack, opened, acc')
      else (stack, opened, walkTermOpens false stack opened stx acc)
  let (_, _, edits) := cmds.foldl (init := ([], [], #[])) fun (stack, opened, acc) cmd =>
    walkCmd 64 stack opened cmd acc
  return edits

/-- Collect qualified identifier edits inside Lean syntax quotations `` `(...) `` and double-backtick
    name quotations ``` ``... ``` matching `targetConst` or `targetConst.<child>` via cached AST. -/
def collectSyntaxQuotationEdits (environment : Environment) (source filePath targetConst : String)
    (oldShort newShort : String) : IO (Array ByteEdit) := do
  if !targetConst.contains '.' || !source.contains '`' || (source.splitOn targetConst).length ≤ 1 then
    return #[]
  let cmds ← parseFileCommandsCached environment source filePath
  let rec walkQuoted (inQuot : Bool) (stx : Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
    match stx with
    | .ident (.original _ startPos _ endPos) _ _ _ =>
      if !inQuot then acc
      else
        let slice := String.Pos.Raw.extract source startPos endPos
        let isExact := slice == targetConst
        let isChild := slice.startsWith (targetConst ++ ".")
        if isExact || isChild then
          let targetPartsLen := (targetConst.splitOn ".").length
          let compIdx? :=
            if isExact then
              let partsLen := (slice.splitOn ".").length
              if partsLen > 0 then some (partsLen - 1) else none
            else if targetPartsLen > 0 then some (targetPartsLen - 1)
            else none
          match compIdx? with
          | some compIdx =>
            match componentByteEdit? startPos.byteIdx slice compIdx oldShort newShort with
            | some edit => acc.push edit
            | none => acc
          | none => acc
        else acc
    | .node _ kind args =>
      if kind == ``Parser.Term.dynamicQuot then
        if h : 3 < args.size then
          walkQuoted true (args[3]'h) acc
        else acc
      else
        let nowInQuot :=
          if syntaxIsAntiquot stx then false
          else inQuot || syntaxIsQuot stx
        args.attach.foldl (fun current ⟨child, _⟩ => walkQuoted nowInQuot child current) acc
    | _ => acc
  termination_by sizeOf stx
  decreasing_by
    · have := Array.sizeOf_lt_of_mem (Array.getElem_mem h)
      simp_wf; omega
    · have := Array.sizeOf_lt_of_mem ‹_›
      simp_wf; omega
  return cmds.foldl (fun acc cmd => walkQuoted false cmd acc) #[]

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

/-- Return `true` iff `targetConst` in `targetModule` is defined exclusively as a `private`
    declaration in `ileans`. -/
def isPrivateTargetInIleans (ileans : Array LoadedModuleIlean)
    (targetModule targetConst : String) : Bool :=
  match ileans.find? fun e => e.ilean.module.toString == targetModule with
  | none => false
  | some e =>
    let hasPriv := (e.ilean.references.get? (.const targetModule s!"_private.{targetModule}.0.{targetConst}")).bind (·.definition?) |>.isSome
    let hasPub := (e.ilean.references.get? (.const targetModule targetConst)).bind (·.definition?) |>.isSome
    hasPriv && !hasPub

/-- Return `true` iff `modName`'s `.ilean` defines a `private` declaration named `targetConst`. -/
def moduleDefinesPrivateConst (ileans : Array LoadedModuleIlean)
    (modName targetConst : String) : Bool :=
  match ileans.find? fun e => e.ilean.module.toString == modName with
  | none => false
  | some e =>
    (e.ilean.references.get? (.const modName s!"_private.{modName}.0.{targetConst}")).bind (·.definition?) |>.isSome

/-- Return `true` iff `modName`'s `.ilean` defines a `public` declaration named `targetConst`. -/
def moduleDefinesPublicConst (ileans : Array LoadedModuleIlean)
    (modName targetConst : String) : Bool :=
  match ileans.find? fun e => e.ilean.module.toString == modName with
  | none => false
  | some e =>
    (e.ilean.references.get? (.const modName targetConst)).bind (·.definition?) |>.isSome

/-- Compute the composed post-batch user-facing constant name for `(cPriv, cMod, userConst)` under
    all global renames `(rPriv, rMod, rFull, rNewShort)` in `batchGlobals`, applying every matching
    prefix/exact rename at its exact dot-component index. -/
def effectiveGlobalName (ileans : Array LoadedModuleIlean)
    (batchGlobals : Array (Bool × String × String × String))
    (cPriv : Bool) (cMod userConst : String) : String :=
  let parts := userConst.splitOn "."
  let updated :=
    batchGlobals.foldl (init := parts) fun curParts (rPriv, rMod, rFull, rNewShort) =>
      let isExact := userConst == rFull
      let isChild := userConst.startsWith (rFull ++ ".")
      let matchesVis :=
        if isExact then cMod == rMod && cPriv == rPriv
        else if rPriv then cMod == rMod && cPriv
        else cMod == rMod ||
          (!moduleDefinesPublicConst ileans cMod rFull &&
            (!cPriv || !moduleDefinesPrivateConst ileans cMod rFull))
      if (isExact || isChild) && matchesVis then
        let rParts := rFull.splitOn "."
        if rParts.length > 0 && rParts.length ≤ curParts.length then
          curParts.set (rParts.length - 1) rNewShort
        else curParts
      else curParts
  String.intercalate "." updated

/-- Check all composed post-batch global constant names across `ileans` for any intra-batch or
    workspace collision (including parent+child batch renames, swaps, cycles, and `private` module
    isolation). -/
def findBatchGlobalCollisions? (ileans : Array LoadedModuleIlean)
    (batchGlobals : Array (Bool × String × String × String)) : Option String :=
  if batchGlobals.isEmpty then none
  else
    let allDefs : Array (Bool × String × String × String) :=
      ileans.foldl (init := #[]) fun acc entry =>
        let entryMod := entry.ilean.module.toString
        entry.ilean.references.foldl (init := acc) fun innerAcc ident refInfo =>
          match ident with
          | .const modName constName =>
            if modName == entryMod && refInfo.definition?.isSome then
              let privPrefix := s!"_private.{entryMod}.0."
              let isPriv := constName.startsWith privPrefix
              let userConst :=
                if isPriv then (constName.drop privPrefix.length).toString
                else constName
              let eff := effectiveGlobalName ileans batchGlobals isPriv entryMod userConst
              innerAcc.push (isPriv, entryMod, userConst, eff)
            else innerAcc
          | .fvar _ _ => innerAcc
    let (movedPubTargets, movedPrivTargets) :
        Std.HashSet String × Std.HashSet (String × String) :=
      allDefs.foldl (init := ({}, {})) fun (pubAcc, privAcc) (isPriv, entryMod, userConst, eff) =>
        if eff != userConst then
          if isPriv then (pubAcc, privAcc.insert (entryMod, eff))
          else (pubAcc.insert eff, privAcc)
        else (pubAcc, privAcc)
    let rec checkDefs (idx : Nat) (modSeen : Std.HashMap (String × String) String)
        (pubSeen : Std.HashMap String (String × String)) : Option String :=
      if h : idx < allDefs.size then
        let (isPriv, entryMod, userConst, eff) := allDefs[idx]'h
        if !movedPubTargets.contains eff && !movedPrivTargets.contains (entryMod, eff) then
          checkDefs (idx + 1) modSeen pubSeen
        else
          match modSeen[(entryMod, eff)]? with
          | some prev =>
            some s!"Collision: `{eff}` in module `{entryMod}` is claimed by both `{prev}` and `{userConst}`."
          | none =>
            let nextModSeen := modSeen.insert (entryMod, eff) userConst
            if !isPriv && movedPubTargets.contains eff then
              match pubSeen[eff]? with
              | some (prevMod, prevUser) =>
                some s!"Collision: `{eff}` is claimed by both `{prevUser}` (module `{prevMod}`) and `{userConst}` (module `{entryMod}`)."
              | none =>
                checkDefs (idx + 1) nextModSeen (pubSeen.insert eff (entryMod, userConst))
            else
              checkDefs (idx + 1) nextModSeen pubSeen
      else none
    termination_by allDefs.size - idx
    checkDefs 0 {} {}

/-- Collect `(kind := <ident>)` edits inside `macro_rules` / `elab_rules` commands using Lean's
    real `Parser.parseCommand` `Syntax` AST with active `ScopeStack`, `open` set, and `in` scoping. -/
def collectKindAttrEditsInSource (environment : Environment) (source filePath targetConst oldShort newShort : String) :
    IO (Array ByteEdit) := do
  let cmds ← parseFileCommandsCached environment source filePath
  let tParts := targetConst.splitOn "."
  let findKindComponentIdx? (stack : ScopeStack) (opened : List (Nat × List String)) (slice : String) : Option Nat :=
    match findNamespaceComponentIdx? (activeNamespaceParts stack) slice targetConst false with
    | some idx => some idx
    | none =>
      if slice.startsWith "_root_." then none
      else
        let sliceParts := slice.splitOn "."
        opened.findSome? fun (_, openParts) =>
          let full := openParts ++ sliceParts
          if tParts.isPrefixOf full && tParts.length > openParts.length then
            some (tParts.length - 1 - openParts.length)
          else none
  let rec walk (fuel : Nat) (inQuot : Bool) (stack : ScopeStack) (opened : List (Nat × List String))
      (stx : Syntax) (acc : Array ByteEdit) : ScopeStack × List (Nat × List String) × Array ByteEdit :=
    match fuel with
    | 0 => (stack, opened, acc)
    | remaining + 1 =>
      match stx with
      | .node _ kind args =>
        if kind == ``Parser.Term.dynamicQuot then
          match args[3]? with
          | some body => (stack, opened, (walk remaining true stack opened body acc).2.2)
          | none => (stack, opened, acc)
        else
          let nowInQuot :=
            if syntaxIsAntiquot stx then false
            else inQuot || syntaxIsQuot stx
          if nowInQuot then
            let finalAcc := args.foldl (fun current child => (walk remaining true stack opened child current).2.2) acc
            (stack, opened, finalAcc)
          else if kind == ``Parser.Command.in then
            match args[0]?, args[2]? with
            | some hdr, some body =>
              let (stack1, opened1, acc1) := walk remaining false stack opened hdr acc
              let (_, _, acc2) := walk remaining false stack1 opened1 body acc1
              (stack, opened, acc2)
            | _, _ => (stack, opened, acc)
          else if kind == ``Parser.Command.namespace || kind == ``Parser.Command.section then
            (stepNamespaceStack source stack stx, opened, acc)
          else if kind == ``Parser.Command.end then
            let nextStack := stepNamespaceStack source stack stx
            let nextOpened := opened.filter fun (d, _) => d ≤ scopeDepth nextStack
            (nextStack, nextOpened, acc)
          else if kind == ``Parser.Command.open then
            (stack, stepOpenNamespaces source stack opened stx, acc)
          else
            let acc' :=
              if kind == ``Parser.Command.macro_rules || kind == ``Parser.Command.elab_rules then
                match args[4]? with
                | some optKind =>
                  let optArgs := optKind.getArgs
                  match optArgs[1]?, optArgs[3]? with
                  | some (Syntax.atom _ "kind"), some (Syntax.ident (.original _ startPos _ endPos) _ _ _) =>
                    let slice := String.Pos.Raw.extract source startPos endPos
                    match findKindComponentIdx? stack opened slice with
                    | some compIdx =>
                      match componentByteEdit? startPos.byteIdx slice compIdx oldShort newShort with
                      | some edit => acc.push edit
                      | none => acc
                    | none => acc
                  | _, _ => acc
                | none => acc
              else acc
            let finalAcc := args.foldl (fun current child => (walk remaining false stack opened child current).2.2) acc'
            (stack, opened, finalAcc)
      | _ => (stack, opened, acc)
  let (_, _, edits) := cmds.foldl (init := ([], [], #[])) fun (stack, opened, acc) cmd =>
    walk 64 false stack opened cmd acc
  return edits

/-- Return `true` iff `expr` has a leading `forallE` binder named `binderName`
    (unfolding reducible `abbrev` type aliases up to `unfoldFuel` steps). -/
private def exprHasForallBinder (env : Environment) (unfoldFuel : Nat) (expr : Expr) (binderName : String) : Bool :=
  let rec go (fuel : Nat) (e : Expr) : Bool :=
    match fuel, e with
    | 0, _ => false
    | remaining + 1, .forallE name _ body _ =>
      if name.toString == binderName then true
      else go remaining body
    | remaining + 1, .letE _ _ _ body _ => go remaining body
    | remaining + 1, .mdata _ inner => go remaining inner
    | remaining + 1, other =>
      match other.getAppFn with
      | .const declName _ =>
        match env.find? declName with
        | some (.defnInfo info) =>
          if info.hints == .abbrev then
            go remaining (info.value.beta other.getAppArgs)
          else false
        | _ => false
      | _ => false
  go unfoldFuel expr

/-- Return all non-internal constants in `env` (including `private` declarations belonging to
    `entryMod`) whose final name segment equals `shortMethod` and whose type has a `forallE`
    binder named `binderName`. -/
private def findQuotedMethodCandidates (env : Environment) (entryMod shortMethod binderName : String) : Array String :=
  let privPrefix := s!"_private.{entryMod}.0."
  env.constants.fold (init := #[]) fun acc constName constInfo =>
    let userName? : Option Name :=
      if constName.toString.startsWith privPrefix then
        match Lean.privateToUserName? constName with
        | some u => if u.isInternalDetail then none else some u
        | none => none
      else if constName.isInternalDetail then none
      else some constName
    match userName? with
    | some (.str parent lastSeg) =>
      if parent != .anonymous && lastSeg == shortMethod && exprHasForallBinder env 64 constInfo.type binderName then
        acc.push constName.toString
      else acc
    | _ => acc

/-- One `Term.namedArgument` `(argName := ...)` inside a `Term.app` node, extracted once per file
    from Lean's real `Parser.parseCommand` AST so batch local renames do O(1) lookups per file. -/
structure NamedArgAppSite where
  inQuot : Bool
  fnStart? : Option Nat
  fnEnd? : Option Nat
  fnIdentText? : Option String
  projIdentName? : Option Name
  projMethod? : Option String
  argStartByte : Nat
  argEndByte : Nat
  argLine : Nat

/-- Per-process cache of raw file sources keyed by `filePath` so `--batch` pre-filters never
    re-read the same file from disk. -/
private initialize fileSourceCache : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

private def readFileCached (filePath : String) : IO String := do
  let cached ← fileSourceCache.get
  match cached[filePath]? with
  | some src => return src
  | none =>
    let src ← IO.FS.readFile filePath
    fileSourceCache.modify fun m => m.insert filePath src
    return src

/-- Per-process cache of `NamedArgAppSite`s indexed by argument name, keyed by `(filePath, module)`.
    `none` means the file contains no `:=` (hence zero `Term.namedArgument` nodes). -/
private initialize namedArgSitesCache :
    IO.Ref (Std.HashMap String (Option (FileMap × Std.HashMap String (Array NamedArgAppSite)))) ← IO.mkRef {}

/-- Extract (and cache) all `Term.namedArgument` sites in `entry.sourcePath`, indexed by argument name. -/
private def getNamedArgSitesCached (entry : LoadedModuleIlean) (source : String) :
    IO (Option (FileMap × Std.HashMap String (Array NamedArgAppSite))) := do
  let modStr := entry.ilean.module.toString
  let cacheKey := s!"{entry.sourcePath}::{modStr}"
  let cached ← namedArgSitesCache.get
  match cached[cacheKey]? with
  | some result => return result
  | none =>
    let fileMap := FileMap.ofString source
    let entryEnv ← loadModuleEnvironmentCached modStr
    let cmds ← parseFileCommandsCached entryEnv source entry.sourcePath
    let rec unwrapCallee (fuel : Nat) (stx : Syntax) : Syntax :=
      match fuel with
      | 0 => stx
      | remaining + 1 =>
        let k := stx.getKind
        if k == ``Parser.Term.explicitUniv then
          unwrapCallee remaining (stx.getArgs[0]?.getD stx)
        else if k == ``Parser.Term.explicit then
          unwrapCallee remaining (stx.getArgs[1]?.getD stx)
        else stx
    let extractProjInfo (coreFn : Syntax) : Option Name × Option String :=
      match coreFn with
      | .ident _ _ val _ =>
        let clean := val.eraseMacroScopes
        match clean with
        | .str parent lastSeg =>
          if parent != .anonymous then (some clean, some lastSeg) else (none, none)
        | _ => (none, none)
      | .node _ kind projArgs =>
        if kind == ``Parser.Term.proj then
          match projArgs[2]? with
          | some (Syntax.ident _ _ val _) =>
            match val.eraseMacroScopes with
            | .str _ lastSeg => (none, some lastSeg)
            | _ => (none, none)
          | _ => (none, none)
        else (none, none)
      | _ => (none, none)
    let rec walkApp (inQuot : Bool) (stx : Syntax)
        (acc : Std.HashMap String (Array NamedArgAppSite)) :
        Std.HashMap String (Array NamedArgAppSite) :=
      match stx with
      | .node _ kind args =>
        if kind == ``Parser.Term.dynamicQuot then
          if h : 3 < args.size then
            walkApp true (args[3]'h) acc
          else acc
        else
          let nowInQuot :=
            if syntaxIsAntiquot stx then false
            else inQuot || syntaxIsQuot stx
          let accWithArgs :=
            if kind == ``Parser.Term.app then
              match args[0]?, args[1]? with
              | some fn, some argsNode =>
                let coreFn := unwrapCallee 8 fn
                let fnStart? := coreFn.getPos?.map (·.byteIdx)
                let fnEnd? := coreFn.getTailPos?.map (·.byteIdx)
                let fnIdentText? :=
                  match coreFn with
                  | .ident (.original _ s _ e) _ _ _ => some (String.Pos.Raw.extract source s e)
                  | _ => none
                let (projIdentName?, projMethod?) := extractProjInfo coreFn
                argsNode.getArgs.foldl (init := acc) fun current arg =>
                  if arg.getKind == ``Parser.Term.namedArgument then
                    match arg.getArgs[1]? with
                    | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                      let argName := String.Pos.Raw.extract source s e
                      let site : NamedArgAppSite := {
                        inQuot := nowInQuot
                        fnStart?, fnEnd?, fnIdentText?, projIdentName?, projMethod?
                        argStartByte := s.byteIdx
                        argEndByte := e.byteIdx
                        argLine := (fileMap.toPosition s).line
                      }
                      current.insert argName ((current.getD argName #[]).push site)
                    | _ => current
                  else current
              | _, _ => acc
            else acc
          args.attach.foldl (fun current ⟨child, _⟩ => walkApp nowInQuot child current) accWithArgs
      | _ => acc
    termination_by sizeOf stx
    decreasing_by
      · have := Array.sizeOf_lt_of_mem (Array.getElem_mem h)
        simp_wf; omega
      · have := Array.sizeOf_lt_of_mem ‹_›
        simp_wf; omega
    let sitesByArg := cmds.foldl (fun acc cmd => walkApp false cmd acc) {}
    let result := some (fileMap, sitesByArg)
    namedArgSitesCache.modify fun m => m.insert cacheKey result
    return result

/-- Collect cross-file `FileRenamePlan`s for named arguments `(oldLocal := ...)` at all `.ilean`
    call sites and macro-quoted calls (including dot-projection calls) of `(parentMod, parentConst)`
    using Lean's real `Parser.parseCommand` `Term.app` + `Term.namedArgument` `Syntax` AST. -/
def collectNamedArgCallPlans (ileans : Array LoadedModuleIlean)
    (parentMod parentConst oldLocal newLocal : String) : IO (Array FileRenamePlan) := do
  let mut plans : Array FileRenamePlan := #[]
  let key : Lsp.RefIdent := .const parentMod parentConst
  let privKey : Lsp.RefIdent := .const parentMod s!"_private.{parentMod}.0.{parentConst}"
  let shortMethod := (parentConst.splitOn ".").getLastD parentConst
  let isPrivateParent : Bool :=
    parentConst.startsWith s!"_private.{parentMod}.0." ||
    match ileans.find? fun e => e.ilean.module.toString == parentMod with
    | none => false
    | some e =>
      let hasPriv := (e.ilean.references.get? privKey).bind (·.definition?) |>.isSome
      let hasPub := (e.ilean.references.get? key).bind (·.definition?) |>.isSome
      hasPriv && !hasPub
  for entry in ileans do
    if isPrivateParent && entry.ilean.module.toString != parentMod then
      continue
    let usages1 := match entry.ilean.references.get? key with | some info => info.usages | none => #[]
    let usages2 := match entry.ilean.references.get? privKey with | some info => info.usages | none => #[]
    let allUsages := usages1 ++ usages2
    let modStr := entry.ilean.module.toString
    let cacheKey := s!"{entry.sourcePath}::{modStr}"
    let cachedSites? := (← namedArgSitesCache.get)[cacheKey]?
    let allowQuotedMatch := parentConst.contains '.' || modStr == parentMod
    let canMatchQuotedProj := parentConst.contains '.' && !isPrivateParent
    let indexed? ←
      match cachedSites? with
      | some cached => pure cached
      | none =>
        let source ← readFileCached entry.sourcePath
        if (source.splitOn ":=").length ≤ 1 then
          namedArgSitesCache.modify fun m => m.insert cacheKey none
          pure none
        else
          let hasNamedArgText := (source.splitOn oldLocal).length > 1
          let hasQuotedCallCandidate :=
            allowQuotedMatch && hasNamedArgText && source.contains '`' && (source.splitOn parentConst).length > 1
          let hasQuotedProjCandidate :=
            canMatchQuotedProj && hasNamedArgText && source.contains '`' &&
              source.contains '.' && (source.splitOn shortMethod).length > 1
          if (!allUsages.isEmpty && hasNamedArgText) || hasQuotedCallCandidate || hasQuotedProjCandidate then
            getNamedArgSitesCached entry source
          else
            pure none
    let some (fileMap, sitesByArg) := indexed? | continue
    let sites := sitesByArg.getD oldLocal #[]
    if sites.isEmpty then
      continue
    let usageRanges := allUsages.map (locationToByteRange fileMap)
    let mut directEdits : Array ByteEdit := #[]
    let mut quotedProjHits : Array (ByteEdit × Nat) := #[]
    let mut entryEnv? : Option Environment := none
    for site in sites do
      let matchesUsage :=
        match site.fnStart?, site.fnEnd? with
        | some fnStart, some fnEnd =>
          usageRanges.any fun (uStart, uEnd) => fnStart ≤ uStart && uEnd == fnEnd
        | _, _ => false
      let matchesDirect :=
        matchesUsage || (site.inQuot && allowQuotedMatch && site.fnIdentText? == some parentConst)
      if matchesDirect then
        directEdits := directEdits.push {
          startByte := site.argStartByte, endByte := site.argEndByte, replacement := newLocal
        }
      else if site.inQuot && canMatchQuotedProj && site.projMethod? == some shortMethod then
        let isProjMatch ←
          match site.projIdentName? with
          | some clean =>
            if clean.toString == parentConst then pure true
            else
              let env ← match entryEnv? with
                | some env => pure env
                | none =>
                  let env ← loadModuleEnvironmentCached modStr
                  entryEnv? := some env
                  pure env
              pure !(env.contains clean)
          | none => pure true
        if isProjMatch then
          quotedProjHits := quotedProjHits.push (
            { startByte := site.argStartByte, endByte := site.argEndByte, replacement := newLocal },
            site.argLine
          )
    let mut edits := directEdits
    if !quotedProjHits.isEmpty then
      let entryEnv ← match entryEnv? with
        | some env => pure env
        | none => loadModuleEnvironmentCached modStr
      let quotedProjCandidates :=
        findQuotedMethodCandidates entryEnv modStr shortMethod oldLocal
      if quotedProjCandidates == #[parentConst] then
        edits := edits ++ quotedProjHits.map Prod.fst
      else if quotedProjCandidates.size > 1 && quotedProjCandidates.contains parentConst then
        for (_, line) in quotedProjHits do
          IO.eprintln s!"[name-tree] Warning: ambiguous macro-quoted `.{shortMethod} ({oldLocal} := ...)` at {entry.sourcePath}:{line} (candidates: {String.intercalate ", " quotedProjCandidates.toList}); skipped."
    if !edits.isEmpty then
      plans := plans.push { filePath := entry.sourcePath, edits }
  return plans

/-- If `targetConst` is a field of a structure or class (public or `private`) in `targetModule`,
    return `(parentStructName, ctorConstName)` (e.g. `(`Foo.Bar, "Foo.Bar.mk")`) so renaming the
    field also updates constructor named arguments and inherited field references in `extends`
    sub-structures/classes. -/
def structureCtorForField? (targetModule targetConst oldShort : String)
    (isPrivateTarget : Bool := false) : IO (Option (Name × String)) := do
  match (targetConst.splitOn ".").reverse with
  | last :: revParent =>
    if last != oldShort || revParent.isEmpty then return none
    let parentStr := String.intercalate "." revParent.reverse
    let parentName := parentStr.toName
    let privName := s!"_private.{targetModule}.0.{parentStr}".toName
    let env ← loadModuleEnvironmentCached targetModule
    let (firstCand, secondCand) := if isPrivateTarget then (privName, parentName) else (parentName, privName)
    let resolved? : Option (Name × StructureInfo) :=
      match Lean.getStructureInfo? env firstCand with
      | some sInfo => some (firstCand, sInfo)
      | none =>
        match Lean.getStructureInfo? env secondCand with
        | some sInfo => some (secondCand, sInfo)
        | none => none
    match resolved? with
    | none => return none
    | some (resolvedParent, sInfo) =>
      if sInfo.fieldInfo.any (fun f => f.fieldName.toString == oldShort) then
        match env.find? resolvedParent with
        | some (.inductInfo indVal) =>
          match indVal.ctors with
          | [ctorName] => return some (resolvedParent, ctorName.toString)
          | _ => return none
        | _ => return none
      else return none
  | [] => return none

/-- Return `true` iff any binder identifier in `stx` introduces the local name `name`, without
    descending into type annotations (`typeSpec`, `typeAscription`) or lambda/match bodies. -/
private partial def binderSyntaxBindsName (stx : Syntax) (name : String) : Bool :=
  match stx with
  | .ident _ _ val _ =>
    match val.eraseMacroScopes with
    | .str .anonymous s => s == name
    | _ => false
  | .node _ kind args =>
    if kind == ``Parser.Term.typeSpec || kind == ``Parser.Term.typeAscription then
      if kind == ``Parser.Term.typeAscription then
        args[1]?.map (binderSyntaxBindsName · name) |>.getD false
      else false
    else if kind == ``Parser.Term.explicitBinder || kind == ``Parser.Term.implicitBinder ||
        kind == ``Parser.Term.strictImplicitBinder then
      args[1]?.map (binderSyntaxBindsName · name) |>.getD false
    else if kind == ``Parser.Term.instBinder then
      args[1]?.map (binderSyntaxBindsName · name) |>.getD false
    else
      args.any (binderSyntaxBindsName · name)
  | _ => false

/-- Return `true` iff a `letDecl` / `haveDecl` node binds `name` in its LHS pattern/identifier. -/
private partial def letOrHaveDeclBindsName (decl : Syntax) (name : String) : Bool :=
  match decl with
  | .node _ kind args =>
    if kind == ``Parser.Term.letIdDecl || kind == ``Parser.Term.letPatDecl ||
        kind == ``Parser.Term.letEqnsDecl then
      args[0]?.map (binderSyntaxBindsName · name) |>.getD false
    else
      args[0]?.map (letOrHaveDeclBindsName · name) |>.getD false
  | _ => false

mutual
private partial def collectInheritedInBinderType (source oldShort newShort : String)
    (constUsageRanges : Std.HashSet (Nat × Nat)) (existingStarts : Std.HashSet Nat)
    (binder : Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
  match binder with
  | .node _ kind args =>
    if kind == ``Parser.Term.explicitBinder || kind == ``Parser.Term.implicitBinder ||
        kind == ``Parser.Term.strictImplicitBinder then
      let acc := match args[2]? with | some ty => collectInheritedInExpr source oldShort newShort constUsageRanges existingStarts ty acc | none => acc
      match args[3]? with | some dv => collectInheritedInExpr source oldShort newShort constUsageRanges existingStarts dv acc | none => acc
    else if kind == ``Parser.Term.instBinder then
      match args[2]? with | some ty => collectInheritedInExpr source oldShort newShort constUsageRanges existingStarts ty acc | none => acc
    else if kind == ``Parser.Term.typeAscription then
      match args[3]? with | some ty => collectInheritedInExpr source oldShort newShort constUsageRanges existingStarts ty acc | none => acc
    else acc
  | _ => acc

private partial def collectInheritedInBinderList (source oldShort newShort : String)
    (constUsageRanges : Std.HashSet (Nat × Nat)) (existingStarts : Std.HashSet Nat)
    (binders : Array Syntax) (acc : Array ByteEdit) : Bool × Array ByteEdit :=
  binders.foldl (init := (false, acc)) fun (shadowed, cur) b =>
    if shadowed then (true, cur)
    else
      let cur := collectInheritedInBinderType source oldShort newShort constUsageRanges existingStarts b cur
      if binderSyntaxBindsName b oldShort then (true, cur)
      else (false, cur)

private partial def collectInheritedInExpr (source oldShort newShort : String)
    (constUsageRanges : Std.HashSet (Nat × Nat)) (existingStarts : Std.HashSet Nat)
    (stx : Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
  let go := collectInheritedInExpr source oldShort newShort constUsageRanges existingStarts
  let goBType := collectInheritedInBinderType source oldShort newShort constUsageRanges existingStarts
  let goBList := collectInheritedInBinderList source oldShort newShort constUsageRanges existingStarts
  match stx with
  | .ident (.original _ s _ e) _ val _ =>
    match val.eraseMacroScopes with
    | .str .anonymous rawName =>
      if rawName == oldShort && String.Pos.Raw.extract source s e == oldShort &&
          !constUsageRanges.contains (s.byteIdx, e.byteIdx) &&
          !existingStarts.contains s.byteIdx then
        acc.push { startByte := s.byteIdx, endByte := e.byteIdx, replacement := newShort }
      else acc
    | _ => acc
  | .node _ kind args =>
    if kind == ``Parser.Term.namedArgument then
      match args[3]? with | some v => go v acc | none => acc
    else if kind == ``Parser.Term.structInstField then
      args.extract 1 args.size |>.foldl (fun cur c => go c cur) acc
    else if kind == ``Parser.Term.proj then
      match args[0]? with | some r => go r acc | none => acc
    else if kind == ``Parser.Term.depArrow then
      let b := args[0]?.getD Syntax.missing
      let acc := goBType b acc
      if binderSyntaxBindsName b oldShort then acc
      else match args[2]? with | some cod => go cod acc | none => acc
    else if kind == ``Parser.Term.forall then
      let binders := args[1]?.map Syntax.getArgs |>.getD #[]
      let (shadowed, acc) := goBList binders acc
      let acc := match args[2]? with | some ty => go ty acc | none => acc
      if shadowed then acc
      else match args[4]? with | some body => go body acc | none => acc
    else if kind == ``Parser.Term.fun then
      match args[1]? with
      | some fnBody =>
        if fnBody.getKind == ``Parser.Term.basicFun then
          let fArgs := fnBody.getArgs
          let binders := fArgs[0]?.map Syntax.getArgs |>.getD #[]
          let (shadowed, acc) := goBList binders acc
          let acc := match fArgs[1]? with | some ty => go ty acc | none => acc
          if shadowed then acc
          else match fArgs[3]? with | some body => go body acc | none => acc
        else go fnBody acc
      | none => acc
    else if kind == ``Parser.Term.matchAlt then
      let patsBind := args[1]?.map (binderSyntaxBindsName · oldShort) |>.getD false
      if patsBind then acc
      else match args[3]? with | some rhs => go rhs acc | none => acc
    else if kind == ``Parser.Term.let || kind == ``Parser.Term.have then
      -- `[0]="let"|"have"`, `[1]=letConfig`, `[2]=letDecl`, `[3..]=body`
      let decl := args[2]?.getD Syntax.missing
      let dArgs := decl.getArgs
      let inner := if dArgs.size == 1 then dArgs[0]! else decl
      let iArgs := inner.getArgs
      let acc :=
        if inner.getKind == ``Parser.Term.letIdDecl then
          let binders := iArgs[1]?.map Syntax.getArgs |>.getD #[]
          let (bShadowed, acc) := goBList binders acc
          if bShadowed then acc
          else
            let acc := match iArgs[2]? with | some ty => go ty acc | none => acc
            match iArgs[4]? with | some rhs => go rhs acc | none => acc
        else if inner.getKind == ``Parser.Term.letPatDecl then
          -- `[0]=pat, [1]=optMatchFallback, [2]=optTypeSpec, [3]=":=", [4]=rhs`
          let acc := match iArgs[2]? with | some ty => go ty acc | none => acc
          match iArgs[4]? with | some rhs => go rhs acc | none => acc
        else if inner.getKind == ``Parser.Term.letEqnsDecl then
          let binders := iArgs[1]?.map Syntax.getArgs |>.getD #[]
          let (bShadowed, acc) := goBList binders acc
          if bShadowed then acc
          else
            let acc := match iArgs[2]? with | some ty => go ty acc | none => acc
            match iArgs[3]? with | some alts => go alts acc | none => acc
        else acc
      if letOrHaveDeclBindsName decl oldShort then acc
      else args.extract 3 args.size |>.foldl (fun cur c => go c cur) acc
    else if kind == ``Parser.Term.do || kind == ``Parser.Term.byTactic || kind == ``Parser.Term.letrec then
      acc
    else if kind == `termDepIfThenElse then
      -- `if h : cond then t else e`
      let acc := match args[3]? with | some cond => go cond acc | none => acc
      if args[1]?.map (binderSyntaxBindsName · oldShort) |>.getD false then acc
      else
        let acc := match args[5]? with | some t => go t acc | none => acc
        match args[7]? with | some e => go e acc | none => acc
    else if kind == `«term∃_,_» then
      let binders := args[1]?.map Syntax.getArgs |>.getD #[]
      let (shadowed, acc) := goBList binders acc
      if shadowed then acc
      else match args[3]? with | some body => go body acc | none => acc
    else if kind == `«term{_:_//_}» then
      let acc := match args[3]? with | some ty => go ty acc | none => acc
      if args[1]?.map (binderSyntaxBindsName · oldShort) |>.getD false then acc
      else match args[5]? with | some body => go body acc | none => acc
    else
      args.foldl (fun cur c => go c cur) acc
  | _ => acc
end

private def collectInheritedInDeclSig (source oldShort newShort : String)
    (constUsageRanges : Std.HashSet (Nat × Nat)) (existingStarts : Std.HashSet Nat)
    (declSig : Syntax) (acc : Array ByteEdit) : Bool × Array ByteEdit :=
  let sigArgs := declSig.getArgs
  let binders := sigArgs[0]?.map Syntax.getArgs |>.getD #[]
  let (shadowed, acc) :=
    collectInheritedInBinderList source oldShort newShort constUsageRanges existingStarts binders acc
  if shadowed then (true, acc)
  else
    let acc :=
      match sigArgs[1]? with
      | some ty => collectInheritedInExpr source oldShort newShort constUsageRanges existingStarts ty acc
      | none => acc
    (false, acc)

/-- Collect byte edits for bare inherited-field references (`oldShort`) inside `structFields` of
    child `structure`/`class` declarations in `entry` that `extends` `parentStructName` (verified via
    `Lean.findField? entryEnv childStruct oldShort.toName == some parentStructName`). -/
private def collectInheritedStructFieldEdits (entry : LoadedModuleIlean) (entryEnv : Environment)
    (source : String) (fileMap : FileMap) (parentStructName : Name)
    (oldShort newShort : String) (existingEdits : Array ByteEdit) : IO (Array ByteEdit) := do
  let entryMod := entry.ilean.module.toString
  let mut childDefLines : Std.HashSet Nat := {}
  for (ident, refInfo) in entry.ilean.references do
    match ident with
    | .const modName constName =>
      if modName == entryMod then
        if let some defLoc := refInfo.definition? then
          let childName := constName.toName
          if childName != parentStructName &&
              (Lean.getStructureInfo? entryEnv childName).isSome &&
              Lean.findField? entryEnv childName oldShort.toName == some parentStructName then
            childDefLines := childDefLines.insert defLoc.range.start.line
    | .fvar _ _ => pure ()
  if childDefLines.isEmpty then
    return #[]
  let cmds ← parseFileCommandsCached entryEnv source entry.sourcePath
  let constUsageRanges := collectConstUsageRanges entry.ilean fileMap none
  let existingStarts : Std.HashSet Nat :=
    existingEdits.foldl (init := {}) fun s e => s.insert e.startByte
  let goExpr := collectInheritedInExpr source oldShort newShort constUsageRanges existingStarts
  let goSig := collectInheritedInDeclSig source oldShort newShort constUsageRanges existingStarts
  let rec collectInStructFields (stx : Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
    match stx with
    | .node _ kind args =>
      if kind == ``Parser.Command.structSimpleBinder then
        let (shadowed, acc) := match args[2]? with | some sig => goSig sig acc | none => (false, acc)
        if shadowed then acc
        else match args[3]? with | some dv => goExpr dv acc | none => acc
      else if kind == ``Parser.Command.structExplicitBinder then
        let (shadowed, acc) := match args[3]? with | some sig => goSig sig acc | none => (false, acc)
        if shadowed then acc
        else match args[4]? with | some dv => goExpr dv acc | none => acc
      else if kind == ``Parser.Command.structImplicitBinder || kind == ``Parser.Command.structInstBinder then
        let (_, acc) := match args[3]? with | some sig => goSig sig acc | none => (false, acc)
        acc
      else
        args.attach.foldl (fun cur ⟨c, _⟩ => collectInStructFields c cur) acc
    | _ => acc
  termination_by sizeOf stx
  decreasing_by
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf; omega
  let rec findStructFields (stx : Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
    match stx with
    | .node _ kind args =>
      if kind == ``Parser.Command.structFields then collectInStructFields stx acc
      else args.attach.foldl (fun cur ⟨c, _⟩ => findStructFields c cur) acc
    | _ => acc
  termination_by sizeOf stx
  decreasing_by
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf; omega
  let rec walkCmds (stx : Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
    match stx with
    | .node _ kind args =>
      if kind == ``Parser.Command.structure then
        let declIdLine? :=
          args[1]?.bind (·.getPos?) |>.map fun pos => (fileMap.toPosition pos).line - 1
        let isMatchingChild :=
          match declIdLine? with
          | some ln => childDefLines.contains ln
          | none => false
        if isMatchingChild then
          let headerBinders := args[2]?.bind (·.getArgs[0]?) |>.map Syntax.getArgs |>.getD #[]
          let headerShadows := headerBinders.any (binderSyntaxBindsName · oldShort)
          if headerShadows then acc
          else match args[4]? with | some body => findStructFields body acc | none => acc
        else acc
      else
        args.attach.foldl (fun cur ⟨c, _⟩ => walkCmds c cur) acc
    | _ => acc
  termination_by sizeOf stx
  decreasing_by
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf; omega
  return cmds.foldl (fun acc cmd => walkCmds cmd acc) #[]

/-- Collect byte edits for child-constant locations `(location, suffixLen)` where `suffixLen ≥ 1`
    is the number of dot-components after `targetConst` in the child's full constant name, replacing
    ONLY the component at index `parts.length - 1 - suffixLen` (preventing corruption of same-named
    ancestor or child components like `Expr.Expr.val` or `Foo.Foo`). -/
def collectChildEditsFromLocations (environment : Environment) (source : String) (fileMap : FileMap)
    (locations : Array (Lsp.RefInfo.Location × Nat)) (oldShort newShort : String) : Array ByteEdit :=
  locations.foldl (init := #[]) fun edits (location, suffixLen) =>
    let (startByte, endByte) := locationToByteRange fileMap location
    if startByte < endByte && endByte ≤ source.utf8ByteSize then
      let slice := String.Pos.Raw.extract source ⟨startByte⟩ ⟨endByte⟩
      if !isDottedIdentifierSlice environment slice then edits
      else
        let parts := slice.splitOn "."
        if parts.length > suffixLen then
          let targetIdx := parts.length - 1 - suffixLen
          match componentByteEdit? startByte slice targetIdx oldShort newShort with
          | some edit => edits.push edit
          | none => edits
        else edits
    else edits

/-- Collect all cross-file `FileRenamePlan`s for renaming global constant `targetModule`/`targetConst`. -/
def collectGlobalRenamePlans (ileans : Array LoadedModuleIlean)
    (targetModule targetConst oldShort newShort : String) : IO (Array FileRenamePlan) := do
  let mut plans : Array FileRenamePlan := #[]
  let isPrivateTarget := isPrivateTargetInIleans ileans targetModule targetConst
  let ctorOpt ← structureCtorForField? targetModule targetConst oldShort isPrivateTarget
  let isStructField := ctorOpt.isSome
  let targetPartsLen := (targetConst.splitOn ".").length
  for entry in ileans do
    let entryMod := entry.ilean.module.toString
    if isPrivateTarget && entryMod != targetModule then
      continue
    let shadowedByLocal :=
      !isPrivateTarget && entryMod != targetModule &&
      (moduleDefinesPrivateConst ileans entryMod targetConst ||
       moduleDefinesPublicConst ileans entryMod targetConst)
    let mut directLocs : Array Lsp.RefInfo.Location := #[]
    let mut childLocs : Array (Lsp.RefInfo.Location × Nat) := #[]
    for (ident, refInfo) in entry.ilean.references do
      match ident with
      | .const modName constName =>
        if modName == targetModule && matchesIleanConstName constName targetModule targetConst then
          if let some defLoc := refInfo.definition? then directLocs := directLocs.push defLoc
          directLocs := directLocs ++ refInfo.usages
        else if isChildOfIleanConstName constName modName targetConst &&
            (if isPrivateTarget then
               modName == targetModule && constName.startsWith s!"_private.{targetModule}.0."
             else
               modName == targetModule ||
                 (!moduleDefinesPublicConst ileans modName targetConst &&
                   (!constName.startsWith s!"_private.{modName}.0." ||
                     !moduleDefinesPrivateConst ileans modName targetConst))) then
          let privPrefix := s!"_private.{modName}.0."
          let userChild :=
            if constName.startsWith privPrefix then (constName.drop privPrefix.length).toString
            else constName
          let suffixLen := (userChild.splitOn ".").length - targetPartsLen
          if suffixLen > 0 then
            if let some defLoc := refInfo.definition? then childLocs := childLocs.push (defLoc, suffixLen)
            for u in refInfo.usages do childLocs := childLocs.push (u, suffixLen)
      | .fvar _ _ => pure ()
    let source ← IO.FS.readFile entry.sourcePath
    let hasQuotCandidate := !shadowedByLocal && source.contains '`' && (source.splitOn targetConst).length > 1
    let hasKindCandidate := !shadowedByLocal && (source.splitOn "kind").length > 1 && (source.splitOn oldShort).length > 1
    let hasNsCandidate :=
      !shadowedByLocal &&
      (source.splitOn oldShort).length > 1 &&
      ((source.splitOn "namespace").length > 1 || (source.splitOn "open").length > 1 ||
       (source.splitOn "export").length > 1)
    let hasExtendsCandidate :=
      isStructField && (source.splitOn "extends").length > 1 && (source.splitOn oldShort).length > 1
    if !directLocs.isEmpty || !childLocs.isEmpty || hasQuotCandidate || hasKindCandidate || hasNsCandidate || hasExtendsCandidate then
      let fileMap := FileMap.ofString source
      let entryEnv ← loadModuleEnvironmentCached entryMod
      let importsTarget := entryMod == targetModule || entryEnv.header.moduleNames.contains targetModule.toName
      let punnedRanges ←
        if !directLocs.isEmpty && (source.contains '{' || (source.splitOn "where").length > 1) then
          let cmds ← parseFileCommandsCached entryEnv source entry.sourcePath
          let rawPunned := collectPunnedStructFieldRanges cmds
          if isStructField then pure rawPunned
          else
            let constRanges := collectConstUsageRanges entry.ilean fileMap (some (targetModule, targetConst))
            pure (rawPunned.fold (init := ({} : Std.HashSet (Nat × Nat))) fun acc rng => if constRanges.contains rng then acc.insert rng else acc)
        else pure {}
      let directEdits := collectEditsFromLocations entryEnv source fileMap directLocs oldShort newShort false punnedRanges isStructField
      let childEdits :=
        if importsTarget then collectChildEditsFromLocations entryEnv source fileMap childLocs oldShort newShort
        else #[]
      let nsEdits ←
        if !importsTarget || shadowedByLocal || (!hasNsCandidate && childLocs.isEmpty && directLocs.isEmpty) then pure #[]
        else collectNamespaceCommandEdits entryEnv source entry.sourcePath targetConst oldShort newShort
      let quotEdits ←
        if !hasQuotCandidate then pure #[]
        else collectSyntaxQuotationEdits entryEnv source entry.sourcePath targetConst oldShort newShort
      let kindEdits ←
        if !importsTarget || !hasKindCandidate then pure #[]
        else collectKindAttrEditsInSource entryEnv source entry.sourcePath targetConst oldShort newShort
      let preInheritedEdits := directEdits ++ childEdits ++ nsEdits ++ quotEdits ++ kindEdits
      let inheritedFieldEdits ←
        match ctorOpt with
        | some (parentStructName, _) =>
          if importsTarget && hasExtendsCandidate then
            collectInheritedStructFieldEdits entry entryEnv source fileMap parentStructName oldShort newShort preInheritedEdits
          else pure #[]
        | none => pure #[]
      let allEdits := preInheritedEdits ++ inheritedFieldEdits
      if !allEdits.isEmpty then
        plans := plans.push { filePath := entry.sourcePath, edits := allEdits }
  if let some (_, ctorConst) := ctorOpt then
    let ctorArgPlans ← collectNamedArgCallPlans ileans targetModule ctorConst oldShort newShort
    plans := plans ++ ctorArgPlans
  return plans

/-- One `FVarId`-grouped local binder with its definition span and all semantic usage spans. -/
structure LocalFVarGroup where
  name : String
  defLine : Nat
  defStart : Nat
  defEnd : Nat
  usages : Array (Nat × Nat)

/-- Parse TSV lines emitted by `queryLocalFVarsViaLean` into `Array LocalFVarGroup` restricted to
    `[declStartLine..declEndLine]` (skipping any lines inside `excludedChildRanges`), attaching any
    in-range `ORPHAN` tactic-copied usages (e.g. `if h :` hypotheses referenced inside `decreasing_by`)
    to the nearest preceding `LocalFVarGroup` by exact UTF-8 byte offset (`g.defStart ≤ uStart`). -/
def parseLocalFVarOutput (output : String) (declStartLine declEndLine : Nat)
    (excludedChildRanges : Array (Nat × Nat) := #[]) : Array LocalFVarGroup :=
  let inExcludedChild (ln : Nat) : Bool :=
    excludedChildRanges.any fun (cStart, cEnd) => cStart ≤ ln && ln ≤ cEnd
  let (groups, orphans, _) :=
    (output.splitOn "\n").foldl
      (init := ((#[] : Array LocalFVarGroup), (#[] : Array (String × Nat × Nat × Nat)), false))
      fun (groups, orphans, keepUses) rawLine =>
        match rawLine.splitOn "\t" with
        | ["DEF", name, lineStr, startStr, endStr] =>
          match lineStr.toNat?, startStr.toNat?, endStr.toNat? with
          | some defLine, some defStart, some defEnd =>
            if declStartLine ≤ defLine && defLine ≤ declEndLine && !inExcludedChild defLine then
              (groups.push { name, defLine, defStart, defEnd, usages := #[] }, orphans, true)
            else
              (groups, orphans, false)
          | _, _, _ => (groups, orphans, false)
        | ["USE", startStr, endStr] =>
          if keepUses then
            match startStr.toNat?, endStr.toNat? with
            | some uStart, some uEnd =>
              if h : groups.size > 0 then
                let lastIdx := groups.size - 1
                let last := groups[lastIdx]'(by omega)
                (groups.set lastIdx { last with usages := last.usages.push (uStart, uEnd) } (by omega), orphans, true)
              else (groups, orphans, false)
            | _, _ => (groups, orphans, keepUses)
          else (groups, orphans, false)
        | ["ORPHAN", name, lineStr, startStr, endStr] =>
          match lineStr.toNat?, startStr.toNat?, endStr.toNat? with
          | some uLine, some uStart, some uEnd =>
            if declStartLine ≤ uLine && uLine ≤ declEndLine && !inExcludedChild uLine then
              (groups, orphans.push (name, uLine, uStart, uEnd), keepUses)
            else (groups, orphans, keepUses)
          | _, _, _ => (groups, orphans, keepUses)
        | "DEF" :: _ => (groups, orphans, false)
        | _ => (groups, orphans, keepUses)
  let sortedOrphans := orphans.toList.mergeSort (fun a b => a.2.2.1 ≤ b.2.2.1)
  sortedOrphans.foldl (init := groups) fun acc (orphanName, uLine, uStart, uEnd) =>
    let matchingIndices :=
      (List.range acc.size).filter fun idx =>
        if h : idx < acc.size then (acc[idx]'h).name == orphanName else false
    if matchingIndices.isEmpty then
      acc.push { name := orphanName, defLine := uLine, defStart := uStart, defEnd := uEnd, usages := #[] }
    else
      -- Attach only to the nearest preceding binder (`defStart ≤ uStart` with maximal `defStart`).
      let best := matchingIndices.foldl (init := (none : Option (Nat × Nat))) fun cur idx =>
        if h : idx < acc.size then
          let dStart := (acc[idx]'h).defStart
          if dStart ≤ uStart then
            match cur with
            | none => some (idx, dStart)
            | some (_, bestStart) => if dStart > bestStart then some (idx, dStart) else cur
          else cur
        else cur
      match best.map Prod.fst with
      | some idx =>
        if h : idx < acc.size then
          let g := acc[idx]'h
          acc.set idx { g with usages := g.usages.push (uStart, uEnd) } h
        else acc
      | none => acc

/-- Escape a string for safe interpolation inside a Lean double-quoted string literal. -/
def escapeLeanStringLiteral (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"' => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | other => acc.push other

/-- Per-process cache mapping `filePath` to the full-file TSV emitted by `queryLocalFVarsViaLean`,
    so `--batch` renames touching dozens/hundreds of locals in one file elaborate it only once. -/
initialize localFVarFileCache : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

/-- Query Lean's elaborator (in a zero-`unsafe` subprocess with full notation/macro initializers,
    cached once per `filePath`) for all `FVarId`-grouped local binders inside
    `[declStartLine..declEndLine]` of `filePath`. -/
def queryLocalFVarsViaLean (filePath : String) (moduleName : Name)
    (declStartLine declEndLine : Nat)
    (excludedChildRanges : Array (Nat × Nat) := #[]) : IO (Except String (Array LocalFVarGroup)) := do
  let cache ← localFVarFileCache.get
  if let some cachedOutput := cache[filePath]? then
    return .ok (parseLocalFVarOutput cachedOutput declStartLine declEndLine excludedChildRanges)
  let searchPaths ← discoverLeanSearchPaths
  let searchListLiteral :=
    "[" ++ String.intercalate ", " (searchPaths.map fun p => s!"⟨\"{escapeLeanStringLiteral p.toString}\"⟩") ++ "]"
  let escapedFilePath := escapeLeanStringLiteral filePath
  let script :=
    "import Lean.Elab.Frontend\nimport Lean.Server.References\nopen Lean\n" ++
    "unsafe def mainCheck : IO Unit := do\n" ++
    "  Lean.enableInitializersExecution\n" ++
    "  let cur ← Lean.searchPathRef.get\n" ++
    s!"  Lean.searchPathRef.set ({searchListLiteral} ++ cur)\n" ++
    s!"  let source ← IO.FS.readFile \"{escapedFilePath}\"\n" ++
    "  let fileMap := FileMap.ofString source\n" ++
    s!"  let inputCtx := Parser.mkInputContext source \"{escapedFilePath}\"\n" ++
    "  let opts := ({} : Options).setBool `Elab.async false\n" ++
    "  let (header, parserState, messages) ← Parser.parseHeader inputCtx\n" ++
    "  let (env, messages) ← Elab.processHeader header opts messages inputCtx\n" ++
    s!"  let env := env.setMainModule `{moduleName}\n" ++
    "  let cmdState := { Elab.Command.mkState env messages opts with infoState := { enabled := true } }\n" ++
    "  let st ← Elab.IO.processCommands inputCtx parserState cmdState\n" ++
    "  let refs := Server.findModuleRefs fileMap st.commandState.infoState.trees.toArray (localVars := true)\n" ++
    "  let mut emittedDefs : Std.HashSet (Nat × Nat) := {}\n" ++
    "  for (ident, info) in refs do\n" ++
    "    match ident with\n" ++
    "    | .fvar _ _ =>\n" ++
    "      if let some d := info.definition then\n" ++
    "        let ds := (fileMap.lspPosToUtf8Pos d.range.start).byteIdx\n" ++
    "        let de := (fileMap.lspPosToUtf8Pos d.range.end).byteIdx\n" ++
    "        if ds < de && de ≤ source.utf8ByteSize then\n" ++
    "          emittedDefs := emittedDefs.insert (ds, de)\n" ++
    "    | .const _ _ => pure ()\n" ++
    "  let recoveredBindersRef ← IO.mkRef ({} : Std.HashMap FVarId (Nat × Nat × Nat × String))\n" ++
    "  let fvarUsesRef ← IO.mkRef ({} : Std.HashMap FVarId (Std.HashSet (Nat × Nat)))\n" ++
    "  let tacticBindersRef ← IO.mkRef ({} : Std.HashMap (Nat × Nat) (Nat × String))\n" ++
    "  for tree in st.commandState.infoState.trees do\n" ++
    "    tree.visitM' (postNode := fun _ info _ => do\n" ++
    "      match info with\n" ++
    "      | .ofTermInfo ti =>\n" ++
    "        match ti.expr with\n" ++
    "        | .fvar fid =>\n" ++
    "          if ti.stx.isIdent then\n" ++
    "            if let some sp := ti.stx.getPos? (canonicalOnly := true) then\n" ++
    "              if let some ep := ti.stx.getTailPos? (canonicalOnly := true) then\n" ++
    "                let s := sp.byteIdx; let e := ep.byteIdx\n" ++
    "                if s < e && e ≤ source.utf8ByteSize then\n" ++
    "                  let txt := String.Pos.Raw.extract source ⟨s⟩ ⟨e⟩\n" ++
    "                  if txt != \"_\" then\n" ++
    "                    if ti.isBinder then\n" ++
    "                      if !emittedDefs.contains (s, e) then\n" ++
    "                        let ln := (fileMap.toPosition sp).line\n" ++
    "                        recoveredBindersRef.modify fun m => m.insert fid (ln, s, e, txt)\n" ++
    "                    else\n" ++
    "                      fvarUsesRef.modify fun m =>\n" ++
    "                        let cur := m.getD fid {}\n" ++
    "                        m.insert fid (cur.insert (s, e))\n" ++
    "        | _ => pure ()\n" ++
    "      | .ofTacticInfo ti =>\n" ++
    "        if ti.stx.getKind == ``Lean.Parser.Tactic.injection then\n" ++
    "          if let some withNode := ti.stx.getArgs[2]? then\n" ++
    "            if let some idList := withNode.getArgs[1]? then\n" ++
    "              for idStx in idList.getArgs do\n" ++
    "                if idStx.isIdent then\n" ++
    "                  if let some sp := idStx.getPos? (canonicalOnly := true) then\n" ++
    "                    if let some ep := idStx.getTailPos? (canonicalOnly := true) then\n" ++
    "                      let s := sp.byteIdx; let e := ep.byteIdx\n" ++
    "                      if s < e && e ≤ source.utf8ByteSize && !emittedDefs.contains (s, e) then\n" ++
    "                        let txt := String.Pos.Raw.extract source ⟨s⟩ ⟨e⟩\n" ++
    "                        if txt != \"_\" then\n" ++
    "                          let ln := (fileMap.toPosition sp).line\n" ++
    "                          tacticBindersRef.modify fun m => m.insert (s, e) (ln, txt)\n" ++
    "      | _ => pure ())\n" ++
    "  let recoveredBinders ← recoveredBindersRef.get\n" ++
    "  let fvarUses ← fvarUsesRef.get\n" ++
    "  let tacticBinders ← tacticBindersRef.get\n" ++
    "  let mut recoveredUseSpans : Std.HashSet (Nat × Nat) := {}\n" ++
    "  for ((ds, de), (dLine, name)) in tacticBinders do\n" ++
    "    IO.println s!\"DEF\\t{name}\\t{dLine}\\t{ds}\\t{de}\"\n" ++
    "  for (fid, (dLine, ds, de, name)) in recoveredBinders do\n" ++
    "    IO.println s!\"DEF\\t{name}\\t{dLine}\\t{ds}\\t{de}\"\n" ++
    "    for (us, ue) in fvarUses.getD fid {} do\n" ++
    "      if (us, ue) != (ds, de) && String.Pos.Raw.extract source ⟨us⟩ ⟨ue⟩ == name then\n" ++
    "        recoveredUseSpans := recoveredUseSpans.insert (us, ue)\n" ++
    "        IO.println s!\"USE\\t{us}\\t{ue}\"\n" ++
    "  for (ident, info) in refs do\n" ++
    "    match ident with\n" ++
    "    | .fvar _ _ =>\n" ++
    "      if let some d := info.definition then\n" ++
    "        let dLine := d.range.start.line + 1\n" ++
    "        let ds := (fileMap.lspPosToUtf8Pos d.range.start).byteIdx\n" ++
    "        let de := (fileMap.lspPosToUtf8Pos d.range.end).byteIdx\n" ++
    "        if ds < de && de ≤ source.utf8ByteSize then\n" ++
    "          let name := String.Pos.Raw.extract source ⟨ds⟩ ⟨de⟩\n" ++
    "          IO.println s!\"DEF\\t{name}\\t{dLine}\\t{ds}\\t{de}\"\n" ++
    "          for u in info.usages do\n" ++
    "            let us := (fileMap.lspPosToUtf8Pos u.range.start).byteIdx\n" ++
    "            let ue := (fileMap.lspPosToUtf8Pos u.range.end).byteIdx\n" ++
    "            if us < ue && ue ≤ source.utf8ByteSize && !recoveredUseSpans.contains (us, ue) then\n" ++
    "              let uText := String.Pos.Raw.extract source ⟨us⟩ ⟨ue⟩\n" ++
    "              if uText == name then\n" ++
    "                IO.println s!\"USE\\t{us}\\t{ue}\"\n" ++
    "              else\n" ++
    "                let uLine := u.range.start.line + 1\n" ++
    "                IO.println s!\"ORPHAN\\t{uText}\\t{uLine}\\t{us}\\t{ue}\"\n" ++
    "      else\n" ++
    "        for u in info.usages do\n" ++
    "          let uLine := u.range.start.line + 1\n" ++
    "          let us := (fileMap.lspPosToUtf8Pos u.range.start).byteIdx\n" ++
    "          let ue := (fileMap.lspPosToUtf8Pos u.range.end).byteIdx\n" ++
    "          if us < ue && ue ≤ source.utf8ByteSize && !recoveredUseSpans.contains (us, ue) then\n" ++
    "            let uName := String.Pos.Raw.extract source ⟨us⟩ ⟨ue⟩\n" ++
    "            IO.println s!\"ORPHAN\\t{uName}\\t{uLine}\\t{us}\\t{ue}\"\n" ++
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
  localFVarFileCache.modify fun m => m.insert filePath stdout
  return .ok (parseLocalFVarOutput stdout declStartLine declEndLine excludedChildRanges)

/-- Filter mode for local binder lookup inside a declaration:
    - `.unique`: require a single matching binder (error on shadowing)
    - `.atLine line`: select the binder defined on `line` (`@<line>`)
    - `.all`: select all shadowed binders of `oldLocal` inside the declaration (`@*`) -/
inductive LocalLineFilter where
  | unique
  | atLine (line : Nat)
  | all
  deriving DecidableEq, Repr

/-- Select the matching `LocalFVarGroup`(s) for `oldLocal` under `lineFilter`, rejecting
    ambiguous shadowed binders under `.unique` with an explicit `@<line>` / `@*` suggestion. -/
def selectLocalGroups (groups : Array LocalFVarGroup) (oldLocal : String)
    (lineFilter : LocalLineFilter) (filePath : String) : Except String (Array LocalFVarGroup) :=
  let matching := groups.filter fun group =>
    group.name == oldLocal &&
      (match lineFilter with | .unique | .all => true | .atLine l => group.defLine == l)
  if matching.size == 0 then
    .error s!"Local variable/parameter `{oldLocal}` not found in `{filePath}`."
  else if matching.size == 1 || lineFilter == .all then
    .ok matching
  else
    let lines := String.intercalate ", " (matching.toList.map fun g => s!"{oldLocal}@{g.defLine}")
    .error s!"Ambiguous shadowed local `{oldLocal}` in `{filePath}`; disambiguate with `{oldLocal}@*` or one of: {lines}"

/-- Collect `ReferenceSite`s for a local parameter/variable. -/
def collectLocalReferenceSites (filePath : String) (moduleName : Name)
    (declStartLine declEndLine : Nat) (oldLocal : String)
    (lineFilter : LocalLineFilter) (excludedChildRanges : Array (Nat × Nat) := #[]) :
    IO (Except String (Array ReferenceSite)) := do
  match ← queryLocalFVarsViaLean filePath moduleName declStartLine declEndLine excludedChildRanges with
  | .error msg => return .error msg
  | .ok groups =>
    match selectLocalGroups groups oldLocal lineFilter filePath with
    | .error msg => return .error msg
    | .ok selected =>
      let source ← IO.FS.readFile filePath
      let fileMap := FileMap.ofString source
      let all := selected.foldl (init := #[]) fun outer group =>
        let defPos := fileMap.toPosition ⟨group.defStart⟩
        let withDef := outer.push ({ filePath, line := defPos.line, column := defPos.column, isDefinition := true, text := oldLocal } : ReferenceSite)
        group.usages.foldl (init := withDef) fun acc (uStart, _) =>
          let pos := fileMap.toPosition ⟨uStart⟩
          acc.push { filePath, line := pos.line, column := pos.column, isDefinition := false, text := oldLocal }
      return .ok all

/-- Collect parameter-name edits inside `@[specialize ...]` / `@[nospecialize ...]` attributes of the
    exact declaration (top-level `Command.declaration` or `where`-helper `Term.letRecDecl`) whose
    header starts at `declStartLine` using Lean's real `Parser.parseCommand` AST. -/
def collectSpecializeAttrEdits (environment : Environment) (source filePath : String)
    (declStartLine : Nat) (oldLocal newLocal : String) : IO (Array ByteEdit) := do
  if (source.splitOn "specialize").length ≤ 1 then
    return #[]
  let fileMap := FileMap.ofString source
  let cmds ← parseFileCommandsCached environment source filePath
  let collectIdentList (idents : Array Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
    idents.foldl (init := acc) fun current identStx =>
      match identStx with
      | .ident (.original _ startPos _ endPos) _ _ _ =>
        if String.Pos.Raw.extract source startPos endPos == oldLocal then
          current.push { startByte := startPos.byteIdx, endByte := endPos.byteIdx, replacement := newLocal }
        else current
      | _ => current
  let rec walkAttrs : Syntax → Array ByteEdit → Array ByteEdit
    | .node _ kind args, acc =>
      let acc' :=
        if kind == ``Parser.Attr.specialize then
          match args[1]? with
          | some identsNode => collectIdentList identsNode.getArgs acc
          | none => acc
        else if kind == ``Parser.Attr.simple then
          match args[0]?, args[1]? with
          | some (Syntax.ident _ _ attrName _), some identsNode =>
            if attrName == `nospecialize then collectIdentList identsNode.getArgs acc else acc
          | _, _ => acc
        else acc
      args.foldl (fun current child => walkAttrs child current) acc'
    | _, acc => acc
  let nodeStartsAtDeclLine (stx : Syntax) : Bool :=
    match stx.getPos? with
    | some sPos => (fileMap.toPosition sPos).line == declStartLine
    | none => false
  let rec walkDecl : Syntax → Array ByteEdit → Array ByteEdit
    | stx@(.node _ kind args), acc =>
      let acc' :=
        if kind == ``Parser.Command.declaration then
          match args[0]?, args[1]? with
          | some mods, some declBody =>
            if nodeStartsAtDeclLine stx || nodeStartsAtDeclLine declBody then walkAttrs mods acc else acc
          | _, _ => acc
        else if kind == ``Parser.Term.letRecDecl then
          match args[1]?, args[2]? with
          | some attrs, some letDecl =>
            if nodeStartsAtDeclLine stx || nodeStartsAtDeclLine letDecl then walkAttrs attrs acc else acc
          | _, _ => acc
        else acc
      args.foldl (fun current child => walkDecl child current) acc'
    | _, acc => acc
  return cmds.foldl (fun acc cmd => walkDecl cmd acc) #[]

/-- Collect cross-file `FileRenamePlan`s for standalone `attribute [specialize oldLocal] parentConst`
    commands referencing `(parentMod, parentConst)` via Lean's `Parser.Command.attribute` AST. -/
def collectAttributeSpecializePlans (ileans : Array LoadedModuleIlean)
    (parentMod parentConst oldLocal newLocal : String) : IO (Array FileRenamePlan) := do
  let mut plans : Array FileRenamePlan := #[]
  let key : Lsp.RefIdent := .const parentMod parentConst
  let privKey : Lsp.RefIdent := .const parentMod s!"_private.{parentMod}.0.{parentConst}"
  for entry in ileans do
    let usages1 := match entry.ilean.references.get? key with | some info => info.usages | none => #[]
    let usages2 := match entry.ilean.references.get? privKey with | some info => info.usages | none => #[]
    let allUsages := usages1 ++ usages2
    if !allUsages.isEmpty then
      let source ← IO.FS.readFile entry.sourcePath
      if (source.splitOn "attribute").length > 1 && (source.splitOn "specialize").length > 1 &&
          (source.splitOn oldLocal).length > 1 then
        let fileMap := FileMap.ofString source
        let usageRanges := allUsages.map (locationToByteRange fileMap)
        let entryEnv ← loadModuleEnvironmentCached entry.ilean.module.toString
        let cmds ← parseFileCommandsCached entryEnv source entry.sourcePath
        let collectIdentList (idents : Array Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
          idents.foldl (init := acc) fun current identStx =>
            match identStx with
            | .ident (.original _ s _ e) _ _ _ =>
              if String.Pos.Raw.extract source s e == oldLocal then
                current.push { startByte := s.byteIdx, endByte := e.byteIdx, replacement := newLocal }
              else current
            | _ => current
        let rec walkAttrs : Syntax → Array ByteEdit → Array ByteEdit
          | .node _ kind args, acc =>
            let acc' :=
              if kind == ``Parser.Attr.specialize then
                match args[1]? with
                | some identsNode => collectIdentList identsNode.getArgs acc
                | none => acc
              else if kind == ``Parser.Attr.simple then
                match args[0]?, args[1]? with
                | some (Syntax.ident _ _ attrName _), some identsNode =>
                  if attrName == `nospecialize then collectIdentList identsNode.getArgs acc else acc
                | _, _ => acc
              else acc
            args.foldl (fun current child => walkAttrs child current) acc'
          | _, acc => acc
        let targetsMatch (targetsNode : Syntax) : Bool :=
          targetsNode.getArgs.any fun targetStx =>
            match targetStx.getPos?, targetStx.getTailPos? with
            | some s, some e => usageRanges.any fun (us, ue) => s.byteIdx ≤ us && ue == e.byteIdx
            | _, _ => false
        let rec walkCmd : Syntax → Array ByteEdit → Array ByteEdit
          | .node _ kind args, acc =>
            let acc' :=
              if kind == ``Parser.Command.attribute then
                match args[2]?, args[4]? with
                | some attrList, some targetsNode =>
                  if targetsMatch targetsNode then walkAttrs attrList acc else acc
                | _, _ => acc
              else acc
            args.foldl (fun current child => walkCmd child current) acc'
          | _, acc => acc
        let edits := cmds.foldl (fun acc cmd => walkCmd cmd acc) #[]
        if !edits.isEmpty then
          plans := plans.push { filePath := entry.sourcePath, edits }
  return plans

/-- Return `true` iff any selected local binder's `defStart..defEnd` falls inside the signature
    parameter telescope (`optDeclSig` or `letIdDecl` binders) of the declaration at `declStartLine`. -/
def hasSignatureParameterInDecl (environment : Environment) (source filePath : String)
    (declStartLine : Nat) (selected : Array LocalFVarGroup) : IO Bool := do
  let fileMap := FileMap.ofString source
  let cmds ← parseFileCommandsCached environment source filePath
  let sigContainsSelected (sigStx : Syntax) : Bool :=
    match sigStx.getPos?, sigStx.getTailPos? with
    | some sPos, some ePos =>
      selected.any fun g => sPos.byteIdx ≤ g.defStart && g.defEnd ≤ ePos.byteIdx
    | _, _ => false
  let nodeStartsAtDeclLine (stx : Syntax) : Bool :=
    match stx.getPos? with
    | some sPos => (fileMap.toPosition sPos).line == declStartLine
    | none => false
  let rec check : Syntax → Bool
    | stx@(.node _ kind args) =>
      let here :=
        if kind == ``Parser.Command.declaration then
          match args[1]? with
          | some declBody =>
            if nodeStartsAtDeclLine stx || nodeStartsAtDeclLine declBody then
              declBody.getArgs.any fun child =>
                (child.getKind == ``Parser.Command.declSig || child.getKind == ``Parser.Command.optDeclSig) &&
                  sigContainsSelected child
            else false
          | none => false
        else if kind == ``Parser.Term.letRecDecl then
          match args[2]? with
          | some letDecl =>
            if nodeStartsAtDeclLine stx || nodeStartsAtDeclLine letDecl then
              match letDecl.getArgs[0]? with
              | some letIdDecl =>
                (letIdDecl.getArgs[1]?.map sigContainsSelected |>.getD false) ||
                (letIdDecl.getArgs[2]?.map sigContainsSelected |>.getD false)
              | none => false
            else false
          | none => false
        else if kind == ``Parser.Command.ctor then
          if nodeStartsAtDeclLine stx || (args[3]?.map nodeStartsAtDeclLine |>.getD false) then
            match args[4]? with
            | some optSig => sigContainsSelected optSig
            | none => false
          else false
        else if kind == ``Parser.Command.structSimpleBinder then
          if nodeStartsAtDeclLine stx || (args[1]?.map nodeStartsAtDeclLine |>.getD false) then
            match args[2]? with
            | some optSig => sigContainsSelected optSig
            | none => false
          else false
        else false
      here || args.foldl (fun found child => found || check child) false
    | _ => false
  return cmds.any check

/-- Collect exact `FVarId`-scoped byte edits for renaming a local parameter/variable, rejecting
    shadowing ambiguity and local capture collisions (ignoring locals vacated in the same batch),
    expanding punned struct fields `{ oldLocal }` → `{ oldLocal := newLocal }`, and returning
    whether any renamed binder is an actual signature parameter of the owning declaration. -/
def collectLocalRenamePlan (filePath : String) (moduleName : Name)
    (declStartLine declEndLine : Nat) (oldLocal newLocal : String)
    (lineFilter : LocalLineFilter)
    (fileBatchLocals : Array (Nat × Nat × Array (Nat × Nat) × String × String × LocalLineFilter) := #[])
    (excludedChildRanges : Array (Nat × Nat) := #[])
    (constUsageRanges : Std.HashSet (Nat × Nat) := {}) :
    IO (Except String (FileRenamePlan × Bool)) := do
  match ← queryLocalFVarsViaLean filePath moduleName declStartLine declEndLine excludedChildRanges with
  | .error msg => return .error msg
  | .ok groups =>
    let matchesFilter (vName : String) (vf : LocalLineFilter) (g : LocalFVarGroup) : Bool :=
      vName == g.name &&
        (match vf with
         | .unique | .all => true
         | .atLine l => g.defLine == l)
    let scopeOwnsGroup (vs ve : Nat) (vExcl : Array (Nat × Nat)) (g : LocalFVarGroup) : Bool :=
      vs ≤ g.defLine && g.defLine ≤ ve &&
      !(vExcl.any fun (cs, ce) => cs ≤ g.defLine && g.defLine ≤ ce)
    let effectiveName (g : LocalFVarGroup) : String :=
      match fileBatchLocals.find? fun (vs, ve, vExcl, oldN, _, lf) =>
        scopeOwnsGroup vs ve vExcl g && matchesFilter oldN lf g with
      | some (_, _, _, _, newN, _) => newN
      | none => g.name
    match selectLocalGroups groups oldLocal lineFilter filePath with
    | .error msg => return .error msg
    | .ok selected =>
      let isSelectedGroup (g : LocalFVarGroup) : Bool :=
        selected.any fun sel => sel.defStart == g.defStart && sel.defEnd == g.defEnd
      if newLocal != oldLocal &&
          groups.any (fun g => !isSelectedGroup g && g.name != oldLocal && effectiveName g == newLocal) then
        return .error s!"Collision: local binder `{newLocal}` already exists in this declaration in `{filePath}`."
      if newLocal == oldLocal then
        return .ok ({ filePath, edits := #[] }, false)
      let source ← IO.FS.readFile filePath
      let fileMap := FileMap.ofString source
      if let some cachedOutput := (← localFVarFileCache.get)[filePath]? then
        let allGroups := parseLocalFVarOutput cachedOutput 0 1000000000 #[]
        let crossCapture := allGroups.any fun g =>
          if isSelectedGroup g || g.name == oldLocal || effectiveName g != newLocal then false
          else
            let capturedInChild := excludedChildRanges.any fun (cStart, cEnd) =>
              cStart ≤ g.defLine && g.defLine ≤ cEnd &&
                selected.any fun sel => sel.usages.any fun (uStart, _) =>
                  let uLine := (fileMap.toPosition ⟨uStart⟩).line
                  cStart ≤ uLine && uLine ≤ cEnd
            let capturesOuter :=
              selected.any (fun sel => g.defStart < sel.defStart) &&
              g.defLine ≤ declStartLine &&
              g.usages.any fun (uStart, _) =>
                let uLine := (fileMap.toPosition ⟨uStart⟩).line
                declStartLine ≤ uLine && uLine ≤ declEndLine
            capturedInChild || capturesOuter
        if crossCapture then
          return .error s!"Collision: renaming `{oldLocal}` to `{newLocal}` in `{filePath}` would capture a binder across a `where`/`let rec` boundary."
      let env ← loadModuleEnvironmentCached moduleName.toString
      let punnedRanges ←
        if (source.contains '{' || (source.splitOn "where").length > 1) && !constUsageRanges.isEmpty then
          let cmds ← parseFileCommandsCached env source filePath
          let rawPunned := collectPunnedStructFieldRanges cmds
          pure (rawPunned.fold (init := ({} : Std.HashSet (Nat × Nat))) fun acc rng => if constUsageRanges.contains rng then acc.insert rng else acc)
        else pure {}
      let fvarEdits := selected.foldl (init := #[]) fun outer group =>
        let defRepl :=
          if punnedRanges.contains (group.defStart, group.defEnd) then s!"{oldLocal} := {newLocal}"
          else newLocal
        let withDef := outer.push ({ startByte := group.defStart, endByte := group.defEnd, replacement := defRepl } : ByteEdit)
        group.usages.foldl (init := withDef) fun acc (uStart, uEnd) =>
          let repl :=
            if punnedRanges.contains (uStart, uEnd) then s!"{oldLocal} := {newLocal}"
            else newLocal
          acc.push { startByte := uStart, endByte := uEnd, replacement := repl }
      let isSigParam ← hasSignatureParameterInDecl env source filePath declStartLine selected
      let extraEdits ←
        if isSigParam && (source.splitOn "specialize").length > 1 then
          collectSpecializeAttrEdits env source filePath declStartLine oldLocal newLocal
        else pure #[]
      return .ok ({ filePath, edits := fvarEdits ++ extraEdits }, isSigParam)

/-- Collect `import <oldModule>` byte edits in `source` using Lean's real header parser. -/
def collectModuleImportEditsInSource (source filePath oldModule newModule : String) : IO (Array ByteEdit) := do
  let header ← parseFileHeader source filePath
  let rec walk : Syntax → Array ByteEdit → Array ByteEdit
    | .ident (.original _ startPos _ endPos) _ _ _, acc =>
      let slice := String.Pos.Raw.extract source startPos endPos
      if slice == oldModule then
        acc.push { startByte := startPos.byteIdx, endByte := endPos.byteIdx, replacement := newModule }
      else acc
    | .node _ _ args, acc => args.foldl (fun current child => walk child current) acc
    | _, acc => acc
  return walk header #[]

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
    let sorted := normalizeByteEdits source plan.edits
    totalEdits := totalEdits + sorted.length
    IO.println s!"--- {plan.filePath} ({sorted.length} edit(s))"
    for edit in sorted do
      let pos := fileMap.toPosition ⟨edit.startByte⟩
      let before := String.Pos.Raw.extract source ⟨edit.startByte⟩ ⟨edit.endByte⟩
      IO.println s!"  line {pos.line}:{pos.column}: `{before}` -> `{edit.replacement}`"
  return { filesTouched := merged.size, editsApplied := totalEdits }

/-- Validate that `plans` (after merging per-file and normalizing) contain zero overlapping byte
    edits across all files. -/
def validateNoOverlappingEdits (plans : Array FileRenamePlan) : IO (Except String Unit) := do
  let merged := mergeFileRenamePlans plans
  for plan in merged do
    let source ← IO.FS.readFile plan.filePath
    let sorted := normalizeByteEdits source plan.edits
    if hasOverlappingEdits sorted then
      return .error s!"Refusing to write any files: overlapping byte edits in `{plan.filePath}`."
  return .ok ()

/-- Two-phase all-or-nothing file writer: validates zero overlapping byte edits across ALL files
    before modifying any file on disk. -/
def applyRenamePlans (plans : Array FileRenamePlan) : IO (Except String RenameReport) := do
  let merged := mergeFileRenamePlans plans
  let mut validated : Array (String × String × List ByteEdit) := #[]
  for plan in merged do
    let source ← IO.FS.readFile plan.filePath
    let sorted := normalizeByteEdits source plan.edits
    if hasOverlappingEdits sorted then
      return .error s!"Refusing to write any files: overlapping byte edits in `{plan.filePath}`."
    validated := validated.push (plan.filePath, source, sorted)
  let mut totalEdits : Nat := 0
  for (filePath, source, sorted) in validated do
    IO.FS.writeFile filePath (applyByteEdits source sorted)
    totalEdits := totalEdits + sorted.length
  return .ok { filesTouched := validated.size, editsApplied := totalEdits }

end NameTree
