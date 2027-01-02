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

/-- Collect exact `(startByte, endByte)` spans of all `structInstField` lval field identifiers
    (both punned `{ x }` and explicit `{ x := v }`) from parsed commands. -/
private def collectStructFieldLvalRanges (cmds : Array Syntax) : Std.HashSet (Nat × Nat) :=
  let rec walk : Syntax → Std.HashSet (Nat × Nat) → Std.HashSet (Nat × Nat)
    | .node _ kind args, acc =>
      let acc' :=
        if kind == ``Parser.Term.structInstField then
          match args[0]? with
          | some lval =>
            match lval.getArgs[0]? with
            | some (Syntax.ident (.original _ s _ e) _ _ _) => acc.insert (s.byteIdx, e.byteIdx)
            | _ => acc
          | none => acc
        else acc
      args.foldl (fun current child => walk child current) acc'
    | _, acc => acc
  cmds.foldl (fun acc cmd => walk cmd acc) {}

/-- Collect body byte ranges `(bodyStart, bodyEnd)` introduced by pattern-binding constructs
    (`matchAlt`, `letPatDecl`, `doLet`/`doLetArrow`/`doLetElse`, `basicFun`, `termIfLet`/`doIf`)
    whose pattern contains a punned struct field `{ oldShort }` in `punnedRanges`. Because the
    punned field expands to `{ newShort := oldShort }`, the bound local variable remains named
    `oldShort`, so bare (non-dotted, non-field-lval) `.const` usages of `oldShort` inside those
    bodies must be skipped. -/
private def collectPunnedPatternBodyRanges (cmds : Array Syntax) (source oldShort : String)
    (punnedRanges : Std.HashSet (Nat × Nat)) : Array (Nat × Nat) :=
  let rec patHasPunned (stx : Syntax) : Bool :=
    match stx with
    | .node _ kind args =>
      if kind == ``Parser.Term.structInstField then
        match args[0]?, args[1]? with
        | some lval, some rhs =>
          if rhs.getArgs.isEmpty then
            match lval.getArgs[0]? with
            | some (Syntax.ident (.original _ s _ e) _ _ _) =>
              punnedRanges.contains (s.byteIdx, e.byteIdx) &&
                String.Pos.Raw.extract source s e == oldShort
            | _ => false
          else false
        | _, _ => false
      else
        args.attach.any fun ⟨c, _⟩ => patHasPunned c
    | _ => false
  termination_by sizeOf stx
  decreasing_by
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf; omega
  let pushSpan (stx : Syntax) (acc : Array (Nat × Nat)) : Array (Nat × Nat) :=
    match stx.getPos?, stx.getTailPos? with
    | some s, some e => if s.byteIdx < e.byteIdx then acc.push (s.byteIdx, e.byteIdx) else acc
    | _, _ => acc
  let rec walk : Syntax → Array (Nat × Nat) → Array (Nat × Nat)
    | .node _ kind args, acc =>
      let acc' :=
        if kind == ``Parser.Term.matchAlt then
          if args[1]?.map patHasPunned |>.getD false then
            match args[3]? with | some rhs => pushSpan rhs acc | none => acc
          else acc
        else if kind == ``Parser.Term.let then
          let bindsPunned :=
            match args[2]? with
            | some letDecl =>
              let inner := if letDecl.getArgs.size == 1 then letDecl.getArgs[0]?.getD letDecl else letDecl
              inner.getKind == ``Parser.Term.letPatDecl &&
                (inner.getArgs[0]?.map patHasPunned |>.getD false)
            | none => false
          if bindsPunned then
            args.extract 3 args.size |>.foldl (fun cur c => pushSpan c cur) acc
          else acc
        else if kind == ``Parser.Term.basicFun then
          if args[0]?.map patHasPunned |>.getD false then
            match args[3]? with
            | some body => pushSpan body acc
            | none => match args[2]? with | some body => pushSpan body acc | none => acc
          else acc
        else if kind == `termIfLet then
          if args[2]?.map patHasPunned |>.getD false then
            match args[6]? with | some thenBr => pushSpan thenBr acc | none => acc
          else acc
        else if kind == ``Parser.Term.doIf then
          let acc1 :=
            match args[1]? with
            | some cond =>
              if cond.getKind == ``Parser.Term.doIfLet &&
                  (cond.getArgs[1]?.map patHasPunned |>.getD false) then
                match args[3]? with | some thenBr => pushSpan thenBr acc | none => acc
              else acc
            | none => acc
          match args[4]? with
          | some elseIfs =>
            elseIfs.getArgs.foldl (init := acc1) fun cur eif =>
              let eArgs := eif.getArgs
              match eArgs[1]? with
              | some cond =>
                if cond.getKind == ``Parser.Term.doIfLet &&
                    (cond.getArgs[1]?.map patHasPunned |>.getD false) then
                  match eArgs[3]? with | some thenBr => pushSpan thenBr cur | none => cur
                else cur
              | none => cur
          | none => acc1
        else if kind == ``Parser.Term.doSeqIndent || kind == ``Parser.Term.doSeqBracketed then
          let items :=
            if kind == ``Parser.Term.doSeqBracketed then
              args[1]?.map Syntax.getArgs |>.getD #[]
            else
              args[0]?.map Syntax.getArgs |>.getD #[]
          let rec scanDoItems (i : Nat) (cur : Array (Nat × Nat)) : Array (Nat × Nat) :=
            if h : i < items.size then
              let item := items[i]'h
              let elem := item.getArgs[0]?.getD item
              let ek := elem.getKind
              let (bindsPunned, extraCont?) : Bool × Option Syntax :=
                if ek == ``Parser.Term.doLet then
                  let b :=
                    match elem.getArgs[3]? with
                    | some letDecl =>
                      let inner := if letDecl.getArgs.size == 1 then letDecl.getArgs[0]?.getD letDecl else letDecl
                      inner.getKind == ``Parser.Term.letPatDecl &&
                        (inner.getArgs[0]?.map patHasPunned |>.getD false)
                    | none => false
                  (b, none)
                else if ek == ``Parser.Term.doLetArrow then
                  match elem.getArgs[3]? with
                  | some letDecl =>
                    let inner := if letDecl.getArgs.size == 1 then letDecl.getArgs[0]?.getD letDecl else letDecl
                    let b := inner.getArgs[0]?.map patHasPunned |>.getD false
                    let cont? :=
                      if inner.getKind == ``Parser.Term.doPatDecl then
                        inner.getArgs[4]?.bind (·.getArgs[2]?)
                      else none
                    (b, cont?)
                  | none => (false, none)
                else if ek == ``Parser.Term.doLetElse then
                  (elem.getArgs[3]?.map patHasPunned |>.getD false, elem.getArgs[8]?)
                else (false, none)
              let cur' :=
                if bindsPunned then
                  let withRest := (items.extract (i + 1) items.size).foldl (fun a c => pushSpan c a) cur
                  match extraCont? with
                  | some cont => pushSpan cont withRest
                  | none => withRest
                else cur
              scanDoItems (i + 1) cur'
            else cur
          termination_by items.size - i
          scanDoItems 0 acc
        else acc
      args.foldl (fun current child => walk child current) acc'
    | _, acc => acc
  cmds.foldl (fun acc cmd => walk cmd acc) #[]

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
          else
            let stripped :=
              if part.startsWith "«" && part.endsWith "»" && part.length ≥ 2 then
                ((part.drop 1).dropEnd 1).toString
              else part
            if stripped == oldShort then
              let innerStart := if part.startsWith "«" then startByte + byteOff + "«".utf8ByteSize else startByte + byteOff
              let innerEnd := if part.endsWith "»" then startByte + byteOff + partBytes - "»".utf8ByteSize else startByte + byteOff + partBytes
              some { startByte := innerStart, endByte := innerEnd, replacement := newShort }
            else none
        else
          go rest (idx + 1) (byteOff + partBytes + 1)
    go (slice.splitOn ".") 0 0

/-- Collect byte edits from `locations` in `source` by replacing the matching identifier component,
    expanding punned struct fields `{ oldName }` to `{ newShort := oldShort }` when renaming a
    structure field (`isStructField = true`) or `{ oldShort := newShort }` when renaming a non-field
    global value (`isStructField = false`), and skipping bare usages inside `skipBareRanges`. -/
def collectEditsFromLocations (environment : Environment) (source : String) (fileMap : FileMap)
    (locations : Array Lsp.RefInfo.Location) (oldShort newShort : String)
    (replaceAnyComponent : Bool) (punnedRanges : Std.HashSet (Nat × Nat) := {})
    (isStructField : Bool := false) (skipBareRanges : Array (Nat × Nat) := #[])
    (structFieldLvalRanges : Std.HashSet (Nat × Nat) := {}) : Array ByteEdit :=
  locations.foldl (init := #[]) fun edits location =>
    let (startByte, endByte) := locationToByteRange fileMap location
    if startByte < endByte && endByte ≤ source.utf8ByteSize then
      let slice := String.Pos.Raw.extract source ⟨startByte⟩ ⟨endByte⟩
      if !isDottedIdentifierSlice environment slice then edits
      else if !replaceAnyComponent then
        if slice == oldShort && oldShort != newShort && punnedRanges.contains (startByte, endByte) then
          let repl := if isStructField then s!"{newShort} := {oldShort}" else s!"{oldShort} := {newShort}"
          edits.push { startByte, endByte, replacement := repl }
        else if slice == oldShort &&
            !(startByte > 0 && String.Pos.Raw.get source ⟨startByte - 1⟩ == '.') &&
            !structFieldLvalRanges.contains (startByte, endByte) &&
            skipBareRanges.any (fun (bs, be) => bs ≤ startByte && endByte ≤ be) then
          edits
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
      match stx.getArgs[2]? with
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

/-- Unwrap `mdata` and `letE` wrappers on `ty`. -/
private def unwrapTypeHead (ty : Expr) : Expr :=
  match ty with
  | .mdata _ b => unwrapTypeHead b
  | .letE _ _ _ b _ => unwrapTypeHead b
  | other => other

/-- Filter mode for an opened namespace (`open Foo`, `open Foo (a b)`, `open Foo hiding a b`). -/
private inductive OpenedScopeMode where
  | all
  | only (names : Array String)
  | hiding (names : Array String)
  deriving BEq

/-- One active `open` scope entry with its `ScopeStack` depth, resolved namespace parts, and filter mode. -/
private structure OpenedScope where
  depth : Nat
  nsParts : List String
  mode : OpenedScopeMode
  deriving BEq

/-- Extract identifier strings from a `Syntax` list node (e.g. `open Foo (a b)` or `open Foo hiding a b`). -/
private def extractIdentListStrings (source : String) (listNode : Syntax) : Array String :=
  listNode.getArgs.foldl (init := #[]) fun acc stx =>
    match stx with
    | .ident (.original _ s _ e) _ _ _ => acc.push (String.Pos.Raw.extract source s e)
    | _ => acc

/-- Update `opened` namespace list (head = innermost / most recent) for an `open` declaration node
    (`openSimple`, `openOnly`, or `openHiding`). -/
private def applyOpenDeclToOpened (source : String) (stack : ScopeStack)
    (opened : List OpenedScope) (openDecl : Syntax) : List OpenedScope :=
  let addForNs (cur : List OpenedScope) (nsStx : Syntax) (mode : OpenedScopeMode) : List OpenedScope :=
    let firstSeg :=
      match nsStx with
      | .ident (.original _ s _ e) _ _ _ =>
        let sl := String.Pos.Raw.extract source s e
        (sl.splitOn ".").headD sl
      | _ => ""
    let eligible := cur.filter fun o =>
      match o.mode with
      | .all => true
      | .only _ => false
      | .hiding names => !names.contains firstSeg
    let baseList := eligible.map fun o => (o.depth, o.nsParts)
    let added := addOpenedNamespaceIdent source stack baseList nsStx
    let newCount := added.length - baseList.length
    let newEntries := (added.take newCount).map fun (d, ps) => { depth := d, nsParts := ps, mode }
    newEntries ++ cur
  let k := openDecl.getKind
  if k == ``Parser.Command.openSimple then
    match openDecl.getArgs[0]? with
    | some idList =>
      idList.getArgs.foldl (init := opened) fun curOpened idStx =>
        addForNs curOpened idStx .all
    | none => opened
  else if k == ``Parser.Command.openHiding then
    match openDecl.getArgs[0]?, openDecl.getArgs[2]? with
    | some nsId, some hiddenList =>
      addForNs opened nsId (.hiding (extractIdentListStrings source hiddenList))
    | some nsId, none => addForNs opened nsId .all
    | _, _ => opened
  else if k == ``Parser.Command.openOnly then
    match openDecl.getArgs[0]?, openDecl.getArgs[2]? with
    | some nsId, some onlyList =>
      addForNs opened nsId (.only (extractIdentListStrings source onlyList))
    | _, _ => opened
  else opened

/-- Resolve a possibly partially-qualified or unqualified identifier `slice` in the current
    `(stack, opened)` scope against `env`, returning `(isPrivInEntry, fullConstName, prefixPartsLen)`
    for the highest-precedence match in Lean's namespace resolution order. -/
private def resolveIdentInScope (env : Environment) (entryMod : String)
    (stack : ScopeStack) (opened : List OpenedScope) (slice : String) :
    Option (Bool × String × Nat) :=
  let isRooted := slice.startsWith "_root_."
  let cleanSlice := if isRooted then (slice.drop "_root_.".length).toString else slice
  if cleanSlice.isEmpty then none
  else
    let firstSeg := (cleanSlice.splitOn ".").headD cleanSlice
    let checkPrefix (pfxParts : List String) : Option (Bool × String × Nat) :=
      let full :=
        if pfxParts.isEmpty then cleanSlice
        else String.intercalate "." pfxParts ++ "." ++ cleanSlice
      let fullName := full.toName
      if env.contains fullName then some (false, full, pfxParts.length)
      else if !entryMod.isEmpty && env.contains (Lean.mkPrivateNameCore entryMod.toName fullName) then
        some (true, full, pfxParts.length)
      else none
    if isRooted then checkPrefix []
    else
      let nsParts := activeNamespaceParts stack
      let nsPrefixes : List (List String) :=
        (List.range nsParts.length).reverse.map fun i => nsParts.take (i + 1)
      let openPrefixes : List (List String) :=
        opened.filterMap fun o =>
          match o.mode with
          | .all => some o.nsParts
          | .only names => if names.contains firstSeg || names.contains cleanSlice then some o.nsParts else none
          | .hiding names => if names.contains firstSeg || names.contains cleanSlice then none else some o.nsParts
      let allPrefixes := nsPrefixes ++ openPrefixes ++ [[]]
      allPrefixes.findSome? checkPrefix

/-- Peel parentheses/applications/explicit markers from a type syntax node and resolve its head
    identifier in `(stack, opened)` against `env`. -/
private def extractAscribedTypeName? (env : Environment) (entryMod : String)
    (stack : ScopeStack) (opened : List OpenedScope) (source : String)
    (tyStx : Syntax) : Option Name :=
  let rec peel (fuel : Nat) (stx : Syntax) : Option Syntax :=
    match fuel with
    | 0 => none
    | remaining + 1 =>
      match stx with
      | .ident .. => some stx
      | .node _ kind args =>
        if kind == `null && args.size == 1 then
          args[0]?.bind (peel remaining)
        else if kind == ``Parser.Term.paren then
          args[1]?.bind (peel remaining)
        else if kind == ``Parser.Term.app || kind == ``Parser.Term.explicitUniv then
          args[0]?.bind (peel remaining)
        else if kind == ``Parser.Term.explicit then
          args[1]?.bind (peel remaining)
        else none
      | _ => none
  let rec stripLam (e : Expr) : Expr :=
    match e with
    | .lam _ _ b _ => stripLam b
    | .mdata _ b => stripLam b
    | .letE _ _ _ b _ => stripLam b
    | other => other
  let rec unfoldAbbrev (fuel : Nat) (n : Name) : Name :=
    match fuel with
    | 0 => n
    | rem + 1 =>
      match env.find? n with
      | some (.defnInfo info) =>
        if info.hints == .abbrev then
          match (stripLam info.value).getAppFn with
          | .const target _ => if target == n then n else unfoldAbbrev rem target
          | _ => n
        else n
      | _ => n
  match peel 16 tyStx with
  | some (Syntax.ident (.original _ s _ e) _ _ _) =>
    let slice := String.Pos.Raw.extract source s e
    match resolveIdentInScope env entryMod stack opened slice with
    | some (true, full, _) => some (unfoldAbbrev 8 (Lean.mkPrivateNameCore entryMod.toName full.toName))
    | some (false, full, _) => some (unfoldAbbrev 8 full.toName)
    | none => none
  | _ => none

/-- Collect simple binder variable names introduced by `stx` (e.g. `fun` / `let` / `matchAlt`
    binders) so single-segment bound locals inside syntax quotations are never mistaken for constants.
    When `ctorEnv?` is provided (for `matchAlt` patterns), bare identifiers that resolve in scope
    to an inductive constructor (`.ctorInfo`) are NOT treated as bound locals. -/
private def collectBinderNames (source : String) (stx : Syntax)
    (acc : Std.HashSet String)
    (ctorEnv? : Option (Environment × String × ScopeStack × List OpenedScope) := none) :
    Std.HashSet String :=
  match stx with
  | .ident (.original _ s _ e) _ _ _ =>
    let slice := String.Pos.Raw.extract source s e
    if !slice.contains '.' && slice != "_" then
      let isNullaryCtor : Bool :=
        match ctorEnv? with
        | some (env, entryMod, stack, opened) =>
          match resolveIdentInScope env entryMod stack opened slice with
          | some (isPriv, full, _) =>
            let lookupName := if isPriv then Lean.mkPrivateNameCore entryMod.toName full.toName else full.toName
            match env.find? lookupName with
            | some (.ctorInfo _) => true
            | _ => false
          | none => false
        | none => false
      if isNullaryCtor then acc else acc.insert slice
    else acc
  | .node _ kind args =>
    if kind == ``Parser.Term.hole || kind == ``Parser.Term.dotIdent || syntaxIsAntiquot stx then
      acc
    else if kind == ``Parser.Term.typeAscription then
      -- In `fun (x y : T) => ...`, `args[1]` is `x` or `Term.app x #[y]`; collect ALL binder vars
      -- when outside constructor patterns (`ctorEnv?.isNone`), or pattern vars otherwise.
      if h : 1 < args.size then
        match ctorEnv? with
        | none =>
          let rec collectAllIds (s : Syntax) (a : Std.HashSet String) : Std.HashSet String :=
            match s with
            | .ident (.original _ sp _ ep) _ _ _ =>
              let sl := String.Pos.Raw.extract source sp ep
              if !sl.contains '.' && sl != "_" then a.insert sl else a
            | .node _ k as_ =>
              if k == ``Parser.Term.hole || syntaxIsAntiquot s then a
              else as_.attach.foldl (fun c ⟨ch, _⟩ => collectAllIds ch c) a
            | _ => a
          termination_by sizeOf s
          decreasing_by
            have := Array.sizeOf_lt_of_mem ‹_›; simp_wf; omega
          collectAllIds (args[1]'h) acc
        | some _ => collectBinderNames source (args[1]'h) acc ctorEnv?
      else acc
    else if kind == ``Parser.Term.explicitBinder || kind == ``Parser.Term.implicitBinder ||
        kind == ``Parser.Term.strictImplicitBinder || kind == `Lean.bracketedExplicitBinders then
      if h : 1 < args.size then collectBinderNames source (args[1]'h) acc none else acc
    else if kind == `Lean.unbracketedExplicitBinders then
      if h : 0 < args.size then collectBinderNames source (args[0]'h) acc none else acc
    else if kind == ``Parser.Term.instBinder then
      if h : 1 < args.size then collectBinderNames source (args[1]'h) acc none else acc
    else if kind == ``Parser.Term.letIdDecl || kind == ``Parser.Term.letEqnsDecl then
      if h : 0 < args.size then collectBinderNames source (args[0]'h) acc none else acc
    else if kind == ``Parser.Term.letRecDecl then
      if h : 2 < args.size then collectBinderNames source (args[2]'h) acc none else acc
    else if kind == ``Parser.Term.letPatDecl then
      if h : 0 < args.size then collectBinderNames source (args[0]'h) acc ctorEnv? else acc
    else if kind == ``Parser.Term.doIdDecl then
      if h : 0 < args.size then collectBinderNames source (args[0]'h) acc none else acc
    else if kind == ``Parser.Term.doPatDecl then
      if h : 0 < args.size then collectBinderNames source (args[0]'h) acc ctorEnv? else acc
    else if kind == ``Parser.Term.doForDecl then
      let acc0 := if h0 : 0 < args.size then collectBinderNames source (args[0]'h0) acc none else acc
      if h1 : 1 < args.size then collectBinderNames source (args[1]'h1) acc0 ctorEnv? else acc0
    else if kind == ``Parser.Term.structInst then
      -- Only collect pattern binders from `structInstFields` (`args[2]`), never the ascribed type (`args[4]`).
      if h : 2 < args.size then collectBinderNames source (args[2]'h) acc ctorEnv? else acc
    else if kind == ``Parser.Term.structInstField then
      -- For `{ bar := x }`, collect only `rhs` (`args[1]`), skipping field label `bar`; for punned `{ bar }`, collect `args[0]`.
      match args[1]? with
      | some rhs =>
        if rhs.getArgs.isEmpty then
          if h0 : 0 < args.size then collectBinderNames source (args[0]'h0) acc none else acc
        else
          if h1 : 1 < args.size then collectBinderNames source (args[1]'h1) acc ctorEnv? else acc
      | none => acc
    else if kind == ``Parser.Term.namedArgument then
      -- In `S.mk (bar := x)`, only `args[3]` (`x`) is the bound pattern; skip parameter label `bar`.
      if h : 3 < args.size then collectBinderNames source (args[3]'h) acc ctorEnv? else acc
    else if kind == ``Parser.Term.app then
      -- In pattern applications `Ctor x y`, skip `args[0]` (the constructor) and collect arg binders.
      if h : 1 < args.size then collectBinderNames source (args[1]'h) acc ctorEnv? else acc
    else
      args.attach.foldl (fun cur ⟨child, _⟩ => collectBinderNames source child cur ctorEnv?) acc
  | _ => acc
termination_by sizeOf stx
decreasing_by
  all_goals
    first
    | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem ‹_›); simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

/-- Distinguish `.ctor` (`dotIdent`, optionally applied to `appliedArgs` definite positional arguments),
    field/method projection `($x).field` / `x.field` (`proj`, which cannot resolve to constructors),
    and struct literal / destructuring fields `{ field := ... }` (`structField`). -/
private inductive QuotedDotKind where
  | dotIdent (appliedArgs : Nat) (ascribedType? : Option Name)
  | proj (ascribedType? : Option Name)
  | structField (ascribedType? : Option Name) (allFields : Array String)
  deriving BEq, Hashable

/-- Convert a structure origin `Name` and `shortName` into `(isPrivInMod, "UserOrigin.shortName")`
    if visible from `entryMod`. -/
private def structOriginCandidate? (entryMod shortName : String) (originStruct : Name) :
    Option (Bool × String) :=
  let privPrefix := s!"_private.{entryMod}.0."
  if Lean.isPrivateName originStruct then
    if originStruct.toString.startsWith privPrefix then
      (Lean.privateToUserName? originStruct).map fun u => (true, s!"{u}.{shortName}")
    else none
  else if originStruct.isInternalDetail then none
  else some (false, s!"{originStruct}.{shortName}")

/-- Find all candidate structure field constants `(isPrivInMod, "OriginStruct.shortName")` in `env`
    consistent with optional `ascribedType?` and all top-level field names `allFields` of a
    macro-quoted struct literal `{ ... }`. -/
private def findQuotedStructFieldCandidates (env : Environment) (entryMod shortName : String)
    (ascribedType? : Option Name) (allFields : Array String) : Array (Bool × String) :=
  let fieldName := shortName.toName
  let scanAll : Array (Bool × String) :=
    let found := env.constants.fold (init := (#[] : Array (Bool × String))) fun acc constName _ =>
      if !Lean.isStructure env constName then acc
      else if !allFields.all (fun f => (Lean.findField? env constName f.toName).isSome) then acc
      else
        match Lean.findField? env constName fieldName with
        | some originStruct =>
          match structOriginCandidate? entryMod shortName originStruct with
          | some cand => if acc.contains cand then acc else acc.push cand
          | none => acc
        | none => acc
    found.qsort fun a b => if a.2 == b.2 then !a.1 && b.1 else a.2 < b.2
  match ascribedType? with
  | some tyName =>
    if Lean.isStructure env tyName then
      match Lean.findField? env tyName fieldName with
      | some originStruct =>
        match structOriginCandidate? entryMod shortName originStruct with
        | some cand => #[cand]
        | none => #[]
      | none => #[]
    else scanAll
  | none => scanAll

/-- Find all user-facing non-private (or `entryMod`-private) constants in `env` whose last
    component equals `shortName` and which live inside a namespace/type (`parent != .anonymous`),
    filtered soundly by `QuotedDotKind`. -/
private def findQuotedDotIdentCandidates (env : Environment) (entryMod shortName : String)
    (dotKind : QuotedDotKind) : Array (Bool × String) :=
  match dotKind with
  | .structField ascribedType? allFields =>
    findQuotedStructFieldCandidates env entryMod shortName ascribedType? allFields
  | _ =>
    let privPrefix := s!"_private.{entryMod}.0."
    let runSearch (filterAscribed? : Option Name) : Array (Bool × String) :=
      let ascribedUserName? : Option Name :=
        filterAscribed?.map fun n => (Lean.privateToUserName? n).getD n
      let inheritedOrigin? : Option Name :=
        match dotKind, filterAscribed? with
        | .proj _, some tyName =>
          if Lean.isStructure env tyName then Lean.findField? env tyName shortName.toName
          else none
        | _, _ => none
      let found := env.constants.fold (init := (#[] : Array (Bool × String))) fun acc constName cinfo =>
        if isAuxRecursor env constName then acc
        else
          let (isPrivInMod, userName?) : Bool × Option Name :=
            if Lean.isPrivateName constName then
              if constName.toString.startsWith privPrefix then (true, Lean.privateToUserName? constName)
              else (false, none)
            else (false, some constName)
          match userName? with
          | none => acc
          | some userName =>
            if userName.isInternalDetail then acc
            else
              let matchesKind : Bool :=
                match dotKind with
                | .proj _ =>
                  match cinfo with
                  | .ctorInfo _ => false
                  | _ => true
                | .dotIdent appliedArgs _ =>
                  if appliedArgs == 0 then true
                  else
                    match cinfo with
                    | .ctorInfo cv => cv.numFields > 0
                    | _ =>
                      match unwrapTypeHead cinfo.type with
                      | .forallE .. => true
                      | .app fn _ =>
                        match fn.getAppFn with
                        | .const n _ => env.find? n |>.map (fun ci => match ci with | .defnInfo _ => true | _ => false) |>.getD true
                        | _ => true
                      | .const n _ => env.find? n |>.map (fun ci => match ci with | .defnInfo _ => true | _ => false) |>.getD true
                      | _ => true
                | .structField .. => false
              if !matchesKind then acc
              else
                match userName with
                | .str parent lastSeg =>
                  let matchesAscribed : Bool :=
                    match ascribedUserName? with
                    | none => true
                    | some tyUser =>
                      parent == tyUser ||
                        match inheritedOrigin? with
                        | some orig =>
                          let origUser := (Lean.privateToUserName? orig).getD orig
                          parent == origUser
                        | none => false
                  let userStr := userName.toString
                  if parent != .anonymous && lastSeg == shortName && matchesAscribed &&
                      !acc.contains (isPrivInMod, userStr) then
                    acc.push (isPrivInMod, userStr)
                  else acc
                | _ => acc
      found.qsort fun a b => if a.2 == b.2 then !a.1 && b.1 else a.2 < b.2
    let ascribedRaw? : Option Name :=
      match dotKind with
      | .dotIdent _ ty? => ty?
      | .proj ty? => ty?
      | .structField ty? _ => ty?
    match ascribedRaw? with
    | some _ =>
      let narrowed := runSearch ascribedRaw?
      -- Fall back to unfiltered search if `ascribedRaw?` is an `abbrev` alias or child struct calling an inherited `def`.
      if narrowed.isEmpty then runSearch none else narrowed
    | none => runSearch none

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

/-- Return `true` iff any `.ilean` in `ileans` (that imports `macroMod` or equals `macroMod`)
    records a macro-expanded usage of `constName` (an alphabetic-headed usage span whose source text
    does not end with `shortName`). -/
private def hasMacroExpandedUsageInIleans (ileans : Array LoadedModuleIlean)
    (constName shortName : String) (isPriv : Bool) (privMod macroMod : String) : IO Bool := do
  let macroModName := macroMod.toName
  for entry in ileans do
    let entryMod := entry.ilean.module.toString
    for (ident, refInfo) in entry.ilean.references do
      match ident with
      | .const modName cName =>
        let matchesConst :=
          if isPriv then modName == privMod && cName == s!"_private.{privMod}.0.{constName}"
          else cName == constName
        if matchesConst && !refInfo.usages.isEmpty then
          let source ← readFileCached entry.sourcePath
          let fileMap := FileMap.ofString source
          let mut foundAlpha := false
          for u in refInfo.usages do
            if !foundAlpha then
              let (s, e) := locationToByteRange fileMap u
              if s < e && e ≤ source.utf8ByteSize then
                let slice := String.Pos.Raw.extract source ⟨s⟩ ⟨e⟩
                let lastComp := (slice.splitOn ".").getLastD slice
                if lastComp != shortName && slice.front.isAlpha then
                  foundAlpha := true
          if foundAlpha then
            if macroMod.isEmpty || entryMod == macroMod then
              return true
            let env ← loadModuleEnvironmentCached entryMod
            if env.header.moduleNames.contains macroModName then
              return true
      | .fvar _ _ => pure ()
  return false

/-- Return `true` iff `constName`'s parent type/namespace prefix is referenced anywhere in `ilean`. -/
private def parentPrefixReferencedInIlean (ilean : Server.Ilean) (constName : String) : Bool :=
  match (constName.splitOn ".").reverse with
  | _ :: revParent =>
    if revParent.isEmpty then false
    else
      let parentStr := String.intercalate "." revParent.reverse
      let parentDot := parentStr ++ "."
      Std.TreeMap.foldl (init := false) (fun acc ident _ =>
        if acc then true
        else
          match ident with
          | .const modName cName =>
            let privPrefix := s!"_private.{modName}.0."
            let userName :=
              if cName.startsWith privPrefix then (cName.drop privPrefix.length).toString else cName
            userName == parentStr || userName.startsWith parentDot
          | .fvar _ _ => false) ilean.references
  | [] => false

/-- Collect byte edits for every component equal to `oldShort` in a dotted identifier slice
    (starting at component `minIdx`, handling optional `«...»` guillemets). -/
private def dottedComponentByteEdits (startByte : Nat) (slice oldShort newShort : String)
    (minIdx : Nat := 0) : Array ByteEdit :=
  let parts := slice.splitOn "."
  let rec loop (idx offset : Nat) (rest : List String) (acc : Array ByteEdit) : Array ByteEdit :=
    match rest with
    | [] => acc
    | seg :: tail =>
      let segBytes := seg.utf8ByteSize
      let acc' :=
        if idx ≥ minIdx then
          let stripped :=
            if seg.startsWith "«" && seg.endsWith "»" && seg.length ≥ 2 then
              ((seg.drop 1).dropEnd 1).toString
            else seg
          if stripped == oldShort then
            let innerStart := if seg.startsWith "«" then offset + "«".utf8ByteSize else offset
            let innerEnd := if seg.endsWith "»" then offset + segBytes - "»".utf8ByteSize else offset + segBytes
            acc.push { startByte := innerStart, endByte := innerEnd, replacement := newShort }
          else acc
        else acc
      loop (idx + 1) (offset + segBytes + 1) tail acc'
  loop 0 startByte parts #[]

/-- Collect byte edits on a quoted `openDecl` (`openSimple`, `openScoped`, `openOnly`, `openHiding`,
    `openRenaming`) inside `` `(open ... in ...) `` or `` `(command| open ... in ...) ``. -/
private def checkQuotedOpenDecl (environment : Environment) (source targetConst oldShort newShort : String)
    (entryMod targetMod : String) (isPrivateTarget : Bool) (targetPartsLen : Nat)
    (stack : ScopeStack) (opened : List OpenedScope) (openDecl : Syntax)
    (acc : Array ByteEdit) : Array ByteEdit :=
  let ok := openDecl.getKind
  let checkNsId (curOpened : List OpenedScope) (idStx : Syntax) (cur : Array ByteEdit) : Array ByteEdit :=
    match idStx with
    | .ident (.original _ s _ e) _ _ _ =>
      let slice := String.Pos.Raw.extract source s e
      let compIdx? :=
        match findNamespaceComponentIdx? (activeNamespaceParts stack) slice targetConst false with
        | some idx => some idx
        | none =>
          if slice.startsWith "_root_." then none
          else
            let tParts := targetConst.splitOn "."
            let sliceParts := slice.splitOn "."
            let firstSeg := sliceParts.headD slice
            curOpened.findSome? fun o =>
              let allowed :=
                match o.mode with
                | .all => true
                | .only _ => false
                | .hiding names => !names.contains firstSeg
              if !allowed then none
              else
                let full := o.nsParts ++ sliceParts
                if tParts.isPrefixOf full && tParts.length > o.nsParts.length then
                  some (tParts.length - 1 - o.nsParts.length)
                else none
      match compIdx? with
      | some compIdx =>
        match componentByteEdit? s.byteIdx slice compIdx oldShort newShort with
        | some ed => cur.push ed
        | none => cur
      | none => cur
    | _ => cur
  let checkMembers (nsStx membersList : Syntax) (cur : Array ByteEdit) : Array ByteEdit :=
    let cur1 := checkNsId opened nsStx cur
    let nsBase? :=
      match nsStx with
      | .ident (.original _ s _ e) _ _ _ => some (String.Pos.Raw.extract source s e)
      | _ => none
    match nsBase? with
    | none => cur1
    | some nsStr =>
      membersList.getArgs.foldl (init := cur1) fun c mStx =>
        match mStx with
        | .ident (.original _ ms _ me) _ _ _ =>
          let mSlice := String.Pos.Raw.extract source ms me
          let combined := nsStr ++ "." ++ mSlice
          match resolveIdentInScope environment entryMod stack opened combined with
          | some (resolvedPriv, full, pfxPartsLen) =>
            let privMismatch :=
              (full == targetConst || isPrivateTarget) &&
              resolvedPriv != (isPrivateTarget && entryMod == targetMod)
            if !privMismatch && (full == targetConst || full.startsWith (targetConst ++ ".")) then
              let cleanNsStr :=
                if nsStr.startsWith "_root_." then (nsStr.drop "_root_.".length).toString
                else nsStr
              let nsPartsLen :=
                if nsStr == "_root_" then 0 else (cleanNsStr.splitOn ".").length
              let offsetParts := pfxPartsLen + nsPartsLen
              if targetPartsLen > offsetParts then
                let compIdx := targetPartsLen - 1 - offsetParts
                match componentByteEdit? ms.byteIdx mSlice compIdx oldShort newShort with
                | some ed => c.push ed
                | none => c
              else c
            else c
          | none => c
        | _ => c
  if ok == ``Parser.Command.openSimple then
    match openDecl.getArgs[0]? with
    | some idList =>
      (idList.getArgs.foldl (init := (opened, acc)) fun (curOpened, curAcc) idStx =>
        let nextAcc := checkNsId curOpened idStx curAcc
        let nextOpened := applyOpenDeclToOpened source stack curOpened
          (Syntax.node .none ``Parser.Command.openSimple #[Syntax.node .none `null #[idStx]])
        (nextOpened, nextAcc)).2
    | none => acc
  else if ok == ``Parser.Command.openScoped then
    match openDecl.getArgs[1]? with
    | some idList => idList.getArgs.foldl (init := acc) fun c idStx => checkNsId opened idStx c
    | none => acc
  else if ok == ``Parser.Command.openOnly || ok == ``Parser.Command.openHiding then
    match openDecl.getArgs[0]?, openDecl.getArgs[2]? with
    | some nsId, some mList => checkMembers nsId mList acc
    | some nsId, none => checkNsId opened nsId acc
    | _, _ => acc
  else if ok == ``Parser.Command.openRenaming then
    match openDecl.getArgs[0]?, openDecl.getArgs[2]? with
    | some nsId, some renList =>
      let oldIdents := renList.getArgs.filterMap fun item => item.getArgs[0]?
      checkMembers nsId (Syntax.node .none `null oldIdents) acc
    | some nsId, none => checkNsId opened nsId acc
    | _, _ => acc
  else acc

/-- Collect qualified, scope-relative, single-backtick `quotedName`, struct-literal field, and
    Environment/expansion-verified `.ctor` (`Term.dotIdent`), `($x).field` (`Term.proj`), and
    `x.field` edits inside Lean syntax quotations `` `(...) `` and name quotations via cached AST. -/
def collectSyntaxQuotationEdits (environment : Environment) (source filePath targetConst : String)
    (oldShort newShort : String) (entryMod : String := "") (targetMod : String := "")
    (isPrivateTarget : Bool := false) (importsTarget : Bool := true)
    (batchGlobalRenames : Std.HashMap (Bool × String × String) String := {})
    (isStructField : Bool := false)
    (ileans : Array LoadedModuleIlean := #[])
    (entryIlean? : Option Server.Ilean := none) : IO (Array ByteEdit) := do
  if !source.contains '`' then
    return #[]
  let visibleTarget := importsTarget && (!isPrivateTarget || entryMod == targetMod)
  let canMatchDot := visibleTarget && targetConst.contains '.'
  let hasExactText := (source.splitOn targetConst).length > 1
  let hasShortText := (source.splitOn oldShort).length > 1
  let hasDotText := canMatchDot && source.contains '.' && hasShortText
  let hasStructFieldText := isStructField && canMatchDot && source.contains '{' && hasShortText
  let hasScopeRelText := importsTarget && (!isPrivateTarget || entryMod == targetMod) && hasShortText
  if !hasExactText && !hasDotText && !hasStructFieldText && !hasScopeRelText then
    return #[]
  let fileMap := FileMap.ofString source
  let cmds ← parseFileCommandsCached environment source filePath
  let isPrivateInEntry (clean : Name) : Bool :=
    environment.contains (Lean.mkPrivateNameCore entryMod.toName clean)
  let isConstantOrSuffix (clean : Name) : Bool :=
    environment.contains clean || isPrivateInEntry clean ||
      match clean.components with
      | head :: _ => head.toString.front.isUpper
      | [] => false
  let targetPartsLen := (targetConst.splitOn ".").length
  let rec walkQuoted (inQuot skipDottedIdent skipMacroRuleLhs : Bool) (stack : ScopeStack)
      (opened : List OpenedScope) (ascribedType? : Option Name)
      (boundLocals : Std.HashSet String) (stx : Syntax)
      (acc : Array ByteEdit × Array (ByteEdit × Nat × QuotedDotKind)) :
      Array ByteEdit × Array (ByteEdit × Nat × QuotedDotKind) :=
    match stx with
    | .ident (.original _ startPos _ endPos) _ val _ =>
      if !inQuot then acc
      else
        let slice := String.Pos.Raw.extract source startPos endPos
        let firstSeg := (slice.splitOn ".").headD slice
        let isLocalHead := !slice.startsWith "_root_." && boundLocals.contains firstSeg
        let isTopLevelShadowed := !targetConst.contains '.' && (skipDottedIdent || boundLocals.contains targetConst)
        -- Resolve in `(stack, opened)` first so enclosing/opened namespace shadowing is always respected.
        let scopeResolved :=
          if !hasScopeRelText || skipDottedIdent || isLocalHead then none
          else resolveIdentInScope environment entryMod stack opened slice
        match scopeResolved with
        | some (resolvedPriv, full, pfxPartsLen) =>
          let privMismatch :=
            (full == targetConst || isPrivateTarget) &&
            resolvedPriv != (isPrivateTarget && entryMod == targetMod)
          if !privMismatch && (full == targetConst || full.startsWith (targetConst ++ ".")) then
            let rootOff := if slice.startsWith "_root_." then 1 else 0
            if targetPartsLen > pfxPartsLen then
              let compIdx := rootOff + (targetPartsLen - 1 - pfxPartsLen)
              match componentByteEdit? startPos.byteIdx slice compIdx oldShort newShort with
              | some edit => (acc.1.push edit, acc.2)
              | none => acc
            else acc
          else acc
        | none =>
          -- Fallback for pure-namespace prefixes (not constants in `environment`) or dotted non-constants (`x.field`).
          let isExact := slice == targetConst
          let isChild := slice.startsWith (targetConst ++ ".")
          if visibleTarget && !isLocalHead && !isTopLevelShadowed && (isExact || isChild) then
            let compIdx? :=
              if isExact then
                let partsLen := (slice.splitOn ".").length
                if partsLen > 0 then some (partsLen - 1) else none
              else if targetPartsLen > 0 then some (targetPartsLen - 1)
              else none
            match compIdx? with
            | some compIdx =>
              match componentByteEdit? startPos.byteIdx slice compIdx oldShort newShort with
              | some edit => (acc.1.push edit, acc.2)
              | none => acc
            | none => acc
          else if hasDotText && !skipDottedIdent then
            let clean := val.eraseMacroScopes
            match clean with
            | .str parent _ =>
              if parent != .anonymous && (isLocalHead || !(isConstantOrSuffix clean)) then
                let hits := dottedComponentByteEdits startPos.byteIdx slice oldShort newShort (minIdx := 1)
                let line := (fileMap.toPosition startPos).line
                (acc.1, hits.foldl (fun a e => a.push (e, line, .proj none)) acc.2)
              else acc
            | _ => acc
          else acc
    | .node _ kind args =>
      if kind == ``Parser.Term.quotedName then
        if visibleTarget && targetConst.contains '.' then
          let atom? := args[0]?.bind fun n =>
            if n.getKind == `name then n.getArgs[0]? else none
          match atom? with
          | some (Syntax.atom (.original _ startPos _ _) rawAtom) =>
            if rawAtom.startsWith "`" then
              let slice := (rawAtom.drop 1).toString
              let sliceStart := startPos.byteIdx + 1
              let isExact := slice == targetConst
              let isChild := slice.startsWith (targetConst ++ ".")
              if isExact || isChild then
                let compIdx? :=
                  if isExact then
                    let partsLen := (slice.splitOn ".").length
                    if partsLen > 0 then some (partsLen - 1) else none
                  else if targetPartsLen > 0 then some (targetPartsLen - 1)
                  else none
                match compIdx? with
                | some compIdx =>
                  match componentByteEdit? sliceStart slice compIdx oldShort newShort with
                  | some edit => (acc.1.push edit, acc.2)
                  | none => acc
                | none => acc
              else acc
            else acc
          | _ => acc
        else acc
      else if kind == ``Parser.Term.dynamicQuot then
        if h : 3 < args.size then
          walkQuoted true false false stack opened none {} (args[3]'h) acc
        else acc
      else if !inQuot && (kind == ``Parser.Command.macro_rules || kind == ``Parser.Command.elab_rules) then
        args.attach.foldl (fun current ⟨child, _⟩ =>
          walkQuoted false skipDottedIdent true stack opened none boundLocals child current) acc
      else if !inQuot && skipMacroRuleLhs && kind == ``Parser.Term.matchAlt then
        -- Skip ONLY `macro_rules` / `elab_rules` top-level syntax-pattern LHS (`args[1]`).
        if h3 : 3 < args.size then
          walkQuoted false skipDottedIdent false stack opened none boundLocals (args[3]'h3) acc
        else acc
      else if kind == ``Parser.Term.open || kind == ``Parser.Tactic.open ||
          (kind == ``Parser.Command.in &&
            (args[0]?.map (fun h => h.getKind == ``Parser.Command.open || h.getKind == ``Parser.Command.namespace) |>.getD false)) then
        let isCmdIn := kind == ``Parser.Command.in
        let openDecl? : Option Syntax :=
          if isCmdIn then
            args[0]?.bind fun h => if h.getKind == ``Parser.Command.open then h.getArgs[1]? else none
          else args[1]?
        let nextStack :=
          if isCmdIn then
            match args[0]? with
            | some h => if h.getKind == ``Parser.Command.namespace then stepNamespaceStack source stack h else stack
            | none => stack
          else stack
        let accWithOpenDecl :=
          if !inQuot || !visibleTarget then acc
          else
            match openDecl? with
            | some openDecl =>
              (checkQuotedOpenDecl environment source targetConst oldShort newShort entryMod targetMod
                isPrivateTarget targetPartsLen stack opened openDecl acc.1, acc.2)
            | none =>
              if isCmdIn then
                match args[0]? with
                | some h =>
                  if h.getKind == ``Parser.Command.namespace then
                    match h.getArgs[1]? with
                    | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                      let slice := String.Pos.Raw.extract source s e
                      match findNamespaceComponentIdx? (activeNamespaceParts stack) slice targetConst true with
                      | some compIdx =>
                        match componentByteEdit? s.byteIdx slice compIdx oldShort newShort with
                        | some ed => (acc.1.push ed, acc.2)
                        | none => acc
                      | none => acc
                    | _ => acc
                  else acc
                | none => acc
              else acc
        let nextOpened :=
          match openDecl? with
          | some openDecl => applyOpenDeclToOpened source nextStack opened openDecl
          | none => opened
        if isCmdIn then
          if h2 : 2 < args.size then
            walkQuoted inQuot skipDottedIdent false nextStack nextOpened none boundLocals (args[2]'h2) accWithOpenDecl
          else accWithOpenDecl
        else if h3 : 3 < args.size then
          walkQuoted inQuot skipDottedIdent false nextStack nextOpened none boundLocals (args[3]'h3) accWithOpenDecl
        else accWithOpenDecl
      else
        let nowInQuot :=
          if syntaxIsAntiquot stx then false
          else inQuot || syntaxIsQuot stx
        let nextLocals := if nowInQuot != inQuot then {} else boundLocals
        let nextSkipMacroLhs :=
          if skipMacroRuleLhs && (kind == ``Parser.Term.matchAlts || kind == `null) then true else false
        let nextSkipDotted :=
          skipDottedIdent ||
          kind == ``Parser.Command.declId ||
          kind == ``Parser.Command.namespace ||
          kind == ``Parser.Command.open ||
          kind == ``Parser.Command.section ||
          kind == ``Parser.Command.end ||
          kind == ``Parser.Command.export ||
          kind == ``Parser.Command.attribute ||
          kind == ``Parser.Module.import ||
          kind == ``Parser.Term.doubleQuotedName
        if nowInQuot && kind == ``Parser.Term.typeAscription then
          let innerAscribed? :=
            args[3]?.bind fun tyNode => extractAscribedTypeName? environment entryMod stack opened source tyNode
          let acc1 :=
            if h1 : 1 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened innerAscribed? nextLocals (args[1]'h1) acc
            else acc
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[3]'h3) acc1
          else acc1
        else if nowInQuot && kind == ``Parser.Term.paren then
          if h1 : 1 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened ascribedType? nextLocals (args[1]'h1) acc
          else acc
        else if nowInQuot && (kind == ``Parser.Term.explicitBinder || kind == ``Parser.Term.implicitBinder ||
            kind == ``Parser.Term.strictImplicitBinder) then
          -- Skip binder variable name list (`args[1]`), walk only type annotation (`args[2]`) and default (`args[3]`).
          let acc2 :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[2]'h2) acc
            else acc
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[3]'h3) acc2
          else acc2
        else if nowInQuot && kind == `Lean.bracketedExplicitBinders then
          -- `bracketedExplicitBinders`: [0]="(", [1]=idList (skip!), [2]=":", [3]=type, [4]=")".
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[3]'h3) acc
          else acc
        else if nowInQuot && kind == `Lean.unbracketedExplicitBinders then
          -- `unbracketedExplicitBinders`: [0]=idList (skip!), [1]=optType.
          if h1 : 1 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[1]'h1) acc
          else acc
        else if nowInQuot && kind == `«term∃_,_» then
          -- `∃ binders, body`: [0]="∃", [1]=explicitBinders, [2]=",", [3]=body.
          let (bodyLocals, acc1) :=
            if h1 : 1 < args.size then
              match hEb : args[1]'h1 with
              | .node _ _ ebArgs =>
                have h1Lt : sizeOf (args[1]'h1) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem h1)
                if heb0 : 0 < ebArgs.size then
                  match hBl : ebArgs[0]'heb0 with
                  | .node _ bk bList =>
                    if bk == `null then
                      -- Progressive accumulation across consecutive `bracketedExplicitBinders`.
                      bList.attach.foldl (init := (nextLocals, acc)) fun (curLocs, curAcc) ⟨b, hMem⟩ =>
                        have : sizeOf b < sizeOf args := by
                          have hb := Array.sizeOf_lt_of_mem hMem
                          have h0 := Array.sizeOf_lt_of_mem (Array.getElem_mem heb0)
                          rw [hEb] at h1Lt
                          rw [hBl] at h0
                          simp only [Syntax.node.sizeOf_spec] at h1Lt h0
                          omega
                        let nextA := walkQuoted nowInQuot nextSkipDotted false stack opened none curLocs b curAcc
                        (collectBinderNames source b curLocs, nextA)
                    else
                      let nextA := walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[1]'h1) acc
                      (collectBinderNames source (args[1]'h1) nextLocals, nextA)
                  | _ => (nextLocals, acc)
                else (nextLocals, acc)
              | _ => (nextLocals, acc)
            else (nextLocals, acc)
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none bodyLocals (args[3]'h3) acc1
          else acc1
        else if nowInQuot && (kind == `Lean.«term∃__,_» || kind == `Lean.«term∀__,_») then
          -- `∃ x < n, body` / `∀ x ∈ xs, body`: [0]="∃"/"∀", [1]=binderIdent (skip!), [2]=binderPred, [3]=",", [4]=body.
          let acc2 :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[2]'h2) acc
            else acc
          let bodyLocals :=
            match args[1]? with
            | some idStx => collectBinderNames source idStx nextLocals
            | none => nextLocals
          if h4 : 4 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none bodyLocals (args[4]'h4) acc2
          else acc2
        else if nowInQuot && kind == `«term{_:_//_}» then
          -- `{ x : T // P }`: [0]="{", [1]=ident (skip!), [2]=optType, [3]="//", [4]=body, [5]="}".
          let acc2 :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[2]'h2) acc
            else acc
          let bodyLocals :=
            match args[1]? with
            | some idStx => collectBinderNames source idStx nextLocals
            | none => nextLocals
          if h4 : 4 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none bodyLocals (args[4]'h4) acc2
          else acc2
        else if nowInQuot && kind == ``Parser.Term.instBinder then
          -- `instBinder`: [0]="[", [1]=optName (skip!), [2]=type, [3]="]".
          if h2 : 2 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[2]'h2) acc
          else acc
        else if nowInQuot && kind == ``Parser.Term.depArrow then
          -- `depArrow`: [0]=bracketedBinder, [1]="→", [2]=body.
          let acc0 :=
            if h0 : 0 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[0]'h0) acc
            else acc
          let bodyLocals :=
            match args[0]? with
            | some b => collectBinderNames source b nextLocals
            | none => nextLocals
          if h2 : 2 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none bodyLocals (args[2]'h2) acc0
          else acc0
        else if nowInQuot && kind == ``Parser.Term.fun then
          match args[1]? with
          | some inner =>
            if inner.getKind == ``Parser.Term.basicFun then
              -- `basicFun`: [0]=binders, [1]=optType, [2]="=>", [3]=body.
              -- Walk each binder with outer locals (accumulating progressively) and body with all binders.
              if h1 : 1 < args.size then
                match hBf : args[1]'h1 with
                | .node _ _ bfArgs =>
                  have h1Lt : sizeOf (args[1]'h1) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem h1)
                  let (bodyLocals, accAfterBinders) :=
                    if hb0 : 0 < bfArgs.size then
                      match hBs : bfArgs[0]'hb0 with
                      | .node _ _ bList =>
                        bList.attach.foldl (init := (nextLocals, acc)) fun (curLocs, curAcc) ⟨b, hMem⟩ =>
                          have hbLt : sizeOf b < sizeOf args := by
                            have hb := Array.sizeOf_lt_of_mem hMem
                            have h0 := Array.sizeOf_lt_of_mem (Array.getElem_mem hb0)
                            rw [hBf] at h1Lt
                            rw [hBs] at h0
                            simp only [Syntax.node.sizeOf_spec] at h1Lt h0
                            omega
                          let isSimpleMultiVar (s : Syntax) : Bool :=
                            let isVarOrHole (n : Syntax) : Bool :=
                              match n with
                              | .ident (.original _ sp _ ep) _ _ _ =>
                                !(String.Pos.Raw.extract source sp ep).contains '.'
                              | _ => n.getKind == ``Parser.Term.hole
                            if isVarOrHole s then true
                            else if s.getKind == ``Parser.Term.app then
                              match s.getArgs[0]?, s.getArgs[1]? with
                              | some fn, some argList => isVarOrHole fn && argList.getArgs.all isVarOrHole
                              | _, _ => false
                            else false
                          let isSimpleTypedBinder :=
                            b.getKind == ``Parser.Term.typeAscription &&
                            (b.getArgs[1]?.map isSimpleMultiVar |>.getD false)
                          let nextA :=
                            if b.getKind == ``Parser.Term.typeAscription then
                              match b with
                              | .node _ _ taArgs =>
                                let aPat :=
                                  if isSimpleTypedBinder then curAcc
                                  else if ht1 : 1 < taArgs.size then
                                    have : sizeOf (taArgs[1]'ht1) < sizeOf args := by
                                      have ht := Array.sizeOf_lt_of_mem (Array.getElem_mem ht1)
                                      simp only [Syntax.node.sizeOf_spec] at hbLt
                                      omega
                                    let pLocs := collectBinderNames source (taArgs[1]'ht1) curLocs (some (environment, entryMod, stack, opened))
                                    let pAscribed? := taArgs[3]?.bind fun tyNode =>
                                      extractAscribedTypeName? environment entryMod stack opened source tyNode
                                    walkQuoted nowInQuot nextSkipDotted false stack opened pAscribed? pLocs (taArgs[1]'ht1) curAcc
                                  else curAcc
                                if ht3 : 3 < taArgs.size then
                                  have : sizeOf (taArgs[3]'ht3) < sizeOf args := by
                                    have ht := Array.sizeOf_lt_of_mem (Array.getElem_mem ht3)
                                    simp only [Syntax.node.sizeOf_spec] at hbLt
                                    omega
                                  walkQuoted nowInQuot nextSkipDotted false stack opened none curLocs (taArgs[3]'ht3) aPat
                                else aPat
                              | _ => curAcc
                            else if b.isIdent then curAcc
                            else
                              let bk := b.getKind
                              let isBracketed :=
                                bk == ``Parser.Term.explicitBinder || bk == ``Parser.Term.implicitBinder ||
                                bk == ``Parser.Term.strictImplicitBinder || bk == ``Parser.Term.instBinder
                              let bWalkLocs :=
                                if isBracketed then curLocs
                                else collectBinderNames source b curLocs (some (environment, entryMod, stack, opened))
                              walkQuoted nowInQuot nextSkipDotted false stack opened none bWalkLocs b curAcc
                          (collectBinderNames source b curLocs (if isSimpleTypedBinder || b.isIdent then none else some (environment, entryMod, stack, opened)), nextA)
                      | _ => (nextLocals, acc)
                    else (nextLocals, acc)
                  let accAfterTy :=
                    if hb1 : 1 < bfArgs.size then
                      have : sizeOf (bfArgs[1]'hb1) < sizeOf args := by
                        have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hb1)
                        rw [hBf] at h1Lt
                        simp only [Syntax.node.sizeOf_spec] at h1Lt
                        omega
                      walkQuoted nowInQuot nextSkipDotted false stack opened none bodyLocals (bfArgs[1]'hb1) accAfterBinders
                    else accAfterBinders
                  if hb3 : 3 < bfArgs.size then
                    have : sizeOf (bfArgs[3]'hb3) < sizeOf args := by
                      have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hb3)
                      rw [hBf] at h1Lt
                      simp only [Syntax.node.sizeOf_spec] at h1Lt
                      omega
                    walkQuoted nowInQuot nextSkipDotted false stack opened none bodyLocals (bfArgs[3]'hb3) accAfterTy
                  else accAfterTy
                | _ => acc
              else acc
            else
              args.attach.foldl (fun current ⟨child, _⟩ =>
                walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals child current) acc
          | none => acc
        else if nowInQuot && kind == ``Parser.Term.forall then
          -- `forall`: [0]="∀", [1]=binders, [2]=optType, [3]=",", [4]=body.
          let (bodyLocals, accAfterBinders) :=
            if h1 : 1 < args.size then
              match hBs : args[1]'h1 with
              | .node _ _ bList =>
                have h1Lt : sizeOf (args[1]'h1) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem h1)
                bList.attach.foldl (init := (nextLocals, acc)) fun (curLocs, curAcc) ⟨b, hMem⟩ =>
                  have : sizeOf b < sizeOf args := by
                    have hb := Array.sizeOf_lt_of_mem hMem
                    rw [hBs] at h1Lt
                    simp only [Syntax.node.sizeOf_spec] at h1Lt
                    omega
                  let nextA :=
                    if b.isIdent then curAcc
                    else walkQuoted nowInQuot nextSkipDotted false stack opened none curLocs b curAcc
                  (collectBinderNames source b curLocs, nextA)
              | _ => (nextLocals, acc)
            else (nextLocals, acc)
          let acc2 :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[2]'h2) accAfterBinders
            else accAfterBinders
          if h4 : 4 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none bodyLocals (args[4]'h4) acc2
          else acc2
        else if nowInQuot && kind == ``Parser.Term.letIdDecl then
          -- `letIdDecl`: [0]=letId (skip!), [1]=param binders, [2]=optType, [3]=":=", [4]=val.
          let (rhsLocals, acc1) :=
            if h1 : 1 < args.size then
              match hBs : args[1]'h1 with
              | .node _ _ bList =>
                have h1Lt : sizeOf (args[1]'h1) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem h1)
                bList.attach.foldl (init := (nextLocals, acc)) fun (curLocs, curAcc) ⟨b, hMem⟩ =>
                  have : sizeOf b < sizeOf args := by
                    have hb := Array.sizeOf_lt_of_mem hMem
                    rw [hBs] at h1Lt
                    simp only [Syntax.node.sizeOf_spec] at h1Lt
                    omega
                  let nextA :=
                    if b.isIdent then curAcc
                    else walkQuoted nowInQuot nextSkipDotted false stack opened none curLocs b curAcc
                  (collectBinderNames source b curLocs, nextA)
              | _ => (nextLocals, acc)
            else (nextLocals, acc)
          let acc2 :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none rhsLocals (args[2]'h2) acc1
            else acc1
          if h4 : 4 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none rhsLocals (args[4]'h4) acc2
          else acc2
        else if nowInQuot && kind == `choice then
          -- Never walk multiple parser-ambiguity alternatives of the same byte range (e.g. `{ foo }`).
          let structIdx? := (List.range args.size).find? fun i =>
            if h : i < args.size then (args[i]'h).getKind == ``Parser.Term.structInst else false
          let nonStructIdx? := (List.range args.size).find? fun i =>
            if h : i < args.size then (args[i]'h).getKind != ``Parser.Term.structInst else false
          let isStructChoice :=
            isStructField || (ascribedType?.map (Lean.isStructure environment) |>.getD false)
          let chosenIdx? := if isStructChoice then structIdx?.orElse (fun _ => nonStructIdx?) else nonStructIdx?.orElse (fun _ => structIdx?)
          match chosenIdx? with
          | some idx =>
            if h : idx < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened ascribedType? nextLocals (args[idx]'h) acc
            else acc
          | none => acc
        else if nowInQuot && kind == ``Parser.Term.letPatDecl then
          -- `letPatDecl`: [0]=pat, [1]=[], [2]=optType, [3]=":=", [4]=val.
          let patLocals :=
            match args[0]? with
            | some pat => collectBinderNames source pat nextLocals (some (environment, entryMod, stack, opened))
            | none => nextLocals
          let acc0 :=
            if h0 : 0 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none patLocals (args[0]'h0) acc
            else acc
          let acc2 :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[2]'h2) acc0
            else acc0
          if h4 : 4 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[4]'h4) acc2
          else acc2
        else if nowInQuot && kind == ``Parser.Term.doIdDecl then
          -- `doIdDecl`: [0]=ident (skip!), [1]=optType, [2]="←", [3]=rhs.
          let acc1 :=
            if h1 : 1 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[1]'h1) acc
            else acc
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[3]'h3) acc1
          else acc1
        else if nowInQuot && kind == ``Parser.Term.namedArgument then
          -- `namedArgument`: [0]="(", [1]=argName (skip!), [2]=":=", [3]=val, [4]=")".
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[3]'h3) acc
          else acc
        else if nowInQuot && kind == ``Parser.Term.doPatDecl then
          -- `doPatDecl`: [0]=pat, [1]=optType, [2]="←", [3]=rhs, [4]=optFallback(["|", fallback, optCont]).
          let patLocals :=
            match args[0]? with
            | some pat => collectBinderNames source pat nextLocals (some (environment, entryMod, stack, opened))
            | none => nextLocals
          let acc0 :=
            if h0 : 0 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none patLocals (args[0]'h0) acc
            else acc
          let acc1 :=
            if h1 : 1 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[1]'h1) acc0
            else acc0
          let acc3 :=
            if h3 : 3 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[3]'h3) acc1
            else acc1
          if h4 : 4 < args.size then
            match hFb : args[4]'h4 with
            | .node _ _ fbArgs =>
              have h4Lt : sizeOf (args[4]'h4) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem h4)
              let accFb :=
                if hf1 : 1 < fbArgs.size then
                  have : sizeOf (fbArgs[1]'hf1) < sizeOf args := by
                    have h1 := Array.sizeOf_lt_of_mem (Array.getElem_mem hf1)
                    rw [hFb] at h4Lt
                    simp only [Syntax.node.sizeOf_spec] at h4Lt
                    omega
                  walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (fbArgs[1]'hf1) acc3
                else acc3
              if hf2 : 2 < fbArgs.size then
                have : sizeOf (fbArgs[2]'hf2) < sizeOf args := by
                  have h2 := Array.sizeOf_lt_of_mem (Array.getElem_mem hf2)
                  rw [hFb] at h4Lt
                  simp only [Syntax.node.sizeOf_spec] at h4Lt
                  omega
                walkQuoted nowInQuot nextSkipDotted false stack opened none patLocals (fbArgs[2]'hf2) accFb
              else accFb
            | _ => acc3
          else acc3
        else if nowInQuot && (kind == ``Parser.Term.doFor || kind == ``Parser.Term.termFor) then
          -- `doFor`: [0]="for", [1]=doForDecl*, [2]=opt, [3]=opt, [4]="do", [5]=body (binders scoped ONLY to body).
          let loopLocals :=
            match args[1]? with
            | some decls => collectBinderNames source decls nextLocals (some (environment, entryMod, stack, opened))
            | none => nextLocals
          let accAfterDecls :=
            if h1 : 1 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[1]'h1) acc
            else acc
          let accAfterInv :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none loopLocals (args[2]'h2) accAfterDecls
            else accAfterDecls
          let accAfterDec :=
            if h3 : 3 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none loopLocals (args[3]'h3) accAfterInv
            else accAfterInv
          if h5 : 5 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none loopLocals (args[5]'h5) accAfterDec
          else accAfterDec
        else if nowInQuot && kind == ``Parser.Term.doForDecl then
          -- `doForDecl`: [0]=opt(h :), [1]=binder pat, [2]="in", [3]=collection expr.
          let patLocals :=
            let locs0 :=
              match args[0]? with
              | some optH => collectBinderNames source optH nextLocals
              | none => nextLocals
            match args[1]? with
            | some pat => collectBinderNames source pat locs0 (some (environment, entryMod, stack, opened))
            | none => locs0
          let acc1 :=
            if h1 : 1 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none patLocals (args[1]'h1) acc
            else acc
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[3]'h3) acc1
          else acc1
        else if nowInQuot && kind == ``Parser.Term.letEqnsDecl then
          -- `letEqnsDecl`: [0]=letId (skip!), [1]=param binders, [2]=optType, [3]=matchAlts.
          let (rhsLocals, acc1) :=
            if h1 : 1 < args.size then
              match hBs : args[1]'h1 with
              | .node _ _ bList =>
                have h1Lt : sizeOf (args[1]'h1) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem h1)
                bList.attach.foldl (init := (nextLocals, acc)) fun (curLocs, curAcc) ⟨b, hMem⟩ =>
                  have : sizeOf b < sizeOf args := by
                    have hb := Array.sizeOf_lt_of_mem hMem
                    rw [hBs] at h1Lt
                    simp only [Syntax.node.sizeOf_spec] at h1Lt
                    omega
                  let nextA :=
                    if b.isIdent then curAcc
                    else walkQuoted nowInQuot nextSkipDotted false stack opened none curLocs b curAcc
                  (collectBinderNames source b curLocs, nextA)
              | _ => (nextLocals, acc)
            else (nextLocals, acc)
          let acc2 :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none rhsLocals (args[2]'h2) acc1
            else acc1
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none rhsLocals (args[3]'h3) acc2
          else acc2
        else if nowInQuot && kind == `termIfLet then
          -- `termIfLet`: [0]="if", [1]="let", [2]=pat, [3]=":=", [4]=discr, [5]="then", [6]=thenBr, [7]="else", [8]=elseBr.
          let patLocals :=
            match args[2]? with
            | some pat => collectBinderNames source pat nextLocals (some (environment, entryMod, stack, opened))
            | none => nextLocals
          let acc2 :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none patLocals (args[2]'h2) acc
            else acc
          let acc4 :=
            if h4 : 4 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[4]'h4) acc2
            else acc2
          let acc6 :=
            if h6 : 6 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none patLocals (args[6]'h6) acc4
            else acc4
          if h8 : 8 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[8]'h8) acc6
          else acc6
        else if nowInQuot && kind == `termDepIfThenElse then
          -- `termDepIfThenElse`: [0]="if", [1]=binderIdent(h), [2]=":", [3]=cond, [4]="then", [5]=thenBr, [6]="else", [7]=elseBr.
          let brLocals :=
            match args[1]? with
            | some hId => collectBinderNames source hId nextLocals
            | none => nextLocals
          let acc3 :=
            if h3 : 3 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[3]'h3) acc
            else acc
          let acc5 :=
            if h5 : 5 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none brLocals (args[5]'h5) acc3
            else acc3
          if h7 : 7 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none brLocals (args[7]'h7) acc5
          else acc5
        else if nowInQuot && kind == ``Parser.Term.doIf then
          -- `doIf`: [0]="if", [1]=doIfLet/doIfProp/cond, [2]="then", [3]=thenSeq, [4]=elseIfs, [5]=elseBr.
          let (thenLocals, elseLocals, acc1) :=
            if h1 : 1 < args.size then
              match hCond : args[1]'h1 with
              | .node _ ck cArgs =>
                have h1Lt : sizeOf (args[1]'h1) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem h1)
                if ck == ``Parser.Term.doIfLet then
                  -- `doIfLet`: [0]="let", [1]=pat, [2]=doIfLetPure/Bind(discr).
                  let pLocs :=
                    match cArgs[1]? with
                    | some pat => collectBinderNames source pat nextLocals (some (environment, entryMod, stack, opened))
                    | none => nextLocals
                  let aPat :=
                    if hc1 : 1 < cArgs.size then
                      have : sizeOf (cArgs[1]'hc1) < sizeOf args := by
                        have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hc1)
                        rw [hCond] at h1Lt
                        simp only [Syntax.node.sizeOf_spec] at h1Lt
                        omega
                      walkQuoted nowInQuot nextSkipDotted false stack opened none pLocs (cArgs[1]'hc1) acc
                    else acc
                  let aDiscr :=
                    if hc2 : 2 < cArgs.size then
                      have : sizeOf (cArgs[2]'hc2) < sizeOf args := by
                        have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hc2)
                        rw [hCond] at h1Lt
                        simp only [Syntax.node.sizeOf_spec] at h1Lt
                        omega
                      walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (cArgs[2]'hc2) aPat
                    else aPat
                  (pLocs, nextLocals, aDiscr)
                else if ck == ``Parser.Term.doIfProp then
                  -- `doIfProp`: [0]=opt(h :), [1]=cond (`h` is bound in BOTH `then` and `else`).
                  let pLocs :=
                    match cArgs[0]? with
                    | some optH => collectBinderNames source optH nextLocals
                    | none => nextLocals
                  let aCond :=
                    if hc1 : 1 < cArgs.size then
                      have : sizeOf (cArgs[1]'hc1) < sizeOf args := by
                        have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hc1)
                        rw [hCond] at h1Lt
                        simp only [Syntax.node.sizeOf_spec] at h1Lt
                        omega
                      walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (cArgs[1]'hc1) acc
                    else acc
                  (pLocs, pLocs, aCond)
                else
                  (nextLocals, nextLocals, walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[1]'h1) acc)
              | _ => (nextLocals, nextLocals, walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[1]'h1) acc)
            else (nextLocals, nextLocals, acc)
          let acc3 :=
            if h3 : 3 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none thenLocals (args[3]'h3) acc1
            else acc1
          let (finalElseLocals, acc4) :=
            if h4 : 4 < args.size then
              match hEl : args[4]'h4 with
              | .node _ _ elseIfNodes =>
                have h4Lt : sizeOf (args[4]'h4) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem h4)
                elseIfNodes.attach.foldl (init := (elseLocals, acc3)) fun (curElseLocs, curAcc) ⟨ei, hMem⟩ =>
                  have hEiLt : sizeOf ei < sizeOf args := by
                    have h := Array.sizeOf_lt_of_mem hMem
                    rw [hEl] at h4Lt
                    simp only [Syntax.node.sizeOf_spec] at h4Lt
                    omega
                  match hEi : ei with
                  | .node _ _ eiArgs =>
                    -- `else if` item: [0]=group("else","if"), [1]=doIfLet/doIfProp/cond, [2]="then", [3]=thenSeq.
                    let (eiThenLocs, nextElseLocs, accEiCond) :=
                      if hei1 : 1 < eiArgs.size then
                        match hEc : eiArgs[1]'hei1 with
                        | .node _ eck ecArgs =>
                          have hEcLt : sizeOf (eiArgs[1]'hei1) < sizeOf args := by
                            have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hei1)
                            simp only [Syntax.node.sizeOf_spec] at hEiLt
                            omega
                          if eck == ``Parser.Term.doIfLet then
                            let pLocs :=
                              match ecArgs[1]? with
                              | some pat => collectBinderNames source pat curElseLocs (some (environment, entryMod, stack, opened))
                              | none => curElseLocs
                            let aP :=
                              if hec1 : 1 < ecArgs.size then
                                have : sizeOf (ecArgs[1]'hec1) < sizeOf args := by
                                  have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hec1)
                                  rw [hEc] at hEcLt
                                  simp only [Syntax.node.sizeOf_spec] at hEcLt
                                  omega
                                walkQuoted nowInQuot nextSkipDotted false stack opened none pLocs (ecArgs[1]'hec1) curAcc
                              else curAcc
                            let aD :=
                              if hec2 : 2 < ecArgs.size then
                                have : sizeOf (ecArgs[2]'hec2) < sizeOf args := by
                                  have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hec2)
                                  rw [hEc] at hEcLt
                                  simp only [Syntax.node.sizeOf_spec] at hEcLt
                                  omega
                                walkQuoted nowInQuot nextSkipDotted false stack opened none curElseLocs (ecArgs[2]'hec2) aP
                              else aP
                            (pLocs, curElseLocs, aD)
                          else if eck == ``Parser.Term.doIfProp then
                            let pLocs :=
                              match ecArgs[0]? with
                              | some optH => collectBinderNames source optH curElseLocs
                              | none => curElseLocs
                            let aC :=
                              if hec1 : 1 < ecArgs.size then
                                have : sizeOf (ecArgs[1]'hec1) < sizeOf args := by
                                  have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hec1)
                                  rw [hEc] at hEcLt
                                  simp only [Syntax.node.sizeOf_spec] at hEcLt
                                  omega
                                walkQuoted nowInQuot nextSkipDotted false stack opened none curElseLocs (ecArgs[1]'hec1) curAcc
                              else curAcc
                            (pLocs, pLocs, aC)
                          else
                            (curElseLocs, curElseLocs, walkQuoted nowInQuot nextSkipDotted false stack opened none curElseLocs (eiArgs[1]'hei1) curAcc)
                        | _ =>
                          have : sizeOf (eiArgs[1]'hei1) < sizeOf args := by
                            have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hei1)
                            simp only [Syntax.node.sizeOf_spec] at hEiLt
                            omega
                          (curElseLocs, curElseLocs, walkQuoted nowInQuot nextSkipDotted false stack opened none curElseLocs (eiArgs[1]'hei1) curAcc)
                      else (curElseLocs, curElseLocs, curAcc)
                    let accAfterThen :=
                      if hei3 : 3 < eiArgs.size then
                        have : sizeOf (eiArgs[3]'hei3) < sizeOf args := by
                          have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hei3)
                          simp only [Syntax.node.sizeOf_spec] at hEiLt
                          omega
                        walkQuoted nowInQuot nextSkipDotted false stack opened none eiThenLocs (eiArgs[3]'hei3) accEiCond
                      else accEiCond
                    (nextElseLocs, accAfterThen)
                  | _ => (curElseLocs, curAcc)
              | _ => (elseLocals, acc3)
            else (elseLocals, acc3)
          if h5 : 5 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none finalElseLocals (args[5]'h5) acc4
          else acc4
        else if nowInQuot && kind == ``Parser.Term.doLetElse then
          -- `doLetElse`: [0]="let", [1]=optMut, [2]=letConfig, [3]=pat, [4]=":=", [5]=rhs, [6]="|", [7]=fallback, [8]=optDoSeq.
          let patLocals :=
            match args[3]? with
            | some pat => collectBinderNames source pat nextLocals (some (environment, entryMod, stack, opened))
            | none => nextLocals
          let acc3 :=
            if h3 : 3 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none patLocals (args[3]'h3) acc
            else acc
          let acc5 :=
            if h5 : 5 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[5]'h5) acc3
            else acc3
          let acc7 :=
            if h7 : 7 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[7]'h7) acc5
            else acc5
          if h8 : 8 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none patLocals (args[8]'h8) acc7
          else acc7
        else if nowInQuot && (kind == ``Parser.Term.let || kind == ``Parser.Term.have ||
            kind == ``Parser.Term.letI || kind == ``Parser.Term.haveI) then
          -- `Parser.Term.let` / `have`: [0]="let"/"have", [1]=letConfig, [2]=letDecl, [3]=";", [4]=body.
          let accAfterDecl :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[2]'h2) acc
            else acc
          let bodyLocals :=
            match args[2]? with
            | some letDecl => collectBinderNames source letDecl nextLocals (some (environment, entryMod, stack, opened))
            | none => nextLocals
          if h4 : 4 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none bodyLocals (args[4]'h4) accAfterDecl
          else accAfterDecl
        else if nowInQuot && kind == ``Parser.Term.doCatch then
          -- `doCatch`: [0]="catch", [1]=ident (skip!), [2]=optType, [3]="=>", [4]=doSeq.
          let acc2 :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[2]'h2) acc
            else acc
          let catchLocals :=
            match args[1]? with
            | some idStx => collectBinderNames source idStx nextLocals
            | none => nextLocals
          if h4 : 4 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none catchLocals (args[4]'h4) acc2
          else acc2
        else if nowInQuot && (kind == ``Parser.Term.match || kind == ``Parser.Term.doMatch) then
          -- `match`: [0]="match", [1]=optGen, [2]=optMotive, [3]=matchDiscr*, [4]="with", [5]=matchAlts.
          -- `doMatch`: [0]="match", [1]=optSlot, [2]=optGen, [3]=optMotive, [4]=matchDiscr*, [5]="with", [6]=matchAlts.
          let walkMatch (genIdx motiveIdx discrIdx altsIdx : Nat) :=
            let acc1 :=
              if hg : genIdx < args.size then
                have : sizeOf (args[genIdx]'hg) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem hg)
                walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[genIdx]'hg) acc
              else acc
            let acc2 :=
              if hm : motiveIdx < args.size then
                have : sizeOf (args[motiveIdx]'hm) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem hm)
                walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[motiveIdx]'hm) acc1
              else acc1
            let (matchLocals, acc3) :=
              if hd : discrIdx < args.size then
                match hDs : args[discrIdx]'hd with
                | .node _ _ discrNodes =>
                  have hdLt : sizeOf (args[discrIdx]'hd) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem hd)
                  discrNodes.attach.foldl (init := (nextLocals, acc2)) fun (curLocs, curAcc) ⟨d, hMem⟩ =>
                    have hDLt : sizeOf d < sizeOf args := by
                      have h := Array.sizeOf_lt_of_mem hMem
                      rw [hDs] at hdLt
                      simp only [Syntax.node.sizeOf_spec] at hdLt
                      omega
                    if d.getKind == ``Parser.Term.matchDiscr then
                      match d with
                      | .node _ _ dArgs =>
                        let nextL :=
                          match dArgs[0]? with
                          | some optH => collectBinderNames source optH curLocs
                          | none => curLocs
                        let nextA :=
                          if hd1 : 1 < dArgs.size then
                            have : sizeOf (dArgs[1]'hd1) < sizeOf args := by
                              have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hd1)
                              simp only [Syntax.node.sizeOf_spec] at hDLt
                              omega
                            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (dArgs[1]'hd1) curAcc
                          else curAcc
                        (nextL, nextA)
                      | _ => (curLocs, curAcc)
                    else (curLocs, curAcc)
                | _ => (nextLocals, acc2)
              else (nextLocals, acc2)
            if ha : altsIdx < args.size then
              have : sizeOf (args[altsIdx]'ha) < sizeOf args := Array.sizeOf_lt_of_mem (Array.getElem_mem ha)
              walkQuoted nowInQuot nextSkipDotted false stack opened none matchLocals (args[altsIdx]'ha) acc3
            else acc3
          if kind == ``Parser.Term.doMatch then walkMatch 2 3 4 6 else walkMatch 1 2 3 5
        else if nowInQuot && (kind == ``Parser.Command.definition || kind == ``Parser.Command.theorem ||
            kind == ``Parser.Command.abbrev || kind == ``Parser.Command.instance ||
            kind == ``Parser.Command.example || kind == ``Parser.Command.opaque ||
            kind == ``Parser.Command.axiom) then
          -- Propagate `declSig` / `optDeclSig` parameter binders progressively into return type, body, and termination suffix.
          let (_, finalAcc) :=
            args.attach.foldl (init := (nextLocals, acc)) fun (curLocs, curAcc) ⟨child, hMem⟩ =>
              have hChildLt : sizeOf child < sizeOf args := Array.sizeOf_lt_of_mem hMem
              let ck := child.getKind
              if ck == ``Parser.Command.declSig || ck == ``Parser.Command.optDeclSig then
                match hSig : child with
                | .node _ _ sigArgs =>
                  let (sigLocs, accB) :=
                    if hb0 : 0 < sigArgs.size then
                      match hBl : sigArgs[0]'hb0 with
                      | .node _ _ bList =>
                        bList.attach.foldl (init := (curLocs, curAcc)) fun (bLocs, bAcc) ⟨b, hBMem⟩ =>
                          have : sizeOf b < sizeOf args := by
                            have hb := Array.sizeOf_lt_of_mem hBMem
                            have h0 := Array.sizeOf_lt_of_mem (Array.getElem_mem hb0)
                            rw [hBl] at h0
                            simp only [Syntax.node.sizeOf_spec] at hChildLt h0
                            omega
                          let nextA :=
                            if b.isIdent then bAcc
                            else walkQuoted nowInQuot nextSkipDotted false stack opened none bLocs b bAcc
                          (collectBinderNames source b bLocs, nextA)
                      | _ => (curLocs, curAcc)
                    else (curLocs, curAcc)
                  let accTy :=
                    if hb1 : 1 < sigArgs.size then
                      have : sizeOf (sigArgs[1]'hb1) < sizeOf args := by
                        have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hb1)
                        simp only [Syntax.node.sizeOf_spec] at hChildLt
                        omega
                      walkQuoted nowInQuot nextSkipDotted false stack opened none sigLocs (sigArgs[1]'hb1) accB
                    else accB
                  (sigLocs, accTy)
                | _ => (curLocs, curAcc)
              else
                (curLocs, walkQuoted nowInQuot nextSkipDotted false stack opened none curLocs child curAcc)
          finalAcc
        else if nowInQuot && kind == ``Parser.Command.declValSimple then
          -- `declValSimple`: [0]=":=", [1]=val, [2]=terminationSuffix, [3]=opt(whereDecls).
          let whereLocals :=
            match args[3]? with
            | some wNode => collectBinderNames source wNode nextLocals
            | none => nextLocals
          args.attach.foldl (fun current ⟨child, _⟩ =>
            walkQuoted nowInQuot nextSkipDotted false stack opened none whereLocals child current) acc
        else if nowInQuot && kind == ``Parser.Term.matchAltsWhereDecls then
          -- `matchAltsWhereDecls`: [0]=matchAlts, [1]=terminationSuffix, [2]=opt(whereDecls).
          let whereLocals :=
            match args[2]? with
            | some wNode => collectBinderNames source wNode nextLocals
            | none => nextLocals
          args.attach.foldl (fun current ⟨child, _⟩ =>
            walkQuoted nowInQuot nextSkipDotted false stack opened none whereLocals child current) acc
        else if nowInQuot && kind == ``Parser.Termination.terminationBy then
          -- `termination_by vars => body`: [0]="termination_by", [1]=opt, [2]=opt([vars, "=>"]), [3]=body.
          let tbLocals :=
            match args[2]? with
            | some varsNode => collectBinderNames source varsNode nextLocals
            | none => nextLocals
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none tbLocals (args[3]'h3) acc
          else acc
        else if nowInQuot && kind == ``Parser.Term.letRecDecl then
          -- `letRecDecl`: [0]=doc, [1]=attrs, [2]=letDecl, [3]=terminationSuffix.
          let acc2 :=
            if h2 : 2 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[2]'h2) acc
            else acc
          let termLocals :=
            match args[2]?.bind (·.getArgs[0]?) with
            | some inner =>
              if inner.getKind == ``Parser.Term.letIdDecl || inner.getKind == ``Parser.Term.letEqnsDecl then
                match inner.getArgs[1]? with
                | some paramBinders => collectBinderNames source paramBinders nextLocals
                | none => nextLocals
              else nextLocals
            | none => nextLocals
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none termLocals (args[3]'h3) acc2
          else acc2
        else if nowInQuot && kind == ``Parser.Term.letrec then
          -- `Parser.Term.letrec`: [0]=group "let" "rec", [1]=letRecDecls, [2]=";", [3]=body.
          let recLocals :=
            match args[1]? with
            | some decls => collectBinderNames source decls nextLocals
            | none => nextLocals
          let accAfterDecls :=
            if h1 : 1 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none recLocals (args[1]'h1) acc
            else acc
          if h3 : 3 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none recLocals (args[3]'h3) accAfterDecls
          else accAfterDecls
        else if nowInQuot && (kind == ``Parser.Term.doSeqIndent || kind == ``Parser.Term.doSeqBracketed) then
          -- `doSeqIndent`: [0]=null(doSeqItem*); `doSeqBracketed`: [1]=null(doSeqItem*).
          let listIdx := if kind == ``Parser.Term.doSeqIndent then 0 else 1
          let walkDoItems (listNode : Syntax) (curLocals : Std.HashSet String)
              (curAcc : Array ByteEdit × Array (ByteEdit × Nat × QuotedDotKind))
              (hLt : sizeOf listNode < sizeOf args) :
              Array ByteEdit × Array (ByteEdit × Nat × QuotedDotKind) :=
            match listNode with
            | .node _ _ itemArgs =>
              let (_, finalAcc) :=
                itemArgs.attach.foldl (init := (curLocals, curAcc)) fun (locs, a) ⟨child, hMem⟩ =>
                  have : sizeOf child < sizeOf args := by
                    have h1 := Array.sizeOf_lt_of_mem hMem
                    simp only [Syntax.node.sizeOf_spec] at hLt
                    omega
                  let item := if child.getKind == ``Parser.Term.doSeqItem then child.getArgs[0]?.getD child else child
                  let ik := item.getKind
                  -- For `doLetRec`, recursive names are already in scope inside their own RHSs.
                  let walkLocs :=
                    if ik == ``Parser.Term.doLetRec then
                      match item.getArgs[1]? with
                      | some decls => collectBinderNames source decls locs
                      | none => locs
                    else locs
                  let nextA := walkQuoted nowInQuot nextSkipDotted false stack opened none walkLocs child a
                  let nextLocs :=
                    if ik == ``Parser.Term.doLet then
                      match item.getArgs[3]? with
                      | some decl => collectBinderNames source decl walkLocs (some (environment, entryMod, stack, opened))
                      | none => walkLocs
                    else if ik == ``Parser.Term.doHave then
                      match item.getArgs[2]? with
                      | some decl => collectBinderNames source decl walkLocs (some (environment, entryMod, stack, opened))
                      | none => walkLocs
                    else if ik == ``Parser.Term.doLetArrow then
                      match item.getArgs[3]? with
                      | some decl => collectBinderNames source decl walkLocs (some (environment, entryMod, stack, opened))
                      | none => walkLocs
                    else if ik == ``Parser.Term.doLetElse then
                      match item.getArgs[3]? with
                      | some pat => collectBinderNames source pat walkLocs (some (environment, entryMod, stack, opened))
                      | none => walkLocs
                    else walkLocs
                  (nextLocs, nextA)
              finalAcc
            | _ => curAcc
          if h0 : listIdx = 0 ∧ 0 < args.size then
            walkDoItems (args[0]'h0.2) nextLocals acc (Array.sizeOf_lt_of_mem (Array.getElem_mem h0.2))
          else if h1 : listIdx = 1 ∧ 1 < args.size then
            walkDoItems (args[1]'h1.2) nextLocals acc (Array.sizeOf_lt_of_mem (Array.getElem_mem h1.2))
          else acc
        else if nowInQuot && kind == ``Parser.Term.matchAlt then
          let altLocals :=
            match args[1]? with
            | some pats => collectBinderNames source pats nextLocals (some (environment, entryMod, stack, opened))
            | none => nextLocals
          args.attach.foldl (fun current ⟨child, _⟩ =>
            walkQuoted nowInQuot nextSkipDotted false stack opened none altLocals child current) acc
        else if nowInQuot && kind == ``Parser.Term.structInst then
          let innerAscribed? :=
            match args[4]?.bind (fun optTy => optTy.getArgs[1]?) with
            | some tyNode => extractAscribedTypeName? environment entryMod stack opened source tyNode
            | none => ascribedType?
          let fieldNodes : Array Syntax :=
            match args[2]?.bind (fun fs => fs.getArgs[0]?) with
            | some listNode => listNode.getArgs.filter fun n => n.getKind == ``Parser.Term.structInstField
            | none => #[]
          let allFieldNames : Array String :=
            fieldNodes.foldl (init := #[]) fun names fNode =>
              match fNode.getArgs[0]?.bind (·.getArgs[0]?) with
              | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                let rawNm := String.Pos.Raw.extract source s e
                let nm := (rawNm.splitOn ".").headD rawNm
                if names.contains nm then names else names.push nm
              | _ => names
          let accWithHits :=
            fieldNodes.foldl (init := acc) fun cur fNode =>
              match fNode.getArgs[0]?, fNode.getArgs[1]? with
              | some lval, some rhs =>
                let isPunned := rhs.getArgs.isEmpty
                let cur1 :=
                  match lval.getArgs[0]? with
                  | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                    let slice := String.Pos.Raw.extract source s e
                    let headSeg := (slice.splitOn ".").headD slice
                    let line := (fileMap.toPosition s).line
                    let cHead :=
                      if hasStructFieldText && headSeg == oldShort && oldShort != newShort then
                        if !slice.contains '.' && isPunned then
                          let edit : ByteEdit := { startByte := s.byteIdx, endByte := e.byteIdx, replacement := s!"{newShort} := {oldShort}" }
                          (cur.1, cur.2.push (edit, line, .structField innerAscribed? allFieldNames))
                        else
                          match componentByteEdit? s.byteIdx slice 0 oldShort newShort with
                          | some edit => (cur.1, cur.2.push (edit, line, .structField innerAscribed? allFieldNames))
                          | none => cur
                      else if !isStructField && isPunned && !slice.contains '.' && hasScopeRelText && !nextLocals.contains slice then
                        -- Non-field global referenced via punning `{ foo }` → `{ foo := newShort }`.
                        match resolveIdentInScope environment entryMod stack opened slice with
                        | some (resolvedPriv, full, _) =>
                          if resolvedPriv == (isPrivateTarget && entryMod == targetMod) &&
                              full == targetConst && slice == oldShort && oldShort != newShort then
                            let edit : ByteEdit := {
                              startByte := s.byteIdx, endByte := e.byteIdx,
                              replacement := s!"{oldShort} := {newShort}"
                            }
                            (cur.1.push edit, cur.2)
                          else cur
                        | none => cur
                      else cur
                    if hasDotText && slice.contains '.' then
                      let subHits := dottedComponentByteEdits s.byteIdx slice oldShort newShort (minIdx := 1)
                      (cHead.1, subHits.foldl (fun a ed => a.push (ed, line, .proj none)) cHead.2)
                    else cHead
                  | _ => cur
                -- Also check numeric/indexed sub-field projections `{ e.1.f := 3 }` (`lval.args[1]`) when `hasDotText`.
                if hasDotText then
                  match lval.getArgs[1]? with
                  | some subProjs =>
                    subProjs.getArgs.foldl (init := cur1) fun c sub =>
                      match sub.getArgs[1]? with
                      | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                        let slice := String.Pos.Raw.extract source s e
                        let hits := dottedComponentByteEdits s.byteIdx slice oldShort newShort (minIdx := 0)
                        let line := (fileMap.toPosition s).line
                        (c.1, hits.foldl (fun a ed => a.push (ed, line, .proj none)) c.2)
                      | _ => c
                  | none => cur1
                else cur1
              | _, _ => cur
          -- Recurse into `with` sources (`args[1]`), field values (`rhs`), and optional type (`args[4]`),
          -- skipping field-name `lval` identifiers already handled above.
          let acc1 :=
            if h1 : 1 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[1]'h1) accWithHits
            else accWithHits
          let acc2 :=
            if h2 : 2 < args.size then
              let rec walkFieldRhs (node : Syntax)
                  (cur : Array ByteEdit × Array (ByteEdit × Nat × QuotedDotKind)) :
                  Array ByteEdit × Array (ByteEdit × Nat × QuotedDotKind) :=
                match node with
                | .node _ nk nargs =>
                  if nk == ``Parser.Term.structInstField then
                    if hr : 1 < nargs.size then
                      -- `nargs[1]` is `null #[binderList, optType, structInstFieldDef]` (or empty if punned).
                      match hRhs : nargs[1]'hr with
                      | .node _ _ rhsArgs =>
                        have hRhsLt : sizeOf (nargs[1]'hr) < sizeOf nargs := Array.sizeOf_lt_of_mem (Array.getElem_mem hr)
                        let (fieldLocals, accB) :=
                          if hb0 : 0 < rhsArgs.size then
                            match hBl : rhsArgs[0]'hb0 with
                            | .node _ _ bList =>
                              bList.attach.foldl (init := (nextLocals, cur)) fun (curLocs, curAcc) ⟨b, hMem⟩ =>
                                have : sizeOf b < sizeOf nargs := by
                                  have hb := Array.sizeOf_lt_of_mem hMem
                                  have h0 := Array.sizeOf_lt_of_mem (Array.getElem_mem hb0)
                                  rw [hRhs] at hRhsLt
                                  rw [hBl] at h0
                                  simp only [Syntax.node.sizeOf_spec] at hRhsLt h0
                                  omega
                                let nextA :=
                                  if b.isIdent then curAcc
                                  else walkQuoted nowInQuot nextSkipDotted false stack opened none curLocs b curAcc
                                (collectBinderNames source b curLocs, nextA)
                            | _ => (nextLocals, cur)
                          else (nextLocals, cur)
                        let accTy :=
                          if hb1 : 1 < rhsArgs.size then
                            have : sizeOf (rhsArgs[1]'hb1) < sizeOf nargs := by
                              have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hb1)
                              rw [hRhs] at hRhsLt
                              simp only [Syntax.node.sizeOf_spec] at hRhsLt
                              omega
                            walkQuoted nowInQuot nextSkipDotted false stack opened none fieldLocals (rhsArgs[1]'hb1) accB
                          else accB
                        if hb2 : 2 < rhsArgs.size then
                          have : sizeOf (rhsArgs[2]'hb2) < sizeOf nargs := by
                            have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hb2)
                            rw [hRhs] at hRhsLt
                            simp only [Syntax.node.sizeOf_spec] at hRhsLt
                            omega
                          walkQuoted nowInQuot nextSkipDotted false stack opened none fieldLocals (rhsArgs[2]'hb2) accTy
                        else accTy
                      | _ => cur
                    else cur
                  else
                    nargs.attach.foldl (fun c ⟨ch, _⟩ => walkFieldRhs ch c) cur
                | _ => cur
              termination_by sizeOf node
              decreasing_by
                all_goals
                  simp_wf
                  first
                  | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem ‹_›); omega)
                  | (have := Array.sizeOf_lt_of_mem ‹_›; omega)
                  | omega
              walkFieldRhs (args[2]'h2) acc1
            else acc1
          if h4 : 4 < args.size then
            walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[4]'h4) acc2
          else acc2
        else if nowInQuot && kind == ``Parser.Term.app then
          if h01 : 1 < args.size then
            have h0 : 0 < args.size := by omega
            let fnNode := args[0]'h0
            let argsNode := args[1]'h01
            if fnNode.getKind == ``Parser.Term.dotIdent then
              let appliedCount := argsNode.getArgs.foldl (init := 0) fun n a =>
                let ak := a.getKind
                if ak == ``Parser.Term.namedArgument || ak == ``Parser.Term.ellipsis || a.isAntiquotSplice then n
                else n + 1
              let accWithDot :=
                if !hasDotText then acc
                else
                  match fnNode.getArgs[1]? with
                  | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                    let slice := String.Pos.Raw.extract source s e
                    if slice == targetConst || slice.startsWith (targetConst ++ ".") then
                      walkQuoted nowInQuot nextSkipDotted false stack opened ascribedType? nextLocals (args[0]'h0) acc
                    else
                      let lastIdx := (slice.splitOn ".").length - 1
                      let hits := dottedComponentByteEdits s.byteIdx slice oldShort newShort (minIdx := lastIdx)
                      let line := (fileMap.toPosition s).line
                      (acc.1, hits.foldl (fun a ed => a.push (ed, line, .dotIdent appliedCount ascribedType?)) acc.2)
                  | _ => acc
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[1]'h01) accWithDot
            else
              args.attach.foldl (fun current ⟨child, _⟩ =>
                walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals child current) acc
          else
            args.attach.foldl (fun current ⟨child, _⟩ =>
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals child current) acc
        else if nowInQuot && kind == ``Parser.Term.dotIdent then
          if !hasDotText then acc
          else
            match args[1]? with
            | some (Syntax.ident (.original _ s _ e) _ _ _) =>
              let slice := String.Pos.Raw.extract source s e
              if slice == targetConst || slice.startsWith (targetConst ++ ".") then
                args.attach.foldl (fun current ⟨child, _⟩ =>
                  walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals child current) acc
              else
                let lastIdx := (slice.splitOn ".").length - 1
                let hits := dottedComponentByteEdits s.byteIdx slice oldShort newShort (minIdx := lastIdx)
                let line := (fileMap.toPosition s).line
                (acc.1, hits.foldl (fun a ed => a.push (ed, line, .dotIdent 0 ascribedType?)) acc.2)
            | _ => acc
        else if nowInQuot && (kind == ``Parser.Term.proj || kind == ``Parser.Term.pipeProj) then
          let accAfterRecv :=
            if h0 : 0 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[0]'h0) acc
            else acc
          let accAfterMethod :=
            if !hasDotText then accAfterRecv
            else
              let recvAscribed? : Option Name :=
                let rec unwrapParen (fuel : Nat) (s : Syntax) : Syntax :=
                  match fuel with
                  | 0 => s
                  | rem + 1 =>
                    if s.getKind == ``Parser.Term.paren then unwrapParen rem (s.getArgs[1]?.getD s)
                    else s
                match args[0]? with
                | some recv =>
                  let core := unwrapParen 8 recv
                  if core.getKind == ``Parser.Term.typeAscription then
                    core.getArgs[3]?.bind fun tyNode =>
                      extractAscribedTypeName? environment entryMod stack opened source tyNode
                  else none
                | none => none
              match args[2]? with
              | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                let slice := String.Pos.Raw.extract source s e
                let line := (fileMap.toPosition s).line
                -- Only component 0 belongs to `recvAscribed?`; chained components (`a.b`) have `none`.
                let hit0 :=
                  match componentByteEdit? s.byteIdx slice 0 oldShort newShort with
                  | some ed => #[(ed, line, QuotedDotKind.proj recvAscribed?)]
                  | none => #[]
                let restHits :=
                  (dottedComponentByteEdits s.byteIdx slice oldShort newShort (minIdx := 1)).map fun ed =>
                    (ed, line, QuotedDotKind.proj none)
                (accAfterRecv.1, accAfterRecv.2 ++ hit0 ++ restHits)
              | _ => accAfterRecv
          if kind == ``Parser.Term.pipeProj then
            if h4 : 4 < args.size then
              walkQuoted nowInQuot nextSkipDotted false stack opened none nextLocals (args[4]'h4) accAfterMethod
            else accAfterMethod
          else accAfterMethod
        else
          args.attach.foldl (fun current ⟨child, _⟩ =>
            walkQuoted nowInQuot nextSkipDotted nextSkipMacroLhs stack opened none nextLocals child current) acc
    | _ => acc
  termination_by sizeOf stx
  decreasing_by
    all_goals
      simp_wf
      first
      | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem (i := 0) (h := ‹_›)); omega)
      | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem (i := 1) (h := ‹_›)); omega)
      | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem (i := 2) (h := ‹_›)); omega)
      | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem (i := 3) (h := ‹_›)); omega)
      | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem (i := 4) (h := ‹_›)); omega)
      | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem (i := 5) (h := ‹_›)); omega)
      | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem (i := 6) (h := ‹_›)); omega)
      | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem (i := 7) (h := ‹_›)); omega)
      | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem (i := 8) (h := ‹_›)); omega)
      | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem ‹_›); omega)
      | (have := Array.sizeOf_lt_of_mem ‹_›; omega)
      | omega
  let rec walkCmd (fuel : Nat) (stack : ScopeStack) (opened : List OpenedScope)
      (stx : Syntax) (acc : Array ByteEdit × Array (ByteEdit × Nat × QuotedDotKind)) :
      ScopeStack × List OpenedScope × (Array ByteEdit × Array (ByteEdit × Nat × QuotedDotKind)) :=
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
      else if kind == ``Parser.Command.namespace || kind == ``Parser.Command.section then
        (stepNamespaceStack source stack stx, opened, acc)
      else if kind == ``Parser.Command.end then
        let nextStack := stepNamespaceStack source stack stx
        let nextOpened := opened.filter fun o => o.depth ≤ scopeDepth nextStack
        (nextStack, nextOpened, acc)
      else if kind == ``Parser.Command.open then
        let nextOpened :=
          match stx.getArgs[1]? with
          | some openDecl => applyOpenDeclToOpened source stack opened openDecl
          | none => opened
        (stack, nextOpened, acc)
      else
        (stack, opened, walkQuoted false false false stack opened none {} stx acc)
  let (_, _, (directEdits, dotHits)) :=
    cmds.foldl (init := ([], [], (#[], #[]))) fun (stack, opened, acc) cmd =>
      walkCmd 64 stack opened cmd acc
  let mut edits := directEdits
  if !dotHits.isEmpty then
    let mut candCache : Std.HashMap QuotedDotKind (Array (Bool × String)) := {}
    let mut macroExpCache : Std.HashMap (Bool × String) Bool := {}
    let checkMacroExp := fun (cache : Std.HashMap (Bool × String) Bool) (cPriv : Bool) (cName : String) => do
      match cache[(cPriv, cName)]? with
      | some v => return (v, cache)
      | none =>
        let v ← hasMacroExpandedUsageInIleans ileans cName oldShort cPriv entryMod entryMod
        return (v, cache.insert (cPriv, cName) v)
    for (edit, line, dotKind) in dotHits do
      let candidates :=
        match candCache[dotKind]? with
        | some c => c
        | none => findQuotedDotIdentCandidates environment entryMod oldShort dotKind
      if !candCache.contains dotKind then
        candCache := candCache.insert dotKind candidates
      let targetKey := (isPrivateTarget && entryMod == targetMod, targetConst)
      let matchesBatchOrTarget (cPriv : Bool) (cName : String) : Bool :=
        (cPriv == targetKey.1 && cName == targetConst) ||
        (if cPriv then batchGlobalRenames[(true, entryMod, cName)]? == some newShort
         else batchGlobalRenames[(false, "", cName)]? == some newShort)
      let allMatchBatch :=
        !candidates.isEmpty && candidates.contains targetKey &&
        candidates.all fun (cPriv, cName) => matchesBatchOrTarget cPriv cName
      if allMatchBatch then
        edits := edits.push edit
      else if candidates.size > 1 && candidates.contains targetKey then
        -- Attempt `.ilean` expansion-site back-linking disambiguation when `ileans` is available:
        -- if `targetKey` has macro-expanded usages in `ileans`, rule out any competing candidate
        -- that has neither macro-expanded usages nor any reference to its parent type in `entryMod`.
        let mut resolvedByBacklink := false
        if !ileans.isEmpty then
          let (targetHasExp, c1) ← checkMacroExp macroExpCache targetKey.1 targetKey.2
          macroExpCache := c1
          if targetHasExp then
            let mut allCompetitorsEliminated := true
            for (cPriv, cName) in candidates do
              if !matchesBatchOrTarget cPriv cName then
                let parentRefd :=
                  match entryIlean? with
                  | some ei => parentPrefixReferencedInIlean ei cName
                  | none => true
                if parentRefd then
                  allCompetitorsEliminated := false
                else
                  let (cHasExp, c2) ← checkMacroExp macroExpCache cPriv cName
                  macroExpCache := c2
                  if cHasExp then
                    allCompetitorsEliminated := false
            resolvedByBacklink := allCompetitorsEliminated
        if resolvedByBacklink then
          edits := edits.push edit
        else
          let names := candidates.toList.map Prod.snd
          IO.eprintln s!"[name-tree] Warning: ambiguous macro-quoted `.{oldShort}` at {filePath}:{line} (candidates: {String.intercalate ", " names}); skipped."
  return edits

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

/-- Return all non-internal constants `(isPrivInMod, userName)` in `env` (including `private`
    declarations belonging to `entryMod`) whose final name segment equals `shortMethod` and whose
    type has a `forallE` binder named `binderName`. -/
private def findQuotedMethodCandidates (env : Environment) (entryMod shortMethod binderName : String) :
    Array (Bool × String) :=
  let privPrefix := s!"_private.{entryMod}.0."
  env.constants.fold (init := #[]) fun acc constName constInfo =>
    let (isPrivInMod, userName?) : Bool × Option Name :=
      if constName.toString.startsWith privPrefix then
        match Lean.privateToUserName? constName with
        | some u => if u.isInternalDetail then (false, none) else (true, some u)
        | none => (false, none)
      else if Lean.isPrivateName constName || constName.isInternalDetail then (false, none)
      else (false, some constName)
    match userName? with
    | some (.str parent lastSeg) =>
      if parent != .anonymous && lastSeg == shortMethod && exprHasForallBinder env 64 constInfo.type binderName then
        let cand := (isPrivInMod, (Name.str parent lastSeg).toString)
        if acc.contains cand then acc else acc.push cand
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
  quotStack : ScopeStack := []
  quotOpened : List OpenedScope := []
  argStartByte : Nat
  argEndByte : Nat
  argLine : Nat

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
        else if k == ``Parser.Term.paren then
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
        else if kind == ``Parser.Term.dotIdent then
          match projArgs[1]? with
          | some (Syntax.ident _ _ val _) =>
            match val.eraseMacroScopes with
            | .str _ lastSeg => (none, some lastSeg)
            | _ => (none, none)
          | _ => (none, none)
        else (none, none)
      | _ => (none, none)
    let rec walkApp (inQuot : Bool) (stack : ScopeStack) (opened : List OpenedScope)
        (stx : Syntax) (acc : Std.HashMap String (Array NamedArgAppSite)) :
        Std.HashMap String (Array NamedArgAppSite) :=
      match stx with
      | .node _ kind args =>
        if kind == ``Parser.Term.dynamicQuot then
          if h : 3 < args.size then
            walkApp true stack opened (args[3]'h) acc
          else acc
        else if kind == ``Parser.Term.open || kind == ``Parser.Tactic.open then
          let nextOpened :=
            match args[1]? with
            | some openDecl => applyOpenDeclToOpened source stack opened openDecl
            | none => opened
          if h3 : 3 < args.size then walkApp inQuot stack nextOpened (args[3]'h3) acc else acc
        else if kind == ``Parser.Command.in &&
            (args[0]?.map (fun h => h.getKind == ``Parser.Command.open || h.getKind == ``Parser.Command.namespace) |>.getD false) then
          let nextStack :=
            match args[0]? with
            | some h => if h.getKind == ``Parser.Command.namespace then stepNamespaceStack source stack h else stack
            | none => stack
          let nextOpened :=
            match args[0]?.bind (fun h => if h.getKind == ``Parser.Command.open then h.getArgs[1]? else none) with
            | some openDecl => applyOpenDeclToOpened source nextStack opened openDecl
            | none => opened
          if h2 : 2 < args.size then walkApp inQuot nextStack nextOpened (args[2]'h2) acc else acc
        else
          let nowInQuot :=
            if syntaxIsAntiquot stx then false
            else inQuot || syntaxIsQuot stx
          let recordNamedArgs (fn : Syntax) (argsNode : Syntax) (isPipeProj : Bool)
              (cur : Std.HashMap String (Array NamedArgAppSite)) :
              Std.HashMap String (Array NamedArgAppSite) :=
            let coreFn := unwrapCallee 8 fn
            let fnStart? := coreFn.getPos?.map (·.byteIdx)
            let fnEnd? := coreFn.getTailPos?.map (·.byteIdx)
            let fnIdentText? :=
              if isPipeProj then none
              else
                match coreFn with
                | .ident (.original _ s _ e) _ _ _ => some (String.Pos.Raw.extract source s e)
                | _ => none
            let (projIdentName?, projMethod?) :=
              if isPipeProj then
                match coreFn with
                | .ident _ _ val _ =>
                  match val.eraseMacroScopes with
                  | .str _ lastSeg => (none, some lastSeg)
                  | _ => (none, none)
                | _ => (none, none)
              else extractProjInfo coreFn
            argsNode.getArgs.foldl (init := cur) fun current arg =>
              if arg.getKind == ``Parser.Term.namedArgument then
                match arg.getArgs[1]? with
                | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                  let argName := String.Pos.Raw.extract source s e
                  let site : NamedArgAppSite := {
                    inQuot := nowInQuot
                    fnStart?, fnEnd?, fnIdentText?, projIdentName?, projMethod?
                    quotStack := if nowInQuot then stack else []
                    quotOpened := if nowInQuot then opened else []
                    argStartByte := s.byteIdx
                    argEndByte := e.byteIdx
                    argLine := (fileMap.toPosition s).line
                  }
                  current.insert argName ((current.getD argName #[]).push site)
                | _ => current
              else current
          let accWithArgs :=
            if kind == ``Parser.Term.app then
              match args[0]?, args[1]? with
              | some fn, some argsNode => recordNamedArgs fn argsNode false acc
              | _, _ => acc
            else if kind == ``Parser.Term.pipeProj then
              match args[2]?, args[4]? with
              | some methodIdent, some argsNode => recordNamedArgs methodIdent argsNode true acc
              | _, _ => acc
            else acc
          args.attach.foldl (fun current ⟨child, _⟩ => walkApp nowInQuot stack opened child current) accWithArgs
      | _ => acc
    termination_by sizeOf stx
    decreasing_by
      all_goals
        first
        | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem ‹_›); simp_wf; omega)
        | (have := Array.sizeOf_lt_of_mem ‹_›; simp_wf; omega)
    let rec walkCmdApps (fuel : Nat) (stack : ScopeStack) (opened : List OpenedScope)
        (stx : Syntax) (acc : Std.HashMap String (Array NamedArgAppSite)) :
        ScopeStack × List OpenedScope × Std.HashMap String (Array NamedArgAppSite) :=
      match fuel with
      | 0 => (stack, opened, acc)
      | remaining + 1 =>
        let kind := stx.getKind
        if kind == ``Parser.Command.in then
          match stx.getArgs[0]?, stx.getArgs[2]? with
          | some hdr, some body =>
            let (stack1, opened1, acc1) := walkCmdApps remaining stack opened hdr acc
            let (_, _, acc2) := walkCmdApps remaining stack1 opened1 body acc1
            (stack, opened, acc2)
          | _, _ => (stack, opened, acc)
        else if kind == ``Parser.Command.namespace || kind == ``Parser.Command.section then
          (stepNamespaceStack source stack stx, opened, acc)
        else if kind == ``Parser.Command.end then
          let nextStack := stepNamespaceStack source stack stx
          let nextOpened := opened.filter fun o => o.depth ≤ scopeDepth nextStack
          (nextStack, nextOpened, acc)
        else if kind == ``Parser.Command.open then
          let nextOpened :=
            match stx.getArgs[1]? with
            | some openDecl => applyOpenDeclToOpened source stack opened openDecl
            | none => opened
          (stack, nextOpened, acc)
        else
          (stack, opened, walkApp false stack opened stx acc)
    let (_, _, sitesByArg) :=
      cmds.foldl (init := ([], [], {})) fun (stack, opened, acc) cmd =>
        walkCmdApps 64 stack opened cmd acc
    let result := some (fileMap, sitesByArg)
    namedArgSitesCache.modify fun m => m.insert cacheKey result
    return result

/-- Collect cross-file `FileRenamePlan`s for named arguments `(oldLocal := ...)` at all `.ilean`
    call sites and macro-quoted calls (including dot-projection calls) of `(parentMod, parentConst)`
    using Lean's real `Parser.parseCommand` `Term.app` + `Term.namedArgument` `Syntax` AST. -/
def collectNamedArgCallPlans (ileans : Array LoadedModuleIlean)
    (parentMod parentConst oldLocal newLocal : String) : IO (Array FileRenamePlan) := do
  let mut plans : Array FileRenamePlan := #[]
  let privPrefix := s!"_private.{parentMod}.0."
  let userParentConst :=
    if parentConst.startsWith privPrefix then (parentConst.drop privPrefix.length).toString
    else parentConst
  let key : Lsp.RefIdent := .const parentMod userParentConst
  let privKey : Lsp.RefIdent := .const parentMod s!"{privPrefix}{userParentConst}"
  let shortMethod := (userParentConst.splitOn ".").getLastD userParentConst
  let isPrivateParent : Bool :=
    parentConst.startsWith privPrefix ||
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
    let allowQuotedMatch := !isPrivateParent || modStr == parentMod
    let canMatchQuotedProj := userParentConst.contains '.' && (!isPrivateParent || modStr == parentMod)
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
            allowQuotedMatch && hasNamedArgText && source.contains '`' &&
              ((source.splitOn userParentConst).length > 1 || (source.splitOn shortMethod).length > 1)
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
      let matchesDirect ← do
        if matchesUsage then
          pure true
        else if site.inQuot && allowQuotedMatch then
          match site.fnIdentText? with
          | some fnText =>
            let env ← match entryEnv? with
              | some env => pure env
              | none =>
                let env ← loadModuleEnvironmentCached modStr
                entryEnv? := some env
                pure env
            let importsParent := modStr == parentMod || env.header.moduleNames.contains parentMod.toName
            if !importsParent then pure false
            else
              match resolveIdentInScope env modStr site.quotStack site.quotOpened fnText with
              | some (resolvedPriv, full, _) =>
                pure (full == userParentConst && resolvedPriv == (isPrivateParent && modStr == parentMod))
              | none => pure false
          | none => pure false
        else pure false
      if matchesDirect then
        directEdits := directEdits.push {
          startByte := site.argStartByte, endByte := site.argEndByte, replacement := newLocal
        }
      else if site.inQuot && canMatchQuotedProj && site.projMethod? == some shortMethod then
        let env ← match entryEnv? with
          | some env => pure env
          | none =>
            let env ← loadModuleEnvironmentCached modStr
            entryEnv? := some env
            pure env
        let importsParent := modStr == parentMod || env.header.moduleNames.contains parentMod.toName
        if importsParent then
          let isProjMatch :=
            match site.projIdentName? with
            | some clean =>
              clean.toString == userParentConst ||
                (!(env.contains clean) &&
                 !(env.contains (Lean.mkPrivateNameCore modStr.toName clean)) &&
                 (resolveIdentInScope env modStr site.quotStack site.quotOpened clean.toString).isNone)
            | none => true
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
      let targetKey := (isPrivateParent && modStr == parentMod, userParentConst)
      if quotedProjCandidates == #[targetKey] then
        edits := edits ++ quotedProjHits.map Prod.fst
      else if quotedProjCandidates.size > 1 && quotedProjCandidates.contains targetKey then
        let names := quotedProjCandidates.toList.map Prod.snd
        for (_, line) in quotedProjHits do
          IO.eprintln s!"[name-tree] Warning: ambiguous macro-quoted `.{shortMethod} ({oldLocal} := ...)` at {entry.sourcePath}:{line} (candidates: {String.intercalate ", " names}); skipped."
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
  let goLetDecl (decl : Syntax) (cur : Array ByteEdit) : Array ByteEdit :=
    let dArgs := decl.getArgs
    let inner := if dArgs.size == 1 then dArgs[0]! else decl
    let iArgs := inner.getArgs
    if inner.getKind == ``Parser.Term.letIdDecl then
      let binders := iArgs[1]?.map Syntax.getArgs |>.getD #[]
      let (bShadowed, cur) := goBList binders cur
      if bShadowed then cur
      else
        let cur := match iArgs[2]? with | some ty => go ty cur | none => cur
        match iArgs[4]? with | some rhs => go rhs cur | none => cur
    else if inner.getKind == ``Parser.Term.letPatDecl then
      -- `[0]=pat, [1]=optMatchFallback, [2]=optTypeSpec, [3]=":=", [4]=rhs`
      let cur := match iArgs[2]? with | some ty => go ty cur | none => cur
      match iArgs[4]? with | some rhs => go rhs cur | none => cur
    else if inner.getKind == ``Parser.Term.letEqnsDecl then
      let binders := iArgs[1]?.map Syntax.getArgs |>.getD #[]
      let (bShadowed, cur) := goBList binders cur
      if bShadowed then cur
      else
        let cur := match iArgs[2]? with | some ty => go ty cur | none => cur
        match iArgs[3]? with | some alts => go alts cur | none => cur
    else cur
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
      let acc := goLetDecl decl acc
      if letOrHaveDeclBindsName decl oldShort then acc
      else args.extract 3 args.size |>.foldl (fun cur c => go c cur) acc
    else if kind == ``Parser.Term.byTactic then
      match args[1]? with
      | some tacticSeq => go tacticSeq acc
      | none => acc
    else if kind == ``Parser.Tactic.tacticSeq then
      let seqInner := args[0]?.getD Syntax.missing
      let items :=
        if seqInner.getKind == ``Parser.Tactic.tacticSeqBracketed then
          seqInner.getArgs[1]?.map Syntax.getArgs |>.getD #[]
        else if seqInner.getKind == ``Parser.Tactic.tacticSeq1Indented then
          seqInner.getArgs[0]?.map Syntax.getArgs |>.getD #[]
        else #[seqInner]
      let walkInductionAlts (altsOpt : Option Syntax) (cur : Array ByteEdit) : Array ByteEdit :=
        match altsOpt with
        | none => cur
        | some altsWrap =>
          altsWrap.getArgs.foldl (init := cur) fun acc0 altsNode =>
            let altList := altsNode.getArgs[2]?.map Syntax.getArgs |>.getD #[]
            altList.foldl (init := acc0) fun acc1 alt =>
              if alt.getKind == ``Parser.Tactic.inductionAlt then
                let lhsBinds :=
                  match alt.getArgs[0]? with
                  | some lhss =>
                    lhss.getArgs.any fun lhs =>
                      lhs.getArgs[2]?.map (binderSyntaxBindsName · oldShort) |>.getD false
                  | none => false
                if lhsBinds then acc1
                else match alt.getArgs[1]?.bind (·.getArgs[1]?) with | some rhs => go rhs acc1 | none => acc1
              else acc1
      let walkElimTargets (tgtsOpt : Option Syntax) (cur : Array ByteEdit) : Bool × Array ByteEdit :=
        match tgtsOpt with
        | none => (false, cur)
        | some tgts =>
          tgts.getArgs.foldl (init := (false, cur)) fun (sh, a) t =>
            if t.getKind == ``Parser.Tactic.elimTarget then
              let a := match t.getArgs[1]? with | some term => go term a | none => a
              let sh := sh || (t.getArgs[0]?.map (binderSyntaxBindsName · oldShort) |>.getD false)
              (sh, a)
            else (sh, a)
      let (_, acc') := items.foldl (init := (false, acc)) fun (shadowed, cur) item =>
        if shadowed then (true, cur)
        else
          let tk := item.getKind
          if tk == ``Parser.Tactic.tacticHave__ || tk == ``Parser.Tactic.tacticLet__ ||
              tk == ``Parser.Tactic.tacticHaveI__ || tk == ``Parser.Tactic.tacticLetI__ then
            let decl := item.getArgs[2]?.getD Syntax.missing
            let cur := goLetDecl decl cur
            if letOrHaveDeclBindsName decl oldShort then (true, cur) else (false, cur)
          else if tk == ``Parser.Tactic.case then
            let caseArgs := item.getArgs[1]?.map Syntax.getArgs |>.getD #[]
            let bindsOld := caseArgs.any fun ca =>
              ca.getArgs[1]?.map (binderSyntaxBindsName · oldShort) |>.getD false
            let cur := if bindsOld then cur else match item.getArgs[3]? with | some body => go body cur | none => cur
            (false, cur)
          else if tk == ``Parser.Tactic.intro || tk == ``Parser.Tactic.renameI || tk == ``Parser.Tactic.rintro then
            if binderSyntaxBindsName item oldShort then (true, cur) else (false, cur)
          else if tk == ``Parser.Tactic.cases then
            let (tgtShadowed, cur) := walkElimTargets item.getArgs[1]? cur
            let cur := match item.getArgs[2]? with | some usg => go usg cur | none => cur
            let cur := if tgtShadowed then cur else walkInductionAlts item.getArgs[3]? cur
            (tgtShadowed, cur)
          else if tk == ``Parser.Tactic.induction then
            let (tgtShadowed, cur) := walkElimTargets item.getArgs[1]? cur
            let cur := match item.getArgs[2]? with | some usg => go usg cur | none => cur
            let cur := match item.getArgs[3]? with | some gen => go gen cur | none => cur
            let cur := if tgtShadowed then cur else walkInductionAlts item.getArgs[4]? cur
            (tgtShadowed, cur)
          else if tk == ``Parser.Tactic.rcases then
            let (tgtShadowed, cur) := walkElimTargets item.getArgs[1]? cur
            let patBinds := item.getArgs[2]?.map (binderSyntaxBindsName · oldShort) |>.getD false
            (tgtShadowed || patBinds, cur)
          else if tk == ``Parser.Tactic.obtain then
            let cur := match item.getArgs[2]? with | some ty => go ty cur | none => cur
            let cur := match item.getArgs[3]? with | some rhs => go rhs cur | none => cur
            let patBinds := item.getArgs[1]?.map (binderSyntaxBindsName · oldShort) |>.getD false
            (patBinds, cur)
          else
            (false, go item cur)
      acc'
    else if kind == ``Parser.Term.doIf then
      let visitDoIfCond (cond : Syntax) (cur : Array ByteEdit) : Bool × Bool × Array ByteEdit :=
        let ck := cond.getKind
        if ck == ``Parser.Term.doIfProp then
          let cur := match cond.getArgs[1]? with | some c => go c cur | none => cur
          let binds := cond.getArgs[0]?.map (binderSyntaxBindsName · oldShort) |>.getD false
          (binds, binds, cur)
        else if ck == ``Parser.Term.doIfLet then
          let cur := match cond.getArgs[2]? with | some rhs => go rhs cur | none => cur
          let binds := cond.getArgs[1]?.map (binderSyntaxBindsName · oldShort) |>.getD false
          (binds, false, cur)
        else
          (false, false, go cond cur)
      let (thenSh, elseSh, acc) :=
        match args[1]? with
        | some cond => visitDoIfCond cond acc
        | none => (false, false, acc)
      let acc := if thenSh then acc else match args[3]? with | some t => go t acc | none => acc
      if elseSh then acc
      else
        let (finalElseSh, acc) : Bool × Array ByteEdit :=
          match args[4]? with
          | some elseIfs =>
            elseIfs.getArgs.foldl (init := (false, acc)) fun ((eSh, cur) : Bool × Array ByteEdit) (eif : Syntax) =>
              if eSh then (true, cur)
              else
                let (tSh, nextESh, cur) :=
                  match eif.getArgs[1]? with
                  | some cond => visitDoIfCond cond cur
                  | none => (false, false, cur)
                let cur := if tSh then cur else match eif.getArgs[3]? with | some t => go t cur | none => cur
                (nextESh, cur)
          | none => (false, acc)
        if finalElseSh then acc
        else match args[5]? with | some els => go els acc | none => acc
    else if kind == ``Parser.Term.do then
      match args[1]? with
      | some doSeq => go doSeq acc
      | none => acc
    else if kind == ``Parser.Term.doSeqIndent || kind == ``Parser.Term.doSeqBracketed then
      let items :=
        if kind == ``Parser.Term.doSeqBracketed then
          args[1]?.map Syntax.getArgs |>.getD #[]
        else
          args[0]?.map Syntax.getArgs |>.getD #[]
      let (_, acc') := items.foldl (init := (false, acc)) fun (shadowed, cur) item =>
        if shadowed then (true, cur)
        else
          let elem := item.getArgs[0]?.getD item
          let ek := elem.getKind
          if ek == ``Parser.Term.doLet then
            let decl := elem.getArgs[3]?.getD Syntax.missing
            let cur := goLetDecl decl cur
            if letOrHaveDeclBindsName decl oldShort then (true, cur) else (false, cur)
          else if ek == ``Parser.Term.doHave then
            let decl := elem.getArgs[2]?.getD Syntax.missing
            let cur := goLetDecl decl cur
            if letOrHaveDeclBindsName decl oldShort then (true, cur) else (false, cur)
          else if ek == ``Parser.Term.doLetRec then
            let decls := elem.getArgs[1]?.bind (·.getArgs[0]?) |>.map Syntax.getArgs |>.getD #[]
            let bindsOld := decls.any fun d =>
              if d.getKind == ``Parser.Term.letRecDecl then
                match d.getArgs[2]? with
                | some letDecl => letOrHaveDeclBindsName letDecl oldShort
                | none => false
              else false
            if bindsOld then (true, cur)
            else
              let cur := decls.foldl (init := cur) fun a d =>
                if d.getKind == ``Parser.Term.letRecDecl then
                  match d.getArgs[2]? with
                  | some letDecl => goLetDecl letDecl a
                  | none => a
                else a
              (false, cur)
          else if ek == ``Parser.Term.doLetArrow then
            let decl := elem.getArgs[3]?.getD Syntax.missing
            let inner := if decl.getArgs.size == 1 then decl.getArgs[0]?.getD decl else decl
            let cur := match inner.getArgs[1]? with | some ty => go ty cur | none => cur
            let cur := match inner.getArgs[3]? with | some rhs => go rhs cur | none => cur
            if inner.getKind == ``Parser.Term.doPatDecl then
              let cur := match inner.getArgs[4]?.bind (·.getArgs[1]?) with | some fb => go fb cur | none => cur
              if inner.getArgs[0]?.map (binderSyntaxBindsName · oldShort) |>.getD false then (true, cur)
              else
                let cur := match inner.getArgs[4]?.bind (·.getArgs[2]?) with | some cont => go cont cur | none => cur
                (false, cur)
            else
              if inner.getArgs[0]?.map (binderSyntaxBindsName · oldShort) |>.getD false then (true, cur)
              else (false, cur)
          else if ek == ``Parser.Term.doLetElse then
            let cur := match elem.getArgs[5]? with | some rhs => go rhs cur | none => cur
            let cur := match elem.getArgs[7]? with | some els => go els cur | none => cur
            if elem.getArgs[3]?.map (binderSyntaxBindsName · oldShort) |>.getD false then (true, cur)
            else
              let cur := match elem.getArgs[8]? with | some cont => go cont cur | none => cur
              (false, cur)
          else if ek == ``Parser.Term.doFor then
            let decls := elem.getArgs[1]?.map Syntax.getArgs |>.getD #[]
            let (forShadowed, cur) := decls.foldl (init := (false, cur)) fun (sh, a) d =>
              if d.getKind == ``Parser.Term.doForDecl then
                let a := match d.getArgs[3]? with | some col => go col a | none => a
                let sh := sh ||
                  (d.getArgs[0]?.map (binderSyntaxBindsName · oldShort) |>.getD false) ||
                  (d.getArgs[1]?.map (binderSyntaxBindsName · oldShort) |>.getD false)
                (sh, a)
              else (sh, a)
            let cur := if forShadowed then cur else match elem.getArgs[5]? with | some body => go body cur | none => cur
            (false, cur)
          else
            (false, go elem cur)
      acc'
    else if kind == ``Parser.Term.letrec then
      let decls := args[1]?.bind (·.getArgs[0]?) |>.map Syntax.getArgs |>.getD #[]
      let bindsOld := decls.any fun d =>
        if d.getKind == ``Parser.Term.letRecDecl then
          match d.getArgs[2]? with
          | some letDecl => letOrHaveDeclBindsName letDecl oldShort
          | none => false
        else false
      if bindsOld then acc
      else
        let acc := decls.foldl (init := acc) fun cur d =>
          if d.getKind == ``Parser.Term.letRecDecl then
            match d.getArgs[2]? with
            | some letDecl => goLetDecl letDecl cur
            | none => cur
          else cur
        match args[3]? with
        | some body => go body acc
        | none => acc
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

/-- Collect `@[app_delab oldName]` and `@[delab app.oldName]` byte edits using Lean's real parser
    and active `(stack, opened)` scope resolution. -/
private def collectDelabAttrEditsInSource (environment : Environment) (source filePath targetConst oldShort newShort : String)
    (entryMod targetMod : String) (isPrivateTarget : Bool) : IO (Array ByteEdit) := do
  let cmds ← parseFileCommandsCached environment source filePath
  let tParts := targetConst.splitOn "."
  let resolveDelabIdent (stack : ScopeStack) (opened : List OpenedScope) (startByte : Nat) (slice : String)
      (acc : Array ByteEdit) : Array ByteEdit :=
    match resolveIdentInScope environment entryMod stack opened slice with
    | some (isPriv, resolvedFull, pfxLen) =>
      let privOk := if isPrivateTarget then isPriv && entryMod == targetMod else !isPriv
      if privOk && (resolvedFull == targetConst || resolvedFull.startsWith (targetConst ++ ".")) then
        let hasRoot := slice.startsWith "_root_."
        let targetIdx := tParts.length - 1 + (if hasRoot then 1 else 0) - pfxLen
        if tParts.length > pfxLen then
          match componentByteEdit? startByte slice targetIdx oldShort newShort with
          | some edit => acc.push edit
          | none => acc
        else acc
      else acc
    | none => acc
  let rec walk (fuel : Nat) (stack : ScopeStack) (opened : List OpenedScope)
      (stx : Syntax) (acc : Array ByteEdit) : ScopeStack × List OpenedScope × Array ByteEdit :=
    match fuel with
    | 0 => (stack, opened, acc)
    | remaining + 1 =>
      match stx with
      | .node _ kind args =>
        if kind == ``Parser.Command.in then
          match args[0]?, args[2]? with
          | some hdr, some body =>
            let (stack1, opened1, acc1) := walk remaining stack opened hdr acc
            let (_, _, acc2) := walk remaining stack1 opened1 body acc1
            (stack, opened, acc2)
          | _, _ => (stack, opened, acc)
        else if kind == ``Parser.Command.namespace || kind == ``Parser.Command.section then
          (stepNamespaceStack source stack stx, opened, acc)
        else if kind == ``Parser.Command.end then
          let nextStack := stepNamespaceStack source stack stx
          let nextOpened := opened.filter fun o => o.depth ≤ scopeDepth nextStack
          (nextStack, nextOpened, acc)
        else if kind == ``Parser.Command.open then
          let nextOpened :=
            match args[1]? with
            | some openDecl => applyOpenDeclToOpened source stack opened openDecl
            | none => opened
          (stack, nextOpened, acc)
        else if kind == `Lean.PrettyPrinter.Delaborator.attrApp_delab_ then
          let acc' :=
            match args[1]? with
            | some (Syntax.ident (.original _ s _ e) _ _ _) =>
              resolveDelabIdent stack opened s.byteIdx (String.Pos.Raw.extract source s e) acc
            | _ => acc
          (stack, opened, acc')
        else if kind == ``Parser.Attr.simple then
          let acc' :=
            match args[0]?, args[1]? with
            | some (Syntax.ident (.original _ as _ ae) _ _ _), some argNode =>
              let attrName := String.Pos.Raw.extract source as ae
              if attrName == "app_delab" then
                match argNode.getArgs[0]? with
                | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                  resolveDelabIdent stack opened s.byteIdx (String.Pos.Raw.extract source s e) acc
                | _ => acc
              else if attrName == "delab" then
                match argNode.getArgs[0]? with
                | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                  let slice := String.Pos.Raw.extract source s e
                  if slice.startsWith "app." then
                    let innerSlice := (slice.drop 4).toString
                    resolveDelabIdent [] [] (s.byteIdx + 4) innerSlice acc
                  else acc
                | _ => acc
              else acc
            | _, _ => acc
          (stack, opened, acc')
        else
          args.foldl (init := (stack, opened, acc)) fun (st, op, cur) child =>
            walk remaining st op child cur
      | _ => (stack, opened, acc)
  let (_, _, edits) := cmds.foldl (init := ([], [], #[])) fun (st, op, cur) cmd =>
    walk (source.length + 1) st op cmd cur
  return edits

/-- Collect all workspace-defined `Lean.Option` constant names equal to `targetConst` or under
    `targetConst ++ "."`, so `set_option` edits never touch built-in Lean options or non-option defs. -/
private def collectWorkspaceOptionNames (ileans : Array LoadedModuleIlean)
    (targetModule targetConst : String) (isPrivateTarget : Bool) : IO (Std.HashSet String) := do
  let mut result : Std.HashSet String := {}
  let prefixDot := targetConst ++ "."
  for entry in ileans do
    let entryMod := entry.ilean.module.toString
    if isPrivateTarget && entryMod != targetModule then
      continue
    let mut candidates : Array (String × String) := #[]
    for (ident, refInfo) in entry.ilean.references do
      match ident, refInfo.definition? with
      | .const modName constName, some _ =>
        if modName == entryMod then
          let privPrefix := s!"_private.{entryMod}.0."
          let isPriv := constName.startsWith privPrefix
          let userConst := if isPriv then (constName.drop privPrefix.length).toString else constName
          if userConst == targetConst || userConst.startsWith prefixDot then
            if !isPriv || isPrivateTarget then
              candidates := candidates.push (constName, userConst)
      | _, _ => pure ()
    if !candidates.isEmpty then
      let entryEnv ← loadModuleEnvironmentCached entryMod
      for (rawConst, userConst) in candidates do
        match entryEnv.find? rawConst.toName with
        | some cinfo =>
          if cinfo.type.isAppOf ``Lean.Option then
            result := result.insert userConst
        | none => pure ()
  return result

/-- Collect `set_option <optName>` (command, term, and tactic forms) byte edits for verified
    workspace `Lean.Option` constants in `workspaceOptionNames` using Lean's real parser. -/
private def collectSetOptionEditsInSource (environment : Environment) (source filePath targetConst oldShort newShort : String)
    (workspaceOptionNames : Std.HashSet String) : IO (Array ByteEdit) := do
  if workspaceOptionNames.isEmpty then return #[]
  let cmds ← parseFileCommandsCached environment source filePath
  let tParts := targetConst.splitOn "."
  let rec walk : Syntax → Array ByteEdit → Array ByteEdit
    | .node _ kind args, acc =>
      let acc' :=
        if kind == ``Parser.Command.set_option || kind == ``Parser.Term.set_option || kind == ``Parser.Tactic.set_option then
          match args[1]? with
          | some (Syntax.ident (.original _ s _ e) _ _ _) =>
            let slice := String.Pos.Raw.extract source s e
            if workspaceOptionNames.contains slice && tParts.length > 0 then
              match componentByteEdit? s.byteIdx slice (tParts.length - 1) oldShort newShort with
              | some edit => acc.push edit
              | none => acc
            else acc
          | _ => acc
        else acc
      args.foldl (fun cur child => walk child cur) acc'
    | _, acc => acc
  return cmds.foldl (fun acc cmd => walk cmd acc) #[]

/-- Find all auto-generated `Child.to<oldShort>` parent-structure projection constants across `ileans`
    whose owning child structure directly extends `parentStructName` via `projFn == Child.to<oldShort>`. -/
private def collectToParentProjTargets (ileans : Array LoadedModuleIlean)
    (parentStructName : Name) (oldShort : String) : IO (Array (String × String)) := do
  let oldToProj := "to" ++ oldShort
  let suffix := "." ++ oldToProj
  let mut seen : Std.HashSet (String × String) := {}
  let mut targets : Array (String × String) := #[]
  for entry in ileans do
    let entryMod := entry.ilean.module.toString
    let mut candidates : Array String := #[]
    for (ident, refInfo) in entry.ilean.references do
      match ident, refInfo.definition? with
      | .const modName constName, some _ =>
        if modName == entryMod then
          let privPrefix := s!"_private.{entryMod}.0."
          let userConst :=
            if constName.startsWith privPrefix then (constName.drop privPrefix.length).toString
            else constName
          if userConst.endsWith suffix then
            candidates := candidates.push userConst
      | _, _ => pure ()
    if !candidates.isEmpty then
      let entryEnv ← loadModuleEnvironmentCached entryMod
      for userConst in candidates do
        let childStr := (userConst.dropEnd suffix.length).toString
        let childName :=
          if (Lean.getStructureInfo? entryEnv childStr.toName).isSome then childStr.toName
          else s!"_private.{entryMod}.0.{childStr}".toName
        match Lean.getStructureInfo? entryEnv childName with
        | some sinfo =>
          let matchesParent := sinfo.parentInfo.any fun p =>
            p.structName == parentStructName &&
              (match p.projFn with | .str _ projShort => projShort == oldToProj | _ => false)
          if matchesParent && !seen.contains (entryMod, userConst) then
            seen := seen.insert (entryMod, userConst)
            targets := targets.push (entryMod, userConst)
        | none => pure ()
  return targets

/-- Collect all cross-file `FileRenamePlan`s for renaming global constant `targetModule`/`targetConst`. -/
def collectGlobalRenamePlans (ileans : Array LoadedModuleIlean)
    (targetModule targetConst oldShort newShort : String)
    (batchGlobalRenames : Std.HashMap (Bool × String × String) String := {})
    (includeToParent : Bool := true) : IO (Array FileRenamePlan) := do
  let mut plans : Array FileRenamePlan := #[]
  let mut totalQuotationEdits : Nat := 0
  let mut macroExpansionSites : Array (String × Nat) := #[]
  let isPrivateTarget := isPrivateTargetInIleans ileans targetModule targetConst
  let isPureNamespace := !isPrivateTarget && !moduleDefinesPublicConst ileans targetModule targetConst
  let workspaceOptionNames ← collectWorkspaceOptionNames ileans targetModule targetConst isPrivateTarget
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
    let mut directUsageLocs : Array Lsp.RefInfo.Location := #[]
    let mut childLocs : Array (Lsp.RefInfo.Location × Nat) := #[]
    for (ident, refInfo) in entry.ilean.references do
      match ident with
      | .const modName constName =>
        if modName == targetModule && matchesIleanConstName constName targetModule targetConst then
          if let some defLoc := refInfo.definition? then directLocs := directLocs.push defLoc
          directLocs := directLocs ++ refInfo.usages
          directUsageLocs := directUsageLocs ++ refInfo.usages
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
    let source ← readFileCached entry.sourcePath
    let hasQuotCandidate :=
      !shadowedByLocal && source.contains '`' &&
      ((source.splitOn targetConst).length > 1 ||
        ((!isPrivateTarget || entryMod == targetModule) && (source.splitOn oldShort).length > 1))
    let hasKindCandidate := !shadowedByLocal && (source.splitOn "kind").length > 1 && (source.splitOn oldShort).length > 1
    let hasDelabCandidate := !shadowedByLocal && (source.splitOn "delab").length > 1 && (source.splitOn oldShort).length > 1
    let hasSetOptCandidate := !shadowedByLocal && (source.splitOn "set_option").length > 1 && (source.splitOn oldShort).length > 1
    let hasNsCandidate :=
      !shadowedByLocal &&
      (source.splitOn oldShort).length > 1 &&
      ((source.splitOn "namespace").length > 1 || (source.splitOn "open").length > 1 ||
       (source.splitOn "export").length > 1)
    let hasExtendsCandidate :=
      isStructField && (source.splitOn "extends").length > 1 && (source.splitOn oldShort).length > 1
    if !directLocs.isEmpty || !childLocs.isEmpty || hasQuotCandidate || hasKindCandidate || hasDelabCandidate || hasSetOptCandidate || hasNsCandidate || hasExtendsCandidate then
      let fileMap := FileMap.ofString source
      let entryEnv ← loadModuleEnvironmentCached entryMod
      let importsTarget := isPureNamespace || entryMod == targetModule || entryEnv.header.moduleNames.contains targetModule.toName
      let (punnedRanges, skipBareRanges, structFieldLvalRanges) ←
        if !directLocs.isEmpty && (source.contains '{' || (source.splitOn "where").length > 1) then
          let cmds ← parseFileCommandsCached entryEnv source entry.sourcePath
          let rawPunned := collectPunnedStructFieldRanges cmds
          if isStructField then
            let skipBodies :=
              if rawPunned.isEmpty then #[]
              else collectPunnedPatternBodyRanges cmds source oldShort rawPunned
            let lvalRanges :=
              if skipBodies.isEmpty then {}
              else collectStructFieldLvalRanges cmds
            pure (rawPunned, skipBodies, lvalRanges)
          else
            let constRanges := collectConstUsageRanges entry.ilean fileMap (some (targetModule, targetConst))
            let filtered := rawPunned.fold (init := ({} : Std.HashSet (Nat × Nat))) fun acc rng =>
              if constRanges.contains rng then acc.insert rng else acc
            pure (filtered, #[], {})
        else pure ({}, #[], {})
      let directEdits := collectEditsFromLocations entryEnv source fileMap directLocs oldShort newShort false punnedRanges isStructField skipBareRanges structFieldLvalRanges
      for u in directUsageLocs do
        let (s, e) := locationToByteRange fileMap u
        if s < e && e ≤ source.utf8ByteSize then
          let slice := String.Pos.Raw.extract source ⟨s⟩ ⟨e⟩
          let lastComp := (slice.splitOn ".").getLastD slice
          if lastComp != oldShort && slice.front.isAlpha then
            macroExpansionSites := macroExpansionSites.push (entry.sourcePath, u.startPosLine + 1)
      let childEdits :=
        if importsTarget then collectChildEditsFromLocations entryEnv source fileMap childLocs oldShort newShort
        else #[]
      let nsEdits ←
        if !importsTarget || shadowedByLocal || (!hasNsCandidate && childLocs.isEmpty && directLocs.isEmpty) then pure #[]
        else collectNamespaceCommandEdits entryEnv source entry.sourcePath targetConst oldShort newShort
      let quotEdits ←
        if !hasQuotCandidate then pure #[]
        else collectSyntaxQuotationEdits entryEnv source entry.sourcePath targetConst oldShort newShort entryMod targetModule isPrivateTarget importsTarget batchGlobalRenames isStructField ileans (some entry.ilean)
      totalQuotationEdits := totalQuotationEdits + quotEdits.size
      let kindEdits ←
        if !importsTarget || !hasKindCandidate then pure #[]
        else collectKindAttrEditsInSource entryEnv source entry.sourcePath targetConst oldShort newShort
      let delabEdits ←
        if !importsTarget || !hasDelabCandidate then pure #[]
        else collectDelabAttrEditsInSource entryEnv source entry.sourcePath targetConst oldShort newShort entryMod targetModule isPrivateTarget
      let setOptEdits ←
        if workspaceOptionNames.isEmpty || !importsTarget || !hasSetOptCandidate || (isPrivateTarget && entryMod != targetModule) then pure #[]
        else collectSetOptionEditsInSource entryEnv source entry.sourcePath targetConst oldShort newShort workspaceOptionNames
      let preInheritedEdits := directEdits ++ childEdits ++ nsEdits ++ quotEdits ++ kindEdits ++ delabEdits ++ setOptEdits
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
  if includeToParent && !isPureNamespace && oldShort != newShort then
    let targetEnv ← loadModuleEnvironmentCached targetModule
    let parentStructName :=
      if isPrivateTarget then
        let privName := s!"_private.{targetModule}.0.{targetConst}".toName
        if Lean.isStructure targetEnv privName then some privName else none
      else if Lean.isStructure targetEnv targetConst.toName then some targetConst.toName
      else none
    if let some pName := parentStructName then
      let toProjTargets ← collectToParentProjTargets ileans pName oldShort
      for (pMod, pConst) in toProjTargets do
        let toPlans ← collectGlobalRenamePlans ileans pMod pConst ("to" ++ oldShort) ("to" ++ newShort) batchGlobalRenames false
        plans := plans ++ toPlans
  if !macroExpansionSites.isEmpty && totalQuotationEdits == 0 then
    if let some (firstPath, firstLine) := macroExpansionSites[0]? then
      IO.eprintln s!"[name-tree] Note: {macroExpansionSites.size} macro/elaborator-expanded usage(s) of `{targetConst}` found (e.g. {firstPath}:{firstLine}) with 0 quotation edits; verify if generated by a macro."
  return plans
termination_by if includeToParent then 1 else 0
decreasing_by simp_all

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
    to the nearest preceding `LocalFVarGroup` by exact UTF-8 byte offset (`g.defStart ≤ uStart`).
    When `termSuffixBounds? = some (sigEndByte, termSuffixStartByte)`, any `ORPHAN` inside the
    `termination_by`/`decreasing_by` suffix (`uStart ≥ termSuffixStartByte`) only attaches to
    signature parameters (`defStart ≤ sigEndByte`), preventing shadowed inner locals from hijacking it. -/
def parseLocalFVarOutput (output : String) (declStartLine declEndLine : Nat)
    (excludedChildRanges : Array (Nat × Nat) := #[])
    (termSuffixBounds? : Option (Nat × Nat) := none) : Array LocalFVarGroup :=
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
      -- Inside `termination_by`/`decreasing_by`, prefer signature parameters (`defStart ≤ sigEndByte`)
      -- so shadowed inner locals do not hijack them, falling back to nearest preceding binder for
      -- body-introduced hypotheses (`if h : ...`) used in `decreasing_by`.
      let findNearest (sigCap? : Option Nat) : Option (Nat × Nat) :=
        matchingIndices.foldl (init := (none : Option (Nat × Nat))) fun cur idx =>
          if h : idx < acc.size then
            let dStart := (acc[idx]'h).defStart
            let allowedBySig := match sigCap? with | some sigEnd => dStart ≤ sigEnd | none => true
            if dStart ≤ uStart && allowedBySig then
              match cur with
              | none => some (idx, dStart)
              | some (_, bestStart) => if dStart > bestStart then some (idx, dStart) else cur
            else cur
          else cur
      let inTermSuffix : Bool :=
        match termSuffixBounds? with
        | some (_, termStart) => decide (uStart ≥ termStart)
        | none => false
      let best :=
        if inTermSuffix then
          match findNearest (termSuffixBounds?.map Prod.fst) with
          | some hit => some hit
          | none => findNearest none
        else
          findNearest none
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
    (excludedChildRanges : Array (Nat × Nat) := #[])
    (termSuffixBounds? : Option (Nat × Nat) := none) : IO (Except String (Array LocalFVarGroup)) := do
  let cache ← localFVarFileCache.get
  if let some cachedOutput := cache[filePath]? then
    return .ok (parseLocalFVarOutput cachedOutput declStartLine declEndLine excludedChildRanges termSuffixBounds?)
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
    "        else if ti.stx.getKind == ``Lean.Parser.Tactic.renameI then\n" ++
    "          if let some idList := ti.stx.getArgs[1]? then\n" ++
    "            for bStx in idList.getArgs do\n" ++
    "              let idStx := if bStx.getKind == `Lean.binderIdent then bStx.getArgs[0]?.getD bStx else bStx\n" ++
    "              if idStx.isIdent then\n" ++
    "                if let some sp := idStx.getPos? (canonicalOnly := true) then\n" ++
    "                  if let some ep := idStx.getTailPos? (canonicalOnly := true) then\n" ++
    "                    let s := sp.byteIdx; let e := ep.byteIdx\n" ++
    "                    if s < e && e ≤ source.utf8ByteSize && !emittedDefs.contains (s, e) then\n" ++
    "                      let txt := String.Pos.Raw.extract source ⟨s⟩ ⟨e⟩\n" ++
    "                      if txt != \"_\" then\n" ++
    "                        let ln := (fileMap.toPosition sp).line\n" ++
    "                        tacticBindersRef.modify fun m => m.insert (s, e) (ln, txt)\n" ++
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
  return .ok (parseLocalFVarOutput stdout declStartLine declEndLine excludedChildRanges termSuffixBounds?)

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
        else if kind == ``Parser.Command.structExplicitBinder ||
            kind == ``Parser.Command.structImplicitBinder ||
            kind == ``Parser.Command.structInstBinder then
          if nodeStartsAtDeclLine stx || (args[2]?.map nodeStartsAtDeclLine |>.getD false) then
            match args[3]? with
            | some optSig => sigContainsSelected optSig
            | none => false
          else false
        else false
      here || args.foldl (fun found child => found || check child) false
    | _ => false
  return cmds.any check

/-- Locate `(sigEndByte, termSuffixStartByte)` for the declaration starting at `declStartLine` if it
    has a direct `termination_by`/`decreasing_by` (`Parser.Termination.suffix`) clause (never
    recursing into nested `let rec` or `where` bodies). -/
private def findDeclTerminationBounds (cmds : Array Syntax) (fileMap : FileMap)
    (declStartLine : Nat) : Option (Nat × Nat) :=
  let nodeStartsAtDeclLine (s : Syntax) : Bool :=
    match s.getPos? with
    | some pos => (fileMap.toPosition pos).line == declStartLine
    | none => false
  let suffixStartByte? (stx : Syntax) : Option Nat :=
    if stx.getKind == ``Parser.Termination.suffix then
      stx.getArgs.findSome? fun c => c.getPos?.map (·.byteIdx)
    else none
  let directDeclTermSuffixStart? (declBody : Syntax) : Option Nat :=
    declBody.getArgs.findSome? fun child =>
      let ck := child.getKind
      if ck == ``Parser.Command.declValSimple then
        child.getArgs[2]?.bind suffixStartByte?
      else if ck == ``Parser.Command.declValEqns then
        child.getArgs[0]?.bind (·.getArgs[1]?) |>.bind suffixStartByte?
      else none
  let rec search (stx : Syntax) : Option (Nat × Nat) :=
    match stx with
    | .node _ kind args =>
      let here? : Option (Nat × Nat) :=
        if kind == ``Parser.Command.declaration then
          match args[1]? with
          | some declBody =>
            let bodyStarts :=
              nodeStartsAtDeclLine declBody ||
              (declBody.getArgs[1]?.map nodeStartsAtDeclLine |>.getD false)
            if bodyStarts then
              let sigEnd? :=
                declBody.getArgs.findSome? fun child =>
                  if child.getKind == ``Parser.Command.declSig || child.getKind == ``Parser.Command.optDeclSig then
                    child.getTailPos?.map (·.byteIdx)
                  else none
              match sigEnd?, directDeclTermSuffixStart? declBody with
              | some se, some ts => some (se, ts)
              | _, _ => none
            else none
          | none => none
        else if kind == ``Parser.Term.letRecDecl then
          match args[2]? with
          | some letDecl =>
            if nodeStartsAtDeclLine stx || nodeStartsAtDeclLine letDecl then
              let sigEnd? :=
                match letDecl.getArgs[0]? with
                | some letIdDecl =>
                  letIdDecl.getArgs[2]?.bind (·.getTailPos?) <|>
                  letIdDecl.getArgs[1]?.bind (·.getTailPos?)
                | none => none
              let termStart? :=
                args[3]?.bind suffixStartByte? <|>
                (letDecl.getArgs[0]?.bind fun inner => inner.getArgs.findSome? suffixStartByte?)
              match sigEnd?.map (·.byteIdx), termStart? with
              | some se, some ts => some (se, ts)
              | _, _ => none
            else none
          | none => none
        else none
      match here? with
      | some res => some res
      | none => args.attach.findSome? fun ⟨c, _⟩ => search c
    | _ => none
  termination_by sizeOf stx
  decreasing_by
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf; omega
  cmds.findSome? search

/-- Find the 1-based closing `end` line of the enclosing `section`/`namespace` containing `targetLine`
    (or `1000000000` if `targetLine` is at top-level or never closed before EOF). -/
def findEnclosingSectionEndLine (env : Environment) (source filePath : String) (targetLine : Nat) : IO Nat := do
  let cmds ← parseFileCommandsCached env source filePath
  let fileMap := FileMap.ofString source
  let mut stack : ScopeStack := []
  let mut targetDepth? : Option Nat := none
  for cmd in cmds do
    let cmdLine :=
      match cmd.getPos? with
      | some pos => (fileMap.toPosition pos).line
      | none => 0
    if targetDepth?.isNone && cmdLine ≥ targetLine then
      targetDepth? := some (scopeDepth stack)
    let nextStack := stepNamespaceStack source stack cmd
    if let some td := targetDepth? then
      if td > 0 && scopeDepth nextStack < td then
        return cmdLine
    stack := nextStack
  return 1000000000

/-- Collect exact `FVarId`-scoped byte edits for renaming a local parameter/variable, rejecting
    shadowing ambiguity and local capture collisions (ignoring locals vacated in the same batch),
    expanding punned struct fields `{ oldLocal }` → `{ oldLocal := newLocal }`, and returning
    whether any renamed binder is an actual signature parameter of the owning declaration. -/
def collectLocalRenamePlan (filePath : String) (moduleName : Name)
    (declStartLine declEndLine : Nat) (oldLocal newLocal : String)
    (lineFilter : LocalLineFilter)
    (fileBatchLocals : Array (Nat × Nat × Array (Nat × Nat) × String × String × LocalLineFilter) := #[])
    (excludedChildRanges : Array (Nat × Nat) := #[])
    (constUsageRanges : Std.HashSet (Nat × Nat) := {})
    (declLineRanges : Array (Nat × Nat) := #[]) :
    IO (Except String (FileRenamePlan × Bool)) := do
  let source ← IO.FS.readFile filePath
  let fileMap := FileMap.ofString source
  let env ← loadModuleEnvironmentCached moduleName.toString
  let termSuffixBounds? ←
    if (source.splitOn "termination_by").length > 1 || (source.splitOn "decreasing_by").length > 1 then
      let cmds ← parseFileCommandsCached env source filePath
      pure (findDeclTerminationBounds cmds fileMap declStartLine)
    else pure none
  match ← queryLocalFVarsViaLean filePath moduleName declStartLine declEndLine excludedChildRanges termSuffixBounds? with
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
            let capturedInSectionDecl := declLineRanges.any fun (dStart, dEnd) =>
              let gInDecl :=
                (dStart ≤ g.defLine && g.defLine ≤ dEnd) ||
                g.usages.any fun (gu, _) =>
                  let guLine := (fileMap.toPosition ⟨gu⟩).line
                  dStart ≤ guLine && guLine ≤ dEnd
              gInDecl &&
                selected.any fun sel => sel.usages.any fun (uStart, _) =>
                  let uLine := (fileMap.toPosition ⟨uStart⟩).line
                  dStart ≤ uLine && uLine ≤ dEnd
            capturedInChild || capturesOuter || capturedInSectionDecl
        if crossCapture then
          return .error s!"Collision: renaming `{oldLocal}` to `{newLocal}` in `{filePath}` would capture a binder across a declaration/section boundary."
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

/-- Collect all workspace `import <oldModule>` plans across `ileans`, plus quoted module names
    (`` `<oldModule> ``) inside `lakefile.lean` if present. -/
def collectModuleImportPlans (ileans : Array LoadedModuleIlean)
    (oldModule newModule : String) : IO (Array FileRenamePlan) := do
  let mut plans : Array FileRenamePlan := #[]
  for entry in ileans do
    let source ← IO.FS.readFile entry.sourcePath
    let edits ← collectModuleImportEditsInSource source entry.sourcePath oldModule newModule
    if !edits.isEmpty then
      plans := plans.push { filePath := entry.sourcePath, edits }
  let lakefilePath : System.FilePath := "lakefile.lean"
  if ← lakefilePath.pathExists then
    let source ← IO.FS.readFile lakefilePath
    if (source.splitOn oldModule).length > 1 then
      let lakeEnv? ←
        try
          pure (some (← loadModuleEnvironmentCached "Lake"))
        catch _ =>
          match ileans[0]? with
          | some first => pure (some (← loadModuleEnvironmentCached first.ilean.module.toString))
          | none => pure none
      if let some baseLakeEnv := lakeEnv? then
        let lakeEnv := Parser.parserExtension.activateScoped
          (Parser.parserExtension.activateScoped baseLakeEnv `Lake) `Lake.DSL
        let cmds ← parseFileCommandsCached lakeEnv source "lakefile.lean#LakeDSL"
        let rec walkLake : Syntax → Array ByteEdit → Array ByteEdit
          | .node _ kind args, acc =>
            let acc' :=
              if kind == ``Parser.Term.quotedName then
                let atom? := args[0]?.bind fun n => if n.getKind == `name then n.getArgs[0]? else none
                match atom? with
                | some (Syntax.atom (.original _ s _ e) rawAtom) =>
                  if rawAtom == "`" ++ oldModule then
                    acc.push { startByte := s.byteIdx + 1, endByte := e.byteIdx, replacement := newModule }
                  else acc
                | _ => acc
              else acc
            args.foldl (fun cur child => walkLake child cur) acc'
          | _, acc => acc
        let lakeEdits := cmds.foldl (fun acc cmd => walkLake cmd acc) #[]
        if !lakeEdits.isEmpty then
          plans := plans.push { filePath := "lakefile.lean", edits := lakeEdits }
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
