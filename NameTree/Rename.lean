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
      match candidate with
      | "_" | "def" | "theorem" | "structure" | "class" | "inductive" | "abbrev"
      | "instance" | "namespace" | "end" | "variable" | "section" | "universe"
      | "where" | "with" | "match" | "let" | "fun" | "if" | "then" | "else"
      | "by" | "do" | "return" | "import" | "module" | "public" | "private"
      | "open" | "export" | "syntax" | "macro" | "elab" | "attribute" | "axiom"
      | "opaque" | "partial" | "unsafe" | "noncomputable" | "scoped" | "local"
      | "protected" | "mutual" | "in" | "for" | "have" | "show" | "calc"
      | "deriving" | "extends" | "macro_rules" | "elab_rules" | "declare_syntax_cat"
      | "notation" | "infix" | "infixl" | "infixr" | "prefix" | "postfix"
      | "set_option" | "example" | "initialize" | "builtin_initialize" => true
      | _ => false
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

/-- Coalesce two simultaneous punned struct-field edits at the exact same span
    (`newField := oldName` and `oldName := newLocal`) into `newField := newLocal`. -/
def coalescePunnedEdits? (first second : ByteEdit) : Option ByteEdit :=
  if first.startByte == second.startByte && first.endByte == second.endByte then
    match first.replacement.splitOn " := ", second.replacement.splitOn " := " with
    | [f1, v1], [f2, v2] =>
      if v1 == f2 then some { first with replacement := s!"{f1} := {v2}" }
      else if v2 == f1 then some { first with replacement := s!"{f2} := {v1}" }
      else none
    | _, _ => none
  else none

/-- Deduplicate identical `(startByte, endByte, replacement)` edits, coalesce dual struct-punning
    edits at the same span, and sort ascending. -/
def normalizeByteEdits (edits : Array ByteEdit) : List ByteEdit :=
  let sorted := edits.toList.mergeSort fun left right =>
    if left.startByte != right.startByte then left.startByte < right.startByte
    else left.endByte ≤ right.endByte
  let rec dedup (xs : List ByteEdit) : List ByteEdit :=
    match xs with
    | [] => []
    | [single] => [single]
    | first :: second :: rest =>
      if first == second then dedup (first :: rest)
      else
        match coalescePunnedEdits? first second with
        | some merged => dedup (merged :: rest)
        | none => first :: dedup (second :: rest)
  termination_by xs.length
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

/-- Collect byte edits from `locations` in `source` by replacing the matching identifier component,
    expanding punned struct fields `{ oldField }` to `{ newField := oldField }` on field renames. -/
def collectEditsFromLocations (source : String) (fileMap : FileMap)
    (locations : Array Lsp.RefInfo.Location) (oldShort newShort : String)
    (replaceAnyComponent : Bool) (punnedRanges : Std.HashSet (Nat × Nat) := {}) : Array ByteEdit :=
  locations.foldl (init := #[]) fun edits location =>
    let (startByte, endByte) := locationToByteRange fileMap location
    if startByte < endByte && endByte ≤ source.utf8ByteSize then
      let slice := String.Pos.Raw.extract source ⟨startByte⟩ ⟨endByte⟩
      let replaced? :=
        if replaceAnyComponent then replaceDottedComponent slice oldShort newShort
        else replaceLastIdentifierComponent slice oldShort newShort
      match replaced? with
      | some replacement =>
        if replacement != slice then
          let finalReplacement :=
            if !replaceAnyComponent && slice == oldShort && punnedRanges.contains (startByte, endByte) then
              s!"{newShort} := {oldShort}"
            else replacement
          edits.push { startByte, endByte, replacement := finalReplacement }
        else edits
      | none => edits
    else edits

/-- Check whether `slice` written under active namespace stack `nsStack` resolves to `targetConst`. -/
def matchesNamespaceInStack (nsStack : List String) (slice targetConst : String) : Bool :=
  let qualified := String.intercalate "." (nsStack ++ slice.splitOn ".")
  slice == targetConst || qualified == targetConst

/-- Update active namespace stack `nsStack` for a `namespace <id>` or `end <id?>` command. -/
def stepNamespaceStack (source : String) (nsStack : List String) (stx : Syntax) : List String :=
  let kind := stx.getKind
  if kind == ``Parser.Command.namespace then
    match stx.getArgs[1]? with
    | some (Syntax.ident (.original _ s _ e) _ _ _) =>
      nsStack ++ (String.Pos.Raw.extract source s e).splitOn "."
    | _ => nsStack
  else if kind == ``Parser.Command.end then
    match stx.getArgs[1]? with
    | some optId =>
      match optId.getArgs[0]? with
      | some (Syntax.ident (.original _ s _ e) _ _ _) =>
        let parts := (String.Pos.Raw.extract source s e).splitOn "."
        if parts.length ≤ nsStack.length then nsStack.take (nsStack.length - parts.length) else []
      | _ => nsStack
    | none => nsStack
  else nsStack

/-- Collect `namespace`/`end`/`open`/`export` header edits matching `targetConst` in `source` via
    Lean's cached `Parser.parseCommand` AST, tracking active namespace stacks, recursing into
    `open ... in ...`, and inspecting ONLY namespace-position identifiers (never member lists). -/
def collectNamespaceCommandEdits (environment : Environment) (source filePath targetConst : String)
    (oldShort newShort : String) : IO (Array ByteEdit) := do
  let cmds ← parseFileCommandsCached environment source filePath
  let checkNsIdent (nsStack : List String) (identStx : Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
    match identStx with
    | .ident (.original _ startPos _ endPos) _ _ _ =>
      let slice := String.Pos.Raw.extract source startPos endPos
      if matchesNamespaceInStack nsStack slice targetConst then
        match replaceLastIdentifierComponent slice oldShort newShort with
        | some replacement =>
          if replacement != slice then
            acc.push { startByte := startPos.byteIdx, endByte := endPos.byteIdx, replacement }
          else acc
        | none => acc
      else acc
    | _ => acc
  let checkOpenDecl (nsStack : List String) (openDecl : Syntax) (acc : Array ByteEdit) : Array ByteEdit :=
    let k := openDecl.getKind
    if k == ``Parser.Command.openSimple then
      match openDecl.getArgs[0]? with
      | some idList => idList.getArgs.foldl (fun cur idStx => checkNsIdent nsStack idStx cur) acc
      | none => acc
    else if k == ``Parser.Command.openOnly || k == ``Parser.Command.openHiding ||
            k == ``Parser.Command.openRenaming then
      match openDecl.getArgs[0]? with
      | some nsId => checkNsIdent nsStack nsId acc
      | none => acc
    else acc
  let rec walkCmd (fuel : Nat) (nsStack : List String) (stx : Syntax) (acc : Array ByteEdit) :
      List String × Array ByteEdit :=
    match fuel with
    | 0 => (nsStack, acc)
    | remaining + 1 =>
      let kind := stx.getKind
      if kind == ``Parser.Command.in then
        match stx.getArgs[0]?, stx.getArgs[2]? with
        | some hdr, some body =>
          let (stack1, acc1) := walkCmd remaining nsStack hdr acc
          let (_, acc2) := walkCmd remaining stack1 body acc1
          (nsStack, acc2)
        | _, _ => (nsStack, acc)
      else if kind == ``Parser.Command.namespace then
        let acc' :=
          match stx.getArgs[1]? with
          | some nsId => checkNsIdent nsStack nsId acc
          | none => acc
        (stepNamespaceStack source nsStack stx, acc')
      else if kind == ``Parser.Command.end then
        let nextStack := stepNamespaceStack source nsStack stx
        let acc' :=
          match stx.getArgs[1]? with
          | some optId =>
            match optId.getArgs[0]? with
            | some nsId => checkNsIdent nextStack nsId acc
            | none => acc
          | none => acc
        (nextStack, acc')
      else if kind == ``Parser.Command.open then
        let acc' :=
          match stx.getArgs[1]? with
          | some openDecl => checkOpenDecl nsStack openDecl acc
          | none => acc
        (nsStack, acc')
      else if kind == ``Parser.Command.export then
        let acc' :=
          match stx.getArgs[1]? with
          | some nsId => checkNsIdent nsStack nsId acc
          | none => acc
        (nsStack, acc')
      else (nsStack, acc)
  let (_, edits) := cmds.foldl (init := ([], #[])) fun (nsStack, acc) cmd => walkCmd 64 nsStack cmd acc
  return edits

/-- Collect qualified identifier edits inside Lean syntax quotations `` `(...) `` and double-backtick
    name quotations ``` ``... ``` matching `targetConst` or `targetConst.<child>` via cached AST. -/
def collectSyntaxQuotationEdits (environment : Environment) (source filePath targetConst : String)
    (oldShort newShort : String) : IO (Array ByteEdit) := do
  if !source.contains '`' || (source.splitOn targetConst).length ≤ 1 then
    return #[]
  let cmds ← parseFileCommandsCached environment source filePath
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

/-- Collect `(kind := <ident>)` edits inside `macro_rules` / `elab_rules` commands using Lean's
    real `Parser.parseCommand` `Syntax` AST with active namespace-stack verification. -/
def collectKindAttrEditsInSource (environment : Environment) (source filePath targetConst oldShort newShort : String) :
    IO (Array ByteEdit) := do
  let cmds ← parseFileCommandsCached environment source filePath
  let rec walk (nsStack : List String) : Syntax → Array ByteEdit → Array ByteEdit
    | .node _ kind args, acc =>
      let acc' :=
        if kind == ``Parser.Command.macro_rules || kind == ``Parser.Command.elab_rules then
          match args[4]? with
          | some optKind =>
            let optArgs := optKind.getArgs
            match optArgs[1]?, optArgs[3]? with
            | some (Syntax.atom _ "kind"), some (Syntax.ident (.original _ startPos _ endPos) _ _ _) =>
              let slice := String.Pos.Raw.extract source startPos endPos
              if matchesNamespaceInStack nsStack slice targetConst then
                match replaceLastIdentifierComponent slice oldShort newShort with
                | some replacement =>
                  if replacement != slice then
                    acc.push { startByte := startPos.byteIdx, endByte := endPos.byteIdx, replacement }
                  else acc
                | none => acc
              else acc
            | _, _ => acc
          | none => acc
        else acc
      args.foldl (fun current child => walk nsStack child current) acc'
    | _, acc => acc
  let (_, edits) := cmds.foldl (init := ([], #[])) fun (nsStack, acc) cmd =>
    let acc' := walk nsStack cmd acc
    (stepNamespaceStack source nsStack cmd, acc')
  return edits

/-- Collect cross-file `FileRenamePlan`s for named arguments `(oldLocal := ...)` at all `.ilean`
    call sites of `(parentMod, parentConst)` using Lean's real `Parser.parseCommand` `Term.app` +
    `Term.namedArgument` `Syntax` AST. -/
def collectNamedArgCallPlans (ileans : Array LoadedModuleIlean)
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
      if (source.splitOn ":=").length > 1 && (source.splitOn oldLocal).length > 1 then
        let fileMap := FileMap.ofString source
        let usageRanges := allUsages.map (locationToByteRange fileMap)
        let entryEnv ← loadModuleEnvironmentCached entry.ilean.module.toString
        let cmds ← parseFileCommandsCached entryEnv source entry.sourcePath
        let matchesCallee (fnStx : Syntax) : Bool :=
          match fnStx.getPos?, fnStx.getTailPos? with
          | some fnStart, some fnEnd =>
            usageRanges.any fun (uStart, uEnd) =>
              fnStart.byteIdx ≤ uStart && uEnd == fnEnd.byteIdx
          | _, _ => false
        let rec walkApp : Syntax → Array ByteEdit → Array ByteEdit
          | .node _ kind args, acc =>
            let accWithArgs :=
              if kind == ``Parser.Term.app then
                match args[0]?, args[1]? with
                | some fn, some argsNode =>
                  if matchesCallee fn then
                    argsNode.getArgs.foldl (init := acc) fun current arg =>
                      if arg.getKind == ``Parser.Term.namedArgument then
                        match arg.getArgs[1]? with
                        | some (Syntax.ident (.original _ s _ e) _ _ _) =>
                          if String.Pos.Raw.extract source s e == oldLocal then
                            current.push { startByte := s.byteIdx, endByte := e.byteIdx, replacement := newLocal }
                          else current
                        | _ => current
                      else current
                  else acc
                | _, _ => acc
              else acc
            args.foldl (fun current child => walkApp child current) accWithArgs
          | _, acc => acc
        let edits := cmds.foldl (fun acc cmd => walkApp cmd acc) #[]
        if !edits.isEmpty then
          plans := plans.push { filePath := entry.sourcePath, edits }
  return plans

/-- If `targetConst` is a field of a structure in `targetModule`, return its constructor constant name
    (e.g. `Foo.Bar.mk`) so renaming the field also updates constructor named arguments `Bar.mk (field := ...)`. -/
def structureCtorForField? (targetModule targetConst oldShort : String) : IO (Option String) := do
  match (targetConst.splitOn ".").reverse with
  | last :: revParent =>
    if last != oldShort || revParent.isEmpty then return none
    let parentName := (String.intercalate "." revParent.reverse).toName
    let env ← loadModuleEnvironmentCached targetModule
    match Lean.getStructureInfo? env parentName with
    | none => return none
    | some sInfo =>
      if sInfo.fieldInfo.any (fun f => f.fieldName.toString == oldShort) then
        match env.find? parentName with
        | some (.inductInfo indVal) =>
          match indVal.ctors with
          | [ctorName] => return some ctorName.toString
          | _ => return none
        | _ => return none
      else return none
  | [] => return none

/-- Collect all cross-file `FileRenamePlan`s for renaming global constant `targetModule`/`targetConst`. -/
def collectGlobalRenamePlans (ileans : Array LoadedModuleIlean)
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
    let hasKindCandidate := (source.splitOn "kind").length > 1 && (source.splitOn oldShort).length > 1
    let hasNsCandidate :=
      (source.splitOn oldShort).length > 1 &&
      ((source.splitOn "namespace ").length > 1 || (source.splitOn "open ").length > 1 ||
       (source.splitOn "export ").length > 1)
    if !directLocs.isEmpty || !childLocs.isEmpty || hasQuotCandidate || hasKindCandidate || hasNsCandidate then
      let fileMap := FileMap.ofString source
      let entryEnv ← loadModuleEnvironmentCached entry.ilean.module.toString
      let punnedRanges ←
        if !directLocs.isEmpty && source.contains '{' then
          let cmds ← parseFileCommandsCached entryEnv source entry.sourcePath
          pure (collectPunnedStructFieldRanges cmds)
        else pure {}
      let directEdits := collectEditsFromLocations source fileMap directLocs oldShort newShort false punnedRanges
      let childEdits := collectEditsFromLocations source fileMap childLocs oldShort newShort true
      let nsEdits ←
        if !hasNsCandidate && childLocs.isEmpty && directLocs.isEmpty then pure #[]
        else collectNamespaceCommandEdits entryEnv source entry.sourcePath targetConst oldShort newShort
      let quotEdits ←
        if !hasQuotCandidate then pure #[]
        else collectSyntaxQuotationEdits entryEnv source entry.sourcePath targetConst oldShort newShort
      let kindEdits ←
        if !hasKindCandidate then pure #[]
        else collectKindAttrEditsInSource entryEnv source entry.sourcePath targetConst oldShort newShort
      let allEdits := directEdits ++ childEdits ++ nsEdits ++ quotEdits ++ kindEdits
      if !allEdits.isEmpty then
        plans := plans.push { filePath := entry.sourcePath, edits := allEdits }
  if let some ctorConst ← structureCtorForField? targetModule targetConst oldShort then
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
    `[declStartLine..declEndLine]`, attaching any in-range `ORPHAN` tactic-copied usages (e.g.
    `if h :` hypotheses referenced inside `decreasing_by`) to their unique matching `LocalFVarGroup`. -/
def parseLocalFVarOutput (output : String) (declStartLine declEndLine : Nat) : Array LocalFVarGroup :=
  let (groups, orphans, _) :=
    (output.splitOn "\n").foldl
      (init := ((#[] : Array LocalFVarGroup), (#[] : Array (String × Nat × Nat × Nat)), false))
      fun (groups, orphans, keepUses) rawLine =>
        match rawLine.splitOn "\t" with
        | ["DEF", name, lineStr, startStr, endStr] =>
          match lineStr.toNat?, startStr.toNat?, endStr.toNat? with
          | some defLine, some defStart, some defEnd =>
            if declStartLine ≤ defLine && defLine ≤ declEndLine then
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
            if declStartLine ≤ uLine && uLine ≤ declEndLine then
              (groups, orphans.push (name, uLine, uStart, uEnd), keepUses)
            else (groups, orphans, keepUses)
          | _, _, _ => (groups, orphans, keepUses)
        | _ => (groups, orphans, keepUses)
  orphans.foldl (init := groups) fun acc (orphanName, uLine, uStart, uEnd) =>
    let matchingIndices :=
      (List.range acc.size).filter fun idx =>
        if h : idx < acc.size then (acc[idx]'h).name == orphanName else false
    if matchingIndices.isEmpty then
      acc.push { name := orphanName, defLine := uLine, defStart := uStart, defEnd := uEnd, usages := #[] }
    else
      let targetIdx? : Option Nat :=
        match matchingIndices with
        | [single] => some single
        | _ =>
          -- Attach only to the unique nearest preceding binder (`defLine ≤ uLine` with maximal `defLine`).
          let best := matchingIndices.foldl (init := (none : Option (Nat × Nat))) fun cur idx =>
            if h : idx < acc.size then
              let dLine := (acc[idx]'h).defLine
              if dLine ≤ uLine then
                match cur with
                | none => some (idx, dLine)
                | some (_, bestLine) => if dLine > bestLine then some (idx, dLine) else cur
              else cur
            else cur
          best.map Prod.fst
      match targetIdx? with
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
    (declStartLine declEndLine : Nat) : IO (Except String (Array LocalFVarGroup)) := do
  let cache ← localFVarFileCache.get
  if let some cachedOutput := cache[filePath]? then
    return .ok (parseLocalFVarOutput cachedOutput declStartLine declEndLine)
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
    "            if us < ue && ue ≤ source.utf8ByteSize then\n" ++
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
    "          if us < ue && ue ≤ source.utf8ByteSize then\n" ++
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
  return .ok (parseLocalFVarOutput stdout declStartLine declEndLine)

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
    (lineFilter : LocalLineFilter) : IO (Except String (Array ReferenceSite)) := do
  match ← queryLocalFVarsViaLean filePath moduleName declStartLine declEndLine with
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
              match declBody.getArgs[2]? with
              | some sigStx => sigContainsSelected sigStx
              | none => false
            else false
          | none => false
        else if kind == ``Parser.Term.letRecDecl then
          match args[2]? with
          | some letDecl =>
            if nodeStartsAtDeclLine stx || nodeStartsAtDeclLine letDecl then
              match letDecl.getArgs[0]? with
              | some letIdDecl =>
                match letIdDecl.getArgs[1]? with
                | some bindersStx => sigContainsSelected bindersStx
                | none => false
              | none => false
            else false
          | none => false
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
    (lineFilter : LocalLineFilter) (vacatedLocals : Std.HashSet String := {}) :
    IO (Except String (FileRenamePlan × Bool)) := do
  match ← queryLocalFVarsViaLean filePath moduleName declStartLine declEndLine with
  | .error msg => return .error msg
  | .ok groups =>
    if newLocal != oldLocal && !vacatedLocals.contains newLocal &&
        groups.any (fun g => g.name == newLocal) then
      return .error s!"Collision: local binder `{newLocal}` already exists in this declaration in `{filePath}`."
    match selectLocalGroups groups oldLocal lineFilter filePath with
    | .error msg => return .error msg
    | .ok selected =>
      let source ← IO.FS.readFile filePath
      let env ← loadModuleEnvironmentCached moduleName.toString
      let punnedRanges ←
        if source.contains '{' then
          let cmds ← parseFileCommandsCached env source filePath
          pure (collectPunnedStructFieldRanges cmds)
        else pure {}
      let fvarEdits := selected.foldl (init := #[]) fun outer group =>
        let withDef := outer.push ({ startByte := group.defStart, endByte := group.defEnd, replacement := newLocal } : ByteEdit)
        group.usages.foldl (init := withDef) fun acc (uStart, uEnd) =>
          let repl :=
            if punnedRanges.contains (uStart, uEnd) then s!"{oldLocal} := {newLocal}"
            else newLocal
          acc.push { startByte := uStart, endByte := uEnd, replacement := repl }
      let extraEdits ←
        if (source.splitOn "specialize").length > 1 then
          collectSpecializeAttrEdits env source filePath declStartLine oldLocal newLocal
        else pure #[]
      let isSigParam ← hasSignatureParameterInDecl env source filePath declStartLine selected
      return .ok ({ filePath, edits := fvarEdits ++ extraEdits }, isSigParam)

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
