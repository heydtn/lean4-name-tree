import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import NameTree.Rename

/-!
# `name-tree` — Compiler-Graph Exhaustive Symbol & Binder Tree Extractor

Loads compiled Lean 4 `.olean` modules via `Lean.importModules` (`importAll := true`,
`loadExts := false`, `level := .private`) and walks `Lean.Environment`, `Lean.StructureInfo`,
`Lean.InductiveVal`, `Lean.ConstantInfo`, and every `Lean.Expr` (including `._unary`, `._mutual`,
`._sunfold`, and `match_*` auxiliaries) cross-checked against each declaration's non-comment
source span to produce a complete, top-to-bottom typed tree of every user-authored identifier.
-/

open Lean

namespace NameTree

/-- Kind of every node in the extracted naming tree. -/
inductive NodeKind where
  | folder
  | file
  | namespaceDecl
  | structureDecl
  | classDecl
  | inductiveDecl
  | constructorDecl
  | fieldDecl
  | abbrevDecl
  | defDecl
  | theoremDecl
  | instanceDecl
  | opaqueDecl
  | axiomDecl
  | initializeDecl
  | syntaxCategoryDecl
  | syntaxDecl
  | notationDecl
  | macroRulesDecl
  | elabRulesDecl
  | parameter
  | variable
  deriving DecidableEq, Repr

/-- Canonical display label for `NodeKind`. -/
def nodeKindLabel : NodeKind → String
  | .folder => "Folder"
  | .file => "File"
  | .namespaceDecl => "Namespace"
  | .structureDecl => "Structure"
  | .classDecl => "Class"
  | .inductiveDecl => "Inductive"
  | .constructorDecl => "Constructor"
  | .fieldDecl => "Field"
  | .abbrevDecl => "Abbrev"
  | .defDecl => "Def"
  | .theoremDecl => "Theorem"
  | .instanceDecl => "Instance"
  | .opaqueDecl => "Opaque"
  | .axiomDecl => "Axiom"
  | .initializeDecl => "Initialize"
  | .syntaxCategoryDecl => "SyntaxCategory"
  | .syntaxDecl => "Syntax"
  | .notationDecl => "Notation"
  | .macroRulesDecl => "MacroRules"
  | .elabRulesDecl => "ElabRules"
  | .parameter => "Parameter"
  | .variable => "Variable"

theorem nodeKindLabel_injective (first second : NodeKind)
    (hEqual : nodeKindLabel first = nodeKindLabel second) : first = second := by
  cases first <;> cases second <;> simp [nodeKindLabel] at hEqual ⊢

/-- A single node in the extracted naming tree. -/
inductive TreeNode where
  | mk (kind : NodeKind) (name : String) (line : Nat) (children : List TreeNode)
      (isMonadParameter : Bool := false)
  deriving Repr

/-- Total number of nodes in a `TreeNode` (always `≥ 1`). -/
def treeNodeCount : TreeNode → Nat
  | .mk _ _ _ children _ => 1 + listNodeCount children
where
  listNodeCount : List TreeNode → Nat
    | [] => 0
    | head :: tail => treeNodeCount head + listNodeCount tail

theorem treeNodeCount_pos (node : TreeNode) : 1 ≤ treeNodeCount node := by
  cases node with
  | mk kind name line children _ =>
    simp [treeNodeCount]

/-- Strip Lean's `_private.<Module>.0.` prefix from a declaration `Name` to recover the user name. -/
def stripPrivatePrefix (declarationName : Name) : Name :=
  match Lean.privateToUserName? declarationName with
  | some userName => userName
  | none => declarationName

/-- Strip `_private` and macro scopes, returning the last simple component if any. -/
def shortComponentName (declarationName : Name) : String :=
  match (stripPrivatePrefix declarationName).eraseMacroScopes with
  | .str _ component => component
  | other => other.toString

/-- Split a `Name` into its simple string components from root to leaf. -/
def nameComponents (declarationName : Name) : List String :=
  go declarationName []
where
  go : Name → List String → List String
    | .anonymous, accumulator => accumulator
    | .str parent component, accumulator => go parent (component :: accumulator)
    | .num parent index, accumulator => go parent (toString index :: accumulator)

/-- Compute the inclusive 1-based `(startLine, endLine)` of a parsed `Syntax` node via `fileMap`. -/
def syntaxLineRange? (fileMap : FileMap) (stx : Syntax) : Option (Nat × Nat) :=
  match stx.getPos?, stx.getTailPos? with
  | some startPos, some endPos =>
    some ((fileMap.toPosition startPos).line, (fileMap.toPosition endPos).line)
  | _, _ => none

/-- Collect nested `where`-clause `letRecDecl` AST entries inside `stx`. -/
def collectLetRecAstEntries (fileMap : FileMap) :
    Syntax → Array (Nat × Nat × Syntax) → Array (Nat × Nat × Syntax)
  | stx@(.node _ kind args), acc =>
    let acc' :=
      if kind == ``Parser.Term.letRecDecl then
        match syntaxLineRange? fileMap stx with
        | some (s, e) => acc.push (s, e, stx)
        | none => acc
      else acc
    args.foldl (fun cur child => collectLetRecAstEntries fileMap child cur) acc'
  | _, acc => acc

/-- Index all declaration-level `Syntax` nodes in `cmds` by `(startLine, endLine, stx)`,
    unwrapping `Command.in` and `Command.mutual` wrappers and indexing nested `letRecDecl`s. -/
def collectDeclAstEntries (fileMap : FileMap) (cmds : Array Syntax) : Array (Nat × Nat × Syntax) :=
  let rec visitCmd (stx : Syntax) (acc : Array (Nat × Nat × Syntax)) : Array (Nat × Nat × Syntax) :=
    match stx with
    | .node _ kind args =>
      if kind == ``Parser.Command.in then
        if h : 2 < args.size then visitCmd (args[2]'h) acc else acc
      else if kind == ``Parser.Command.mutual then
        if h : 1 < args.size then
          match hNode : args[1]'h with
          | Syntax.node _ _ decls =>
            let _ := hNode
            decls.attach.foldl (fun cur ⟨d, _⟩ => visitCmd d cur) acc
          | _ => acc
        else acc
      else
        let withSelf :=
          match syntaxLineRange? fileMap stx with
          | some (s, e) => acc.push (s, e, stx)
          | none => acc
        collectLetRecAstEntries fileMap stx withSelf
    | _ => acc
  termination_by sizeOf stx
  decreasing_by
    · have := Array.sizeOf_lt_of_mem (Array.getElem_mem h)
      simp_wf; omega
    · have h1 := Array.sizeOf_lt_of_mem (Array.getElem_mem h)
      have h2 := Array.sizeOf_lt_of_mem ‹_›
      simp_wf; rw [hNode] at h1; simp at h1; omega
  cmds.foldl (fun acc cmd => visitCmd cmd acc) #[]

/-- Find the tightest parsed `Syntax` AST node(s) matching `[startLine..endLine]`. -/
def findDeclAstNodes (entries : Array (Nat × Nat × Syntax)) (startLine endLine : Nat) : Array Syntax :=
  if startLine == 0 then
    #[]
  else
    let overlapping := entries.filter fun (s, e, _) => s ≤ endLine && startLine ≤ e
    let containing := overlapping.filter fun (s, e, _) => s ≤ startLine && endLine ≤ e
    if h : containing.size > 0 then
      let best := containing.foldl (init := containing[0]'h) fun cur cand =>
        if (cand.2.1 - cand.1) < (cur.2.1 - cur.1) then cand else cur
      #[best.2.2]
    else
      overlapping.map fun entry => entry.2.2

theorem findDeclAstNodes_zero_empty (entries : Array (Nat × Nat × Syntax)) (endLine : Nat) :
    findDeclAstNodes entries 0 endLine = #[] := by
  simp [findDeclAstNodes]

/-- Collect all identifier component names appearing in `nodes` directly from `.ident` AST nodes. -/
def collectAstSpanTokens (nodes : Array Syntax) : Std.HashSet String :=
  let rec walk : Syntax → Std.HashSet String → Std.HashSet String
    | .ident _ _ val _, acc =>
      if val.isAnonymous then acc
      else (nameComponents val.eraseMacroScopes).foldl (fun s comp => s.insert comp) acc
    | .node _ _ args, acc => args.foldl (fun cur child => walk child cur) acc
    | _, acc => acc
  nodes.foldl (fun acc stx => walk stx acc) {}

/-- Collect non-projection identifier names from `nodes` (skipping `Term.dotIdent`, `Term.proj`
    field names, and dotted suffixes of `a.b` identifiers). -/
def collectAstBinderTokens (nodes : Array Syntax) : Std.HashSet String :=
  let rec walk (stx : Syntax) (acc : Std.HashSet String) : Std.HashSet String :=
    match stx with
    | .ident _ _ val _ =>
      if val.isAnonymous then acc
      else
        match nameComponents val.eraseMacroScopes with
        | first :: _ => acc.insert first
        | [] => acc
    | .node _ kind args =>
      if kind == ``Parser.Term.dotIdent then acc
      else if kind == ``Parser.Term.proj then
        if h : 0 < args.size then walk (args[0]'h) acc else acc
      else args.attach.foldl (fun cur ⟨child, _⟩ => walk child cur) acc
    | _ => acc
  termination_by sizeOf stx
  decreasing_by
    · have := Array.sizeOf_lt_of_mem (Array.getElem_mem h)
      simp_wf; omega
    · have := Array.sizeOf_lt_of_mem ‹_›
      simp_wf; omega
  nodes.foldl (fun acc stx => walk stx acc) {}

/-- Collect full dotted identifier names from declaration-name AST slots (`declId`, `letId`,
    `syntaxCat`, `initialize`, `namedName`), falling back to all `.ident`s for custom macros. -/
def collectAstHeaderDottedTokens (nodes : Array Syntax) : Std.HashSet String :=
  let insertIdent (stx : Syntax) (acc : Std.HashSet String) : Std.HashSet String :=
    match stx with
    | .ident _ rawVal val _ =>
      if val.isAnonymous then acc
      else
        let withVal := acc.insert val.eraseMacroScopes.toString
        let raw := rawVal.toString
        if raw.isEmpty then withVal else withVal.insert raw
    | _ => acc
  let rec walkAll : Syntax → Std.HashSet String → Std.HashSet String
    | stx@(.ident _ _ _ _), acc => insertIdent stx acc
    | .node _ _ args, acc => args.foldl (fun cur child => walkAll child cur) acc
    | _, acc => acc
  let rec walkHeader : Syntax → Std.HashSet String → Std.HashSet String
    | .node _ kind args, acc =>
      if kind == ``Parser.Command.declId || kind == ``Parser.Term.letId then
        match args[0]? with
        | some idStx => insertIdent idStx acc
        | none => acc
      else if kind == ``Parser.Command.syntaxCat then
        match args[2]? with
        | some idStx => insertIdent idStx acc
        | none => acc
      else if kind == ``Parser.Command.initialize then
        match args[2]? with
        | some slot => walkAll slot acc
        | none => acc
      else if kind == ``Parser.Command.namedName then
        walkAll (.node .none kind args) acc
      else if kind == ``Parser.Command.declValSimple || kind == ``Parser.Command.declValEqns ||
              kind == ``Parser.Command.whereStructInst then
        acc
      else
        args.foldl (fun cur child => walkHeader child cur) acc
    | _, acc => acc
  let fromHeader := nodes.foldl (fun acc stx => walkHeader stx acc) {}
  if !fromHeader.isEmpty then fromHeader
  else nodes.foldl (fun acc stx => walkAll stx acc) {}

/-- Extract the exact declaration name as written in the `.lean` source header: the longest dotted
    suffix of `userName` (e.g. `AggOutput.empty` vs `empty`) appearing as a whole token in the header. -/
def writtenDeclarationName (headerDottedTokens : Std.HashSet String) (declarationName : Name) : String :=
  let userName := (stripPrivatePrefix declarationName).eraseMacroScopes
  let components := nameComponents userName
  let rec findLongest : List String → String
    | [] => shortComponentName declarationName
    | [single] => single
    | head :: tail =>
      let candidate := String.intercalate "." (head :: tail)
      if headerDottedTokens.contains candidate then
        candidate
      else
        findLongest tail
  findLongest components

/-- Return `true` iff `suffix` is a compiler-generated numeric equational lemma (`eq_1`, `eq_2`, ...). -/
def isNumericEqSuffix (suffix : String) : Bool :=
  if suffix.startsWith "eq_" then
    let digits := (suffix.drop 3).toString
    !digits.isEmpty && digits.all Char.isDigit
  else
    false

/-- Return `true` iff `binderName` is a user-authored binder name (not anonymous or Lean hygiene). -/
def isUserBinderName (binderName : Name) : Bool :=
  if binderName.isAnonymous || binderName.hasMacroScopes then
    false
  else
    let text := binderName.toString
    if text.isEmpty || text == "_" || text.contains '✝' then
      false
    else if text.startsWith "_x" || text.startsWith "_y" || text.startsWith "x_" then
      false
    else
      true

/-- Return `true` iff `declarationName` is a compiler-generated auxiliary declaration rather than
    a top-level user declaration. -/
def isCompilerAuxiliaryName (environment : Environment) (declarationName : Name) : Bool :=
  if (Lean.declRangeExt.find? environment declarationName).isNone then
    true
  else
    let userName := (stripPrivatePrefix declarationName).eraseMacroScopes
    let text := userName.toString
    if text.contains '✝' then
      true
    else
      match userName with
      | .str parentPrefix suffix =>
        let isMacroOrElabAux :=
          suffix.startsWith "_aux_" &&
            ((suffix.splitOn "macroRules").length > 1 || (suffix.splitOn "elabRules").length > 1)
        if isMacroOrElabAux then
          false
        else
          let parentShort :=
            match parentPrefix with
            | .str _ parentSuffix => parentSuffix
            | other => other.toString
          let isDerivedHelper :=
            (suffix == "decEq" && parentShort.startsWith "instDecidableEq") ||
            (suffix == "repr" && parentShort.startsWith "instRepr") ||
            (suffix == "beq" && parentShort.startsWith "instBEq") ||
            (suffix == "hash" && parentShort.startsWith "instHashable")
          isDerivedHelper ||
          isNumericEqSuffix suffix ||
          suffix == "noConfusion" || suffix == "noConfusionType" || suffix == "casesOn" ||
          suffix == "rec" || suffix == "recOn" || suffix == "brecOn" || suffix == "below" ||
          suffix == "ibelow" || suffix == "binductionOn" || suffix == "ctorIdx" ||
          suffix == "toCtorIdx" || suffix == "inj" || suffix == "injEq" ||
          suffix == "sizeOf_spec" || suffix == "elim" || suffix == "congr_simp" ||
          suffix == "splitter" || suffix == "eq_def" || suffix == "eq_unfold" ||
          suffix == "ctorElim" || suffix == "ctorElimType" ||
          suffix == "_autoParam" || suffix == "_default" ||
          suffix.startsWith "_sparseCasesOn_" ||
          suffix.startsWith "_sizeOf_" || suffix.startsWith "_unsafe_rec" ||
          suffix.startsWith "_cstage" || suffix.startsWith "_closed_" ||
          suffix.startsWith "_sunfold" || suffix.startsWith "_flat_ctor" ||
          suffix.startsWith "match_" ||
          suffix.startsWith "_proof_" || suffix.startsWith "_simp_" ||
          suffix.startsWith "_auto_" || suffix.startsWith "_aux_" ||
          suffix.startsWith "_mutual" || suffix.startsWith "_unary" ||
          Lean.isAuxRecursor environment declarationName ||
          Lean.isNoConfusion environment declarationName
      | _ => false

/-- Return `true` iff `candidateName` is a compiler auxiliary nested under `parentName`
    (`match_*`, `_unary`, `_mutual`, `_sunfold`, `_unary.match_*`, etc.). -/
def isChildAuxiliaryOf (parentName candidateName : Name) : Bool :=
  let parentUser := (stripPrivatePrefix parentName).eraseMacroScopes
  let candidateUser := (stripPrivatePrefix candidateName).eraseMacroScopes
  if candidateUser == parentUser then
    false
  else
    parentUser.isPrefixOf candidateUser &&
      match candidateUser with
      | .str _ suffix =>
        suffix.startsWith "match_" || suffix.startsWith "_unary" ||
        suffix.startsWith "_mutual" || suffix.startsWith "_sunfold" ||
        suffix.startsWith "_proof_" || suffix.startsWith "_simp_"
      | _ => false

/-- Append `item` to `items` if not already present (preserving first-seen order). -/
def pushUnique (items : Array String) (item : String) : Array String :=
  if items.contains item then items else items.push item

/-- Skip the leading `count` `forallE` binders of `expression` (used to skip inductive type params on ctors). -/
def skipLeadingForalls : Nat → Expr → Expr
  | 0, expression => expression
  | remaining + 1, .forallE _ _ body _ => skipLeadingForalls remaining body
  | _, expression => expression

/-- Return `true` iff `expr` is a unary type constructor `Type u → Type v`. -/
def isUnaryTypeConstructorType : Expr → Bool
  | .forallE _ (.sort (.succ _)) (.sort (.succ _)) _ => true
  | _ => false

/-- Return `true` iff `expr` mentions bound variable `bvarIdx`. -/
def exprMentionsBVar (bvarIdx : Nat) : Expr → Bool
  | .bvar idx => idx == bvarIdx
  | .app fn arg => exprMentionsBVar bvarIdx fn || exprMentionsBVar bvarIdx arg
  | .forallE _ dom body _ => exprMentionsBVar bvarIdx dom || exprMentionsBVar (bvarIdx + 1) body
  | .lam _ dom body _ => exprMentionsBVar bvarIdx dom || exprMentionsBVar (bvarIdx + 1) body
  | .letE _ ty val body _ => exprMentionsBVar bvarIdx ty || exprMentionsBVar bvarIdx val || exprMentionsBVar (bvarIdx + 1) body
  | .mdata _ inner => exprMentionsBVar bvarIdx inner
  | .proj _ _ inner => exprMentionsBVar bvarIdx inner
  | _ => false

/-- Return `true` iff a `forallE` telescope contains a `Monad*`/`Functor`/`Applicative`/`Alternative`
    typeclass constraint mentioning bound variable `depth`. -/
def telescopeHasMonadConstraint (depth : Nat) : Expr → Bool
  | .forallE _ binderType body _ =>
    let isMonadClass :=
      match binderType.getAppFn with
      | .const fnName _ =>
        let short := shortComponentName fnName
        (short.startsWith "Monad" || short == "LawfulMonad" ||
         short == "Functor" || short == "Applicative" || short == "Alternative") &&
          exprMentionsBVar depth binderType
      | _ => false
    isMonadClass || telescopeHasMonadConstraint (depth + 1) body
  | _ => false

/-- Collect parameter names whose kernel type is `Type u → Type v` AND which have a monad/functor
    typeclass constraint in the same `forallE` telescope (e.g. `{m : Type → Type} [Monad m]`). -/
def collectMonadParameterNames : Expr → Std.HashSet String
  | .forallE binderName binderType body _ =>
    let rest := collectMonadParameterNames body
    if isUserBinderName binderName && isUnaryTypeConstructorType binderType &&
        telescopeHasMonadConstraint 0 body then
      rest.insert binderName.toString
    else
      rest
  | _ => {}

/-- Walk leading `forallE` binders of a type `Expr`, returning `(parameters, returnType)`. -/
def collectTypeParametersAndReturn : Expr → Array String → Array String × Expr
  | .forallE binderName _ body _, accumulator =>
    let next := if isUserBinderName binderName then pushUnique accumulator binderName.toString else accumulator
    collectTypeParametersAndReturn body next
  | expression, accumulator => (accumulator, expression)

/-- Walk leading `forallE` binders of a type `Expr` to collect parameter names. -/
def collectTypeParameters (expression : Expr) (accumulator : Array String) : Array String :=
  (collectTypeParametersAndReturn expression accumulator).1

/-- Walk leading `lam` binders of a value `Expr` to collect parameter names, then return
    `(parameters, innerBody)`. -/
def collectLeadingLambdaParameters : Expr → Array String → Array String × Expr
  | .lam binderName _ body _, accumulator =>
    let next := if isUserBinderName binderName then pushUnique accumulator binderName.toString else accumulator
    collectLeadingLambdaParameters body next
  | expression, accumulator => (accumulator, expression)

/-- Recursively walk an `Expr` body to collect all local variable bindings (`letE` and inner `lam`). -/
def collectLocalVariables : Expr → Array String → Array String
  | .letE binderName type value body _, accumulator =>
    let afterType := collectLocalVariables type accumulator
    let afterValue := collectLocalVariables value afterType
    let withBinder := if isUserBinderName binderName then pushUnique afterValue binderName.toString else afterValue
    collectLocalVariables body withBinder
  | .lam binderName type body _, accumulator =>
    let afterType := collectLocalVariables type accumulator
    let withBinder := if isUserBinderName binderName then pushUnique afterType binderName.toString else afterType
    collectLocalVariables body withBinder
  | .forallE binderName type body _, accumulator =>
    let afterType := collectLocalVariables type accumulator
    let withBinder := if isUserBinderName binderName then pushUnique afterType binderName.toString else afterType
    collectLocalVariables body withBinder
  | .app functionExpr argumentExpr, accumulator =>
    let isImplicitSubtypePredicate :=
      match functionExpr with
      | .app (.const name _) _ =>
        name == ``Subtype.val || name == ``Subtype.mk || name == ``Subtype.property
      | _ => false
    if isImplicitSubtypePredicate then
      collectLocalVariables functionExpr accumulator
    else
      collectLocalVariables argumentExpr (collectLocalVariables functionExpr accumulator)
  | .mdata _ inner, accumulator => collectLocalVariables inner accumulator
  | .proj _ _ inner, accumulator => collectLocalVariables inner accumulator
  | _, accumulator => accumulator

/-- Push a single-component user binder identifier from a parsed `.ident` `Name`. -/
def pushBinderIdent (val : Name) (acc : Array String) : Array String :=
  if val.isAnonymous then acc
  else
    let name := val.eraseMacroScopes.toString
    if name.isEmpty || name == "_" || name == "rfl" || name.contains '.' then acc
    else pushUnique acc name

theorem pushBinderIdent_anonymous (acc : Array String) :
    pushBinderIdent .anonymous acc = acc := by
  simp [pushBinderIdent, Name.isAnonymous]

/-- Collect local binder identifiers from a pattern or binder AST subtree (`letPatDecl`,
    `matchAlt` patterns, `basicFun` binders, `intro`/`intros`/`funext`, `doPatDecl`, `doForDecl`). -/
def collectAstPatternBinders (stx : Syntax) (acc : Array String) : Array String :=
  match stx with
  | .ident _ _ val _ => pushBinderIdent val acc
  | .node _ kind args =>
    if kind == ``Parser.Term.dotIdent || kind == ``Parser.Term.proj ||
       kind == ``Parser.Term.typeSpec then
      acc
    else if kind == ``Parser.Term.typeAscription || kind == ``Parser.Term.explicitBinder ||
            kind == ``Parser.Term.implicitBinder || kind == ``Parser.Term.strictImplicitBinder ||
            kind == ``Parser.Term.instBinder || kind == ``Parser.Term.app then
      if h : 1 < args.size then collectAstPatternBinders (args[1]'h) acc else acc
    else
      args.attach.foldl (fun cur ⟨child, _⟩ => collectAstPatternBinders child cur) acc
  | _ => acc
termination_by sizeOf stx
decreasing_by
  · have := Array.sizeOf_lt_of_mem (Array.getElem_mem h)
    simp_wf; omega
  · have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf; omega

/-- Walk real Lean `Parser.Tactic.*` and `Parser.Term.*` binder AST nodes to extract all
    user-authored local binder names in a declaration's body/proof. -/
def extractProofLocalBindersFromAst (nodes : Array Syntax) : Array String :=
  let collectSlot (args : Array Syntax) (idx : Nat) (acc : Array String) : Array String :=
    match args[idx]? with
    | some slot => collectAstPatternBinders slot acc
    | none => acc
  let rec walk : Syntax → Array String → Array String
    | stx@(.node _ kind args), acc =>
      if kind == ``Parser.Command.declSig || kind == ``Parser.Command.optDeclSig ||
         kind == ``Parser.Command.declModifiers || syntaxIsQuot stx then
        acc
      else
        let acc' :=
          if kind == ``Lean.binderIdent || kind == ``Parser.Tactic.rcasesPat.one ||
             kind == ``Parser.Term.letPatDecl || kind == ``Parser.Term.sufficesDecl ||
             kind == ``Parser.Term.basicFun || kind == ``Parser.Term.doIdDecl ||
             kind == ``Parser.Term.doPatDecl then
            collectSlot args 0 acc
          else if kind == ``Parser.Term.letIdDecl then
            collectSlot args 1 (collectSlot args 0 acc)
          else if kind == ``Parser.Tactic.intro || kind == ``Parser.Tactic.intros ||
                  kind == `tacticFunext___ || kind == `«tacticBy_cases_:_» ||
                  kind == ``Parser.Term.matchAlt || kind == ``Parser.Term.doForDecl then
            collectSlot args 1 acc
          else if kind == ``Parser.Tactic.inductionAltLHS || kind == ``Parser.Tactic.injection then
            collectSlot args 2 acc
          else if kind == ``Parser.Tactic.generalizeArg then
            collectSlot args 3 (collectSlot args 0 acc)
          else if kind == ``Parser.Term.structInstField then
            match args[1]? with
            | some rhs => collectSlot rhs.getArgs 0 acc
            | none => acc
          else acc
        args.foldl (fun cur child => walk child cur) acc'
    | _, acc => acc
  nodes.foldl (fun acc stx => walk stx acc) #[]

/-- Return `true` iff any AST node in `nodes` contains a tactic block or `where` clause. -/
def astHasTacticOrWhere (nodes : Array Syntax) : Bool :=
  let rec walk : Syntax → Bool
    | .node _ kind args =>
      kind == ``Parser.Term.byTactic || kind == ``Parser.Term.whereDecls ||
      kind == ``Parser.Command.whereStructInst ||
      args.foldl (fun found child => found || walk child) false
    | _ => false
  nodes.any walk

/-- Source `(startLine, endLine)` 1-based range for `declarationName` from `declRangeExt`. -/
def declarationLineRange (environment : Environment) (declarationName : Name) : Nat × Nat :=
  match Lean.declRangeExt.find? environment declarationName with
  | some ranges => (ranges.range.pos.line, ranges.range.endPos.line)
  | none => (0, 0)

/-- Source start line for `declarationName` from `declRangeExt` (defaults to `0`). -/
def declarationStartLine (environment : Environment) (declarationName : Name) : Nat :=
  (declarationLineRange environment declarationName).1

/-- Extract the declaration name from a `Meta.InstanceEntry`, if present. -/
def instanceEntryName? (entry : Meta.InstanceEntry) : Option Name :=
  match entry.globalName? with
  | some name => some name
  | none =>
    match entry.val.getAppFn with
    | .const name _ => some name
    | _ => none

/-- Insert `entry`'s name into `accumulator` when present. -/
def insertInstanceEntry (accumulator : Std.HashSet Name) (entry : Meta.InstanceEntry) : Std.HashSet Name :=
  match instanceEntryName? entry with
  | some name => accumulator.insert name
  | none => accumulator

/-- Build the set of all typeclass instance names registered in `environment`. -/
def collectInstanceNames (environment : Environment) : Std.HashSet Name :=
  let extension := Meta.instanceExtension
  let fromState := (extension.getState environment).discrTree.foldValues (init := ({} : Std.HashSet Name))
    insertInstanceEntry
  Fin.foldl environment.header.moduleNames.size (fun accumulator moduleIndex =>
    (extension.ext.getModuleEntries environment moduleIndex.val).foldl (fun current entry =>
      match entry with
      | .global value | .scoped _ value => insertInstanceEntry current value) accumulator) fromState

/-- Collect all declarations belonging to `targetModuleName` from `environment`. -/
def collectModuleDeclarations (environment : Environment) (targetModuleName : Name) :
    Array (Name × ConstantInfo) :=
  match environment.getModuleIdx? targetModuleName with
  | none => #[]
  | some targetModuleIndex =>
    environment.constants.map₁.fold (init := #[]) fun accumulator declarationName constantInfo =>
      match environment.getModuleIdxFor? declarationName with
      | some moduleIndex =>
        if moduleIndex == targetModuleIndex then accumulator.push (declarationName, constantInfo)
        else accumulator
      | none => accumulator

/-- Collect all structure projection & constructor names in `moduleDeclarations` so they are nested
    under their owning `Structure`/`Class`/`Inductive` instead of listed twice at top level. -/
def collectStructureOwnedNames (environment : Environment)
    (moduleDeclarations : Array (Name × ConstantInfo)) : Std.HashSet Name :=
  moduleDeclarations.foldl (init := {}) fun accumulator (declarationName, constantInfo) =>
    match constantInfo with
    | .inductInfo inductiveValue =>
      let withCtors := inductiveValue.ctors.foldl (fun current ctorName => current.insert ctorName) accumulator
      match Lean.getStructureInfo? environment declarationName with
      | none => withCtors
      | some structureInfo =>
        structureInfo.fieldInfo.foldl (fun current field => current.insert field.projFn) withCtors
    | _ => accumulator

/-- Unwrap `Parser.Command.declaration` to its inner command syntax node (`definition`, `theorem`, etc.). -/
def unwrapDeclSyntax (stx : Syntax) : Syntax :=
  match stx with
  | .node _ kind args =>
    if kind == ``Parser.Command.declaration then args.getD 1 stx else stx
  | other => other

/-- Classify the first matching declaration/command AST node in `astNodes` into a `NodeKind`. -/
def astDeclKind? (astNodes : Array Syntax) : Option NodeKind :=
  astNodes.findSome? fun stx =>
    let inner := unwrapDeclSyntax stx
    let kind := inner.getKind
    if kind == ``Parser.Command.macro_rules then some .macroRulesDecl
    else if kind == ``Parser.Command.elab_rules then some .elabRulesDecl
    else if kind == ``Parser.Command.syntaxCat then some .syntaxCategoryDecl
    else if kind == ``Parser.Command.notation || kind == ``Parser.Command.mixfix then some .notationDecl
    else if kind == ``Parser.Command.syntax then some .syntaxDecl
    else if kind == ``Parser.Command.instance then some .instanceDecl
    else if kind == ``Parser.Command.abbrev then some .abbrevDecl
    else if kind == ``Parser.Command.initialize then some .initializeDecl
    else if kind == ``Parser.Command.structure then
      if inner.getArgs[0]?.map Syntax.getKind == some ``Parser.Command.classTk then some .classDecl
      else some .structureDecl
    else if kind == ``Parser.Command.classInductive then some .classDecl
    else if kind == ``Parser.Command.inductive then some .inductiveDecl
    else if kind == ``Parser.Command.theorem then some .theoremDecl
    else if kind == ``Parser.Command.opaque then some .opaqueDecl
    else if kind == ``Parser.Command.axiom then some .axiomDecl
    else if kind == ``Parser.Command.definition then some .defDecl
    else none

theorem astDeclKind?_empty : astDeclKind? #[] = none := by
  simp [astDeclKind?]

/-- Classify a declaration into its precise `NodeKind` using `ConstantInfo` and parsed `Syntax` AST nodes. -/
def classifyConstantInfo (environment : Environment) (instanceNames : Std.HashSet Name)
    (astNodes : Array Syntax) (declarationName : Name) : ConstantInfo → NodeKind
  | .defnInfo _ =>
    match astDeclKind? astNodes with
    | some .macroRulesDecl => .macroRulesDecl
    | some .elabRulesDecl => .elabRulesDecl
    | some .syntaxCategoryDecl => .syntaxCategoryDecl
    | some .notationDecl => .notationDecl
    | some .syntaxDecl => .syntaxDecl
    | some .instanceDecl => .instanceDecl
    | some .abbrevDecl => .abbrevDecl
    | _ =>
      if instanceNames.contains declarationName then .instanceDecl
      else if Lean.getReducibilityStatusCore environment declarationName == ReducibilityStatus.reducible then .abbrevDecl
      else .defDecl
  | .thmInfo _ =>
    if instanceNames.contains declarationName || astDeclKind? astNodes == some .instanceDecl then .instanceDecl
    else .theoremDecl
  | .opaqueInfo _ =>
    if astDeclKind? astNodes == some .initializeDecl then .initializeDecl else .opaqueDecl
  | .axiomInfo _ => .axiomDecl
  | .inductInfo _ =>
    if Lean.isClass environment declarationName || astDeclKind? astNodes == some .classDecl then .classDecl
    else if Lean.isStructure environment declarationName || astDeclKind? astNodes == some .structureDecl then .structureDecl
    else .inductiveDecl
  | .ctorInfo _ => .constructorDecl
  | .recInfo _ => .defDecl
  | .quotInfo _ => .axiomDecl

/-- Build child `Parameter` and `Variable` nodes for a value-bearing declaration, walking all child
    auxiliaries (`match_*`, `_unary`, `_mutual`, `_sunfold`) and supplementing stripped `module`
    theorem proof bodies from parsed `Syntax` AST binder nodes. -/
def buildValueBinderChildren (environment : Environment)
    (moduleDeclarations : Array (Name × ConstantInfo))
    (astNodes : Array Syntax) (spanTokens binderTokens : Std.HashSet String)
    (declarationName : Name) (constantInfo : ConstantInfo) : List TreeNode :=
  let line := declarationStartLine environment declarationName
  let (typeParameters, returnTypeExpr) := collectTypeParametersAndReturn constantInfo.type #[]
  let returnTypeVariables := collectLocalVariables returnTypeExpr #[]
  let (allParameters, initialVariables) :=
    match constantInfo.value? with
    | none => (typeParameters, returnTypeVariables)
    | some bodyExpr =>
      let (lambdaParameters, innerBody) := collectLeadingLambdaParameters bodyExpr typeParameters
      let bodyVariables := collectLocalVariables innerBody returnTypeVariables
      (lambdaParameters, bodyVariables)
  let (withAuxVariables, hasStrippedProofAux) := moduleDeclarations.foldl (init := (initialVariables, false))
    fun (accumulator, hasStripped) (candidateName, candidateInfo) =>
      if isChildAuxiliaryOf declarationName candidateName then
        match candidateInfo.value? with
        | some auxExpr => (collectLocalVariables auxExpr accumulator, hasStripped)
        | none => (accumulator, true)
      else
        (accumulator, hasStripped)
  let withProofVariables :=
    let astKind := astDeclKind? astNodes
    let isMetaCodegen :=
      spanTokens.contains "MacroM" || spanTokens.contains "CommandElabM" ||
      spanTokens.contains "TermElabM" || spanTokens.contains "TSyntax" ||
      astKind == some .macroRulesDecl || astKind == some .elabRulesDecl
    match constantInfo with
    | .thmInfo _ =>
      (extractProofLocalBindersFromAst astNodes).foldl pushUnique withAuxVariables
    | _ =>
      if hasStrippedProofAux || (!isMetaCodegen && astHasTacticOrWhere astNodes) then
        (extractProofLocalBindersFromAst astNodes).foldl pushUnique withAuxVariables
      else
        withAuxVariables
  let visibleParameters := allParameters.filter fun parameterName => binderTokens.contains parameterName
  let visibleVariables := withProofVariables.foldl (init := #[]) fun accumulator variableName =>
    if !binderTokens.contains variableName || visibleParameters.contains variableName then
      accumulator
    else
      pushUnique accumulator variableName
  let monadParameters := collectMonadParameterNames constantInfo.type
  let parameterNodes := visibleParameters.toList.map fun parameterName =>
    TreeNode.mk .parameter parameterName line [] (monadParameters.contains parameterName)
  let variableNodes := visibleVariables.toList.map fun variableName =>
    TreeNode.mk .variable variableName line []
  parameterNodes ++ variableNodes

/-- Return `true` iff `astNodes` contains an explicit `Parser.Command.structCtor` declaring `ctorName ::`. -/
def hasExplicitStructureConstructorInAst (astNodes : Array Syntax) (ctorName : String) : Bool :=
  let rec walk : Syntax → Bool
    | .node _ kind args =>
      if kind == ``Parser.Command.structCtor then
        match args[1]? with
        | some (Syntax.ident _ _ val _) => val.eraseMacroScopes.toString == ctorName
        | _ => false
      else
        args.foldl (fun found child => found || walk child) false
    | _ => false
  astNodes.any walk

theorem hasExplicitStructureConstructorInAst_empty (ctorName : String) :
    hasExplicitStructureConstructorInAst #[] ctorName = false := by
  simp [hasExplicitStructureConstructorInAst]

/-- Extract named binders (`Parameter`) from a structure/class field's own type (skipping the
    enclosing structure/class type parameters and `self`). -/
def buildFieldBinderChildren (environment : Environment) (binderTokens : Std.HashSet String)
    (parentParams : Array String) (numStructParams : Nat) (projFn : Name) (fieldLine : Nat) : List TreeNode :=
  match environment.find? projFn with
  | none => []
  | some projInfo =>
    let fieldType := skipLeadingForalls (numStructParams + 1) projInfo.type
    let (typeBinders, returnType) := collectTypeParametersAndReturn fieldType #[]
    let allBinders := collectLocalVariables returnType typeBinders
    let monadFieldParameters := collectMonadParameterNames fieldType
    let visible := allBinders.filter fun name =>
      binderTokens.contains name && !parentParams.contains name
    visible.toList.map fun name => TreeNode.mk .parameter name fieldLine [] (monadFieldParameters.contains name)

/-- Build child nodes (`Parameter`, `Constructor`, `Field`) for an inductive/structure/class declaration,
    sorting fields by source line and skipping parent type params on inductive constructors. -/
def buildInductiveChildren (environment : Environment)
    (astNodes : Array Syntax) (spanTokens binderTokens : Std.HashSet String)
    (declarationName : Name) (inductiveValue : InductiveVal) : List TreeNode :=
  let line := declarationStartLine environment declarationName
  let parentParams := (collectTypeParameters inductiveValue.type #[]).filter
    fun parameterName => binderTokens.contains parameterName
  let parameterNodes := parentParams.toList.map fun parameterName =>
    TreeNode.mk .parameter parameterName line []
  match Lean.getStructureInfo? environment declarationName with
  | some structureInfo =>
    let constructorNodes :=
      match inductiveValue.ctors with
      | [ctorName] =>
        let shortCtor := shortComponentName ctorName
        if hasExplicitStructureConstructorInAst astNodes shortCtor then
          let ctorLine := declarationStartLine environment ctorName
          [TreeNode.mk .constructorDecl shortCtor (if ctorLine == 0 then line else ctorLine) []]
        else []
      | _ => []
    let rawFieldEntries := structureInfo.fieldInfo.toList.filterMap fun field =>
      let fieldName := field.fieldName.toString
      if spanTokens.contains fieldName then
        let fieldLine := declarationStartLine environment field.projFn
        let effectiveLine := if fieldLine == 0 then line else fieldLine
        let fieldChildren := buildFieldBinderChildren environment binderTokens parentParams
          inductiveValue.numParams field.projFn effectiveLine
        some (effectiveLine, TreeNode.mk .fieldDecl fieldName effectiveLine fieldChildren)
      else
        none
    let sortedFieldNodes := (rawFieldEntries.mergeSort fun left right => left.1 ≤ right.1).map fun entry => entry.2
    parameterNodes ++ constructorNodes ++ sortedFieldNodes
  | none =>
    let constructorNodes := inductiveValue.ctors.filterMap fun ctorName =>
      let shortCtor := shortComponentName ctorName
      if spanTokens.contains shortCtor then
        let ctorLine := declarationStartLine environment ctorName
        let ctorParameters :=
          match environment.find? ctorName with
          | some ctorInfo =>
            let afterInductiveParams := skipLeadingForalls inductiveValue.numParams ctorInfo.type
            ((collectTypeParameters afterInductiveParams #[]).filter
              fun parameterName => spanTokens.contains parameterName).toList.map fun parameterName =>
                TreeNode.mk .parameter parameterName (if ctorLine == 0 then line else ctorLine) []
          | none => []
        some (TreeNode.mk .constructorDecl shortCtor
          (if ctorLine == 0 then line else ctorLine) ctorParameters)
      else
        none
    parameterNodes ++ constructorNodes

/-- Extract `namespace <Name>` declarations from parsed `Lean.Parser.Command.namespace` AST nodes. -/
def extractNamespaceEntriesFromAst (sourceText : String) (cmds : Array Syntax) :
    Array (Nat × String × TreeNode) :=
  let fileMap := FileMap.ofString sourceText
  let rec walk : Syntax → Array (Nat × String × TreeNode) → Array (Nat × String × TreeNode)
    | stx@(.node _ kind args), acc =>
      if syntaxIsQuot stx then acc
      else
        let acc' :=
          if kind == ``Parser.Command.namespace then
            match args[1]? with
            | some (Syntax.ident (.original _ startPos _ endPos) _ _ _) =>
              let namePart := String.Pos.Raw.extract sourceText startPos endPos
              let lineNumber := (fileMap.toPosition startPos).line
              acc.push (lineNumber, namePart, TreeNode.mk .namespaceDecl namePart lineNumber [])
            | _ => acc
          else acc
        args.foldl (fun current child => walk child current) acc'
    | _, acc => acc
  cmds.foldl (fun acc cmd => walk cmd acc) #[]

/-- Deduplicate `<anonymous>` entries that share the same `(lineNumber, nodeKindLabel)`. -/
def deduplicateAnonymousEntries :
    List (Nat × String × TreeNode) → Std.HashSet (Nat × String) → List TreeNode → List TreeNode
  | [], _, accumulator => accumulator.reverse
  | (lineNumber, displayName, node) :: tail, seenAnonymous, accumulator =>
    if displayName == "<anonymous>" then
      let key := (lineNumber, match node with | .mk kind _ _ _ _ => nodeKindLabel kind)
      if seenAnonymous.contains key then
        deduplicateAnonymousEntries tail seenAnonymous accumulator
      else
        deduplicateAnonymousEntries tail (seenAnonymous.insert key) (node :: accumulator)
    else
      deduplicateAnonymousEntries tail seenAnonymous (node :: accumulator)

/-- Build the top-to-bottom `TreeNode` for a single compiled module file, keeping ONLY declarations
    and binders that directly appear in the parsed `.lean` `Syntax` AST. -/
def buildFileTree (environment : Environment) (instanceNames : Std.HashSet Name)
    (filePath : String) (sourceText : String) (moduleName : Name)
    (parsedCommands : Array Syntax := #[]) : TreeNode :=
  let fileMap := FileMap.ofString sourceText
  let declAstEntries := collectDeclAstEntries fileMap parsedCommands
  let moduleDeclarations := collectModuleDeclarations environment moduleName
  let ownedNames := collectStructureOwnedNames environment moduleDeclarations
  let namespaceEntries := extractNamespaceEntriesFromAst sourceText parsedCommands
  let rawEntries := moduleDeclarations.foldl (init := namespaceEntries) fun accumulator (declarationName, constantInfo) =>
    if isCompilerAuxiliaryName environment declarationName || ownedNames.contains declarationName then
      accumulator
    else
      let (startLine, endLine) := declarationLineRange environment declarationName
      let astNodes := findDeclAstNodes declAstEntries startLine endLine
      let spanTokens := collectAstSpanTokens astNodes
      let binderTokens := collectAstBinderTokens astNodes
      let headerDottedTokens := collectAstHeaderDottedTokens astNodes
      let shortName := shortComponentName declarationName
      let kind := classifyConstantInfo environment instanceNames astNodes declarationName constantInfo
      let nameInSource := spanTokens.contains shortName
      let isAnonymousRule :=
        (kind == .instanceDecl && !nameInSource && astDeclKind? astNodes == some .instanceDecl) ||
        (kind == .syntaxDecl && !nameInSource) ||
        kind == .notationDecl ||
        kind == .macroRulesDecl || kind == .elabRulesDecl
      if !nameInSource && !isAnonymousRule then
        accumulator
      else
        let displayName :=
          if isAnonymousRule then "<anonymous>"
          else writtenDeclarationName headerDottedTokens declarationName
        let children :=
          match constantInfo with
          | .inductInfo inductiveValue =>
            buildInductiveChildren environment astNodes spanTokens binderTokens declarationName inductiveValue
          | _ =>
            buildValueBinderChildren environment moduleDeclarations astNodes spanTokens binderTokens declarationName constantInfo
        accumulator.push (startLine, displayName, TreeNode.mk kind displayName startLine children)
  let sortedEntries := rawEntries.toList.mergeSort fun left right =>
    if left.1 != right.1 then left.1 < right.1 else left.2.1 ≤ right.2.1
  TreeNode.mk .file filePath 0 (deduplicateAnonymousEntries sortedEntries {} [])

/-- Convert a workspace-relative `.lean` file path into its Lean module `Name`. -/
def filePathToModuleName (rawPath : String) : Name :=
  let normalized := normalizeRelativePath rawPath
  let withoutProofsPrefix :=
    if normalized.startsWith "proofs/" then (normalized.drop 7).toString else normalized
  let withoutExtension :=
    if withoutProofsPrefix.endsWith ".lean" then
      String.ofList (withoutProofsPrefix.toList.take (withoutProofsPrefix.length - 5))
    else
      withoutProofsPrefix
  let parts := (withoutExtension.splitOn "/").filter fun part => !part.isEmpty && part != "."
  parts.foldl Name.str Name.anonymous

/-- Resolve a `.lean` file path to its compiled Lean module `Name` by stripping any Lake `srcDir`
    prefix (`proofs/`, `tools/check-names/`, `src/`, etc.) whose `.olean` exists in `.lake/build/lib/lean/`. -/
def resolveFilePathToModuleName (rawPath : String) : IO Name := do
  let normalized := normalizeRelativePath rawPath
  let withoutExtension :=
    if normalized.endsWith ".lean" then (normalized.dropEnd 5).toString else normalized
  let parts := (withoutExtension.splitOn "/").filter fun part => !part.isEmpty && part != "."
  let rec trySuffixes : List String → IO (Option Name)
    | [] => return none
    | segs@(_ :: tail) => do
      let relOlean := ".lake/build/lib/lean/" ++ String.intercalate "/" segs ++ ".olean"
      if ← (relOlean : System.FilePath).pathExists then
        return some (segs.foldl Name.str Name.anonymous)
      else
        trySuffixes tail
  match ← trySuffixes parts with
  | some resolved => return resolved
  | none => return filePathToModuleName rawPath

/-- Discovered filesystem tree (folders and `.lean` files). -/
inductive FileSystemEntry where
  | file (path : String) (moduleName : Name)
  | folder (path : String) (children : List FileSystemEntry)

/-- Collect all Lean module names inside a `FileSystemEntry`. -/
def collectModuleNames : FileSystemEntry → Array Name → Array Name
  | .file _ moduleName, accumulator => accumulator.push moduleName
  | .folder _ children, accumulator => collectList children accumulator
where
  collectList : List FileSystemEntry → Array Name → Array Name
    | [], accumulator => accumulator
    | head :: tail, accumulator => collectList tail (collectModuleNames head accumulator)

/-- Recursively discover `.lean` files under `rootPath` with bounded depth `fuel`. -/
def discoverFileSystem (rootPath : System.FilePath) (fuel : Nat := 32) : IO (Option FileSystemEntry) := do
  match fuel with
  | 0 => return none
  | remaining + 1 =>
    if ← rootPath.isDir then
      let entries ← rootPath.readDir
      let visibleEntries := (entries.toList.filter fun entry => !entry.fileName.startsWith ".").mergeSort
        fun left right => left.fileName ≤ right.fileName
      let children ← visibleEntries.filterMapM fun entry => discoverFileSystem entry.path remaining
      return if children.isEmpty then none else some (.folder rootPath.toString children)
    else
      let pathString := rootPath.toString
      if pathString.endsWith ".lean" then
        let moduleName ← resolveFilePathToModuleName pathString
        return some (.file pathString moduleName)
      else return none

/-- Materialize a `FileSystemEntry` into a `TreeNode` using the loaded `Environment` and source files. -/
def materializeTree (environment : Environment) (instanceNames : Std.HashSet Name) :
    FileSystemEntry → IO TreeNode
  | .file path moduleName => do
    let sourceText ← IO.FS.readFile path
    let parsedCmds ← parseFileCommandsCached environment sourceText path
    return buildFileTree environment instanceNames path sourceText moduleName parsedCmds
  | .folder path children => do
    let childNodes ← materializeList environment instanceNames children
    return TreeNode.mk .folder path 0 childNodes
where
  materializeList (environment : Environment) (instanceNames : Std.HashSet Name) :
      List FileSystemEntry → IO (List TreeNode)
    | [] => return []
    | head :: tail => do
      let headNode ← materializeTree environment instanceNames head
      let tailNodes ← materializeList environment instanceNames tail
      return headNode :: tailNodes

/-- Render a `TreeNode` as an indented Unicode box-drawing tree. -/
def renderTreeLines (node : TreeNode) : List String :=
  renderRoot node
where
  renderChildren (prefixText : String) : List TreeNode → List String
    | [] => []
    | [lastChild] => renderChild prefixText true lastChild
    | head :: tail => renderChild prefixText false head ++ renderChildren prefixText tail

  renderChild (prefixText : String) (isLast : Bool) : TreeNode → List String
    | .mk kind name line children _ =>
      let connector := if isLast then "└── " else "├── "
      let nextPrefix := prefixText ++ (if isLast then "    " else "│   ")
      let lineSuffix := if line == 0 then "" else s!" (line {line})"
      let header := s!"{prefixText}{connector}[{nodeKindLabel kind}] {name}{lineSuffix}"
      header :: renderChildren nextPrefix children

  renderRoot : TreeNode → List String
    | .mk kind name line children _ =>
      let lineSuffix := if line == 0 then "" else s!" (line {line})"
      let header := s!"[{nodeKindLabel kind}] {name}{lineSuffix}"
      header :: renderChildren "" children

/-- Escape a string for JSON output. -/
def escapeJsonString (text : String) : String :=
  text.foldl (init := "") fun accumulator character =>
    match character with
    | '"' => accumulator ++ "\\\""
    | '\\' => accumulator ++ "\\\\"
    | '\n' => accumulator ++ "\\n"
    | '\r' => accumulator ++ "\\r"
    | '\t' => accumulator ++ "\\t"
    | other => accumulator.push other

/-- Render a `TreeNode` as formatted JSON. -/
def renderTreeJson (node : TreeNode) (indent : Nat := 0) : String :=
  let padding := String.ofList (List.replicate indent ' ')
  match node with
  | .mk kind name line children isMonadParam =>
    let escapedName := escapeJsonString name
    let kindText := nodeKindLabel kind
    let monadField := if isMonadParam then ", \"isMonadParameter\": true" else ""
    if children.isEmpty then
      s!"{padding}\{\"kind\": \"{kindText}\", \"name\": \"{escapedName}\", \"line\": {line}{monadField}, \"children\": []}"
    else
      let renderedChildren := renderJsonList children (indent + 2)
      s!"{padding}\{\"kind\": \"{kindText}\", \"name\": \"{escapedName}\", \"line\": {line}{monadField}, \"children\": [\n{renderedChildren}\n{padding}]}"
where
  renderJsonList (children : List TreeNode) (indent : Nat) : String :=
    match children with
    | [] => ""
    | [single] => renderTreeJson single indent
    | head :: tail => renderTreeJson head indent ++ ",\n" ++ renderJsonList tail indent

/-- Parsed unified `<target>` expression (`<file>`, `<dir>`, `<file>:<symbol>[#<local>][@<line>]`,
    or `<dotted.symbol>[#<local>][@<line>]`). -/
structure ParsedTarget where
  raw : String
  fileHint? : Option String
  symbol? : Option String
  localBinder? : Option String
  lineHint : LocalLineFilter
  deriving Repr

/-- Split optional trailing `@<line>` or `@*` from `text`. -/
def splitLineHint (text : String) : String × LocalLineFilter :=
  match (text.splitOn "@").reverse with
  | lineStr :: revRest =>
    if revRest.isEmpty then (text, .unique)
    else if lineStr == "*" then
      (String.intercalate "@" revRest.reverse, .all)
    else
      match lineStr.toNat? with
      | some lineNum => (String.intercalate "@" revRest.reverse, .atLine lineNum)
      | none => (text, .unique)
  | [] => (text, .unique)

/-- Split optional `#<local>` binder suffix from `text`. -/
def splitLocalBinder (text : String) : String × Option String :=
  match text.splitOn "#" with
  | [beforeHash, localPart] =>
    if !beforeHash.isEmpty && !localPart.isEmpty then (beforeHash, some localPart)
    else (text, none)
  | _ => (text, none)

/-- Parse a unified `<target>` string into `ParsedTarget`. -/
def parseTarget (raw : String) : ParsedTarget :=
  let (withoutLine, lineHint) := splitLineHint raw
  let (beforeHash, localBinder?) := splitLocalBinder withoutLine
  match beforeHash.splitOn ":" with
  | [filePart, symPart] =>
    if !filePart.isEmpty && !symPart.isEmpty then
      { raw, fileHint? := some (normalizeRelativePath filePart), symbol? := some symPart, localBinder?, lineHint }
    else
      { raw, fileHint? := none, symbol? := some beforeHash, localBinder?, lineHint }
  | _ =>
    if beforeHash.endsWith ".lean" || beforeHash.endsWith "/" || beforeHash.contains '/' then
      { raw, fileHint? := some (normalizeRelativePath beforeHash), symbol? := none, localBinder?, lineHint }
    else
      { raw, fileHint? := none, symbol? := some beforeHash, localBinder?, lineHint }

/-- Selector matching: filter `node` to the subtree(s) addressed by `selector`. -/
def selectTreeNodes (selector : String) (root : TreeNode) : List TreeNode :=
  let rawParts := (selector.splitOn ".").filter (!·.isEmpty)
  let rec matchNode (activeParts : List String) (node : TreeNode) : List TreeNode :=
    match node with
    | .mk kind name line children _ =>
      match kind with
      | .folder =>
        if name == selector then [node]
        else children.flatMap (matchNode activeParts)
      | .file =>
        let modParts := (filePathToModuleName name).components.map Name.toString
        if name == selector || String.intercalate "." modParts == selector then [node]
        else
          let nsPrefixes := (children.filterMap fun child =>
            match child with
            | .mk .namespaceDecl nsName _ _ _ => some ((nsName.splitOn ".").filter (!·.isEmpty))
            | _ => none).mergeSort fun a b => a.length ≥ b.length
          let rec stripNsLoop (fuel : Nat) (cur : List String) : List String :=
            match fuel with
            | 0 => cur
            | remaining + 1 =>
              match nsPrefixes.find? fun ns => ns.isPrefixOf cur && cur.length > ns.length with
              | some ns => stripNsLoop remaining (cur.drop ns.length)
              | none => cur
          let strippedNs := stripNsLoop nsPrefixes.length activeParts
          let matchedNs := children.flatMap (matchNode strippedNs)
          let matched :=
            if !matchedNs.isEmpty then matchedNs
            else
              let strippedMod := if modParts.isPrefixOf activeParts then activeParts.drop modParts.length else activeParts
              children.flatMap (matchNode (stripNsLoop nsPrefixes.length strippedMod))
          if matched.isEmpty then [] else [TreeNode.mk .file name line matched]
      | _ =>
        match activeParts with
        | [] => []
        | [single] =>
          if name == single || name.endsWith ("." ++ single) then [node]
          else children.flatMap (matchNode activeParts)
        | head :: tail =>
          let joined := String.intercalate "." (head :: tail)
          if name == joined then [node]
          else if name == head || name.endsWith ("." ++ head) then
            let sub := children.flatMap (matchNode tail)
            if sub.isEmpty then [] else [TreeNode.mk kind name line sub]
          else children.flatMap (matchNode activeParts)
  matchNode rawParts root

/-- Resolved semantic target for `refs` and `rename`. -/
inductive ResolvedTarget where
  | globalDecl (sourcePath : String) (targetModule : String) (targetConst : String) (oldShort : String)
  | syntaxCategory (sourcePath : String) (targetModule : String) (oldCategory : String)
  | localBinder (filePath : String) (moduleName : Name) (declStartLine declEndLine : Nat)
      (oldLocal : String) (lineFilter : LocalLineFilter)
      (parentConst? : Option (String × String) := none)
      (excludedChildRanges : Array (Nat × Nat) := #[])
  | fileModule (oldFilePath : String) (oldModuleName : Name)

/-- Find all workspace modules declaring `declare_syntax_cat <categoryName>` using Lean's real
    `Parser.parseCommand` AST. -/
def findSyntaxCategoryInWorkspace (ileans : Array LoadedModuleIlean) (fileHint? : Option String)
    (categoryName : String) : IO (Array (String × String × Nat)) := do
  let mut hits : Array (String × String × Nat) := #[]
  for entry in ileans do
    let fileOk := match fileHint? with | none => true | some f => entry.sourcePath == f
    if fileOk then
      let source ← IO.FS.readFile entry.sourcePath
      if (source.splitOn "declare_syntax_cat").length > 1 && (source.splitOn categoryName).length > 1 then
        let fileMap := FileMap.ofString source
        let env ← loadModuleEnvironmentCached entry.ilean.module.toString
        let cmds ← parseFileCommandsCached env source entry.sourcePath
        let rec findCat : Syntax → Array Nat → Array Nat
          | stx@(.node _ kind args), acc =>
            if syntaxIsQuot stx then acc
            else
              let acc' :=
                if kind == ``Parser.Command.syntaxCat then
                  match args[2]? with
                  | some (Syntax.ident (.original _ startPos _ endPos) _ _ _) =>
                    if String.Pos.Raw.extract source startPos endPos == categoryName then
                      acc.push (fileMap.toPosition startPos).line
                    else acc
                  | _ => acc
                else acc
              args.foldl (fun current child => findCat child current) acc'
          | _, acc => acc
        for ln in cmds.foldl (fun acc cmd => findCat cmd acc) #[] do
          hits := hits.push (entry.sourcePath, entry.ilean.module.toString, ln)
  return hits

/-- Collect `ByteEdit`s for renaming a `declare_syntax_cat` identifier across `declare_syntax_cat`,
    `syntax` rules, `` `(<cat>| ...) ``, antiquotations `$x:<cat>`, and `` `<cat> `` using Lean's
    real `Parser.parseCommand` `Syntax` AST. -/
def collectSyntaxCategoryEditsInSource (environment : Environment) (source filePath oldCat newCat : String) :
    IO (Array ByteEdit) := do
  if (source.splitOn oldCat).length ≤ 1 then
    return #[]
  let cmds ← parseFileCommandsCached environment source filePath
  let pushIfMatch (startPos endPos : String.Pos.Raw) (acc : Array ByteEdit) : Array ByteEdit :=
    if String.Pos.Raw.extract source startPos endPos == oldCat then
      acc.push { startByte := startPos.byteIdx, endByte := endPos.byteIdx, replacement := newCat }
    else acc
  let rec walk : Syntax → Array ByteEdit → Array ByteEdit
    | .node _ kind args, acc =>
      let acc' :=
        if kind == ``Parser.Command.syntaxCat then
          match args[2]? with
          | some (Syntax.ident (.original _ s _ e) _ _ _) => pushIfMatch s e acc
          | _ => acc
        else if kind == ``Parser.Command.syntax then
          match args.back? with
          | some (Syntax.ident (.original _ s _ e) _ _ _) => pushIfMatch s e acc
          | _ => acc
        else if kind == ``Parser.Command.macroTail || kind == ``Parser.Command.elabTail then
          match args[1]? with
          | some (Syntax.ident (.original _ s _ e) _ _ _) => pushIfMatch s e acc
          | _ => acc
        else if kind == ``Parser.Command.elab_rules then
          match args[5]? with
          | some optCat =>
            match optCat.getArgs[1]? with
            | some (Syntax.ident (.original _ s _ e) _ _ _) => pushIfMatch s e acc
            | _ => acc
          | none => acc
        else if kind == ``Parser.Syntax.cat then
          match args[0]? with
          | some (Syntax.ident (.original _ s _ e) _ _ _) => pushIfMatch s e acc
          | _ => acc
        else if kind == ``Parser.Term.dynamicQuot then
          match args[1]? with
          | some (Syntax.ident (.original _ s _ e) _ _ _) => pushIfMatch s e acc
          | _ => acc
        else if kind == Name.str oldCat.toName "quot" then
          match args[0]? with
          | some (Syntax.atom (.original _ s _ e) _) =>
            if String.Pos.Raw.extract source s e == s!"`({oldCat}|" then
              acc.push { startByte := s.byteIdx, endByte := e.byteIdx, replacement := s!"`({newCat}|" }
            else acc
          | _ => acc
        else if kind == `antiquotName then
          match args[1]? with
          | some (Syntax.atom (.original _ s _ e) _) => pushIfMatch s e acc
          | some (Syntax.ident (.original _ s _ e) _ _ _) => pushIfMatch s e acc
          | _ => acc
        else if kind == ``Parser.Term.quotedName then
          match args[0]? with
          | some nameNode =>
            match nameNode.getArgs[0]? with
            | some (Syntax.atom (.original _ s _ e) _) =>
              if String.Pos.Raw.extract source s e == "`" ++ oldCat then
                acc.push { startByte := s.byteIdx, endByte := e.byteIdx, replacement := "`" ++ newCat }
              else acc
            | _ => acc
          | none => acc
        else acc
      args.foldl (fun current child => walk child current) acc'
    | _, acc => acc
  return cmds.foldl (fun acc cmd => walk cmd acc) #[]

/-- Collect cross-file `FileRenamePlan`s for renaming a `declare_syntax_cat` identifier. -/
def collectSyntaxCategoryRenamePlans (ileans : Array LoadedModuleIlean) (oldCat newCat : String) :
    IO (Array FileRenamePlan) := do
  let mut plans : Array FileRenamePlan := #[]
  for entry in ileans do
    let source ← IO.FS.readFile entry.sourcePath
    if (source.splitOn oldCat).length > 1 then
      let env ← loadModuleEnvironmentCached entry.ilean.module.toString
      let edits ← collectSyntaxCategoryEditsInSource env source entry.sourcePath oldCat newCat
      if !edits.isEmpty then
        plans := plans.push { filePath := entry.sourcePath, edits }
  return plans

/-- Strip `_private.<Mod>.0.` prefix from a raw `.ilean` constant name string. -/
def stripIleanPrivatePrefix (modName constName : String) : String :=
  let pfx := s!"_private.{modName}.0."
  if constName.startsWith pfx then (constName.drop pfx.length).toString else constName

/-- Find all global declarations in `ileans` matching `symbol` (optionally restricted to `fileHint?`). -/
def findGlobalCandidatesInIleans (ileans : Array LoadedModuleIlean)
    (fileHint? : Option String) (symbol : String) :
    Array (String × String × String × String × Nat) :=
  let symParts := (symbol.splitOn ".").filter (!·.isEmpty)
  let exactHits := ileans.foldl (init := #[]) fun acc entry =>
    let fileOk := match fileHint? with | none => true | some f => entry.sourcePath == f
    if !fileOk then acc
    else
      let modStr := entry.ilean.module.toString
      entry.ilean.references.foldl (init := acc) fun inner ident refInfo =>
        match ident, refInfo.definition? with
        | .const m c, some defLoc =>
          if m == modStr then
            let userName := stripIleanPrivatePrefix modStr c
            if userName == symbol then
              let short := (userName.splitOn ".").getLast?.getD userName
              inner.push (entry.sourcePath, modStr, userName, short, defLoc.startPosLine + 1)
            else inner
          else inner
        | _, _ => inner
  if !exactHits.isEmpty then exactHits
  else
    let suffixHits :=
      ileans.foldl (init := #[]) fun acc entry =>
        let fileOk := match fileHint? with | none => true | some f => entry.sourcePath == f
        if !fileOk then acc
        else
          let modStr := entry.ilean.module.toString
          let modParts := modStr.splitOn "."
          let localParts := if modParts.isPrefixOf symParts then symParts.drop modParts.length else symParts
          let suffix := String.intercalate "." localParts
          entry.ilean.references.foldl (init := acc) fun inner ident refInfo =>
            match ident, refInfo.definition? with
            | .const m c, some defLoc =>
              if m == modStr then
                let userName := stripIleanPrivatePrefix modStr c
                if userName == suffix || userName.endsWith ("." ++ suffix) then
                  let short := (userName.splitOn ".").getLast?.getD userName
                  inner.push (entry.sourcePath, modStr, userName, short, defLoc.startPosLine + 1)
                else inner
              else inner
            | _, _ => inner
    if !suffixHits.isEmpty then suffixHits
    else
      -- Pure `namespace Foo` targeting: if no `.const` matches `symbol` directly, check if any
      -- defined `.const` lives under `symbol ++ "."` and return one canonical namespace candidate.
      let nsPrefix := symbol ++ "."
      let short := (symbol.splitOn ".").getLast?.getD symbol
      let nsHit? := ileans.findSome? fun entry =>
        let fileOk := match fileHint? with | none => true | some f => entry.sourcePath == f
        if !fileOk then none
        else
          let modStr := entry.ilean.module.toString
          let hasChild := entry.ilean.references.foldl (init := false) fun found ident refInfo =>
            if found then true
            else
              match ident, refInfo.definition? with
              | .const m c, some _ =>
                m == modStr && (stripIleanPrivatePrefix modStr c).startsWith nsPrefix
              | _, _ => false
          if hasChild then some (entry.sourcePath, modStr, symbol, short, 1)
          else none
      match nsHit? with
      | some hit => #[hit]
      | none => #[]

/-- Resolve a `ParsedTarget` against `ileans` without silent ambiguity:
    - `<file.lean>` → `.fileModule`
    - `<decl>` (`.` hierarchy) → `.globalDecl` (type, def, theorem, field, ctor, `where`-helper)
    - `<decl>#<local>[@<line>]` → `.localBinder` strictly inside `<decl>` -/
def resolveSemanticTarget (ileans : Array LoadedModuleIlean) (target : ParsedTarget) :
    IO (Except String ResolvedTarget) := do
  match target.fileHint?, target.symbol?, target.localBinder? with
  | some filePath, none, none =>
    if filePath.endsWith ".lean" then
      if !(← (filePath : System.FilePath).pathExists) then
        return .error s!"File `{filePath}` does not exist."
      return .ok (.fileModule filePath (← resolveFilePathToModuleName filePath))
    else
      return .error s!"Target `{target.raw}` is a directory; specify a `.lean` file or symbol."
  | some filePath, none, some localName =>
    match target.lineHint with
    | .atLine ln =>
      -- Find the innermost `.ilean` declaration covering line `ln` so collision checks, `ORPHAN`
      -- fvars, and `parentConst?` named-arg updates work across the entire enclosing declaration.
      let enclosing? :=
        match ileans.find? (fun (e : LoadedModuleIlean) => e.sourcePath == filePath) with
        | none => none
        | some e =>
          let modStr := e.ilean.module.toString
          let best := e.ilean.decls.foldl (init := (none : Option (String × Nat × Nat))) fun (cur : Option (String × Nat × Nat)) k (dr : Lsp.DeclInfo) =>
            let s := dr.range.start.line + 1
            let ed := dr.range.end.line + 1
            if s ≤ ln && ln ≤ ed then
              match cur with
              | none => some (k, s, ed)
              | some (_, bs, be) => if (ed - s) < (be - bs) then some (k, s, ed) else cur
            else cur
          best.map fun (k, s, ed) =>
            let userFull := stripIleanPrivatePrefix modStr k
            let excluded := e.ilean.decls.foldl (init := (#[] : Array (Nat × Nat))) fun (acc : Array (Nat × Nat)) ck (cdr : Lsp.DeclInfo) =>
              if isChildOfIleanConstName ck modStr userFull then
                let cs := cdr.range.start.line + 1
                let ce := cdr.range.end.line + 1
                if cs == s && ce == ed then acc else acc.push (cs, ce)
              else acc
            (modStr, userFull, s, ed, excluded)
      match enclosing? with
      | some (modStr, userFull, s, ed, excluded) =>
        return .ok (.localBinder filePath modStr.toName s ed localName (.atLine ln) (some (modStr, userFull)) excluded)
      | none =>
        return .ok (.localBinder filePath (← resolveFilePathToModuleName filePath) ln ln localName (.atLine ln))
    | _ =>
      return .error s!"File-scoped local target `{target.raw}` requires `@<line>` (e.g. `{filePath}#{localName}@42`)."
  | fileHint?, some parentSym, some localName =>
    let parentHits := findGlobalCandidatesInIleans ileans fileHint? parentSym
    if hP : parentHits.size = 1 then
      let (src, modStr, parentFull, _, defLine) := parentHits[0]'(by omega)
      let declEntry? := ileans.find? fun e => e.sourcePath == src
      let (sLine, eLine, excludedChildren) ←
        match declEntry? with
        | some e =>
          let letRecEndByStart : Std.HashMap Nat Nat ← do
            let srcText ← IO.FS.readFile src
            let fm := FileMap.ofString srcText
            let pEnv ← loadModuleEnvironmentCached modStr
            let cmds ← parseFileCommandsCached pEnv srcText src
            let entries := cmds.foldl (fun acc cmd => collectLetRecAstEntries fm cmd acc) #[]
            pure (entries.foldl (init := {}) fun m (s, ed, _) =>
              m.insert s (max (m.getD s 0) ed))
          let dr? := e.ilean.decls.get? parentFull <|>
            e.ilean.decls.get? s!"_private.{modStr}.0.{parentFull}"
          match dr? with
          | some dr =>
            let rawStart := dr.range.start.line + 1
            let rawEnd := max (dr.range.end.line + 1) (letRecEndByStart.getD rawStart 0)
            -- Collect nested child declaration ranges (e.g. `where` helpers / `let rec`s) to
            -- exclude when scanning outer locals, without truncating `rawEnd`.
            let excluded := e.ilean.decls.foldl (init := #[]) fun acc k childDr =>
              if isChildOfIleanConstName k modStr parentFull then
                let cStart := childDr.range.start.line + 1
                let cEnd := max (childDr.range.end.line + 1) (letRecEndByStart.getD cStart 0)
                if (cStart, cEnd) != (rawStart, rawEnd) then
                  acc.push (cStart, cEnd)
                else acc
              else acc
            pure (rawStart, rawEnd, excluded)
          | none =>
            -- Fallback when `ilean.decls` omits a declaration (e.g. `@[expose]` in `module` files):
            -- bound the declaration from `defLine` to the line before the next non-child declaration in `e`.
            let nextFromRefs := e.ilean.references.foldl (init := 100000) fun best ident refInfo =>
              match ident, refInfo.definition? with
              | .const m c, some defLoc =>
                if m == modStr && !isChildOfIleanConstName c modStr parentFull then
                  let ln := defLoc.startPosLine + 1
                  if ln > defLine && ln - 1 < best then ln - 1 else best
                else best
              | _, _ => best
            let nextFromDecls := e.ilean.decls.foldl (init := nextFromRefs) fun best k dr =>
              if !isChildOfIleanConstName k modStr parentFull then
                let ln := dr.range.start.line + 1
                if ln > defLine && ln - 1 < best then ln - 1 else best
              else best
            let excluded := e.ilean.decls.foldl (init := #[]) fun acc k childDr =>
              if isChildOfIleanConstName k modStr parentFull then
                let cStart := childDr.range.start.line + 1
                let cEnd := max (childDr.range.end.line + 1) (letRecEndByStart.getD cStart 0)
                if cStart ≥ defLine && cEnd ≤ nextFromDecls && (cStart, cEnd) != (defLine, nextFromDecls) then
                  acc.push (cStart, cEnd)
                else acc
              else acc
            pure (defLine, nextFromDecls, excluded)
        | none => pure (defLine, 100000, #[])
      return .ok (.localBinder src modStr.toName sLine eLine localName target.lineHint (some (modStr, parentFull)) excludedChildren)
    else if parentHits.size > 1 then
      let listing := String.intercalate "\n  " (parentHits.toList.map fun (src, _, full, _, ln) =>
        s!"{full} ({src}:{ln}) -> use `{src}:{full}#{localName}`")
      return .error s!"Ambiguous parent `{parentSym}` for `{target.raw}`; matches:\n  {listing}"
    else
      return .error s!"Could not resolve parent declaration `{parentSym}` for `{target.raw}`."
  | fileHint?, some symbol, none =>
    let globalHits := findGlobalCandidatesInIleans ileans fileHint? symbol
    if h1 : globalHits.size = 1 then
      let (src, modStr, fullConst, shortName, _) := globalHits[0]'(by omega)
      return .ok (.globalDecl src modStr fullConst shortName)
    else if globalHits.size > 1 then
      let listing := String.intercalate "\n  " (globalHits.toList.map fun (src, _, full, _, ln) =>
        s!"{full} ({src}:{ln}) -> use `{src}:{full}`")
      return .error s!"Ambiguous target `{target.raw}`; matches:\n  {listing}"
    else
      let catHits ← findSyntaxCategoryInWorkspace ileans fileHint? symbol
      if hC : catHits.size = 1 then
        let (src, modStr, _) := catHits[0]'(by omega)
        return .ok (.syntaxCategory src modStr symbol)
      else if catHits.size > 1 then
        let listing := String.intercalate "\n  " (catHits.toList.map fun (src, _, ln) =>
          s!"{symbol} ({src}:{ln}) -> use `{src}:{symbol}`")
        return .error s!"Ambiguous syntax category `{target.raw}`; matches:\n  {listing}"
      else
        return .error s!"Could not resolve global target `{target.raw}` (for local parameters/variables, use `<decl>#<local>`)."
  | _, _, _ => return .error s!"Invalid target `{target.raw}`."

/-- Parsed CLI command for `name-tree`. -/
inductive CommandLineCommand where
  | listCmd (target : String) (jsonOutput : Bool)
  | refsCmd (target : String) (jsonOutput : Bool) (excludes : List String) (allowStale : Bool)
  | renameSingleCmd (target : String) (newName : String) (dryRun : Bool)
      (excludes : List String)
  | renameBatchCmd (batchSource : String) (dryRun : Bool)
      (excludes : List String)
  | undoCmd

/-- Parse `list` arguments (`[--json] <target>` or legacy `[--json] <path> <selector>`). -/
def parseListArguments (arguments : List String) : Except String CommandLineCommand :=
  let rec loop (remaining positionals : List String) (jsonFlag : Bool) : Except String CommandLineCommand :=
    match remaining with
    | [] =>
      match positionals with
      | [target] => .ok (.listCmd target jsonFlag)
      | [path, selector] => .ok (.listCmd s!"{path}:{selector}" jsonFlag)
      | [] => .error "Missing target path or symbol."
      | _ => .error "Too many arguments for `list`."
    | "--json" :: rest => loop rest positionals true
    | argument :: rest =>
      if argument.startsWith "-" then .error s!"Unknown flag: `{argument}`"
      else loop rest (positionals ++ [argument]) jsonFlag
  loop arguments [] false

/-- Parse `refs` arguments (`[--json] [--exclude <dir>...] [--allow-stale] <target>`). -/
def parseRefsArguments (arguments : List String) : Except String CommandLineCommand :=
  let rec loop (remaining positionals excludes : List String) (jsonFlag allowStale : Bool) :
      Except String CommandLineCommand :=
    match remaining with
    | [] =>
      match positionals with
      | [target] => .ok (.refsCmd target jsonFlag excludes allowStale)
      | _ => .error "Expected: name-tree refs [--json] [--exclude <dir>...] [--allow-stale] <target>"
    | "--json" :: rest => loop rest positionals excludes true allowStale
    | "--allow-stale" :: rest => loop rest positionals excludes jsonFlag true
    | "--exclude" :: dir :: rest => loop rest positionals (excludes ++ [dir]) jsonFlag allowStale
    | argument :: rest =>
      if argument.startsWith "-" then .error s!"Unknown flag: `{argument}`"
      else loop rest (positionals ++ [argument]) excludes jsonFlag allowStale
  loop arguments [] [] false false

/-- Parse `rename` arguments (`[--dry-run] [--exclude <dir>...] (<target> <new_name> | --batch <file|->)`). -/
def parseRenameArguments (arguments : List String) : Except String CommandLineCommand :=
  let rec loop (remaining positionals excludes : List String) (dryRun : Bool)
      (batch? : Option String) : Except String CommandLineCommand :=
    match remaining with
    | [] =>
      match batch?, positionals with
      | some src, [] => .ok (.renameBatchCmd src dryRun excludes)
      | none, [target, newName] => .ok (.renameSingleCmd target newName dryRun excludes)
      | _, _ => .error "Expected: name-tree rename [--dry-run] [--exclude <dir>...] (<target> <new_name> | --batch <file|->)"
    | "--dry-run" :: rest => loop rest positionals excludes true batch?
    | "--exclude" :: dir :: rest => loop rest positionals (excludes ++ [dir]) dryRun batch?
    | "--batch" :: src :: rest => loop rest positionals excludes dryRun (some src)
    | argument :: rest =>
      if argument.startsWith "-" then .error s!"Unknown flag: `{argument}`"
      else loop rest (positionals ++ [argument]) excludes dryRun batch?
  loop arguments [] [] false none

/-- Parse top-level CLI arguments (`list`, `refs`, `rename`, or legacy `[--json] <target>`). -/
def parseArguments : List String → Except String CommandLineCommand
  | "list" :: rest => parseListArguments rest
  | "refs" :: rest => parseRefsArguments rest
  | "rename" :: rest => parseRenameArguments rest
  | ["undo"] => .ok .undoCmd
  | "undo" :: _ => .error "Expected: name-tree undo"
  | other => parseListArguments other

/-- Ensure `.ilean` freshness unless `allowStale` is set (returns exit code `3` if stale). -/
def checkStaleIleans (workspace : WorkspaceIleans) (allowStale : Bool) : IO (Option UInt32) := do
  if !allowStale && !workspace.staleFiles.isEmpty then
    IO.eprintln "[name-tree] Error: Stale `.ilean` file(s) detected (source modified after last build):"
    for path in workspace.staleFiles do
      IO.eprintln s!"  {path}"
    if allowStale then
      return none
    IO.eprintln "Run `nix develop -c lake build` first."
    return some 3
  return none

/-- Execute `name-tree list [--json] <target>`. -/
def executeListCommand (rawTarget : String) (jsonOutput : Bool) : IO UInt32 := do
  let parsed := parseTarget rawTarget
  let (rootFilePath, selector?) ←
    match parsed.fileHint? with
    | some f => pure (f, parsed.symbol?)
    | none =>
      let asPath : System.FilePath := rawTarget
      if ← asPath.pathExists then pure (rawTarget, none)
      else
        let ws ← loadWorkspaceIleans []
        let sym := parsed.symbol?.getD rawTarget
        let hits := findGlobalCandidatesInIleans ws.modules none sym
        if h : hits.size > 0 then
          pure ((hits[0]'(by omega)).1, some sym)
        else
          match ws.modules.find? fun e => e.ilean.module.toString == sym with
          | some entry => pure (entry.sourcePath, none)
          | none => pure (rawTarget, none)
  let rootPath : System.FilePath := rootFilePath
  if !(← rootPath.pathExists) then
    IO.eprintln s!"[name-tree] Could not resolve `{rawTarget}` as a file, folder, or workspace symbol."
    return 2
  match ← discoverFileSystem rootPath with
  | none => IO.eprintln s!"[name-tree] No `.lean` files found at `{rootFilePath}`"; return 1
  | some entry =>
    let searchPaths ← discoverLeanSearchPaths
    initSearchPath (← findSysroot) searchPaths
    let moduleNames := collectModuleNames entry #[]
    let imports := moduleNames.map fun m => ({ module := m, importAll := true } : Import)
    (← enableInitRef.get)
    let environment ← importModules imports {} (loadExts := true) (level := .private)
    let fullTree ← materializeTree environment (collectInstanceNames environment) entry
    let effectiveSelector? :=
      match selector?, parsed.localBinder? with
      | some sel, some loc => some s!"{sel}.{loc}"
      | some sel, none => some sel
      | none, _ => none
    let trees := match effectiveSelector? with | none => [fullTree] | some sel => selectTreeNodes sel fullTree
    if trees.isEmpty then
      IO.eprintln s!"[name-tree] No items matched `{rawTarget}`"
      return 1
    for tree in trees do
      if jsonOutput then IO.println (renderTreeJson tree)
      else for line in renderTreeLines tree do IO.println line
    return 0

/-- Execute `name-tree refs [--json] <target>`. -/
def executeRefsCommand (rawTarget : String) (jsonOutput : Bool)
    (excludes : List String) (allowStale : Bool) : IO UInt32 := do
  let ws ← loadWorkspaceIleans excludes
  if let some code ← checkStaleIleans ws allowStale then return code
  let emitPlanRefs (kindTag pluralLabel : String) (plans : Array FileRenamePlan) : IO Unit := do
    for plan in plans do
      if jsonOutput then
        let source ← IO.FS.readFile plan.filePath
        let fileMap := FileMap.ofString source
        let normalized := normalizeByteEdits source plan.edits
        for edit in normalized do
          let pos := fileMap.toPosition ⟨edit.startByte⟩
          let text := String.Pos.Raw.extract source ⟨edit.startByte⟩ ⟨edit.endByte⟩
          IO.println s!"\{\"kind\": \"{kindTag}\", \"file\": \"{escapeJsonString plan.filePath}\", \"line\": {pos.line}, \"column\": {pos.column}, \"text\": \"{escapeJsonString text}\"}"
      else
        IO.println s!"{plan.filePath}: {plan.edits.size} {pluralLabel}"
  match ← resolveSemanticTarget ws.modules (parseTarget rawTarget) with
  | .error msg => IO.eprintln s!"[name-tree] Error: {msg}"; return 1
  | .ok (.fileModule _ modName) =>
    let plans ← collectModuleImportPlans ws.modules modName.toString modName.toString
    emitPlanRefs "import" "import(s)" plans
    return 0
  | .ok (.syntaxCategory _ _ oldCat) =>
    let plans ← collectSyntaxCategoryRenamePlans ws.modules oldCat oldCat
    emitPlanRefs "syntax_cat" "syntax-category site(s)" plans
    return 0
  | .ok (.globalDecl _ modStr fullConst _) =>
    let sites ← collectGlobalReferenceSites ws.modules modStr fullConst
    for site in sites do
      let tag := if site.isDefinition then "def" else "use"
      if jsonOutput then
        IO.println s!"\{\"kind\": \"{tag}\", \"file\": \"{escapeJsonString site.filePath}\", \"line\": {site.line}, \"column\": {site.column}, \"text\": \"{escapeJsonString site.text}\"}"
      else
        IO.println s!"[{tag}] {site.filePath}:{site.line}:{site.column}: `{site.text}`"
    return 0
  | .ok (.localBinder filePath modName sLine eLine oldLocal lineFilter _ excludedChildren) =>
    match ← collectLocalReferenceSites filePath modName sLine eLine oldLocal lineFilter excludedChildren with
    | .error msg => IO.eprintln s!"[name-tree] Error: {msg}"; return 1
    | .ok sites =>
      for site in sites do
        let tag := if site.isDefinition then "def" else "use"
        if jsonOutput then
          IO.println s!"\{\"kind\": \"{tag}\", \"file\": \"{escapeJsonString site.filePath}\", \"line\": {site.line}, \"column\": {site.column}, \"text\": \"{escapeJsonString site.text}\"}"
        else
          IO.println s!"[{tag}] {site.filePath}:{site.line}:{site.column}: `{site.text}`"
      return 0

/-- Collect rename plans + optional file rename `(oldPath, newPath)` for a pre-resolved target. -/
def planResolvedRename (ws : WorkspaceIleans) (resolved : ResolvedTarget) (newName : String)
    (vacatedGlobals : Std.HashSet String)
    (vacatedLocalsByFile : Std.HashMap String (Array (Nat × Nat × Array (Nat × Nat) × String × String × LocalLineFilter)))
    (vacatedFiles : Std.HashSet String)
    (batchGlobalRenames : Std.HashMap (Bool × String × String) String := {}) :
    IO (Except String (Array FileRenamePlan × Option (String × String))) := do
  match resolved with
  | .syntaxCategory _ _ oldCat =>
    if newName == oldCat then
      return .ok (#[], none)
    let existingCats ← findSyntaxCategoryInWorkspace ws.modules none newName
    if !existingCats.isEmpty && !vacatedGlobals.contains s!"syntax_cat:{newName}" then
      return .error s!"Collision: syntax category `{newName}` already exists."
    let plans ← collectSyntaxCategoryRenamePlans ws.modules oldCat newName
    if plans.isEmpty then
      return .error s!"No syntax category references found for `{oldCat}`."
    return .ok (plans, none)
  | .globalDecl _ modStr fullConst oldShort =>
    if newName == oldShort then
      return .ok (#[], none)
    let plans ← collectGlobalRenamePlans ws.modules modStr fullConst oldShort newName batchGlobalRenames
    if plans.isEmpty then
      return .error s!"No `.ilean` references found for `{fullConst}`."
    return .ok (plans, none)
  | .localBinder filePath modName sLine eLine oldLocal lineFilter parentConst? excludedChildren =>
    let fileVacatedLocals := vacatedLocalsByFile.getD filePath #[]
    let entryOpt := ws.modules.find? fun e => e.sourcePath == filePath
    let constUsageRanges ←
      match entryOpt with
      | some entry =>
        let source ← IO.FS.readFile filePath
        pure (collectConstUsageRanges entry.ilean (FileMap.ofString source) none)
      | none => pure {}
    let declLineRanges : Array (Nat × Nat) :=
      match parentConst?, entryOpt with
      | none, some entry =>
        entry.ilean.decls.foldl (init := #[]) fun acc _ dr =>
          acc.push (dr.range.start.line + 1, dr.range.end.line + 1)
      | _, _ => #[]
    match ← collectLocalRenamePlan filePath modName sLine eLine oldLocal newName lineFilter fileVacatedLocals excludedChildren constUsageRanges declLineRanges with
    | .error msg => return .error msg
    | .ok (plan, isSigParam) =>
      let callerPlans ←
        match parentConst? with
        | some (pMod, pConst) =>
          if isSigParam then
            let mut namedArgs ← collectNamedArgCallPlans ws.modules pMod pConst oldLocal newName
            let pEnv ← loadModuleEnvironmentCached pMod
            let resolvedPName :=
              if (pEnv.find? pConst.toName).isSome then pConst.toName
              else s!"_private.{pMod}.0.{pConst}".toName
            let derivedConsts : Array String :=
              match pEnv.find? resolvedPName with
              | some (.inductInfo ind) =>
                let ctorNames := ind.ctors.toArray.map Name.toString
                let fieldNames :=
                  match getStructureInfo? pEnv resolvedPName with
                  | some sinfo => sinfo.fieldNames.map fun fn => s!"{pConst}.{fn}"
                  | none => #[]
                ctorNames ++ fieldNames
              | _ => #[]
            for derivedConst in derivedConsts do
              let moreArgs ← collectNamedArgCallPlans ws.modules pMod derivedConst oldLocal newName
              namedArgs := namedArgs ++ moreArgs
            let attrSpecs ← collectAttributeSpecializePlans ws.modules pMod pConst oldLocal newName
            pure (namedArgs ++ attrSpecs)
          else pure #[]
        | none =>
          -- Section `variable (vx : T)`: find every declaration in this file that uses `vx`
          -- (either via a usage edit in `plan` or via a `forallE` binder named `oldLocal` in `pEnv`)
          -- and update `(oldLocal := ...)` named arguments at callers of those declarations.
          match entryOpt with
          | none => pure #[]
          | some entry =>
            let source ← IO.FS.readFile filePath
            let fileMap := FileMap.ofString source
            let editLines := plan.edits.map fun e => (fileMap.toPosition ⟨e.startByte⟩).line
            let pMod := modName.toString
            let pEnv ← loadModuleEnvironmentCached pMod
            let sectionEndLine ← findEnclosingSectionEndLine pEnv source filePath sLine
            let allLocalGroups : Array LocalFVarGroup :=
              match (← localFVarFileCache.get)[filePath]? with
              | some cachedOutput => parseLocalFVarOutput cachedOutput 0 1000000000 #[]
              | none => #[]
            let rec exprHasBinderNamed (targetName : Name) : Expr → Bool
              | .forallE bName _ body _ => bName == targetName || exprHasBinderNamed targetName body
              | _ => false
            let affectedConsts : Array String :=
              entry.ilean.decls.foldl (init := #[]) fun acc k dr =>
                let dStart := dr.range.start.line + 1
                let dEnd := dr.range.end.line + 1
                if dStart ≥ sLine && dStart ≤ sectionEndLine then
                  let userConst := stripIleanPrivatePrefix pMod k
                  let hasEditInDecl := editLines.any fun ln => dStart ≤ ln && ln ≤ dEnd
                  let shadowsLocally :=
                    allLocalGroups.any fun g =>
                      g.name == oldLocal && dStart ≤ g.defLine && g.defLine ≤ dEnd
                  let hasForallBinder :=
                    !shadowsLocally &&
                    (match pEnv.find? k.toName with
                     | some cinfo => exprHasBinderNamed oldLocal.toName cinfo.type
                     | none => false)
                  if hasEditInDecl || hasForallBinder then
                    acc.push userConst
                  else acc
                else acc
            let mut sectionCallPlans : Array FileRenamePlan := #[]
            for affectedConst in affectedConsts do
              let moreArgs ← collectNamedArgCallPlans ws.modules pMod affectedConst oldLocal newName
              sectionCallPlans := sectionCallPlans ++ moreArgs
            pure sectionCallPlans
      let combined := if plan.edits.isEmpty then callerPlans else #[plan] ++ callerPlans
      return .ok (combined, none)
  | .fileModule oldFilePath oldModName =>
    let newModName := String.intercalate "." ((oldModName.components.map Name.toString).dropLast ++ [newName])
    let newFilePath := String.intercalate "/" ((oldFilePath.splitOn "/").dropLast ++ [newName ++ ".lean"])
    if newFilePath == oldFilePath then
      return .ok (#[], none)
    if !vacatedFiles.contains newFilePath &&
        (← (newFilePath : System.FilePath).pathExists) then
      return .error s!"Collision: target file `{newFilePath}` already exists."
    let plans ← collectModuleImportPlans ws.modules oldModName.toString newModName
    return .ok (plans, some (oldFilePath, newFilePath))

/-- Split `line` on top-level `,` separators (ignoring commas inside `{...}` brace groups),
    returning `.error` on unbalanced braces. -/
private def splitTopLevelBatchEntries (line : String) : Except String (List String) := do
  let mut entries : Array String := #[]
  let mut current : String := ""
  let mut depth : Nat := 0
  for ch in line.toList do
    if ch == '{' then
      depth := depth + 1
      current := current.push ch
    else if ch == '}' then
      if depth == 0 then
        throw s!"Unbalanced `}` in batch line: `{line}`"
      depth := depth - 1
      current := current.push ch
    else if ch == ',' && depth == 0 then
      entries := entries.push current
      current := ""
    else
      current := current.push ch
  if depth != 0 then
    throw s!"Unbalanced `\{` in batch line: `{line}`"
  entries := entries.push current
  return entries.toList

/-- Expand a single batch entry, supporting both `<target> <new_name>` and brace shorthand
    `<prefix>{a, b, c} {a', b', c'}` (for both `.` globals and `#` locals). -/
private def expandBatchEntry (entry : String) : Except String (Array (String × String)) := do
  if !entry.contains '{' && !entry.contains '}' then
    let parts := ((entry.splitOn " ").flatMap fun s => s.splitOn "\t").filter (!·.isEmpty)
    match parts with
    | [target, newName] => return #[(target, newName)]
    | _ => throw s!"Invalid batch entry (expected `<target> <new_name>`): `{entry}`"
  else
    match entry.splitOn "{" with
    | [prefixPart, firstRest, secondRest] =>
      match firstRest.splitOn "}", secondRest.splitOn "}" with
      | [oldCsv, middle], [newCsv, trailing] =>
        if !middle.trimAscii.toString.isEmpty || !trailing.trimAscii.toString.isEmpty then
          throw s!"Invalid brace-shorthand batch entry: `{entry}`"
        let olds := (oldCsv.splitOn ",").map (fun s => s.trimAscii.toString)
        let news := (newCsv.splitOn ",").map (fun s => s.trimAscii.toString)
        if olds.isEmpty || olds.any (·.isEmpty) || news.any (·.isEmpty) then
          throw s!"Empty item in brace-shorthand batch entry: `{entry}`"
        if olds.length != news.length then
          throw s!"Mismatched item counts ({olds.length} vs {news.length}) in brace-shorthand batch entry: `{entry}`"
        let pref := prefixPart.trimAscii.toString
        return (olds.zip news).toArray.map fun (oldItem, newItem) => (pref ++ oldItem, newItem)
      | _, _ => throw s!"Invalid brace-shorthand batch entry: `{entry}`"
    | _ => throw s!"Invalid brace-shorthand batch entry (expected `<prefix>\{a, b} \{a', b'}`): `{entry}`"

/-- Parse space-separated `<target> <new_name>` or `<prefix>{a, b} {a', b'}` batch entries
    delimited by top-level `,` or newline (ignoring blank entries and `#` comment lines). -/
def parseBatchRenameLines (text : String) : Except String (Array (String × String)) :=
  (text.splitOn "\n").foldl (init := .ok #[]) fun acc rawLine => do
    let lineTrimmed := rawLine.trimAscii.toString
    if lineTrimmed.isEmpty || lineTrimmed.startsWith "#" then
      acc
    else
      let rawEntries ← splitTopLevelBatchEntries lineTrimmed
      rawEntries.foldl (init := acc) fun innerAcc rawEntry => do
        let pairs ← innerAcc
        let entry := rawEntry.trimAscii.toString
        if entry.isEmpty then return pairs
        let expanded ← expandBatchEntry entry
        return pairs ++ expanded

/-- Directory storing the transactional pre-rename snapshot (`.lean` + `.ilean`) for `name-tree undo`. -/
def undoSnapshotDir : String := ".lake/name-tree-undo"

/-- Save pre-rename copies of every touched `.lean` file and its `.ilean` (if present) so
    `name-tree undo` can restore both even after a failed `lake build` deletes `.ilean` files. -/
def saveUndoSnapshot (ws : WorkspaceIleans) (plans : Array FileRenamePlan)
    (fileRenames : Array (String × String)) : IO Unit := do
  let dirPath : System.FilePath := undoSnapshotDir
  if ← dirPath.pathExists then
    IO.FS.removeDirAll dirPath
  IO.FS.createDirAll dirPath
  let merged := mergeFileRenamePlans plans
  let mut touchedFiles : Std.HashSet String := {}
  for p in merged do touchedFiles := touchedFiles.insert p.filePath
  for (oldP, _) in fileRenames do touchedFiles := touchedFiles.insert oldP
  let mut manifestLines : Array String := #[]
  let mut counter : Nat := 0
  for srcPath in touchedFiles.toList do
    if ← (srcPath : System.FilePath).pathExists then
      let backupName := s!"file_{counter}.bak"
      let content ← IO.FS.readBinFile srcPath
      IO.FS.writeBinFile s!"{undoSnapshotDir}/{backupName}" content
      manifestLines := manifestLines.push s!"FILE\t{srcPath}\t{backupName}"
      counter := counter + 1
      if let some entry := ws.modules.find? (fun e => e.sourcePath == srcPath) then
        if ← (entry.ileanPath : System.FilePath).pathExists then
          let ileanBackup := s!"ilean_{counter}.bak"
          let ileanBytes ← IO.FS.readBinFile entry.ileanPath
          IO.FS.writeBinFile s!"{undoSnapshotDir}/{ileanBackup}" ileanBytes
          manifestLines := manifestLines.push s!"FILE\t{entry.ileanPath}\t{ileanBackup}"
          counter := counter + 1
  for (oldP, newP) in fileRenames do
    manifestLines := manifestLines.push s!"MOVE\t{oldP}\t{newP}"
  IO.FS.writeFile s!"{undoSnapshotDir}/manifest.tsv" (String.intercalate "\n" manifestLines.toList)

/-- Execute `name-tree undo`, restoring all `.lean` and `.ilean` files from the last rename snapshot. -/
def executeUndoCommand : IO UInt32 := do
  let manifestPath := s!"{undoSnapshotDir}/manifest.tsv"
  if !(← (manifestPath : System.FilePath).pathExists) then
    IO.eprintln "[name-tree] Error: No undo snapshot found in `.lake/name-tree-undo/`."
    return 1
  let text ← IO.FS.readFile manifestPath
  let mut moves : Array (String × String) := #[]
  let mut files : Array (String × String) := #[]
  for rawLine in text.splitOn "\n" do
    match rawLine.splitOn "\t" with
    | ["MOVE", oldP, newP] => if oldP != newP then moves := moves.push (oldP, newP)
    | ["FILE", origPath, backupName] => files := files.push (origPath, backupName)
    | _ => pure ()
  -- Replay all MOVE entries first via two-phase temp renames (handles cyclic moves and prevents
  -- MOVE from overwriting restored FILE contents when a file was both edited and renamed).
  let mut stagedMoves : Array (String × String) := #[]
  for (oldP, newP) in moves do
    if ← (newP : System.FilePath).pathExists then
      let tmpP := newP ++ ".name-tree-undo-tmp"
      IO.FS.rename newP tmpP
      stagedMoves := stagedMoves.push (tmpP, oldP)
  for (tmpP, oldP) in stagedMoves do
    IO.FS.rename tmpP oldP
  let mut restored : Nat := 0
  for (origPath, backupName) in files do
    let backupPath := s!"{undoSnapshotDir}/{backupName}"
    if ← (backupPath : System.FilePath).pathExists then
      if let some parent := (origPath : System.FilePath).parent then
        IO.FS.createDirAll parent
      let bytes ← IO.FS.readBinFile backupPath
      IO.FS.writeBinFile origPath bytes
      restored := restored + 1
  IO.FS.removeDirAll undoSnapshotDir
  IO.println s!"[name-tree] Restored {restored} file(s) from undo snapshot."
  return 0

/-- Execute `name-tree rename` for one or more `(target, newName)` pairs in a single atomic pass,
    checking intra-batch and cross-module workspace collisions before planning or writing edits. -/
def executeRenamePairs (pairs : Array (String × String)) (dryRun : Bool)
    (excludes : List String) : IO UInt32 := do
  let ws ← loadWorkspaceIleans excludes
  if let some code ← checkStaleIleans ws false then return code
  let mut resolvedPairs : Array (ResolvedTarget × String) := #[]
  let mut vacatedGlobals : Std.HashSet String := {}
  let mut vacatedLocalsByFile : Std.HashMap String (Array (Nat × Nat × Array (Nat × Nat) × String × String × LocalLineFilter)) := {}
  let mut vacatedFiles : Std.HashSet String := {}
  let mut claimedGlobals : Std.HashMap String String := {}
  let mut claimedLocals : Std.HashMap String (String × String × LocalLineFilter) := {}
  let mut claimedFiles : Std.HashMap String String := {}
  let mut batchGlobals : Array (Bool × String × String × String) := #[]
  let mut seenSourceFiles : Std.HashSet String := {}
  let mut seenSourceGlobals : Std.HashSet String := {}
  let mut seenSourceSyntaxCats : Std.HashSet String := {}
  let mut seenSourceLocals : Std.HashSet String := {}
  let initEnv ← loadModuleEnvironmentCached "Init"
  for (rawTarget, newName) in pairs do
    if !isValidLeanIdentifier initEnv newName then
      IO.eprintln s!"[name-tree] Error: Invalid Lean identifier `{newName}`."
      return 1
    match ← resolveSemanticTarget ws.modules (parseTarget rawTarget) with
    | .error msg => IO.eprintln s!"[name-tree] Error: {msg}"; return 1
    | .ok resolved =>
      match resolved with
      | .syntaxCategory _ _ oldCat =>
        if seenSourceSyntaxCats.contains oldCat then
          IO.eprintln s!"[name-tree] Error: Batch collision: duplicate rename of syntax category `{oldCat}`."
          return 1
        seenSourceSyntaxCats := seenSourceSyntaxCats.insert oldCat
        if let some prevTarget := claimedGlobals[s!"syntax_cat:{newName}"]? then
          IO.eprintln s!"[name-tree] Error: Batch collision: both `{prevTarget}` and `{rawTarget}` rename to syntax category `{newName}`."
          return 1
        claimedGlobals := claimedGlobals.insert s!"syntax_cat:{newName}" rawTarget
        if newName != oldCat then
          vacatedGlobals := vacatedGlobals.insert s!"syntax_cat:{oldCat}"
      | .globalDecl _ modStr fullConst oldShort =>
        let sourceKey := s!"{modStr}:{fullConst}"
        if seenSourceGlobals.contains sourceKey then
          IO.eprintln s!"[name-tree] Error: Batch collision: duplicate rename of `{fullConst}`."
          return 1
        seenSourceGlobals := seenSourceGlobals.insert sourceKey
        if newName != oldShort then
          let isPriv := isPrivateTargetInIleans ws.modules modStr fullConst
          batchGlobals := batchGlobals.push (isPriv, modStr, fullConst, newName)
      | .localBinder filePath _ sLine eLine oldLocal lineFilter _ excludedChildren =>
        let scopeKey := s!"{filePath}:{sLine}:{eLine}"
        let lineFilterKey :=
          match lineFilter with
          | .unique => "unique"
          | .atLine ln => s!"atLine:{ln}"
          | .all => "all"
        let sourceLocalKey := s!"{scopeKey}:{oldLocal}:{lineFilterKey}"
        if seenSourceLocals.contains sourceLocalKey then
          IO.eprintln s!"[name-tree] Error: Batch collision: duplicate rename of local `{oldLocal}`."
          return 1
        seenSourceLocals := seenSourceLocals.insert sourceLocalKey
        let claimKey := s!"{scopeKey}:{newName}"
        if let some (prevTarget, prevOldLocal, prevLineFilter) := claimedLocals[claimKey]? then
          let sameShadowedGroup :=
            prevOldLocal == oldLocal &&
            (match prevLineFilter, lineFilter with
             | .atLine l1, .atLine l2 => l1 != l2
             | _, _ => false)
          if !sameShadowedGroup then
            IO.eprintln s!"[name-tree] Error: Batch collision: both `{prevTarget}` and `{rawTarget}` rename to local `{newName}`."
            return 1
        claimedLocals := claimedLocals.insert claimKey (rawTarget, oldLocal, lineFilter)
        if newName != oldLocal then
          let existing := vacatedLocalsByFile.getD filePath #[]
          vacatedLocalsByFile := vacatedLocalsByFile.insert filePath (existing.push (sLine, eLine, excludedChildren, oldLocal, newName, lineFilter))
      | .fileModule oldFilePath _ =>
        if seenSourceFiles.contains oldFilePath then
          IO.eprintln s!"[name-tree] Error: Batch collision: duplicate rename of source file `{oldFilePath}`."
          return 1
        seenSourceFiles := seenSourceFiles.insert oldFilePath
        let newFilePath := String.intercalate "/" ((oldFilePath.splitOn "/").dropLast ++ [newName ++ ".lean"])
        if let some prevTarget := claimedFiles[newFilePath]? then
          IO.eprintln s!"[name-tree] Error: Batch collision: both `{prevTarget}` and `{rawTarget}` rename to file `{newFilePath}`."
          return 1
        claimedFiles := claimedFiles.insert newFilePath rawTarget
        if newFilePath != oldFilePath then
          vacatedFiles := vacatedFiles.insert oldFilePath
      resolvedPairs := resolvedPairs.push (resolved, newName)
  if let some errMsg := findBatchGlobalCollisions? ws.modules batchGlobals then
    IO.eprintln s!"[name-tree] Error: {errMsg}"
    return 1
  let batchGlobalRenames : Std.HashMap (Bool × String × String) String :=
    batchGlobals.foldl (init := {}) fun acc (isPriv, modStr, fullConst, newName) =>
      acc.insert (isPriv, if isPriv then modStr else "", fullConst) newName
  let mut allPlans : Array FileRenamePlan := #[]
  let mut fileRenames : Array (String × String) := #[]
  for (resolved, newName) in resolvedPairs do
    match ← planResolvedRename ws resolved newName vacatedGlobals vacatedLocalsByFile vacatedFiles batchGlobalRenames with
    | .error msg => IO.eprintln s!"[name-tree] Error: {msg}"; return 1
    | .ok (plans, fileMove?) =>
      allPlans := allPlans ++ plans
      if let some mv := fileMove? then fileRenames := fileRenames.push mv
  match ← validateNoOverlappingEdits allPlans with
  | .error msg => IO.eprintln s!"[name-tree] Error: {msg}"; return 1
  | .ok () => pure ()
  if dryRun then
    let report ← printRenamePreview allPlans
    for (oldP, newP) in fileRenames do
      IO.println s!"[dry-run] Would rename file `{oldP}` -> `{newP}`"
    IO.println s!"[dry-run] Would update {report.editsApplied} site(s) across {report.filesTouched} file(s)."
    return 0
  else
    if !allPlans.isEmpty || !fileRenames.isEmpty then
      saveUndoSnapshot ws allPlans fileRenames
    match ← applyRenamePlans allPlans with
    | .error msg => IO.eprintln s!"[name-tree] Error: {msg}"; return 1
    | .ok report =>
      -- Two-phase temp rename prevents cyclic/chained batch moves (`A->B, B->A`) from clobbering files.
      let mut stagedRenames : Array (String × String × String) := #[]
      for (oldP, newP) in fileRenames do
        if oldP != newP then
          let tmpP := oldP ++ ".name-tree-tmp"
          IO.FS.rename oldP tmpP
          stagedRenames := stagedRenames.push (oldP, tmpP, newP)
      for (oldP, tmpP, newP) in stagedRenames do
        IO.FS.rename tmpP newP
        IO.println s!"[name-tree] Renamed file `{oldP}` -> `{newP}`"
      IO.println s!"[name-tree] Applied {report.editsApplied} edit(s) across {report.filesTouched} file(s)."
      return 0

end NameTree

open NameTree in
unsafe def main (arguments : List String) : IO UInt32 := do
  enableInitRef.set Lean.enableInitializersExecution
  match parseArguments arguments with
  | .error message =>
    IO.eprintln s!"[name-tree] Error: {message}"
    IO.eprintln "Usage:"
    IO.eprintln "  name-tree list [--json] <target>"
    IO.eprintln "  name-tree refs [--json] [--exclude <dir>...] [--allow-stale] <target>"
    IO.eprintln "  name-tree rename [--dry-run] [--exclude <dir>...] <target> <new_name>"
    IO.eprintln "  name-tree rename [--dry-run] [--exclude <dir>...] --batch <file|->"
    IO.eprintln "  name-tree undo"
    return 2
  | .ok .undoCmd => executeUndoCommand
  | .ok (.listCmd target jsonOutput) => executeListCommand target jsonOutput
  | .ok (.refsCmd target jsonOutput excludes allowStale) =>
    executeRefsCommand target jsonOutput excludes allowStale
  | .ok (.renameSingleCmd target newName dryRun excludes) =>
    executeRenamePairs #[(target, newName)] dryRun excludes
  | .ok (.renameBatchCmd batchSource dryRun excludes) =>
    let rawText ←
      if batchSource == "-" then (← IO.getStdin).readToEnd
      else IO.FS.readFile batchSource
    match parseBatchRenameLines rawText with
    | .error msg => IO.eprintln s!"[name-tree] Error: {msg}"; return 2
    | .ok pairs => executeRenamePairs pairs dryRun excludes
