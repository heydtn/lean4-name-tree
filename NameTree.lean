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

/-- Return `true` iff `character` can appear inside a Lean identifier token (excluding Unicode
    delimiters/operators like `⟨`, `⟩`, `→`, `≤`, `∈`). -/
def isIdentifierCharacter (character : Char) : Bool :=
  let code := character.val
  character.isAlphanum || character == '_' || character == '\'' || character == '?' ||
    character == '!' ||
    (0x0370 ≤ code && code ≤ 0x03FF) || -- Greek letters (α, β, σ, τ, ...)
    (0x2070 ≤ code && code ≤ 0x209F) || -- Superscripts & subscripts (₀, ₁, ₂, ...)
    (0x00B2 ≤ code && code ≤ 0x00B9)    -- ², ³, ¹

/-- Return `true` iff `character` can appear inside a dotted Lean identifier (`Foo.bar`). -/
def isDottedIdentifierCharacter (character : Char) : Bool :=
  isIdentifierCharacter character || character == '.'

/-- Strip `--` line comments, nested `/- ... -/` block comments, and `"..."` string literals
    from `text` (preserving newlines). -/
def stripLeanCommentsAndStrings (text : String) : String :=
  let rec scan (remaining : List Char) (blockDepth : Nat) (inLineComment inString prevWasIdent : Bool)
      (accumulator : List Char) : String :=
    if inLineComment then
      match remaining with
      | [] => String.ofList accumulator.reverse
      | '\n' :: rest => scan rest 0 false false false ('\n' :: accumulator)
      | _ :: rest => scan rest 0 true false false accumulator
    else if blockDepth > 0 then
      match remaining with
      | [] => String.ofList accumulator.reverse
      | '/' :: '-' :: tail => scan tail (blockDepth + 1) false false false accumulator
      | '-' :: '/' :: tail => scan tail (blockDepth - 1) false false false (' ' :: accumulator)
      | '\n' :: rest => scan rest blockDepth false false false ('\n' :: accumulator)
      | _ :: rest => scan rest blockDepth false false false accumulator
    else if inString then
      match remaining with
      | [] => String.ofList accumulator.reverse
      | '\\' :: _ :: tail => scan tail 0 false true false accumulator
      | '"' :: rest => scan rest 0 false false false (' ' :: accumulator)
      | '\n' :: rest => scan rest 0 false true false ('\n' :: accumulator)
      | _ :: rest => scan rest 0 false true false accumulator
    else
      match remaining with
      | [] => String.ofList accumulator.reverse
      | '-' :: '-' :: tail => scan tail 0 true false false (' ' :: accumulator)
      | '/' :: '-' :: tail => scan tail 1 false false false (' ' :: accumulator)
      | '\'' :: '\\' :: c :: '\'' :: tail =>
        if !prevWasIdent then scan tail 0 false false false (' ' :: accumulator)
        else scan ('\\' :: c :: '\'' :: tail) 0 false false true ('\'' :: accumulator)
      | '\'' :: c :: '\'' :: tail =>
        if !prevWasIdent then scan tail 0 false false false (' ' :: accumulator)
        else scan (c :: '\'' :: tail) 0 false false true ('\'' :: accumulator)
      | '"' :: rest => scan rest 0 false true false (' ' :: accumulator)
      | character :: rest => scan rest 0 false false (isIdentifierCharacter character) (character :: accumulator)
  termination_by remaining.length
  scan text.toList 0 false false false []

/-- Extract all identifier tokens appearing in `text` into a `Std.HashSet String`. -/
def extractIdentifierTokens (text : String) : Std.HashSet String :=
  let rec scan (remaining : List Char) (current : List Char) (tokens : Std.HashSet String) :
      Std.HashSet String :=
    match remaining with
    | [] =>
      if current.isEmpty then tokens else tokens.insert (String.ofList current.reverse)
    | character :: rest =>
      if isIdentifierCharacter character then
        scan rest (character :: current) tokens
      else
        let updated := if current.isEmpty then tokens else tokens.insert (String.ofList current.reverse)
        scan rest [] updated
  scan text.toList [] {}

/-- Extract all identifier tokens appearing in `text` that are NOT immediately preceded by `.`
    (excluding field projections like `row.first` and dot-notation constructors like `.w32`). -/
def extractNonProjectionIdentifierTokens (text : String) : Std.HashSet String :=
  let rec scan (remaining : List Char) (current : List Char) (startedAfterDot : Bool)
      (previousWasDot : Bool) (tokens : Std.HashSet String) : Std.HashSet String :=
    match remaining with
    | [] =>
      if current.isEmpty || startedAfterDot then tokens
      else tokens.insert (String.ofList current.reverse)
    | character :: rest =>
      if isIdentifierCharacter character then
        let nextStartedAfterDot := if current.isEmpty then previousWasDot else startedAfterDot
        scan rest (character :: current) nextStartedAfterDot false tokens
      else
        let updated :=
          if current.isEmpty || startedAfterDot then tokens
          else tokens.insert (String.ofList current.reverse)
        scan rest [] false (character == '.') updated
  scan text.toList [] false false {}

/-- Extract all dotted identifier tokens (`Foo.bar` and `bar`) appearing in `text`. -/
def extractDottedIdentifierTokens (text : String) : Std.HashSet String :=
  let rec scan (remaining : List Char) (current : List Char) (tokens : Std.HashSet String) :
      Std.HashSet String :=
    match remaining with
    | [] =>
      if current.isEmpty then tokens else tokens.insert (String.ofList current.reverse)
    | character :: rest =>
      if isDottedIdentifierCharacter character then
        scan rest (character :: current) tokens
      else
        let updated := if current.isEmpty then tokens else tokens.insert (String.ofList current.reverse)
        scan rest [] updated
  scan text.toList [] {}

/-- Extract the declaration header prefix from stripped code (stopping before `:=`, `where`, or top-level `|`). -/
def extractDeclarationHeader (cleanCode : String) : String :=
  let rec scan (remaining : List Char) (parenDepth braceDepth bracketDepth : Nat)
      (previousWasIdentifier : Bool) (accumulator : List Char) : String :=
    if parenDepth == 0 && braceDepth == 0 && bracketDepth == 0 then
      match remaining with
      | [] => String.ofList accumulator.reverse
      | ':' :: '=' :: _ => String.ofList accumulator.reverse
      | '|' :: '|' :: tail => scan tail parenDepth braceDepth bracketDepth false ('|' :: '|' :: accumulator)
      | '|' :: _ => String.ofList accumulator.reverse
      | 'w' :: 'h' :: 'e' :: 'r' :: 'e' :: [] =>
        if !previousWasIdentifier then String.ofList accumulator.reverse
        else scan ['h', 'e', 'r', 'e'] parenDepth braceDepth bracketDepth true ('w' :: accumulator)
      | 'w' :: 'h' :: 'e' :: 'r' :: 'e' :: nextChar :: tail =>
        if !previousWasIdentifier && !isIdentifierCharacter nextChar then String.ofList accumulator.reverse
        else scan ('h' :: 'e' :: 'r' :: 'e' :: nextChar :: tail) parenDepth braceDepth bracketDepth true ('w' :: accumulator)
      | '(' :: tail => scan tail (parenDepth + 1) braceDepth bracketDepth false ('(' :: accumulator)
      | '{' :: tail => scan tail parenDepth (braceDepth + 1) bracketDepth false ('{' :: accumulator)
      | '[' :: tail => scan tail parenDepth braceDepth (bracketDepth + 1) false ('[' :: accumulator)
      | ch :: tail => scan tail parenDepth braceDepth bracketDepth (isIdentifierCharacter ch) (ch :: accumulator)
    else
      match remaining with
      | [] => String.ofList accumulator.reverse
      | '(' :: rest => scan rest (parenDepth + 1) braceDepth bracketDepth false ('(' :: accumulator)
      | ')' :: rest => scan rest (parenDepth - 1) braceDepth bracketDepth false (')' :: accumulator)
      | '{' :: rest => scan rest parenDepth (braceDepth + 1) bracketDepth false ('{' :: accumulator)
      | '}' :: rest => scan rest parenDepth (braceDepth - 1) bracketDepth false ('}' :: accumulator)
      | '[' :: rest => scan rest parenDepth braceDepth (bracketDepth + 1) false ('[' :: accumulator)
      | ']' :: rest => scan rest parenDepth braceDepth (bracketDepth - 1) false (']' :: accumulator)
      | character :: rest => scan rest parenDepth braceDepth bracketDepth (isIdentifierCharacter character) (character :: accumulator)
  termination_by remaining.length
  scan cleanCode.toList 0 0 0 false []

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

/-- Tokenize non-comment Lean code into whitespace/punctuation-delimited tokens, preserving `\n`
    as a statement-boundary token so tactic binder scanners (`intro`, `rintro`, `rcases`) stop at line ends. -/
def tokenizeSimpleCode (cleanCode : String) : List String :=
  let rec scan (remaining : List Char) (current : List Char) (accumulator : List String) : List String :=
    match remaining with
    | [] =>
      let final := if current.isEmpty then accumulator else String.ofList current.reverse :: accumulator
      final.reverse
    | character :: rest =>
      if isIdentifierCharacter character then
        scan rest (character :: current) accumulator
      else if character == '\n' then
        let updated := if current.isEmpty then accumulator else String.ofList current.reverse :: accumulator
        scan rest [] ("\n" :: updated)
      else if character.isWhitespace then
        let updated := if current.isEmpty then accumulator else String.ofList current.reverse :: accumulator
        scan rest [] updated
      else
        let updated := if current.isEmpty then accumulator else String.ofList current.reverse :: accumulator
        scan rest [] (String.singleton character :: updated)
  scan cleanCode.toList [] []

/-- Return `true` iff `token` is a plausible user binder identifier (not a Lean keyword or punctuation). -/
def isPlausibleLocalBinderToken (token : String) : Bool :=
  match token.toList with
  | [] => false
  | first :: _ =>
    (first.isAlpha || first == '_') && token != "_" &&
    token != "by" && token != "in" && token != "do" && token != "fun" &&
    token != "let" && token != "have" && token != "mut" && token != "rec" &&
    token != "if" && token != "then" && token != "else" && token != "match" &&
    token != "with" && token != "where" && token != "return" && token != "for" &&
    token != "true" && token != "false" && token != "sorry" && token != "rfl" &&
    token != "mk" && token != "nil" && token != "cons" && token != "none" &&
    token != "some" && token != "zero" && token != "succ" && token != "inl" &&
    token != "inr" && token != "isTrue" && token != "isFalse" &&
    token != "and" && token != "or" && token != "not" &&
    token != "rfl" && token != "by_cases" && token != "cases" && token != "induction" &&
    token != "intro" && token != "rintro" && token != "rcases" && token != "obtain" &&
    token != "rw" && token != "simp" && token != "exact" && token != "apply" &&
    token != "omega" && token != "unfold" && token != "show" && token != "dsimp" &&
    token != "split" && token != "subst" && token != "constructor" && token != "refine" &&
    token != "trivial" && token != "decide" && token != "bv_decide" && token != "change" &&
    token != "conv" && token != "at" && token != "only"

/-- Return `true` iff `tokens` contains adjacent `first`, `second` before the next `\n`. -/
def hasTokenPairOnLine (first second : String) : List String → Bool
  | [] => false
  | "\n" :: _ => false
  | a :: b :: rest => (a == first && b == second) || hasTokenPairOnLine first second (b :: rest)
  | _ :: rest => hasTokenPairOnLine first second rest

/-- Scanner mode for `extractProofLocalBinders`. -/
inductive ProofBinderScanMode where
  | normal
  | untilArrow
  | untilNewline
  | untilAssign
  | matchArm
  | skipToWith
  | whereParams
  deriving DecidableEq

/-- Step state for `extractProofLocalBinders`. -/
structure ProofScanState where
  remaining : List String
  mode : ProofBinderScanMode
  atLineStart : Bool
  afterWhere : Bool
  accumulator : Array String

/-- Step `extractProofLocalBinders` in `.untilArrow`, `.untilNewline`, `.untilAssign`, or `.whereParams`. -/
def stepProofScanDelimited (state : ProofScanState) : ProofScanState :=
  match state.mode, state.remaining with
  | .untilArrow, "=" :: ">" :: tail => { state with remaining := tail, mode := .normal, atLineStart := false }
  | .untilArrow, "\n" :: tail => { state with remaining := tail, mode := .normal, atLineStart := true }
  | .untilArrow, ":" :: tail => { state with remaining := tail, mode := .normal, atLineStart := false }
  | .untilArrow, token :: rest =>
    if token == "(" || token == ")" || token == "{" || token == "}" || token == "⟨" || token == "⟩" || token == "," then
      { state with remaining := rest, atLineStart := false }
    else if isPlausibleLocalBinderToken token then
      { state with remaining := rest, atLineStart := false, accumulator := pushUnique state.accumulator token }
    else
      { state with remaining := rest, mode := .normal, atLineStart := false }
  | .untilNewline, "\n" :: tail => { state with remaining := tail, mode := .normal, atLineStart := true }
  | .untilNewline, ";" :: tail => { state with remaining := tail, mode := .normal, atLineStart := false }
  | .untilNewline, token :: rest =>
    if token == "⟨" || token == "⟩" || token == "," || token == "|" || token == "(" || token == ")" ||
        token == "_" || token == "-" || token == "rfl" then
      { state with remaining := rest, atLineStart := false }
    else if isPlausibleLocalBinderToken token then
      { state with remaining := rest, atLineStart := false, accumulator := pushUnique state.accumulator token }
    else
      { state with mode := .normal, atLineStart := false }
  | .untilAssign, ":" :: "=" :: tail => { state with remaining := tail, mode := .normal, atLineStart := false }
  | .untilAssign, ":" :: tail => { state with remaining := tail, mode := .normal, atLineStart := false }
  | .untilAssign, "\n" :: tail => { state with remaining := tail, mode := .normal, atLineStart := true }
  | .untilAssign, token :: rest =>
    if isPlausibleLocalBinderToken token then
      { state with remaining := rest, atLineStart := false, accumulator := pushUnique state.accumulator token }
    else
      { state with remaining := rest, atLineStart := false }
  | .whereParams, ":" :: "=" :: tail => { state with remaining := tail, mode := .normal, atLineStart := false }
  | .whereParams, "\n" :: tail => { state with remaining := tail, mode := .normal, atLineStart := true }
  | .whereParams, token :: rest =>
    if token == "(" || token == ")" || token == "{" || token == "}" || token == "_" then
      { state with remaining := rest, atLineStart := false }
    else if isPlausibleLocalBinderToken token then
      { state with remaining := rest, atLineStart := false, accumulator := pushUnique state.accumulator token }
    else
      { state with remaining := rest, mode := .normal, atLineStart := false }
  | _, _ => { state with remaining := [] }

/-- Step `extractProofLocalBinders` in `.matchArm` or `.skipToWith`. -/
def stepProofScanArmOrWith (state : ProofScanState) : ProofScanState :=
  match state.mode, state.remaining with
  | .matchArm, "=" :: ">" :: tail => { state with remaining := tail, mode := .normal, atLineStart := false }
  | .matchArm, "\n" :: tail => { state with remaining := tail, mode := .normal, atLineStart := true }
  | .matchArm, _ :: "." :: _ :: tail => { state with remaining := tail, atLineStart := false }
  | .matchArm, "." :: _ :: tail => { state with remaining := tail, atLineStart := false }
  | .matchArm, "@" :: _ :: tail => { state with remaining := tail, atLineStart := false }
  | .matchArm, token :: rest =>
    let isDigitToken := !token.isEmpty && token.all Char.isDigit
    if token == "⟨" || token == "⟩" || token == "," || token == "(" || token == ")" ||
        token == "[" || token == "]" || token == "+" || token == "_" || token == ":" || isDigitToken then
      { state with remaining := rest, atLineStart := false }
    else if isPlausibleLocalBinderToken token then
      { state with remaining := rest, atLineStart := false, accumulator := pushUnique state.accumulator token }
    else
      { state with remaining := rest, mode := .normal, atLineStart := false }
  | .skipToWith, "\n" :: tail => { state with remaining := tail, atLineStart := true }
  | .skipToWith, "with" :: tail => { state with remaining := tail, mode := .untilNewline, atLineStart := false }
  | .skipToWith, token :: tail =>
    let startsNewTactic :=
      state.atLineStart &&
        (token == "have" || token == "let" || token == "exact" || token == "rw" ||
         token == "simp" || token == "apply" || token == "omega" || token == "by_cases" ||
         token == "cases" || token == "induction" || token == "rcases" || token == "intro" ||
         token == "rintro" || token == "obtain" || token == "injection" || token == "·")
    if startsNewTactic then
      { state with mode := .normal, atLineStart := true }
    else
      { state with remaining := tail, atLineStart := false }
  | _, _ => { state with remaining := [] }

/-- Step `extractProofLocalBinders` in `.normal` mode for a `|` match arm header. -/
def stepProofScanPipeArm (state : ProofScanState) (afterPipe : List String) : ProofScanState :=
  match afterPipe with
  | "@" :: _ :: tail =>
    let nextMode := if state.atLineStart && hasTokenPairOnLine "=" ">" tail then .matchArm else .normal
    { state with remaining := tail, mode := nextMode, atLineStart := false }
  | "." :: _ :: tail =>
    let nextMode := if state.atLineStart && hasTokenPairOnLine "=" ">" tail then .matchArm else .normal
    { state with remaining := tail, mode := nextMode, atLineStart := false }
  | firstToken :: secondToken :: tail =>
    if state.atLineStart && hasTokenPairOnLine "=" ">" (firstToken :: secondToken :: tail) then
      let startAtFirst := firstToken == "[" || firstToken == "(" || firstToken == "⟨" ||
        secondToken == ":" || secondToken == "," || secondToken == "+"
      let nextRemaining := if startAtFirst then firstToken :: secondToken :: tail else secondToken :: tail
      { state with remaining := nextRemaining, mode := .matchArm, atLineStart := false }
    else
      { state with remaining := firstToken :: secondToken :: tail, mode := .normal, atLineStart := false }
  | other => { state with remaining := other, mode := .normal, atLineStart := false }

/-- Step `extractProofLocalBinders` in `.normal` mode. -/
def stepProofScanNormal (state : ProofScanState) : ProofScanState :=
  let pushIfBinder (candidate : String) : Array String :=
    if isPlausibleLocalBinderToken candidate then pushUnique state.accumulator candidate else state.accumulator
  match state.remaining with
  | [] => state
  | "\n" :: tail => { state with remaining := tail, atLineStart := true }
  | "where" :: tail => { state with remaining := tail, atLineStart := false, afterWhere := true }
  | "have" :: "⟨" :: tail | "have" :: "(" :: tail | "let" :: "⟨" :: tail | "obtain" :: tail =>
    { state with remaining := tail, mode := .untilAssign, atLineStart := false }
  | "have" :: candidate :: tail | "suffices" :: candidate :: tail |
    "let" :: "mut" :: candidate :: tail | "let" :: "rec" :: candidate :: tail |
    "let" :: candidate :: tail | "by_cases" :: candidate :: ":" :: tail |
    "cases" :: candidate :: ":" :: tail =>
    { state with remaining := tail, atLineStart := false, accumulator := pushIfBinder candidate }
  | "next" :: rest | "fun" :: rest => { state with remaining := rest, mode := .untilArrow, atLineStart := false }
  | "intro" :: rest | "rintro" :: rest | "rename_i" :: rest | "funext" :: rest =>
    { state with remaining := rest, mode := .untilNewline, atLineStart := false }
  | "ext" :: "(" :: tail => { state with remaining := tail, atLineStart := false }
  | "ext" :: rest =>
    let nextMode := if state.atLineStart then .untilNewline else .normal
    { state with remaining := rest, mode := nextMode, atLineStart := false }
  | "rcases" :: rest | "injection" :: rest =>
    { state with remaining := rest, mode := .skipToWith, atLineStart := false }
  | "with" :: "|" :: tail => stepProofScanPipeArm { state with atLineStart := true } tail
  | "|" :: tail => stepProofScanPipeArm state tail
  | token :: rest =>
    let isWhereMethod := state.atLineStart && state.afterWhere &&
      (isPlausibleLocalBinderToken token || token == "rfl") && hasTokenPairOnLine ":" "=" rest
    let nextMode := if isWhereMethod then .whereParams else .normal
    { state with remaining := rest, mode := nextMode, atLineStart := false }

/-- Extract local binders (`have`, `have ⟨...⟩`, `suffices`, `let`, `next`, `intro`, `rintro`,
    `rename_i`, `by_cases`, `cases h :`, `| ctor args =>`, `fun args =>`, `rcases ... with`,
    `injection ... with`, `obtain ... :=`, and `theorem ... where` field parameters) from non-comment proof body text. -/
def extractProofLocalBinders (cleanCode : String) : Array String :=
  let tokens := tokenizeSimpleCode cleanCode
  let rec loop : Nat → ProofScanState → Array String
    | 0, state => state.accumulator
    | fuel + 1, state =>
      if state.remaining.isEmpty then state.accumulator
      else
        let nextState :=
          match state.mode with
          | .normal => stepProofScanNormal state
          | .matchArm | .skipToWith => stepProofScanArmOrWith state
          | .untilArrow | .untilNewline | .untilAssign | .whereParams => stepProofScanDelimited state
        loop fuel nextState
  loop (tokens.length * 2 + 1) ⟨tokens, .normal, true, false, #[]⟩

/-- Source `(startLine, endLine)` 1-based range for `declarationName` from `declRangeExt`. -/
def declarationLineRange (environment : Environment) (declarationName : Name) : Nat × Nat :=
  match Lean.declRangeExt.find? environment declarationName with
  | some ranges => (ranges.range.pos.line, ranges.range.endPos.line)
  | none => (0, 0)

/-- Source start line for `declarationName` from `declRangeExt` (defaults to `0`). -/
def declarationStartLine (environment : Environment) (declarationName : Name) : Nat :=
  (declarationLineRange environment declarationName).1

/-- Domain wrapper for non-comment source lines of a single `.lean` file. -/
structure SourceLines where
  lines : Array String

/-- Extract the inclusive 1-based `[startLine..endLine]` slice from `source`. -/
def sliceSourceLines (source : SourceLines) (startLine endLine : Nat) : String :=
  let lines := source.lines
  if startLine == 0 || lines.isEmpty then
    ""
  else
    let firstIndex := startLine - 1
    let lastIndex := min endLine lines.size
    let rec joinLoop (index : Nat) (accumulator : String) : String :=
      if _hLt : index < lastIndex then
        if hBound : index < lines.size then
          joinLoop (index + 1) (accumulator ++ lines[index]'hBound ++ "\n")
        else
          accumulator
      else
        accumulator
    termination_by lastIndex - index
    joinLoop firstIndex ""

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

/-- Classify a declaration into its precise `NodeKind` using both `ConstantInfo` and non-comment header tokens. -/
def classifyConstantInfo (environment : Environment) (instanceNames : Std.HashSet Name)
    (headerTokens : Std.HashSet String) (declarationName : Name) : ConstantInfo → NodeKind
  | .defnInfo _ =>
    if headerTokens.contains "macro_rules" then .macroRulesDecl
    else if headerTokens.contains "elab_rules" then .elabRulesDecl
    else if headerTokens.contains "declare_syntax_cat" then .syntaxCategoryDecl
    else if headerTokens.contains "infix" || headerTokens.contains "infixl" ||
            headerTokens.contains "infixr" || headerTokens.contains "prefix" ||
            headerTokens.contains "postfix" || headerTokens.contains "notation" then .notationDecl
    else if instanceNames.contains declarationName || headerTokens.contains "instance" then .instanceDecl
    else if headerTokens.contains "syntax" && !headerTokens.contains "def" && !headerTokens.contains "abbrev" then .syntaxDecl
    else if Lean.getReducibilityStatusCore environment declarationName == ReducibilityStatus.reducible then .abbrevDecl
    else .defDecl
  | .thmInfo _ =>
    if instanceNames.contains declarationName || headerTokens.contains "instance" then .instanceDecl
    else .theoremDecl
  | .opaqueInfo _ =>
    if headerTokens.contains "initialize" then .initializeDecl else .opaqueDecl
  | .axiomInfo _ => .axiomDecl
  | .inductInfo _ =>
    if Lean.isClass environment declarationName || headerTokens.contains "class" then .classDecl
    else if Lean.isStructure environment declarationName || headerTokens.contains "structure" then .structureDecl
    else .inductiveDecl
  | .ctorInfo _ => .constructorDecl
  | .recInfo _ => .defDecl
  | .quotInfo _ => .axiomDecl

/-- Build child `Parameter` and `Variable` nodes for a value-bearing declaration, walking all child
    auxiliaries (`match_*`, `_unary`, `_mutual`, `_sunfold`) and supplementing stripped `module`
    theorem proof bodies from non-comment source code. -/
def buildValueBinderChildren (environment : Environment)
    (moduleDeclarations : Array (Name × ConstantInfo))
    (cleanSpanCode : String) (spanTokens : Std.HashSet String)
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
    let isMetaCodegen :=
      spanTokens.contains "MacroM" || spanTokens.contains "CommandElabM" ||
      spanTokens.contains "TermElabM" || spanTokens.contains "TSyntax" ||
      spanTokens.contains "macro_rules" || spanTokens.contains "elab_rules"
    match constantInfo with
    | .thmInfo _ =>
      (extractProofLocalBinders cleanSpanCode).foldl pushUnique withAuxVariables
    | _ =>
      if hasStrippedProofAux || (!isMetaCodegen && (spanTokens.contains "by" || spanTokens.contains "where")) then
        (extractProofLocalBinders cleanSpanCode).foldl pushUnique withAuxVariables
      else
        withAuxVariables
  let binderTokens := extractNonProjectionIdentifierTokens cleanSpanCode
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

/-- Return `true` iff `cleanCode` explicitly declares a structure constructor `<ctorName> ::`. -/
def hasExplicitStructureConstructor (cleanCode ctorName : String) : Bool :=
  let tokens := tokenizeSimpleCode cleanCode
  let rec scan : List String → Bool
    | name :: ":" :: ":" :: tail => name == ctorName || scan tail
    | _ :: rest => scan rest
    | [] => false
  scan tokens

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
    (cleanSpanCode : String) (spanTokens : Std.HashSet String)
    (declarationName : Name) (inductiveValue : InductiveVal) : List TreeNode :=
  let line := declarationStartLine environment declarationName
  let binderTokens := extractNonProjectionIdentifierTokens cleanSpanCode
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
        if hasExplicitStructureConstructor cleanSpanCode shortCtor then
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
    | .node _ kind args, acc =>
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
    and binders that directly appear in the `.lean` source. -/
def buildFileTree (environment : Environment) (instanceNames : Std.HashSet Name)
    (filePath : String) (sourceText : String) (moduleName : Name)
    (parsedCommands : Array Syntax := #[]) : TreeNode :=
  let cleanSource : SourceLines := ⟨((stripLeanCommentsAndStrings sourceText).splitOn "\n").toArray⟩
  let moduleDeclarations := collectModuleDeclarations environment moduleName
  let ownedNames := collectStructureOwnedNames environment moduleDeclarations
  let namespaceEntries := extractNamespaceEntriesFromAst sourceText parsedCommands
  let rawEntries := moduleDeclarations.foldl (init := namespaceEntries) fun accumulator (declarationName, constantInfo) =>
    if isCompilerAuxiliaryName environment declarationName || ownedNames.contains declarationName then
      accumulator
    else
      let (startLine, endLine) := declarationLineRange environment declarationName
      let cleanSpanCode := sliceSourceLines cleanSource startLine endLine
      let spanTokens := extractIdentifierTokens cleanSpanCode
      let headerCode := extractDeclarationHeader cleanSpanCode
      let headerTokens := extractIdentifierTokens headerCode
      let headerDottedTokens := extractDottedIdentifierTokens headerCode
      let shortName := shortComponentName declarationName
      let kind := classifyConstantInfo environment instanceNames headerTokens declarationName constantInfo
      let nameInSource := spanTokens.contains shortName
      let isAnonymousRule :=
        (kind == .instanceDecl && !nameInSource && headerTokens.contains "instance") ||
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
          | .inductInfo inductiveValue => buildInductiveChildren environment cleanSpanCode spanTokens declarationName inductiveValue
          | _ => buildValueBinderChildren environment moduleDeclarations cleanSpanCode spanTokens declarationName constantInfo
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
          | .node _ kind args, acc =>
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
        else if kind.toString == oldCat ++ ".quot" then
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
      let (sLine, eLine, excludedChildren) :=
        match declEntry? with
        | some e =>
          let dr? := e.ilean.decls.get? parentFull <|>
            e.ilean.decls.get? s!"_private.{modStr}.0.{parentFull}"
          match dr? with
          | some dr =>
            let rawStart := dr.range.start.line + 1
            let rawEnd := dr.range.end.line + 1
            -- Collect nested child declaration ranges (e.g. `where` helpers / `let rec`s) to
            -- exclude when scanning outer locals, without truncating `rawEnd`.
            let excluded := e.ilean.decls.foldl (init := #[]) fun acc k childDr =>
              if isChildOfIleanConstName k modStr parentFull then
                let cStart := childDr.range.start.line + 1
                let cEnd := childDr.range.end.line + 1
                if (cStart, cEnd) != (rawStart, rawEnd) then
                  acc.push (cStart, cEnd)
                else acc
              else acc
            (rawStart, rawEnd, excluded)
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
                let cEnd := childDr.range.end.line + 1
                if cStart ≥ defLine && cEnd ≤ nextFromDecls && (cStart, cEnd) != (defLine, nextFromDecls) then
                  acc.push (cStart, cEnd)
                else acc
              else acc
            (defLine, nextFromDecls, excluded)
        | none => (defLine, 100000, #[])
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
      (excludes : List String) (allowStale : Bool)
  | renameBatchCmd (batchSource : String) (dryRun : Bool)
      (excludes : List String) (allowStale : Bool)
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

/-- Parse `rename` arguments (`[--dry-run] [--exclude <dir>...] [--allow-stale] (<target> <new_name> | --batch <file|->)`). -/
def parseRenameArguments (arguments : List String) : Except String CommandLineCommand :=
  let rec loop (remaining positionals excludes : List String) (dryRun allowStale : Bool)
      (batch? : Option String) : Except String CommandLineCommand :=
    match remaining with
    | [] =>
      match batch?, positionals with
      | some src, [] => .ok (.renameBatchCmd src dryRun excludes allowStale)
      | none, [target, newName] => .ok (.renameSingleCmd target newName dryRun excludes allowStale)
      | _, _ => .error "Expected: name-tree rename [--dry-run] [--exclude <dir>...] [--allow-stale] (<target> <new_name> | --batch <file|->)"
    | "--dry-run" :: rest => loop rest positionals excludes true allowStale batch?
    | "--allow-stale" :: rest => loop rest positionals excludes dryRun true batch?
    | "--exclude" :: dir :: rest => loop rest positionals (excludes ++ [dir]) dryRun allowStale batch?
    | "--batch" :: src :: rest => loop rest positionals excludes dryRun allowStale (some src)
    | argument :: rest =>
      if argument.startsWith "-" then .error s!"Unknown flag: `{argument}`"
      else loop rest (positionals ++ [argument]) excludes dryRun allowStale batch?
  loop arguments [] [] false false none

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
    IO.eprintln "Run `nix develop -c lake build` first, or pass `--allow-stale`."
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
          pure (rawTarget, none)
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
  match ← resolveSemanticTarget ws.modules (parseTarget rawTarget) with
  | .error msg => IO.eprintln s!"[name-tree] Error: {msg}"; return 1
  | .ok (.fileModule _ modName) =>
    let plans ← collectModuleImportPlans ws.modules modName.toString modName.toString
    for plan in plans do
      IO.println s!"{plan.filePath}: {plan.edits.size} import(s)"
    return 0
  | .ok (.syntaxCategory _ _ oldCat) =>
    let plans ← collectSyntaxCategoryRenamePlans ws.modules oldCat oldCat
    for plan in plans do
      IO.println s!"{plan.filePath}: {plan.edits.size} syntax-category site(s)"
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
    (vacatedGlobals : Std.HashSet String) (vacatedLocalsMap : Std.HashMap String (Array (String × LocalLineFilter)))
    (vacatedFiles : Std.HashSet String) :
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
    if let some errMsg := findGlobalNameCollision? ws.modules modStr fullConst newName vacatedGlobals then
      return .error errMsg
    let plans ← collectGlobalRenamePlans ws.modules modStr fullConst oldShort newName
    if plans.isEmpty then
      return .error s!"No `.ilean` references found for `{fullConst}`."
    return .ok (plans, none)
  | .localBinder filePath modName sLine eLine oldLocal lineFilter parentConst? excludedChildren =>
    let scopeKey := s!"{filePath}:{sLine}:{eLine}"
    let vacatedLocals := vacatedLocalsMap.getD scopeKey #[]
    match ← collectLocalRenamePlan filePath modName sLine eLine oldLocal newName lineFilter vacatedLocals excludedChildren with
    | .error msg => return .error msg
    | .ok (plan, isSigParam) =>
      let callerPlans ←
        match parentConst? with
        | some (pMod, pConst) =>
          if isSigParam then
            let namedArgs ← collectNamedArgCallPlans ws.modules pMod pConst oldLocal newName
            let attrSpecs ← collectAttributeSpecializePlans ws.modules pMod pConst oldLocal newName
            pure (namedArgs ++ attrSpecs)
          else pure #[]
        | none => pure #[]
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

/-- Parse space-separated `<target> <new_name>` batch entries delimited by `,` or newline
    (ignoring blank entries and `#` comment lines). -/
def parseBatchRenameLines (text : String) : Except String (Array (String × String)) :=
  (text.splitOn "\n").foldl (init := .ok #[]) fun acc rawLine => do
    let lineTrimmed := rawLine.trimAscii.toString
    if lineTrimmed.isEmpty || lineTrimmed.startsWith "#" then
      acc
    else
      (lineTrimmed.splitOn ",").foldl (init := acc) fun innerAcc rawEntry => do
        let pairs ← innerAcc
        let entry := rawEntry.trimAscii.toString
        if entry.isEmpty then return pairs
        let parts := ((entry.splitOn " ").flatMap fun s => s.splitOn "\t").filter (!·.isEmpty)
        match parts with
        | [target, newName] => return pairs.push (target, newName)
        | _ => .error s!"Invalid batch entry (expected `<target> <new_name>`): `{entry}`"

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
    (excludes : List String) (allowStale : Bool) : IO UInt32 := do
  let ws ← loadWorkspaceIleans excludes
  if let some code ← checkStaleIleans ws allowStale then return code
  let mut resolvedPairs : Array (ResolvedTarget × String) := #[]
  let mut vacatedGlobals : Std.HashSet String := {}
  let mut vacatedLocalsMap : Std.HashMap String (Array (String × LocalLineFilter)) := {}
  let mut vacatedFiles : Std.HashSet String := {}
  let mut claimedGlobals : Std.HashMap String String := {}
  let mut claimedLocals : Std.HashMap String (String × String × LocalLineFilter) := {}
  let mut claimedFiles : Std.HashMap String String := {}
  let mut seenSourceFiles : Std.HashSet String := {}
  let mut seenSourceGlobals : Std.HashSet String := {}
  let mut seenSourceSyntaxCats : Std.HashSet String := {}
  let mut seenSourceLocals : Std.HashSet String := {}
  for (rawTarget, newName) in pairs do
    if !isValidLeanIdentifier newName then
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
      | .globalDecl _ modStr fullConst _ =>
        let sourceKey := s!"{modStr}:{fullConst}"
        if seenSourceGlobals.contains sourceKey then
          IO.eprintln s!"[name-tree] Error: Batch collision: duplicate rename of `{fullConst}`."
          return 1
        seenSourceGlobals := seenSourceGlobals.insert sourceKey
        let newFull := renamedFullConstName fullConst newName
        if let some prevTarget := claimedGlobals[newFull]? then
          IO.eprintln s!"[name-tree] Error: Batch collision: both `{prevTarget}` and `{rawTarget}` rename to `{newFull}`."
          return 1
        claimedGlobals := claimedGlobals.insert newFull rawTarget
        if newFull != fullConst then
          vacatedGlobals := vacatedGlobals.insert s!"{modStr}:{fullConst}"
      | .localBinder filePath _ sLine eLine oldLocal lineFilter _ _ =>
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
          let existing := vacatedLocalsMap.getD scopeKey #[]
          vacatedLocalsMap := vacatedLocalsMap.insert scopeKey (existing.push (oldLocal, lineFilter))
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
  let mut allPlans : Array FileRenamePlan := #[]
  let mut fileRenames : Array (String × String) := #[]
  for (resolved, newName) in resolvedPairs do
    match ← planResolvedRename ws resolved newName vacatedGlobals vacatedLocalsMap vacatedFiles with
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
    IO.eprintln "  name-tree rename [--dry-run] [--exclude <dir>...] [--allow-stale] <target> <new_name>"
    IO.eprintln "  name-tree rename [--dry-run] [--exclude <dir>...] [--allow-stale] --batch <file|->"
    IO.eprintln "  name-tree undo"
    return 2
  | .ok .undoCmd => executeUndoCommand
  | .ok (.listCmd target jsonOutput) => executeListCommand target jsonOutput
  | .ok (.refsCmd target jsonOutput excludes allowStale) =>
    executeRefsCommand target jsonOutput excludes allowStale
  | .ok (.renameSingleCmd target newName dryRun excludes allowStale) =>
    executeRenamePairs #[(target, newName)] dryRun excludes allowStale
  | .ok (.renameBatchCmd batchSource dryRun excludes allowStale) =>
    let rawText ←
      if batchSource == "-" then (← IO.getStdin).readToEnd
      else IO.FS.readFile batchSource
    match parseBatchRenameLines rawText with
    | .error msg => IO.eprintln s!"[name-tree] Error: {msg}"; return 2
    | .ok pairs => executeRenamePairs pairs dryRun excludes allowStale
