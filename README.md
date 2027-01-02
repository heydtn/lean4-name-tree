# `lean4-name-tree`

Compiler-graph symbol & binder tree extractor and semantic, comment-preserving refactoring tool for **Lean 4**.

- Uses existing compiled `.olean` / `.ilean` files (zero full-repo re-elaboration).
- Preserves all `--`, `/- ... -/`, and `/-- ... -/` comments, whitespace, and formatting verbatim via exact UTF-8 byte-range splicing.
- Supports global declarations, structure/class fields, inductive constructors, `where` helpers, local parameters & variables (including shadowed binders), file/module renames, and atomic `--batch` renames.

## Using in Any Lean 4 Project (via Lake)

Add `lean4-name-tree` to your `lakefile.lean`:

```lean
require "name-tree" from git "https://github.com/heydtn/lean4-name-tree" @ "main"
-- or for a local sibling checkout:
require "name-tree" from "../lean4-name-tree"
```

---

## Target Syntax (`<target>`)

Every command (`list`, `refs`, `rename`) uses the same `<target>` syntax to identify what you want to inspect or rename:

| Form | Pattern | Example | What it targets |
| :--- | :--- | :--- | :--- |
| **Folder** | `<dir>/` | `MyLib/` | All `.lean` files under `MyLib/` (`list` only) |
| **File / Module** | `<path/to/File.lean>` | `MyLib/OldModule.lean` | The file itself (`list` prints its full tree; `rename` renames the file and updates all `import` statements across the repo) |
| **Global symbol** | `<Namespace.Name>` | `MyLib.MyStruct` | A top-level `structure`, `class`, `inductive`, `def`, `abbrev`, `theorem`, or `instance` resolved across the workspace |
| **Field / Constructor / `where` helper** | `<Parent.Child>` | `MyLib.MyStruct.myField` | A structure/class field, inductive constructor, or `where` helper nested under `<Parent>` |
| **File-scoped symbol** | `<file.lean>:<symbol>` | `MyLib/Core.lean:myDef` | Restricts symbol lookup to one file (useful when two files define the same short name, or to avoid typing the full namespace) |
| **Local parameter or variable** | `<decl>#<local>` or `<file.lean>:<decl>#<local>` | `MyLib.Core.myDef#myParam`, `MyLib/Core.lean:myDef#myParam` | A parameter or local `let`/`fun`/`match`/tactic variable inside `<decl>` (scoped strictly to its Lean `FVarId`) |
| **Shadowed local variable** | `<decl>#<local>@<line>` | `MyLib.Core.myDef#x@42` | Disambiguates when a declaration binds the same local name `x` more than once; `@42` picks the `FVarId` defined on 1-based line `42` and renames its definition **and all of its subsequent usage sites** |

### Why Each Separator Exists
- **`.` (dot)** descends inside Lean's `ConstantInfo` hierarchy:
  `Namespace.Struct.field`, `Namespace.Inductive.ctor`, or `Namespace.def.whereHelper`.
- **`#` (hash)** selects a **local parameter or variable** inside a declaration (`MyLib.myDef#myParam`, `MyLib.ExactNatural#target`, `MyLib.treeNodeCount.listNodeCount#head`), so fields / `where`-helpers (`.`) and local binders (`#`) can never collide.
- **`:` (colon)** separates a **filesystem path** on the left from a **Lean symbol** on the right (`MyLib/Core.lean:myDef#myParam`). Use it whenever you want to scope lookup to a specific `.lean` file or skip typing a long namespace prefix.
- **`@<line>` (at-line)** pins a specific **1-based definition line** when a local variable name is shadowed multiple times inside the same function (if you omit `@<line>` on a shadowed variable, `name-tree` refuses to guess and prints every `#x@<line>` candidate). Once selected, **every semantic usage site** of that `FVarId` after its definition is renamed, while any other shadowed `x` is left untouched.

---

## Commands & Examples

### 1. `list` — Print Symbol & Binder Tree
```sh
lake exe name-tree list MyLib/                       # whole folder
lake exe name-tree list MyLib/Core.lean              # single file
lake exe name-tree list MyLib.MyStruct               # one structure + its fields/params
lake exe name-tree list MyLib/Core.lean:myDef --json # one def + its params/local vars as JSON
```

### 2. `refs` — List All Semantic References (Read-Only)
Prints the `[def]` site and every `[use]` site (`file:line:col`) across the workspace:
```sh
lake exe name-tree refs MyLib.MyStruct.myField
lake exe name-tree refs MyLib.Core.myDef#myParam
```

### 3. `rename` — Semantic, Comment-Preserving Rename
Always takes `<target> <new_name>` where `<new_name>` is the **new short identifier** (not a full dotted path — qualification prefixes like `MyLib.` are preserved automatically at every call site):

```sh
# Preview renaming a global type across all files (changes `MyStruct` -> `MyRenamedStruct`,
# `MyLib.MyStruct` -> `MyLib.MyRenamedStruct`, and `namespace/end/open MyStruct`)
lake exe name-tree rename --dry-run MyLib.MyStruct MyRenamedStruct

# Rename a parameter or local variable `myParam` inside `myDef` (dotted or file-scoped)
lake exe name-tree rename MyLib.Core.myDef#myParam renamedParam
lake exe name-tree rename MyLib/Core.lean:myDef#myParam renamedParam

# Rename only the shadowed local `x` defined on line 42 inside `myDef` (and all its usages)
lake exe name-tree rename MyLib.Core.myDef#x@42 innerX

# Rename a file (`MyLib/OldModule.lean` -> `MyLib/NewModule.lean`) and update all `import`s
lake exe name-tree rename MyLib/OldModule.lean NewModule
```

### 4. `rename --batch` — Atomic Multi-Symbol Rename
Loads `.ilean`s once, merges all byte edits per file, verifies zero overlapping edits across the entire batch, and writes each touched file once. Entries are space-separated `<target> <new_name>` pairs delimited by **a comma (`,`) or a newline** (blank entries and `#` comment lines are ignored):

```sh
# Comma-separated on one line:
echo 'MyLib.Foo FooFull, MyLib.Bar BarFull' | \
  lake exe name-tree rename --dry-run --batch -

# Or newline-separated (e.g. from a file or stdin):
printf 'MyLib.Foo FooFull\nMyLib.Bar BarFull\n' | \
  lake exe name-tree rename --dry-run --batch -

# Also supports shorthand for renaming multiple things on the same path
printf 'MyLib.{Foo, Bar} {FooFull, BarFull}' | \
  lake exe name-tree rename --dry-run --batch -
```

---

## Flags & Exit Codes

- `--json` (`list`, `refs`): structured JSON output.
- `--dry-run` (`rename`): preview every file and byte edit without modifying disk.
- `--exclude <dir>` (`refs`, `rename`, repeatable): exclude a workspace directory from scanning.
- `--allow-stale` (`refs` only): proceed even if a `.lean` file was edited after its `.ilean` was built (`rename` always requires fresh `.ilean`s).
- `--batch <file|->` (`rename`): read `<target> <new_name>` pairs (comma- or newline-delimited) from a file or stdin.

Exit codes: `0` success, `1` target not found / ambiguous / collision, `2` CLI usage error, `3` stale `.ilean` files detected.

## Development (Nix)

```sh
cd lean4-name-tree
nix develop path:. -c lake build
```
