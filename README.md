# `lean4-name-tree`

Compiler-graph symbol & binder tree extractor and semantic, comment-preserving refactoring tool for **Lean 4**.

- Uses existing compiled `.olean` / `.ilean` files (zero full-repo re-elaboration).
- Preserves all `--`, `/- ... -/`, and `/-- ... -/` comments, whitespace, and formatting verbatim via exact UTF-8 byte-range splicing.
- Supports global declarations, fields, constructors, `where` helpers, local `FVarId`-scoped parameters/variables (with `@<line>` disambiguation for shadowed binders), file/module renames, and atomic `--batch` renames.

## Using in Any Lean 4 Project (via Lake)

Add `lean4-name-tree` to your `lakefile.lean`:

```lean
require «name-tree» from git "https://github.com/<you>/lean4-name-tree" @ "main"
-- or for a local sibling checkout:
require «name-tree» from "../lean4-name-tree"
```

Then run directly from your project root:

```sh
# 1. Inspect symbol & binder trees (folder, file, file-scoped symbol, or global symbol)
lake exe name-tree list MyLib/
lake exe name-tree list MyLib/Core.lean
lake exe name-tree list MyLib.MyStruct
lake exe name-tree list MyLib/Core.lean:myDef --json

# 2. List all semantic references (definition + every usage across the workspace)
lake exe name-tree refs MyLib.MyStruct.myField
lake exe name-tree refs MyLib/Core.lean:myDef.myParam

# 3. Semantic rename (cross-file global, local FVarId, where-helper, or file/module)
lake exe name-tree rename --dry-run MyLib.MyStruct MyRenamedStruct
lake exe name-tree rename MyLib/Core.lean:myDef.myParam renamedParam
lake exe name-tree rename MyLib/Core.lean:myDef.x@42 innerX
lake exe name-tree rename MyLib/OldModule.lean NewModule

# 4. Atomic batch rename (single .ilean load, single write per file)
printf 'MyLib.Foo\tFooFull\nMyLib.Bar\tBarFull\n' | \
  lake exe name-tree rename --dry-run --batch -
```

## Flags & Exit Codes

- `--json` (`list`, `refs`): structured JSON output.
- `--dry-run` (`rename`): preview every file and byte edit without writing to disk.
- `--exclude <dir>` (`refs`, `rename`, repeatable): exclude a workspace directory from scanning.
- `--allow-stale` (`refs`, `rename`): proceed even if a `.lean` file is newer than its `.ilean`.
- `--batch <file|->` (`rename`): read `<target>\t<new_name>` lines from a file or stdin.

Exit codes: `0` success, `1` target not found / ambiguous / collision, `2` CLI usage error, `3` stale `.ilean` files detected.

## Development (Nix)

```sh
cd lean4-name-tree
nix develop -c lake build
```
