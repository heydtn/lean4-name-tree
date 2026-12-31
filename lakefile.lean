import Lake
open Lake DSL

package "name-tree" where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

lean_lib NameTree where
  roots := #[`NameTree, `NameTree.Rename]

@[default_target]
lean_exe "name-tree" where
  root := `NameTree
  supportInterpreter := true
