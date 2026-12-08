import Lake
open Lake DSL

package «linear-arboricity-forest-barriers» where

@[default_target]
lean_lib «LinearArboricity» where
  srcDir := "lean"
  moreLeanArgs := #["-DwarningAsError=true"]

lean_lib «LinearArboricityCerts» where
  srcDir := "lean"
  moreLeanArgs := #["-DwarningAsError=true"]
