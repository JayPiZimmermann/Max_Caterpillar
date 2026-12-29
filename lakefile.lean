import Lake
open Lake DSL

package max_width

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.4.0"

@[default_target]
lean_lib MaxWidth where
  roots := #[`Definitions, `Theorems, `Proof]
  globs := #[.one `Definitions, .one `Theorems, .submodules `Proof]
