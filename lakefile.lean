import Lake
open Lake DSL

package max_caterpillar where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.4.0"

require max_width from git
  "https://github.com/JayPiZimmermann/Max_Caterpillar.git" @ "0e519453f1063fd514cce91564edbd0940c17452"

lean_lib MaxNN where
lean_lib MaxCaterpillar where
lean_lib Verification where

@[default_target]
lean_lib All where
