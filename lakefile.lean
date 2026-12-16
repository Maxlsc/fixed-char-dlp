import Lake
open Lake DSL

package «fixed-char-dlp» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

require TauCeti from git
  "https://github.com/TauCetiProject/TauCeti" @ "v4.36.0"

lean_lib «Spec» where
lean_lib «Definitions» where
lean_lib «Theorems» where
@[default_target]
lean_lib «Solutions» where
