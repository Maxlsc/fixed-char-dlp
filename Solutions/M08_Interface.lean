import Definitions.Def_FixedDLP_Algorithm
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Types

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP

noncomputable section

/-- A valid raw input on the nontrivial rough-cofactor branch `1 < roughPart p x.n`. -/
abbrev RoughInput (p : Nat) [NeZero p] :=
  {x : RawInput p // x.Valid ∧ 1 < roughPart p x.n}

/-- Leaf M08c output: polynomial-time `BinaryPT.P` cofactor coordinate computation
on `RoughInput p` that satisfies `CoordinatesCorrect I (some (coords x))` for every
field model `I` of `x`. -/
structure CofactorProgPackage (p : Nat) [NeZero p] where
  coords : RoughInput p → Nat × Nat
  poly_time : BinaryPT.P
    (fun x : RoughInput p => BinaryPT.encode (x.val.n, (x.val.f, (x.val.g, x.val.h))))
    coords
  correct : ∀ (x : RoughInput p)
    (I : FieldModel p x.val.n x.val.f x.val.g x.val.h),
      CoordinatesCorrect I (some (coords x))

end

end FixedDLP.Prove2Me
