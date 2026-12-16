import Definitions.Def_FixedDLP_CurveAndVolcano
import Solutions.M04_Complete

namespace FixedDLP.Prove2Me

open FixedPrimeDLP

theorem m04_curve_volcano_and_dual_pullback (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n) :
    Nonempty (CurvePackage I) :=
  m04_impl p hp hp3 hn I P hL

end FixedDLP.Prove2Me
