import Definitions.Def_P2M_Util
import Theorems.Thm_M04_CurveVolcanoAndDualPullback
import Solutions.M04_Complete

namespace FixedDLP.Prove2Me

open FixedPrimeDLP

theorem sol_m04_curve_volcano_and_dual_pullback (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n) :
    Nonempty (CurvePackage I) :=
  m04_impl p hp hp3 hn I P hL

end FixedDLP.Prove2Me

#p2m_type_eq FixedDLP.Prove2Me.m04_curve_volcano_and_dual_pullback FixedDLP.Prove2Me.sol_m04_curve_volcano_and_dual_pullback
#print axioms FixedDLP.Prove2Me.sol_m04_curve_volcano_and_dual_pullback
