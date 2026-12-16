import Definitions.Def_P2M_Util
import Theorems.Thm_M05_OddQuarticCircleSecantTable
import Solutions.M05_Complete

namespace FixedDLP.Prove2Me

open FixedPrimeDLP

theorem sol_m05_odd_quartic_circle_secant_table (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (U : PrecisionLift p n) (G : CurvePackage I) :
    Nonempty (CircleTable G) :=
  m05_impl p hp hp3 hn I P hL U G

end FixedDLP.Prove2Me

#p2m_type_eq FixedDLP.Prove2Me.m05_odd_quartic_circle_secant_table FixedDLP.Prove2Me.sol_m05_odd_quartic_circle_secant_table
#print axioms FixedDLP.Prove2Me.sol_m05_odd_quartic_circle_secant_table
