import Definitions.Def_P2M_Util
import Theorems.Thm_M08_OddTM0PolynomialTimeRealization

namespace FixedDLP.Prove2Me

theorem sol_m08_odd_tm0_polynomial_time_realization (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hodd : Odd p) :
    TMRealizes p (oddMathSolver p (oddIngredients p hp hp3)) :=
  m08_impl p hp hp3 hodd (oddIngredients p hp hp3)

end FixedDLP.Prove2Me

#p2m_type_eq FixedDLP.Prove2Me.m08_odd_tm0_polynomial_time_realization FixedDLP.Prove2Me.sol_m08_odd_tm0_polynomial_time_realization
#print axioms FixedDLP.Prove2Me.sol_m08_odd_tm0_polynomial_time_realization
