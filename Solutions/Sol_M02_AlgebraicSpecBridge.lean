import Definitions.Def_P2M_Util
import Theorems.Thm_M02_AlgebraicSpecBridge
import Solutions.M02_Complete

namespace FixedDLP.Prove2Me

theorem sol_m02_algebraic_spec_bridge (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) : AlgebraicBridge p :=
  m02_impl p hp hp3

end FixedDLP.Prove2Me

#p2m_type_eq FixedDLP.Prove2Me.m02_algebraic_spec_bridge FixedDLP.Prove2Me.sol_m02_algebraic_spec_bridge
#print axioms FixedDLP.Prove2Me.sol_m02_algebraic_spec_bridge
