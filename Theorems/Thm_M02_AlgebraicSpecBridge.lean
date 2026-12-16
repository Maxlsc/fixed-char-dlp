import Definitions.Def_FixedDLP_SpecBridge
import Solutions.M02_Complete

namespace FixedDLP.Prove2Me

theorem m02_algebraic_spec_bridge (p : Nat) [NeZero p] (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    AlgebraicBridge p :=
  m02_impl p hp hp3

end FixedDLP.Prove2Me
