import Definitions.Def_FixedDLP_Parameters
import Solutions.M03_Complete

namespace FixedDLP.Prove2Me

theorem m03_parameter_schedule_and_lift (p : Nat) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (n : Nat) (hn : 0 < n) :
    ParameterFacts p n ∧ (1 < roughPart p n → Nonempty (PrecisionLift p n)) :=
  m03_impl p hp hp3 n hn

end FixedDLP.Prove2Me
