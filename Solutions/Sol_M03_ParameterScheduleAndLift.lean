import Definitions.Def_P2M_Util
import Theorems.Thm_M03_ParameterScheduleAndLift
import Solutions.M03_Complete

namespace FixedDLP.Prove2Me

theorem sol_m03_parameter_schedule_and_lift (p : Nat) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (n : Nat) (hn : 0 < n) :
    ParameterFacts p n ∧ (1 < roughPart p n → Nonempty (PrecisionLift p n)) :=
  m03_impl p hp hp3 n hn

end FixedDLP.Prove2Me

#p2m_type_eq FixedDLP.Prove2Me.m03_parameter_schedule_and_lift FixedDLP.Prove2Me.sol_m03_parameter_schedule_and_lift
#print axioms FixedDLP.Prove2Me.sol_m03_parameter_schedule_and_lift
