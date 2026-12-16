import Definitions.Def_FixedDLP_Algorithm
import Theorems.Thm_M02_AlgebraicSpecBridge
import Theorems.Thm_M03_ParameterScheduleAndLift
import Theorems.Thm_M04_CurveVolcanoAndDualPullback
import Theorems.Thm_M05_OddQuarticCircleSecantTable
import Theorems.Thm_M06_OddKummerTwoRoundRecovery
import Solutions.M08_Complete

namespace FixedDLP.Prove2Me

/-- These same choices are used in the correctness and realization statements. -/
theorem oddIngredients (p : Nat) [NeZero p] (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    OddIngredients p where
  bridge := m02_algebraic_spec_bridge p hp hp3
  schedule := m03_parameter_schedule_and_lift p hp hp3
  curve := m04_curve_volcano_and_dual_pullback p hp hp3
  circle := m05_odd_quartic_circle_secant_table p hp hp3
  recovery := m06_odd_kummer_two_round_recovery p hp hp3

theorem m08_odd_tm0_polynomial_time_realization (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hodd : Odd p) :
    TMRealizes p (oddMathSolver p (oddIngredients p hp hp3)) :=
  m08_impl p hp hp3 hodd (oddIngredients p hp hp3)

end FixedDLP.Prove2Me
