import Definitions.Def_P2M_Util
import Theorems.Thm_Main_AllFixedCharacteristicsInP
import Theorems.Thm_M01_BinaryCharacteristicInP
import Solutions.Sol_OddSolver_Correctness

namespace FixedDLP.Prove2Me

theorem sol_all_fixed_characteristics_in_P : FixedPrimeDLP.AllFixedCharacteristicsInP := by
  intro p h
  have hp := (isPrime_iff_natPrime p).mp h
  rcases prime_cases hp with rfl | ⟨hp3, hodd⟩
  · exact m01_binary_characteristic_in_P
  · let inst : NeZero p := ⟨hp.ne_zero⟩
    exact ⟨inst, realize_to_machine (oddMathSolver p (oddIngredients p hp hp3))
      (m08_odd_tm0_polynomial_time_realization p hp hp3 hodd)
      (sol_odd_solver_correctness p hp hp3)⟩

end FixedDLP.Prove2Me

#p2m_type_eq FixedDLP.Prove2Me.all_fixed_characteristics_in_P FixedDLP.Prove2Me.sol_all_fixed_characteristics_in_P
#print axioms FixedDLP.Prove2Me.sol_all_fixed_characteristics_in_P

-- Walk kernel declarations starting at the proof. Merely importing a card
-- cannot satisfy this check. The Main statement is used only for type comparison.
open Lean FixedDLP FixedDLP.Prove2Me in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let cards := #[``m01_binary_characteristic_in_P, ``m02_algebraic_spec_bridge,
    ``m03_parameter_schedule_and_lift, ``m04_curve_volcano_and_dual_pullback,
    ``m05_odd_quartic_circle_secant_table, ``m06_odd_kummer_two_round_recovery,
    ``m07_smooth_cofactor_group_assembly, ``m08_odd_tm0_polynomial_time_realization]
  let mut todo := #[``sol_all_fixed_characteristics_in_P]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some decl := env.find? name | throwError "Missing dependency {name}"
    for dep in decl.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  if seen.contains ``all_fixed_characteristics_in_P then
    throwError "The reduction uses the Main statement as a premise"
  for name in cards ++ #[``oddMathSolver, ``pohligHellman_correct,
      ``recover_powerTable, ``recoveredCoordinate_eq, ``realize_to_machine] do
    unless seen.contains name do throwError "Missing proof dependency {name}"
  logInfo "P2M_DEPENDENCIES M01 M02 M03 M04 M05 M06 M07 M08 verified. Main excluded."
