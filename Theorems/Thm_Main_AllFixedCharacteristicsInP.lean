import Spec.FixedPrimeDLPStatement
import Theorems.Thm_M01_BinaryCharacteristicInP
import Solutions.Sol_OddSolver_Correctness

theorem FixedDLP.Prove2Me.all_fixed_characteristics_in_P :
    FixedPrimeDLP.AllFixedCharacteristicsInP := by
  intro p h
  have hp := (FixedDLP.isPrime_iff_natPrime p).mp h
  rcases FixedDLP.prime_cases hp with rfl | ⟨hp3, hodd⟩
  · exact FixedDLP.Prove2Me.m01_binary_characteristic_in_P
  · let inst : NeZero p := ⟨hp.ne_zero⟩
    exact ⟨inst, FixedDLP.realize_to_machine
      (FixedDLP.oddMathSolver p (FixedDLP.Prove2Me.oddIngredients p hp hp3))
      (FixedDLP.Prove2Me.m08_odd_tm0_polynomial_time_realization p hp hp3 hodd)
      (FixedDLP.Prove2Me.sol_odd_solver_correctness p hp hp3)⟩
