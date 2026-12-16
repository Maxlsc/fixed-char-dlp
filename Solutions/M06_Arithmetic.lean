import Definitions.Def_FixedDLP_CircleAndRecovery

namespace FixedDLP

/-- The configured interpolation scale contains both large-parameter bounds
used in the one-variable multiplicity argument. -/
theorem m06_interpolation_scale_bounds (p n : Nat)
    (P : ParameterFacts p n) :
    8 * multiplicityParameter n + 40 ≤ auxiliaryS p n ∧
    (4 * multiplicityParameter n + 16) * p ≤ auxiliaryS p n := by
  constructor
  · exact (Nat.le_max_left _ _).trans P.s_large
  · exact (Nat.le_max_right _ _).trans P.s_large

/-- The auxiliary power is divisible by its characteristic. -/
theorem m06_characteristic_dvd_scale (p n : Nat)
    (_hp : Nat.Prime p) : p ∣ auxiliaryS p n := by
  have he := auxiliaryExponent_ge_two p n
  unfold auxiliaryS
  refine ⟨p ^ (auxiliaryExponent p n - 1), ?_⟩
  calc
    p ^ auxiliaryExponent p n = p ^ (auxiliaryExponent p n - 1) * p := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    _ = p * p ^ (auxiliaryExponent p n - 1) := Nat.mul_comm _ _

end FixedDLP
