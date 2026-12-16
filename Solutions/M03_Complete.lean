import Definitions.Def_FixedDLP_Parameters
import Solutions.M03_Arithmetic
import Solutions.M03_CoreAlgebra
import Mathlib.Data.ZMod.Units

namespace FixedDLP.Prove2Me

open FixedDLP

set_option maxHeartbeats 0 in
theorem m03_impl (p : Nat) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (n : Nat) (hn : 0 < n) :
    ParameterFacts p n ∧ (1 < roughPart p n → Nonempty (PrecisionLift p n)) := by
  constructor
  · refine {
      prime := hp
      odd_characteristic := hp3
      degree_pos := hn
      n_dvd_d := (extensionDegree_properties n hn).1
      d_even := (extensionDegree_properties n hn).2
      s_large := (auxiliaryS_bounds p n hp hp.two_le).1
      s_upper := (auxiliaryS_bounds p n hp hp.two_le).2
      size_pos := groupSize_pos p n hp hn
      smooth_pos := ?_
      rough_pos := ?_
      factorization := ?_
      smooth := ?_
      rough := ?_
      coprime := ?_
      denominator_coprime := parameter_denominator_coprime p n hp hn
      rough_dvd_fiber := ?_
      rough_dvd_s_power := roughPart_dvd_auxiliaryS_power p n hp hn
      lift_coprime := ?_
      small_degree_smooth := ?_
      full_branch_parity := ?_
      volcano_branch_parity := extensionDegree_small_parity n hn
    }
    · unfold S0
      exact smoothPart_pos _ _
    · have hS : 0 < S0 p n := by
        unfold S0
        exact smoothPart_pos _ _
      exact Nat.div_pos (Nat.le_of_dvd (groupSize_pos p n hp hn) (by
        unfold S0
        exact smoothPart_dvd _ _ (groupSize_pos p n hp hn))) hS
    · exact (smoothPart_mul_quotient (groupSize p n) (2 * auxiliaryQ p n)
        (groupSize_pos p n hp hn)).symm
    · exact smoothPart_prime_divisors (groupSize p n) (2 * auxiliaryQ p n)
        (groupSize_pos p n hp hn)
    · intro q hq hqdiv
      exact parameter_rough_prime_above p n q hp hn hq (by
        simpa [roughPart, S0] using hqdiv)
    · exact smooth_quotient_coprime (groupSize p n) (2 * auxiliaryQ p n)
        (groupSize_pos p n hp hn)
    · simpa [fiberGroupSize] using roughPart_dvd_auxiliaryQ_power p n hp hn
    · exact parameter_lift_coprime p n hp hn
    · intro hn4
      exact small_degree_roughPart_eq_one p n hp hn hn4
    · intro hrough hn4
      have hnlarge : 4 < n := by
        by_contra hle
        have := small_degree_roughPart_eq_one p n hp hn (by omega)
        omega
      exact extensionDegree_full_parity n hn hn4 hnlarge
  · intro hrough
    exact precision_lift_exists p n hp hn hrough

end FixedDLP.Prove2Me
