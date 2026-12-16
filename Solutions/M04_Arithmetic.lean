import Definitions.Def_FixedDLP_Parameters

namespace FixedDLP.Prove2Me

open FixedDLP

theorem m04_degree_gt_four {p n : Nat} (P : ParameterFacts p n)
    (hL : 1 < roughPart p n) : 4 < n := by
  by_contra h
  have hn : n ≤ 4 := by omega
  have hrough := P.small_degree_smooth hn
  omega

theorem m04_extension_degree_ge_six {p n : Nat} (P : ParameterFacts p n)
    (hL : 1 < roughPart p n) : 6 ≤ extensionDegree n := by
  have hn := m04_degree_gt_four P hL
  have hnd : n ≤ extensionDegree n :=
    Nat.le_of_dvd (by have := extensionDegree_ge_four n; omega) P.n_dvd_d
  obtain ⟨k, hk⟩ := P.d_even
  omega

theorem m04_q_sub_one_coprime {p n : Nat} (P : ParameterFacts p n) :
    Nat.Coprime (roughPart p n) (auxiliaryQ p n - 1) := by
  apply Nat.Coprime.of_dvd_right ?_ P.denominator_coprime
  have hdiv : auxiliaryQ p n - 1 ∣ auxiliaryQ p n ^ 2 - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow (auxiliaryQ p n) 1 2
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨2 * auxiliaryQ p n * k, ?_⟩
  rw [hk]
  ring

theorem m04_denominator_cancelled {p n : Nat} (P : ParameterFacts p n) :
    auxiliaryQ p n - 1 ∣ fiberGroupSize p n / roughPart p n := by
  apply denominator_cancellation (auxiliaryQ p n) (extensionDegree n)
    (roughPart p n) (m04_q_sub_one_coprime P)
  simpa [fiberGroupSize] using P.rough_dvd_fiber

end FixedDLP.Prove2Me
