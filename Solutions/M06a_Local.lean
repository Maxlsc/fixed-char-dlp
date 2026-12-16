import Solutions.M06a_Algebra
import Mathlib.Algebra.Polynomial.RingDivision

set_option maxHeartbeats 1000000

namespace OddCharCore

open Polynomial

/-- The cubic norm bounds the residual local order of a short pair. -/
theorem local_cubic_norm_bound {K : Type*} [Field K]
    {ell s r : ℕ} (f U P Q : K[X]) (xi a : K)
    (hf : f.natDegree = 3) (ha : a ≠ 0)
    (hP : P.natDegree < ell) (hQ : Q.natDegree < ell)
    (hne : P ≠ 0 ∨ Q ≠ 0) (hrs : r ≤ s)
    (hquad : (X - C xi)^s ∣ U^2 - C a * f)
    (hdiv : (X - C xi)^r ∣ U * P + Q) :
    r ≤ 2 * ell + 1 := by
  let N : K[X] := Q^2 - C a * f * P^2
  let L : K[X] := X - C xi
  have hnorm : (X - C xi)^r ∣ N := by
    have hleft : (X - C xi)^r ∣ (U * P + Q) * (Q - U * P) := by
      exact dvd_mul_of_dvd_left hdiv _
    have hquad' : (X - C xi)^r ∣ U^2 - C a * f :=
      (pow_dvd_pow _ hrs).trans hquad
    have hright : (X - C xi)^r ∣ (U^2 - C a * f) * P^2 :=
      dvd_mul_of_dvd_left hquad' _
    have heq : (U * P + Q) * (Q - U * P) + (U^2 - C a * f) * P^2 = N := by
      dsimp [N]
      ring
    rw [← heq]
    exact dvd_add hleft hright
  have hN : N ≠ 0 := by
    intro hz
    by_cases hP0 : P = 0
    · have hQ0 : Q ≠ 0 := by
        rcases hne with hp | hq
        · contradiction
        · exact hq
      dsimp [N] at hz
      rw [hP0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at hz
      exact (pow_ne_zero 2 hQ0) hz
    · have hscale : C a * f * P ^ 2 ≠ 0 := by
        have hfne : f ≠ 0 := by
          intro h
          rw [h, natDegree_zero] at hf
          omega
        exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha) hfne)
          (pow_ne_zero 2 hP0)
      have hz' : Q ^ 2 = C a * f * P ^ 2 := by
        dsimp [N] at hz
        exact sub_eq_zero.mp hz
      have hleftdeg : (Q ^ 2).natDegree = 2 * Q.natDegree := by
        by_cases hQ0 : Q = 0
        · simp [hQ0]
        · rw [natDegree_pow]
      have hfne : f ≠ 0 := by
        intro h
        rw [h, natDegree_zero] at hf
        omega
      have hrightdeg : (C a * f * P ^ 2).natDegree = 3 + 2 * P.natDegree := by
        rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr ha) hfne) (pow_ne_zero 2 hP0),
          natDegree_mul (C_ne_zero.mpr ha) hfne, natDegree_C, hf, natDegree_pow]
      have hdeg := congrArg natDegree hz'
      rw [hleftdeg, hrightdeg] at hdeg
      omega
  have hdegree : N.natDegree ≤ 2 * ell + 1 := by
    dsimp [N]
    have hqdeg : (Q ^ 2).natDegree ≤ 2 * ell := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · rw [natDegree_pow]
        omega
    have hterm : (C a * f * P ^ 2).natDegree ≤ 2 * ell + 1 := by
      by_cases hP0 : P = 0
      · simp [hP0]
      · have hfne : f ≠ 0 := by
          intro h
          rw [h, natDegree_zero] at hf
          omega
        rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr ha) hfne) (pow_ne_zero 2 hP0),
          natDegree_mul (C_ne_zero.mpr ha) hfne, natDegree_C, hf, natDegree_pow]
        omega
    exact (natDegree_sub_le _ _).trans (max_le (by omega) hterm)
  have hmul := natDegree_le_of_dvd hnorm hN
  have hpowdeg : ((X - C xi)^r).natDegree = r := by
    rw [natDegree_pow, natDegree_X_sub_C]
    simp
  rw [hpowdeg] at hmul
  exact hmul.trans hdegree

end OddCharCore
