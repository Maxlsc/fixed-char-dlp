import Solutions.M06a_Pivot

/-! Outer inversion. Control the quotient of the indicator congruence by
degree, so that replacing `X^(s*s)` by `X` does not change the window. -/
namespace OddCharCore
open Polynomial
variable {K : Type*} [Field K] {s d t p e : ℕ} {A B U W R : K[X]}

private theorem coeff_of_congruence {P Q : K[X]} {q n : ℕ}
    (hq : 1 < q) (hd : X^q-X ∣ P-Q) (hP : P.natDegree < q+n-1)
    (hQ : Q.natDegree < q+n-1) (hn : n < q) :
    P.coeff n = Q.coeff n := by
  obtain ⟨H, he⟩ := hd
  by_cases hh : H = 0
  · rw [hh, mul_zero, sub_eq_zero] at he
    rw [he]
  have hm : (X^q-X : K[X]) ≠ 0 := by
    intro h
    have hdeg := natDegree_X_pow_sub_X (R := K) hq
    rw [h, natDegree_zero] at hdeg
    omega
  have hdeg := natDegree_sub_le P Q
  rw [he, natDegree_mul hm hh, natDegree_X_pow_sub_X hq] at hdeg
  have hz : (X*H).coeff n = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X]; omega)
  rw [← sub_eq_zero, ← coeff_sub, he, sub_mul, coeff_sub, hz, sub_zero, coeff_X_pow_mul',
    ite_eq_right (by omega)]

private theorem Pivot.degree_bounds (h : Pivot s d t U R)
    (ha : A.natDegree < s*s) (hb : B.natDegree < s*s) (hw : W.natDegree ≤ d*s) :
    (R^s * (U*A+B)).natDegree + 2*s < s*s + t*s ∧
    ((R*U)^s * W).natDegree + 2*s < s*s + t*s ∧
    (R^s * (U*W)).natDegree + 2*s < t*s := by
  have hU := h.u_lt
  have hR : (R^s).natDegree ≤ d*s+2*s := by
    rw [natDegree_pow, mul_comm, ← add_mul]
    exact Nat.mul_le_mul_right s h.inv_deg
  have ht := Nat.mul_le_mul_right s h.left
  rw [add_mul, mul_assoc] at ht
  have h1 : (U*A+B).natDegree < s*s + 2*s := by
    apply natDegree_add_le _ _ |>.trans_lt
    have := natDegree_mul_le (p := U) (q := A)
    omega
  have h2 : (R*U).natDegree + d + 4 ≤ s+t := by
    have := h.deg
    have := h.inv_deg
    have := natDegree_mul_le (p := R) (q := U)
    omega
  have h3 := Nat.mul_le_mul_right s h2
  rw [add_mul, add_mul, add_mul, mul_comm (R*U).natDegree, ← natDegree_pow] at h3
  refine ⟨?_,?_,?_⟩
  · have := natDegree_mul_le (p := R^s) (q := U*A+B)
    omega
  · have := natDegree_mul_le (p := (R*U)^s) (q := W)
    omega
  · have := natDegree_mul_le (p := R^s) (q := U*W)
    have := natDegree_mul_le (p := U) (q := W)
    omega

variable [Fact p.Prime] [CharP K p]

private theorem Pivot.central (h : Pivot s d t U R) (hs : s = p^e)
    (hw : W.natDegree ≤ d*s) {n : ℕ} (hl : t*s < n+2*s)
    (hr : n < t*s + d*s + 3*s) :
    ((R*U)^s * W).coeff n = (X^(t*s) * W).coeff n := by
  obtain ⟨L,H,hL,he⟩ := h.split
  have hadd (P Q : K[X]) : (P+Q)^s = P^s + Q^s := by rw [hs, add_pow_char_pow]
  have hlow : (L^s * W).coeff n = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have hh := Nat.mul_le_mul_right s hL
    rw [add_mul, add_mul] at hh
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow, mul_comm]
    omega
  have hr' : n < (t+d+3)*s := by rwa [add_mul, add_mul]
  rw [he, hadd, hadd, mul_pow, ← pow_mul, ← pow_mul, add_mul, add_mul, mul_assoc,
    coeff_add, coeff_add, hlow, zero_add, coeff_X_pow_mul' (H^s * W),
    ite_eq_right (not_le.mpr hr'), add_zero]

/-- After the outer inversion the entire copy of W is visible. The asymmetric
margins suffice because the next convolution reads only forward by t and
backward by less than 2s. -/
theorem Pivot.window (h : Pivot s d t U R) (hs : s = p^e)
    (ha : A.natDegree < s*s) (hb : B.natDegree < s*s) (hw : W.natDegree ≤ d*s)
    (hcon : X^(s*s)-X ∣ U*A+B - (U^s-U)*W)
    {n : ℕ} (hl : t*s < n+2*s) (hr : n < t*s + d*s + 3*s) :
    (U*(R^s*A) + R^s*B).coeff n = (X^(t*s) * W).coeff n := by
  have hq : 1 < s*s := by
    have := h.left
    have := h.right
    nlinarith
  have hn : n < s*s := by
    have := Nat.mul_le_mul_right s h.right
    rw [add_mul, add_mul] at this
    omega
  have hc : X^(s*s)-X ∣ R^s*(U*A+B) - ((R*U)^s*W - R^s*(U*W)) := by
    rw [mul_pow, show R^s * U^s * W - R^s*(U*W) = R^s*((U^s-U)*W) by ring,
      ← mul_sub]
    exact dvd_mul_of_dvd_right hcon _
  obtain ⟨ha',hb',hc'⟩ := h.degree_bounds ha hb hw
  have hv := coeff_of_congruence hq hc (n := n) (by omega)
    ((natDegree_sub_le _ _).trans_lt (by omega)) hn
  rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (show (R^s * (U*W)).natDegree < n by omega),
    sub_zero, h.central hs hw hl hr] at hv
  rwa [mul_left_comm U, ← mul_add]

end OddCharCore
