import Solutions.M06a_Window

/-! Inner inversion and transfer from the coefficient window. -/
namespace OddCharCore
open Polynomial
noncomputable section

variable {K : Type*} [Field K] {s d t n : ℕ} {U R A B W : K[X]}

/-- The inverse convolution is read at offset t in each block. -/
def readBand (s d t : ℕ) (P : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (P.natDegree+1),
    monomial i (if i%s < d+2 then P.coeff (i+t) else 0)

theorem readBand_coeff (P : K[X]) (s d t n : ℕ) :
    (readBand s d t P).coeff n = if n%s < d+2 then P.coeff (n+t) else 0 := by
  unfold readBand
  rw [finsetSum_coeff, Finset.sum_eq_single n]
  · simp
  · intro i _ hi
    simp [coeff_monomial, hi]
  · intro hn
    rw [Finset.mem_range] at hn
    simp [coeff_eq_zero_of_natDegree_lt (show P.natDegree < n+t by omega)]

theorem readBand_band (P : K[X]) (s d t : ℕ) : Band s (d+2) (readBand s d t P) := by
  intro n hn
  by_contra h
  exact hn (by rw [readBand_coeff, ite_eq_right h])

private theorem Pivot.isolated (h : Pivot s d t U R)
    (ha : Band s (d+2) A) (hn : n%s < d+2) :
    (R*U*A).coeff (n+t) = A.coeff n := by
  have hl := h.left
  have hr := h.right
  have hd := h.deg
  have dr := h.inv_deg
  have hmul := natDegree_mul_le (p := R) (q := U)
  have hx : (n+t)%s = n%s+t := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : n%s+t < s)]
  have hp : ((R*U-X^t)*A).coeff (n+t) = 0 := by
    by_contra hne
    obtain ⟨i,j,hij,hi,hj⟩ := mul_index hne
    have hj' := ha _ hj
    have hi' := (le_natDegree_of_ne_zero hi).trans (natDegree_sub_le _ _)
    rw [natDegree_X_pow] at hi'
    have he : (i+j%s)%s = n%s+t := by rw [Nat.add_mod_mod, hij, hx]
    have hsmall : i+j%s < s := by
      by_contra! hh
      rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (by omega : i+j%s-s < s)] at he
      omega
    rw [Nat.mod_eq_of_lt hsmall] at he
    obtain ⟨L,H,hL,heq⟩ := h.split
    apply hi
    rw [heq, show L + X^t + X^(t+d+3)*H - X^t = L + X^(t+d+3)*H by ring,
      coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < i),
      coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
  rwa [sub_mul, coeff_sub, coeff_X_pow_mul, sub_eq_zero] at hp

/-- The low residues of B do not meet the shifted reading interval, even
after multiplication by R. -/
theorem Pivot.read (h : Pivot s d t U R) (ha : Band s (d+2) A) (hb : Band s (d+2) B)
    (hn : n%s < d+2) :
    (R*(U*A+B)).coeff (n+t) = A.coeff n := by
  have hz : (R*B).coeff (n+t) = 0 := by
    by_contra hne
    obtain ⟨i,j,hij,hi,hj⟩ := mul_index hne
    have hj' := hb _ hj
    have hi' := (le_natDegree_of_ne_zero hi).trans h.inv_deg
    have hl := h.left
    have hr := h.right
    have he : (i+j%s)%s = (n%s+t)%s := by rw [Nat.add_mod_mod, Nat.mod_add_mod, hij]
    rw [Nat.mod_eq_of_lt (by omega : i+j%s < s), Nat.mod_eq_of_lt (by omega : n%s+t < s)] at he
    omega
  rw [mul_add, ← mul_assoc, coeff_add, hz, add_zero, h.isolated ha hn]

private theorem Pivot.read_shift (h : Pivot s d t U R) (P : K[X])
    (hn : n%s < d+2) :
    (X^(t*s) * readBand s d t P).coeff n = (X^(t*s) * P).coeff (n+t) := by
  have hr := h.right
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases he : t*s ≤ n
  · have he' : (n-t*s)%s = n%s := by
      conv_rhs => rw [← Nat.sub_add_cancel he, Nat.add_mul_mod_self_right]
    rw [ite_eq_left he, ite_eq_left (by omega : t*s ≤ n+t), readBand_coeff, he', ite_eq_left hn,
      show n-t*s+t = n+t-t*s by omega]
  · have he' : n+t < t*s := by
      by_contra! hh
      have hmod : (n+t)%s = n%s+t := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : n%s+t < s)]
      have hsub : (n+t)%s = n+t-t*s := by
        conv_lhs => rw [← Nat.sub_add_cancel hh, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega : n+t-t*s < s)]
      omega
    rw [ite_eq_right he, ite_eq_right (not_le.mpr he')]

/-- Reading at the inner offset only needs coefficients in the given
outer window. This gives equality of the two recovered multipliers there. -/
private theorem Pivot.transfer (h : Pivot s d t U R)
    (ha : Band s (d+2) A) (hb : Band s (d+2) B)
    (hwin : ∀ i, t*s < i+2*s → i < t*s + d*s + 3*s →
      (U*A+B).coeff i = (X^(t*s)*W).coeff i)
    (hl : t*s < n+2*s) (hr : n < t*s+d*s+2*s) :
    A.coeff n = (X^(t*s) * readBand s d t (R*W)).coeff n := by
  by_cases hn : n%s < d+2
  · rw [← h.read ha hb hn, h.read_shift _ hn, mul_left_comm (X^(t*s)),
      coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    have he : i+j = n+t := Finset.mem_antidiagonal.mp hij
    change R.coeff i * (U*A+B).coeff j = R.coeff i * (X^(t*s)*W).coeff j
    by_cases hi : R.coeff i = 0
    · rw [hi, zero_mul, zero_mul]
    have hi' := (le_natDegree_of_ne_zero hi).trans h.inv_deg
    have := h.left
    have := h.right
    rw [hwin j (by omega) (by omega)]
  · have hz : A.coeff n = 0 := by by_contra he; exact hn (ha n he)
    rw [hz, coeff_X_pow_mul']
    split
    next he =>
      have hmod : (n-t*s)%s = n%s := by
        conv_rhs => rw [← Nat.sub_add_cancel he, Nat.add_mul_mod_self_right]
      rw [readBand_coeff, hmod, ite_eq_right hn]
    next => rfl

/-- Only the first d+2 residues survive in the difference after reading
the multiplier. Compare at the translated indices so no division of a
polynomial by a negative power is needed. -/
theorem Pivot.recover (h : Pivot s d t U R)
    (ha : Band s (d+2) A) (hb : Band s (d+2) B) (hw : W.natDegree ≤ d*s)
    (hwin : ∀ i, t*s < i+2*s → i < t*s + d*s + 3*s →
      (U*A+B).coeff i = (X^(t*s)*W).coeff i) :
    ∃ P Q : K[X], Band s (d+2) P ∧ Band s (d+2) Q ∧ W = U*P+Q := by
  let P := readBand s d t (R*W)
  refine ⟨P, W-U*P, readBand_band (R*W) s d t, ?_, by ring⟩
  intro n hn
  have hU := h.u_lt
  have hn' : n < d*s+2*s := by
    by_contra! hbig
    apply hn
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < n), zero_sub,
      neg_eq_zero]
    by_contra hne
    obtain ⟨i,j,hij,hi,hj⟩ := mul_index hne
    have hi' := le_natDegree_of_ne_zero hi
    have hj' := readBand_band (R*W) s d t _ hj
    unfold P at hj
    rw [readBand_coeff, ite_eq_left hj'] at hj
    have hd := (le_natDegree_of_ne_zero hj).trans natDegree_mul_le
    have := h.inv_deg
    have := h.left
    omega
  have he : (U*A).coeff (n+t*s) = (U*P).coeff n := by
    suffices he : (U*A).coeff (n+t*s) = (U*(X^(t*s)*P)).coeff (n+t*s) by
      rwa [mul_left_comm, coeff_X_pow_mul] at he
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    have he : i+j = n+t*s := Finset.mem_antidiagonal.mp hij
    change U.coeff i * A.coeff j = U.coeff i * (X^(t*s)*P).coeff j
    by_cases hi : U.coeff i = 0
    · rw [hi, zero_mul, zero_mul]
    have hi' := le_natDegree_of_ne_zero hi
    rw [h.transfer ha hb hwin (by omega : t*s < j+2*s) (by omega)]
  have hcoeff := hwin (n+t*s) (by omega) (by omega)
  rw [coeff_add, he, coeff_X_pow_mul] at hcoeff
  have hb' : B.coeff (n+t*s) ≠ 0 := by
    rw [coeff_sub, ← hcoeff, add_sub_cancel_left] at hn
    exact hn
  simpa only [Nat.add_mul_mod_self_right] using hb _ hb'

/-- The two levels of inversion use R^s on the folded congruence and R
on the resulting short span. -/
theorem Pivot.decompose {p e : ℕ} [Fact p.Prime] [CharP K p]
    (h : Pivot s d t U R) (hs : s = p^e)
    (ha : Band s (d+2) A) (hb : Band s (d+2) B)
    (da : A.natDegree < s*s) (db : B.natDegree < s*s) (hw : W.natDegree ≤ d*s)
    (hcon : X^(s*s)-X ∣ U*A+B - (U^s-U)*W) :
    ∃ P Q : K[X], Band s (d+2) P ∧ Band s (d+2) Q ∧ W = U*P+Q :=
  h.recover (ha.pow_mul hs R) (hb.pow_mul hs R) hw
    (fun _ hl hr => h.window hs da db hw hcon hl hr)

end
end OddCharCore
