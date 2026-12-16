import Solutions.M04a_Count

namespace FixedDLP.Prove2Me.M04a

open FixedDLP Polynomial

variable {K : Type} [Field K]

/-- In a product A B^p the second factor has exponents divisible by p.
For a coefficient at index pk + p - 1, only index p - 1 of A can
contribute when its degree is below 2p - 1. -/
private lemma coeff_vanish {p : ℕ} (hp : p.Prime) [CharP K p]
    (A B : K[X]) (ha : A.natDegree < 2 * p - 1)
    (hz : A.coeff (p - 1) = 0) (k : ℕ) :
    (A * B ^ p).coeff (p * k + (p - 1)) = 0 := by
  let _ : ExpChar K p := ExpChar.prime hp
  rw [← map_frobenius_expand, map_expand, coeff_mul]
  refine Finset.sum_eq_zero fun ⟨i,j⟩ hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  simp only at hij ⊢
  rw [coeff_expand hp.pos]
  split_ifs with hj
  · by_cases hi : A.natDegree < i
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    have hmod : p ∣ i + 1 := by
      have he : i + 1 + j = p * (k + 1) := by
        rw [Nat.mul_succ]
        have := hp.pos
        omega
      apply (Nat.dvd_add_iff_left hj).mpr
      rw [he]
      exact dvd_mul_right _ _
    obtain ⟨r, hr⟩ := hmod
    have hr1 : r = 1 := by
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr
      by_contra h
      have := Nat.mul_le_mul_left p (show 2 ≤ r by omega)
      omega
    have he : i = p - 1 := by rw [hr1, mul_one] at hr; omega
    rw [he, hz, zero_mul]
  · rw [mul_zero]

variable [Fintype K]

/-- Below degree 2(q-1), a polynomial with zero (q-1)-st coefficient
sums to zero over the field. -/
private lemma sum_vanish (g : K[X]) (hd : g.natDegree < 2 * (Fintype.card K - 1))
    (hz : g.coeff (Fintype.card K - 1) = 0) : ∑ x : K, g.eval x = 0 := by
  let r := Fintype.card K - 1
  simp_rw [eval_eq_sum_range' hd]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.mul_sum]
  have hi' : i < 2 * r := Finset.mem_range.mp hi
  rcases lt_trichotomy i r with h | h | h
  · rw [FiniteField.sum_pow_lt_card_sub_one K i h, mul_zero]
  · rw [h, hz, zero_mul]
  · have he : ∀ x : K, x ^ i = x ^ (i - r) := by
      intro x
      by_cases hx : x = 0
      · rw [hx, zero_pow (by omega), zero_pow (by omega)]
      · calc
          x ^ i = x ^ (i - r + r) := by rw [Nat.sub_add_cancel h.le]
          _ = x ^ (i - r) := by
            rw [pow_add, FiniteField.pow_card_sub_one_eq_one x hx, mul_one]
    simp_rw [he]
    rw [FiniteField.sum_pow_lt_card_sub_one K (i - r) (show i - r < r by omega), mul_zero]

omit [Fintype K] in
private lemma degree_bound (E : CubicModel K) {b : ℕ} (hb : 1 < b) :
    (E.polynomial ^ ((b - 1) / 2)).natDegree < 2 * (b - 1) := by
  have hf : E.polynomial.natDegree ≤ 3 := by
    unfold CubicModel.polynomial
    compute_degree!
  exact lt_of_le_of_lt natDegree_pow_le
    ((Nat.mul_le_mul_left ((b - 1) / 2) hf).trans_lt (by omega))

/-- The character sum equals the negative Frobenius trace. Vanishing
of the Hasse coefficient would make this sum zero in characteristic p. -/
theorem ordinary [DecidableEq K] {p : ℕ} (hp : p.Prime) [CharP K p] (hp3 : 3 ≤ p)
    (hK : ringChar K ≠ 2) (E : CubicModel K)
    (ht : ¬ (p : ℤ) ∣ E.curve.frobeniusTrace) : E.Ordinary p := by
  intro hz
  obtain ⟨e, -, he⟩ := FiniteField.card K p
  let q := Fintype.card K
  let d := p ^ ((e : ℕ) - 1)
  have hqd : q = p * d := by
    rw [show q = _ from he, ← pow_succ', Nat.sub_add_cancel e.pos]
  have ho := hp.odd_of_ne_two (by omega)
  have hd : 2 * ((d - 1) / 2) = d - 1 := by
    obtain ⟨j,hj⟩ : Odd d := ho.pow
    omega
  have hidx : q - 1 = p * (d - 1) + (p - 1) := by
    have hpd : p ≤ p * d := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hexp : (q - 1) / 2 = (p - 1) / 2 + (d - 1) / 2 * p := by
    have hd' := congrArg (p * ·) hd
    rw [mul_left_comm, mul_comm p] at hd'
    obtain ⟨k, hk⟩ := ho
    omega
  have hzero : (E.polynomial ^ ((q - 1) / 2)).coeff (q - 1) = 0 := by
    rw [hexp, pow_add, pow_mul, hidx]
    apply coeff_vanish hp _ _ _ hz
    exact (degree_bound E hp.one_lt).trans_le (by omega)
  have hs := sum_vanish _ (degree_bound E Fintype.one_lt_card) hzero
  have hodd := FiniteField.odd_card_of_char_ne_two hK
  apply ht
  rw [← CharP.intCast_eq_zero_iff K p, trace_sum hK, Int.cast_neg, Int.cast_sum]
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hK,
    show Fintype.card K / 2 = (Fintype.card K - 1) / 2 by omega, ← eval_pow]
  rw [hs, neg_zero]

end FixedDLP.Prove2Me.M04a
