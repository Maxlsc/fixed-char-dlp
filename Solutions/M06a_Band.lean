import Solutions.M06a_Local
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Expand

/-! Residue support, Frobenius substitution and reduction on the quadratic field. -/

namespace OddCharCore
open Polynomial
noncomputable section
variable {K : Type*} [Field K] {s l n : ℕ} {A B : K[X]}

/-- Only the first `l` coefficients of each block of length `s` can occur. -/
def Band (s l : ℕ) (A : K[X]) : Prop := ∀ i, A.coeff i ≠ 0 → i % s < l

theorem mul_index (h : (A * B).coeff n ≠ 0) :
    ∃ i j, i + j = n ∧ A.coeff i ≠ 0 ∧ B.coeff j ≠ 0 := by
  rw [coeff_mul] at h
  obtain ⟨⟨i,j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, j, Finset.mem_antidiagonal.mp hij, (mul_ne_zero_iff.mp hne).1,
    (mul_ne_zero_iff.mp hne).2⟩

theorem Band.map {L : Type*} [Field L] (h : Band s l A) (φ : K →+* L) :
    Band s l (A.map φ) := by
  intro i hi
  exact h _ (fun e => hi (by rw [coeff_map, e, map_zero]))

theorem Band.neg (h : Band s l A) : Band s l (-A) := by
  intro i hi
  exact h _ (fun e => hi (by rw [coeff_neg, e, neg_zero]))

theorem band_sum {ι : Type*} {t : Finset ι} {f : ι → K[X]}
    (h : ∀ i ∈ t, Band s l (f i)) : Band s l (∑ i ∈ t, f i) := by
  intro j hj
  rw [finsetSum_coeff] at hj
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact h i hi j hne

variable {p e : ℕ} [Fact p.Prime] [CharP K p]

theorem pow_index (hs : s = p ^ e) (h : (A ^ s).coeff n ≠ 0) :
    ∃ j, n = j * s ∧ A.coeff j ≠ 0 := by
  subst s
  rw [← map_iterateFrobenius_expand, coeff_map, coeff_expand (pow_pos (Fact.out : p.Prime).pos e)] at h
  split at h
  next hd =>
    exact ⟨_, (Nat.div_mul_cancel hd).symm, fun he => h (by rw [he, map_zero])⟩
  next => simp at h

theorem Band.pow_mul (h : Band s l A) (hs : s = p ^ e) (P : K[X]) :
    Band s l (P ^ s * A) := by
  intro i hi
  obtain ⟨a,b,rfl,ha,hb⟩ := mul_index hi
  obtain ⟨j, rfl, _⟩ := pow_index hs ha
  rw [add_comm, Nat.add_mul_mod_self_right]
  exact h _ hb

theorem Band.translate (h : Band s l A) (hs : s = p ^ e) (ξ : K) :
    Band s l (taylor ξ A) := by
  rw [← A.sum_monomial_eq, Polynomial.sum_def, map_sum]
  apply band_sum
  intro i hi
  have hlo := h i (mem_support_iff.mp hi)
  rw [← C_mul_X_pow_eq_monomial, taylor_mul, taylor_C, taylor_pow,
    show (taylor ξ X) ^ i = (taylor ξ X) ^ (i % s) * ((taylor ξ X) ^ (i / s)) ^ s by
      rw [← _root_.pow_mul, ← pow_add, mul_comm (i / s), Nat.mod_add_div]]
  rw [mul_comm _ (_ ^ s), ← mul_assoc, mul_comm (C _), mul_assoc]
  apply Band.pow_mul _ hs
  intro n hn
  have hd := le_natDegree_of_ne_zero hn
  rw [natDegree_C_mul (mem_support_iff.mp hi), natDegree_pow, natDegree_taylor, natDegree_X,
    mul_one] at hd
  exact (Nat.mod_le _ _).trans_lt (hd.trans_lt hlo)

/-- Fold the two base-s digits of each exponent in the reverse order.
Evaluation at an s²-fixed point then agrees with evaluation at its s-th power. -/
theorem fold_power (hs : 0 < s) (hl : l ≤ s) (hd : A.natDegree < l * s) :
    ∃ B : K[X], Band s l B ∧ B.natDegree < s * s ∧
      ∀ x : K, (x ^ s) ^ s = x → B.eval x = A.eval (x ^ s) := by
  let j (i : ℕ) := i / s + i % s * s
  let F (i : ℕ) := C (A.coeff i) * X ^ j i
  have hbounds (i : ℕ) (hi : i ∈ A.support) : j i % s < l ∧ j i < s * s := by
    have hi' : i / s < l := (Nat.div_lt_iff_lt_mul hs).mpr
      ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans_lt hd)
    refine ⟨by simpa only [j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hi'.trans_le hl)], ?_⟩
    have hle := Nat.mul_le_mul_right s (Nat.succ_le_of_lt (Nat.mod_lt i hs))
    rw [Nat.succ_mul] at hle
    unfold j
    omega
  refine ⟨∑ i ∈ A.support, F i, ?_, ?_, ?_⟩
  · apply band_sum
    intro i hi n hn
    simp only [F, C_mul_X_pow_eq_monomial, coeff_monomial] at hn
    by_cases he : j i = n
    · rw [← he]; exact (hbounds i hi).1
    · simp [he] at hn
  · by_contra! hn
    let B := ∑ i ∈ A.support, F i
    have hb : B ≠ 0 := by
      intro h
      change s * s ≤ B.natDegree at hn
      rw [h, natDegree_zero] at hn
      exact (Nat.not_le_of_gt (Nat.mul_pos hs hs)) hn
    have hh : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hb
    unfold B at hh
    rw [finsetSum_coeff] at hh
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    have hle := le_natDegree_of_ne_zero hne
    have hdeg : (F i).natDegree ≤ j i := by
      unfold F
      exact (natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)
    exact (not_lt_of_ge hn) (hle.trans_lt (hdeg.trans_lt (hbounds i hi).2))
  · intro x hx
    rw [eval_finsetSum]
    conv_rhs => rw [← A.sum_monomial_eq, Polynomial.sum_def, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    have hx' : (x ^ s) ^ i = x ^ j i := by
      conv_lhs => rw [← Nat.mod_add_div i s, pow_add, pow_mul, hx]
      rw [← pow_mul, mul_comm s (i % s), mul_comm, ← pow_add]
    simp only [F, eval_mul, eval_C, eval_pow, eval_X, eval_monomial, hx']
end
end OddCharCore
