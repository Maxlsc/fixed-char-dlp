import Solutions.M06a_Band

/-! The Kummer indicator on the quadratic field and its folded congruence. -/
namespace OddCharCore
open Polynomial
variable {k K : Type*} [Field k] [Fintype k] [Field K] {s d p e : ℕ}

private theorem field_dvd (ι : k →+* K) (P : K[X]) (hs : 1 < s * s)
    (hc : Fintype.card k = s * s) (h : ∀ x, P.eval (ι x) = 0) :
    X ^ (s*s) - X ∣ P := by
  let M : K[X] := X ^ (s*s) - X
  have hdeg : M.natDegree = s*s := natDegree_X_pow_sub_X hs
  have hm : M.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hs)
  have hne : M ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hdeg
    omega
  have hz : P %ₘ M = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ι.injective
    · intro x
      have he : M.eval (ι x) = 0 := by
        simp only [M, eval_sub, eval_pow, eval_X, ← map_pow, ← hc, FiniteField.pow_card, sub_self]
      rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, he, h, zero_mul, sub_zero]
    · rw [hc, ← hdeg]
      exact natDegree_modByMonic_lt _ hm hne
  exact (modByMonic_eq_zero_iff_dvd hm).mp hz

private theorem indicator (x : k) (hs : Odd s) (hc : Fintype.card k = s*s)
    (h : x ^ ((s*s - 1)/2) ≠ -1) :
    (x ^ ((s+1)/2)) ^ s = x ^ ((s+1)/2) := by
  have hs' := Nat.odd_iff.mp hs
  by_cases hx : x = 0
  · rw [hx, zero_pow (by omega : (s+1)/2 ≠ 0), zero_pow (by omega : s ≠ 0)]
  have hq := Nat.odd_iff.mp (hs.mul hs)
  have hχ : x ^ ((s*s - 1)/2) = 1 := by
    apply (sq_eq_one_iff.mp ?_).resolve_right h
    rw [← pow_mul, show (s*s-1)/2 * 2 = Fintype.card k - 1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  have hmul := congrArg (fun i : ℕ => i * s) (show (s+1)/2 * 2 = s + 1 by omega)
  have he : (s+1)/2 * s = (s*s-1)/2 + (s+1)/2 := by
    rw [mul_right_comm, add_mul, one_mul] at hmul
    omega
  rw [← pow_mul, he, pow_add, hχ, one_mul]

/-- Folding both powers gives a representative of the congruence in the short span.
We use the sign `U^s - U` so that the isolated coefficient has positive sign. -/
theorem indicator_fold [Fact p.Prime] [CharP K p] (ι : k →+* K)
    (hs : s = p ^ e) (ho : Odd s) (hc : Fintype.card k = s*s)
    (hfix : ∀ x : k, (x ^ s) ^ s = x) (hsize : 8*d+40 ≤ s)
    (f : k[X]) (W G U : K[X]) (hu : U = (f.map ι) ^ ((s+1)/2))
    (hU : U.natDegree < 2*s) (hG : G.natDegree ≤ d*s)
    (hmatch : ∀ x : k, f.eval x ^ ((s*s-1)/2) = -1 → W.eval (ι x) = G.eval (ι x ^ s)) :
    ∃ A B : K[X], Band s (d+2) A ∧ Band s (d+2) B ∧
      A.natDegree < s*s ∧ B.natDegree < s*s ∧
      X ^ (s*s) - X ∣ U*A+B - (U^s-U)*W := by
  have hg : G.natDegree < (d+2)*s := by rw [add_mul]; omega
  let V := U.map (iterateFrobenius K p e)
  have hv : V.natDegree ≤ U.natDegree := natDegree_map_le
  have hug : (V*G).natDegree < (d+2)*s := by
    rw [add_mul]
    exact natDegree_mul_le.trans_lt (by omega)
  obtain ⟨A,ha,da,ea⟩ := fold_power (by omega) (by omega) hg
  obtain ⟨B,hb,db,eb⟩ := fold_power (by omega) (by omega) hug
  refine ⟨-A,B,ha.neg,hb,by rwa [natDegree_neg],db,?_⟩
  apply field_dvd ι _ (by nlinarith) hc
  intro x
  have hx : (ι x ^ s) ^ s = ι x := by rw [← map_pow, ← map_pow, hfix]
  have ev : V.eval (ι x ^ s) = U.eval (ι x) ^ s := by
    unfold V
    rw [hs, ← iterateFrobenius_def, eval_map_apply, iterateFrobenius_def]
  rw [eval_sub, eval_add, eval_mul, eval_neg, ea _ hx, eb _ hx, eval_mul,
    ev, eval_mul, eval_sub, eval_pow]
  by_cases he : f.eval x ^ ((s*s-1)/2) = -1
  · rw [hmatch x he]
    ring
  · have hu' : U.eval (ι x) ^ s = U.eval (ι x) := by
      rw [hu, eval_pow, eval_map_apply, ← map_pow, ← map_pow, indicator _ ho hc he]
    rw [hu']
    ring

end OddCharCore
