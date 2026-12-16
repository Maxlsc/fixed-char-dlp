import Solutions.M06a_Band

/-! Reduce a short pair to the first nonzero block in local coordinates. -/
namespace OddCharCore
open Polynomial
variable {K : Type*} [Field K] {s l p e : ℕ} {A B : K[X]}

private theorem first_remainder (ha : Band s l A) (hs : 0 < s) (hl : 0 < l) :
    ∃ P : K[X], P.natDegree < l ∧ X^s ∣ A-P := by
  let P := A %ₘ X^s
  have hd : X^s ∣ A-P := by
    unfold P
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  refine ⟨P,?_,hd⟩
  by_cases hp : P = 0
  · rwa [hp, natDegree_zero]
  have hne : (X : K[X])^s ≠ 1 := by
    intro he
    have := congrArg natDegree he
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  have hdeg : P.natDegree < s := by
    simpa [P] using natDegree_modByMonic_lt A (monic_X_pow s) hne
  have he := X_pow_dvd_iff.mp hd _ hdeg
  rw [coeff_sub, sub_eq_zero] at he
  have hn := ha P.natDegree (he.symm ▸ (show P.coeff P.natDegree ≠ 0 from
    leadingCoeff_ne_zero.mpr hp))
  rwa [Nat.mod_eq_of_lt hdeg] at hn

private theorem drop_block (h : Band s l (X^s*A)) : Band s l A := by
  intro i hi
  have hh := h (i+s) (by rwa [coeff_X_pow_mul])
  simpa only [Nat.add_mod_right] using hh

/-- Remove one complete common block at a time. The order decreases by s
at each step, while its residue stays fixed. -/
private theorem reduce_at_zero (U : K[X]) (hs : 0 < s) (hl : 0 < l)
    (ha : Band s l A) (hb : Band s l B) (hne : U*A+B ≠ 0) :
    ∃ P Q : K[X], P.natDegree < l ∧ Q.natDegree < l ∧ (P ≠ 0 ∨ Q ≠ 0) ∧
      X^((U*A+B).rootMultiplicity 0 % s) ∣ U*P+Q := by
  generalize he : (U*A+B).rootMultiplicity 0 = n
  induction n using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    by_cases hboth : X^s ∣ A ∧ X^s ∣ B
    · obtain ⟨⟨A',rfl⟩,⟨B',rfl⟩⟩ := hboth
      have hprod : U*(X^s*A')+X^s*B' = (U*A'+B')*(X-C 0)^s := by
        rw [map_zero, sub_zero]
        ring
      rw [hprod] at hne he
      have hn := left_ne_zero_of_mul hne
      rw [rootMultiplicity_mul_X_sub_C_pow hn] at he
      rw [← he, Nat.add_mod_right]
      exact ih _ (by omega) (drop_block ha) (drop_block hb) hn rfl
    obtain ⟨P, hP, hAP⟩ := first_remainder ha hs hl
    obtain ⟨Q, hQ, hBQ⟩ := first_remainder hb hs hl
    refine ⟨P,Q,hP,hQ,?_,?_⟩
    · by_contra! hz
      rw [hz.1, sub_zero] at hAP
      rw [hz.2, sub_zero] at hBQ
      exact hboth ⟨hAP,hBQ⟩
    · have h₁ : X^(n%s) ∣ U*A+B := by
        have hd := pow_rootMultiplicity_dvd (U*A+B) 0
        rw [he, map_zero, sub_zero] at hd
        exact (pow_dvd_pow _ (Nat.mod_le n s)).trans hd
      have h₂ : X^(n%s) ∣ U*(A-P)+(B-Q) :=
        (pow_dvd_pow _ (Nat.mod_lt n hs).le).trans
          (dvd_add (dvd_mul_of_dvd_right hAP U) hBQ)
      rw [show U*P+Q = U*A+B-(U*(A-P)+(B-Q)) by ring]
      exact dvd_sub h₁ h₂

theorem taylor_order (P : K[X]) (a x : K) :
    (taylor a P).rootMultiplicity (x-a) = P.rootMultiplicity x := by
  simpa only [map_one, one_mul, sub_add_cancel, taylor_apply] using
    rootMultiplicity_comp_C_mul_X_add_C P 1 a (x-a) isUnit_one

theorem short_pair_bound [Fact p.Prime] [CharP K p] (hs : s = p^e) (ho : Odd s)
    (hl : 0 < l) (f : K[X]) (hf : f.natDegree = 3) (x : K) (hx : f.eval x ≠ 0)
    (ha : Band s l A) (hb : Band s l B) (hne : f^((s+1)/2)*A+B ≠ 0) :
    (f^((s+1)/2)*A+B).rootMultiplicity x % s ≤ 2*l+1 := by
  have hs0 : 0 < s := hs.symm ▸ pow_pos (Fact.out : p.Prime).pos e
  have hn : taylor x (f^((s+1)/2)*A+B) ≠ 0 := (taylor_eq_zero _ _).not.mpr hne
  rw [← taylor_order _ x x, sub_self, map_add, taylor_mul, taylor_pow]
  rw [map_add, taylor_mul, taylor_pow] at hn
  obtain ⟨P,Q,hP,hQ,hpair,hdiv⟩ := reduce_at_zero _ hs0 hl
    (ha.translate hs x) (hb.translate hs x) hn
  refine local_cubic_norm_bound (taylor x f) ((taylor x f)^((s+1)/2)) P Q 0 (f.eval x ^ s)
    (by rwa [natDegree_taylor]) (pow_ne_zero _ hx) hP hQ hpair
    (Nat.mod_lt _ hs0).le ?_ (by simpa only [map_zero, sub_zero] using hdiv)
  have hd : X ∣ taylor x f - C (f.eval x) := by
    rw [X_dvd_iff, coeff_sub, taylor_coeff_zero, coeff_C_zero, sub_self]
  have hpow : (taylor x f - C (f.eval x)) ^ s =
      (taylor x f)^s - C (f.eval x ^ s) := by
    rw [hs, sub_pow_char_pow, map_pow]
  have h2 : (s+1)/2*2 = s+1 := by have := Nat.odd_iff.mp ho; omega
  rw [map_zero, sub_zero, ← pow_mul, h2, pow_succ, ← sub_mul, ← hpow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd s) _

end OddCharCore
