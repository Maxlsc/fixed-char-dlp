import Solutions.M06a_Band

/-!
The missing Hasse coefficient gives a gap just before the distinguished cluster.
A single inverse of its unit factor works at both precisions. Taking its s-th
power gives the inverse in the outer variable.
-/
namespace OddCharCore
open Polynomial
variable {K : Type*} [Field K] {s d t p e : ℕ} {U R : K[X]}

/-- Short inverse and degree bounds for the separated coefficient at `t`. -/
structure Pivot (s d t : ℕ) (U R : K[X]) : Prop where
  left : 2*d+6 ≤ t
  right : t+d+3 ≤ s
  inv_deg : R.natDegree ≤ d+2
  deg : U.natDegree + (2*d+6) ≤ s+t
  split : ∃ L H : K[X], L.natDegree + d + 4 ≤ t ∧
    R*U = L + X^t + X^(t+d+3)*H

theorem Pivot.u_lt (h : Pivot s d t U R) : U.natDegree < 2*s := by
  have := h.right
  have := h.deg
  omega

private theorem short_inverse {G : K[X]} (h : G.coeff 0 ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ R H : K[X], R.natDegree < n ∧ R*G = 1 + X^n * H := by
  have hc : IsCoprime G X := (irreducible_X.coprime_iff_not_dvd.mpr
    (fun hd => h (X_dvd_iff.mp hd))).symm
  obtain ⟨A,B,he⟩ := (show IsCoprime G (X^n) from hc.pow_right)
  have hne : (X : K[X])^n ≠ 1 := by
    intro hh
    have hd := congrArg natDegree hh
    rw [natDegree_X_pow, natDegree_one] at hd
    omega
  refine ⟨A %ₘ X^n, -B - (A /ₘ X^n)*G, ?_, ?_⟩
  · simpa using natDegree_modByMonic_lt A (monic_X_pow n) hne
  · rw [modByMonic_eq_sub_mul_div]
    linear_combination he

private theorem hasse_split (hp : 3 ≤ p) (P : K[X])
    (hz : P.coeff (p-2) = 0) (hn : P.coeff (p-1) ≠ 0) :
    ∃ L H : K[X], P = L + X^(p-1)*H ∧ L.natDegree ≤ p-3 ∧ H.coeff 0 ≠ 0 := by
  let L := P %ₘ X^(p-1)
  let H := P /ₘ X^(p-1)
  have he : P = L + X^(p-1)*H := by
    unfold L H
    rw [modByMonic_eq_sub_mul_div, sub_add_cancel]
  have hne : (X : K[X])^(p-1) ≠ 1 := by
    intro h
    have hd := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at hd
    omega
  have hdeg : L.natDegree < p-1 := by
    simpa [L] using natDegree_modByMonic_lt P (monic_X_pow (p-1)) hne
  refine ⟨L,H,he,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases h : i = p-2
    · rw [he, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero] at hz
      rwa [h]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [he, coeff_add, coeff_eq_zero_of_natDegree_lt hdeg, zero_add, coeff_X_pow_mul',
      ite_eq_left le_rfl, Nat.sub_self] at hn
    exact hn

/-- Extract the order at the translated origin before taking powers. -/
theorem simple_origin (f : K[X]) (hf : f ≠ 0) (hs : f.rootMultiplicity 0 ≤ 1) :
    ∃ (δ : ℕ) (g : K[X]), δ ≤ 1 ∧ f = X^δ*g ∧ g.coeff 0 ≠ 0 := by
  have hd := pow_rootMultiplicity_dvd f 0
  rw [map_zero, sub_zero] at hd
  obtain ⟨g,hg⟩ := hd
  refine ⟨_,g,hs,hg,?_⟩
  intro h
  have hle : f.rootMultiplicity 0 + 1 ≤ f.rootMultiplicity 0 := by
    apply (le_rootMultiplicity_iff hf).mpr
    rw [map_zero, sub_zero, pow_succ]
    exact ⟨g /ₘ X, by
      have eq := (modByMonic_eq_zero_iff_dvd monic_X).mpr (X_dvd_iff.mpr h)
      rw [modByMonic_eq_sub_mul_div, sub_eq_zero] at eq
      rw [mul_assoc, ← eq, ← hg]⟩
  omega

private theorem gap_bounds (hp : p.Prime) (hp3 : 3 ≤ p) (he : 2 ≤ e)
    (hs : s = p^e) (hd : (4*d+16)*p ≤ s) :
    let r := s / p
    let a := (r+1)/2
    let b := (p-1)*r
    let D := 3*(p-1)/2
    (p-3)*r + 3*a + (2*d+6) ≤ b ∧ D*r + 3*a + (2*d+6) ≤ s+b ∧
      b+a+d+3 ≤ s ∧ (s+1)/2 = a + (p-1)/2*r := by
  dsimp only
  have hsr : p * (s/p) = s := Nat.mul_div_cancel' (hs ▸ dvd_pow_self p (by omega))
  have hr : 4*d+16 ≤ s/p := (Nat.le_div_iff_mul_le hp.pos).mpr hd
  have hodd := hp.odd_of_ne_two (by omega)
  have hro : (s/p) % 2 = 1 := by
    rw [hs, (support_odd_power_parameters p e hp3 he hodd).1]
    exact Nat.odd_iff.mp (support_odd_power_parameters p e hp3 he hodd).2.2
  have hb : (p-1)*(s/p) + s/p = s := by
    rw [← Nat.succ_mul, show (p-1).succ = p by omega, hsr]
  have hhalf : 2*((p-1)/2*(s/p)) = (p-1)*(s/p) := by
    rw [← mul_assoc, show 2*((p-1)/2) = p-1 by have := Nat.odd_iff.mp hodd; omega]
  obtain ⟨_,_,_,h₁,h₂⟩ := support_gap_prime_power p e hp hp3 he
  rw [← hs] at h₁ h₂
  have h1 : (p : ℤ) - 1 = ↑(p-1 : ℕ) := by omega
  have h3 : (p : ℤ) - 3 = ↑(p-3 : ℕ) := by omega
  rw [h1, mul_assoc 2, ← Int.natCast_mul, ← Int.natCast_mul] at h₁
  rw [h1, h3, mul_assoc 2, ← Int.natCast_mul, ← Int.natCast_mul] at h₂
  omega

/-- Construct the inverse after the Hasse shift. The factor beginning at
`X^(p-1)` includes all later clusters, which do not affect the short inverse. -/
theorem cubic_pivot [Fact p.Prime] [CharP K p]
    (hp3 : 3 ≤ p) (he : 2 ≤ e) (hs : s = p^e) (hd : (4*d+16)*p ≤ s)
    (f : K[X]) (hf : f.natDegree = 3)
    (hz : (f ^ ((p-1)/2)).coeff (p-2) = 0) (hn : (f ^ ((p-1)/2)).coeff (p-1) ≠ 0)
    (δ : ℕ) (g : K[X]) (hδ : δ ≤ 1) (hfg : f = X^δ*g) (hg : g.coeff 0 ≠ 0) :
    ∃ t R, Pivot s d t (f ^ ((s+1)/2)) R := by
  let r := s/p
  let a := (r+1)/2
  let b := (p-1)*r
  let t := b + δ*a
  have hp : Nat.Prime p := Fact.out
  have hr : r = p^(e-1) := by
    rw [show r = p^e / p by rw [← hs]]
    exact (support_odd_power_parameters p e hp3 he (hp.odd_of_ne_two (by omega))).1
  obtain ⟨hlo,hhi,hend,heq⟩ := gap_bounds hp hp3 he hs hd
  change (p-3)*r + 3*a + (2*d+6) ≤ b at hlo
  change 3*(p-1)/2*r + 3*a + (2*d+6) ≤ s+b at hhi
  change b + a + d + 3 ≤ s at hend
  change (s+1)/2 = a+(p-1)/2*r at heq
  have hda : δ*a ≤ a := by simpa using Nat.mul_le_mul_right a hδ
  have ht : b ≤ t := Nat.le_add_right _ _
  have ht' : t ≤ b+a := Nat.add_le_add_left hda _
  obtain ⟨L,H,hsplit,hL,hH⟩ := hasse_split hp3 _ hz hn
  have hunit : (g^a * H^r).coeff 0 ≠ 0 := by
    change constantCoeff (g^a * H^r) ≠ 0
    rw [map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hH)
  obtain ⟨R,T,hR,hRT⟩ := short_inverse hunit (d+3) (by omega)
  have hu : f ^ ((s+1)/2) = f^a * L^r + X^t * (g^a * H^r) := by
    rw [heq, pow_add, pow_mul, hsplit]
    have hadd : (L + X^(p-1)*H)^r = L^r + (X^(p-1)*H)^r := by
      rw [hr, add_pow_char_pow]
    change f^a * (L + X^(p-1)*H)^r = _
    rw [hadd, mul_add, mul_pow, ← pow_mul, hfg, mul_pow, ← pow_mul]
    unfold t b
    rw [pow_add]
    ring
  refine ⟨t,R,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hD : 3*(p-1)/2 = 3*((p-1)/2) := by omega
    rw [natDegree_pow, hf, heq, add_mul, mul_right_comm ((p-1)/2), mul_comm ((p-1)/2) 3,
      ← hD]
    omega
  · refine ⟨R*(f^a * L^r),T,?_,?_⟩
    · have hdL := Nat.mul_le_mul_right r hL
      have hmul := natDegree_mul_le (p := R) (q := f^a * L^r)
      have hmul' := natDegree_mul_le (p := f^a) (q := L^r)
      rw [natDegree_pow, natDegree_pow, hf, mul_comm r] at hmul'
      omega
    · rw [hu, mul_add, mul_left_comm R (X^t), hRT,
        show t+d+3 = t+(d+3) by omega, pow_add]
      ring

end OddCharCore
