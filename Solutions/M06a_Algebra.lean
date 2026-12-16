import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Core algebraic checks. The binomial statement is uniform in the prime.
Integer support bounds are stated after clearing the halves.
The centered-digit statement explicitly bounds the digits being shifted.
-/
namespace OddCharCore

open Polynomial

/-- The relevant special case of Lucas vanishing. -/
theorem lucas_upper_tail (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (j : ℕ) (hj : j ≤ 3 * (p - 1) / 2) (hjp : p ≤ j) :
    Nat.choose j (p - 1) % p = 0 ∧ Nat.choose j (p - 2) % p = 0 := by
  constructor
  · apply Nat.mod_eq_zero_of_dvd
    apply hp.dvd_choose (by omega) (by omega) hjp
  · apply Nat.mod_eq_zero_of_dvd
    apply hp.dvd_choose (by omega) (by omega) hjp

/-- Exact support identities, with all halves cleared. -/
theorem support_endpoints (p r a D : ℤ) (hD : 2 * D = 3 * (p - 1))
    (ha : 2 * a = r + 1) :
    2 * (D * r - p * r + 3 * a) = p * r + 3 ∧
    2 * ((p - 3) * r + 3 * a) = (2 * p - 3) * r + 3 := by
  have hDr := congrArg (fun x : ℤ => x * r) hD
  constructor <;> nlinarith

/-- Both clusters leave the stated gap. The conclusion uses doubled integers. -/
theorem support_gap (p r a D : ℤ) (hp : 3 ≤ p) (hr : 3 ≤ r)
    (hD : 2 * D = 3 * (p - 1)) (ha : 2 * a = r + 1) :
    2 * (D * r - p * r + 3 * a) ≤ 2 * (p - 1) * r - (r - 4) ∧
    2 * ((p - 3) * r + 3 * a) ≤ 2 * (p - 1) * r - (r - 4) := by
  obtain ⟨h₁, h₂⟩ := support_endpoints p r a D hD ha
  constructor
  · have hpr : 0 ≤ (p - 3) * r := mul_nonneg (by omega) (by omega)
    nlinarith
  · nlinarith

/-- Removing a coprime denominator preserves divisibility by `q-1`. -/
theorem denominator_vanishing (q d L : ℕ)
    (hc : Nat.Coprime L (q - 1)) (hL : L ∣ q ^ d - 1) :
    q - 1 ∣ (q ^ d - 1) / L := by
  have hdiv : q - 1 ∣ q ^ d - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow q 1 d
  have hm : L * ((q ^ d - 1) / L) = q ^ d - 1 := Nat.mul_div_cancel' hL
  exact hc.symm.dvd_of_dvd_mul_left (hm.symm ▸ hdiv)

/-- Centering any digit in `[-E,E]` is carry-safe with strict margins. -/
theorem centered_digit (s E x : ℤ) (_hE : 0 ≤ E) (hs : 4 * E + 3 ≤ s)
    (ho : s % 2 = 1) (hx : -E ≤ x ∧ x ≤ E) :
    E < (s - 1) / 2 + x ∧ (s - 1) / 2 + x < s - E - 1 := by
  omega

/-- A first-order binomial expansion is exact at square-zero precision. -/
theorem square_zero_binomial {R : Type*} [CommRing R]
    (x ε : R) (hε : ε * ε = 0) (n : ℕ) :
    (x + ε) ^ n = x ^ n + (n : R) * x ^ (n - 1) * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; simp
    · rw [pow_succ, ih]
      have hh : x ^ (n - 1) * x = x ^ n := by
        rw [← pow_succ]; congr 1; omega
      push_cast
      calc
        (x ^ n + (n : R) * x ^ (n - 1) * ε) * (x + ε) =
            x ^ n * x + x ^ n * ε + (n : R) * (x ^ (n - 1) * x) * ε +
              (n : R) * x ^ (n - 1) * (ε * ε) := by ring
        _ = x ^ n * x + ((n : R) + 1) * x ^ n * ε := by rw [hε, hh]; ring
        _ = _ := by rw [pow_succ]

end OddCharCore

namespace OddCharCore

/-- Coefficient of a shifted polynomial given its finite coefficient array. -/
def shiftCoeff {R : Type*} [CommRing R] (D : ℕ) (c : ℕ → R) (τ : R) (k : ℕ) : R :=
  ∑ j ∈ Finset.range (D + 1), c j * (Nat.choose j k : R) * τ ^ (j - k)

private theorem cast_choose_zero {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (j k : ℕ) (h : Nat.choose j k % p = 0) : (Nat.choose j k : R) = 0 := by
  exact (CharP.cast_eq_zero_iff R p _).2 (Nat.dvd_of_mod_eq_zero h)

/-- Exact invariance of the Hasse coefficient indexed by `p-1`. -/
theorem hasse_shift_invariant {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (hp : p.Prime) (hp3 : 3 ≤ p) (c : ℕ → R) (τ : R) :
    shiftCoeff (3 * (p - 1) / 2) c τ (p - 1) = c (p - 1) := by
  unfold shiftCoeff
  rw [Finset.sum_eq_single (p - 1)]
  · simp
  · intro j hj hne
    have hjb : j ≤ 3 * (p - 1) / 2 := by simpa using hj
    by_cases hsmall : j < p - 1
    · simp [Nat.choose_eq_zero_of_lt hsmall]
    · have hjp : p ≤ j := by omega
      rw [cast_choose_zero p j (p - 1) (lucas_upper_tail p hp hp3 j hjb hjp).1]
      ring
  · intro h
    have hm : p - 1 ∈ Finset.range (3 * (p - 1) / 2 + 1) := by
      simp only [Finset.mem_range]; omega
    exact False.elim (h hm)

/-- Exact affine coefficient formula, including the Lucas-killed terms above `p`. -/
theorem hasse_shift_linear {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (hp : p.Prime) (hp3 : 3 ≤ p) (c : ℕ → R) (τ : R) :
    shiftCoeff (3 * (p - 1) / 2) c τ (p - 2) = c (p - 2) - c (p - 1) * τ := by
  unfold shiftCoeff
  have hsum := Finset.sum_eq_add (s := Finset.range (3 * (p - 1) / 2 + 1))
    (f := fun j => c j * (Nat.choose j (p - 2) : R) * τ ^ (j - (p - 2)))
    (p - 2) (p - 1) (by omega)
  rw [hsum]
  · have hchoose : Nat.choose (p - 1) (p - 2) = p - 1 := by
      have h : p - 1 = (p - 2) + 1 := by omega
      rw [h, Nat.choose_succ_self_right]
    have hcast : (p - 1 : ℕ) = p - 1 := rfl
    have hcastneg : ((p - 1 : ℕ) : R) = -1 := by
      have hzero : (p : R) = 0 := CharP.cast_eq_zero R p
      have heq : (p - 1 : ℕ) + 1 = p := by omega
      have hc := congrArg (fun n : ℕ => (n : R)) heq
      push_cast at hc
      rw [hzero] at hc
      linear_combination hc
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, hchoose]
    have hsub : p - 1 - (p - 2) = 1 := by omega
    rw [hsub, pow_one, hcastneg]
    ring
  · intro j hj hne
    have hjb : j ≤ 3 * (p - 1) / 2 := by simpa using hj
    by_cases hsmall : j < p - 2
    · simp [Nat.choose_eq_zero_of_lt hsmall]
    · have hjp : p ≤ j := by omega
      rw [cast_choose_zero p j (p - 2) (lucas_upper_tail p hp hp3 j hjb hjp).2]
      ring
  · intro h
    have hm : p - 2 ∈ Finset.range (3 * (p - 1) / 2 + 1) := by simp only [Finset.mem_range]; omega
    exact False.elim (h hm)
  · intro h
    have hm : p - 1 ∈ Finset.range (3 * (p - 1) / 2 + 1) := by simp only [Finset.mem_range]; omega
    exact False.elim (h hm)

/-- The unique zero of the affine coefficient over a field. -/
theorem unique_vanishing {K : Type*} [Field K] (A B : K) (hB : B ≠ 0) :
    ∃! τ : K, A - B * τ = 0 := by
  refine ⟨A / B, ?_, ?_⟩
  · field_simp; ring
  · intro τ hτ
    apply (eq_div_iff hB).2
    linear_combination -hτ

end OddCharCore

namespace OddCharCore

/-- Newton correction at square-zero precision. -/
theorem hensel_square_zero {R : Type*} [CommRing R] (s A b : R) (d : ℕ)
    (hA : A * A = 0) (hroot : s ^ d = 1 + A)
    (hinv : (d : R) * s ^ (d - 1) * b = 1) :
    (s - A * b) ^ d = 1 := by
  have hz : (-A * b) * (-A * b) = 0 := by
    calc
      (-A * b) * (-A * b) = (A * A) * (b * b) := by ring
      _ = 0 := by rw [hA]; ring
  have hh := square_zero_binomial s (-A * b) hz d
  rw [show s + -A * b = s - A * b by ring] at hh
  rw [hh, hroot]
  calc
    1 + A + (d : R) * s ^ (d - 1) * (-A * b) =
      1 + A - A * ((d : R) * s ^ (d - 1) * b) := by ring
    _ = 1 := by rw [hinv]; ring

/-- The lift at precision `L²`, with explicit reduction and unit conclusions. -/
theorem extra_precision_lift_positive (s d L : ℕ) (hsd : L ∣ s ^ d - 1)
    (hs : 0 < s) (hc : Nat.Coprime L (d * s * ((s ^ d - 1) / L))) :
    ∃ u b : ZMod (L ^ 2),
      u = (s : ZMod (L ^ 2)) - ((s ^ d - 1 : ℕ) : ZMod (L ^ 2)) * b ∧
      u ^ d = 1 ∧ IsUnit u ∧
      ((d : ZMod (L ^ 2)) * (s : ZMod (L ^ 2)) ^ (d - 1)) * b = 1 := by
  have hcds : Nat.Coprime L (d * s) := (Nat.coprime_mul_iff_right.mp hc).1
  have hcd : Nat.Coprime L d := (Nat.coprime_mul_iff_right.mp hcds).1
  have hcs : Nat.Coprime L s := (Nat.coprime_mul_iff_right.mp hcds).2
  have hcp : Nat.Coprime (d * s ^ (d - 1)) (L ^ 2) :=
    (hcd.symm.mul_left (hcs.symm.pow_left (d - 1))).pow_right 2
  have hu : IsUnit ((d : ZMod (L ^ 2)) * (s : ZMod (L ^ 2)) ^ (d - 1)) := by
    have hu' := (ZMod.isUnit_iff_coprime (d * s ^ (d - 1)) (L ^ 2)).2 hcp
    simpa using hu'
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  let A : ZMod (L ^ 2) := ((s ^ d - 1 : ℕ) : ZMod (L ^ 2))
  have hA : A * A = 0 := by
    obtain ⟨k, hk⟩ := hsd
    dsimp [A]
    rw [hk]
    push_cast
    calc
      (L : ZMod (L ^ 2)) * k * ((L : ZMod (L ^ 2)) * k) =
        ((L ^ 2 : ℕ) : ZMod (L ^ 2)) * (k * k) := by push_cast; ring
      _ = 0 := by rw [ZMod.natCast_self]; ring
  have hsdp : 1 ≤ s ^ d := Nat.one_le_pow d s hs
  have hroot : (s : ZMod (L ^ 2)) ^ d = 1 + A := by
    have hh : s ^ d = 1 + (s ^ d - 1) := by omega
    have hh' := congrArg (fun n : ℕ => (n : ZMod (L ^ 2))) hh
    simpa [A] using hh'
  have hpow := hensel_square_zero (s : ZMod (L ^ 2)) A b d hA hroot hb
  refine ⟨(s : ZMod (L ^ 2)) - A * b, b, rfl, hpow, ?_, hb⟩
  by_cases hd : d = 0
  · subst d
    have hL : L = 1 := by simpa using hcd
    subst L
    have : Subsingleton (ZMod (1 ^ 2)) := by norm_num; infer_instance
    have hone : (s : ZMod (1 ^ 2)) - A * b = 1 := Subsingleton.elim _ _
    rw [hone]
    exact isUnit_one
  · exact IsUnit.of_pow_eq_one hpow hd


end OddCharCore

namespace OddCharCore

open Polynomial

/-- The finite-array formula is exactly polynomial substitution. -/
theorem coeff_comp_shift {R : Type*} [CommRing R] (P : Polynomial R)
    (D : ℕ) (hD : P.natDegree ≤ D) (τ : R) (k : ℕ) :
    (P.comp (Polynomial.X + Polynomial.C τ)).coeff k = shiftCoeff D P.coeff τ k := by
  rw [← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply,
    Polynomial.eval_sum, Polynomial.sum_over_range' _ (by intro n; simp) (D + 1) (by omega)]
  unfold shiftCoeff
  apply Finset.sum_congr rfl
  intro n _
  simp [Polynomial.eval_monomial, mul_comm]

/-- Actual polynomial Hasse-shift invariance and linearity. -/
theorem polynomial_hasse_shift {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (hp : p.Prime) (hp3 : 3 ≤ p) (P : Polynomial R)
    (hD : P.natDegree ≤ 3 * (p - 1) / 2) (τ : R) :
    (P.comp (Polynomial.X + Polynomial.C τ)).coeff (p - 1) = P.coeff (p - 1) ∧
    (P.comp (Polynomial.X + Polynomial.C τ)).coeff (p - 2) =
      P.coeff (p - 2) - P.coeff (p - 1) * τ := by
  constructor
  · rw [coeff_comp_shift P _ hD, hasse_shift_invariant p hp hp3]
  · rw [coeff_comp_shift P _ hD, hasse_shift_linear p hp hp3]

/-- Nonzero Hasse coefficient yields exactly one vanishing translation. -/
theorem unique_vanishing_shift {K : Type*} [Field K]
    (p : ℕ) [CharP K p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (P : K[X]) (hD : P.natDegree ≤ 3 * (p - 1) / 2)
    (hB : P.coeff (p - 1) ≠ 0) :
    ∃! τ : K, (P.comp (X + C τ)).coeff (p - 2) = 0 := by
  have h := unique_vanishing (P.coeff (p - 2)) (P.coeff (p - 1)) hB
  simpa only [(polynomial_hasse_shift p hp hp3 P hD _).2] using h

/-- The cubic Hasse coefficient admits a unique translation that clears
the coefficient immediately below it. -/
theorem cubic_power_hasse_shift {K : Type*} [Field K]
    (p : ℕ) [CharP K p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (f : K[X]) (hf : f.natDegree ≤ 3) (hordinary :
      (f ^ ((p - 1) / 2)).coeff (p - 1) ≠ 0) :
    ∃ τ : K,
      ((f ^ ((p - 1) / 2)).comp (X + C τ)).coeff (p - 2) = 0 ∧
      ((f ^ ((p - 1) / 2)).comp (X + C τ)).coeff (p - 1) ≠ 0 := by
  let P := f ^ ((p - 1) / 2)
  have hP : P.natDegree ≤ 3 * (p - 1) / 2 := by
    dsimp [P]
    have hd := natDegree_pow_le (p := f) (n := (p - 1) / 2)
    have hm := Nat.mul_le_mul_left ((p - 1) / 2) hf
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have he : ((p - 1) / 2) * 3 = 3 * (p - 1) / 2 := by omega
    exact hd.trans (hm.trans_eq he)
  obtain ⟨τ, hτ, _⟩ := unique_vanishing_shift p hp hp3 P hP (by simpa [P] using hordinary)
  refine ⟨τ, ?_, ?_⟩
  · change (P.comp (X + C τ)).coeff (p - 2) = 0
    exact hτ
  · have hinv := (polynomial_hasse_shift p hp hp3 P hP τ).1
    change (P.comp (X + C τ)).coeff (p - 1) ≠ 0
    rw [hinv]
    exact hordinary

/-- The Newton correction really reduces to `s` modulo `L`. -/
theorem extra_precision_reduces (s d L : ℕ) (hsd : L ∣ s ^ d - 1)
    (u b : ZMod (L ^ 2))
    (hu : u = (s : ZMod (L ^ 2)) - ((s ^ d - 1 : ℕ) : ZMod (L ^ 2)) * b) :
    ZMod.castHom (dvd_pow_self L (by omega : 2 ≠ 0)) (ZMod L) u = (s : ZMod L) := by
  rw [hu, map_sub, map_mul]
  simp only [map_natCast]
  rw [(ZMod.natCast_eq_zero_iff _ _).2 hsd]
  ring

#print axioms lucas_upper_tail
#print axioms polynomial_hasse_shift
#print axioms support_gap
#print axioms denominator_vanishing
#print axioms centered_digit
#print axioms extra_precision_lift_positive
#print axioms extra_precision_reduces

end OddCharCore

namespace OddCharCore

/-- The same lift also handles the degenerate modulus and zero-base cases. -/
theorem extra_precision_lift (s d L : ℕ) (hsd : L ∣ s ^ d - 1)
    (hc : Nat.Coprime L (d * s * ((s ^ d - 1) / L))) :
    ∃ u b : ZMod (L ^ 2),
      u = (s : ZMod (L ^ 2)) - ((s ^ d - 1 : ℕ) : ZMod (L ^ 2)) * b ∧
      u ^ d = 1 ∧ IsUnit u ∧
      ((d : ZMod (L ^ 2)) * (s : ZMod (L ^ 2)) ^ (d - 1)) * b = 1 := by
  by_cases hs : 0 < s
  · exact extra_precision_lift_positive s d L hsd hs hc
  · have hs0 : s = 0 := by omega
    subst s
    have hL : L = 1 := by simpa using hc
    subst L
    have : Subsingleton (ZMod (1 ^ 2)) := by norm_num; infer_instance
    refine ⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _, isUnit_one,
      Subsingleton.elim _ _⟩

/-- The last assertion of the binary-paper `lem:extra` needs extra hypotheses. -/
theorem extra_last_assertion_counterexample :
    Nat.Coprime 3 (2 * 2 * ((2 ^ 2 - 1) / 3)) ∧
    3 ∣ 2 ^ 2 - 1 ∧
    ¬ IsUnit (4 - (1 : ZMod 9)) := by
  constructor
  · decide
  constructor
  · decide
  change ¬ IsUnit (3 : ZMod 9)
  exact fun h => (by decide : ¬ Nat.Coprime 3 9) ((ZMod.isUnit_iff_coprime 3 9).1 h)

#print axioms extra_precision_lift
#print axioms extra_last_assertion_counterexample

end OddCharCore

namespace OddCharCore

/-- Odd bases and the prescribed exponent produce an odd quotient `r=s/p`. -/
theorem support_odd_power_parameters (p e : ℕ) (hp3 : 3 ≤ p) (he : 2 ≤ e)
    (hpodd : Odd p) :
    p ^ e / p = p ^ (e - 1) ∧
    3 ≤ p ^ (e - 1) ∧ Odd (p ^ (e - 1)) := by
  have hpow : p ^ e = p * p ^ (e - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨?_, ?_, hpodd.pow⟩
  · rw [hpow, Nat.mul_div_right _ (by omega : 0 < p)]
  · have hh : p ^ 1 ≤ p ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at hh
    exact le_trans hp3 hh

/-- Taking the integer `a=(r+1)/2` meets the exact endpoint hypothesis. -/
theorem half_odd_quotient (r : ℤ) (hr : r % 2 = 1) :
    2 * ((r + 1) / 2) = r + 1 := by omega

end OddCharCore

namespace OddCharCore

/-- Specialization to every odd-prime power. Endpoints and gap widths are
integers with halves cleared, so no truncated-division convention is hidden. -/
theorem support_gap_prime_power (p e : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : 2 ≤ e) :
    let s : ℤ := (p^e : ℕ)
    let r : ℤ := (p^e / p : ℕ)
    let a : ℤ := ((p^e / p + 1) / 2 : ℕ)
    let D : ℤ := (3 * (p-1) / 2 : ℕ)
    s = p*r ∧
    2*(D*r-s+3*a) = s+3 ∧
    2*((p-3 : ℤ)*r+3*a) = (2*p-3)*r+3 ∧
    2*(D*r-s+3*a) ≤ 2*(p-1)*r-(r-4) ∧
    2*((p-3 : ℤ)*r+3*a) ≤ 2*(p-1)*r-(r-4) := by
  dsimp
  have heq : p^e / p = p^(e-1) := by
    have he' : e = (e-1)+1 := by omega
    conv_lhs => rw [he', Nat.pow_succ]
    exact Nat.mul_div_cancel _ hp.pos
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hrodd : (p^e/p) % 2 = 1 := by
    rw [heq]
    exact Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
  have hrnat : 3 ≤ p^e/p := by
    rw [heq]
    exact hp3.trans (Nat.le_pow (by omega))
  have hDnat : 2*(3*(p-1)/2) = 3*(p-1) := by omega
  have hanat : 2*((p^e/p+1)/2) = p^e/p+1 := by omega
  have hD : 2*((3*(p-1)/2 : ℕ) : ℤ) = 3*((p:ℤ)-1) := by
    omega
  have ha : 2*((((p^e/p)+1)/2 : ℕ) : ℤ) = (p^e/p : ℕ)+1 := by
    exact_mod_cast hanat
  have hsNat : p^e = p*(p^e/p) :=
    (Nat.mul_div_cancel' (show p ∣ p^e from dvd_pow_self p (by omega))).symm
  have hs : ((p^e : ℕ):ℤ) = (p:ℤ)*((p^e/p:ℕ):ℤ) := by
    exact_mod_cast hsNat
  have hends := support_endpoints (p:ℤ) (p^e/p:ℕ) _ _ hD ha
  have hgap := support_gap (p:ℤ) (p^e/p:ℕ) _ _
    (by exact_mod_cast hp3) (by exact_mod_cast hrnat) hD ha
  simp only [Int.natCast_pow, Int.natCast_ediv, Int.natCast_mul, Int.natCast_add] at hs hends hgap
  refine ⟨hs, ?_, hends.2, ?_, hgap.2⟩
  · linear_combination hends.1 - 3*hs
  · linear_combination hgap.1 - 2*hs

end OddCharCore
