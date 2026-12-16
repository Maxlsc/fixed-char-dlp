import Solutions.M04_Interface

namespace FixedDLP.Prove2Me.M04a

open FixedDLP

/-- Try two successive terms of the progression above q. If p divides the
step then it also divides the offset, so the first trace is 1 modulo p. -/
private lemma progression {p q r a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpq : p ∣ q) (hr : 0 < r) (ha : r ∣ 2 * a) :
    ∃ k : ℕ, q < r * k + a ∧ r * k + a ≤ q + 2 * r + a ∧
      ¬ (p : ℤ) ∣ (q : ℤ) + 1 - ↑(r * k + a) := by
  let k := q / r + 1
  have h1 : q < r * k ∧ r * k ≤ q + r := by
    unfold k
    rw [Nat.mul_succ]
    have := Nat.mod_add_div q r
    have := Nat.mod_lt q hr
    omega
  by_cases h : (p : ℤ) ∣ (q : ℤ) + 1 - ↑(r * k + a)
  · refine ⟨k + 1, by rw [Nat.mul_succ]; omega, by rw [Nat.mul_succ]; omega, ?_⟩
    intro h'
    have hpr : p ∣ r := by
      apply Int.natCast_dvd_natCast.mp
      convert dvd_sub h h' using 1
      push_cast
      ring
    have hpa : p ∣ a :=
      (hp.dvd_mul.mp (hpr.trans ha)).resolve_left fun hd => by
        have := Nat.le_of_dvd (by decide) hd
        omega
    have hm : (p : ℤ) ∣ ↑(r * k + a) :=
      Int.natCast_dvd_natCast.mpr (dvd_add (dvd_mul_of_dvd_left hpr _) hpa)
    have hone : (p : ℤ) ∣ 1 := by
      convert dvd_sub (dvd_add h hm) (Int.natCast_dvd_natCast.mpr hpq) using 1
      ring
    exact hp.not_dvd_one (by exact_mod_cast hone)
  · exact ⟨k, by omega, by omega, h⟩

theorem target {p n : ℕ} (P : ParameterFacts p n) (hL : 1 < roughPart p n) :
    ∃ m : ℕ, auxiliaryQ p n < m ∧ m ≤ auxiliaryQ p n + 16 * extensionDegree n ∧
      extensionDegree n ∣ m ∧
      (¬ 4 ∣ n → extensionDegree n % 4 = 2 ∧ m % 4 = 2) ∧
      (4 ∣ n → 8 * extensionDegree n ∣ m) ∧
      ¬ (p : ℤ) ∣ (auxiliaryQ p n : ℤ) + 1 - m := by
  let d := extensionDegree n
  have hd : 6 ≤ d := m04_extension_degree_ge_six P hL
  have hpq : p ∣ auxiliaryQ p n := by
    have he := auxiliaryExponent_ge_two p n
    exact dvd_pow (dvd_pow_self p (by omega : auxiliaryExponent p n ≠ 0)) two_ne_zero
  by_cases h4 : 4 ∣ n
  · obtain ⟨k, hlow, hupp, ht⟩ :=
      progression (r := 8 * d) (a := 0) P.prime P.odd_characteristic hpq
        (by omega) (by simp)
    rw [add_zero] at hlow ht
    simp only [add_zero] at hupp
    refine ⟨8 * d * k, hlow, ?_, dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
      fun h => (h h4).elim, fun _ => dvd_mul_right _ _, ht⟩
    change _ ≤ _ + 16 * d
    omega
  · obtain ⟨k, hlow, hupp, ht⟩ :=
      progression (r := 2 * d) (a := d) P.prime P.odd_characteristic hpq
        (by omega) dvd_rfl
    have hd4 : d % 4 = 2 := P.full_branch_parity hL h4
    have hm4 : 4 ∣ 2 * d * k := dvd_mul_of_dvd_left (by omega) _
    refine ⟨2 * d * k + d, hlow, ?_, dvd_add
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) dvd_rfl,
      fun _ => ⟨hd4, by omega⟩, fun h => (h4 h).elim, ht⟩
    change _ ≤ _ + 16 * d
    omega

theorem s_large {p n : ℕ} (P : ParameterFacts p n) :
    16 * extensionDegree n + 40 ≤ auxiliaryS p n := by
  have hs := (Nat.le_max_left _ _).trans P.s_large
  unfold multiplicityParameter at hs
  rcases factorDegree_cases n with h | h <;> rw [h] at hs <;> omega

theorem hasse_interval {q s d m : ℕ} (hq : q = s ^ 2)
    (hs : 16 * d + 40 ≤ s) (hl : q < m) (hu : m ≤ q + 16 * d) :
    ((q : ℤ) + 1 - m) ^ 2 < 4 * (q : ℤ) := by
  have hh : (q : ℤ) + 1 - m ≤ 0 := by omega
  have ht : -(2 * (s : ℤ)) < (q : ℤ) + 1 - m := by omega
  have he : (q : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast hq
  nlinarith

end FixedDLP.Prove2Me.M04a
