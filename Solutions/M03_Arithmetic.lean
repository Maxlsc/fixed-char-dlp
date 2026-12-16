import Definitions.Def_FixedDLP_Parameters
import Solutions.M03_CoreAlgebra

namespace FixedDLP

open Nat

theorem interpolationThreshold_ge_p (p n : Nat) (hp2 : 2 ≤ p) :
    p ≤ interpolationThreshold p n := by
  unfold interpolationThreshold
  have hc : 1 ≤ 4 * multiplicityParameter n + 16 := by
    unfold multiplicityParameter factorDegree extensionDegree
    omega
  exact le_trans (Nat.le_mul_of_pos_left p (by omega)) (Nat.le_max_right _ _)

theorem auxiliaryS_bounds (p n : Nat) (hp : Nat.Prime p) (hp2 : 2 ≤ p) :
    interpolationThreshold p n ≤ auxiliaryS p n ∧
      auxiliaryS p n ≤ p ^ 2 * (interpolationThreshold p n + 1) := by
  have hp1 : 1 < p := hp.one_lt
  have hTpos : 0 < interpolationThreshold p n := by
    have := interpolationThreshold_ge_p p n hp2
    omega
  have hlogpos : 0 < Nat.log p (interpolationThreshold p n) :=
    Nat.log_pos hp1 (interpolationThreshold_ge_p p n hp2)
  have hk : auxiliaryExponent p n = Nat.log p (interpolationThreshold p n) + 1 := by
    unfold auxiliaryExponent
    rw [max_eq_right]
    omega
  constructor
  · rw [auxiliaryS, hk]
    exact le_of_lt (Nat.lt_pow_succ_log_self hp1 (interpolationThreshold p n))
  · rw [auxiliaryS, hk, pow_succ]
    have hpow : p ^ Nat.log p (interpolationThreshold p n) ≤ interpolationThreshold p n :=
      Nat.pow_log_le_self p (by omega)
    calc
      p ^ Nat.log p (interpolationThreshold p n) * p ≤
          (interpolationThreshold p n) * p := Nat.mul_le_mul_right _ hpow
      _ ≤ p ^ 2 * (interpolationThreshold p n + 1) := by
        have hp2 : p ≤ p ^ 2 := by nlinarith [hp.pos]
        have hTle : interpolationThreshold p n ≤ interpolationThreshold p n + 1 := by omega
        calc
          interpolationThreshold p n * p = p * interpolationThreshold p n := Nat.mul_comm _ _
          _ ≤ p ^ 2 * interpolationThreshold p n := by
            simpa [Nat.mul_comm] using Nat.mul_le_mul_right
              (interpolationThreshold p n) hp2
          _ ≤ p ^ 2 * (interpolationThreshold p n + 1) :=
            Nat.mul_le_mul_left _ hTle

theorem extensionDegree_divisibility (n : Nat) (hn : 0 < n) :
    n ∣ extensionDegree n ∧ 2 ∣ extensionDegree n := by
  constructor
  · unfold extensionDegree
    by_cases h4 : 4 ≤ Nat.lcm 2 n
    · rw [max_eq_right h4]
      exact Nat.dvd_lcm_right 2 n
    · have hn4 : n ≤ 4 := by
        have hln : n ≤ Nat.lcm 2 n := Nat.le_lcm_right n (by omega)
        omega
      interval_cases n <;> norm_num [Nat.lcm, extensionDegree] at *
  · unfold extensionDegree
    by_cases h4 : 4 ≤ Nat.lcm 2 n
    · rw [max_eq_right h4]
      exact Nat.dvd_lcm_left 2 n
    · rw [max_eq_left (by omega)]
      norm_num

theorem groupSize_pos (p n : Nat) (hp : Nat.Prime p) (hn : 0 < n) :
    0 < groupSize p n := by
  unfold groupSize
  have hpow : 2 ≤ p ^ n := by
    calc
      2 ≤ p := hp.two_le
      _ ≤ p ^ n := Nat.le_pow (by omega)
  omega

theorem smoothPart_factorization_apply (N B q : Nat) :
    (smoothPart N B).factorization q =
      if Nat.Prime q ∧ q ≤ B then N.factorization q else 0 := by
  have hnonzero : ∀ r ∈ Finset.range (B + 1),
      r ^ N.factorization r ≠ 0 := by
    intro r hr
    by_cases hr0 : r = 0
    · subst r
      simp [Nat.factorization_eq_zero_of_not_prime, Nat.not_prime_zero]
    · exact pow_ne_zero _ hr0
  have hfac :
      (∏ r ∈ Finset.range (B + 1), r ^ N.factorization r).factorization =
        ∑ r ∈ Finset.range (B + 1), (r ^ N.factorization r).factorization :=
    Nat.factorization_prod hnonzero
  have hqeq := congrArg (Finsupp.lapply (R := Nat) q) hfac
  simp only [Finsupp.lapply_apply, map_sum, Nat.factorization_pow,
    Finsupp.smul_apply, nsmul_eq_mul] at hqeq
  change _ = _
  rw [show smoothPart N B = ∏ r ∈ Finset.range (B + 1),
    r ^ N.factorization r by rfl]
  change (∏ r ∈ Finset.range (B + 1), r ^ N.factorization r).factorization q = _
  rw [hqeq]
  -- The coefficientwise sum has only the prime indexed by q as a nonzero term.
  by_cases hq : q ≤ B
  · have hmem : q ∈ Finset.range (B + 1) := by simp; omega
    rw [Finset.sum_eq_single q]
    · by_cases hqp : Nat.Prime q
      · simpa [hqp, hq, hqp.factorization] using hqeq.symm
      · simpa [hqp, hq, Nat.factorization_eq_zero_of_not_prime N hqp] using hqeq.symm
    · intro r hr hne
      by_cases hrp : Nat.Prime r
      · simp [hrp.factorization, Ne.symm hne]
      · simp [Nat.factorization_eq_zero_of_not_prime N hrp]
    · intro hnot
      exact (hnot hmem).elim
  · rw [Finset.sum_eq_zero]
    · simp [hq]
    · intro r hr
      by_cases hrp : Nat.Prime r
      · have hrq : r ≠ q := by
          intro heq
          subst r
          have : q ≤ B := by
            have := Finset.mem_range.mp hr
            omega
          exact hq this
        simp [hrp.factorization, Ne.symm hrq]
      · simp [Nat.factorization_eq_zero_of_not_prime N hrp]

theorem smoothPart_pos (N B : Nat) : 0 < smoothPart N B := by
  unfold smoothPart
  apply Finset.prod_pos
  intro r hr
  by_cases hr0 : r = 0
  · subst r
    simp [Nat.factorization_eq_zero_of_not_prime, Nat.not_prime_zero]
  · exact Nat.pow_pos (Nat.pos_of_ne_zero hr0)

theorem smoothPart_dvd (N B : Nat) (hN : 0 < N) : smoothPart N B ∣ N := by
  have hS : smoothPart N B ≠ 0 := Nat.ne_of_gt (smoothPart_pos N B)
  have hle : (smoothPart N B).factorization ≤ N.factorization := by
    intro q
    rw [smoothPart_factorization_apply]
    by_cases hq : Nat.Prime q ∧ q ≤ B
    · simp [hq]
    · simp [hq]
  exact (Nat.factorization_le_iff_dvd hS (by omega)).mp hle

theorem roughPart_factorization_apply (N B q : Nat) (hN : 0 < N) :
    (N / smoothPart N B).factorization q =
      if Nat.Prime q ∧ B < q then N.factorization q else 0 := by
  have hSdvd := smoothPart_dvd N B hN
  rw [Nat.factorization_div hSdvd]
  change N.factorization q - (smoothPart N B).factorization q = _
  rw [smoothPart_factorization_apply]
  by_cases hqp : Nat.Prime q
  · by_cases hqB : q ≤ B
    · simp [hqp, hqB, Nat.not_lt_of_ge]
    · have hBq : B < q := by omega
      simp [hqp, hqB, hBq]
  · simp [hqp, Nat.factorization_eq_zero_of_not_prime N hqp]

theorem smoothPart_mul_quotient (N B : Nat) (hN : 0 < N) :
    smoothPart N B * (N / smoothPart N B) = N := by
  exact Nat.mul_div_cancel' (smoothPart_dvd N B hN)

theorem smoothPart_prime_divisors (N B : Nat) (hN : 0 < N) :
    PrimeDivisorsAtMost B (smoothPart N B) := by
  intro q hq hdiv
  have hfact : (smoothPart N B).factorization q ≠ 0 := by
    intro hz
    have hz' := (Nat.factorization_eq_zero_iff _ _).mp hz
    rcases hz' with hnot | hnot | hzero
    · exact hnot hq
    · exact hnot hdiv
    · exact (Nat.ne_of_gt (smoothPart_pos N B)) hzero
  have hpos : 0 < (smoothPart N B).factorization q := Nat.pos_of_ne_zero hfact
  rw [smoothPart_factorization_apply] at hpos
  split_ifs at hpos with hh
  · exact hh.2
  · omega

theorem quotient_prime_divisors_above (N B : Nat) (hN : 0 < N) :
    PrimeDivisorsAbove B (N / smoothPart N B) := by
  intro q hq hdiv
  have hfact : (N / smoothPart N B).factorization q ≠ 0 := by
    intro hz
    have hz' := (Nat.factorization_eq_zero_iff _ _).mp hz
    rcases hz' with hnot | hnot | hzero
    · exact hnot hq
    · exact hnot hdiv
    · have hrough : 0 < (N / smoothPart N B) :=
        Nat.div_pos (Nat.le_of_dvd hN (smoothPart_dvd N B hN))
          (smoothPart_pos N B)
      exact (Nat.ne_of_gt hrough) hzero
  have hpos : 0 < (N / smoothPart N B).factorization q := Nat.pos_of_ne_zero hfact
  rw [roughPart_factorization_apply N B q hN] at hpos
  split_ifs at hpos with hh
  · exact hh.2
  · omega

theorem smooth_quotient_coprime (N B : Nat) (hN : 0 < N) :
    Nat.Coprime (smoothPart N B) (N / smoothPart N B) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  have hgpos : 0 < (smoothPart N B).gcd (N / smoothPart N B) :=
    Nat.gcd_pos_of_pos_left _ (smoothPart_pos N B)
  have hgne : (smoothPart N B).gcd (N / smoothPart N B) ≠ 1 := by omega
  obtain ⟨q, hq, hqdiv⟩ := Nat.exists_prime_and_dvd hgne
  have hqS : q ∣ smoothPart N B :=
    Nat.dvd_trans hqdiv (Nat.gcd_dvd_left _ _)
  have hqR : q ∣ (N / smoothPart N B) :=
    Nat.dvd_trans hqdiv (Nat.gcd_dvd_right _ _)
  have hsmall := smoothPart_prime_divisors N B hN q hq hqS
  have hbig := quotient_prime_divisors_above N B hN q hq hqR
  omega

theorem roughPart_dvd_groupSize (p n : Nat) (hp : Nat.Prime p) (hn : 0 < n) :
    roughPart p n ∣ groupSize p n := by
  have hN : 0 < groupSize p n := groupSize_pos p n hp hn
  have hfactor := smoothPart_mul_quotient (groupSize p n) (2 * auxiliaryQ p n) hN
  refine ⟨S0 p n, ?_⟩
  simpa [S0, roughPart, Nat.mul_comm] using hfactor.symm

theorem auxiliaryQ_ge_fourth_power (p n : Nat) (hp : Nat.Prime p) :
    p ^ 4 ≤ auxiliaryQ p n := by
  have hk := auxiliaryExponent_ge_two p n
  have hS : p ^ 2 ≤ auxiliaryS p n := by
    unfold auxiliaryS
    exact Nat.pow_le_pow_right hp.one_le hk
  unfold auxiliaryQ
  calc
    p ^ 4 = (p ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ auxiliaryS p n ^ 2 := Nat.pow_le_pow_left hS 2

theorem small_degree_roughPart_eq_one (p n : Nat) (hp : Nat.Prime p)
    (hn : 0 < n) (hn4 : n ≤ 4) : roughPart p n = 1 := by
  have hN : 0 < groupSize p n := groupSize_pos p n hp hn
  have hNsmall : groupSize p n < 2 * auxiliaryQ p n := by
    have hpow : p ^ n ≤ p ^ 4 := Nat.pow_le_pow_right hp.one_le hn4
    have hQ := auxiliaryQ_ge_fourth_power p n hp
    have hfirst : groupSize p n < p ^ 4 := by
      unfold groupSize
      calc
        p ^ n - 1 < p ^ n := Nat.sub_lt (Nat.pow_pos hp.pos) (by decide)
        _ ≤ p ^ 4 := hpow
    calc
      groupSize p n < p ^ 4 := hfirst
      _ ≤ auxiliaryQ p n := hQ
      _ ≤ 2 * auxiliaryQ p n := by omega
  have hdiv := roughPart_dvd_groupSize p n hp hn
  have hSdiv : S0 p n ∣ groupSize p n := by
    unfold S0
    exact smoothPart_dvd _ _ hN
  have hSpos : 0 < S0 p n := by
    unfold S0
    exact smoothPart_pos _ _
  have hroughpos : 0 < roughPart p n :=
    Nat.div_pos (Nat.le_of_dvd hN hSdiv) hSpos
  by_contra hne
  have hroughgt : 1 < roughPart p n := by omega
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega)
  have hqN : q ∣ groupSize p n := Nat.dvd_trans hqdvd hdiv
  have hbig := (quotient_prime_divisors_above (groupSize p n)
    (2 * auxiliaryQ p n) hN) q hq (by
      simpa [roughPart, S0] using hqdvd)
  have hqle : q ≤ groupSize p n := Nat.le_of_dvd hN hqN
  omega

theorem roughPart_dvd_auxiliaryS_power (p n : Nat) (hp : Nat.Prime p)
    (hn : 0 < n) :
    roughPart p n ∣ auxiliaryS p n ^ extensionDegree n - 1 := by
  have hd := (extensionDegree_divisibility n hn).1
  rcases hd with ⟨c, hc⟩
  have hk : (auxiliaryS p n) ^ extensionDegree n =
      (p ^ n) ^ (auxiliaryExponent p n * c) := by
    unfold auxiliaryS
    rw [hc]
    simp only [pow_mul]
    congr 1
    ring

  have hbase : p ^ n - 1 ∣ (p ^ n) ^ (auxiliaryExponent p n * c) - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow (p ^ n) 1 (auxiliaryExponent p n * c)
  have hdiv := roughPart_dvd_groupSize p n hp hn
  rw [show groupSize p n = p ^ n - 1 by rfl] at hdiv
  rw [hk]
  exact Nat.dvd_trans hdiv hbase

theorem roughPart_dvd_auxiliaryQ_power (p n : Nat) (hp : Nat.Prime p)
    (hn : 0 < n) :
    roughPart p n ∣ auxiliaryQ p n ^ extensionDegree n - 1 := by
  have hd := (extensionDegree_divisibility n hn).1
  rcases hd with ⟨c, hc⟩
  have hk : (auxiliaryQ p n) ^ extensionDegree n =
      (p ^ n) ^ (2 * auxiliaryExponent p n * c) := by
    unfold auxiliaryQ auxiliaryS
    rw [hc]
    simp only [pow_mul]
    congr 1
    ring

  have hbase : p ^ n - 1 ∣ (p ^ n) ^ (2 * auxiliaryExponent p n * c) - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow (p ^ n) 1 (2 * auxiliaryExponent p n * c)
  have hdiv := roughPart_dvd_groupSize p n hp hn
  rw [show groupSize p n = p ^ n - 1 by rfl] at hdiv
  rw [hk]
  exact Nat.dvd_trans hdiv hbase

theorem coprime_of_no_common_prime {a b : Nat} (ha : 0 < a)
    (h : ∀ q, Nat.Prime q → q ∣ a → q ∣ b → False) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hgne : a.gcd b ≠ 1 := by omega
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hgne
  apply h q hq
  · exact Nat.dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_trans hqdvd (Nat.gcd_dvd_right _ _)

theorem parameter_rough_prime_above (p n q : Nat) (hp : Nat.Prime p)
    (hn : 0 < n) (hq : Nat.Prime q) (hdiv : q ∣ roughPart p n) :
    2 * auxiliaryQ p n < q := by
  have hN : 0 < groupSize p n := groupSize_pos p n hp hn
  have h := quotient_prime_divisors_above (groupSize p n)
    (2 * auxiliaryQ p n) hN q hq (by simpa [roughPart, S0] using hdiv)
  exact h

theorem parameter_denominator_coprime (p n : Nat) (hp : Nat.Prime p)
    (hn : 0 < n) :
    Nat.Coprime (roughPart p n)
      (2 * auxiliaryQ p n * (auxiliaryQ p n ^ 2 - 1)) := by
  have hN : 0 < groupSize p n := groupSize_pos p n hp hn
  have hS : 0 < S0 p n := by
    unfold S0
    exact smoothPart_pos _ _
  have hSdiv : S0 p n ∣ groupSize p n := by
    unfold S0
    exact smoothPart_dvd (groupSize p n) (2 * auxiliaryQ p n) hN
  apply coprime_of_no_common_prime
    (Nat.div_pos (Nat.le_of_dvd hN hSdiv) hS)
  intro q hq hqL hqD
  have hrough := parameter_rough_prime_above p n q hp hn hq hqL
  have hqprod : q ∣ 2 * auxiliaryQ p n ∨ q ∣ auxiliaryQ p n ^ 2 - 1 := by
    have := hq.dvd_mul.mp hqD
    exact this
  rcases hqprod with hqsmall | hqminus
  · have hQpos : 0 < auxiliaryQ p n := auxiliaryQ_pos (p := p) (n := n) hp
    have hle : q ≤ 2 * auxiliaryQ p n :=
      Nat.le_of_dvd (by positivity) hqsmall
    omega
  · have hQ : 2 ≤ auxiliaryQ p n := by
      have hS : 2 ≤ auxiliaryS p n := by
        have hk := auxiliaryExponent_ge_two p n
        have hp2 : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
        unfold auxiliaryS
        exact Nat.le_trans hp2 (Nat.pow_le_pow_right hp.one_le hk)
      unfold auxiliaryQ
      nlinarith
    have hfactor : auxiliaryQ p n ^ 2 - 1 =
        (auxiliaryQ p n - 1) * (auxiliaryQ p n + 1) := by
      have hsub := Nat.sub_add_cancel (by omega : 1 ≤ auxiliaryQ p n)
      have hEq : (auxiliaryQ p n - 1) * (auxiliaryQ p n + 1) + 1 =
          auxiliaryQ p n ^ 2 := by nlinarith [hsub]
      omega
    rw [hfactor] at hqminus
    rcases hq.dvd_mul.mp hqminus with hqm | hqp
    · have hle : q ≤ auxiliaryQ p n - 1 := Nat.le_of_dvd (by omega) hqm
      omega
    · have hle : q ≤ auxiliaryQ p n + 1 := Nat.le_of_dvd (by omega) hqp
      omega

theorem extensionDegree_properties (n : Nat) (hn : 0 < n) :
    n ∣ extensionDegree n ∧ 2 ∣ extensionDegree n := by
  constructor
  · unfold extensionDegree
    by_cases hl : 4 ≤ Nat.lcm 2 n
    · rw [max_eq_right hl]
      exact Nat.dvd_lcm_right 2 n
    · have hnle : n ≤ 4 := by
        have hln : n ≤ Nat.lcm 2 n := Nat.le_lcm_right n (by omega)
        omega
      interval_cases n <;> norm_num [Nat.lcm, extensionDegree] at *
  · unfold extensionDegree
    by_cases hl : 4 ≤ Nat.lcm 2 n
    · rw [max_eq_right hl]
      exact Nat.dvd_lcm_left 2 n
    · rw [max_eq_left (by omega)]
      norm_num

theorem extensionDegree_small_parity (n : Nat) (hn : 0 < n) :
    4 ∣ n → 4 ∣ extensionDegree n := by
  intro h4
  have h2 : 2 ∣ n := dvd_trans (by norm_num) h4
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn h4
  have hl : Nat.lcm 2 n = n := Nat.lcm_eq_right h2
  unfold extensionDegree
  rw [hl, max_eq_right hn4]
  exact h4

theorem extensionDegree_full_parity (n : Nat) (hn : 0 < n)
    (hn4 : ¬4 ∣ n) (hbig : 4 < n) : extensionDegree n % 4 = 2 := by
  by_cases heven : 2 ∣ n
  · have hl : Nat.lcm 2 n = n := Nat.lcm_eq_right heven
    have hext : extensionDegree n = n := by
      unfold extensionDegree
      rw [hl]
      exact max_eq_right (by omega)
    have hmod2 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd heven
    have hmod4 : n % 4 = 2 := by omega
    simpa [hext] using hmod4
  · have hmod2 : n % 2 = 1 := by
      by_contra hne
      have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      exact heven hdvd
    have hodd : Odd n := Nat.odd_iff.mpr hmod2
    have hgcd : Nat.gcd 2 n = 1 :=
      Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_two_left.mpr hodd)
    have hl : Nat.lcm 2 n = 2 * n := by
      have h := Nat.gcd_mul_lcm 2 n
      rw [hgcd] at h
      omega
    have hext : extensionDegree n = 2 * n := by
      unfold extensionDegree
      rw [hl]
      exact max_eq_right (by omega)
    omega

theorem quotient_first_order_mod_prime (q L S k a : Nat)
    (hq : Nat.Prime q) (hqL : q ∣ L) (hL : 0 < L)
    (ha : a = 1 + L * S) :
    Nat.ModEq q ((a ^ k - 1) / L) (k * S) := by
  have hMpos : 0 < q * L := Nat.mul_pos hq.pos hL
  letI : NeZero (q * L) := ⟨Nat.ne_of_gt hMpos⟩
  let R := ZMod (q * L)
  let ε : R := (L * S : Nat)
  have hε : ε * ε = 0 := by
    have hdiv : q * L ∣ (L * S) ^ 2 := by
      obtain ⟨t, rfl⟩ := hqL
      refine ⟨t * S ^ 2, ?_⟩
      ring
    change ((L * S : Nat) : R) * ((L * S : Nat) : R) = 0
    rw [← Nat.cast_mul]
    have hdiv' : q * L ∣ L * S * (L * S) := by
      rw [← pow_two]
      exact hdiv
    exact (ZMod.natCast_eq_zero_iff _ _).2 hdiv' 
  have hbin := M03OddCharCore.square_zero_binomial (1 : R) ε hε k
  have hpow : ((a ^ k : Nat) : R) = 1 + (k : R) * ε := by
    rw [Nat.cast_pow, ha]
    push_cast
    simpa [ε] using hbin
  let K := (a ^ k - 1) / L
  have hbase : Nat.ModEq L a 1 := by
    rw [ha]
    simp [Nat.ModEq]
  have hpowMod : Nat.ModEq L (a ^ k) 1 := by
    simpa using Nat.ModEq.pow k hbase
  have hone : 1 ≤ a ^ k := Nat.one_le_pow _ _ (by omega)
  have hsub : Nat.ModEq L (a ^ k - 1) 0 := by
    simpa using Nat.ModEq.sub_right hone (by omega) hpowMod
  have hLdvd : L ∣ a ^ k - 1 :=
    (Nat.dvd_iff_mod_eq_zero).mpr (by simpa [Nat.ModEq] using hsub)
  have hdiv : L * K = a ^ k - 1 := Nat.mul_div_cancel' hLdvd
  have hK : a ^ k = 1 + L * K := by
    omega
  have hcast : ((1 + L * K : Nat) : R) = ((1 + L * (k * S) : Nat) : R) := by
    rw [← hK]
    calc
      ((a ^ k : Nat) : R) = 1 + (k : R) * ε := hpow
      _ = ((1 + L * (k * S) : Nat) : R) := by
        simp only [ε, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        ring
  have hcast' := hcast
  push_cast at hcast'
  have hsum : (L : R) * K = (L : R) * (k * S) := add_left_cancel hcast'
  have hprod : ((L * K : Nat) : R) = ((L * (k * S) : Nat) : R) := by
    push_cast
    exact hsum
  have hmodM : Nat.ModEq (q * L) (L * K) (L * (k * S)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hprod
  change (L * K) % (q * L) = (L * (k * S)) % (q * L) at hmodM
  rw [Nat.mul_comm q L, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmodM
  have hrem := hmodM
  have hKmod : K % q = (k * S) % q := by
    have hmul : L * (K % q) = L * ((k * S) % q) := hrem
    exact Nat.eq_of_mul_eq_mul_left hL hmul
  exact hKmod

theorem parameter_lift_coprime (p n : Nat) (hp : Nat.Prime p)
    (hn : 0 < n) :
    Nat.Coprime (roughPart p n)
      (extensionDegree n * auxiliaryS p n *
        ((auxiliaryS p n ^ extensionDegree n - 1) / roughPart p n)) := by
  let T := interpolationThreshold p n
  let Q := auxiliaryQ p n
  let d := extensionDegree n
  let E := auxiliaryExponent p n
  have hN : 0 < groupSize p n := groupSize_pos p n hp hn
  have hrough : 0 < roughPart p n := by
    have hs : 0 < S0 p n := by unfold S0; exact smoothPart_pos _ _
    exact Nat.div_pos (Nat.le_of_dvd hN (by
      unfold S0
      exact smoothPart_dvd _ _ hN)) hs
  apply coprime_of_no_common_prime hrough
  intro q hq hqL hprod
  have hqbig : 2 * Q < q := by
    simpa [Q] using parameter_rough_prime_above p n q hp hn hq hqL
  have hdle : d ≤ T := by
    dsimp [d, T]
    have hmul : 2 * extensionDegree n ≤ multiplicityParameter n := by
      unfold multiplicityParameter
      have hf : 1 ≤ factorDegree n := by
        unfold factorDegree
        split <;> omega
      nlinarith
    have hT := Nat.le_max_left (8 * multiplicityParameter n + 40)
      ((4 * multiplicityParameter n + 16) * p)
    unfold interpolationThreshold
    nlinarith
  have hTpos : 40 ≤ T := by
    dsimp [T]
    unfold interpolationThreshold multiplicityParameter
    omega
  have hE : E ≤ T + 1 := by
    dsimp [E, T]
    unfold auxiliaryExponent
    have hlog : Nat.log p (interpolationThreshold p n) ≤ interpolationThreshold p n :=
      Nat.log_le_self p _
    have hT : 2 ≤ interpolationThreshold p n + 1 := by
      have : 40 ≤ interpolationThreshold p n := by
        unfold interpolationThreshold multiplicityParameter
        omega
      omega
    apply max_le
    · omega
    · omega
  have hS : T ≤ auxiliaryS p n := by
    exact (auxiliaryS_bounds p n hp hp.two_le).1
  have hQ : T ^ 2 ≤ Q := by
    dsimp [Q]
    unfold auxiliaryQ
    exact Nat.pow_le_pow_left hS 2
  have hQpos : 0 < Q := by dsimp [Q]; exact auxiliaryQ_pos (p := p) (n := n) hp
  have hdsmall : d < 2 * Q := by
    have : d ≤ T := hdle
    nlinarith
  have hEsmall : E < 2 * Q := by
    have : T + 1 ≤ 2 * T := by omega
    nlinarith
  obtain ⟨c, hc⟩ := (extensionDegree_properties n hn).1
  have hcsmall : c ≤ d := by
    have hn1 : 1 ≤ n := by omega
    nlinarith [hc]
  have hkbound : E * c ≤ 2 * Q := by
    have hcT : c ≤ T := le_trans hcsmall hdle
    have hEc : E * c ≤ (T + 1) * T := Nat.mul_le_mul hE hcT
    have hTT : (T + 1) * T ≤ 2 * T ^ 2 := by nlinarith
    exact le_trans hEc (le_trans hTT (Nat.mul_le_mul_left 2 hQ))
  have hksmall : E * c < q := lt_of_le_of_lt hkbound hqbig
  have hdpos : 0 < d := extensionDegree_ge_four n |> Nat.lt_of_lt_of_le (by decide)
  have hds : ¬ q ∣ d := by
    intro hqd
    have hle := Nat.le_of_dvd hdpos hqd
    omega
  have hEs : ¬ q ∣ E := by
    intro hqE
    have hEpos : 0 < E := by dsimp [E]; exact lt_of_lt_of_le (by decide) (auxiliaryExponent_ge_two p n)
    have hle := Nat.le_of_dvd hEpos hqE
    omega
  have hSs : ¬ q ∣ auxiliaryS p n := by
    intro hqs
    have hSpos : 0 < auxiliaryS p n := auxiliaryS_pos (p := p) (n := n) hp
    have hle := Nat.le_of_dvd hSpos hqs
    have hQgeS : auxiliaryS p n ≤ Q := by
      dsimp [Q]
      unfold auxiliaryQ
      nlinarith [auxiliaryS_pos (p := p) (n := n) hp]
    omega
  have hcopS : Nat.Coprime (S0 p n) (roughPart p n) := by
    simpa [S0, roughPart] using
      (smooth_quotient_coprime (groupSize p n) (2 * Q) hN)
  have hScoprime : ¬ q ∣ S0 p n := by
    intro hqS
    have hgcd : q ∣ Nat.gcd (S0 p n) (roughPart p n) := Nat.dvd_gcd hqS hqL
    rw [Nat.Coprime.gcd_eq_one hcopS] at hgcd
    exact hq.not_dvd_one hgcd
  have ha : p ^ n = 1 + roughPart p n * S0 p n := by
    have hfac := smoothPart_mul_quotient (groupSize p n) (2 * Q) hN
    have hfactor : S0 p n * roughPart p n = groupSize p n := by
      simpa [S0, roughPart, Q] using hfac
    unfold groupSize at hfactor
    have hfactor' : roughPart p n * S0 p n = p ^ n - 1 := by
      simpa [Nat.mul_comm] using hfactor
    have hpown : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
    calc
      p ^ n = (p ^ n - 1) + 1 := (Nat.sub_add_cancel hpown).symm
      _ = roughPart p n * S0 p n + 1 := by rw [hfactor']
      _ = 1 + roughPart p n * S0 p n := Nat.add_comm _ _
  have hsPow : auxiliaryS p n ^ d = (p ^ n) ^ (E * c) := by
    change (p ^ E) ^ d = (p ^ n) ^ (E * c)
    have hdc : d = n * c := by simpa [d] using hc
    rw [hdc, pow_mul, pow_mul]
    congr 1
    ring
  have hfirst := quotient_first_order_mod_prime q (roughPart p n) (S0 p n)
    (E * c) (p ^ n) hq hqL hrough ha
  have hKmod : Nat.ModEq q
      ((auxiliaryS p n ^ d - 1) / roughPart p n) (E * c * S0 p n) := by
    rw [hsPow]
    exact hfirst
  rcases hq.dvd_mul.mp hprod with hqds | hqK
  · rcases hq.dvd_mul.mp hqds with hqd | hqs
    · exact hds hqd
    · exact hSs hqs
  · have hqKd : q ∣ (auxiliaryS p n ^ d - 1) / roughPart p n := by
      simpa [d] using hqK
    have hKzero : ((auxiliaryS p n ^ d - 1) / roughPart p n) % q = 0 :=
        Nat.mod_eq_zero_of_dvd hqKd
    have hmodEq :
        ((auxiliaryS p n ^ d - 1) / roughPart p n) % q =
          (E * c * S0 p n) % q := by
      simpa [Nat.ModEq] using hKmod
    have hqES : q ∣ E * c * S0 p n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hq.dvd_mul.mp hqES with hqEc | hqS
    · rcases hq.dvd_mul.mp hqEc with hqE | hqc
      · exact hEs hqE
      · have hcle : c ≤ d := hcsmall
        have hcleq : c < q := lt_of_le_of_lt hcle (lt_trans hdsmall hqbig)
        have hqnotc : ¬q ∣ c := by
          intro hqc
          have hcpos : 0 < c := by nlinarith [hc, hdpos]
          have hle := Nat.le_of_dvd hcpos hqc
          omega
        exact hqnotc hqc
    · exact hScoprime hqS

theorem zmod_square_cast (L q : Nat) [NeZero L] [NeZero q] (hqL : q ∣ L)
    (x : ZMod (L ^ 2)) :
    ZMod.castHom (Nat.dvd_trans hqL (dvd_pow_self L (by decide))) (ZMod q) x =
      (x.val : ZMod q) := by
  calc
    ZMod.castHom (Nat.dvd_trans hqL (dvd_pow_self L (by decide))) (ZMod q) x =
        ZMod.castHom (Nat.dvd_trans hqL (dvd_pow_self L (by decide))) (ZMod q)
          (x.val : ZMod (L ^ 2)) := by rw [ZMod.natCast_zmod_val]
    _ = (x.val : ZMod q) := by simp

theorem zmod_square_unit_of_prime_reductions (L : Nat) [NeZero L]
    (x : ZMod (L ^ 2))
    (h : ∀ q : Nat, Nat.Prime q → (hqL : q ∣ L) →
      ZMod.castHom (Nat.dvd_trans hqL (dvd_pow_self L (by decide))) (ZMod q) x ≠ 0) :
    IsUnit x := by
  have hcsq : Nat.Coprime (L ^ 2) x.val := by
    apply coprime_of_no_common_prime
      (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)))
    intro q hq hqSq hqx
    have hqL : q ∣ L := Nat.Prime.dvd_of_dvd_pow hq hqSq
    letI : NeZero q := ⟨hq.ne_zero⟩
    have hxcast := zmod_square_cast L q hqL x
    have hval : (x.val : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff x.val q).2 hqx
    exact h q hq hqL (by rw [hxcast, hval])
  have hc : Nat.Coprime x.val (L ^ 2) := hcsq.symm
  have hu : IsUnit (x.val : ZMod (L ^ 2)) :=
    (ZMod.isUnit_iff_coprime x.val (L ^ 2)).2 hc
  simpa only [ZMod.natCast_zmod_val] using hu

theorem zmod_square_cast_reduction (L q s : Nat) [NeZero L] [NeZero q]
    (hqL : q ∣ L) (x : ZMod (L ^ 2)) (hmod : Nat.ModEq L x.val s) :
    ZMod.castHom (Nat.dvd_trans hqL (dvd_pow_self L (by decide))) (ZMod q) x =
      (s : ZMod q) := by
  rw [zmod_square_cast L q hqL x]
  have hmodq : Nat.ModEq q x.val s := Nat.ModEq.of_dvd hqL hmod
  exact (ZMod.natCast_eq_natCast_iff x.val s q).mpr hmodq

theorem parameter_rough_prime_not_auxS (p n q : Nat) (hp : Nat.Prime p)
    (hn : 0 < n) (hq : Nat.Prime q) (hL : q ∣ roughPart p n) :
    ¬ q ∣ auxiliaryS p n := by
  intro hdiv
  have hbig := parameter_rough_prime_above p n q hp hn hq hL
  have hSpos := auxiliaryS_pos (p := p) (n := n) hp
  have hSle : auxiliaryS p n ≤ auxiliaryQ p n := by
    unfold auxiliaryQ
    nlinarith
  have hle := Nat.le_of_dvd hSpos hdiv
  omega

theorem precision_lift_exists (p n : Nat) (hp : Nat.Prime p)
    (hn : 0 < n) (hrough : 1 < roughPart p n) :
    Nonempty (PrecisionLift p n) := by
  let L := roughPart p n
  let s := auxiliaryS p n
  let d := extensionDegree n
  let Q := auxiliaryQ p n
  have hN : 0 < groupSize p n := groupSize_pos p n hp hn
  have hSpos : 0 < S0 p n := by
    unfold S0
    exact smoothPart_pos _ _
  have hSdvd : S0 p n ∣ groupSize p n := by
    unfold S0
    exact smoothPart_dvd _ _ hN
  have hLpos : 0 < L := by
    dsimp [L, roughPart]
    exact Nat.div_pos (Nat.le_of_dvd hN hSdvd) hSpos
  have hLne : L ≠ 0 := Nat.ne_of_gt hLpos
  letI : NeZero L := ⟨hLne⟩
  letI : NeZero (L ^ 2) := ⟨pow_ne_zero 2 hLne⟩
  have hLtwo : 2 ≤ L := by dsimp [L]; omega
  letI : Fact (1 < L ^ 2) := ⟨by nlinarith [hLtwo]⟩
  have hsdiv : L ∣ s ^ d - 1 := by
    simpa [L, s, d] using roughPart_dvd_auxiliaryS_power p n hp hn
  have hcop : Nat.Coprime L (d * s * ((s ^ d - 1) / L)) := by
    simpa [L, s, d] using parameter_lift_coprime p n hp hn
  obtain ⟨u0, b, hu0, hroot, hu0unit, hinv⟩ :=
    M03OddCharCore.extra_precision_lift s d L hsdiv hcop
  have hu0ne : u0 ≠ 0 := by
    obtain ⟨v, hv⟩ := (isUnit_iff_exists_inv).mp hu0unit
    intro hz
    rw [hz, zero_mul] at hv
    exact zero_ne_one hv
  let u : (ZMod (L ^ 2))ˣ := hu0unit.unit
  have huval : (u : ZMod (L ^ 2)) = u0 := hu0unit.unit_spec
  have hred := M03OddCharCore.extra_precision_reduces s d L hsdiv u0 b hu0
  rw [ZMod.castHom_apply] at hred
  rw [← ZMod.natCast_val] at hred
  have hredMod : Nat.ModEq L u0.val s :=
    (ZMod.natCast_eq_natCast_iff u0.val s L).mp hred
  have hredSquare : Nat.ModEq L (u0.val ^ 2) (s ^ 2) := Nat.ModEq.pow 2 hredMod
  have hKcop : Nat.Coprime L ((s ^ d - 1) / L) := by
    have hfac := (Nat.coprime_mul_iff_right.mp hcop).2
    simpa [Nat.mul_assoc] using hfac
  have hKunit : IsUnit (((s ^ d - 1) / L : Nat) : ZMod (L ^ 2)) := by
    apply (ZMod.isUnit_iff_coprime _ _).2
    exact hKcop.symm.pow_right 2
  have hbunit : IsUnit b := IsUnit.of_mul_eq_one_right _ hinv
  have hsumunit : IsUnit ((s : ZMod (L ^ 2)) + u0) := by
    apply zmod_square_unit_of_prime_reductions L _
    intro q hq hqL
    letI : NeZero q := ⟨hq.ne_zero⟩
    have hqnotS : ¬q ∣ s := by
      simpa [L, s, d] using parameter_rough_prime_not_auxS p n q hp hn hq hqL
    have huq := zmod_square_cast_reduction L q s hqL u0 hredMod
    have hsmod : Nat.ModEq L ((s : ZMod (L ^ 2)).val) s := by
      simp [Nat.ModEq, ZMod.val_natCast]
    have hsmap := zmod_square_cast_reduction L q s hqL
      (s : ZMod (L ^ 2)) hsmod
    have hzmap : ZMod.castHom (Nat.dvd_trans hqL (dvd_pow_self L (by decide)))
        (ZMod q) ((s : ZMod (L ^ 2)) + u0) = (2 * s : ZMod q) := by
      rw [map_add, hsmap, huq]
      push_cast
      ring
    intro hz
    have hsumzero : (2 * s : ZMod q) = 0 := by
      rw [← hzmap]
      exact hz
    have hsumcast : ((2 * s : Nat) : ZMod q) = 0 := by
      norm_cast at hsumzero ⊢
    have hqprod : q ∣ 2 * s :=
      (ZMod.natCast_eq_zero_iff (2 * s) q).mp hsumcast
    rcases hq.dvd_mul.mp hqprod with hq2 | hqs
    · have hle := Nat.le_of_dvd (by norm_num) hq2
      have hbig := parameter_rough_prime_above p n q hp hn hq (by simpa [L] using hqL)
      have hQpos := auxiliaryQ_pos (p := p) (n := n) hp
      omega
    · exact hqnotS hqs
  have hdefUnit : IsUnit
      ((((s ^ d - 1) / L : Nat) : ZMod (L ^ 2)) * b *
        ((s : ZMod (L ^ 2)) + u0)) := by
    simpa [mul_assoc] using hKunit.mul (hbunit.mul hsumunit)
  have hA : ((s ^ d - 1 : Nat) : ZMod (L ^ 2)) =
      (L : ZMod (L ^ 2)) * (((s ^ d - 1) / L : Nat) : ZMod (L ^ 2)) := by
    have hmul := Nat.mul_div_cancel' hsdiv
    have hc := congrArg (fun x : Nat => (x : ZMod (L ^ 2))) hmul
    simpa [Nat.cast_mul, Nat.mul_comm] using hc.symm
  have hQsqr : (Q : ZMod (L ^ 2)) = (s : ZMod (L ^ 2)) ^ 2 := by
    dsimp [Q, s, auxiliaryQ, auxiliaryS]
    rw [Nat.cast_pow]
  have hdefect : (Q : ZMod (L ^ 2)) - (u0 : ZMod (L ^ 2)) ^ 2 =
      (L : ZMod (L ^ 2)) *
        ((((s ^ d - 1) / L : Nat) : ZMod (L ^ 2)) * b *
          ((s : ZMod (L ^ 2)) + u0)) := by
    calc
      (Q : ZMod (L ^ 2)) - u0 ^ 2 = (s : ZMod (L ^ 2)) ^ 2 - u0 ^ 2 := by rw [hQsqr]
      _ = ((s : ZMod (L ^ 2)) - u0) * ((s : ZMod (L ^ 2)) + u0) := by ring
      _ = (((s ^ d - 1 : Nat) : ZMod (L ^ 2)) * b) *
            ((s : ZMod (L ^ 2)) + u0) := by rw [hu0]; ring
      _ = (L : ZMod (L ^ 2)) *
            ((((s ^ d - 1) / L : Nat) : ZMod (L ^ 2)) * b *
              ((s : ZMod (L ^ 2)) + u0)) := by rw [hA]; ring
  have hopposite : IsUnit
      ((Q : ZMod (L ^ 2)) - ((u⁻¹ : (ZMod (L ^ 2))ˣ) : ZMod (L ^ 2)) ^ 2) := by
    apply zmod_square_unit_of_prime_reductions L _
    intro q hq hqL
    letI : NeZero q := ⟨hq.ne_zero⟩
    letI : Fact q.Prime := ⟨hq⟩
    have hqnotS : ¬q ∣ s := by
      simpa [L, s, d] using parameter_rough_prime_not_auxS p n q hp hn hq hqL
    have huq := zmod_square_cast_reduction L q s hqL u0 hredMod
    let homq : ZMod (L ^ 2) →+* ZMod q :=
      ZMod.castHom (Nat.dvd_trans hqL (dvd_pow_self L (by decide))) (ZMod q)
    have hhom : homq = ZMod.castHom
        (Nat.dvd_trans hqL (dvd_pow_self L (by decide))) (ZMod q) := by
      apply RingHom.ext
      intro x
      rfl
    have huq' : homq (u : ZMod (L ^ 2)) = (s : ZMod q) := by
      rw [huval, hhom]
      exact huq
    have hsne : (s : ZMod q) ≠ 0 := by
      intro hz
      exact hqnotS ((ZMod.natCast_eq_zero_iff s q).mp hz)
    have hmapInv : homq ((u⁻¹ : (ZMod (L ^ 2))ˣ) : ZMod (L ^ 2)) =
        (s : ZMod q)⁻¹ := by
      have hmulVal : (u : ZMod (L ^ 2)) *
          ((u⁻¹ : (ZMod (L ^ 2))ˣ) : ZMod (L ^ 2)) = 1 := by simp
      have hmulMap := congrArg homq hmulVal
      rw [map_mul] at hmulMap
      apply eq_inv_of_mul_eq_one_right
      calc
        (s : ZMod q) * homq ((u⁻¹ : (ZMod (L ^ 2))ˣ) : ZMod (L ^ 2)) =
            homq (u : ZMod (L ^ 2)) * homq
              ((u⁻¹ : (ZMod (L ^ 2))ˣ) : ZMod (L ^ 2)) := by rw [huq']
        _ = 1 := by simpa using hmulMap
    have hQeq : (Q : ZMod q) = (s : ZMod q) ^ 2 := by
      simp [Q, s, auxiliaryQ, auxiliaryS]
    have hnonzero : (Q : ZMod q) - (s : ZMod q)⁻¹ ^ 2 ≠ 0 := by
      intro hz
      have hfour : (s : ZMod q) ^ 4 = 1 := by
        rw [hQeq] at hz
        have hmul : (s : ZMod q) ^ 2 *
            ((s : ZMod q) ^ 2 - (s : ZMod q)⁻¹ ^ 2) = 0 := by
          rw [hz]
          ring
        rw [mul_sub] at hmul
        have hinv : (s : ZMod q) ^ 2 * (s : ZMod q)⁻¹ ^ 2 = 1 := by
          field_simp [hsne]
        rw [hinv] at hmul
        ring_nf at hmul
        have hpow4 : (s : ZMod q) ^ 4 = 1 := by linear_combination hmul
        exact hpow4
      have hfour' : ((s ^ 4 : Nat) : ZMod q) = ((1 : Nat) : ZMod q) := by
        rw [Nat.cast_pow, Nat.cast_one]
        exact hfour
      have hmod : Nat.ModEq q (s ^ 4) 1 :=
        (ZMod.natCast_eq_natCast_iff (s ^ 4) 1 q).mp hfour' 
      have hsub : Nat.ModEq q (s ^ 4 - 1) 0 := by
        simpa using Nat.ModEq.sub_right (Nat.one_le_pow 4 s (auxiliaryS_pos hp)) (by norm_num) hmod
      have hdiv : q ∣ s ^ 4 - 1 :=
        Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using hsub)
      have hden : Nat.Coprime L (2 * Q * (Q ^ 2 - 1)) := by
        simpa [L, Q] using (parameter_denominator_coprime p n hp hn)
      have hqDen : q ∣ 2 * Q * (Q ^ 2 - 1) := by
        have hpow : Q ^ 2 = s ^ 4 := by
          change (auxiliaryS p n ^ 2) ^ 2 = auxiliaryS p n ^ 4
          rw [← pow_mul]
        have hqQ : q ∣ Q ^ 2 - 1 := by rw [hpow]; exact hdiv
        exact dvd_mul_of_dvd_right hqQ (2 * Q)
      have hg : q ∣ Nat.gcd L (2 * Q * (Q ^ 2 - 1)) := Nat.dvd_gcd hqL hqDen
      rw [Nat.Coprime.gcd_eq_one hden] at hg
      exact hq.not_dvd_one hg
    have hqQmap : homq (Q : ZMod (L ^ 2)) = (Q : ZMod q) := by
      change homq (Q : ZMod (L ^ 2)) = (Q : ZMod q)
      exact map_natCast homq Q
    have hmapOpp : homq ((Q : ZMod (L ^ 2)) -
        ((u⁻¹ : (ZMod (L ^ 2))ˣ) : ZMod (L ^ 2)) ^ 2) =
        (Q : ZMod q) - (s : ZMod q)⁻¹ ^ 2 := by
      simp only [map_sub, map_pow, hqQmap, hmapInv]
    intro hz
    have hz' : (Q : ZMod q) - (s : ZMod q)⁻¹ ^ 2 = 0 := by
      rw [← hmapOpp]
      simpa [homq] using hz
    exact hnonzero hz'

  refine ⟨{
    u := u
    reduction := ?_
    square_mod_L := ?_
    root := ?_
    defectUnit := hdefUnit.unit
    defect := ?_
    opposite_defect := hopposite
  }⟩
  · change u0.val % L = s % L
    exact hredMod
  · change u0.val ^ 2 % L = s ^ 2 % L
    exact hredSquare
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, huval]
    simpa [d] using hroot
  · simpa only [IsUnit.unit_spec, Q, auxiliaryQ, auxiliaryS, u, huval] using hdefect

end FixedDLP
