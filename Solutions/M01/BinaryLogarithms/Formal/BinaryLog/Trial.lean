/- MIT License. Ported from kzoacn/binary-logarithms. -/
import Solutions.M01.BinaryLogarithms.Formal.BinaryLog.PrimePower
import Mathlib.Data.Nat.MaxPowDiv
set_option autoImplicit true

/-!
# Trial division with a known bound on the prime factors

The loop only visits the candidates from `B` down to `1`. At a prime
divisor, division by its maximal power removes all occurrences at once.
The proof that the remaining integer is one uses the bound on its prime
divisors. No loop searches up to the original integer `S`.
-/

namespace BinaryLog.PrimePower

private theorem one_of_bound_zero {S : ℕ}
    (hb : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ 0) : S = 1 := by
  by_contra h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  exact hp.pos.not_ge (hb p hp hd)

private noncomputable def trial : (B S : ℕ) → 0 < S → (∀ p : ℕ, p.Prime → p ∣ S → p ≤ B) → Factors S
  | 0, _, _, hb => (one_of_bound_zero hb).symm ▸ Factors.nil
  | B+1, S, hs, hb =>
    if h : B+1 ∣ S ∧ (B+1).Prime then
      have he : 0 < multiplicity (B+1) S :=
        (Nat.pow_dvd_iff_le_multiplicity h.2.ne_one hs.ne').mp (by rw [pow_one]; exact h.1)
      have hd : S.divMaxPow (B+1) ∣ S :=
        ⟨_,(Nat.divMaxPow_mul_pow_padicValNat (B+1) S).symm⟩
      have hn := Nat.not_dvd_divMaxPow h.2.one_lt hs.ne'
      have hc := (h.2.coprime_iff_not_dvd.mpr hn).pow_left (multiplicity (B+1) S)
      have ht : ∀ p : ℕ, p.Prime → p ∣ S.divMaxPow (B+1) → p ≤ B :=
        fun p hp hdiv => Nat.le_of_lt_succ <|
          lt_of_le_of_ne (hb p hp (hdiv.trans hd)) (fun heq => by subst p; exact hn hdiv)
      (Nat.pow_multiplicity_mul_divMaxPow (B+1) S) ▸
        Factors.cons h.2 he hc (trial B _ (Nat.pos_of_dvd_of_pos hd hs) ht)
    else
      have ht : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ B :=
        fun p hp hd => Nat.le_of_lt_succ <|
          lt_of_le_of_ne (hb p hp hd) (fun heq => by subst p; exact h ⟨hd,hp⟩)
      trial B S hs ht

/-- Produce a factor list for the smooth part using an explicit bound on
its primes. The integer being factored need not be smaller than the bound. -/
noncomputable def fromBound {S : ℕ} (B : ℕ) (hp : 0 < S)
    (hb : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ B) : Factors S :=
  trial B S hp hb

end BinaryLog.PrimePower
