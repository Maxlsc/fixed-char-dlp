import Solutions.M05_Interface

namespace FixedDLP.Prove2Me.M05c
open FixedDLP
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {p n : ℕ}

def reduce (l : ℕ) : ZMod (l^2) →+* ZMod l :=
  ZMod.castHom (dvd_pow_self l (by decide : 2 ≠ 0)) _

theorem kernel_dvd {l : ℕ} [NeZero l] (a : ZMod (l^2)) :
    reduce l a = 0 ↔ (l : ZMod (l^2)) ∣ a := by
  constructor
  · intro ha
    have h : (a.val : ZMod l) = 0 := by rw [← map_natCast (reduce l), ZMod.natCast_zmod_val, ha]
    obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h
    exact ⟨c, by simpa using congrArg (fun i : ℕ => (i : ZMod (l^2))) hc⟩
  · rintro ⟨c,rfl⟩
    simp

theorem kill_L {l : ℕ} [NeZero l] (x : ZMod (l^2)) (hx : (l : ZMod (l^2)) * x = 0) :
    reduce l x = 0 := by
  have e : ((l * x.val : ℕ) : ZMod (l^2)) = 0 := by simpa
  have d := (ZMod.natCast_eq_zero_iff _ _).mp e
  have d' : l*l ∣ l*x.val := (sq l) ▸ d
  have dl := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos l) d'
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact dl

theorem lift_unit {l : ℕ} [NeZero l] (a : ZMod (l^2)) (hu : IsUnit (reduce l a)) :
    IsUnit a := by
  rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.isUnit_iff_coprime] at hu
  simpa using (ZMod.isUnit_iff_coprime a.val (l^2)).mpr (hu.pow_right 2)

theorem mod_pow {A : Type} [Monoid A] {x : A} {d : ℕ} (hx : x ^ d = 1) (i : ℕ) :
    x ^ (i % d) = x ^ i := by
  conv => rhs; rw [← Nat.mod_add_div i d, pow_add, pow_mul, hx, one_pow, mul_one]

theorem big (P : ParameterFacts p n) : 16 * extensionDegree n + 40 ≤ auxiliaryQ p n := by
  have hl := (le_max_left _ _).trans P.s_large
  unfold multiplicityParameter at hl
  have hq : auxiliaryS p n ≤ auxiliaryQ p n := Nat.le_self_pow (by decide) _
  rcases factorDegree_cases n with h | h <;> rw [h] at hl <;> omega

theorem small_unit (P : ParameterFacts p n) {a : ℕ} (ha : 0 < a) (h : a ≤ 2 * auxiliaryQ p n) :
    IsUnit (a : ZMod (roughPart p n ^ 2)) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  exact Nat.coprime_of_dvd fun r hr hd he => (P.rough r hr he).not_ge ((Nat.le_of_dvd ha hd).trans h)

theorem rho_unit (P : ParameterFacts p n) :
    IsUnit ((auxiliaryQ p n : ZMod (roughPart p n ^ 2)) + 1) := by
  have := big P
  simpa using small_unit P (a := auxiliaryQ p n + 1) (by omega) (by omega)

theorem red_u (P : ParameterFacts p n) (U : PrecisionLift p n) :
    reduce (roughPart p n) U.u.val = auxiliaryS p n := by
  let : NeZero (roughPart p n) := ⟨P.rough_pos.ne'⟩
  rw [← ZMod.natCast_zmod_val U.u.val, map_natCast, ZMod.natCast_eq_natCast_iff]
  exact U.reduction

theorem units_z (P : ParameterFacts p n) (U : PrecisionLift p n) :
    IsUnit ((U.u ^ 2).val - 1) ∧ IsUnit ((U.u ^ 2).val ^ 2 - 1) := by
  let : NeZero (roughPart p n) := ⟨P.rough_pos.ne'⟩
  have hq := big P
  have h1 := (small_unit P (a := auxiliaryQ p n - 1) (by omega) (by omega)).map (reduce _)
  rw [map_natCast, Nat.cast_sub (by omega), Nat.cast_one] at h1
  have h2 := (rho_unit P).map (reduce _)
  rw [map_add,map_natCast,map_one] at h2
  have hz : reduce (roughPart p n) (U.u ^ 2).val = auxiliaryQ p n := by
    rw [Units.val_pow_eq_pow_val, map_pow, red_u P, auxiliaryQ, Nat.cast_pow]
  constructor <;> apply lift_unit
  · rwa [map_sub,hz,map_one]
  · rw [map_sub,map_pow,hz,map_one, ← one_pow 2, sq_sub_sq]
    exact h2.mul h1

theorem odd_inj {A : Type} [AddCommGroup A] (hodd : Odd (Nat.card (twoImage A)))
    {x y : A} (hx : x ∈ twoImage A) (hy : y ∈ twoImage A) (he : x+x=y+y) : x=y := by
  let z : twoImage A := ⟨x-y, (twoImage A).sub_mem hx hy⟩
  have hz : 2 • z = 0 := by
    apply Subtype.ext
    change 2 • (x-y) = (0:A)
    rw [nsmul_sub,two_nsmul,two_nsmul,he,sub_self]
  have ho : addOrderOf z ∣ 1 := by
    rw [← (Nat.coprime_two_left.mpr hodd).gcd_eq_one]
    exact Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz) (addOrderOf_dvd_natCard z)
  have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp ho
  rw [one_nsmul] at h
  exact sub_eq_zero.mp (congrArg Subtype.val h : x-y=0)

theorem odd_half {A : Type} [AddCommGroup A] (hodd : Odd (Nat.card (twoImage A)))
    (a : A) (ha : a ∈ twoImage A) (hne : a ≠ 0) :
    ∃ r : {r : A // r ∈ twoImage A ∧ r ≠ 0}, r.val+r.val = a := by
  have : Finite (twoImage A) := (Nat.card_pos_iff.mp (by obtain ⟨k,hk⟩ := hodd; omega)).2
  let dbl : twoImage A → twoImage A := fun x => x + x
  have hi : Function.Injective dbl := fun x y he =>
    Subtype.ext (odd_inj hodd x.property y.property (congrArg Subtype.val he))
  obtain ⟨r,hr⟩ := Finite.injective_iff_surjective.mp hi ⟨a,ha⟩
  have e : r.val+r.val = a := congrArg Subtype.val hr
  exact ⟨⟨r.val,r.property,fun h => hne (by simpa [h] using e.symm)⟩,e⟩

end
end FixedDLP.Prove2Me.M05c
