import Solutions.M05_Interface

namespace FixedDLP.Prove2Me
open FixedPrimeDLP FixedDLP

namespace M05b

section Cyclic
variable {A : Type} [CommGroup A] {L S : ℕ}

lemma powers_iff {t : A} (ht : orderOf t = L) (i j : ℕ) :
    t ^ i = t ^ j ↔ (i : ZMod L) = j := by
  rw [pow_eq_pow_iff_modEq, ht, ZMod.natCast_eq_natCast_iff]

lemma powers_inj [NeZero L] {t : A} (ht : orderOf t = L) {i j : ZMod L}
    (h : t ^ i.val = t ^ j.val) : i = j := by
  simpa only [ZMod.natCast_zmod_val] using (powers_iff ht _ _).mp h

variable [Finite A] [IsCyclic A]

/-- Every element of order L generates the entire L-torsion subgroup. -/
lemma torsion_eq [NeZero L] {t : A} (ht : orderOf t = L) :
    Subgroup.zpowers t = lPart A L := by
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem ?_) ?_
  · show t ^ L = 1
    rw [← ht, pow_orderOf_eq_one]
  · obtain ⟨y, hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := lPart A L)
    rw [Nat.card_zpowers, ht, ← hy]
    apply Nat.le_of_dvd (NeZero.pos L)
    apply orderOf_dvd_of_pow_eq_one
    exact Subtype.ext (show (y.val : A) ^ L = 1 from y.property)

lemma order_step (hc : Nat.card A = S * L) :
    ∃ x : A, orderOf (x ^ S) = L := by
  have hs : 0 < S := Nat.pos_of_ne_zero fun e =>
    (Nat.card_pos (α := A)).ne' (by rw [hc, e, zero_mul])
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  refine ⟨x, ?_⟩
  rw [orderOf_pow_of_dvd hs.ne' (by rw [hx, hc]; exact dvd_mul_right _ _),
    hx, hc, Nat.mul_div_cancel_left _ hs]

/-- Project by the S-th power, using a prescribed generator of order L.
This works even if S and L have a common prime factor. -/
lemma coordinates_at [NeZero L] (hc : Nat.card A = S * L)
    (t : A) (ht : orderOf t = L) :
    ∃ C : CyclicLCoordinates A S L, C.generator = t := by
  have hex (w : A) : ∃ i : ZMod L, w ^ S = t ^ i.val := by
    have hm : w ^ S ∈ Subgroup.zpowers t := by
      rw [torsion_eq ht]
      show (w ^ S) ^ L = 1
      rw [← pow_mul, ← hc, pow_card_eq_one']
    obtain ⟨m, hm⟩ := (show w ^ S ∈ Submonoid.powers t from
      mem_powers_iff_mem_zpowers.mpr hm)
    refine ⟨m, ?_⟩
    change t ^ m = w ^ S at hm
    rw [← hm, powers_iff ht, ZMod.natCast_zmod_val]
  choose e he using hex
  let c : A →* Multiplicative (ZMod L) :=
    { toFun := fun w => Multiplicative.ofAdd (e w)
      map_one' := by
        change e 1 = 0
        apply powers_inj ht
        rw [← he, one_pow, ZMod.val_zero, pow_zero]
      map_mul' := by
        intro x y
        change e (x * y) = e x + e y
        apply powers_inj ht
        rw [← he, mul_pow, he x, he y, ← pow_add, powers_iff ht, Nat.cast_add]
        simp only [ZMod.natCast_zmod_val] }
  have hon : Function.Surjective c := by
    obtain ⟨x, hx⟩ := order_step hc
    intro i
    have hm : t ^ i.toAdd.val ∈ Subgroup.zpowers (x ^ S) := by
      rw [torsion_eq hx, ← torsion_eq ht]
      exact Subgroup.npow_mem_zpowers _ _
    obtain ⟨m, hm⟩ := (show t ^ i.toAdd.val ∈ Submonoid.powers (x ^ S) from
      mem_powers_iff_mem_zpowers.mpr hm)
    refine ⟨x ^ m, ?_⟩
    change e (x ^ m) = i.toAdd
    apply powers_inj ht
    rw [← he, pow_right_comm]
    exact hm
  exact ⟨⟨t, ht, by rw [← torsion_eq ht]; exact Subgroup.mem_zpowers _,
    by rw [← torsion_eq ht, Nat.card_zpowers, ht], c, hon, he,
    fun w i h => powers_inj ht (h.trans (he w))⟩, rfl⟩

end Cyclic

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
    (P : ParameterFacts p n) (G : CurvePackage I)

lemma fiber_card : Nat.card G.fiber.Jˣ = fiberGroupSize p n := by
  rw [Nat.card_units, Nat.card_eq_fintype_card, G.fiber.card_J]
  rfl

include P in
lemma coordinates_character :
    ∃ (C : CyclicLCoordinates I.Fˣ (S0 p n) (roughPart p n))
      (χ : G.fiber.Jˣ →* Multiplicative (ZMod (roughPart p n))),
      Function.Surjective χ ∧ ∀ v : G.fiber.Jˣ,
        v ^ (fiberGroupSize p n / roughPart p n) =
          (Units.map G.fiber.embed.toMonoidHom C.generator) ^ (χ v).toAdd.val := by
  let : NeZero (roughPart p n) := ⟨P.rough_pos.ne'⟩
  have hF : Nat.card I.Fˣ = S0 p n * roughPart p n := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, I.cardinality, ← P.factorization]
    rfl
  obtain ⟨x, hx⟩ := order_step hF
  obtain ⟨C, _⟩ := coordinates_at hF _ hx
  have hJ : Nat.card G.fiber.Jˣ = fiberGroupSize p n / roughPart p n * roughPart p n :=
    (fiber_card G).trans (Nat.div_mul_cancel P.rough_dvd_fiber).symm
  have he : orderOf (Units.map G.fiber.embed.toMonoidHom C.generator) = roughPart p n :=
    (orderOf_injective _ (Units.map_injective G.fiber.embed.injective) _).trans C.generator_order
  obtain ⟨D, hD⟩ := coordinates_at hJ _ he
  exact ⟨C, D.coordinate, D.surjective, by rw [← hD]; exact D.projection⟩

/-- A proper span in Z/L has positive cardinality strictly less than L.
Its cardinality annihilates every entry. -/
lemma pivot_of_no_annihilator {L : ℕ} [NeZero L] {X : Type} [Fintype X]
    (v : X → ZMod L)
    (h : ∀ a : ℕ, 0 < a → a < L → (∀ x, (a : ZMod L) * v x = 0) → False) :
    ∃ c : X → ZMod L, ∑ x, c x * v x = 1 := by
  let U := Submodule.span (ZMod L) (Set.range v)
  have hlarge : L ≤ Nat.card U := by
    by_contra! hlt
    apply h (Nat.card U) Nat.card_pos hlt
    intro x
    let y : U := ⟨v x, Submodule.subset_span (Set.mem_range_self x)⟩
    have hz := congrArg U.subtype (card_nsmul_eq_zero' : Nat.card U • y = 0)
    rw [map_nsmul, map_zero, nsmul_eq_mul] at hz
    exact hz
  have hle : Nat.card (ZMod L) ≤ Nat.card U := by
    rwa [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨y, hy⟩ := (U.subtype_injective.bijective_of_nat_card_le hle).2 1
  have hmem : (1 : ZMod L) ∈ U := hy ▸ y.property
  simpa only [smul_eq_mul] using
    (Submodule.mem_span_range_iff_exists_fun (ZMod L)).mp hmem

variable {G} {Pres : QuarticCirclePresentation G}
    (dec : TwoRoundDecoder G.interpolation)
    (C : CyclicLCoordinates I.Fˣ (S0 p n) (roughPart p n))
    (χ : G.fiber.Jˣ →* Multiplicative (ZMod (roughPart p n)))
    (hχ : ∀ v : G.fiber.Jˣ, v ^ (fiberGroupSize p n / roughPart p n) =
      (Units.map G.fiber.embed.toMonoidHom C.generator) ^ (χ v).toAdd.val)
    (κ : (ZMod (roughPart p n))ˣ) (s : CircleSolution Pres)
    (ht : ∀ z, tableProjection s z = κ.val * (χ (rawRatio G z)).toAdd)

lemma pullback_units (G : CurvePackage I) {a : ℕ} (ha : a < roughPart p n)
    (z : Samples G.interpolation) :
    rawRatio G (G.pullback z) ^ ((fiberGroupSize p n / roughPart p n) * a) =
      (factorUnit G.interpolation G.sampleBase)⁻¹ ^ ((fiberGroupSize p n / roughPart p n) * a) *
      factorUnit G.interpolation z ^ ((fiberGroupSize p n / roughPart p n) * a) := by
  rw [← mul_pow, mul_comm _ (factorUnit _ z), ← div_eq_mul_inv]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
  exact G.pullback_power a ha z

include P dec in
lemma raw_detects {a : ℕ} (ha : 0 < a) (haL : a < roughPart p n)
    (hpow : ∀ z, rawRatio G z ^ ((fiberGroupSize p n / roughPart p n) * a) = 1) :
    False := by
  let m := fiberGroupSize p n / roughPart p n
  have hm : m * roughPart p n = fiberGroupSize p n := Nat.div_mul_cancel P.rough_dvd_fiber
  have hN : 0 < fiberGroupSize p n := (fiber_card G) ▸ Nat.card_pos
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun e => hN.ne' (by rw [← hm, e, zero_mul])
  have hx : m * a < fiberGroupSize p n := (Nat.mul_lt_mul_of_pos_left haL hmpos).trans_eq hm
  apply (Nat.mul_pos hmpos ha).ne'
  apply dec.uniqueness _ 0 hx hN ((factorUnit _ G.sampleBase)⁻¹ ^ (m * a)) 1
  intro z
  have he := (pullback_units G haL z).symm.trans (hpow _)
  have he' := congrArg Units.val he
  rw [Units.val_mul, Units.val_pow_eq_pow_val (factorUnit _ z), Units.val_one] at he'
  rw [pow_zero, mul_one, Units.val_one]
  exact he'

include P dec hχ ht in
lemma unit_pivot :
    ∃ c : RawSamples G → ZMod (roughPart p n), ∑ z, c z * tableProjection s z = 1 := by
  let : NeZero (roughPart p n) := ⟨P.rough_pos.ne'⟩
  apply pivot_of_no_annihilator
  intro a ha haL hz
  apply raw_detects P dec ha haL
  intro z
  have hzero : (a : ZMod (roughPart p n)) * (χ (rawRatio G z)).toAdd = 0 := by
    apply κ.isUnit.mul_right_inj.mp
    rw [← mul_assoc, mul_comm κ.val, mul_assoc, ← ht, hz z, mul_zero]
  rw [pow_mul, hχ, ← pow_mul, ← pow_zero (Units.map _ C.generator),
    powers_iff ((orderOf_injective _ (Units.map_injective G.fiber.embed.injective)
      C.generator).trans C.generator_order), Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_zero,
    mul_comm]
  exact hzero

include P hχ ht in
lemma power_identity (w : I.Fˣ) (z : Samples G.interpolation) :
    (Units.map G.fiber.embed.toMonoidHom w) ^
      (S0 p n * (tableProjection s (G.pullback z)).val) =
    (factorUnit G.interpolation G.sampleBase)⁻¹ ^
        ((fiberGroupSize p n / roughPart p n) * (scaledCoordinate C κ w).val) *
      factorUnit G.interpolation z ^
        ((fiberGroupSize p n / roughPart p n) * (scaledCoordinate C κ w).val) := by
  let : NeZero (roughPart p n) := ⟨P.rough_pos.ne'⟩
  have he : orderOf (Units.map G.fiber.embed.toMonoidHom C.generator) = roughPart p n :=
    (orderOf_injective _ (Units.map_injective G.fiber.embed.injective) _).trans C.generator_order
  rw [← pullback_units G (ZMod.val_lt (scaledCoordinate C κ w)), pow_mul, ← map_pow,
    C.projection, map_pow, pow_mul (rawRatio G _), hχ, ← pow_mul, ← pow_mul, powers_iff he,
    Nat.cast_mul, Nat.cast_mul]
  simp only [ZMod.natCast_zmod_val, ht, scaledCoordinate]
  ring

include P dec hχ ht in
theorem assemble (hsurj : Function.Surjective χ) : Nonempty (TrueSolutionData G Pres) := by
  obtain ⟨c, hc⟩ := unit_pivot P dec C χ hχ κ s ht
  exact ⟨⟨s, c, hc, C, κ, χ, hsurj, hχ, ht, power_identity P C χ hχ κ s ht⟩⟩

end M05b
end FixedDLP.Prove2Me
