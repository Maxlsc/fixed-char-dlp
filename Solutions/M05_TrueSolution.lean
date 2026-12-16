import Solutions.M05_Interface
import Solutions.M05b_Algebra

/-!
The positive construction for the specific pencils used in Lemma 5.2.
The geometric hypotheses are explicit. See M05b_Example for the obstruction
to deducing them for an arbitrary QuarticCirclePresentation.
-/
namespace FixedDLP.Prove2Me
open FixedPrimeDLP FixedDLP

noncomputable section
namespace M05b

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
    {G : CurvePackage I} (P : ParameterFacts p n) (R : QuarticCirclePresentation G)

local notation "L" => roughPart p n
local notation "s" => (auxiliaryS p n : ZMod L)
local notation "d" => extensionDegree n

def alphaUnit (G : CurvePackage I) (z : RawSamples G) : G.fiber.Jˣ :=
  Units.mk0 _ (G.alpha_away _ z.property)

def characterFactor (x : Gamma R) : ZMod L := s ^ ((d - (R.index x).val) % d)

omit [NeZero p] in
include P in
lemma s_period : s ^ d = 1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr P.rough_dvd_s_power
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (auxiliaryS_pos P.prime)),
    Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h
  exact h

omit [NeZero p] in
include P in
lemma s_unit : IsUnit s := by
  suffices he : s * s ^ (d - 1) = 1 from ⟨⟨s, s ^ (d - 1), he, (mul_comm _ _).trans he⟩, rfl⟩
  rw [← pow_succ', Nat.sub_add_cancel (by have := extensionDegree_ge_four n; omega)]
  exact s_period P

include P in
lemma char_cancel (x : Gamma R) :
    characterFactor R x * s ^ (R.index x).val = 1 := by
  have hpos : 0 < d := lt_of_lt_of_le (by decide : 0 < 4) (extensionDegree_ge_four n)
  let : NeZero d := ⟨hpos.ne'⟩
  rw [characterFactor, ← pow_add]
  refine (pow_eq_pow_of_modEq (n := d) (b := d) ?_ (s_period P)).trans (s_period P)
  have hm := Nat.mod_modEq (d - (R.index x).val) d
  apply (hm.add_right _).trans
  rw [Nat.sub_add_cancel (ZMod.val_lt (R.index x)).le]

include P in
lemma idx_mul (x y : Gamma R) :
    s ^ (R.index (x + y)).val = s ^ (R.index x).val * s ^ (R.index y).val := by
  let : NeZero d := ⟨by have := extensionDegree_ge_four n; omega⟩
  rw [← pow_add]
  apply pow_eq_pow_of_modEq _ (s_period P)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, map_add]

/-- The divisor weight, the degree-two fibers and the two evaluations at
the Lang fiber. The graph and plane are multiplied by their coefficient
conjugates, hence the factors of two. -/
structure SectionWeights
    (χ : G.fiber.Jˣ →* Multiplicative (ZMod L)) where
  D : Type
  [group : AddCommGroup D]
  W : D →+ ZMod L
  pt : Gamma R → D
  center : Gamma R
  trace : center + R.sigma center = R.twisted G.core.b
  frob : ∀ t, W (pt (-R.sigma t)) = W (pt t)
  translate : ∀ t v, v + R.sigma v = 0 →
    W (pt (t + v)) = characterFactor R v * W (pt t)
  fiber : Option R.k2 → D
  fiber_at : ∀ t, fiber (R.plus t) = pt (t - center) +
    pt (R.twisted G.core.b + R.rational G.core.Rstar - t - center)
  shiftedPole : D
  pole_weight : W shiftedPole = (auxiliaryQ p n : ZMod L) * W (fiber none)
  norm : T0Nonzero G → Option G.fiber.k → Option G.fiber.k → G.fiber.Jˣ
  graph : ∀ r A B, 2 * W
    ((∑ x : Option R.k2, (R.planes r A B).rootWeight (auxiliaryQ p n) x • fiber x)
      - (auxiliaryQ p n + 1) • fiber none) = (χ (norm r A B)).toAdd
  plane : ∀ (r : T0Nonzero G) A B, 2 * W
    ((((R.divisors A).map (fun t => t - R.twisted r.val)).map
          (fun t => pt (t - center))).sum +
     (((R.divisors B).map (fun t => t + R.twisted r.val)).map
          (fun t => pt (t - center))).sum - fiber none - shiftedPole) =
    (χ (norm r A B)).toAdd
  vertical : ∀ z : RawSamples G, ∃ v : Gamma R,
    v + R.sigma v = -R.twisted (G.core.twist_map (R.sampleLift z)) ∧ R.index v = 0 ∧
    2 * (W (pt v) - W (pt 0)) = (χ (alphaUnit G z)).toAdd

attribute [instance] SectionWeights.group

namespace SectionWeights

variable {R} {χ : G.fiber.Jˣ →* Multiplicative (ZMod (roughPart p n))}
    (H : SectionWeights R χ)

def lifted (v : Gamma R) := s * s ^ (R.index v).val * H.W (H.pt v)

def scalar (a : T1 G) := H.lifted (R.trace_surjective (-a)).choose

include P in
lemma scalar_at {v : Gamma R} {a : T1 G} (hv : v + R.sigma v = -R.twisted a) :
    H.scalar a = H.lifted v := by
  let x := (R.trace_surjective (-a)).choose
  have hx : x + R.sigma x = -R.twisted a := (R.trace_surjective (-a)).choose_spec.trans
    (map_neg _ _)
  have hz : v - x + R.sigma (v - x) = 0 := by
    rw [map_sub, show v - x + (R.sigma v - R.sigma x) =
      (v + R.sigma v) - (x + R.sigma x) by abel, hx, hv, sub_self]
  change H.lifted x = H.lifted v
  conv_rhs => rw [show v = x + (v - x) by abel]
  rw [lifted, lifted, idx_mul P, H.translate _ _ hz]
  calc
    _ = s * s ^ (R.index x).val * H.W (H.pt x) *
        (characterFactor R (v - x) * s ^ (R.index (v - x)).val) := by
      rw [char_cancel P, mul_one]
    _ = _ := by ring

include P in
lemma even (a : T1 G) : H.scalar (-a) = H.scalar a := by
  obtain ⟨v, hv⟩ := R.trace_surjective (-a)
  rw [map_neg] at hv
  have ht : -R.sigma v + R.sigma (-R.sigma v) = -R.twisted (-a) := by
    rw [map_neg, R.involution, ← neg_add_rev, hv, map_neg]
  have hi : R.index (-R.sigma v) = R.index v := by
    rw [map_neg, neg_eq_iff_add_eq_zero, ← map_add, add_comm, hv, map_neg,
      R.index_agrees _ 0 (by rw [R.twisted_fixed, sub_self, map_zero]), map_zero, neg_zero]
  rw [H.scalar_at P ht, H.scalar_at P hv, lifted, lifted, hi, H.frob]

include P in
lemma theta_at (t : Gamma R) : theta R H.scalar t =
    s * characterFactor R H.center * H.W (H.pt (t - H.center)) := by
  have hex : ∃ a, R.twisted a = R.twisted G.core.b - t - R.sigma t := by
    apply (R.fixed_image _).mp
    rw [map_sub, map_sub, R.twisted_fixed, R.involution]
    abel
  have ht : t - H.center + R.sigma (t - H.center) = -R.twisted hex.choose := by
    rw [hex.choose_spec, ← H.trace, map_sub]
    abel
  unfold theta
  rw [dite_eq_left hex, H.scalar_at P ht, lifted]
  change characterFactor R t * _ = _
  have hf : characterFactor R t * s ^ (R.index (t - H.center)).val =
      characterFactor R H.center := by
    have h := char_cancel P R t
    have he := idx_mul P R (t - H.center) H.center
    rw [sub_add_cancel] at he
    rw [he] at h
    calc
      _ = characterFactor R t * s ^ (R.index (t - H.center)).val *
        (characterFactor R H.center * s ^ (R.index H.center).val) := by
          rw [char_cancel P, mul_one]
      _ = characterFactor R H.center * (characterFactor R t *
          (s ^ (R.index (t - H.center)).val * s ^ (R.index H.center).val)) := by ring
      _ = _ := by rw [h, mul_one]
  rw [← hf]
  ring

include P in
lemma section_sum (r : T0Nonzero G) (A B : Option G.fiber.k) :
    ∑ x : Option R.k2, ((R.planes r A B).rootWeight (auxiliaryQ p n) x : ZMod L) *
      H.W (H.fiber x) =
    (((R.divisors A).map (fun t => t - R.twisted r.val)).map
        (fun t => H.W (H.pt (t - H.center)))).sum +
    (((R.divisors B).map (fun t => t + R.twisted r.val)).map
        (fun t => H.W (H.pt (t - H.center)))).sum := by
  have hc : IsUnit (2 : ZMod L) := by
    have hh : Nat.Coprime 2 L := by
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      intro hd
      have h := P.rough _ Nat.prime_two hd
      have hq := auxiliaryQ_pos (n := n) P.prime
      omega
    simpa using (ZMod.isUnit_iff_coprime 2 L).mpr hh
  have he := hc.mul_right_inj.mp ((H.graph r A B).trans (H.plane r A B).symm)
  simp only [map_sub, map_add, map_sum, map_multiset_sum, map_nsmul, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, H.pole_weight, Multiset.map_map, Function.comp_def] at he
  simp only [Multiset.map_map, Function.comp_def]
  linear_combination he

def solution (P : ParameterFacts p n) : CircleSolution R where
  scalar := H.scalar
  point := fun x => s * characterFactor R H.center * H.W (H.fiber x)
  even := H.even P
  fiber_equations := by
    intro t
    rw [H.fiber_at, map_add, mul_add, H.theta_at P, H.theta_at P]
  circle_equations := by
    intro r A B
    simp only [H.theta_at P, Multiset.sum_map_mul_left]
    rw [← mul_add, ← H.section_sum P, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

include P in
lemma logs (z : RawSamples G) :
    tableProjection (H.solution P) z = (χ (rawRatio G z)).toAdd := by
  have he : rawRatio G z = alphaUnit G z / alphaUnit G G.rawBase := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    rfl
  rw [he, map_div, tableProjection]
  change 2 * s⁻¹ * (H.scalar _ - H.scalar _) =
    (χ (alphaUnit G z)).toAdd - (χ (alphaUnit G G.rawBase)).toAdd
  obtain ⟨x, hx, ix, wx⟩ := H.vertical z
  obtain ⟨y, hy, iy, wy⟩ := H.vertical G.rawBase
  rw [H.scalar_at P hx, H.scalar_at P hy, lifted, lifted, ix, iy, ZMod.val_zero, pow_zero,
    ← wx, ← wy]
  linear_combination (2 * (H.W (H.pt x) - H.W (H.pt y))) *
    ZMod.inv_mul_of_unit s (s_unit P)

end SectionWeights
end M05b

/-- A sufficient geometric hypothesis for a specified presentation.
It is only needed for surjective characters. -/
theorem sol_m05b_true_solution_of_weights {p n : ℕ} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (P : ParameterFacts p n)
    (G : CurvePackage I) (Pres : QuarticCirclePresentation G)
    (dec : TwoRoundDecoder G.interpolation)
    (geom : ∀ χ : G.fiber.Jˣ →* Multiplicative (ZMod (roughPart p n)),
      Function.Surjective χ → Nonempty (M05b.SectionWeights Pres χ)) :
    Nonempty (TrueSolutionData G Pres) := by
  obtain ⟨C, χ, hsurj, hpow⟩ := M05b.coordinates_character P G
  obtain ⟨H⟩ := geom χ hsurj
  apply M05b.assemble P dec C χ hpow 1 (H.solution P) _ hsurj
  intro z
  rw [Units.val_one, one_mul, H.logs P]

#print axioms sol_m05b_true_solution_of_weights

end
end FixedDLP.Prove2Me
