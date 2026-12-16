import Solutions.M04c_Samples
namespace FixedDLP.Prove2Me.M04c
open FixedDLP FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K]

variable {p n : ℕ} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I}
  (U : CurveCore F)
local notation "ι" => algebraMap F.k F.J
local notation "q" => auxiliaryQ p n


/-- Taking the actual image as the raw table provides the base and surjection together. -/
theorem assemble (D : InterpolationInstance F) (B : GeometricBranch U D) (π : F.k → F.k)
    (desc : ∀ z, z ∈ (omega q D.cubic).image π ↔ z ∈ omega q U.E ∧
      (4 ∣ n → ∃ V : (U.E.twist U.eta).Point,
        V ∈ twoImage (U.E.twist U.eta).Point ∧ twistX U.E U.eta V = some z))
    (power : ∀ (x y : F.k), x ∈ omega q D.cubic → y ∈ omega q D.cubic → ∀ j : ℕ,
      ((U.alpha - ι (π x)) / (U.alpha - ι (π y))) ^
          ((fiberGroupSize p n / roughPart p n) * j) =
      (D.factor.eval (ι x) / D.factor.eval (ι y)) ^
          ((fiberGroupSize p n / roughPart p n) * j)) :
    Nonempty (CurvePackage I) := by
  obtain ⟨z,hz⟩ := D.sample_nonempty
  refine ⟨{
    fiber := F
    core := U
    interpolation := D
    branch := B
    rawSamples := (omega q D.cubic).image π
    rawSamples_description := desc
    rawBase := ⟨π z,Finset.mem_image_of_mem π hz⟩
    alpha_away := fun x _ => alpha_away' U x
    pullback := fun x => ⟨π x.val, Finset.mem_image_of_mem π x.property⟩
    pullback_surjective := ?_
    sampleBase := ⟨z,hz⟩
    pullback_base := rfl
    pullback_power := fun j _ x => power _ _ x.property hz j
  }⟩
  rintro ⟨w,hw⟩
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
  exact ⟨⟨x,hx⟩,rfl⟩

lemma cancel (P : ParameterFacts p n) {p₂ p₁ p₀ x : F.k} (h₂ : p₂ ≠ 0)
    (hx : x ≠ 0) (j : ℕ) :
    (U.alpha - ι (project p₂ p₁ p₀ x)) ^ ((fiberGroupSize p n / roughPart p n)*j) =
    ((polyQ p₂ p₁ p₀ U.alpha).eval (ι x)) ^ ((fiberGroupSize p n / roughPart p n)*j) := by
  have he : (-p₂/x)^(q-1) = 1 := by
    rw [← F.card_k]
    exact FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero (neg_ne_zero.mpr h₂) hx)
  rw [Qeval h₂ hx, mul_pow, ← map_pow]
  obtain ⟨k,hk⟩ := m04_denominator_cancelled P
  rw [hk, pow_mul (-p₂/x), pow_mul (-p₂/x),he,one_pow,one_pow,map_one,one_mul]

lemma full_package (P : ParameterFacts p n) (FC : FloorCurveData F)
    (CS : CoreAndSplitData F FC) (h4 : ¬4 ∣ n) : Nonempty (CurvePackage I) := by
  have hc : ringChar F.k ≠ 2 := by rw [ringChar.eq F.k p]; have := P.odd_characteristic; omega
  have ho := FiniteField.odd_card_of_char_ne_two hc
  rw [F.card_k] at ho
  obtain ⟨hd,hm⟩ := FC.parity_not_four h4
  rw [← CS.core_m] at hm
  have ht := FC.twist_point_count CS.core.E CS.core.E_separable
  rw [← CS.core_eta,CS.core.point_count] at ht
  have hr := full_range CS.core.twist_map CS.Z0_twist_nonzero CS.twist_map_kernel
    (CS.core.twist_count.trans CS.core.quotient_twist_count.symm) (by omega)
  refine assemble CS.core (linearData CS.core FC h4)
    (.full ⟨h4,hd,hm,rfl,rfl,hr⟩) id ?_ ?_
  · intro z
    simp [linearData,h4]
  · intro x y _ _ j
    simp only [id,linearData, eval_sub,eval_X,eval_C]
    rw [← neg_sub (ι x), ← neg_sub (ι y),neg_div_neg_eq]

lemma volcano_package (P : ParameterFacts p n) (FC : FloorCurveData F)
    (CS : CoreAndSplitData F FC) (h4 : 4 ∣ n) : Nonempty (CurvePackage I) := by
  have : Fact p.Prime := ⟨P.prime⟩
  have hp3 := P.odd_characteristic
  have hc : ringChar F.k ≠ 2 := by rw [ringChar.eq F.k p]; omega
  have : NeZero (2 : F.k) := ⟨by
    intro he
    have h := (CharP.cast_eq_zero_iff F.k p 2).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega⟩
  have ho := FiniteField.odd_card_of_char_ne_two hc
  rw [F.card_k] at ho
  let U := CS.core
  have hm : 8 * extensionDegree n ∣ U.m := by rw [show U.m = FC.m from CS.core_m]; exact FC.parity_four h4
  have hm4 : 4 ∣ U.m := dvd_trans (by exact ⟨2*extensionDegree n, by ring⟩) hm
  obtain ⟨r,a,b,A⟩ := frame_of_two U.E U.E_separable U.two_torsion_floor
  have hZ := even_half U.two_torsion_floor (by rw [U.point_count]; exact hm4) A.root_ne A.root_two
  obtain ⟨W,hw⟩ := hZ
  obtain ⟨hs,hf,hsplit⟩ := A.split (A.square_of_half hw)
  have hord := A.ordinary hp3 U.E_ordinary
  have ht := A.twist_two U.eta_nonzero U.two_torsion_floor
  have he (E : CubicModel F.k) (h : E.polynomial.Separable) :
      Nat.card (E.twist U.eta).Point + Nat.card E.Point = 2 * (q+1) := by
    rw [show U.eta = FC.eta from CS.core_eta]
    exact FC.twist_point_count E h
  have h1 := he U.E U.E_separable
  have h2 := he _ hs
  have ht4 : 4 ∣ Nat.card (U.E.twist U.eta).Point := by
    have hcnt := U.point_count
    omega
  have hz := even_half ht ht4 CS.Z0_twist_nonzero CS.Z0_twist_two_torsion
  -- Each step weakly increases the point count. The sums for both twist
  -- pairs are equal, so the twisted dual has exactly the doubling image.
  have hle := (A.up.compare A.down (by ring) U.two_torsion_floor).1
  obtain ⟨hle',hr⟩ := (A.up.twist U.eta_nonzero).compare (A.down.twist U.eta_nonzero) (by ring) ht
  have hr' := hr (by omega)
  have hl : lead F.k ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero _ (NeZero.ne _))
  let D := quadData U FC h4 _ hs hord hsplit (lead F.k) (mid r a) (lastCoeff r a b) hl (last_ne A)
  have B : VolcanoData U D := {
    condition := h4
    count_divisible := hm
    quotient_two_torsion_split := CS.volcano_E1_split h4
    twist_two_torsion_split := CS.volcano_twist_split h4
    Z0 := A.rootPt
    Z0_nonzero := A.root_ne
    Z0_order := addOrderOf_eq_prime A.root_two A.root_ne
    tilde := ascended a b
    tilde_separable := hs
    tilde_ordinary := hord
    tilde_two_torsion_split := hf
    psi := A.up.rational
    dual := A.down.rational
    psi_kernel := A.up.ker
    dual_after_psi := A.up.comp A.down (by ring)
    psi_after_dual := A.down.comp A.up (by ring)
    dual_twist := (A.down.twist U.eta_nonzero).hom
    dual_twist_image := hr'
    dual_twist_coordinates := dual_coord A U.eta_nonzero
    Z0_twist := CS.Z0_twist
    Z0_twist_nonzero := CS.Z0_twist_nonzero
    Z0_twist_two_torsion := CS.Z0_twist_two_torsion
    Z0_twist_in_twoImage := hz
    twist_twoImage_kernel := fun x _ => CS.twist_map_kernel x
    twist_twoImage_range := by
      rintro _ ⟨V,rfl⟩
      exact ⟨U.twist_map V,(map_nsmul _ _ _).symm⟩
    t0 := 0
    p2 := lead F.k
    p1 := mid r a
    p0 := lastCoeff r a b
    p2_nonzero := hl
    numerator_eq := rfl
    denominator_eq := rfl
    numerator_at_t0 := by simpa [Step.rational,lastCoeff] using last_ne A
    cubic_eq := rfl
    factor_eq := by
      rw [map_zero,mul_zero,add_zero]
      rfl
    denominator_cancelled := m04_denominator_cancelled P
  }
  refine assemble U D (.volcano B) (proj r a b) ?_ ?_
  · intro z
    simp only [h4,true_implies]
    exact A.sample_image hc F.card_k U.eta_nonzero U.eta_nonsquare ht hr' z
  · intro x y hx hy j
    rw [div_pow,div_pow]
    exact congrArg₂ (· / ·) (cancel U P hl (sample_nz hc F.card_k hx) j)
      (cancel U P hl (sample_nz hc F.card_k hy) j)

end
end FixedDLP.Prove2Me.M04c
