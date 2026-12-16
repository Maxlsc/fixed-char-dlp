import Solutions.M05a_Field
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]

theorem card_hom {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) :
    Nat.card A = Nat.card φ.range * Nat.card φ.ker := by
  rw [φ.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]

theorem ker_two {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (φ : A →+ B) (he : Nat.card A = Nat.card B) (hf : φ.range = twoImage B)
    (hd : ¬4 ∣ Nat.card B) (x : A) (hx : φ x = 0) : 2 • x = 0 := by
  let δ : B →+ B := { toFun := (2 • ·), map_zero' := smul_zero _, map_add' := fun _ _ => nsmul_add _ _ _ }
  have hc : Nat.card φ.ker = Nat.card δ.ker := by
    have h := (card_hom φ).symm.trans (he.trans (card_hom δ))
    rw [hf, show twoImage B = δ.range from rfl] at h
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  have hp (l : ℕ) (hl : Nat.Prime l) (hdv : l ∣ Nat.card δ.ker) : l = 2 := by
    let : Fact (Nat.Prime l) := ⟨hl⟩
    obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card' l hdv
    have hz' : 2 • z = 0 := Subtype.ext z.property
    exact (Nat.prime_two.eq_one_or_self_of_dvd l (hz ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz')).resolve_left hl.ne_one
  have h2 : Nat.card δ.ker ∣ 2 := by
    by_cases h : Nat.card δ.ker = 1
    · rw [h]; exact one_dvd _
    obtain ⟨l,hl,hl'⟩ := Nat.exists_prime_and_dvd h
    rw [hp l hl hl'] at hl'
    obtain ⟨d, heq⟩ := hl'
    rw [heq]
    by_cases hd1 : d = 1
    · simp [hd1]
    obtain ⟨r,hr,hr'⟩ := Nat.exists_prime_and_dvd hd1
    rw [hp r hr (hr'.trans (by rw [heq]; exact dvd_mul_left _ _))] at hr'
    apply False.elim
    apply hd
    rw [card_hom δ, heq]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left 2 hr') _
  have h := addOrderOf_dvd_natCard (⟨x,hx⟩ : φ.ker)
  rw [hc] at h
  exact congrArg Subtype.val (addOrderOf_dvd_iff_nsmul_eq_zero.mp (h.trans h2))

theorem affine_eq {E : CubicModel k} {x y : k} (h : E.curve.toAffine.Nonsingular x y) :
    y^2 = x^3 + E.a2*x^2 + E.a1*x + E.a0 := by
  simpa [CubicModel.curve] using (equation_iff _ _).mp h.1

theorem no_two (E : CubicModel k) [DecidableEq k] (h2 : (2 : k) ≠ 0)
    {η z : k} (hη : η ≠ 0) (hz : E.polynomial.eval z ≠ 0)
    {U : (E.twist η).Point} (hu : twistX E η U = some z) : 2 • U ≠ 0 := by
  intro he
  rw [two_nsmul,add_eq_zero_iff_eq_neg] at he
  cases U with
  | zero => cases hu
  | some x y h =>
    have hy : y = -y := by
      rw [Point.neg_some,Point.some.injEq] at he
      simpa [CubicModel.curve,negY] using he.2
    have hy' : y = 0 := (mul_eq_zero.mp (show 2*y = 0 by rw [two_mul,add_eq_zero_iff_eq_neg]; exact hy)).resolve_left h2
    have hx := (div_eq_iff hη).mp (Option.some.inj hu : x / η = z)
    have hxy := affine_eq (E := E.twist η) h
    rw [hy', hx] at hxy
    apply hz
    apply mul_left_cancel₀ (pow_ne_zero 3 hη)
    simp only [CubicModel.polynomial,eval_add,eval_pow,eval_X,eval_mul,eval_C]
    simp only [CubicModel.twist] at hxy
    linear_combination -hxy

theorem sample (G : CurvePackage I) (hp : 3 ≤ p) (z : RawSamples G) :
    ∃ U, twistX G.core.E G.core.eta U = some z.val ∧
      G.core.twist_map U ∈ twoImage (T1 G) ∧ G.core.twist_map U ≠ 0 := by
  have h2 : (2 : G.fiber.k) ≠ 0 := two_ne hp
  have hc : ringChar G.fiber.k ≠ 2 := by
    intro he
    have := ringChar.Nat.cast_ringChar (R := G.fiber.k)
    rw [he] at this
    exact h2 (by simpa using this)
  obtain ⟨hz,hv⟩ := (G.rawSamples_description _).mp z.property
  have ho := FiniteField.odd_card_of_char_ne_two hc
  rw [G.fiber.card_k] at ho
  have hn : ¬ IsSquare (G.core.E.polynomial.eval z.val) := by
    intro hs
    have hz' := (Finset.mem_filter.mp hz).2
    have hq := quadraticChar_eq_pow_of_char_ne_two' hc (G.core.E.polynomial.eval z.val)
    rw [G.fiber.card_k, show auxiliaryQ p n / 2 = (auxiliaryQ p n - 1) / 2 by omega] at hq
    by_cases he : G.core.E.polynomial.eval z.val = 0
    · rw [he,quadraticChar_zero,Int.cast_zero] at hq
      rw [he] at hz'
      exact neg_ne_zero.mpr one_ne_zero (hz'.symm.trans hq.symm)
    rw [(quadraticChar_one_iff_isSquare he).mpr hs, Int.cast_one] at hq
    apply h2
    rw [← one_add_one_eq_two,add_eq_zero_iff_eq_neg]
    exact hq.trans hz'
  have hη := G.core.eta_nonzero
  have hz0 : G.core.E.polynomial.eval z.val ≠ 0 := by
    rintro e; exact hn ⟨0, by simpa using e⟩
  have hd {U} := @no_two _ _ G.core.E _ h2 _ _ hη hz0 U
  cases G.branch with
  | volcano V =>
    obtain ⟨U,hu,hu'⟩ := hv V.condition
    refine ⟨U,hu',V.twist_twoImage_range U hu,fun e => hd hu' ?_⟩
    rcases (V.twist_twoImage_kernel U hu).mp e with rfl | rfl
    · simp
    · exact V.Z0_twist_two_torsion
  | full F =>
    have hnη : ¬IsSquare G.core.eta := by
      rw [isSquare_iff_exists_sq]
      exact fun ⟨y,hy⟩ => G.core.eta_nonsquare ⟨y,hy.symm⟩
    have hnz := mul_ne_zero (pow_ne_zero 3 hη) hz0
    have hs : IsSquare (G.core.eta ^ 3 * G.core.E.polynomial.eval z.val) := by
      rw [← quadraticChar_one_iff_isSquare hnz, map_mul, map_pow,
        quadraticChar_neg_one_iff_not_isSquare.mpr hnη,quadraticChar_neg_one_iff_not_isSquare.mpr hn]
      norm_num
    obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hs
    have hy0 : y ≠ 0 := by intro e; exact hnz (hy.trans (by simp [e]))
    have hs' : (G.core.E.twist G.core.eta).curve.toAffine.Nonsingular (z.val * G.core.eta) y := by
      rw [nonsingular_iff,equation_iff]
      simp only [CubicModel.curve,CubicModel.twist,zero_mul,add_zero,sub_zero]
      refine ⟨?_, Or.inr (fun e => mul_ne_zero h2 hy0 (by rw [two_mul,add_eq_zero_iff_eq_neg]; exact e))⟩
      rw [← hy]
      simp [CubicModel.polynomial]
      ring
    let U : (G.core.E.twist G.core.eta).Point := .some _ _ hs'
    have hu : twistX G.core.E G.core.eta U = some z.val := congrArg some (mul_div_cancel_right₀ _ hη)
    refine ⟨U,hu,?_,fun e => hd hu (ker_two G.core.twist_map
        (G.core.twist_count.trans G.core.quotient_twist_count.symm) F.twist_image ?_ U e)⟩
    · rw [← F.twist_image]; exact ⟨U,rfl⟩
    · rw [G.core.quotient_twist_count]
      have hpar := F.point_count_parity
      have hpos : 0 < 2 * (auxiliaryQ p n + 1) - G.core.m :=
        G.core.twist_count ▸ Nat.card_pos (α := (G.core.E.twist G.core.eta).Point)
      omega
