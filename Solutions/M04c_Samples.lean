import Solutions.M04c_Quadratic
namespace FixedDLP.Prove2Me.M04c
open FixedDLP FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K]

variable [NeZero (2:K)] {E : CubicModel K} {η r a b : K}

omit [DecidableEq K] [NeZero (2:K)] in
lemma twist_eval (E : CubicModel K) (η z : K) :
    (E.twist η).polynomial.eval (z*η) = η^3 * E.polynomial.eval z := by
  simp [CubicModel.twist,CubicModel.polynomial]
  ring

lemma Frame.eval_iff (A : Frame E r a b) (x y : K) :
    E.curve.toAffine.Nonsingular x y ↔ y^2 = E.polynomial.eval x := by
  simpa only [← A.ev,sub_add_cancel] using A.ns (x-r) y

variable [Fintype K] {Q : ℕ}

omit [DecidableEq K] [NeZero (2:K)] in
lemma criterion (hc : ringChar K ≠ 2) (hq : Fintype.card K = Q) (hη : η ≠ 0)
    (hns : ¬ ∃ y, y^2 = η) (z : K) :
    z^((Q-1)/2) = -1 ↔ ∃ y, y ≠ 0 ∧ y^2 = η^3*z := by
  have ho := FiniteField.odd_card_of_char_ne_two hc
  have hp : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have he : η^(Fintype.card K / 2) = -1 := by
    refine (FiniteField.pow_dichotomy hc hη).resolve_left ?_
    intro h
    obtain ⟨y,hy⟩ := IsSquare.exists_sq η ((FiniteField.isSquare_iff hc hη).mpr h)
    exact hns ⟨y,hy.symm⟩
  rw [show (Q-1)/2 = Fintype.card K / 2 by omega]
  constructor
  · intro hz
    have hn : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega : Fintype.card K / 2 ≠ 0)] at hz
      exact neg_ne_zero.mpr one_ne_zero hz.symm
    have hh := mul_ne_zero (pow_ne_zero 3 hη) hn
    have hs := (FiniteField.isSquare_iff hc hh).mpr (by
      rw [mul_pow, pow_right_comm, he,hz]; ring)
    obtain ⟨y,hy⟩ := IsSquare.exists_sq _ hs
    exact ⟨y,fun h => hh (by rw [hy,h];ring),hy.symm⟩
  · rintro ⟨y,hy,h⟩
    have hh : η^3*z ≠ 0 := h ▸ pow_ne_zero 2 hy
    have ht := (FiniteField.isSquare_iff hc hh).mp ⟨y,by rw [← h,sq]⟩
    rw [mul_pow,pow_right_comm,he] at ht
    linear_combination -ht

lemma Frame.sample (A : Frame E r a b) (hc : ringChar K ≠ 2)
    (hq : Fintype.card K = Q) (hη : η ≠ 0) (hns : ¬ ∃ y, y^2 = η) (z : K) :
    z ∈ omega Q E ↔ ∃ U : (E.twist η).Point, 2 • U ≠ 0 ∧ twistX E η U = some z := by
  simp only [omega,Finset.mem_filter,Finset.mem_univ,true_and,criterion hc hq hη hns]
  rw [← twist_eval]
  constructor
  · rintro ⟨y,hy,hh⟩
    have h := ((A.twist hη).eval_iff _ _).mpr hh
    exact ⟨.some _ _ h,mt (two_iff _ h).mp hy,congrArg some (mul_div_cancel_right₀ z hη)⟩
  · rintro ⟨P,hP,hx⟩
    cases P with
    | zero => contradiction
    | some x y h =>
      have he : x/η = z := Option.some.inj hx
      rw [← (div_eq_iff hη).mp he]
      exact ⟨y,mt (two_iff _ h).mpr hP, ((A.twist hη).eval_iff _ _).mp h⟩

lemma sample_two (E : CubicModel K) (hc : ringChar K ≠ 2)
    (hq : Fintype.card K = Q) (hη : η ≠ 0) (hns : ¬ ∃ y, y^2 = η)
    {P : (E.twist η).Point} {z : K} (hx : twistX E η P = some z)
    (hz : z ∈ omega Q E) : 2 • P ≠ 0 := by
  cases P with
  | zero => contradiction
  | some x y h =>
    have he : x/η = z := Option.some.inj hx
    have hh := (equation_iff _ _).mp h.1
    have hy : y^2 = (E.twist η).polynomial.eval x := by
      simpa [CubicModel.polynomial,CubicModel.curve] using hh
    rw [(div_eq_iff hη).mp he,twist_eval] at hy
    obtain ⟨v,hv,heq⟩ := (criterion hc hq hη hns _).mp (Finset.mem_filter.mp hz).2
    intro ht
    exact pow_ne_zero 2 hv (by rw [heq,← hy,(two_iff _ h).mp ht];ring)

omit [NeZero (2:K)] in
lemma sample_nz (hc : ringChar K ≠ 2) (hq : Fintype.card K = Q)
    {x : K} (hx : x ∈ omega Q (ascended a b)) : x ≠ 0 := by
  have hp : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have ho := FiniteField.odd_card_of_char_ne_two hc
  rintro rfl
  have := (Finset.mem_filter.mp hx).2
  simp [ascended,CubicModel.polynomial,zero_pow (by omega : (Q-1)/2 ≠ 0)] at this

def proj (r a b : K) := project (lead K) (mid r a) (lastCoeff r a b)

/-- The dual maps the interpolation samples onto the raw half-set.
Here we remove exactly the points killed by doubling. -/
lemma Frame.sample_image (A : Frame E r a b) (hc : ringChar K ≠ 2)
    (hq : Fintype.card K = Q) (hη : η ≠ 0) (hns : ¬ ∃ y, y^2 = η)
    (ht : Nat.card (Tor (E.twist η).Point) = 2)
    (hr : (A.down.twist hη).hom.range = twoImage (E.twist η).Point)
    (z : K) :
    z ∈ (omega Q (ascended a b)).image (proj r a b) ↔ z ∈ omega Q E ∧
      ∃ U : (E.twist η).Point, U ∈ twoImage (E.twist η).Point ∧ twistX E η U = some z := by
  let T := (A.down.twist hη).hom
  have co (V : ((ascended a b).twist η).Point) (x : K) (hv : twistX _ η V = some x)
      (hx : x ∈ omega Q (ascended a b)) :
      twistX _ η (T V) = some (proj r a b x) := by
    have hh := dual_coord A hη V x hv (by simpa [Step.rational] using sample_nz hc hq hx)
    simpa only [Step.rational,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_sub,sub_zero,
      proj,project,lead,mid,lastCoeff,T] using hh
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨V,hn,hv⟩ := (A.higher.sample hc hq hη hns x).mp hx
    have he := co V x hv hx
    have hn' : 2 • T V ≠ 0 := by
      intro hz
      apply hn
      rw [← (A.down.twist hη).comp (A.up.twist hη) (by ring)]
      apply ((A.up.twist hη).ker _).mpr
      exact or_iff_not_imp_left.mpr (fun h =>
        unique_two ht h hz (A.twist hη).root_ne (A.twist hη).root_two)
    refine ⟨(A.sample hc hq hη hns _).mpr ⟨T V,hn',he⟩,T V,?_,he⟩
    rw [← hr]
    exact ⟨V,rfl⟩
  · rintro ⟨hz,U,hU,hu⟩
    rw [← hr] at hU
    obtain ⟨V,rfl⟩ := hU
    have hn : 2 • V ≠ 0 := by
      intro he
      apply sample_two E hc hq hη hns hu hz
      rw [← map_nsmul,he,map_zero]
    obtain ⟨x,hv⟩ : ∃ x, twistX _ η V = some x := by
      cases V with
      | zero => exact (hn (by rw [← Point.zero_def,smul_zero])).elim
      | some x y h => exact ⟨x/η,rfl⟩
    have hx := (A.higher.sample hc hq hη hns x).mpr ⟨V,hn,hv⟩
    exact ⟨x,hx,Option.some.inj ((co V x hv hx).symm.trans hu)⟩

end
end FixedDLP.Prove2Me.M04c
