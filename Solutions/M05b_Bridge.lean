import Solutions.M05b_Pencil
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
noncomputable section
namespace FixedDLP.Prove2Me.M05b
open FixedPrimeDLP WeierstrassCurve WeierstrassCurve.Affine
open BinaryCircle.Weight.Divisors BinaryCircle.Weight.Divisors.Weierstrass BinaryCircle.Plane.Local
open FreeAbelianGroup
open Point (xCoord yCoord)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
  {W V : Affine L} [W.IsElliptic] [V.IsElliptic]
  {E D : CubicModel L} [E.curve.IsElliptic] [D.curve.IsElliptic]

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
    {G : CurvePackage I}

open Polynomial
section Maps
variable {k K : Type} [Field k] [Field K]
-- Base change and discriminant calculation shared with M05a.
theorem two_ne [CharP k p] (hp : 3 ≤ p) : (2 : k) ≠ 0 := by
  have h := (CharP.cast_eq_zero_iff k p 2).not.mpr (show ¬ p ∣ 2 by
    intro he; have := Nat.le_of_dvd (by decide : 0 < 2) he; omega)
  simpa using h

theorem mkElliptic (E : CubicModel k) (hs : E.polynomial.Separable)
    (h2 : (2 : k) ≠ 0) : E.curve.IsElliptic := by
  let D : Cubic k := ⟨1,E.a2,E.a1,E.a0⟩
  have hd : D.toPoly = E.polynomial := by simp [D,Cubic.toPoly,CubicModel.polynomial]
  let i := algebraMap k (AlgebraicClosure k)
  have hn : D.discr ≠ 0 := by
    apply (Cubic.discr_ne_zero_iff_roots_nodup (P := D) (φ := i) one_ne_zero
      (IsAlgClosed.splits _)).mpr
    unfold Cubic.roots
    rw [Cubic.map_toPoly,hd]
    exact nodup_roots hs.map
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  have hdelta : E.curve.Δ = 2 ^ 4 * D.discr := by
    simp only [CubicModel.curve, Δ, b₂, b₄, b₆, b₈, D, Cubic.discr]
    ring
  rw [hdelta]
  exact mul_ne_zero (pow_ne_zero 4 h2) hn

variable [DecidableEq k] [DecidableEq K]

def wx {W : WeierstrassCurve k} : W.toAffine.Point → Option k
  | .zero => none
  | .some x _ _ => some x

def wy {W : WeierstrassCurve k} : W.toAffine.Point → Option k
  | .zero => none
  | .some _ y _ => some y

theorem transport (W : WeierstrassCurve k) (V : WeierstrassCurve K)
    (ρ : k →+* K) (he : W.map ρ = V) :
    ∃ m : W.toAffine.Point →+ V.toAffine.Point, Function.Injective m ∧
      (∀ U, wx (m U) = (wx U).map ρ) ∧ (∀ U, wy (m U) = (wy U).map ρ) ∧
      (∀ U, U ∈ m.range ↔ wx U ∈ Set.range (Option.map ρ) ∧ wy U ∈ Set.range (Option.map ρ)) := by
  subst V
  let m : W.toAffine.Point →+ (W.map ρ).toAffine.Point :=
    { toFun := Point.mapAlong ρ ρ.injective
      map_zero' := rfl
      map_add' := Point.mapAlong_add ρ ρ.injective }
  have hx (U) : wx (m U) = (wx U).map ρ := by cases U <;> rfl
  have hy (U) : wy (m U) = (wy U).map ρ := by cases U <;> rfl
  refine ⟨m,Point.mapAlong_injective ρ ρ.injective,hx,hy,fun U => ⟨?_,?_⟩⟩
  · rintro ⟨V,rfl⟩; exact ⟨⟨_,(hx V).symm⟩,⟨_,(hy V).symm⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    cases U with
    | zero => exact ⟨0,rfl⟩
    | some x y h =>
      cases a with
      | none => cases ha
      | some a =>
        cases b with
        | none => cases hb
        | some b =>
          obtain rfl := (Option.some.inj ha : ρ a = x)
          obtain rfl := (Option.some.inj hb : ρ b = y)
          exact ⟨.some _ _ ((Affine.map_nonsingular W.toAffine ρ.injective a b).mp h),rfl⟩

theorem extPoint {E : CubicModel K} {U V : E.Point}
    (hx : pointX U = pointX V) (hy : pointY U = pointY V) : U = V := by
  cases U <;> cases V <;> simp_all [pointX,pointY]

theorem xneg {E : CubicModel K} (U : E.Point) : pointX (-U) = pointX U := by
  cases U <;> rfl

theorem yneg {E : CubicModel K} (U : E.Point) : pointY (-U) = (pointY U).map Neg.neg := by
  cases U with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    simp [pointY,negY,CubicModel.curve]

theorem base (E : CubicModel k) (D : CubicModel K) (ρ : k →+* K) (he : E.map ρ = D) :
    ∃ m : E.Point →+ D.Point, Function.Injective m ∧
      (∀ U, pointX (m U) = (pointX U).map ρ) ∧ (∀ U, pointY (m U) = (pointY U).map ρ) ∧
      (∀ U, U ∈ m.range ↔ pointX U ∈ Set.range (Option.map ρ) ∧ pointY U ∈ Set.range (Option.map ρ)) := by
  obtain ⟨m,mi,mx,my,mr⟩ := transport E.curve D.curve ρ (by
    subst D; simp [CubicModel.curve,CubicModel.map,WeierstrassCurve.map])
  have x {L : Type} [Field L] {A : CubicModel L} (U : A.Point) : wx U = pointX U := by cases U <;> rfl
  have y {L : Type} [Field L] {A : CubicModel L} (U : A.Point) : wy U = pointY U := by cases U <;> rfl
  exact ⟨m,mi,by simpa only [x] using mx,by simpa only [y] using my, by simpa only [x,y] using mr⟩


end Maps

section Arithmetic
variable {q d : ℕ}
lemma bounds (P : ParameterFacts p n) : 16 * extensionDegree n < auxiliaryQ p n := by
  have hs := P.s_large
  unfold interpolationThreshold multiplicityParameter at hs
  have hb : 1 ≤ factorDegree n := by unfold factorDegree; split <;> decide
  have hh := Nat.mul_le_mul_right (extensionDegree n) (Nat.mul_le_mul_left 2 hb)
  have hx : 16 * extensionDegree n < auxiliaryS p n := by omega
  exact hx.trans_le (by unfold auxiliaryQ; nlinarith)

lemma small_unit (P : ParameterFacts p n) {a : ℕ} (ha : 0 < a) (hb : a ≤ 2*auxiliaryQ p n) :
    IsUnit (a : ZMod (roughPart p n)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.coprime_of_dvd fun r hr hra hrL =>
    (P.rough r hr hrL).not_ge ((Nat.le_of_dvd ha hra).trans hb)

lemma frob_exists {k : Type} [Field k] [Fintype k] [Algebra k L]
    (hk : Fintype.card k = q) :
    ∃ σ : L ≃+* L, (∀ x, σ x = x^q) ∧ ∀ x, σ (algebraMap k L x) = algebraMap k L x := by
  subst q
  exact ⟨RingEquiv.ofBijective (FiniteField.frobeniusAlgHom k L)
    ⟨(FiniteField.frobeniusAlgHom k L).injective,fun z =>
      IsAlgClosed.exists_pow_nat_eq z Fintype.card_pos⟩, fun _ => rfl,
    (FiniteField.frobeniusAlgHom k L).commutes⟩

lemma mapped_elliptic {k : Type} [Field k] (C : CubicModel k)
    (hs : C.polynomial.Separable) (i : k →+* L) (h2 : (2:L) ≠ 0) :
    (C.map i).curve.IsElliptic := by
  apply mkElliptic _ _ h2
  simpa [CubicModel.polynomial,CubicModel.map] using (hs.map (f := i))

lemma frob_model {k : Type} [Field k] [Algebra k L] (C : CubicModel k)
    {σ : L ≃+* L} (hq : ∀ x, σ x = x^q)
    (hk : ∀ x, σ (algebraMap k L x) = algebraMap k L x) :
    ∃ π, Frobenius (C.map (algebraMap k L)) π σ q := by
  have he : (C.map (algebraMap k L)).map σ.toRingHom = C.map (algebraMap k L) := by
    simp [CubicModel.map,hk]
  obtain ⟨π,hi,hx,hy,_⟩ := base _ _ _ he
  exact ⟨π,he,hq,hi,hx,hy⟩

lemma ext_inj {k : Type} [Field k] [DecidableEq k] {C : CubicModel k}
    {i : k →+* L} {m : C.Point →+ E.Point}
    (hx : ∀ U, pointX (m U) = (pointX U).map i)
    (hy : ∀ U, pointY (m U) = (pointY U).map i) : Function.Injective m := by
  intro U V he
  apply extPoint
  · apply Option.map_injective i.injective
    rw [← hx,← hx,he]
  · apply Option.map_injective i.injective
    rw [← hy,← hy,he]

lemma frob_range {k : Type} [Field k] [Fintype k] [DecidableEq k]
    {C : CubicModel k} {i : k →+* L} (hE : C.map i = E)
    {m : C.Point →+ E.Point} (hx : ∀ U, pointX (m U) = (pointX U).map i)
    (hy : ∀ U, pointY (m U) = (pointY U).map i)
    {π : E.Point →+ E.Point} {σ : L ≃+* L} (F : Frobenius E π σ q)
    {n : ℕ} (hc : Fintype.card k = q^n) (U : E.Point) :
    U ∈ m.range ↔ (⇑π)^[n] U = U := by
  have pow (z : L) (j : ℕ) : (⇑σ)^[j] z = z^(q^j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',F.power,ih,← pow_mul,pow_succ]
  have proj (f : E.Point → Option L) (h : ∀ U, f (π U) = (f U).map σ) (j : ℕ) :
      f ((⇑π)^[j] U) = (f U).map (⇑σ)^[j] := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',h,ih,Option.map_map,Function.iterate_succ']
  have hf (z : Option L) : z ∈ Set.range (Option.map i) ↔ z.map (⇑σ)^[n] = z := by
    cases z with
    | none => exact ⟨fun _ => rfl,fun _ => ⟨none,rfl⟩⟩
    | some z =>
      rw [Option.map_some,Option.some.injEq,pow]
      refine ⟨?_,fun h => ?_⟩
      · rintro ⟨_|x,h⟩
        · cases h
        cases h
        rw [← map_pow,← hc,FiniteField.pow_card]
      · obtain ⟨x,hx⟩ := BinaryHecke.Kloosterman.preimage i hc h
        exact ⟨some x,by simp [hx]⟩
  obtain ⟨m',_,hx',hy',hr⟩ := base _ _ _ hE
  have hm : m = m' := DFunLike.ext _ _ fun x => extPoint (by rw [hx,hx']) (by rw [hy,hy'])
  rw [hm,hr,hf,hf,← proj pointX F.X,← proj pointY F.Y]
  exact ⟨fun h => extPoint h.1 h.2,fun h => by rw [h]; trivial⟩

lemma away {A : Type} [AddCommGroup A] {π : A →+ A} {P Q : A} (hd : 4 < d)
    (ho : addOrderOf Q = d) (hf : π Q = Q) (hl : π P = P+Q) :
    π (π (π (π P))) ≠ P ∧ (⇑π)^[d] P = P := by
  have he (i : ℕ) : (⇑π)^[i] P = P ↔ d ∣ i := by
    have h : (⇑π)^[i] P = P + i • Q := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply',ih,map_add,map_nsmul,hf,hl,succ_nsmul]
        abel
    rw [h,add_eq_left,← addOrderOf_dvd_iff_nsmul_eq_zero,ho]
  exact ⟨fun h => hd.not_ge (Nat.le_of_dvd (by decide) ((he 4).mp h)),(he d).mpr dvd_rfl⟩

lemma factor_lang {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (l : A →+ A) (hs : Function.Surjective φ) (h : φ.ker ≤ l.ker) :
    ∃ ν : B →+ A, ∀ U, ν (φ U) = l U := by
  exact ⟨φ.liftOfSurjective hs ⟨l,h⟩, fun U => by simp⟩

lemma rat_away (M : RationalPointMap E D d) {ρ}
    (H : PullLaw M.map ρ) (hX : ρ (fieldX D.curve) = ratX M)
    (hd : 0 < d) {P : E.Point} (hp : M.map P ≠ 0) :
    M.denominator.eval (xCoord P) ≠ 0 := by
  have hn : P ≠ 0 := fun e => hp (by rw [e,map_zero])
  have hv := (H.regular hn hp (rx hp)).mul (reg_poly hn M.denominator)
  obtain ⟨U,hu,ht⟩ := ((poly_avoid (denom_ne M hd) E).and (Filter.eventually_cofinite_ne 0)).exists
  rw [hX,ratX,div_mul_cancel₀ _ ((reg_poly ht _).ne_zero hu)] at hv
  have he := (reg_poly hn M.numerator).unique hv
  intro hz
  have hc := M.coprime.map (evalRingHom (xCoord P))
  rw [hz,mul_zero] at he
  change IsCoprime (M.numerator.eval _) (M.denominator.eval _) at hc
  rw [he,hz,isCoprime_zero_right] at hc
  exact hc.ne_zero rfl

end Arithmetic

lemma sign_test {A B : Type} [AddCommGroup A] [AddCommGroup B] (f g : A →+ B) (U V : A)
    (hv : f V = g V) (hn : g V ≠ -g V)
    (h : f U = g U ∨ f U = -g U) (h' : f (U+V) = g (U+V) ∨ f (U+V) = -g (U+V)) :
    f U = g U := by
  rw [map_add,map_add,hv,neg_add] at h'
  rcases h' with e|e
  · exact add_right_cancel e
  rcases h with h|h
  · exact h
  rw [h] at e
  exact (hn (add_left_cancel e)).elim

lemma fixed_card {k : Type} [Field k] [Fintype k] [DecidableEq k] {q : ℕ}
    {C : CubicModel k} {i : k →+* L} (hE : C.map i = E)
    {m : C.Point →+ E.Point} (hx : ∀ U, pointX (m U) = (pointX U).map i)
    (hy : ∀ U, pointY (m U) = (pointY U).map i)
    {π : E.Point →+ E.Point} {σ : L ≃+* L} (F : Frobenius E π σ q)
    (hc : Fintype.card k = q) :
    (∀ U, π (m U) = m U) ∧ Nat.card (BinaryCircle.Nu.G π) = Nat.card C.Point := by
  have h (U) : U ∈ m.range ↔ π U = U :=
    frob_range hE hx hy F (n := 1) (by rw [pow_one,hc]) U
  have hf (U) := (h _).mp (show m U ∈ m.range from ⟨_,rfl⟩)
  refine ⟨hf,(Nat.card_congr (Equiv.ofBijective (fun U => (⟨m U,
    (BinaryCircle.Nu.mem_G ..).mpr (hf U)⟩ : BinaryCircle.Nu.G π)) ⟨?_,?_⟩)).symm⟩
  · exact fun x y e => ext_inj hx hy (congrArg Subtype.val e)
  · intro x
    obtain ⟨U,hU⟩ := (h x).mpr (BinaryCircle.Nu.rat _ _)
    exact ⟨U,Subtype.ext hU⟩

local notation "q" => auxiliaryQ p n
local notation "d" => extensionDegree n
local notation "Z" => ZMod (roughPart p n)
variable [Algebra G.fiber.k L]
variable [(CubicModel.curve (G.core.E.map (algebraMap G.fiber.k L))).IsElliptic] [(CubicModel.curve (G.core.E1.map (algebraMap G.fiber.k L))).IsElliptic]
    {π : CubicModel.Point (G.core.E.map (algebraMap G.fiber.k L)) →+ CubicModel.Point (G.core.E.map (algebraMap G.fiber.k L))} {τ : CubicModel.Point (G.core.E1.map (algebraMap G.fiber.k L)) →+ CubicModel.Point (G.core.E1.map (algebraMap G.fiber.k L))}
    {σ : L ≃+* L}
variable (F : Frobenius (G.core.E.map (algebraMap G.fiber.k L)) π σ (auxiliaryQ p n)) (F' : Frobenius (G.core.E1.map (algebraMap G.fiber.k L)) τ σ (auxiliaryQ p n))
    {ρ : ((G.core.E1.map (algebraMap G.fiber.k L))).curve.toAffine.FunctionField →+* ((G.core.E.map (algebraMap G.fiber.k L))).curve.toAffine.FunctionField}
    (H : PullLaw (G.core.quotientExt L).map ρ) (hX : ρ (fieldX ((G.core.E1.map (algebraMap G.fiber.k L))).curve) = ratX (G.core.quotientExt L))

lemma fixed₀ (F : Frobenius (G.core.E.map (algebraMap G.fiber.k L)) π σ q) : ∀ U, π ((G.core.inclusionExt L) U) = (G.core.inclusionExt L) U :=
  (fixed_card rfl (G.core.inclusionExt_x L) (G.core.inclusionExt_y L) F G.fiber.card_k).1
lemma fixed₁ (F' : Frobenius (G.core.E1.map (algebraMap G.fiber.k L)) τ σ q) : ∀ U, τ ((G.core.inclusion1Ext L) U) = (G.core.inclusion1Ext L) U :=
  (fixed_card rfl (G.core.inclusion1Ext_x L) (G.core.inclusion1Ext_y L) F' G.fiber.card_k).1

lemma anchor (P : ParameterFacts p n) :
    ∃ V, (G.core.quotientExt L).map ((G.core.inclusionExt L) V) ≠ -((G.core.quotientExt L).map ((G.core.inclusionExt L) V)) := by
  obtain ⟨V,hV⟩ := G.core.cyclic_generator
  refine ⟨V,fun h => ?_⟩
  have he := (G.core.quotientExt_kernel L (2 • (G.core.inclusionExt L) V)).mp (by
    rw [two_nsmul,map_add,add_eq_zero_iff_eq_neg]; exact h)
  obtain ⟨i,hi⟩ := he
  have ht : 2 • V = i • G.core.Q :=
    ext_inj (G.core.inclusionExt_x L) (G.core.inclusionExt_y L) (by rw [map_nsmul,map_nsmul,hi])
  have hz : (d * 2) • V = 0 := by
    rw [mul_smul,ht,smul_comm,← G.core.Q_order,addOrderOf_nsmul_eq_zero,smul_zero]
  have hle := Nat.le_of_dvd (show 0 < d*2 by have := extensionDegree_ge_four n; omega)
    (addOrderOf_dvd_of_nsmul_eq_zero hz)
  have := bounds P
  have := G.core.count_lower
  omega

lemma dpos (n) : 0 < extensionDegree n := by have := extensionDegree_ge_four n; omega

include H hX F F' in
lemma quotient_comm (P : ParameterFacts p n) (U) : (G.core.quotientExt L).map (π U) = τ ((G.core.quotientExt L).map U) := by
  have hfix (z) : σ ((algebraMap G.fiber.k L) z) = (algebraMap G.fiber.k L) z := by
    rw [F.power,← map_pow,← G.fiber.card_k,FiniteField.pow_card]
  have hpoly (B : G.fiber.k[X]) (z : L) :
      (B.map (algebraMap G.fiber.k L)).eval (σ z) = σ ((B.map (algebraMap G.fiber.k L)).eval z) := by
    have ht : σ.toRingHom.comp (algebraMap G.fiber.k L) = (algebraMap G.fiber.k L) := RingHom.ext hfix
    have h := eval_map_apply (p := B.map (algebraMap G.fiber.k L)) σ.toRingHom z
    rw [Polynomial.map_map,ht] at h
    exact h
  have hw (T) : (G.core.quotientExt L).map (π T) = τ ((G.core.quotientExt L).map T) ∨ (G.core.quotientExt L).map (π T) = -(τ ((G.core.quotientExt L).map T)) := by
    by_cases h : (G.core.quotientExt L).map T = 0
    · obtain ⟨j,rfl⟩ := (G.core.quotientExt_kernel L T).mp h
      left; rw [map_nsmul π,fixed₀ F,h,map_zero]
    have ht : T ≠ 0 := fun e => h (by rw [e,map_zero])
    have ha := rat_away (G.core.quotientExt L) H hX (dpos n) h
    have hb : ((G.core.quotientExt L)).denominator.eval (xCoord (π T)) ≠ 0 := by
      rw [G.core.quotientExt_denominator,F.px,← F.power,hpoly]
      exact (map_ne_zero_iff σ σ.injective).mpr (by rwa [G.core.quotientExt_denominator] at ha)
    obtain ⟨h',he⟩ := rat_value (G.core.quotientExt L) ((map_ne_zero_iff _ F.inj).mpr ht) hb
    refine Point.eq_or_eq_neg_of_xCoord_eq h' ((map_ne_zero_iff _ F'.inj).mpr h) ?_
    rw [he,F'.px,← F'.power,(rat_value (G.core.quotientExt L) ht ha).2,F.px,← F.power,
      G.core.quotientExt_denominator,G.core.quotientExt_numerator,hpoly,hpoly,map_div₀]
  obtain ⟨V,hV⟩ := anchor (L := L) (G := G) P
  refine sign_test (((G.core.quotientExt L).map).comp π) (τ.comp (G.core.quotientExt L).map) U ((G.core.inclusionExt L) V) ?_ ?_ (hw U) (hw _)
  · rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,fixed₀ F,G.core.quotientExt_commutes,fixed₁ F']
  · change τ ((G.core.quotientExt L).map ((G.core.inclusionExt L) V)) ≠ -τ ((G.core.quotientExt L).map ((G.core.inclusionExt L) V))
    rw [← map_neg]; exact F'.inj.ne hV

lemma mapX_some {k : Type} [Field k] {C : CubicModel k} {U : C.Point} {a}
    (h : pointX U = some a) : U ≠ 0 ∧ xCoord U = a := by
  cases U with
  | zero => cases h
  | some x y e => exact ⟨Point.some_ne_zero e,Option.some.inj h⟩

lemma pointX_of_ne {k : Type} [Field k] {C : CubicModel k} {U : C.Point} (h : U ≠ 0) :
    pointX U = some (xCoord U) := by cases U <;> first | rfl | exact (h rfl).elim

lemma image_compare {k : Type} [Field k] [DecidableEq k]
    {A B : CubicModel k} (N : RationalPointMap A B d)
    (i : k →+* L) (a : A.Point →+ ((G.core.E.map (algebraMap G.fiber.k L))).Point) (b : B.Point →+ ((G.core.E1.map (algebraMap G.fiber.k L))).Point)
    (ha : ∀ U, pointX (a U) = (pointX U).map i)
    (hb : ∀ U, pointX (b U) = (pointX U).map i)
    (hn : (G.core.quotientExt L).numerator = N.numerator.map i) (hd : (G.core.quotientExt L).denominator = N.denominator.map i)
    (H : PullLaw (G.core.quotientExt L).map ρ) (hX : ρ (fieldX ((G.core.E1.map (algebraMap G.fiber.k L))).curve) = ratX (G.core.quotientExt L))
    (U : A.Point) (hu : (G.core.quotientExt L).map (a U) ≠ 0) :
    (G.core.quotientExt L).map (a U) = b (N.map U) ∨ (G.core.quotientExt L).map (a U) = -b (N.map U) := by
  have h : U ≠ 0 := fun e => hu (by rw [e,map_zero,map_zero])
  have ht := mapX_some (show pointX (a U) = some (i (xCoord U)) by rw [ha,pointX_of_ne h]; rfl)
  have hv := rat_away (G.core.quotientExt L) H hX (dpos n) hu
  have he := (rat_value (G.core.quotientExt L) ht.1 hv).2
  rw [ht.2,hd,eval_map_apply] at hv
  have h' := N.coordinates U _ (pointX_of_ne h) ((map_ne_zero_iff _ i.injective).mp hv)
  have hw := mapX_some (show pointX (b (N.map U)) = some (i _) by rw [hb,h']; rfl)
  apply Point.eq_or_eq_neg_of_xCoord_eq hu hw.1
  rw [hw.2,map_div₀,he,ht.2,hn,hd,eval_map_apply,eval_map_apply]

include H hX F F' in
lemma lang_point (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (i : G.fiber.J →+* L) (hi : ∀ a, i (algebraMap G.fiber.k G.fiber.J a) = (algebraMap G.fiber.k L) a) :
    ∃ U : ((G.core.E.map (algebraMap G.fiber.k L))).Point, xCoord U = i G.core.alpha ∧ π U = U + (G.core.inclusionExt L) G.core.Q ∧
      (G.core.quotientExt L).map U = (G.core.inclusion1Ext L) G.core.Rstar := by
  have ht : i.comp (algebraMap G.fiber.k G.fiber.J) = (algebraMap G.fiber.k L) := RingHom.ext hi
  have he (C : CubicModel G.fiber.k) :
      (C.map (algebraMap _ G.fiber.J)).map i = C.map (algebraMap G.fiber.k L) := by simp [CubicModel.map,hi]
  obtain ⟨a,ai,ax,ay,_⟩ := base _ _ _ (he G.core.E)
  obtain ⟨b,bi,bx,by',_⟩ := base _ _ _ (he G.core.E1)
  have ha (V) : a (G.core.inclusion V) = (G.core.inclusionExt L) V := by
    apply extPoint
    · rw [ax,G.core.inclusion_x,G.core.inclusionExt_x,Option.map_map]
      exact congrArg (fun f => (pointX V).map f) (funext hi)
    · rw [ay,G.core.inclusion_y,G.core.inclusionExt_y,Option.map_map]
      exact congrArg (fun f => (pointY V).map f) (funext hi)
  have hb (V) : b (G.core.inclusion1 V) = (G.core.inclusion1Ext L) V := by
    apply extPoint
    · rw [bx,G.core.inclusion1_x,G.core.inclusion1Ext_x,Option.map_map]
      exact congrArg (fun f => (pointX V).map f) (funext hi)
    · rw [by',G.core.inclusion1_y,G.core.inclusion1Ext_y,Option.map_map]
      exact congrArg (fun f => (pointY V).map f) (funext hi)
  let U := Point.some _ _ G.core.lang_point_nonsingular
  have hl : π (a U) = a U + (G.core.inclusionExt L) G.core.Q := by
    rw [← ha,← G.core.QJ_inclusion,← map_add]
    unfold U
    rw [← G.core.lang_relation]
    apply extPoint
    · rw [F.X,ax,ax]; simp [pointX,F.power]
    · rw [F.Y,ay,ay]; simp [pointY,F.power]
  have hq : addOrderOf ((G.core.inclusionExt L) G.core.Q) = d :=
    (addOrderOf_injective _ (ext_inj (G.core.inclusionExt_x L) (G.core.inclusionExt_y L)) _).trans G.core.Q_order
  have hne (V) : (G.core.quotientExt L).map (a (U + G.core.inclusion V)) ≠ 0 := by
    intro h
    obtain ⟨l,hl'⟩ := (G.core.quotientExt_kernel L _).mp h
    rw [map_add,ha] at hl'
    have hf := congrArg π hl'
    rw [map_add,hl,fixed₀ F,map_nsmul,fixed₀ F,← hl'] at hf
    have hz := add_left_cancel (add_right_cancel hf |>.trans (add_zero _).symm)
    rw [hz,addOrderOf_zero] at hq
    have := extensionDegree_ge_four n; omega
  have hs (T) := image_compare G.core.quotientJ i a b ax bx
    (by rw [G.core.quotientExt_numerator,G.core.quotientJ_numerator,Polynomial.map_map,ht])
    (by rw [G.core.quotientExt_denominator,G.core.quotientJ_denominator,Polynomial.map_map,ht]) H hX T
  have hu := hne 0
  rw [map_zero,add_zero] at hu
  obtain ⟨V,hV⟩ := anchor (G := G) (L := L) P
  have hV' : ((G.core.quotientExt L).map.comp a) (G.core.inclusion V) = (b.comp G.core.quotientJ.map) (G.core.inclusion V) := by
    rw [AddMonoidHom.comp_apply,ha,G.core.quotientExt_commutes,AddMonoidHom.comp_apply,
      G.core.quotient_commutes,hb]
  have hh := sign_test ((G.core.quotientExt L).map.comp a) (b.comp G.core.quotientJ.map) U _ hV'
    (by rw [← hV',AddMonoidHom.comp_apply,ha]; exact hV) (hs _ hu) (hs _ (hne V))
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,show G.core.quotientJ.map U = _ from
    G.core.Rstar_fiber,hb] at hh
  exact ⟨a U,(mapX_some (show pointX (a U) = some (i G.core.alpha) by rw [ax]; rfl)).2,hl,hh⟩

#print axioms quotient_comm
#print axioms lang_point

structure Weights {G : CurvePackage I} {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Algebra G.fiber.k L] [(G.core.E1.map (algebraMap G.fiber.k L)).curve.IsElliptic]
    (π : ((G.core.E.map (algebraMap G.fiber.k L))).Point →+ ((G.core.E.map (algebraMap G.fiber.k L))).Point)
    (τ : ((G.core.E1.map (algebraMap G.fiber.k L))).Point →+ ((G.core.E1.map (algebraMap G.fiber.k L))).Point) (σ : L ≃+* L)
    (F' : Frobenius (G.core.E1.map (algebraMap G.fiber.k L)) τ σ (auxiliaryQ p n))
    (χ : G.fiber.Jˣ →* Multiplicative (ZMod (roughPart p n))) where
  ν : ((G.core.E1.map (algebraMap G.fiber.k L))).Point →+ ((G.core.E.map (algebraMap G.fiber.k L))).Point
  left : ∀ x, ν ((G.core.quotientExt L).map x) = π x - x
  right : ∀ y, (G.core.quotientExt L).map (ν y) = τ y - y
  mark : ν ((G.core.inclusion1Ext L) G.core.Rstar) = (G.core.inclusionExt L) G.core.Q
  W : FreeAbelianGroup ((G.core.E1.map (algebraMap G.fiber.k L))).Point →+ ZMod (roughPart p n)
  frob : ∀ x, W (of (τ x)) = W (of x)
  conj : ∀ X, W (conjugate τ X) = W X
  shift : ∀ x y (j : ℕ), ν y = j • (G.core.inclusionExt L) G.core.Q →
    W (of (x+y)) * (auxiliaryQ p n : ZMod (roughPart p n))^j = W (of x)
  equal : ∀ t t' : Ground τ (action σ F'.curve),
      (∀ U (hu : U ≠ 0), τ (τ (τ (τ U))) ≠ U → τ U = U+(G.core.inclusion1Ext L) G.core.Rstar →
        At.value (ev U hu) t.fn = At.value (ev U hu) t'.fn) → W t.divisor = W t'.divisor
  vertical : ∀ (z : RawSamples G) (T : ((G.core.E.map (algebraMap G.fiber.k L))).Point) (v : ((G.core.E1.map (algebraMap G.fiber.k L))).Point),
    T ≠ 0 → π T = -T → xCoord T = (algebraMap G.fiber.k L) z.val → ν v = T →
    2 * (W (of v) - W (of 0)) = (χ (alphaUnit G z)).toAdd

lemma vertical_source_eval {U T : ((G.core.E.map (algebraMap G.fiber.k L))).Point} (hu : π (π (π (π U))) ≠ U)
    (i : G.fiber.J →+* L) (hi : ∀ a, i (algebraMap G.fiber.k G.fiber.J a) = (algebraMap G.fiber.k L) a)
    (hx : xCoord U = i G.core.alpha) (z : RawSamples G)
    (ht : T ≠ 0) (ha : π T = -T) (hz : xCoord T = (algebraMap G.fiber.k L) z.val)
    (V : rational π (action σ F.curve) →* G.fiber.Jˣ)
    (hv : ∀ f, rational.emb i (V f) = rational.raw hu f) :
    ∃ f, rational.divisor f = pt π T + pt π (-T) - 2 • pt π 0 ∧ V f = alphaUnit G z := by
  cases T with
  | zero => exact (ht rfl).elim
  | some x y h =>
    obtain ⟨f,hf,hd⟩ := vertical_rational σ F.curve F.coords h ha
    refine ⟨f,hd,?_⟩
    have hh := rational.at_raw hu f
    rw [hf,← hv] at hh
    have hr := (rx (ne_zero_of_away hu)).sub (regular_coeff _ x)
    rw [← vert_val] at hr
    apply Units.ext
    apply i.injective
    change i (V f).val = i (G.core.alpha - algebraMap _ _ z.val)
    rw [map_sub,hi,← hx,← hz]
    exact Regular.unique (show Regular _ _ (i (V f).val) from hh) hr

include H hX F F' in
lemma make_weights (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (i : G.fiber.J →+* L) (hi : ∀ a, i (algebraMap G.fiber.k G.fiber.J a) = (algebraMap G.fiber.k L) a)
    (χ : G.fiber.Jˣ →* Multiplicative Z) (ho : Unram (G.core.quotientExt L).map ρ) (hon : Function.Surjective (G.core.quotientExt L).map)
    {ξ} (J : PullLaw (π - AddMonoidHom.id (G.core.E.map (algebraMap G.fiber.k L)).Point) ξ) (jo : Unram (π - AddMonoidHom.id (G.core.E.map (algebraMap G.fiber.k L)).Point) ξ)
    (jon : Function.Surjective (π - AddMonoidHom.id (G.core.E.map (algebraMap G.fiber.k L)).Point)) :
    Nonempty (Weights π τ σ F' χ) := by
  obtain ⟨U,hx,hl,hr⟩ := lang_point F F' H hX P hL i hi
  have hc := quotient_comm F F' H hX P
  have hq : 1 < q := G.fiber.card_k ▸ Fintype.one_lt_card
  have hd := large_degree P hL
  let l := π - AddMonoidHom.id (G.core.E.map (algebraMap G.fiber.k L)).Point
  have hker : (G.core.quotientExt L).map.ker ≤ l.ker := by
    intro x h
    obtain ⟨a,rfl⟩ := (G.core.quotientExt_kernel L x).mp h
    exact sub_eq_zero.mpr (by rw [map_nsmul,fixed₀ F,AddMonoidHom.id_apply])
  obtain ⟨ν,hn⟩ := factor_lang (G.core.quotientExt L).map l hon hker
  have hν (x) : ν ((G.core.quotientExt L).map x) = π x - x := hn x
  have hright (y) : (G.core.quotientExt L).map (ν y) = τ y - y := by
    obtain ⟨x,rfl⟩ := hon y
    rw [hν,map_sub,hc]
  have hcomm (y) : ν (τ y) = π (ν y) := by
    obtain ⟨x,rfl⟩ := hon y
    rw [← hc,hν,hν,map_sub]
  have hs : Function.Surjective ν := fun x => by
    obtain ⟨a,ha⟩ := jon x
    exact ⟨(G.core.quotientExt L).map a,(hn a).trans ha⟩
  have hk (x : ν.ker) : τ x.val = x.val := by
    have h := hright x.val
    rw [show ν x.val = 0 from x.property,map_zero] at h
    exact sub_eq_zero.mp h.symm
  have ht := (fixed_card rfl (G.core.inclusionExt_x L) (G.core.inclusionExt_y L) F G.fiber.card_k).2
  have ht' := (fixed_card rfl (G.core.inclusion1Ext_x L) (G.core.inclusion1Ext_y L) F' G.fiber.card_k).2
  rw [G.core.point_count] at ht
  rw [G.core.quotient_count] at ht'
  have hm := G.core.count_lower
  have : Finite (BinaryCircle.Nu.G π) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (BinaryCircle.Nu.G τ) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite ν.ker := Finite.of_injective
    (fun a : ν.ker => (⟨a.val,(BinaryCircle.Nu.mem_G ..).mpr (hk a)⟩ : BinaryCircle.Nu.G τ))
    (fun _ _ h => Subtype.ext (congrArg (fun x : BinaryCircle.Nu.G τ => x.val) h))
  let _ : Fintype (BinaryCircle.Nu.G π) := Fintype.ofFinite _
  let _ : Fintype ν.ker := Fintype.ofFinite _
  have hQ := fixed₀ F G.core.Q
  have hord : addOrderOf ((G.core.inclusionExt L) G.core.Q) = d :=
    (addOrderOf_injective _ (ext_inj (G.core.inclusionExt_x L) (G.core.inclusionExt_y L)) _).trans G.core.Q_order
  obtain ⟨hu,hu'⟩ := away hd hord hQ hl
  have hp := (map_ne_zero_iff _ F.inj).mpr (ne_zero_of_away hu)
  obtain ⟨Y,hY⟩ := hs U
  let y (a : ν.ker) := Y + a.val
  have hy (a) : ν (y a) = U := by
    rw [show y a = _ from rfl,map_add,hY,show ν a.val = 0 from a.property,add_zero]
  have hy' (a) : τ (τ (τ (τ (y a)))) ≠ y a := by
    intro h
    have he := congrArg ν h
    rw [hcomm,hcomm,hcomm,hcomm,hy] at he
    exact hu he
  have hshift (a) : τ (y a) = y a + (G.core.inclusion1Ext L) G.core.Rstar := by
    rw [← hr,← hy a,hright,add_sub_cancel]
  have ht := source σ F.curve F.coords F.inj hQ hu hp hl
  obtain ⟨V,hV⟩ := rational.input hu σ F.curve F.power F.coords F.inj i hu' G.fiber.card_J
  have S := rational.functions hu σ F.curve F.power F.coords i hq hQ hp V hV ht
  have T := target σ F'.curve F'.coords F'.inj y hy' hk (by intro a; simp [y])
  have K := pullback H J hon hn hs σ F.curve F'.curve F.power F.coords F'.coords F.inj F'.inj
    hc (fun x => (map_sub π (π x) x).symm) hcomm hk hq ho jo hu y hy' (hy 0)
  let B := Isogeny.along σ F.curve F'.curve y hy' hu hs i hV S F.power F.inj hcomm F'.coords T K
  let C := B.cover S F.inj hcomm
  have hqu := small_unit P (a := q) (by omega) (by omega)
  have h1 : _root_.IsUnit ((q : Z)-1) := by
    simpa [Nat.cast_sub hq.le] using small_unit P (a := q-1) (by omega) (by omega)
  have h2 : IsUnit (2 : Z) := by
    simpa using small_unit P (a := 2) (by decide) (by omega)
  have hm' : IsUnit (Fintype.card (BinaryCircle.Nu.G π) : Z) := by
    rw [← Nat.card_eq_fintype_card, (fixed_card rfl (G.core.inclusionExt_x L)
      (G.core.inclusionExt_y L) F G.fiber.card_k).2,G.core.point_count]
    exact small_unit P (by omega) (by have := bounds P; have := G.core.count_upper; omega)
  obtain ⟨w⟩ := C.laws hcomm hqu.unit rfl (fun u => (χ u).toAdd)
    (fun x y => by rw [map_mul]; rfl) h1 hm' h2
  refine ⟨⟨ν,hν,hright,by rw [← hr,hν,hl,add_sub_cancel_left],w.W₁,w.hfrob₁,w.hconj,?_,?_,?_⟩⟩
  · intro x y a he
    rw [w.hshift₁ x y a he,mul_right_comm,← mul_pow,show (hqu.unit⁻¹).val * (q : Z) = 1 from Units.inv_mul _,one_pow,one_mul]
  · intro t t' he
    rw [w.hnorm,w.hnorm,C.equal_norm (g := t) (g' := t') ?_]
    intro a
    change evaluated.value (reindex a (Isogeny.translateFamily σ F'.curve y hy' T t) 0) =
      evaluated.value (reindex a (Isogeny.translateFamily σ F'.curve y hy' T t') 0)
    rw [reindex_zero,reindex_zero]
    exact he _ _ (hy' a) (hshift a)
  · intro z A v ha hπ hz hv
    obtain ⟨f,hf,he⟩ := vertical_source_eval F hu i hi hx z ha hπ hz V hV
    have hw := w.hev f
    rw [hf,map_sub,map_add,map_nsmul,← hπ,w.hfrob,he] at hw
    rw [w.hpush,w.hpush,hv,map_zero]
    simpa only [nsmul_eq_mul,Nat.cast_two,two_mul,sub_add_sub_comm, mul_sub] using hw

#print axioms make_weights

