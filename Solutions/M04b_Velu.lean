import Solutions.M04b_Basic

noncomputable section
namespace FixedDLP.Prove2Me.M04b
open FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
set_option maxHeartbeats 1200000

variable {k K : Type} [Field k] [Field K]

open TauCeti.VeluPointMap
variable {W V : WeierstrassCurve k} [W.IsElliptic] [V.IsElliptic]

lemma rat_parts (φ : Isogeny W.toAffine V.toAffine) (f : k →+* K) :
    (φ.map f).xRatFunc.num = φ.xRatFunc.num.map f ∧
    (φ.map f).xRatFunc.denom = φ.xRatFunc.denom.map f := by
  classical
  have ha (P : k[X]) : Affine.FunctionField.map W f (aeval W.toAffine.genericX P) =
      aeval (W.map f).toAffine.genericX (P.map f) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [hp,hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp [Affine.FunctionField.map_genericX, Affine.FunctionField.map_algebraMap]
  let N := φ.xRatFunc.num.map f
  let D := φ.xRatFunc.denom.map f
  have he : algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D =
      (φ.map f).xRatFunc := by
    rw [eq_xRatFunc_iff, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX,
      ← Affine.FunctionField.map_genericX V, map_fieldPullback_map,
      fieldPullback_genericX_eq_aeval_div, map_div₀, ha, ha]
  have hm : D.Monic := (RatFunc.monic_denom _).map _
  have hc : IsCoprime N D := (isCoprime_map f).mpr (RatFunc.isCoprime_num_denom _)
  have hg : gcd N D = 1 := by
    rw [← normalize_gcd, normalize_eq_one]
    exact
      (hc.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _))
  rw [← he, RatFunc.num_div, RatFunc.denom_div _ hm.ne_zero, hg]
  simp [hm.leadingCoeff, N, D]

variable [DecidableEq k] [DecidableEq K]

lemma quotient_exists (W : WeierstrassCurve k) [W.IsElliptic] (h2 : (2 : k) ≠ 0)
    (Q : W.toAffine.Point) (hq : 0 < addOrderOf Q) :
    ∃ (E : CubicModel k) (hE : E.curve.IsElliptic) (φ : Isogeny W.toAffine E.curve.toAffine),
      φ.degree = addOrderOf Q ∧
      (∀ U, (Hom.ofIsogeny φ).pointMapHom U = 0 ↔ ∃ j : ℕ, U = j • Q) ∧
      (∀ (L : Type) [Field L] [DecidableEq L] (f : k →+* L) U,
       ((Hom.ofIsogeny φ).map f).pointMapHom U = 0 ↔ ∃ j : ℕ, U = j • inc W f Q) := by
  let e := Point.equivBaseChangeSelf W
  let H := AddSubgroup.zmultiples (e Q)
  have hh : Nat.card H = addOrderOf Q :=
    (Nat.card_zmultiples _).trans (addOrderOf_injective e.toAddMonoidHom e.injective Q)
  have : Finite H := Nat.finite_of_card_ne_zero (hh ▸ hq.ne' : Nat.card H ≠ 0)
  let T := veluCurve W H
  obtain ⟨E,C,hc,hu,hr⟩ := normalize T h2
  have : E.curve.IsElliptic := hc ▸ (inferInstance : (C • T).IsElliptic)
  let φ := (variableChangeIsogeny C hc).comp (veluIsogeny W H)
  have hx : φ.fieldPullback E.curve.toAffine.genericX = W.toAffine.veluX H := by
    unfold φ
    rw [comp_fieldPullback, AlgHom.comp_apply, vcX C hc hu hr,
        fieldPullback_veluIsogeny_genericX]
  have mem (U : W.toAffine.Point) : e U ∈ H ↔ ∃ j : ℕ, U = j • Q := by
    rw [cyclic_iff (Q := e Q) (by rw [show addOrderOf (e Q) = _ from (Nat.card_zmultiples _).symm.trans hh]; exact hq)]
    simp only [← map_nsmul, e.injective.eq_iff]
  refine ⟨E, inferInstance, φ, ?_, fun U => (pointMap_velu_eq_zero_iff H φ hx U).trans (mem U), ?_⟩
  · unfold φ
    rw [Isogeny.degree_comp, degree_variableChangeIsogeny, degree_veluIsogeny, one_mul, hh]
  intro L _ _ f U
  let H' := H.map (mapAlongSelfHom W f)
  have : Finite H' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite H)).image (mapAlongSelfHom W f))
  have hx' : (φ.map f).fieldPullback (E.curve.map f).toAffine.genericX =
      (W.map f).toAffine.veluX H' := by
    rw [← Affine.FunctionField.map_genericX E.curve, map_fieldPullback_map, hx]
    exact (functionField_map_veluX_veluY W H f).1
  rw [Hom.ofIsogeny_map, Hom.pointMapHom_apply, pointMap_velu_eq_zero_iff H' _ hx']
  let e' := Point.equivBaseChangeSelf (W.map f)
  have hc' (P : W.toAffine.Point) : mapAlongSelfHom W f (e P) = e' (inc W f P) := by
    unfold e
    rw [mapAlongSelfHom_apply, AddEquiv.symm_apply_apply]
    rfl
  constructor
  · rintro ⟨P,hP,he⟩
    obtain ⟨A,rfl⟩ := e.surjective P
    obtain ⟨j,rfl⟩ := (mem A).mp hP
    rw [hc',map_nsmul] at he
    exact ⟨j, (e'.injective he).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨e (j • Q), (mem _).mpr ⟨j,rfl⟩, by rw [hc',map_nsmul]⟩

