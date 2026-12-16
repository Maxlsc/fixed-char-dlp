import Solutions.M04b_Velu

noncomputable section
namespace FixedDLP.Prove2Me.M04b
open FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
set_option maxHeartbeats 1200000

variable {k K : Type} [Field k] [Field K]

variable [DecidableEq k] [DecidableEq K]
variable {W V : WeierstrassCurve k} [W.IsElliptic] [V.IsElliptic]

abbrev proj (φ : Isogeny W.toAffine V.toAffine) := (Hom.ofIsogeny φ).pointMapHom

abbrev geo (φ : Isogeny W.toAffine V.toAffine) (L : Type) [Field L] [DecidableEq L] [Algebra k L] :=
  ((Hom.ofIsogeny φ).map (algebraMap k L)).pointMapHom

abbrev liftPt (W : WeierstrassCurve k) (L : Type) [Field L] [DecidableEq L] [Algebra k L] :=
  inc W (algebraMap k L)

variable [Algebra k K]

lemma geo_lift (φ : Isogeny W.toAffine V.toAffine) (P : W.toAffine.Point) :
    geo φ K (liftPt W K P) = liftPt V K (proj φ P) :=
  Hom.pointMap_map _ _ _

lemma geo_surj [IsAlgClosed K] (φ : Isogeny W.toAffine V.toAffine) :
    Function.Surjective (geo φ K) :=
  Hom.pointMap_surjective ((Hom.map_eq_zero_iff _ _).not.mpr (Hom.ofIsogeny_ne_zero φ))

lemma geo_map {L : Type} [Field L] [DecidableEq L] [Algebra k L]
    (φ : Isogeny W.toAffine V.toAffine) (σ : K →ₐ[k] L)
    (P : (W⁄K).toAffine.Point) :
    geo φ L (Point.map (W' := W) σ P) = Point.map (W' := V) σ (geo φ K P) :=
  Hom.pointMap_map_algebraMap_map _ _ _

lemma map_lift {L : Type} [Field L] [DecidableEq L] [Algebra k L]
    (σ : K →ₐ[k] L) (P : W.toAffine.Point) :
    Point.map (W' := W) σ (liftPt W K P) = liftPt W L P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.map _ (Point.some _ _ _) = Point.some _ _ _
    erw [Point.map_some σ]
    simp [AlgHom.commutes]

def tr {A B : WeierstrassCurve k} (h : A = B) : A.toAffine.Point ≃+ B.toAffine.Point := by
  subst B
  exact AddEquiv.refl _

lemma tr_some {A B : WeierstrassCurve k} (e : A = B) {x y : k} (h : A.toAffine.Nonsingular x y) :
    ∃ h', tr e (.some x y h) = .some x y h' := by subst B; exact ⟨h,rfl⟩

def incl (E : CubicModel k) (L : Type) [Field L] [DecidableEq L] [Algebra k L] :=
  (tr (curve_map E (algebraMap k L))).toAddMonoidHom.comp (liftPt E.curve L)

lemma incl_x (E : CubicModel k) (U : E.Point) :
    pointX (incl E K U) = (pointX U).map (algebraMap k K) := by
  cases U with
  | zero => rw [← Point.zero_def, map_zero]; rfl
  | some x y h =>
    unfold incl
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    unfold liftPt inc
    change pointX (tr _ (Point.some _ _ _)) = _
    rw [(tr_some _ _).choose_spec]
    rfl

lemma incl_y (E : CubicModel k) (U : E.Point) :
    pointY (incl E K U) = (pointY U).map (algebraMap k K) := by
  cases U with
  | zero => rw [← Point.zero_def, map_zero]; rfl
  | some x y h =>
    unfold incl
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    unfold liftPt inc
    change pointY (tr _ (Point.some _ _ _)) = _
    rw [(tr_some _ _).choose_spec]
    rfl

lemma ratCoord (φ : Isogeny W.toAffine V.toAffine) {x y : k} (h : W.toAffine.Nonsingular x y)
    (hd : φ.xRatFunc.denom.eval x ≠ 0) :
    ∃ y' h', proj φ (.some x y h) =
      .some (φ.xRatFunc.num.eval x / φ.xRatFunc.denom.eval x) y' h' := by
  have hn := (pointMap_ofIsogeny_some_eq_zero_iff (φ := φ) h).not.mpr hd
  have hx := xCoord_pointMap_ofIsogeny_some (φ := φ) h hd
  rw [← hx]
  exact ⟨_,_, (Point.some_coords hn).symm⟩

variable {E T : CubicModel k} [E.curve.IsElliptic] [T.curve.IsElliptic] {d : ℕ}
    (φ : Isogeny E.curve.toAffine T.curve.toAffine) (hd : φ.degree = d)

def rat (hd : φ.degree = d) : RationalPointMap E T d where
  numerator := φ.xRatFunc.num
  denominator := φ.xRatFunc.denom
  coprime := RatFunc.isCoprime_num_denom _
  rational_degree := φ.degree_eq_max_natDegree_xRatFunc.symm.trans hd
  map := proj φ
  coordinates := by
    rintro (_ | ⟨x,y,h⟩) z hz hn
    · cases hz
    cases Option.some.inj hz
    obtain ⟨_,_,he⟩ := ratCoord φ h hn
    rw [he]
    rfl

def ratExt (hd : φ.degree = d) (L : Type) [Field L] [DecidableEq L] [Algebra k L] :
    RationalPointMap (E.map (algebraMap k L)) (T.map (algebraMap k L)) d where
  numerator := φ.xRatFunc.num.map (algebraMap k L)
  denominator := φ.xRatFunc.denom.map (algebraMap k L)
  coprime := (isCoprime_map _).mpr (RatFunc.isCoprime_num_denom _)
  rational_degree := by
    rw [natDegree_map, natDegree_map, ← degree_eq_max_natDegree_xRatFunc, hd]
  map := (tr (curve_map T _)).toAddMonoidHom.comp
    ((geo φ L).comp (tr (curve_map E _)).symm.toAddMonoidHom)
  coordinates := by
    intro U x hx hn
    let f := algebraMap k L
    let a := tr (curve_map E f)
    obtain ⟨P,rfl⟩ := a.surjective U
    change pointX (tr (curve_map T f) (geo φ L (a.symm (a P)))) = _
    rw [AddEquiv.symm_apply_apply]
    cases P with
    | zero => rw [← Point.zero_def, map_zero] at hx; cases hx
    | some u v h =>
      obtain ⟨_,eq⟩ := tr_some (curve_map E f) h
      change pointX (tr _ _) = _ at hx
      rw [eq] at hx
      cases Option.some.inj hx
      obtain ⟨n,b⟩ := rat_parts φ f
      obtain ⟨_,_,he⟩ := ratCoord (φ.map f) h (by rw [b]; exact hn)
      unfold geo
      rw [Hom.ofIsogeny_map, show (Hom.ofIsogeny (φ.map f)).pointMapHom _ = _ from he,
          (tr_some _ _).choose_spec]
      simp [pointX,n,b,f]

lemma rat_comm (hd : φ.degree = d) (P : E.Point) :
    (ratExt φ hd K).map (incl E K P) = incl T K ((rat φ hd).map P) := by
  simp only [incl, ratExt, rat, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, geo_lift]

lemma rat_ker (hd : φ.degree = d) (Q : E.Point)
    (hk : ∀ U, geo φ K U = 0 ↔ ∃ j : ℕ, U = j • liftPt E.curve K Q) (P) :
    (ratExt φ hd K).map P = 0 ↔ ∃ j : ℕ, P = j • incl E K Q := by
  simp only [incl, ratExt, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    EmbeddingLike.map_eq_zero_iff, hk, AddEquiv.symm_apply_eq, map_nsmul]

