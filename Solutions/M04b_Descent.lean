import Solutions.M04b_Frob

noncomputable section
namespace FixedDLP.Prove2Me.M04b
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1000000

variable {k K : Type} [Field k] [Field K]

def wx {W : WeierstrassCurve K} : W.toAffine.Point → Option K
  | .zero => none
  | .some x _ _ => some x

def wy {W : WeierstrassCurve K} : W.toAffine.Point → Option K
  | .zero => none
  | .some _ y _ => some y

lemma coords_ext {W : WeierstrassCurve K} {P Q : W.toAffine.Point}
    (hx : wx P = wx Q) (hy : wy P = wy Q) : P = Q := by
  cases P <;> cases Q <;> simp_all [wx, wy]

lemma twist_elliptic (E : CubicModel k) [h : E.curve.IsElliptic] {η : k} (he : η ≠ 0) :
    (E.twist η).curve.IsElliptic := by
  have hd : (E.twist η).curve.Δ = η ^ 6 * E.curve.Δ := by
    simp [CubicModel.twist, CubicModel.curve, Δ, b₂, b₄, b₆, b₈]
    ring
  rw [isElliptic_iff, hd]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ he)).mul ((isElliptic_iff _).mp h)

variable [DecidableEq K]

lemma scaling (W V : WeierstrassCurve K) (v : Kˣ)
    (he : (⟨v,0,0,0⟩ : VariableChange K) • W = V) :
    ∃ m : V.toAffine.Point ≃+ W.toAffine.Point,
      (∀ U, wx (m U) = (wx U).map (fun x => (v : K)^2 * x)) ∧
      (∀ U, wy (m U) = (wy U).map (fun y => (v : K)^3 * y)) := by
  subst V
  refine ⟨Point.addEquivVariableChange W _,?_,?_⟩ <;> intro U <;>
    cases U <;> simp [Point.coe_addEquivVariableChange,wx,wy,← Point.zero_def]

variable [Fintype k] [Algebra k K]

omit [Fintype k] in
lemma scale_twist (E : CubicModel k) {η : k} {u : K}
    (hu : u ≠ 0) (hs : u^2 = algebraMap k K η) :
    ∃ m : ((E.twist η).curve⁄K).toAffine.Point ≃+ (E.curve⁄K).toAffine.Point,
      (∀ U, wx (m U) = (wx U).map (fun x => x / algebraMap k K η)) ∧
      (∀ U, wy (m U) = (wy U).map (fun y => y / (algebraMap k K η * u))) := by
  let v := (Units.mk0 u hu)⁻¹
  have he : (⟨v,0,0,0⟩ : VariableChange K) • (E.curve⁄K) = (E.twist η).curve⁄K := by
    apply WeierstrassCurve.ext <;>
      simp [v,variableChange_def,CubicModel.curve,CubicModel.twist,
        WeierstrassCurve.baseChange,WeierstrassCurve.map,← hs] <;> (left; ring)
  obtain ⟨m,hx,hy⟩ := scaling _ _ v he
  refine ⟨m,fun U => ?_,fun U => ?_⟩
  · rw [hx]
    congr 1; funext z; simp [v,div_eq_mul_inv,hs,mul_comm]
  · rw [hy]
    congr 1; funext z; simp [v,div_eq_mul_inv,← hs,pow_succ]; ring

lemma frob_x {W : WeierstrassCurve k} (P : (W⁄K).toAffine.Point) :
    wx (fr W K P) = (wx P).map (FiniteField.frobeniusAlgHom k K) := by
  cases P <;> rfl

lemma frob_y {W : WeierstrassCurve k} (P : (W⁄K).toAffine.Point) :
    wy (fr W K P) = (wy P).map (FiniteField.frobeniusAlgHom k K) := by
  cases P <;> rfl

omit [DecidableEq K] in
lemma neg_x {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    wx (-P) = wx P := by cases P <;> rfl

omit [DecidableEq K] [Fintype k] in
lemma neg_y (E : CubicModel k) (P : (E.curve⁄K).toAffine.Point) :
    wy (-P) = (wy P).map Neg.neg := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    simp [wy,negY,CubicModel.curve,WeierstrassCurve.baseChange,WeierstrassCurve.map]

variable [DecidableEq k]

/-- Untwisting identifies rational twist points with the points sent to their
negatives by Frobenius. The extension need only contain a square root of η. -/
structure Untwist (E : CubicModel k) (η : k) (K : Type) [Field K] [DecidableEq K]
    [Algebra k K] where
  T : (E.twist η).Point →+ (E.curve⁄K).toAffine.Point
  inj : Function.Injective T
  coord : ∀ U, wx (T U) = (twistX E η U).map (algebraMap k K)
  anti : ∀ U, fr E.curve K U = -U ↔ ∃ A, T A = U

lemma untwist_exists (E : CubicModel k) [E.curve.IsElliptic] {η : k} {u : K}
    (he : η ≠ 0) (hn : ¬ ∃ y : k, y^2 = η) (hs : u^2 = algebraMap k K η) :
    Nonempty (Untwist E η K) := by
  let π := FiniteField.frobeniusAlgHom k K
  have hu : u ≠ 0 := fun h => (map_ne_zero (algebraMap k K)).mpr he
    (by rw [← hs, h]; simp)
  have hπ : π u = -u := by
    have h : (π u)^2 = u^2 := by rw [← map_pow,hs,π.commutes]
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left
    intro e
    obtain ⟨a,ha⟩ := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap
      (K := k) u).mp e
    exact hn ⟨a,(algebraMap k K).injective (by rw [map_pow,ha,hs])⟩
  have := twist_elliptic E he
  let W := (E.twist η).curve
  obtain ⟨m,mx,my⟩ := scale_twist E hu hs
  have hfr (P : (W⁄K).toAffine.Point) : fr E.curve K (m P) = -m (fr W K P) := by
    apply coords_ext
    · rw [frob_x, neg_x,mx,mx,frob_x]
      cases wx P <;> simp
    · rw [frob_y, neg_y E,my,my,frob_y]
      change FiniteField.frobeniusAlgHom k K u = -u at hπ
      cases wy P <;> simp only [Option.map_some, Option.map_none, map_div₀, map_mul,
        AlgHom.commutes, hπ, mul_neg, div_neg]
  refine ⟨⟨m.toAddMonoidHom.comp (up W K), m.injective.comp up_inj, ?_, ?_⟩⟩
  · intro U
    change wx (m (up W K U)) = _
    rw [mx]
    cases U with
    | zero => rfl
    | some x y h =>
      change some (algebraMap k K x / algebraMap k K η) = some (algebraMap k K (x / η))
      rw [map_div₀]
  · intro U
    obtain ⟨P,rfl⟩ := m.surjective U
    rw [hfr,neg_inj,m.injective.eq_iff,fixed_iff]
    exact ⟨fun ⟨A,hA⟩ => ⟨A,congrArg m hA⟩,fun ⟨A,hA⟩ => ⟨A,m.injective hA⟩⟩

end FixedDLP.Prove2Me.M04b
