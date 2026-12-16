import Solutions.M04_Interface
import PaperLib.NumberTheory.ClassFieldHecke.VeluPointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Isogenous
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.FiniteExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Tactic

noncomputable section
namespace FixedDLP.Prove2Me.M04b
open FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
set_option maxHeartbeats 1200000

variable {k K : Type} [Field k] [Field K]

def cubic (E : CubicModel k) : Cubic k := ⟨1, E.a2, E.a1, E.a0⟩

lemma cubic_poly (E : CubicModel k) : (cubic E).toPoly = E.polynomial := by
  simp [cubic, Cubic.toPoly, CubicModel.polynomial]

lemma poly_degree (E : CubicModel k) : E.polynomial.natDegree = 3 := by
  rw [← cubic_poly]
  exact Cubic.natDegree_of_a_ne_zero (P := cubic E) one_ne_zero

lemma elliptic_iff (E : CubicModel k) (h2 : (2 : k) ≠ 0) :
    E.curve.IsElliptic ↔ E.polynomial.Separable := by
  let f := algebraMap k (AlgebraicClosure k)
  have hΔ : E.curve.Δ = 2^4 * (cubic E).discr := by
    simp [CubicModel.curve, cubic, Cubic.discr, Δ, b₂, b₄, b₆, b₈]
    <;> ring
  have ha : (cubic E).a ≠ 0 := one_ne_zero
  have hn := (Polynomial.map_ne_zero_iff f.injective).mpr (Cubic.ne_zero_of_a_ne_zero ha)
  have h := Cubic.discr_ne_zero_iff_roots_nodup ha (IsAlgClosed.splits ((cubic E).toPoly.map f))
  rw [Cubic.map_roots, nodup_roots_iff_of_splits hn (IsAlgClosed.splits _),
    separable_map, cubic_poly] at h
  rw [isElliptic_iff, isUnit_iff_ne_zero, hΔ, mul_ne_zero_iff, and_iff_right (pow_ne_zero 4 h2), h]

lemma eqn (E : CubicModel k) [E.curve.IsElliptic] {x y : k} :
    E.curve.toAffine.Nonsingular x y ↔ y^2 = E.polynomial.eval x := by
  rw [← equation_iff_nonsingular, equation_iff]
  simp [CubicModel.curve, CubicModel.polynomial]

lemma curve_map (E : CubicModel k) (f : k →+* K) :
    E.curve.map f = (E.map f).curve := by
  simp [CubicModel.map, CubicModel.curve, WeierstrassCurve.map]

variable [DecidableEq k] [DecidableEq K]
def inc (W : WeierstrassCurve k) (f : k →+* K) : W.toAffine.Point →+ (W.map f).toAffine.Point :=
  AddMonoidHom.mk' (Point.mapAlong f f.injective) (Point.mapAlong_add f f.injective)

lemma inc_inj (W : WeierstrassCurve k) (f : k →+* K) : Function.Injective (inc W f) :=
  Point.mapAlong_injective f f.injective

lemma cyclic_iff {A : Type} [AddCommGroup A] {Q U : A} (h : 0 < addOrderOf Q) :
    U ∈ AddSubgroup.zmultiples Q ↔ ∃ j : ℕ, U = j • Q := by
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨(j % (addOrderOf Q : ℤ)).toNat, ?_⟩
    rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
        Int.emod_def, sub_smul, mul_comm, mul_smul, natCast_zsmul,
        addOrderOf_nsmul_eq_zero, smul_zero, sub_zero]
  · rintro ⟨j,rfl⟩
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

omit [DecidableEq k] in
lemma normalize (W : WeierstrassCurve k) (h2 : (2 : k) ≠ 0) :
    ∃ (E : CubicModel k) (C : VariableChange k), C • W = E.curve ∧ C.u = 1 ∧ C.r = 0 := by
  let C : VariableChange k := ⟨1, 0, -W.a₁ / 2, -W.a₃ / 2⟩
  refine ⟨⟨(C • W).a₂, (C • W).a₄, (C • W).a₆⟩, C, ?_, rfl, rfl⟩
  ext <;> simp [CubicModel.curve, variableChange_a₁, variableChange_a₃, C]
  all_goals (field_simp; ring)

omit [DecidableEq k] in
lemma vcX {W W' : WeierstrassCurve k} (C : VariableChange k)
    (hc : C • W = W') (hu : C.u = 1) (hr : C.r = 0) :
    (variableChangeIsogeny C hc).fieldPullback W'.toAffine.genericX = W.toAffine.genericX := by
  subst W'
  simp only [Affine.genericX_def, fieldPullback_algebraMap,
    variableChangeIsogeny_pullback, variableChangePullback_apply,
    Affine.CoordinateRing.mk, AdjoinRoot.mk_C,
    Affine.CoordinateRing.variableChangeEquiv_symm_of_X]
  simp [VariableChange.inv_def, hu, hr]

