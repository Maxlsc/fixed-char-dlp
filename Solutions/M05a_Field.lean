import Solutions.M05_Interface
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]

structure Extension (k : Type) [Field k] [Fintype k] (a : k) where
  L : Type
  [fld : Field L]
  [fin : Fintype L]
  [dec : DecidableEq L]
  [alg : Algebra k L]
  u : L
  square : u ^ 2 = algebraMap k L a
  outside : ¬ ∃ x, algebraMap k L x = u
  degree : Module.finrank k L = 2
  size : Fintype.card L = Fintype.card k ^ 2

attribute [instance] Extension.fld Extension.fin Extension.dec Extension.alg

theorem extension [Fintype k] {a : k} (ha : ¬ ∃ x : k, x ^ 2 = a) :
    Nonempty (Extension k a) := by
  classical
  let F := X ^ 2 - C a
  have hi : Irreducible F := irreducible_X_pow_sub_C_of_prime Nat.prime_two
    fun x e => ha ⟨x,e⟩
  let : Fact (Irreducible F) := ⟨hi⟩
  let L := AdjoinRoot F
  have hd : Module.finrank k L = 2 :=
    (AdjoinRoot.powerBasis hi.ne_zero).finrank.trans (natDegree_X_pow_sub_C a)
  let : Fintype L := Fintype.ofEquiv (Fin F.natDegree → k)
    (AdjoinRoot.powerBasis hi.ne_zero).basis.equivFun.toEquiv.symm
  have hs : AdjoinRoot.root F ^ 2 = algebraMap k L a := by
    have hv : AdjoinRoot.mk F F = 0 := AdjoinRoot.mk_self
    change AdjoinRoot.mk F (X ^ 2 - C a) = 0 at hv
    rw [map_sub, map_pow, sub_eq_zero] at hv
    exact hv
  refine ⟨⟨L, AdjoinRoot.root F, hs, ?_, hd, ?_⟩⟩
  · rintro ⟨x,hx⟩
    apply ha
    exact ⟨x, (algebraMap k L).injective (by rw [map_pow,hx,hs])⟩
  · simpa only [Nat.card_eq_fintype_card,hd] using Module.natCard_eq_pow_finrank (K := k) (V := L)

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

theorem card_quadratic [Fintype k] [Fintype K] [Algebra k K] (E : CubicModel k)
    (hell : E.curve.IsElliptic) (hd : Module.finrank k K = 2)
    (hc : Fintype.card K = Fintype.card k ^ 2) :
    Nat.card (E.map (algebraMap k K)).Point =
      Nat.card E.Point * (2 * (Fintype.card k + 1) - Nat.card E.Point) := by
  have h := E.curve.frobeniusPowTrace_finrank K
  rw [hd, show 2 = 0+2 from rfl, frobeniusPowTrace_add_two, zero_add,
    frobeniusPowTrace_zero, frobeniusPowTrace_one, frobeniusTrace_eq_card_point,
    frobeniusTrace_eq_card_point, Nat.card_eq_fintype_card (α := k),
    Nat.card_eq_fintype_card (α := K), hc] at h
  have he : E.curve.baseChange K = (E.map (algebraMap k K)).curve := by
    simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,CubicModel.map,CubicModel.curve]
  change (_ : ℤ) = _ + 1 - (Nat.card (E.curve.baseChange K).toAffine.Point : ℤ) at h
  rw [he] at h
  unfold CubicModel.Point
  generalize Nat.card E.curve.toAffine.Point = a at h ⊢
  generalize Nat.card (E.map (algebraMap k K)).curve.toAffine.Point = b at h ⊢
  push_cast at h
  have hz : (b : ℤ) = (a : ℤ) * (2 * (Fintype.card k + 1 : ℤ) - a) := by
    linear_combination h
  by_cases ha : a = 0
  · subst a; simpa using hz
  have hl : a ≤ 2 * (Fintype.card k + 1) := by
    by_contra! hb
    have : (2 * (Fintype.card k + 1 : ℤ) - a) < 0 := by omega
    have := mul_neg_of_pos_of_neg (show 0 < (a : ℤ) by omega) this
    omega
  zify [hl]
  exact hz
