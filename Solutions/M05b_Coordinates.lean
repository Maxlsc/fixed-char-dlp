/- Includes the field construction adapted from BinaryCircle.WeightModelMap (MIT). -/
import Solutions.M05b_Pull
import Solutions.M01.BinaryLogarithms.Formal.BinaryCircle.WeightModelMap

noncomputable section
namespace FixedDLP.Prove2Me.M05b
open FixedPrimeDLP WeierstrassCurve WeierstrassCurve.Affine
open BinaryCircle.Weight.Divisors BinaryCircle.Weight.Divisors.Weierstrass BinaryCircle.Plane.Local
open FreeAbelianGroup
open Point (xCoord yCoord)
set_option maxHeartbeats 250000
set_option linter.unusedSectionVars false

variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
  {W V : Affine L} [W.IsElliptic] [V.IsElliptic]

open Polynomial Filter

theorem field_of_regular (φ : W.Point →+ V.Point)
    (hi : ∀ z, {P | φ P = z}.Finite)
    (X Y : W.FunctionField)
    (reg : ∀ᶠ P in cofinite, ∃ (hP : P ≠ 0), φ P ≠ 0 ∧
      Regular (ev P hP) X (xCoord (φ P)) ∧ Regular (ev P hP) Y (yCoord (φ P))) :
    ∃ ρ : V.FunctionField →+* W.FunctionField, PullLaw φ ρ ∧ ρ (fieldX V) = X := by
  let s := {P | ∃ (hP : P ≠ 0), φ P ≠ 0 ∧
      Regular (ev P hP) X (xCoord (φ P)) ∧ Regular (ev P hP) Y (yCoord (φ P))}
  have hs : sᶜ.Finite := reg
  have hinf : s.Infinite := by
    intro h
    exact Set.infinite_univ (by simpa using h.union hs)
  have he : Y^2 + (algebraMap L W.FunctionField V.a₁*X + algebraMap L W.FunctionField V.a₃)*Y =
      X^3 + algebraMap L W.FunctionField V.a₂*X^2 + algebraMap L W.FunctionField V.a₄*X +
        algebraMap L W.FunctionField V.a₆ := by
    simp only [← Generic.coeff_alg]
    by_contra hne
    apply hinf
    apply (finite_regular_zeros (sub_ne_zero.mpr hne)).subset
    intro P hP
    obtain ⟨hp,hq,hx,hy⟩ := hP
    have c := regular_coeff hp
    have hh := ((hy.power 2).add ((((c V.a₁).mul hx).add (c V.a₃)).mul hy)).sub
      ((((hx.power 3).add ((c V.a₂).mul (hx.power 2))).add ((c V.a₄).mul hx)).add (c V.a₆))
    have eq := (Point.nonsingular_coords hq).1
    rw [equation_iff] at eq
    rw [add_assoc, ← add_mul] at eq
    rw [eq, sub_self] at hh
    exact ⟨hp,hh⟩
  have hn : ∀ z w : L, V.Nonsingular z w → X = algebraMap L W.FunctionField z →
      Y = algebraMap L W.FunctionField w → False := by
    intro z w hw hX hY
    apply hinf
    apply (hi (.some z w hw)).subset
    intro P hP
    obtain ⟨hp,hq,hx,hy⟩ := hP
    rw [hX, ← Generic.coeff_alg] at hx
    rw [hY, ← Generic.coeff_alg] at hy
    exact Point.eq_of_coords hq (Point.some_ne_zero hw) (hx.unique (regular_coeff hp z))
      (hy.unique (regular_coeff hp w))
  let ρ := Generic.field V X Y he hn
  have hρ : ∀ a, ρ (coefficient V a) = coefficient W a :=
    fun a => (Generic.on_constant _ _ _ _ _ a).trans (Generic.coeff_alg W a).symm
  have h₁ : ρ (fieldX V) = X := Generic.on_X _ _ _ _ _
  have h₂ : ρ (fieldY V) = Y := Generic.on_Y _ _ _ _ _
  refine ⟨ρ,⟨hρ,s,hs,?_⟩,h₁⟩
  intro P hP
  obtain ⟨hp,hq,hx,hy⟩ := hP
  refine ⟨hp,hq,fun f a h => pull_regular hp hq ρ hρ ?_ ?_ h⟩
  · rw [h₁]; exact hx
  · rw [h₂]; exact hy

lemma finite_x (W : Affine L) (x : L) : {P : W.Point | xCoord P = x}.Finite := by
  by_cases h : ∃ P : W.Point, P ≠ 0 ∧ xCoord P = x
  · obtain ⟨P,hp,rfl⟩ := h
    refine (((Set.finite_singleton (-P)).insert P).insert 0).subset fun Q hQ => ?_
    by_cases h : Q = 0
    · exact .inl h
    exact .inr (Point.eq_or_eq_neg_of_xCoord_eq h hp hQ)
  · exact (Set.finite_singleton 0).subset fun P hp => by_contra fun hn => h ⟨P,hn,hp⟩

lemma finite_fiber {A B : Type} [AddCommGroup A] [AddCommGroup B] {φ : A →+ B}
    (h : {U | φ U = 0}.Finite) (V : B) : {U | φ U = V}.Finite := by
  by_cases hx : ∃ P, φ P = V
  · obtain ⟨P,rfl⟩ := hx
    exact (h.image (· + P)).subset fun U hU =>
      ⟨U-P, show φ (U-P) = 0 by rw [map_sub,show φ U = φ P from hU, sub_self], sub_add_cancel _ _⟩
  exact Set.finite_empty.subset fun U hU => (hx ⟨U,hU⟩).elim

lemma reg_poly {P : W.Point} (hp : P ≠ 0) (A : L[X]) :
    Regular (ev P hp) (eval₂ (coefficient W) (fieldX W) A) (A.eval (xCoord P)) := by
  induction A using Polynomial.induction_on' with
  | add p q h g => rw [eval₂_add,eval_add]; exact h.add g
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,eval₂_mul,eval_mul,eval₂_C,eval_C,eval₂_pow,eval_pow,eval₂_X,eval_X]
    exact (regular_coeff hp _).mul ((rx hp).power n)

lemma regular_unit {P : W.Point} (hp : P ≠ 0) {a : L} {f : W.FunctionFieldˣ}
    (h : Regular (ev P hp) f.val a) (ha : a ≠ 0) : coeff P (divisor f) = 0 := by
  have h' : At (ev P hp) f (Units.mk0 a ha) := h
  have hn := regular_nonnegative hp (f := f⁻¹) (c := ((Units.mk0 a ha)⁻¹).val) h'.inv
  rw [divisor_inv,map_neg] at hn
  exact le_antisymm (by omega) (regular_nonnegative hp h)

lemma vert (P : W.Point) (hp : P ≠ 0) :
    divisor (vertical W (xCoord P)) = of P + of (-P) - 2 • of 0 := by
  simpa only [Point.some_coords hp] using (vertical_rep (Point.nonsingular_coords hp)).divisor_eq

lemma vert_val (a : L) : (vertical W a).val = fieldX W - coefficient W a := by
  change algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W a) = _
  rw [algebraMap_XClass,fieldX_eq,Generic.coeff_alg]

