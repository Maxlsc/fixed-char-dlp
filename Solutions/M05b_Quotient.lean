import Solutions.M05b_Coordinates

noncomputable section
namespace FixedDLP.Prove2Me.M05b
open FixedPrimeDLP WeierstrassCurve WeierstrassCurve.Affine
open BinaryCircle.Weight.Divisors BinaryCircle.Weight.Divisors.Weierstrass BinaryCircle.Plane.Local
open FreeAbelianGroup
open Point (xCoord yCoord)
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
  {W V : Affine L} [W.IsElliptic] [V.IsElliptic]

open Filter Polynomial
variable {E D : CubicModel L} [E.curve.IsElliptic] [D.curve.IsElliptic] {d : ℕ}
    (M : RationalPointMap E D d)

lemma neg_y (P : E.Point) : yCoord (-P) = -yCoord P := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h => rw [Point.yCoord_neg (Point.some_ne_zero h)]; simp [negY,CubicModel.curve]

lemma weq {P : E.Point} (hP : P ≠ 0) :
    (yCoord P)^2 = (xCoord P)^3 + E.a2 * (xCoord P)^2 + E.a1 * xCoord P + E.a0 := by
  have h := (Point.nonsingular_coords hP).1
  rw [equation_iff] at h
  simpa [CubicModel.curve] using h

lemma two_free {P : E.Point} (h : P ≠ -P) : P ≠ 0 ∧ yCoord P ≠ 0 := by
  have hn : P ≠ 0 := fun he => h (by rw [he,neg_zero])
  exact ⟨hn,fun hz => h (Point.eq_of_coords hn (neg_ne_zero.mpr hn)
    (Point.xCoord_neg _).symm (by rw [neg_y,hz,neg_zero]))⟩

lemma avoid_sign {A : E.Point →+ D.Point} (hk : ∀ R, {P | A P = R}.Finite) :
    ∀ᶠ P in cofinite, A P ≠ -(A P) := by
  classical
  refine ((double_finite (0 : D.Point)).biUnion fun R _ => hk R).subset ?_
  intro P h
  exact Set.mem_biUnion (x := A P) (show 2 • A P = 0 by
    rw [two_nsmul,add_eq_zero_iff_eq_neg]; exact not_not.mp h) rfl

lemma ary {P R : D.Point} (hp : P ≠ 0) (hr : R ≠ 0) (hx : xCoord P ≠ xCoord R)
    (hn : (2 : L) * yCoord R ≠ 0) :
    yCoord P = ((xCoord P ^ 3 + D.a2 * xCoord P ^ 2 + D.a1 * xCoord P + D.a0) +
      yCoord R ^ 2 - (xCoord (P+R) + D.a2 + xCoord P + xCoord R) *
        (xCoord P - xCoord R)^2) / (2 * yCoord R) := by
  rw [(secant hp hr hx).1,← weq hp]
  simp only [addX, show D.curve.a₁ = 0 from rfl, show D.curve.a₂ = D.a2 from rfl,zero_mul,add_zero]
  have h := sub_ne_zero.mpr hx
  rw [eq_div_iff hn, show ∀ a b c d : L, a - b - c - d + b + c + d = a by intros; ring, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  ring

lemma denom_ne (hd : 0 < d) : M.denominator ≠ 0 := by
  intro h
  have hu := M.coprime
  rw [h,isCoprime_zero_right] at hu
  have ht := M.rational_degree
  rw [h,natDegree_zero,natDegree_eq_zero_of_isUnit hu] at ht
  omega

lemma poly_avoid {A : L[X]} (ha : A ≠ 0) (E : CubicModel L) :
    ∀ᶠ P : E.Point in cofinite, A.eval (xCoord P) ≠ 0 := by
  refine (A.roots.toFinset.finite_toSet.biUnion fun x _ => finite_x E.curve x).subset ?_
  intro P h
  exact Set.mem_biUnion (x := xCoord P)
    (Multiset.mem_toFinset.mpr ((mem_roots ha).mpr (not_not.mp h))) rfl

lemma rat_value {P : E.Point} (hp : P ≠ 0) (hd : M.denominator.eval (xCoord P) ≠ 0) :
    M.map P ≠ 0 ∧ xCoord (M.map P) =
      M.numerator.eval (xCoord P) / M.denominator.eval (xCoord P) := by
  have h := M.coordinates P (xCoord P) (by cases P with
    | zero => exact (hp rfl).elim
    | some => rfl) hd
  generalize M.map P = A at h ⊢
  cases A with
  | zero => contradiction
  | some x y h' => exact ⟨Point.some_ne_zero h',Option.some.inj h⟩

abbrev ratX := eval₂ (coefficient E.curve) (fieldX E.curve) M.numerator /
    eval₂ (coefficient E.curve) (fieldX E.curve) M.denominator

lemma rat_reg (hd : 0 < d) :
    ∀ᶠ P : E.Point in cofinite, ∃ (hp : P ≠ 0), M.map P ≠ 0 ∧
      Regular (ev P hp) (ratX M) (xCoord (M.map P)) := by
  filter_upwards [poly_avoid (denom_ne M hd) E, eventually_cofinite_ne 0] with P hn hp
  obtain ⟨h,hx⟩ := rat_value M hp hn
  exact ⟨hp,h,hx.symm ▸ (reg_poly hp _).div (reg_poly hp _) hn⟩

lemma rat_pull (hd : 0 < d) (h2 : (2 : L) ≠ 0) (hk : ∀ R, {P | M.map P = R}.Finite) :
    ∃ ρ : D.curve.toAffine.FunctionField →+* E.curve.toAffine.FunctionField,
      PullLaw M.map ρ ∧ ρ (fieldX D.curve) = ratX M := by
  obtain ⟨T,ht⟩ := (avoid_sign hk).exists
  have ht' := two_free ht
  let c := coefficient E.curve
  let X := ratX M
  let R := M.map T
  let Y := ((X ^ 3 + c D.a2 * X ^ 2 + c D.a1 * X + c D.a0) +
      c (yCoord R) ^ 2 - (tr T X + c D.a2 + X + c (xCoord R)) *
        (X - c (xCoord R))^2) / (c 2 * c (yCoord R))
  apply field_of_regular M.map hk X Y
  have ha := rat_reg M hd
  have ht := (Equiv.addRight T).injective.tendsto_cofinite.eventually ha
  have avoid (R : D.Point) : ∀ᶠ P in cofinite, M.map P ≠ R := by
    exact (hk R).subset fun _ h => not_not.mp h
  filter_upwards [ha,ht,avoid R,avoid (-R)] with P h h' ne ne'
  obtain ⟨hp,hq,hx⟩ := h
  obtain ⟨hp',_,hx'⟩ := h'
  have hh := tr_regular P T hp hp' X (xCoord (M.map (P+T))) hx'
  rw [map_add] at hh
  have hxneq : xCoord (M.map P) ≠ xCoord R :=
    fun e => (Point.eq_or_eq_neg_of_xCoord_eq hq ht'.1 e).elim ne ne'
  refine ⟨hp,hq,hx,?_⟩
  rw [ary hq ht'.1 hxneq (mul_ne_zero h2 ht'.2)]
  have c := regular_coeff hp
  exact ((((((hx.power 3).add ((c D.a2).mul (hx.power 2))).add
    ((c D.a1).mul hx)).add (c D.a0)).add ((c (yCoord R)).power 2)).sub
    ((((hh.add (c D.a2)).add hx).add (c (xCoord R))).mul
      ((hx.sub (c (xCoord R))).power 2))).div ((c 2).mul (c (yCoord R))) (mul_ne_zero h2 ht'.2)

