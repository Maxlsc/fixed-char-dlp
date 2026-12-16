import Solutions.M04_Interface
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Polynomial.Expand
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

namespace FixedDLP.Prove2Me.M04a

open FixedDLP Polynomial WeierstrassCurve

variable {K : Type} [Field K]

private def cubic (E : CubicModel K) : Cubic K := ⟨1, E.a2, E.a1, E.a0⟩

private lemma cubic_poly (E : CubicModel K) : (cubic E).toPoly = E.polynomial := by
  simp [cubic, Cubic.toPoly, CubicModel.polynomial]

private lemma delta (E : CubicModel K) : E.curve.Δ = 2 ^ 4 * (cubic E).discr := by
  let _ : E.curve.IsCharNeTwoNF := ⟨rfl, rfl⟩
  rw [Δ_of_isCharNeTwoNF]
  simp only [cubic, Cubic.discr, CubicModel.curve]
  ring

theorem elliptic_iff (h2 : (2 : K) ≠ 0) (E : CubicModel K) :
    E.curve.IsElliptic ↔ E.polynomial.Separable := by
  have ha : (cubic E).a ≠ 0 := one_ne_zero
  let L := SplittingField (cubic E).toPoly
  let φ := algebraMap K L
  have hs : ((cubic E).toPoly.map φ).Splits := SplittingField.splits _
  have hz := (Polynomial.map_ne_zero_iff φ.injective).mpr (Cubic.ne_zero_of_a_ne_zero ha)
  rw [isElliptic_iff, isUnit_iff_ne_zero, delta, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero 4 h2), Cubic.discr_ne_zero_iff_roots_nodup ha hs,
    Cubic.roots, Cubic.map_toPoly, nodup_roots_iff_of_splits hz hs, separable_map, cubic_poly]

private theorem twist_elliptic (E : CubicModel K) [E.curve.IsElliptic] {η : K} (hη : η ≠ 0) :
    (E.twist η).curve.IsElliptic := by
  have h : (E.twist η).curve.Δ = η ^ 6 * E.curve.Δ := by
    rw [delta, delta]
    simp only [cubic, Cubic.discr, CubicModel.twist]
    ring
  rw [isElliptic_iff, h]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 hη)).mul E.curve.isUnit_Δ

variable [Fintype K] [DecidableEq K]

/-- Sum the number of square roots in each affine fiber, including the roots
of the cubic. The point at infinity cancels in the trace. -/
theorem trace_sum (hK : ringChar K ≠ 2) (E : CubicModel K) :
    E.curve.frobeniusTrace = -∑ x : K, quadraticChar K (E.polynomial.eval x) := by
  classical
  have heq (x y : K) : E.curve.toAffine.Equation x y ↔ y ^ 2 = E.polynomial.eval x := by
    rw [Affine.equation_iff]
    simp [CubicModel.curve, CubicModel.polynomial, WeierstrassCurve.toAffine]
  let e : {P : K × K // E.curve.toAffine.Equation P.1 P.2} ≃
      Σ x : K, {y : K // y ^ 2 = E.polynomial.eval x} :=
    { toFun := fun ⟨⟨x,y⟩, h⟩ => ⟨x, y, (heq x y).mp h⟩
      invFun := fun ⟨x,y,h⟩ => ⟨(x,y), (heq x y).mpr h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have roots (a : K) : (Fintype.card {y : K // y ^ 2 = a} : ℤ) = quadraticChar K a + 1 := by
    simpa only [Set.toFinset_card] using! quadraticChar_card_sqrts hK a
  rw [frobeniusTrace_def, pointCount_def, Nat.card_congr e, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, roots, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

theorem twist_count (hK : ringChar K ≠ 2) (h2 : (2 : K) ≠ 0)
    {η : K} (hη : η ≠ 0) (hn : quadraticChar K η = -1) (E : CubicModel K)
    (hE : E.polynomial.Separable) :
    Nat.card (E.twist η).Point + Nat.card E.Point = 2 * (Fintype.card K + 1) := by
  let _ := (elliptic_iff h2 E).mpr hE
  let _ := twist_elliptic E hη
  have hs : E.curve.frobeniusTrace = -(E.twist η).curve.frobeniusTrace := by
    rw [trace_sum hK, trace_sum hK, neg_neg, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ η hη) _ _ fun x => ?_
    have he : (E.twist η).polynomial.eval (η * x) = η ^ 3 * E.polynomial.eval x := by
      simp only [CubicModel.polynomial, CubicModel.twist, eval_add, eval_mul, eval_pow,
        eval_X, eval_C]
      ring
    rw [Equiv.mulLeft₀_apply, he, map_mul, map_pow, hn]
    ring
  rw [frobeniusTrace_def, frobeniusTrace_def, Nat.card_eq_fintype_card,
    pointCount_eq_card_point, pointCount_eq_card_point] at hs
  unfold CubicModel.Point
  omega

private lemma zero_count (E : CubicModel K) :
    (Finset.univ.filter (fun x => E.polynomial.eval x = 0)).card ≤ 3 := by
  have h : Finset.univ.filter (fun x => E.polynomial.eval x = 0) =
      (cubic E).roots.toFinset := by
    ext x
    have ha : (cubic E).a ≠ 0 := one_ne_zero
    rw [Multiset.mem_toFinset, Cubic.mem_roots_iff (Cubic.ne_zero_of_a_ne_zero ha)]
    simp [cubic, CubicModel.polynomial]
  rw [h]
  exact Cubic.card_roots_le

/-- The trace is twice the nonsquare count plus the zero count minus q. -/
theorem omega_bound (hK : ringChar K ≠ 2) (h2 : (2 : K) ≠ 0) {s : ℕ} (hs : Fintype.card K = s ^ 2)
    (E : CubicModel K) :
    Fintype.card K ≤ 2 * ((omega (Fintype.card K) E).card + s) + 3 := by
  let q := Fintype.card K
  let Z := Finset.univ.filter (fun x => E.polynomial.eval x = 0)
  have hh : q / 2 = (q - 1) / 2 := by
    have := FiniteField.odd_card_of_char_ne_two hK
    unfold q
    omega
  have hpoint (a : K) :
      -quadraticChar K a = 2 * (if a ^ ((q - 1) / 2) = -1 then (1 : ℤ) else 0) +
        (if a = 0 then 1 else 0) - 1 := by
    have hpow : (quadraticChar K a : K) = a ^ ((q - 1) / 2) := by
      rw [← hh, quadraticChar_eq_pow_of_char_ne_two' hK]
    rw [← hpow]
    by_cases ha : a = 0
    · simp [ha]
    have hne : (1 : K) ≠ -1 := by
      intro he
      apply h2
      linear_combination he
    rcases quadraticChar_dichotomy ha with h | h <;> norm_num [h, ha, hne]
  have htr : E.curve.frobeniusTrace =
      2 * ((omega q E).card : ℤ) + Z.card - q := by
    rw [trace_sum hK, ← Finset.sum_neg_distrib]
    simp only [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rfl
  have hH := E.curve.frobeniusTrace_sq_le_four_mul_card
  rw [Nat.card_eq_fintype_card, hs, Nat.cast_pow] at hH
  have hb : -(2 * (s : ℤ)) ≤ E.curve.frobeniusTrace := by
    nlinarith [sq_nonneg (E.curve.frobeniusTrace + 2 * (s : ℤ))]
  have hz : Z.card ≤ 3 := zero_count E
  change q ≤ 2 * ((omega q E).card + s) + 3
  omega

end FixedDLP.Prove2Me.M04a
