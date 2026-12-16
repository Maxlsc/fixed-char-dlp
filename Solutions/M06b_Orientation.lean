import Solutions.M06b_Factors
import Solutions.M06_FieldPower
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace FixedDLP.Prove2Me.M06

open FixedPrimeDLP Polynomial

private theorem m06_embed_q_fixed (p n : Nat) [NeZero p]
    {f g h : Word p} {I : FieldModel p n f g h} (F : Fiber p n I)
    (z : F.k) :
    (algebraMap F.k F.J z) ^ auxiliaryQ p n = algebraMap F.k F.J z := by
  have hz := congrArg (algebraMap F.k F.J) (FiniteField.pow_card z)
  simpa [F.card_k, auxiliaryQ] using hz

private theorem q_iterate {p n : Nat} [NeZero p]
    {f g h : Word p} {I : FieldModel p n f g h} (F : Fiber p n I) (j : Nat) (x : F.J) :
    (F.qFrobenius ^ j) x = x ^ (auxiliaryQ p n ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    change (F.qFrobenius)^[j+1] x = _
    rw [Function.iterate_succ_apply']
    change F.qFrobenius ((F.qFrobenius ^ j) x) = _
    rw [ih, F.qFrobenius_apply, ← pow_mul, pow_succ]

theorem m06_qfactor_eval {p n : Nat} [NeZero p]
    {f g h : Word p} {I : FieldModel p n f g h} {F : Fiber p n I}
    (D : InterpolationInstance F) (z : F.k) (i : Fin (extensionDegree n)) :
    (qFactor D i).eval (algebraMap F.k F.J z) =
      (D.factor.eval (algebraMap F.k F.J z)) ^ (auxiliaryQ p n ^ i.val) := by
  have hfix : F.qFrobenius (algebraMap F.k F.J z) = algebraMap F.k F.J z := by
    rw [F.qFrobenius_apply, m06_embed_q_fixed]
  have hiter (j : Nat) : (F.qFrobenius ^ j) (algebraMap F.k F.J z) =
      algebraMap F.k F.J z := by
    induction j with
    | zero => simp
    | succ j ih =>
      change (F.qFrobenius)^[j + 1] (algebraMap F.k F.J z) = _
      rw [Function.iterate_succ_apply']
      change F.qFrobenius ((F.qFrobenius ^ j) (algebraMap F.k F.J z)) = _
      rw [ih, hfix]
  rw [qFactor]
  calc
    (D.factor.map (F.qFrobenius ^ i.val)).eval (algebraMap F.k F.J z) =
        (D.factor.map (F.qFrobenius ^ i.val)).eval
          ((F.qFrobenius ^ i.val) (algebraMap F.k F.J z)) := by rw [hiter]
    _ = (F.qFrobenius ^ i.val) (D.factor.eval (algebraMap F.k F.J z)) := by
      simpa using eval_map_apply (F.qFrobenius ^ i.val) (algebraMap F.k F.J z)
    _ = _ := q_iterate F i.val _

theorem m06_sfactor_eval {p n : Nat} [NeZero p]
    {f g h : Word p} {I : FieldModel p n f g h} {F : Fiber p n I}
    (D : InterpolationInstance F) (z : F.k) (i : Fin (extensionDegree n)) :
    (sFactor D i).eval ((algebraMap F.k F.J z) ^ auxiliaryS p n) =
      ((qFactor D i).eval (algebraMap F.k F.J z)) ^ auxiliaryS p n := by
  rw [sFactor]
  have harg : (algebraMap F.k F.J z) ^ auxiliaryS p n =
      F.sFrobenius (algebraMap F.k F.J z) := (F.sFrobenius_apply _).symm
  rw [harg]
  rw [eval_map_apply (F.sFrobenius) (algebraMap F.k F.J z)]
  rw [F.sFrobenius_apply]

variable {p n : Nat} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I} (D : InterpolationInstance F)

abbrev point (z : Samples D) : F.J := algebraMap F.k F.J z.val

theorem qeval_ne (z : Samples D) (i) : (qFactor D i).eval (point D z) ≠ 0 := by
  rw [point, m06_qfactor_eval]
  exact pow_ne_zero _ (D.eval_nonzero z.val z.property)

private theorem ss_point (z : Samples D) :
    F.sFrobenius (point D z ^ auxiliaryS p n) = point D z := by
  rw [F.sFrobenius_apply, ← pow_mul, ← sq]
  exact m06_embed_q_fixed p n F _

private theorem rotate_val {d : ℕ} (i : Fin d) :
    (finRotate d i).val = if i.val + 1 = d then 0 else i.val + 1 := by
  cases d with
  | zero => exact i.elim0
  | succ d =>
    rw [finRotate_apply, Fin.val_add_one]
    simp [Fin.ext_iff]

/-- A second coefficient twist takes the factor to the next conjugate,
including the wrap at the last index. -/
theorem twist (i) :
    (sFactor D i).map F.sFrobenius = qFactor D (finRotate _ i) := by
  rw [sFactor, qFactor, qFactor, Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext x
  rw [RingHom.comp_apply, RingHom.comp_apply, F.sFrobenius_apply, F.sFrobenius_apply,
    ← pow_mul, ← sq, q_iterate, q_iterate, rotate_val]
  change (x ^ (auxiliaryQ p n ^ i.val)) ^ auxiliaryQ p n = _
  rw [← pow_mul, ← pow_succ]
  split
  · rename_i he
    rw [he, ← F.card_J, FiniteField.pow_card, pow_zero, pow_one]
  · rfl

theorem rotate_eval (z : Samples D) (i) :
    (sFactor D i).eval (point D z ^ auxiliaryS p n) ^ auxiliaryS p n =
      (qFactor D (finRotate _ i)).eval (point D z) := by
  rw [← F.sFrobenius_apply, ← eval_map_apply, twist, ss_point]

theorem prod_fixed (z : Samples D) :
    (∏ i, (qFactor D i).eval (point D z)) ^ auxiliaryQ p n =
      ∏ i, (qFactor D i).eval (point D z) := by
  rw [← Finset.prod_pow]
  refine Eq.trans ?_ (Equiv.prod_comp (finRotate _) (fun i => (qFactor D i).eval (point D z)))
  apply Finset.prod_congr rfl
  intro i _
  rw [← rotate_eval, point, m06_sfactor_eval, ← pow_mul, ← sq]
  rfl

/-- Conditions on the polynomial pair that can be reused after division. -/
structure Fits (L R : F.J[X]) : Prop where
  left_ne : L ≠ 0
  right_ne : R ≠ 0
  left_deg : L.natDegree ≤ multiplicityParameter n * auxiliaryS p n
  right_deg : R.natDegree ≤ multiplicityParameter n * auxiliaryS p n
  eqn : ∀ z : Samples D, L.eval (point D z ^ auxiliaryS p n) = R.eval (point D z)

variable {D} {L R : F.J[X]}

theorem Fits.right_bound (H : Fits D L R) (hm : MultiplicityEstimate D) (i) :
    factorMultiplicity (qFactor D i) R % auxiliaryS p n ≤
      2 * multiplicityParameter n + 10 := by
  let φ := algebraMap F.J (AlgebraicClosure F.J)
  obtain ⟨ξ, hξ, he⟩ := exists_rootMultiplicity_eq_factorMultiplicity
    (P := qFactor D i) (D.factor_monic.map _) (Separable.map D.factor_separable)
    (qpos D i) H.right_ne
  rw [← he]
  apply hm R L H.right_ne H.right_deg H.left_deg (fun z => (H.eqn z).symm) _ φ ξ
  intro hz
  have hc : IsCoprime (qFactor D i) (D.cubic.polynomial.map (algebraMap F.k F.J)) :=
    D.conjugate_away_from_branch i
  obtain ⟨a,b,hab⟩ := hc.map (Polynomial.mapRingHom φ)
  change a * (qFactor D i).map φ + b *
    ((D.cubic.polynomial.map (algebraMap F.k F.J)).map φ) = 1 at hab
  have heval := congrArg (Polynomial.eval ξ) hab
  simp only [eval_add, eval_mul, eval_one] at heval
  change ((qFactor D i).map φ).eval ξ = 0 at hξ
  rw [hξ, hz, mul_zero, mul_zero, zero_add] at heval
  exact zero_ne_one heval

/-- Twisting swaps the two sides because the square of the twist fixes
every sample. The branch condition is then available at the next conjugate. -/
theorem Fits.left_bound (H : Fits D L R) (hm : MultiplicityEstimate D) (i) :
    factorMultiplicity (sFactor D i) L % auxiliaryS p n ≤
      2 * multiplicityParameter n + 10 := by
  have H' : Fits D (R.map F.sFrobenius) (L.map F.sFrobenius) := by
    refine ⟨(Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr H.right_ne,
      (Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr H.left_ne,
      by rw [natDegree_map]; exact H.right_deg,
      by rw [natDegree_map]; exact H.left_deg, ?_⟩
    intro z
    calc
      _ = F.sFrobenius (R.eval (point D z)) := by
        rw [← F.sFrobenius_apply, eval_map_apply]
      _ = F.sFrobenius (L.eval (point D z ^ auxiliaryS p n)) := congrArg _ (H.eqn z).symm
      _ = _ := by rw [← eval_map_apply, ss_point]
  have hmon : (sFactor D i).Monic := (D.factor_monic.map _).map _
  rw [← mult_map F.sFrobenius hmon (spos D i) H.left_ne, twist]
  exact H'.right_bound hm _

end FixedDLP.Prove2Me.M06
