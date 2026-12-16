import Solutions.M06b_Carry
import Solutions.M06b_Divide

noncomputable section
set_option maxHeartbeats 1000000

namespace FixedDLP.Prove2Me.M06
open FixedPrimeDLP Polynomial

variable {p n : Nat} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I} (D : InterpolationInstance F)

def table (x : Nat) (u : F.Jˣ) (z : Samples D) : F.J :=
  (u : F.J) * D.factor.eval (point D z) ^ x

def leftP (x : Nat) : F.J[X] :=
  ∏ i, sFactor D i ^ (hi p n x i + 1)

def rightP (x : Nat) : F.J[X] :=
  ∏ i, qFactor D i ^ (auxiliaryS p n - lo p n x i)

variable {x : ℕ}

omit [NeZero p] in
theorem pack_digits (hx : x < fiberGroupSize p n) :
    ∑ i, (auxiliaryS p n * hi p n x i + lo p n x i) * auxiliaryQ p n ^ i.val = x := by
  have hx' : x < auxiliaryQ p n ^ extensionDegree n := by
    unfold fiberGroupSize at hx
    omega
  refine Eq.trans ?_ (BinaryLog.Radix.pack_unpacked hx')
  unfold BinaryLog.Radix.pack
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_comm]
  simp only [hi, lo, BinaryTwo.high, BinaryTwo.low, auxiliaryQ, pow_two, Nat.div_add_mod]

theorem digits_pow (hx : x < fiberGroupSize p n) (z : Samples D) :
    D.factor.eval (point D z) ^ x =
      ∏ i, (qFactor D i).eval (point D z) ^ (auxiliaryS p n * hi p n x i + lo p n x i) := by
  conv => lhs; rhs; rw [← pack_digits hx]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [point, m06_qfactor_eval, ← pow_mul, Nat.mul_comm]

/-- Record the polynomial forms as well as the witness, so minimality
can later be compared against the exact left product. -/
theorem m06_true_pair (P : ParameterFacts p n)
    (hx : x < fiberGroupSize p n) (u : F.Jˣ) :
    ∃ v : RoundPair D (table D x u), ∃ a b : F.J, a ≠ 0 ∧ b ≠ 0 ∧
      v.left = C a * leftP D x ∧ v.right = C b * rightP D x := by
  let s := auxiliaryS p n
  have hSconst (i) : (sFactor D i).coeff 0 ≠ 0 := by
    rw [sFactor, coeff_map]
    exact (map_ne_zero_iff F.sFrobenius (RingHom.injective _)).mpr
      (D.conjugate_nonzero_constant i)
  have hL0 : (leftP D x).coeff 0 ≠ 0 := by
    rw [leftP, coeff_zero_eq_eval_zero, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [eval_pow, ← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ (hSconst i)
  let a := ((leftP D x).coeff 0)⁻¹
  let b := a * (u : F.J)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hL0
  have hb : b ≠ 0 := mul_ne_zero ha (inv_ne_zero (Units.ne_zero u))
  let L := C a * leftP D x
  let R := C b * rightP D x
  have hn : L.coeff 0 = 1 := by
    change (C a * leftP D x).coeff 0 = 1
    rw [coeff_C_mul]
    exact inv_mul_cancel₀ hL0
  have hl : L ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha)
    (powers_ne _ (fun i => ne_zero_of_natDegree_gt (spos D i)) _)
  have hr : R ≠ 0 := mul_ne_zero (C_ne_zero.mpr hb)
    (powers_ne _ (fun i => ne_zero_of_natDegree_gt (qpos D i)) _)
  refine ⟨⟨L, R, hl, hr, hn, ?_, ?_, ?_⟩, a, b, ha, hb, rfl, rfl⟩
  · exact (natDegree_C_mul_le a _).trans
      (powers_degree _ (sdeg D) _ (fun i => (digit_lt (x := x) P i).1))
  · exact (natDegree_C_mul_le b _).trans
      (powers_degree _ (qdeg D) _ (fun _ => Nat.sub_le _ _))
  · intro z
    change (C a * leftP D x).eval (point D z ^ s) =
      table D x u z * (C b * rightP D x).eval (point D z)
    rw [table, leftP, rightP, eval_mul, eval_mul, eval_C, eval_C, eval_prod, eval_prod,
      digits_pow D hx]
    have hprod :
        (∏ i, (sFactor D i ^ (hi p n x i + 1)).eval (point D z ^ s)) =
        (∏ i, (qFactor D i).eval (point D z) ^ (s * hi p n x i + lo p n x i)) *
        ∏ i, (qFactor D i ^ (s - lo p n x i)).eval (point D z) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [eval_pow, eval_pow, point, m06_sfactor_eval, ← pow_mul, ← pow_add]
      have hlo := (digit_lt (x := x) P i).2
      congr 1
      dsimp [s]
      rw [Nat.mul_succ, Nat.add_assoc, Nat.add_sub_of_le hlo.le]
    rw [hprod]
    dsimp [b, s]
    field_simp [Units.ne_zero u]

end FixedDLP.Prove2Me.M06
