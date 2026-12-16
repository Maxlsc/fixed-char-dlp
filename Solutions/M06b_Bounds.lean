import Solutions.M06b_Rounds

noncomputable section
set_option maxHeartbeats 1000000

namespace FixedDLP.Prove2Me.M06
open FixedPrimeDLP Polynomial

variable {p n : Nat} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I} {D : InterpolationInstance F}
  {x : ℕ} {u : F.Jˣ}

private def WL (v : RoundPair D (table D x u)) : F.J[X] :=
  v.left * ∏ i, sFactor D i ^ (auxiliaryS p n - hi p n x i)

private def WR (v : RoundPair D (table D x u)) : F.J[X] :=
  C (u : F.J) * v.right * ∏ i, qFactor D i ^ (lo p n x i + 1)

private theorem wl_mult (v : RoundPair D (table D x u)) (i) :
    factorMultiplicity (sFactor D i) (WL v) =
    factorMultiplicity (sFactor D i) v.left + (auxiliaryS p n - hi p n x i) :=
  mult_prod _ (spos D) (scop D) v.left_nonzero _ i

private theorem wr_mult (v : RoundPair D (table D x u)) (i) :
    factorMultiplicity (qFactor D i) (WR v) =
    factorMultiplicity (qFactor D i) v.right + (lo p n x i + 1) := by
  rw [WR, mult_prod _ (qpos D) (qcop D)
    (mul_ne_zero (C_ne_zero.mpr (Units.ne_zero u)) v.right_nonzero),
    mult_const (qpos D i) v.right_nonzero (Units.ne_zero u)]

private theorem complement_eval (P : ParameterFacts p n) (hx : x < fiberGroupSize p n)
    (v : RoundPair D (table D x u)) (z : Samples D) :
    (WL v).eval (point D z ^ auxiliaryS p n) = (WR v).eval (point D z) := by
  let s := auxiliaryS p n
  let Q (i) := (qFactor D i).eval (point D z)
  have hprod : D.factor.eval (point D z) ^ x *
      (∏ i, (sFactor D i ^ (s - hi p n x i)).eval (point D z ^ s)) =
      ∏ i, (qFactor D i ^ (lo p n x i + 1)).eval (point D z) := by
    calc
      _ = ∏ i, Q i ^ lo p n x i * Q i ^ auxiliaryQ p n := by
        rw [digits_pow D hx, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [Q, s]
        rw [eval_pow, point, m06_sfactor_eval, ← pow_mul, ← pow_add, ← pow_add]
        have hhi := (digit_lt (x := x) P i).1
        congr 1
        rw [Nat.add_comm (_ * _) (lo p n x i), Nat.add_assoc, ← Nat.mul_add,
          Nat.add_sub_of_le hhi.le, auxiliaryQ, pow_two]
      _ = (∏ i, Q i ^ lo p n x i) * ∏ i, Q i := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, show (∏ i, Q i) ^ auxiliaryQ p n =
          ∏ i, Q i from prod_fixed D z]
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        rw [eval_pow, pow_succ]
  have hv : v.left.eval (point D z ^ s) = table D x u z * v.right.eval (point D z) :=
    v.equations z
  unfold WL WR
  rw [eval_mul, eval_mul, eval_mul, eval_C, eval_prod, eval_prod, hv, table, ← hprod]
  ring

private theorem complement_fits (P : ParameterFacts p n) (hx : x < fiberGroupSize p n)
    (v : RoundPair D (table D x u)) : Fits D (WL v) (WR v) := by
  have hsize : multiplicityParameter n * auxiliaryS p n =
      factorDegree n * extensionDegree n * auxiliaryS p n +
      factorDegree n * extensionDegree n * auxiliaryS p n := by
    unfold multiplicityParameter
    ring
  refine ⟨mul_ne_zero v.left_nonzero
      (powers_ne _ (fun i => ne_zero_of_natDegree_gt (spos D i)) _),
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (Units.ne_zero u)) v.right_nonzero)
      (powers_ne _ (fun i => ne_zero_of_natDegree_gt (qpos D i)) _),
    ?_, ?_, complement_eval P hx v⟩
  · rw [hsize, WL]
    exact natDegree_mul_le.trans (Nat.add_le_add v.left_degree
      (powers_degree _ (sdeg D) _ (fun _ => Nat.sub_le _ _)))
  · rw [hsize, WR]
    exact natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_C_mul_le _ _).trans v.right_degree)
      (powers_degree _ (qdeg D) _ (fun i => (digit_lt (x := x) P i).2)))

theorem first_centered (P : ParameterFacts p n) (hm : MultiplicityEstimate D)
    (hx : x < fiberGroupSize p n) (v : RoundPair D (table D x u)) :
    Central (auxiliaryS p n) (extensionDegree n) (multiplicityParameter n)
      ((x + centeredShift v) % fiberGroupSize p n) := by
  have H := complement_fits P hx v
  apply centered P hx v
  intro i
  have hl := H.left_bound hm i
  have hr := H.right_bound hm i
  rw [wl_mult, ← Nat.add_sub_assoc (digit_lt (x := x) P i).1.le] at hl
  rw [wr_mult, ← Nat.add_assoc] at hr
  exact ⟨hl, hr⟩

/-- The extra copy from the second pass is exactly what is needed to
remove the complementary exponents on both sides. -/
theorem second_powers (P : ParameterFacts p n) (hm : MultiplicityEstimate D)
    (hx : x < fiberGroupSize p n)
    (hc : Central (auxiliaryS p n) (extensionDegree n) (multiplicityParameter n) x)
    (v : RoundPair D (table D x u)) :
    leftP D x ∣ v.left ∧ rightP D x ∣ v.right := by
  have H := complement_fits P hx v
  have h := H.upgrade P hm
    (fun i => by rw [wl_mult]; exact (hc i).2.2.1.trans (Nat.le_add_left _ _))
    (fun i => by rw [wr_mult]; exact (hc i).2.2.2.trans (Nat.le_add_left _ _))
  constructor
  · apply powers_dvd _ (scop D)
    intro i
    have hl := (h i).1
    rw [wl_mult] at hl
    have := (digit_lt (x := x) P i).1
    omega
  · apply powers_dvd _ (qcop D)
    intro i
    have hr := (h i).2
    rw [wr_mult] at hr
    omega

end FixedDLP.Prove2Me.M06
