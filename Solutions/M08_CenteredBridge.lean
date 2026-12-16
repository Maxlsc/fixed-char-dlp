import Solutions.M08c_Interface
import Solutions.M05_Presentation
import Solutions.M05_SecantGram

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP Polynomial Matrix WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators

noncomputable section

/-- Combine an `AlgebraicQuarticPresentation`, `TrueSolutionData`, and `SecantGramCertificate`
into a `CircleTable G` whose underlying `presentation` is definitionally `AP.bp.pres`. -/
def circleTableOfAlgebraic {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I}
    (AP : AlgebraicQuarticPresentation G)
    (TS : TrueSolutionData G AP.bp.pres)
    (Sec : SecantGramCertificate AP.bp.pres) : CircleTable G where
  presentation := AP.bp.pres
  secants := Sec
  solution := TS.solution
  pivot := TS.pivot
  unit_pivot := TS.unit_pivot
  rank_one := by
    intro v
    refine ⟨∑ z' : RawSamples G, TS.pivot z' * tableProjection v z', fun z => ?_⟩
    calc
      tableProjection v z
          = tableProjection v z * 1 := (mul_one _).symm
      _ = tableProjection v z * (∑ z' : RawSamples G, TS.pivot z' * tableProjection TS.solution z') := by
            rw [TS.unit_pivot]
      _ = ∑ z' : RawSamples G, TS.pivot z' * (tableProjection v z * tableProjection TS.solution z') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z' _ => ?_
            ring
      _ = ∑ z' : RawSamples G, TS.pivot z' * (tableProjection v z' * tableProjection TS.solution z) := by
            refine Finset.sum_congr rfl fun z' _ => ?_
            rw [Sec.proportional_solutions v TS.solution z z']
      _ = (∑ z' : RawSamples G, TS.pivot z' * tableProjection v z') * tableProjection TS.solution z := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z' _ => ?_
            ring
  coordinates := TS.coordinates
  kappa := TS.kappa
  character := TS.character
  character_surjective := TS.character_surjective
  character_power := TS.character_power
  table_logarithms := TS.table_logarithms
  power_identity := TS.power_identity

namespace CenteredBridge

private def det2 {K : Type} [Field K] (x y : Option K) : K :=
  p1Coordinates x 0 * p1Coordinates y 1 - p1Coordinates x 1 * p1Coordinates y 0

private lemma det2_eq_zero_iff {K : Type} [Field K] (x y : Option K) :
    det2 x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [det2, p1Coordinates, sub_eq_zero]

private def basisMat {K : Type} [Field K] (x y : Option K) : Matrix (Fin 2) (Fin 2) K :=
  !![p1Coordinates x 0, p1Coordinates y 0; p1Coordinates x 1, p1Coordinates y 1]

private lemma det_basisMat {K : Type} [Field K] (x y : Option K) :
    (basisMat x y).det = det2 x y := by
  simp [basisMat, det2, Matrix.det_fin_two]
  ring

private def planeMat {k K : Type} [Field k] [Field K] [Algebra k K]
    (q : Nat) (H : HermitianPlane (k := k) (k2 := K)) : Matrix (Fin 2) (Fin 2) K :=
  !![algebraMap k K H.e, H.lambda; H.lambda ^ q, algebraMap k K H.f]

private lemma evalSegre_eq_bilinear {k K : Type} [Field k] [Field K] [Algebra k K]
    (q : Nat) (H : HermitianPlane (k := k) (k2 := K)) (x y : Option K) :
    H.evalSegre q x y =
      ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x i * planeMat q H i j * p1Coordinates y j := by
  simp [HermitianPlane.evalSegre, planeMat, Fin.sum_univ_two]
  ring

private lemma planeMat_ne_zero {k K : Type} [Field k] [Field K] [Algebra k K]
    {q : Nat} {H : HermitianPlane (k := k) (k2 := K)} (hH : H.polynomial q ≠ 0) :
    planeMat q H ≠ 0 := by
  intro h0
  apply hH
  have he : algebraMap k K H.e = 0 := by simpa [planeMat] using congrFun (congrFun h0 0) 0
  have hl : H.lambda = 0 := by simpa [planeMat] using congrFun (congrFun h0 0) 1
  have hlq : H.lambda ^ q = 0 := by simpa [planeMat] using congrFun (congrFun h0 1) 0
  have hf : algebraMap k K H.f = 0 := by simpa [planeMat] using congrFun (congrFun h0 1) 1
  unfold HermitianPlane.polynomial
  rw [he, hlq, hl, hf]
  simp

private lemma cramer2 {K : Type} [Field K] {x1 x2 : Option K} (hne : x1 ≠ x2) (x3 : Option K) :
    let a1 := det2 x3 x2 / det2 x1 x2
    let a2 := det2 x1 x3 / det2 x1 x2
    (∀ i : Fin 2, p1Coordinates x3 i = a1 * p1Coordinates x1 i + a2 * p1Coordinates x2 i) ∧
      (a1 = 0 ↔ x3 = x2) ∧ (a2 = 0 ↔ x1 = x3) := by
  have hd : det2 x1 x2 ≠ 0 := mt (det2_eq_zero_iff x1 x2).mp hne
  refine ⟨fun i => ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hd
    rw [add_mul, mul_right_comm (det2 x3 x2 / det2 x1 x2), div_mul_cancel₀ _ hd,
      mul_right_comm (det2 x1 x3 / det2 x1 x2), div_mul_cancel₀ _ hd]
    fin_cases i <;> simp [det2] <;> ring
  · simp [div_eq_zero_iff, hd, det2_eq_zero_iff]
  · simp [div_eq_zero_iff, hd, det2_eq_zero_iff]

private lemma mat_prop_of_three_points_diag {K : Type} [Field K]
    {x1 x2 x3 y1 y2 y3 : Option K}
    (hx : x1 ≠ x2) (hy : y1 ≠ y2)
    (h31 : (x3, y3) ≠ (x1, y1)) (h32 : (x3, y3) ≠ (x2, y2))
    {M M0 : Matrix (Fin 2) (Fin 2) K} (hM : M ≠ 0) (hM0 : M0 ≠ 0)
    (h1 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x1 i * M i j * p1Coordinates y1 j = 0)
    (h2 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x2 i * M i j * p1Coordinates y2 j = 0)
    (h3 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x3 i * M i j * p1Coordinates y3 j = 0)
    (g1 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x1 i * M0 i j * p1Coordinates y1 j = 0)
    (g2 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x2 i * M0 i j * p1Coordinates y2 j = 0)
    (g3 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x3 i * M0 i j * p1Coordinates y3 j = 0) :
    ∃ α : K, α ≠ 0 ∧ M = α • M0 := by
  let P := basisMat x1 x2
  let Q := basisMat y1 y2
  have hP : IsUnit P.det := isUnit_iff_ne_zero.mpr (by
    rw [det_basisMat]; exact mt (det2_eq_zero_iff x1 x2).mp hx)
  have hQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by
    rw [det_basisMat]; exact mt (det2_eq_zero_iff y1 y2).mp hy)
  have hPt : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
  let N := Pᵀ * M * Q
  let N0 := Pᵀ * M0 * Q
  have hrecover (A : Matrix (Fin 2) (Fin 2) K) : (Pᵀ)⁻¹ * (Pᵀ * A * Q) * Q⁻¹ = A := by
    calc
      (Pᵀ)⁻¹ * (Pᵀ * A * Q) * Q⁻¹ = ((Pᵀ)⁻¹ * Pᵀ) * A * (Q * Q⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = A := by
        rw [Matrix.nonsing_inv_mul _ hPt, Matrix.one_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
  have hN_ne : N ≠ 0 := fun e => hM (by
    have h0 : (Pᵀ)⁻¹ * N * Q⁻¹ = 0 := by rw [e, Matrix.mul_zero, Matrix.zero_mul]
    exact (hrecover M).symm.trans h0)
  have hN0_ne : N0 ≠ 0 := fun e => hM0 (by
    have h0 : (Pᵀ)⁻¹ * N0 * Q⁻¹ = 0 := by rw [e, Matrix.mul_zero, Matrix.zero_mul]
    exact (hrecover M0).symm.trans h0)
  have hN00 : N 0 0 = 0 := by
    simp [Fin.sum_univ_two] at h1
    simp [N, P, Q, basisMat, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination h1
  have hN11 : N 1 1 = 0 := by
    simp [Fin.sum_univ_two] at h2
    simp [N, P, Q, basisMat, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination h2
  have gN00 : N0 0 0 = 0 := by
    simp [Fin.sum_univ_two] at g1
    simp [N0, P, Q, basisMat, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination g1
  have gN11 : N0 1 1 = 0 := by
    simp [Fin.sum_univ_two] at g2
    simp [N0, P, Q, basisMat, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination g2
  obtain ⟨ha, ha1, ha2⟩ := cramer2 hx x3
  obtain ⟨hb, hb1, hb2⟩ := cramer2 hy y3
  let a1 := det2 x3 x2 / det2 x1 x2
  let a2 := det2 x1 x3 / det2 x1 x2
  let b1 := det2 y3 y2 / det2 y1 y2
  let b2 := det2 y1 y3 / det2 y1 y2
  have rel (A : Matrix (Fin 2) (Fin 2) K)
      (z1 : (Pᵀ * A * Q) 0 0 = 0) (z2 : (Pᵀ * A * Q) 1 1 = 0)
      (z3 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x3 i * A i j * p1Coordinates y3 j = 0) :
      a1 * b2 * (Pᵀ * A * Q) 0 1 + a2 * b1 * (Pᵀ * A * Q) 1 0 = 0 := by
    have hsub : ∑ i : Fin 2, ∑ j : Fin 2,
        (a1 * p1Coordinates x1 i + a2 * p1Coordinates x2 i) * A i j *
          (b1 * p1Coordinates y1 j + b2 * p1Coordinates y2 j) = 0 := by
      simpa only [ha, hb] using z3
    have hexp :
        (∑ i : Fin 2, ∑ j : Fin 2,
          (a1 * p1Coordinates x1 i + a2 * p1Coordinates x2 i) * A i j *
            (b1 * p1Coordinates y1 j + b2 * p1Coordinates y2 j)) =
        a1 * b1 * (Pᵀ * A * Q) 0 0 + a1 * b2 * (Pᵀ * A * Q) 0 1 +
          a2 * b1 * (Pᵀ * A * Q) 1 0 + a2 * b2 * (Pᵀ * A * Q) 1 1 := by
      simp [P, Q, basisMat, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hexp, z1, z2] at hsub
    linear_combination hsub
  have rN : a1 * b2 * N 0 1 + a2 * b1 * N 1 0 = 0 := rel M hN00 hN11 h3
  have rN0 : a1 * b2 * N0 0 1 + a2 * b1 * N0 1 0 = 0 := rel M0 gN00 gN11 g3
  have hcoeff : ¬ (a1 * b2 = 0 ∧ a2 * b1 = 0) := by
    rintro ⟨h12, h21⟩
    rcases mul_eq_zero.mp h12 with ha10 | hb20
    · have hx32 : x3 = x2 := ha1.mp ha10
      have ha2_ne : a2 ≠ 0 := fun e => hx ((ha2.mp e).trans hx32)
      have hb10 : b1 = 0 := (mul_eq_zero.mp h21).resolve_left ha2_ne
      exact h32 (Prod.ext hx32 (hb1.mp hb10))
    · have hy13 : y1 = y3 := hb2.mp hb20
      have hb1_ne : b1 ≠ 0 := fun e => hy (hy13.trans (hb1.mp e))
      have ha20 : a2 = 0 := (mul_eq_zero.mp h21).resolve_right hb1_ne
      exact h31 (Prod.ext (ha2.mp ha20).symm hy13.symm)
  have hN0_off : N0 0 1 ≠ 0 ∨ N0 1 0 ≠ 0 := by
    by_contra! hh
    apply hN0_ne
    ext i j; fin_cases i <;> fin_cases j <;> simp [gN00, gN11, hh.1, hh.2]
  have hpropN : ∃ α : K, α ≠ 0 ∧ N = α • N0 := by
    rcases hN0_off with h01 | h10
    · refine ⟨N 0 1 / N0 0 1, ?_, ?_⟩
      · intro hz
        have hN01 : N 0 1 = 0 := (div_eq_zero_iff.mp hz).resolve_right h01
        have ha2b1_ne : a2 * b1 ≠ 0 := by
          intro e
          have ha1b2 : a1 * b2 = 0 := by
            have : a1 * b2 * N0 0 1 = 0 := by linear_combination rN0 - e * N0 1 0
            exact (mul_eq_zero.mp this).resolve_right h01
          exact hcoeff ⟨ha1b2, e⟩
        have hN10 : N 1 0 = 0 := by
          have : a2 * b1 * N 1 0 = 0 := by rw [hN01, mul_zero, zero_add] at rN; exact rN
          exact (mul_eq_zero.mp this).resolve_left ha2b1_ne
        apply hN_ne
        ext i j; fin_cases i <;> fin_cases j <;> simp [hN00, hN11, hN01, hN10]
      · have h10_eq : N 1 0 = (N 0 1 / N0 0 1) * N0 1 0 := by
          by_cases hab : a2 * b1 = 0
          · have ha1b2_ne : a1 * b2 ≠ 0 := fun e => hcoeff ⟨e, hab⟩
            have : N0 0 1 = 0 := by
              have htmp : a1 * b2 * N0 0 1 = 0 := by rw [hab, zero_mul, add_zero] at rN0; exact rN0
              exact (mul_eq_zero.mp htmp).resolve_left ha1b2_ne
            exact (h01 this).elim
          · apply mul_left_cancel₀ hab
            field_simp [h01]
            linear_combination N0 0 1 * rN - N 0 1 * rN0
        ext i j; fin_cases i <;> fin_cases j
        · simp [hN00, gN00]
        · simp [div_mul_cancel₀ _ h01]
        · simpa using h10_eq
        · simp [hN11, gN11]
    · refine ⟨N 1 0 / N0 1 0, ?_, ?_⟩
      · intro hz
        have hN10 : N 1 0 = 0 := (div_eq_zero_iff.mp hz).resolve_right h10
        have ha1b2_ne : a1 * b2 ≠ 0 := by
          intro e
          have ha2b1 : a2 * b1 = 0 := by
            have : a2 * b1 * N0 1 0 = 0 := by rw [e, zero_mul, zero_add] at rN0; exact rN0
            exact (mul_eq_zero.mp this).resolve_right h10
          exact hcoeff ⟨e, ha2b1⟩
        have hN01 : N 0 1 = 0 := by
          have : a1 * b2 * N 0 1 = 0 := by rw [hN10, mul_zero, add_zero] at rN; exact rN
          exact (mul_eq_zero.mp this).resolve_left ha1b2_ne
        apply hN_ne
        ext i j; fin_cases i <;> fin_cases j <;> simp [hN00, hN11, hN01, hN10]
      · have h01_eq : N 0 1 = (N 1 0 / N0 1 0) * N0 0 1 := by
          by_cases hab : a1 * b2 = 0
          · have ha2b1_ne : a2 * b1 ≠ 0 := fun e => hcoeff ⟨hab, e⟩
            have : N0 1 0 = 0 := by
              have htmp : a2 * b1 * N0 1 0 = 0 := by rw [hab, zero_mul, zero_add] at rN0; exact rN0
              exact (mul_eq_zero.mp htmp).resolve_left ha2b1_ne
            exact (h10 this).elim
          · apply mul_left_cancel₀ hab
            field_simp [h10]
            linear_combination N0 1 0 * rN - N 1 0 * rN0
        ext i j; fin_cases i <;> fin_cases j
        · simp [hN00, gN00]
        · simpa using h01_eq
        · simp [div_mul_cancel₀ _ h10]
        · simp [hN11, gN11]
  obtain ⟨α, hα, hN_eq⟩ := hpropN
  refine ⟨α, hα, ?_⟩
  calc
    M = (Pᵀ)⁻¹ * N * Q⁻¹ := (hrecover M).symm
    _ = (Pᵀ)⁻¹ * (α • N0) * Q⁻¹ := by rw [hN_eq]
    _ = α • ((Pᵀ)⁻¹ * N0 * Q⁻¹) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = α • M0 := by rw [hrecover M0]

private lemma mat_prop_of_three_points {K : Type} [Field K]
    {x1 x2 x3 y1 y2 y3 : Option K}
    (h12 : (x1, y1) ≠ (x2, y2)) (h13 : (x1, y1) ≠ (x3, y3)) (h23 : (x2, y2) ≠ (x3, y3))
    (hx_not3 : ¬ (x1 = x2 ∧ x1 = x3)) (hy_not3 : ¬ (y1 = y2 ∧ y1 = y3))
    {M M0 : Matrix (Fin 2) (Fin 2) K} (hM : M ≠ 0) (hM0 : M0 ≠ 0)
    (h1 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x1 i * M i j * p1Coordinates y1 j = 0)
    (h2 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x2 i * M i j * p1Coordinates y2 j = 0)
    (h3 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x3 i * M i j * p1Coordinates y3 j = 0)
    (g1 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x1 i * M0 i j * p1Coordinates y1 j = 0)
    (g2 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x2 i * M0 i j * p1Coordinates y2 j = 0)
    (g3 : ∑ i : Fin 2, ∑ j : Fin 2, p1Coordinates x3 i * M0 i j * p1Coordinates y3 j = 0) :
    ∃ α : K, α ≠ 0 ∧ M = α • M0 := by
  by_cases hx12 : x1 ≠ x2
  · by_cases hy12 : y1 ≠ y2
    · exact mat_prop_of_three_points_diag hx12 hy12 h13.symm h23.symm hM hM0 h1 h2 h3 g1 g2 g3
    · push Not at hy12
      have hy13 : y1 ≠ y3 := fun e => hy_not3 ⟨hy12, e⟩
      by_cases hx13 : x1 ≠ x3
      · exact mat_prop_of_three_points_diag hx13 hy13 h12.symm h23 hM hM0 h1 h3 h2 g1 g3 g2
      · push Not at hx13
        have hx23 : x2 ≠ x3 := fun e => hx12 (hx13.trans e.symm)
        have hy23 : y2 ≠ y3 := hy12 ▸ hy13
        exact mat_prop_of_three_points_diag hx23 hy23 h12 h13 hM hM0 h2 h3 h1 g2 g3 g1
  · push Not at hx12
    have hx13 : x1 ≠ x3 := fun e => hx_not3 ⟨hx12, e⟩
    by_cases hy13 : y1 ≠ y3
    · exact mat_prop_of_three_points_diag hx13 hy13 h12.symm h23 hM hM0 h1 h3 h2 g1 g3 g2
    · push Not at hy13
      have hy12 : y1 ≠ y2 := fun e => hy_not3 ⟨e, hy13⟩
      have hx23 : x2 ≠ x3 := hx12 ▸ hx13
      have hy23 : y2 ≠ y3 := fun e => hy12 (hy13.trans e.symm)
      exact mat_prop_of_three_points_diag hx23 hy23 h12 h13 hM hM0 h2 h3 h1 g2 g3 g1

private lemma multiset_pair_unpack {α : Type} {s : Multiset α}
    (hc : s.card = 2) (hn : s.Nodup) :
    ∃ a b : α, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
  exact ⟨a, b, by simpa using hn, rfl⟩

private lemma section_three_distinct {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I}
    (Q : QuarticCirclePresentation G) (r : T0Nonzero G) (D E : Option G.fiber.k) :
    ∃ P1 P2 P3 : Gamma Q,
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 ∧
      P1 ∈ (Q.divisors D).map (· - Q.twisted r.val) + (Q.divisors E).map (· + Q.twisted r.val) ∧
      P2 ∈ (Q.divisors D).map (· - Q.twisted r.val) + (Q.divisors E).map (· + Q.twisted r.val) ∧
      P3 ∈ (Q.divisors D).map (· - Q.twisted r.val) + (Q.divisors E).map (· + Q.twisted r.val) := by
  obtain ⟨u1, u2, hu_ne, hu_eq⟩ := multiset_pair_unpack (Q.divisor_degree D) (Q.divisor_distinct D)
  obtain ⟨v1, v2, hv_ne, hv_eq⟩ := multiset_pair_unpack (Q.divisor_degree E) (Q.divisor_distinct E)
  have hu_sum : u1 + u2 = Q.twisted G.core.b := by simpa [hu_eq] using Q.divisor_sum D
  have hv_sum : v1 + v2 = Q.twisted G.core.b := by simpa [hv_eq] using Q.divisor_sum E
  let a1 := u1 - Q.twisted r.val
  let a2 := u2 - Q.twisted r.val
  let b1 := v1 + Q.twisted r.val
  let b2 := v2 + Q.twisted r.val
  have ha_ne : a1 ≠ a2 := fun e => hu_ne (sub_left_inj.mp e)
  have hb_ne : b1 ≠ b2 := fun e => hv_ne (add_right_cancel e)
  have h4r : 4 • Q.twisted r.val ≠ 0 := by
    rw [← map_nsmul, map_ne_zero_iff _ Q.twisted_injective, show 4 = 2 * 2 from rfl, mul_smul]
    exact M05a.double_ne G ((twoImage _).nsmul_mem r.property.1 _)
      (M05a.double_ne G r.property.1 r.property.2)
  have hsum_ne : a1 + a2 ≠ b1 + b2 := by
    intro hsum
    apply h4r
    have hdiff : (u1 + u2) - (v1 + v2) = 4 • Q.twisted r.val := by
      have h1 : (u1 - Q.twisted r.val) + (u2 - Q.twisted r.val) =
          (v1 + Q.twisted r.val) + (v2 + Q.twisted r.val) := hsum
      have h4eq : (4 : Nat) • Q.twisted r.val =
          Q.twisted r.val + Q.twisted r.val + Q.twisted r.val + Q.twisted r.val := by
        rw [show (4 : Nat) = 2 + 2 from rfl, add_nsmul, two_nsmul]; abel
      rw [h4eq]
      refine sub_eq_iff_eq_add.mpr ?_
      calc
        u1 + u2 = (u1 - Q.twisted r.val) + (u2 - Q.twisted r.val) +
            Q.twisted r.val + Q.twisted r.val := by abel
        _ = (v1 + Q.twisted r.val) + (v2 + Q.twisted r.val) +
            Q.twisted r.val + Q.twisted r.val := by rw [h1]
        _ = (Q.twisted r.val + Q.twisted r.val + Q.twisted r.val + Q.twisted r.val) +
            (v1 + v2) := by abel
    rw [hu_sum, hv_sum, sub_self] at hdiff
    exact hdiff.symm
  let C' := (Q.divisors D).map (· - Q.twisted r.val) + (Q.divisors E).map (· + Q.twisted r.val)
  have ha1_mem : a1 ∈ C' := by simp [C', hu_eq, a1]
  have ha2_mem : a2 ∈ C' := by simp [C', hu_eq, a2]
  have hb1_mem : b1 ∈ C' := by simp [C', hv_eq, b1]
  have hb2_mem : b2 ∈ C' := by simp [C', hv_eq, b2]
  by_cases hb1 : b1 ≠ a1 ∧ b1 ≠ a2
  · exact ⟨a1, a2, b1, ha_ne, hb1.1.symm, hb1.2.symm, ha1_mem, ha2_mem, hb1_mem⟩
  · have hb2 : b2 ≠ a1 ∧ b2 ≠ a2 := by
      rw [not_and_or, not_ne_iff, not_ne_iff] at hb1
      rcases hb1 with hb1_eq | hb1_eq
      · refine ⟨fun h => hb_ne (hb1_eq.trans h.symm), fun h2 => hsum_ne ?_⟩
        rw [hb1_eq, h2]
      · refine ⟨fun h1 => hsum_ne ?_, fun h => hb_ne (hb1_eq.trans h.symm)⟩
        rw [hb1_eq, h1, add_comm a2 a1]
    exact ⟨a1, a2, b2, ha_ne, hb2.1.symm, hb2.2.symm, ha1_mem, ha2_mem, hb2_mem⟩

private lemma no_three_in_fiber {A B : Type} [AddCommGroup A] {f : A → B} {S : A}
    (hf : ∀ u v, f u = f v ↔ v = u ∨ v = S - u)
    {P1 P2 P3 : A} (h12 : P1 ≠ P2) (h13 : P1 ≠ P3) (h23 : P2 ≠ P3) :
    ¬ (f P1 = f P2 ∧ f P1 = f P3) := by
  rintro ⟨e12, e13⟩
  have h2 := ((hf P1 P2).mp e12).resolve_left h12.symm
  have h3 := ((hf P1 P3).mp e13).resolve_left h13.symm
  exact h23 (h2.trans h3.symm)

theorem plane_rootWeight_eq {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I}
    (Q : QuarticCirclePresentation G) (r : T0Nonzero G) (D E : Option G.fiber.k)
    (H : HermitianPlane (k := G.fiber.k) (k2 := Q.k2))
    (hH_ne : H.polynomial (auxiliaryQ p n) ≠ 0)
    (hH_van : ∀ U : Gamma Q,
      U ∈ (Q.divisors D).map (· - Q.twisted r.val) + (Q.divisors E).map (· + Q.twisted r.val) →
      H.evalSegre (auxiliaryQ p n) (Q.plus U) (Q.minus U) = 0)
    (z : Option Q.k2) :
    H.rootWeight (auxiliaryQ p n) z =
      (Q.planes r D E).rootWeight (auxiliaryQ p n) z := by
  let q := auxiliaryQ p n
  let H0 := Q.planes r D E
  have hH0_ne : H0.polynomial q ≠ 0 := Q.plane_nonzero r D E
  obtain ⟨P1, P2, P3, h12, h13, h23, m1, m2, m3⟩ := section_three_distinct Q r D E
  have pair_ne {U V : Gamma Q} (h : U ≠ V) : (Q.plus U, Q.minus U) ≠ (Q.plus V, Q.minus V) :=
    fun e => h (Q.quartic_embedding e)
  have hx_not3 := no_three_in_fiber Q.plus_fibers h12 h13 h23
  have hy_not3 := no_three_in_fiber Q.minus_fibers h12 h13 h23
  have hvan0 (U : Gamma Q) (hm : U ∈ (Q.divisors D).map (· - Q.twisted r.val) +
      (Q.divisors E).map (· + Q.twisted r.val)) :
      ∑ i : Fin 2, ∑ j : Fin 2,
        p1Coordinates (Q.plus U) i * planeMat q H0 i j * p1Coordinates (Q.minus U) j = 0 := by
    rw [← evalSegre_eq_bilinear]
    exact (Q.plane_section r D E U).mpr hm
  have hvan (U : Gamma Q) (hm : U ∈ (Q.divisors D).map (· - Q.twisted r.val) +
      (Q.divisors E).map (· + Q.twisted r.val)) :
      ∑ i : Fin 2, ∑ j : Fin 2,
        p1Coordinates (Q.plus U) i * planeMat q H i j * p1Coordinates (Q.minus U) j = 0 := by
    rw [← evalSegre_eq_bilinear]
    exact hH_van U hm
  obtain ⟨α, hα, hM⟩ := mat_prop_of_three_points
    (pair_ne h12) (pair_ne h13) (pair_ne h23) hx_not3 hy_not3
    (planeMat_ne_zero hH_ne) (planeMat_ne_zero hH0_ne)
    (hvan P1 m1) (hvan P2 m2) (hvan P3 m3)
    (hvan0 P1 m1) (hvan0 P2 m2) (hvan0 P3 m3)
  have he : algebraMap G.fiber.k Q.k2 H.e = α * algebraMap G.fiber.k Q.k2 H0.e := by
    simpa [planeMat] using congrFun (congrFun hM 0) 0
  have hl : H.lambda = α * H0.lambda := by
    simpa [planeMat] using congrFun (congrFun hM 0) 1
  have hlq : H.lambda ^ q = α * H0.lambda ^ q := by
    simpa [planeMat] using congrFun (congrFun hM 1) 0
  have hf : algebraMap G.fiber.k Q.k2 H.f = α * algebraMap G.fiber.k Q.k2 H0.f := by
    simpa [planeMat] using congrFun (congrFun hM 1) 1
  have hpoly : H.polynomial q = Polynomial.C α * H0.polynomial q := by
    unfold HermitianPlane.polynomial
    rw [he, hlq, hl, hf]
    simp only [map_mul]
    ring
  dsimp only [q, H0] at hpoly hH0_ne
  cases z with
  | none =>
    simp [HermitianPlane.rootWeight, hpoly, Polynomial.natDegree_C_mul hα]
  | some w =>
    simp only [HermitianPlane.rootWeight, hpoly]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hα) hH0_ne)]
    have hc0 : (Polynomial.C α).rootMultiplicity w = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, hα])
    rw [hc0, zero_add]

end CenteredBridge

/-- Full proof of `CenteredCircleTableExists G` from M05a + M05c and any polymorphic M05b
true-solution supplier on `AlgebraicQuarticPresentation G`. -/
theorem sol_centered_circle_table_exists (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (U_lift : PrecisionLift p n) (G : CurvePackage I)
    (hTS : ∀ AP : AlgebraicQuarticPresentation G, Nonempty (TrueSolutionData G AP.bp.pres)) :
    CenteredCircleTableExists G := by
  intro k2 _ _ _ _ sqrtEta hsq hout hdeg hcard
    sigma rational twisted hsx hsy hrx hry htx hty
    center cb hcenter hcb hcb_ne
  let X : M05a.Extension G.fiber.k G.core.eta := {
    L := k2
    u := sqrtEta
    square := hsq
    outside := hout
    degree := hdeg
    size := by rw [G.fiber.card_k]; exact hcard
  }
  obtain ⟨D0⟩ := M05a.descent G.core.E1 G.core.eta_nonzero X.square X.outside X.size
  have hσ_eq : sigma = D0.σ := by
    ext U
    apply M05a.extPoint
    · rw [hsx, D0.sx]; cases pointX U <;> simp [M05a.fr, G.fiber.card_k]
    · rw [hsy, D0.sy]; cases pointY U <;> simp [M05a.fr, G.fiber.card_k]
  have hR_eq : rational = D0.R := by
    ext V
    exact M05a.extPoint ((hrx V).trans (D0.rx V).symm) ((hry V).trans (D0.ry V).symm)
  have hT_eq : twisted = D0.T := by
    ext W
    exact M05a.extPoint ((htx W).trans (D0.tx W).symm) ((hty W).trans (D0.ty W).symm)
  have hcenter' : center + D0.σ center = D0.T G.core.b := by rwa [← hσ_eq, ← hT_eq]
  have hcb' : center - D0.σ center = D0.R cb := by rwa [← hσ_eq, ← hR_eq]
  let AP := buildAlgebraicPresentationAt p hp hp3 hn I P hL G X D0 center cb hcenter' hcb' hcb_ne
  obtain ⟨TS⟩ := hTS AP
  obtain ⟨Sec⟩ := sol_m05c_secant_gram p hp hp3 hn I P hL U_lift G AP.bp
  let T : CircleTable G := circleTableOfAlgebraic AP TS Sec
  let e : k2 ≃ₐ[G.fiber.k] T.presentation.k2 := AlgEquiv.refl
  let ePt : (G.core.E1.map (algebraMap G.fiber.k k2)).Point ≃+
      (G.core.E1.map (algebraMap G.fiber.k T.presentation.k2)).Point := AddEquiv.refl _
  have hplus_at (W : (G.core.E1.map (algebraMap G.fiber.k k2)).Point) :
      T.presentation.plus (ePt W) =
        chordPencil (G.core.E1.map (algebraMap G.fiber.k k2))
          (rational (G.core.Rstar - cb)) (W - center) := by
    have hp_eq : AP.bp.pres.plus W =
        chordPencil (G.core.E1.map (algebraMap G.fiber.k k2))
          (D0.R (G.core.Rstar - cb)) (W - center) := AP.plus_eq W
    change AP.bp.pres.plus W = _
    rw [hp_eq, hR_eq]
  refine ⟨T, e, ePt, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U; change pointX U = (pointX U).map e; cases pointX U <;> rfl
  · intro U; change pointY U = (pointY U).map e; cases pointY U <;> rfl
  · intro U; change sigma U = D0.σ U; rw [hσ_eq]
  · intro V; change rational V = D0.R V; rw [hR_eq]
  · intro W; change twisted W = D0.T W; rw [hT_eq]
  · intro U
    have h2 : (chordPencil (G.core.E1.map (algebraMap G.fiber.k k2))
        (rational (G.core.Rstar - cb)) (U - center)).map e =
        chordPencil (G.core.E1.map (algebraMap G.fiber.k k2))
          (rational (G.core.Rstar - cb)) (U - center) := by
      cases chordPencil (G.core.E1.map (algebraMap G.fiber.k k2))
        (rational (G.core.Rstar - cb)) (U - center) <;> rfl
    exact (hplus_at U).trans h2.symm
  · intro r D E H hH_ne hH_van z
    have hz_eq : z.map e = z := by cases z <;> rfl
    have hw := CenteredBridge.plane_rootWeight_eq T.presentation r D E H hH_ne ?_ z
    · exact hw.trans (by rw [hz_eq])
    · change ∀ W : (G.core.E1.map (algebraMap G.fiber.k k2)).Point,
        ePt W ∈ (T.presentation.divisors D).map (· - T.presentation.twisted r.val) +
          (T.presentation.divisors E).map (· + T.presentation.twisted r.val) →
        H.evalSegre (auxiliaryQ p n) (T.presentation.plus (ePt W)) (T.presentation.minus (ePt W)) = 0
      intro W hm
      have hm_w : T.presentation.minus (ePt W) =
          chordPencil (G.core.E1.map (algebraMap G.fiber.k k2))
            (rational (G.core.Rstar - cb)) (W - center + rational G.core.Rstar) := by
        have ht : T.presentation.minus (ePt W) =
            T.presentation.plus (ePt (W + rational G.core.Rstar)) := by
          have heq : ePt (W + rational G.core.Rstar) =
              ePt W + T.presentation.rational G.core.Rstar := by
            rw [map_add]
            congr 1
            change rational G.core.Rstar = D0.R G.core.Rstar
            rw [hR_eq]
          rw [heq]
          exact T.presentation.minus_translation (ePt W)
        rw [ht, hplus_at (W + rational G.core.Rstar),
          show W + rational G.core.Rstar - center = W - center + rational G.core.Rstar by abel]
      rw [hplus_at W, hm_w]
      exact hH_van W hm

end

end FixedDLP.Prove2Me
