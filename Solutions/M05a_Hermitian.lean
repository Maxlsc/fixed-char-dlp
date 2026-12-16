import Solutions.M05a_Frobenius
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]

variable [Algebra k K] [Fintype k] [Fintype K] [DecidableEq K]

theorem degree (H : HermitianPlane (k := k) (k2 := K)) (q : ℕ) :
    (H.polynomial q).natDegree ≤ q + 1 := by
  unfold HermitianPlane.polynomial
  compute_degree!

theorem splitting (H : HermitianPlane (k := k) (k2 := K))
    (hc : Fintype.card K = Fintype.card k ^ 2) :
    (H.polynomial (Fintype.card k)).Splits := by
  let q := Fintype.card k
  let i := algebraMap k K
  let φ := fr k K
  let P := H.polynomial q
  let L : K[X] := C (i H.e) * X + C (φ H.lambda)
  have hq : 1 < q := Fintype.one_lt_card
  have hx : (X ^ Fintype.card K - X : K[X]).Splits := by
    let p := ringChar K
    let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime K _⟩
    let : CharP K p := ringChar.charP K
    let : Algebra (ZMod p) K := ZMod.algebra _ _
    simpa using (FiniteField.splits_X_pow_card_sub_X p (K := K))
  have hh : (X ^ Fintype.card K - X : K[X]) ≠ 0 := by
    intro e
    have := congrArg natDegree (sub_eq_zero.mp e)
    rw [natDegree_X_pow,natDegree_X] at this
    exact (Fintype.one_lt_card (α := K)).ne this.symm
  by_cases hl : L = 0
  · have ha := congrArg (fun F : K[X] => F.coeff 1) hl
    have hb := congrArg (fun F : K[X] => F.coeff 0) hl
    simp [L] at ha
    simp only [L,coeff_add,coeff_C_mul_X,coeff_C_zero,coeff_zero] at hb
    have h0 : H.lambda = 0 := φ.injective (by simpa using hb)
    simp [HermitianPlane.polynomial,h0,show H.e = 0 from ha,zero_pow hq.ne_bot]
  have hl' : L.Splits := Splits.of_natDegree_le_one (by unfold L; compute_degree!)
  refine Splits.of_dvd ((hl'.pow q).mul hx) (mul_ne_zero (pow_ne_zero _ hl) hh) ?_
  have addq (x y : K[X]) : (x+y)^q = x^q+y^q := (FiniteField.frobeniusAlgHom k K[X]).map_add x y
  have cq (x : K) : (C x)^q = C (φ x) := (map_pow C x q).symm
  have hp : L^q * (X ^ Fintype.card K - X) = P^q - P := by
    change _ = (C (i H.e) * X^(q+1) + C H.lambda * X + C (φ H.lambda) * X^q + C (i H.f))^q -
      (C (i H.e) * X^(q+1) + C H.lambda * X + C (φ H.lambda) * X^q + C (i H.f))
    rw [show Fintype.card K = q*q by exact hc.trans (sq _),pow_mul,pow_succ]
    simp only [L,addq,mul_pow,cq,show φ (φ H.lambda) = H.lambda from fr2 hc _,
      show φ (i H.e) = i H.e from fr_base _, show φ (i H.f) = i H.f from fr_base _]
    ring
  rw [hp]
  exact dvd_sub (dvd_pow_self _ (by omega : q ≠ 0)) (dvd_refl _)

theorem split_sum (H : HermitianPlane (k := k) (k2 := K))
    (hc : Fintype.card K = Fintype.card k ^ 2) :
    ∑ z : Option K, H.rootWeight (Fintype.card k) z = Fintype.card k + 1 := by
  rw [Fintype.sum_option]
  simp only [HermitianPlane.rootWeight,← count_roots]
  rw [Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _),
    ← (splitting H hc).natDegree_eq_card_roots,Nat.sub_add_cancel (degree _ _)]

