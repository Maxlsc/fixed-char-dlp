import Solutions.M06b_Bounds

noncomputable section
set_option maxHeartbeats 1000000

namespace FixedDLP.Prove2Me.M06
open FixedPrimeDLP Polynomial

private theorem normalized_eq {K : Type} [Field K] {L W A : K[X]} {a : K}
    (hl : L ≠ 0) (hn : L.coeff 0 = 1) (hw : W.coeff 0 = 1)
    (hd : A ∣ L) (he : W = C a * A) (hle : L.natDegree ≤ W.natDegree) :
    L = W := by
  obtain ⟨B, hb⟩ := hd
  have hne : A ≠ 0 ∧ B ≠ 0 := mul_ne_zero_iff.mp (hb ▸ hl)
  rw [he] at hle hw ⊢
  have hdeg := hle.trans (natDegree_C_mul_le _ _)
  rw [hb, natDegree_mul hne.1 hne.2] at hdeg
  have hb' : L = C (B.coeff 0) * A := by
    rw [hb, mul_comm, ← eq_C_of_natDegree_eq_zero (show B.natDegree = 0 by omega)]
  rw [hb', coeff_C_mul] at hn
  rw [coeff_C_mul] at hw
  have ha : A.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hw
    exact zero_ne_one hw
  rw [hb', mul_right_cancel₀ ha (hn.trans hw.symm)]

variable {p n : Nat} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I} {D : InterpolationInstance F}
  {x : ℕ} {u : F.Jˣ}

private theorem samples_large (D : InterpolationInstance F) (P : ParameterFacts p n) :
    factorDegree n * extensionDegree n * auxiliaryS p n < Fintype.card (Samples D) := by
  change _ < Fintype.card ↥(omega (auxiliaryQ p n) D.cubic)
  rw [Fintype.card_coe]
  have hs := (m06_interpolation_scale_bounds p n P).1
  have hp := D.sample_size
  rw [auxiliaryQ, pow_two] at hp ⊢
  have hmul := Nat.mul_le_mul_right (auxiliaryS p n) hs
  rw [multiplicityParameter, Nat.add_mul] at hmul
  have h : 8 * (2 * factorDegree n * extensionDegree n) * auxiliaryS p n =
      16 * (factorDegree n * extensionDegree n * auxiliaryS p n) := by ring
  rw [h] at hmul
  omega

/-- Sample evaluation is injective on the allowed right polynomials. -/
private theorem right_eq (P : ParameterFacts p n)
    (v w : RoundPair D (table D x u)) (hl : v.left = w.left) :
    v.right = w.right := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := point D)
  · exact (RingHom.injective _).comp Subtype.val_injective
  · intro z
    rw [eval_sub, sub_eq_zero]
    have hn : table D x u z ≠ 0 :=
      mul_ne_zero (Units.ne_zero u) (pow_ne_zero _ (D.eval_nonzero z.val z.property))
    apply mul_left_cancel₀ hn
    exact (v.equations z).symm.trans (by rw [hl]; exact w.equations z)
  · exact (natDegree_sub_le ..).trans_lt
      ((max_le v.right_degree w.right_degree).trans_lt (samples_large D P))

def Minimal {R : Samples D → F.J} (v : RoundPair D R) : Prop :=
  ∀ w : RoundPair D R, v.left.natDegree ≤ w.left.natDegree

theorem read_minimal (P : ParameterFacts p n) (hm : MultiplicityEstimate D)
    (hx : x < fiberGroupSize p n)
    (hc : Central (auxiliaryS p n) (extensionDegree n) (multiplicityParameter n) x)
    (v : RoundPair D (table D x u)) (hv : Minimal v) :
    readShiftedExponent v = x := by
  obtain ⟨w, a, b, ha, hb, hw, hw'⟩ := m06_true_pair D P hx u
  have hd := (second_powers P hm hx hc v).1
  have hl := normalized_eq v.left_nonzero v.normalization w.normalization hd hw (hv w)
  have hr := right_eq P v w hl
  refine Eq.trans ?_ (pack_digits hx)
  unfold readShiftedExponent
  apply Finset.sum_congr rfl
  intro i _
  have hleft : factorMultiplicity (sFactor D i) v.left = hi p n x i + 1 := by
    rw [hl, hw, leftP, mult_prod _ (spos D) (scop D) (C_ne_zero.mpr ha),
      mult_const_zero (spos D i) ha, zero_add]
  have hright : factorMultiplicity (qFactor D i) v.right = auxiliaryS p n - lo p n x i := by
    rw [hr, hw', rightP, mult_prod _ (qpos D) (qcop D) (C_ne_zero.mpr hb),
      mult_const_zero (qpos D i) hb, zero_add]
  rw [hleft, hright, Nat.add_sub_cancel, Nat.sub_sub_self (digit_lt (x := x) P i).2.le]

end FixedDLP.Prove2Me.M06
