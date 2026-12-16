import Solutions.M06b_Orientation
import Solutions.M06_Arithmetic

noncomputable section
namespace FixedDLP.Prove2Me.M06
open FixedPrimeDLP Polynomial

variable {p n : Nat} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I} {D : InterpolationInstance F}
  {L R : F.J[X]}

private theorem Fits.cancel (H : Fits D L R) {A B U V : F.J[X]}
    (hl : L = U * A) (hr : R = V * B)
    (he : ∀ z : Samples D, A.eval (point D z ^ auxiliaryS p n) = B.eval (point D z))
    (hn : ∀ z : Samples D, B.eval (point D z) ≠ 0) : Fits D U V := by
  have hlu : U ∣ L := ⟨_, hl⟩
  have hrv : V ∣ R := ⟨_, hr⟩
  refine ⟨ne_zero_of_dvd_ne_zero H.left_ne hlu, ne_zero_of_dvd_ne_zero H.right_ne hrv,
    (natDegree_le_of_dvd hlu H.left_ne).trans H.left_deg,
    (natDegree_le_of_dvd hrv H.right_ne).trans H.right_deg, ?_⟩
  intro z
  have h := H.eqn z
  rw [hl, hr, eval_mul, eval_mul, he] at h
  exact mul_right_cancel₀ (hn z) h

private theorem first_pass {m s δ : ℕ}
    (h : m % s ≤ 2*δ+10) (hl : 2*δ+11 ≤ m) : s ≤ m := by
  by_contra! hm
  rw [Nat.mod_eq_of_lt hm] at h
  omega

private theorem second_pass {K : Type} [Field K] {A U T : K[X]} {s δ : ℕ}
    (ht : 0 < T.natDegree) (hu : U ≠ 0) (he : A = U * T)
    (hs : 8*δ+40 ≤ s) (hfirst : s ≤ factorMultiplicity T A)
    (hm : factorMultiplicity T U % s ≤ 2*δ+10) :
    s+1 ≤ factorMultiplicity T A := by
  have h : factorMultiplicity T A = factorMultiplicity T U + 1 := by
    simpa only [he, pow_one] using mult_pow ht hu 1
  have hle := first_pass hm (by omega)
  omega

/-- Divide one conjugate at a time. A simple factor on the left matches
an s-th power on the right, and an s-th power on the left matches the
next simple factor on the right. -/
theorem Fits.upgrade (H : Fits D L R) (P : ParameterFacts p n)
    (hm : MultiplicityEstimate D)
    (hL : ∀ i, 2*multiplicityParameter n+11 ≤ factorMultiplicity (sFactor D i) L)
    (hR : ∀ i, 2*multiplicityParameter n+11 ≤ factorMultiplicity (qFactor D i) R) :
    ∀ i, auxiliaryS p n + 1 ≤ factorMultiplicity (sFactor D i) L ∧
      auxiliaryS p n + 1 ≤ factorMultiplicity (qFactor D i) R := by
  have hs := (m06_interpolation_scale_bounds p n P).1
  have hl (i) := first_pass (H.left_bound hm i) (hL i)
  have hr (i) := first_pass (H.right_bound hm i) (hR i)
  have dl (i) := (pow_dvd_pow _ (hl i)).trans (factorMultiplicity_dvd _ _)
  have dr (i) := (pow_dvd_pow _ (hr i)).trans (factorMultiplicity_dvd _ _)
  intro i
  constructor
  · obtain ⟨U, hu⟩ := (dvd_pow_self (sFactor D i) (auxiliaryS_pos P.prime).ne').trans (dl i)
    obtain ⟨V, hv⟩ := dr i
    rw [mul_comm] at hu hv
    have H' := H.cancel hu hv
      (fun z => by rw [eval_pow]; exact m06_sfactor_eval D z.val i)
      (fun z => by rw [eval_pow]; exact pow_ne_zero _ (qeval_ne D z i))
    exact second_pass (spos D i) H'.left_ne hu hs (hl i) (H'.left_bound hm i)
  · let j := (finRotate (extensionDegree n)).symm i
    obtain ⟨U, hu⟩ := dl j
    obtain ⟨V, hv⟩ := (dvd_pow_self (qFactor D i) (auxiliaryS_pos P.prime).ne').trans (dr i)
    rw [mul_comm] at hu hv
    have H' := H.cancel hu hv
      (fun z => by rw [eval_pow, rotate_eval, show finRotate _ j = i from
        Equiv.apply_symm_apply _ i])
      (fun z => qeval_ne D z i)
    exact second_pass (qpos D i) H'.right_ne hv hs (hr i) (H'.right_bound hm i)

end FixedDLP.Prove2Me.M06
