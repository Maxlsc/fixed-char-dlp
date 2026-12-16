import Solutions.M06b_Multiplicity
import Mathlib.Algebra.Polynomial.BigOperators

noncomputable section
namespace FixedDLP.Prove2Me.M06

open FixedPrimeDLP Polynomial

section Products

variable {K : Type} [Field K] {d r s : ℕ} {T A B : K[X]}

theorem mult_map (φ : K →+* K) (hm : T.Monic) (ht : 0 < T.natDegree)
    (ha : A ≠ 0) :
    factorMultiplicity (T.map φ) (A.map φ) = factorMultiplicity T A := by
  have hf := RingHom.injective φ
  apply le_antisymm
  · apply le_factorMultiplicity_of_pow_dvd ht ha
    apply (map_dvd_map φ hf (hm.pow _)).mp
    rw [Polynomial.map_pow]
    exact factorMultiplicity_dvd _ _
  · apply le_factorMultiplicity_of_pow_dvd (by rwa [natDegree_map])
      ((Polynomial.map_ne_zero_iff (p := A) hf).mpr ha)
    rw [← Polynomial.map_pow]
    exact Polynomial.map_dvd φ (factorMultiplicity_dvd _ _)

theorem mult_coprime (ht : 0 < T.natDegree) (ha : A ≠ 0) (hb : B ≠ 0)
    (hc : IsCoprime T B) : factorMultiplicity T (A * B) = factorMultiplicity T A := by
  apply le_antisymm
  · exact le_factorMultiplicity_of_pow_dvd ht ha
      (hc.pow_left.dvd_of_dvd_mul_right (factorMultiplicity_dvd _ _))
  · exact le_factorMultiplicity_of_pow_dvd ht (mul_ne_zero ha hb)
      (dvd_mul_of_dvd_left (factorMultiplicity_dvd _ _) _)

theorem mult_const (ht : 0 < T.natDegree) (ha : A ≠ 0) {c : K} (hc : c ≠ 0) :
    factorMultiplicity T (C c * A) = factorMultiplicity T A := by
  rw [mul_comm]
  apply mult_coprime ht ha (C_ne_zero.mpr hc)
  exact ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hc, map_one]⟩

theorem mult_const_zero (ht : 0 < T.natDegree) {c : K} (hc : c ≠ 0) :
    factorMultiplicity T (C c) = 0 := by
  have hl := natDegree_le_of_dvd (factorMultiplicity_dvd T (C c)) (C_ne_zero.mpr hc)
  rw [natDegree_pow, natDegree_C] at hl
  exact Nat.eq_zero_of_le_zero ((Nat.le_mul_of_pos_right _ ht).trans hl)

theorem mult_pow (ht : 0 < T.natDegree) (ha : A ≠ 0) (e : ℕ) :
    factorMultiplicity T (A * T^e) = factorMultiplicity T A + e := by
  have hn : T ≠ 0 := ne_zero_of_natDegree_gt ht
  apply le_antisymm
  · by_contra! he
    have hd := (pow_dvd_pow T
      (show factorMultiplicity T A + 1 + e ≤ factorMultiplicity T (A * T^e) by omega)).trans
      (factorMultiplicity_dvd _ _)
    rw [pow_add, mul_dvd_mul_iff_right (pow_ne_zero _ hn)] at hd
    have := le_factorMultiplicity_of_pow_dvd ht ha hd
    omega
  · apply le_factorMultiplicity_of_pow_dvd ht (mul_ne_zero ha (pow_ne_zero _ hn))
    rw [pow_add]
    exact mul_dvd_mul_right (factorMultiplicity_dvd _ _) _

variable (U : Fin d → K[X])

theorem powers_ne (hn : ∀ i, U i ≠ 0) (e : Fin d → ℕ) :
    (∏ i, U i ^ e i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn i)

theorem powers_degree (hd : ∀ i, (U i).natDegree = r)
    (e : Fin d → ℕ) (he : ∀ i, e i ≤ s) :
    (∏ i, U i ^ e i).natDegree ≤ r * d * s := by
  refine (natDegree_prod_le ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, s * r := by
      apply Finset.sum_le_sum
      intro i _
      rw [natDegree_pow, hd]
      exact Nat.mul_le_mul_right _ (he i)
    _ = r * d * s := by simp; ring

/-- The other factors can be discarded even when the distinguished
factor is a reducible quadratic. -/
theorem mult_prod (hd : ∀ i, 0 < (U i).natDegree)
    (hc : ∀ i j, i ≠ j → IsCoprime (U i) (U j)) (ha : A ≠ 0)
    (e : Fin d → ℕ) (i : Fin d) :
    factorMultiplicity (U i) (A * ∏ j, U j ^ e j) =
      factorMultiplicity (U i) A + e i := by
  rw [← Finset.mul_prod_erase _ (fun j => U j ^ e j) (Finset.mem_univ i), ← mul_assoc]
  have hn (j) : U j ≠ 0 := ne_zero_of_natDegree_gt (hd j)
  rw [mult_coprime (hd i) (mul_ne_zero ha (pow_ne_zero _ (hn i)))
    (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hn j))
    (IsCoprime.prod_right fun j hj =>
      (hc i j (Finset.mem_erase.mp hj).1.symm).pow_right)]
  exact mult_pow (hd i) ha _

theorem powers_dvd (hc : ∀ i j, i ≠ j → IsCoprime (U i) (U j))
    (e : Fin d → ℕ) (hle : ∀ i, e i ≤ factorMultiplicity (U i) A) :
    ∏ i, U i ^ e i ∣ A := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (hc i j hij).pow
  · intro i _
    exact (pow_dvd_pow _ (hle i)).trans (factorMultiplicity_dvd _ _)

end Products

variable {p n : Nat} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I} (D : InterpolationInstance F)

theorem qdeg (i) : (qFactor D i).natDegree = factorDegree n := by
  rw [qFactor, natDegree_map, D.factor_degree]

theorem sdeg (i) : (sFactor D i).natDegree = factorDegree n := by
  rw [sFactor, natDegree_map, qdeg]

theorem qpos (i) : 0 < (qFactor D i).natDegree := by
  rw [qdeg, factorDegree]; split <;> decide

theorem spos (i) : 0 < (sFactor D i).natDegree := by
  rw [sFactor, natDegree_map]
  exact qpos D i

theorem qcop (i j) (hij : i ≠ j) : IsCoprime (qFactor D i) (qFactor D j) :=
  D.conjugate_coprime i j hij

theorem scop (i j) (hij : i ≠ j) : IsCoprime (sFactor D i) (sFactor D j) :=
  (qcop D i j hij).map (Polynomial.mapRingHom F.sFrobenius)

end FixedDLP.Prove2Me.M06
