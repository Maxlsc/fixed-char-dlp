import Definitions.Def_FixedDLP_CircleAndRecovery
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Separable

set_option maxHeartbeats 1000000

namespace FixedDLP

open Polynomial

private theorem foldl_max_le (l : List Nat) (a b : Nat)
    (h : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) : l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => simpa using h
  | cons x xs ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact max_le h (hl x (by simp))
      · intro y hy
        exact hl y (by simp [hy])

private theorem foldl_max_mem (l : List Nat) (a : Nat) :
    l.foldl max a = a ∨ ∃ x, x ∈ l ∧ l.foldl max a = x := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rcases ih (max a x) with h | ⟨y, hy, he⟩
      · by_cases hax : a ≤ x
        · right
          refine ⟨x, by simp, ?_⟩
          simpa [max_eq_right hax] using h
        · left
          simpa [max_eq_left (le_of_not_ge hax)] using h
      · right
        exact ⟨y, by simp [hy], he⟩

private theorem le_foldl_max (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact (le_max_left _ _).trans (ih _)

private theorem le_foldl_max_of_mem {l : List Nat} {m a : Nat}
    (hm : m ∈ l) : m ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hm
  | cons x xs ih =>
      simp only [List.mem_cons] at hm
      simp only [List.foldl_cons]
      rcases hm with hxm | hm
      · rw [hxm]
        exact (le_max_right _ _).trans (le_foldl_max xs (max a x))
      · exact ih hm

/-- The filtered maximum defining `factorMultiplicity` is itself a valid
power-divisibility exponent. -/
theorem factorMultiplicity_dvd {K : Type} [Field K] (P A : Polynomial K) :
    P ^ factorMultiplicity P A ∣ A := by
  classical
  unfold factorMultiplicity
  rcases foldl_max_mem (List.filter (fun m => decide (P ^ m ∣ A))
    (List.range (A.natDegree + 1))) 0 with h | ⟨m, hm, he⟩
  · rw [h, pow_zero]
    exact one_dvd A
  · rw [he]
    have hm' : P ^ m ∣ A := by
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    exact hm'

/-- Every power dividing a nonzero polynomial is at most the stored maximum,
provided the factor has positive degree. -/
theorem le_factorMultiplicity_of_pow_dvd {K : Type} [Field K]
    {P A : Polynomial K} (hP : 0 < P.natDegree) (hA : A ≠ 0)
    {m : Nat} (hm : P ^ m ∣ A) : m ≤ factorMultiplicity P A := by
  classical
  have hbound : m ≤ A.natDegree := by
    have hdeg := natDegree_le_of_dvd hm hA
    rw [natDegree_pow] at hdeg
    exact (Nat.le_mul_of_pos_right m hP).trans hdeg
  unfold factorMultiplicity
  have hmem : m ∈ List.filter (fun t => decide (P ^ t ∣ A))
      (List.range (A.natDegree + 1)) := by
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_range.mpr (by omega)
    · exact of_decide_eq_true (by simpa using hm)
  change m ≤ (List.filter (fun t => decide (P ^ t ∣ A))
      (List.range (A.natDegree + 1))).foldl max 0
  exact le_foldl_max_of_mem (a := 0) hmem

/-- At some geometric root of a separable factor, its order in a polynomial
is exactly the largest power of that factor dividing the polynomial. -/
theorem exists_rootMultiplicity_eq_factorMultiplicity {K : Type} [Field K]
    {P A : Polynomial K} (hPmonic : P.Monic) (hPsep : P.Separable)
    (hPdeg : 0 < P.natDegree) (hA : A ≠ 0) :
    ∃ ξ : AlgebraicClosure K,
      (P.map (algebraMap K (AlgebraicClosure K))).eval ξ = 0 ∧
      rootMultiplicity ξ (A.map (algebraMap K (AlgebraicClosure K))) =
        factorMultiplicity P A := by
  classical
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let P' := P.map φ
  let A' := A.map φ
  have hφ : Function.Injective φ := RingHom.injective φ
  have hP'ne : P' ≠ 0 := by
    simpa [P'] using (Polynomial.map_ne_zero_iff (p := P) hφ).mpr hPmonic.ne_zero
  have hA'ne : A' ≠ 0 := by
    simpa [A'] using (Polynomial.map_ne_zero_iff (p := A) hφ).mpr hA
  have hP'monic : P'.Monic := hPmonic.map φ
  have hP'sep : P'.Separable := Separable.map (f := φ) hPsep
  have hP'splits : P'.Splits := IsAlgClosed.splits P'
  have hP'pos : 0 < P'.natDegree := by
    simpa [P'] using hPdeg
  have hroot : ∃ ξ : AlgebraicClosure K, P'.eval ξ = 0 :=
    hP'splits.exists_eval_eq_zero (by
      intro hconst
      have hcast : (P'.natDegree : WithBot Nat) = 0 := by
        calc
          _ = P'.degree := (degree_eq_natDegree hP'ne).symm
          _ = 0 := hconst
      have hdeg' : P'.natDegree = 0 := by exact_mod_cast hcast
      omega)
  obtain ⟨ξ₀, hξ₀⟩ := hroot
  let m := factorMultiplicity P A
  have hPm : P ^ m ∣ A := factorMultiplicity_dvd P A
  have hPm' : P' ^ m ∣ A' := by
    simpa [P', A', map_pow] using Polynomial.map_dvd φ hPm
  have hlow (ξ : AlgebraicClosure K) (hξ : P'.eval ξ = 0) :
      m ≤ rootMultiplicity ξ A' := by
    have hlin : X - C ξ ∣ P' := dvd_iff_isRoot.mpr hξ
    have hpow : (X - C ξ) ^ m ∣ P' ^ m := pow_dvd_pow_of_dvd hlin m
    exact (le_rootMultiplicity_iff hA'ne).2 (hpow.trans hPm')
  by_contra! hnot
  have hnot' (ξ : AlgebraicClosure K) (hξ : P'.eval ξ = 0) :
      rootMultiplicity ξ A' ≠ m := by
    have hξ' : (P.map (algebraMap K (AlgebraicClosure K))).eval ξ = 0 := by
      simpa [P', φ] using hξ
    have hn := hnot ξ hξ'
    simpa [A', m, φ] using hn
  have hstrict (ξ : AlgebraicClosure K) (hξ : P'.eval ξ = 0) :
      m + 1 ≤ rootMultiplicity ξ A' := by
    have hl := hlow ξ hξ
    have hn := hnot' ξ hξ
    omega
  have hpowRoots : (P' ^ (m + 1)).roots ≤ A'.roots := by
    apply Multiset.le_iff_count.mpr
    intro ξ
    rw [roots_pow, Multiset.count_nsmul, count_roots, count_roots]
    have hsepRoot := count_roots_le_one hP'sep ξ
    by_cases hz : P'.roots.count ξ = 0
    · have hcP : rootMultiplicity ξ P' = 0 := by
        rw [← count_roots]
        exact hz
      rw [hcP]
      omega
    · have hz1 : P'.roots.count ξ = 1 := by omega
      have hcP : rootMultiplicity ξ P' = 1 := by
        rw [← count_roots]
        exact hz1
      have hpos : 0 < rootMultiplicity ξ P' := by rw [hcP]; omega
      have hξ : P'.eval ξ = 0 := (rootMultiplicity_pos hP'ne).mp hpos
      rw [hcP]
      have := hstrict ξ hξ
      omega
  have hdiv' : P' ^ (m + 1) ∣ A' :=
    (hP'splits.pow (m + 1)).dvd_of_roots_le_roots
      (pow_ne_zero _ hP'ne) hpowRoots
  have hdiv : P ^ (m + 1) ∣ A := by
    apply (map_dvd_map φ hφ (hPmonic.pow (m + 1))).mp
    simpa [P', A'] using hdiv'
  have hle := le_factorMultiplicity_of_pow_dvd
    (P := P) (A := A) hPdeg hA hdiv
  dsimp [m] at hle
  omega

end FixedDLP
