import Solutions.M04c_Rational
import Solutions.M04c_Ordinary
namespace FixedDLP.Prove2Me.M04c
open FixedDLP FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K]

variable {p n : ℕ} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I}
  (U : CurveCore F)
local notation "ι" => algebraMap F.k F.J
local notation "q" => auxiliaryQ p n

lemma fixes (F : Fiber p n I) (m : ℕ) (x : F.k) :
    (F.qFrobenius^m) (algebraMap F.k F.J x) = algebraMap F.k F.J x := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ']
    change F.qFrobenius ((F.qFrobenius^m) _) = _
    rw [ih,F.qFrobenius_apply,← map_pow,← F.card_k,FiniteField.pow_card]

def conjA (i : ℕ) : F.J := (F.qFrobenius^i) U.alpha

lemma conj_pow (i : ℕ) : conjA U i = U.alpha^(q^i) := by
  unfold conjA
  induction i with
  | zero => rw [pow_zero,pow_zero,pow_one]; rfl
  | succ i ih =>
    rw [pow_succ', pow_succ]
    change F.qFrobenius ((F.qFrobenius^i) _) = _
    rw [ih,F.qFrobenius_apply,pow_mul]

lemma distinct : Function.Injective (fun i : Fin (extensionDegree n) => conjA U i.val) := by
  have aux (i j : ℕ) (he : conjA U i = conjA U j) (hle : i ≤ j) (hj : j < extensionDegree n) : i = j := by
    have eq : conjA U (j-i) = U.alpha := by
      apply (F.qFrobenius^i).injective
      change (F.qFrobenius^i * F.qFrobenius^(j-i)) U.alpha = conjA U i
      rw [← pow_add,Nat.add_sub_of_le hle]
      exact he.symm
    rw [conj_pow,U.alpha_degree] at eq
    by_contra h
    have := Nat.le_of_dvd (by omega) eq
    omega
  intro i j he
  apply Fin.ext
  rcases le_total i.val j.val with h|h
  · exact aux _ _ he h j.isLt
  · exact (aux _ _ he.symm h i.isLt).symm

/-- A root of a base-field polynomial brings its entire Frobenius orbit.
The bound on the degree rules this out by counting distinct roots. -/
lemma avoid (R : F.k[X]) (hr : R.natDegree < extensionDegree n) (hne : R.natDegree ≠ 0) (i : ℕ) :
    (R.map ι).eval (conjA U i) ≠ 0 := by
  have ht (j : ℕ) : (R.map ι).eval (conjA U j) =
      (F.qFrobenius^j) ((R.map ι).eval U.alpha) := by
    rw [← eval_map_apply, Polynomial.map_map, show (F.qFrobenius^j).comp ι = ι from
      RingHom.ext (fixes F j)]
    rfl
  rw [ht]
  rw [_root_.map_ne_zero]
  intro he
  let Y := R.map ι
  have hy : Y ≠ 0 := by
    intro e
    have hz := Polynomial.map_injective ι (ι).injective (e.trans (Polynomial.map_zero _).symm)
    exact hne (by rw [hz,natDegree_zero])
  have hh : (Finset.univ : Finset (Fin (extensionDegree n))).card ≤ Y.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn _ _ (distinct U).injOn
    intro j _
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hy]
    exact (ht j).trans (by rw [he,map_zero])
  rw [Finset.card_univ,Fintype.card_fin] at hh
  exact (not_le.mpr hr) (hh.trans (Y.roots.toFinset_card_le.trans
    ((card_roots' Y).trans natDegree_map_le)))

lemma away (i : ℕ) (x : F.k) : conjA U i ≠ ι x := by
  have h := avoid U (X-C x) (by rw [natDegree_X_sub_C]; have := extensionDegree_ge_four n; omega)
    (by simp) i
  simpa [sub_eq_zero] using h

lemma alpha_away' (x : F.k) : U.alpha - ι x ≠ 0 := by
  have h := away U 0 x
  rw [conj_pow,pow_zero,pow_one] at h
  exact sub_ne_zero.mpr h

def linearData (FC : FloorCurveData F) (h4 : ¬ 4 ∣ n) : InterpolationInstance F where
  cubic := U.E
  cubic_separable := U.E_separable
  cubic_ordinary := U.E_ordinary
  factor := X-C U.alpha
  factor_monic := monic_X_sub_C _
  factor_separable := separable_X_sub_C
  factor_degree := by simp [factorDegree,h4]
  conjugate_coprime := by
    intro i j hij
    simp only [Polynomial.map_sub,map_X,map_C]
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (fun h => hij (distinct U h))))
  conjugate_nonzero_constant := by
    intro i
    simpa [coeff_zero_eq_eval_zero,conjA] using away U i 0
  conjugate_away_from_branch := by
    intro i
    simp only [Polynomial.map_sub,map_X,map_C]
    exact prime_linear (avoid U U.E.polynomial
      (by rw [deg3]; have := extensionDegree_ge_four n; omega) (by rw [deg3]; decide) i)
  sample_nonempty := FC.omega_nonempty _ U.E_separable
  sample_size := FC.omega_lower_bound _ U.E_separable
  eval_nonzero := by
    intro x _
    simpa [sub_eq_zero,ne_comm] using alpha_away' U x

end
end FixedDLP.Prove2Me.M04c
