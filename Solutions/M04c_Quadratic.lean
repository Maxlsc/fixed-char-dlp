import Solutions.M04c_Orbit
namespace FixedDLP.Prove2Me.M04c
open FixedDLP FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [Field K]


def quad (u v : K) := X^2 + C u * X + C v
lemma quad_deg (u v : K) : (quad u v).natDegree = 2 := by
  simpa [quad] using natDegree_quadratic (a := (1:K)) (b := u) (c := v) one_ne_zero
lemma quad_monic (u v : K) : (quad u v).Monic := by
  unfold quad
  rw [add_assoc]
  apply monic_X_pow_add
  compute_degree!
lemma quad_sep {u v : K} (h : u^2 - 4*v ≠ 0) : (quad u v).Separable := by
  let z := u^2-4*v
  refine ⟨-4*C z⁻¹, C z⁻¹ * (2*X+C u), ?_⟩
  have he : C z⁻¹ * C z = 1 := by rw [← map_mul,inv_mul_cancel₀ h,map_one]
  rw [show C z = C u^2-4*C v by simp [z,map_ofNat]] at he
  simp [quad,derivative_pow,map_ofNat]
  linear_combination he

lemma quad_coprime {u v w : K} (h : u ≠ v) (hw : w ≠ 0) :
    IsCoprime (quad u w) (quad v w) := by
  have hc : IsCoprime (quad u w) X := by
    simpa using (prime_linear (g := quad u w) (x := 0) (by simp [quad,hw])).symm
  have hz : IsCoprime (quad u w) (C (v-u)) :=
    ⟨0,C (v-u)⁻¹,by rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr h.symm),map_one]⟩
  apply IsCoprime.of_add_mul_left_right (z := -1)
  rw [show quad v w + quad u w * (-1) = C (v-u)*X by unfold quad; rw [map_sub]; ring]
  exact hz.mul_right hc

variable {p n : ℕ} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I}
  (U : CurveCore F)
local notation "ι" => algebraMap F.k F.J
local notation "q" => auxiliaryQ p n


def polyQ (p₂ p₁ p₀ : F.k) (x : F.J) := quad ((ι p₁-x)/ι p₂) (ι p₀/ι p₂)

def project (p₂ p₁ p₀ x : K) := (p₂*x^2+p₁*x+p₀)/x

variable {p₂ p₁ p₀ : F.k}

lemma Qeval (h₂ : p₂ ≠ 0) {z : F.k} (hz : z ≠ 0) (x : F.J) :
    x - ι (project p₂ p₁ p₀ z) = ι (-p₂/z) * (polyQ p₂ p₁ p₀ x).eval (ι z) := by
  have h2 := (_root_.map_ne_zero ι).mpr h₂
  have hz' := (_root_.map_ne_zero ι).mpr hz
  simp only [project, polyQ, quad, eval_add,eval_pow,eval_mul,eval_X,eval_C,
    map_div₀,map_mul,map_pow,map_add,map_neg]
  field_simp
  ring

lemma Qavoid (h₂ : p₂ ≠ 0) (h₀ : p₀ ≠ 0) (i : ℕ) (z : F.k) :
    (polyQ p₂ p₁ p₀ (conjA U i)).eval (ι z) ≠ 0 := by
  by_cases hz : z = 0
  · simp [hz,polyQ,quad,h₂,h₀]
  have he := sub_ne_zero.mpr (away U i (project p₂ p₁ p₀ z))
  rw [Qeval h₂ hz] at he
  exact (mul_ne_zero_iff.mp he).2

lemma Qmap (p₂ p₁ p₀ : F.k) (i : ℕ) :
    (polyQ p₂ p₁ p₀ U.alpha).map (F.qFrobenius^i) = polyQ p₂ p₁ p₀ (conjA U i) := by
  simp only [polyQ,quad,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,map_C,map_X,
    map_div₀,map_sub,fixes,conjA]

/-- A repeated root would put alpha on a quadratic discriminant locus. -/
lemma Qsep (h₂ : p₂ ≠ 0) : (polyQ p₂ p₁ p₀ U.alpha).Separable := by
  let R := quad (-2*p₁) (p₁^2-4*p₀*p₂)
  have hr : R.natDegree = 2 := quad_deg _ _
  have he := avoid U R (by rw [hr]; have := extensionDegree_ge_four n; omega) (by omega) 0
  rw [conj_pow,pow_zero,pow_one] at he
  simp [R,quad,map_ofNat] at he
  apply quad_sep
  have h2 := (_root_.map_ne_zero ι).mpr h₂
  intro h
  field_simp at h
  apply he
  linear_combination h

def quadData (FC : FloorCurveData F) (h4 : 4 ∣ n)
    (D : CubicModel F.k) (hs : D.polynomial.Separable) (ho : D.Ordinary p)
    (split : ∃ m n : F.k, D.polynomial = (X-C 0)*(X-C m)*(X-C n))
    (p₂ p₁ p₀ : F.k) (h₂ : p₂ ≠ 0) (h₀ : p₀ ≠ 0) : InterpolationInstance F where
  cubic := D
  cubic_separable := hs
  cubic_ordinary := ho
  factor := polyQ p₂ p₁ p₀ U.alpha
  factor_monic := quad_monic _ _
  factor_separable := Qsep U h₂
  factor_degree := by rw [factorDegree,ite_eq_left h4]; exact quad_deg _ _
  conjugate_coprime := by
    intro i j hij
    rw [Qmap,Qmap]
    apply quad_coprime
    · intro he
      have h := (div_left_inj₀ ((_root_.map_ne_zero ι).mpr h₂)).mp he
      exact hij (distinct U (sub_right_injective h))
    · exact div_ne_zero ((_root_.map_ne_zero ι).mpr h₀) ((_root_.map_ne_zero ι).mpr h₂)
  conjugate_nonzero_constant := by
    intro i
    rw [Qmap,coeff_zero_eq_eval_zero]
    simpa only [map_zero] using Qavoid U (p₁ := p₁) h₂ h₀ i 0
  conjugate_away_from_branch := by
    intro i
    obtain ⟨m,n,e⟩ := split
    rw [Qmap,e]
    simp only [Polynomial.map_mul,Polynomial.map_sub,map_C,map_X]
    have he (x : F.k) := (prime_linear (Qavoid U (p₁ := p₁) h₂ h₀ i x)).symm
    exact ((he 0).mul_right (he m)).mul_right (he n)
  sample_nonempty := FC.omega_nonempty _ hs
  sample_size := FC.omega_lower_bound _ hs
  eval_nonzero := by
    intro x _
    have h := Qavoid U (p₁ := p₁) h₂ h₀ 0 x
    rwa [conj_pow,pow_zero,pow_one] at h

end
end FixedDLP.Prove2Me.M04c
