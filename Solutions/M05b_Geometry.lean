import Solutions.M05ab_Geometric
import Solutions.M05_TrueSolution
import Solutions.M01.BinaryLogarithms.Formal.BinaryCircle.WeightNuPull
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.FiniteExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.DivisorPullback
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Separable
import Mathlib.Algebra.CubicDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import Mathlib.Tactic

noncomputable section
namespace FixedDLP.Prove2Me.M05b
open FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

lemma large_degree {p n : ℕ} (P : ParameterFacts p n) (hL : 1 < roughPart p n) :
    4 < extensionDegree n := by
  have hn : 4 < n := by
    by_contra! h
    rw [P.small_degree_smooth h] at hL
    omega
  exact hn.trans_le (Nat.le_of_dvd (by have := extensionDegree_ge_four n; omega) P.n_dvd_d)

open BinaryCircle.Weight.Divisors BinaryCircle.Weight.Divisors.Weierstrass BinaryCircle.Plane.Local
open FreeAbelianGroup
open Point (xCoord yCoord)

variable {L : Type} [Field L] {W V : Affine L}

lemma rx {P : W.Point} (hp : P ≠ 0) : Regular (ev P hp) (fieldX W) (xCoord P) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have e := Regular.ofRing (J := W.FunctionField) (ev _ (Point.some_ne_zero h)) (CoordinateRing.XClass W 0)
    rw [ev_X, sub_zero] at e
    exact e

lemma ry {P : W.Point} (hp : P ≠ 0) : Regular (ev P hp) (fieldY W) (yCoord P) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have e := Regular.ofRing (J := W.FunctionField) (ev _ (Point.some_ne_zero h)) (CoordinateRing.YClass W (Polynomial.C 0))
    rw [ev_Y] at e
    exact e

/- Adapted from BinaryCircle.TranslationRegular (MIT). -/
theorem pull_regular {P : W.Point} {Q : V.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (σ : (V).FunctionField →+* W.FunctionField)
    (hs : ∀ a : L, σ (coefficient V a) = coefficient W a)
    (hx : Regular (ev P hp) (σ (fieldX V)) (xCoord Q))
    (hy : Regular (ev P hp) (σ (fieldY V)) (yCoord Q))
    {f : (V).FunctionField} {a : L} (h : Regular (ev Q hq) f a) :
    Regular (ev P hp) (σ f) a := by
  let i := algebraMap (V).CoordinateRing (V).FunctionField
  have hr (b : (V).CoordinateRing) : Regular (ev P hp) (σ (i b)) (ev Q hq b) := by
    have hx' : Regular (ev P hp) (σ (i (CoordinateRing.mk V (Polynomial.C Polynomial.X))))
        (ev Q hq (CoordinateRing.mk V (Polynomial.C Polynomial.X))) := by
      rw [show CoordinateRing.mk V (Polynomial.C Polynomial.X) = CoordinateRing.XClass V 0
        by simp [CoordinateRing.XClass]]
      cases Q with
      | zero => exact (hq rfl).elim
      | some z w hQ => rw [ev_X, sub_zero]; exact hx
    have hy' : Regular (ev P hp) (σ (i (CoordinateRing.mk V Polynomial.X)))
        (ev Q hq (CoordinateRing.mk V Polynomial.X)) := by
      rw [show CoordinateRing.mk V Polynomial.X = CoordinateRing.YClass V (Polynomial.C 0)
        by simp [CoordinateRing.YClass]]
      cases Q with
      | zero => exact (hq rfl).elim
      | some z w hQ => rw [ev_Y]; exact hy
    have hc (t : L) : Regular (ev P hp) (σ (i (CoordinateRing.mk V (Polynomial.C (Polynomial.C t)))))
        (ev Q hq (CoordinateRing.mk V (Polynomial.C (Polynomial.C t)))) := by
      change Regular _ (σ (coefficient V t)) (ev Q hq (algebraMap L (V).CoordinateRing t))
      rw [hs, ev_scalar]
      exact regular_coeff hp t
    have hpoly (p : Polynomial L) : Regular (ev P hp) (σ (i (CoordinateRing.mk V (Polynomial.C p))))
        (ev Q hq (CoordinateRing.mk V (Polynomial.C p))) := by
      induction p using Polynomial.induction_on' with
      | add p r ih ik =>
        simp only [map_add]
        exact ih.add ik
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow]
        exact (hc c).mul (hx'.power n)
    obtain ⟨p,r,rfl⟩ := CoordinateRing.exists_smul_basis_eq b
    simp only [CoordinateRing.smul, mul_one, map_add, map_mul]
    exact (hpoly p).add ((hpoly r).mul hy')
  obtain ⟨u,v,hv,he,hu⟩ := h
  have hm := (hr u).div (hr v) hv
  change i u = f * i v at he
  rw [he, map_mul, mul_div_cancel_right₀ _ ((hr v).ne_zero hv), hu, mul_div_cancel_right₀ _ hv] at hm
  exact hm


variable [DecidableEq L] [IsAlgClosed L] [W.IsElliptic]

lemma finite_mul (W : Affine L) [W.IsElliptic] {n : ℤ} (hn : n ≠ 0) (A : W.Point) :
    {U : W.Point | n • U = A}.Finite :=
  finite_setOf_zsmul_eq W (psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero hn) A

lemma double_finite (V : W.Point) : {U : W.Point | 2 • U = V}.Finite := by
  simpa only [two_zsmul,two_nsmul] using finite_mul W (by decide : (2 : ℤ) ≠ 0) V

lemma unbounded_points (n : ℤ) (h : ∀ P : W.Point, n • P = 0) : n = 0 := by
  by_contra hn
  obtain ⟨P,hP⟩ := (finite_mul W hn 0).exists_notMem
  exact hP (h P)

abbrev tr (Q : W.Point) := W.translation (Point.equivBaseChangeSelf W Q)

lemma tr_law (Q R : W.Point) (f : W.FunctionField) :
    tr Q (tr R f) = tr (Q+R) f := by
  unfold tr
  rw [add_comm Q R,map_add,translation_add]
  rfl

lemma tr_zero (f : W.FunctionField) : tr (0 : W.Point) f = f := by
  rw [tr,map_zero,translation_zero]; rfl

lemma tr_coeff (Q : W.Point) (a : L) : tr Q (coefficient W a) = coefficient W a := by
  rw [Generic.coeff_alg, AlgEquiv.commutes]

lemma fieldX_eq (W : Affine L) : fieldX W = W.genericX := by
  change algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W 0) = _
  rw [algebraMap_XClass,map_zero,sub_zero]

lemma fieldY_eq (W : Affine L) : fieldY W = W.genericY := by
  change algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.YClass W (C 0)) = _
  rw [algebraMap_YClass,map_zero,sub_zero]


lemma secant {P Q : W.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hn : xCoord P ≠ xCoord Q) :
    let r := (yCoord P - yCoord Q) / (xCoord P - xCoord Q)
    xCoord (P+Q) = W.addX (xCoord P) (xCoord Q) r ∧
    yCoord (P+Q) = W.addY (xCoord P) (xCoord Q) (yCoord P) r := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some z w j =>
      change x ≠ z at hn
      rw [Point.add_some (fun e => hn e.1)]
      simp only [Point.xCoord_some,Point.yCoord_some, slope_of_X_ne hn]
      exact ⟨trivial,trivial⟩

lemma tr_regular_secant (P Q : W.Point) (hp : P ≠ 0) (hp' : P+Q ≠ 0)
    (hq : Q ≠ 0) (hn : xCoord P ≠ xCoord Q) (f : W.FunctionField) (a : L)
    (hf : Regular (ev (P+Q) hp') f a) : Regular (ev P hp) (tr Q f) a := by
  apply pull_regular hp hp' (tr Q).toRingEquiv.toRingHom (tr_coeff Q) _ _ hf
  all_goals first | change Regular _ (tr Q (fieldX W)) _ | change Regular _ (tr Q (fieldY W)) _
  all_goals
    obtain ⟨hx,hy⟩ := secant hp hq hn
    cases Q with
    | zero => exact (hq rfl).elim
    | some z w j =>
      have hr := ((ry hp).sub (regular_coeff hp w)).div
        ((rx hp).sub (regular_coeff hp z)) (sub_ne_zero.mpr hn)
      simp only [
        fieldX_eq, fieldY_eq, tr, Point.equivBaseChangeSelf_some,
        translation_apply_genericX_some,translation_apply_genericY_some,
        slope_of_X_ne (genericX_ne_algebraMap W z),hx,hy,Point.xCoord_some,Point.yCoord_some]
      simp only [addY,negY,negAddY,addX,WeierstrassCurve.baseChange,WeierstrassCurve.map, toAffine, ← fieldX_eq, ← fieldY_eq,
        ← Generic.coeff_alg]
      have ht := ((((hr.power 2).add ((regular_coeff hp W.a₁).mul hr)).sub
        (regular_coeff hp W.a₂)).sub (rx hp)).sub (regular_coeff hp z)
      first | exact ht | exact ((((hr.mul (ht.sub (rx hp))).add (ry hp)).neg).sub
        ((regular_coeff hp W.a₁).mul ht)).sub (regular_coeff hp W.a₃)

theorem secant_intermediate 
    (P V : W.Point) (hp : P ≠ 0) (hv : V ≠ 0) :
    ∃ U : W.Point, U ≠ 0 ∧ U-P ≠ 0 ∧ V-U ≠ 0 ∧
      xCoord P ≠ xCoord (U-P) ∧ xCoord U ≠ xCoord (V-U) := by
  obtain ⟨U,hu⟩ := ((double_finite V).insert (P+P)
    |>.insert P |>.insert V |>.insert 0).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, not_or] at hu
  obtain ⟨hu,hv',hp',hd,hu'⟩ := hu
  have h₁ := sub_ne_zero.mpr hp'
  have h₂ := sub_ne_zero.mpr (Ne.symm hv')
  refine ⟨U,hu,h₁,h₂,?_,?_⟩
  · intro hz
    rcases Point.eq_or_eq_neg_of_xCoord_eq hp h₁ hz with he|he
    · exact hd (eq_sub_iff_add_eq.mp he).symm
    · rw [neg_sub, eq_sub_iff_add_eq] at he
      exact hu (add_left_cancel (he.trans (add_zero P).symm))
  · intro hz
    rcases Point.eq_or_eq_neg_of_xCoord_eq hu h₂ hz with he|he
    · exact hu' ((two_nsmul U).trans (eq_sub_iff_add_eq.mp he))
    · rw [neg_sub, eq_sub_iff_add_eq] at he
      exact hv (add_left_cancel (he.trans (add_zero U).symm))


lemma tr_regular (P Q : W.Point) (hp : P ≠ 0) (hp' : P+Q ≠ 0) (f : W.FunctionField) (a : L)
    (hf : Regular (ev (P+Q) hp') f a) : Regular (ev P hp) (tr Q f) a := by
  obtain ⟨U,hu,h₁,h₂,hx,hy⟩ := secant_intermediate P (P+Q) hp hp'
  have h₃ : U+(P+Q-U) ≠ 0 := by rw [add_sub_cancel]; exact hp'
  have h₄ : P+(U-P) ≠ 0 := by rw [add_sub_cancel]; exact hu
  have hv : Regular (ev U hu) (tr (P+Q-U) f) a := by
    apply tr_regular_secant U _ hu h₃ h₂ hy
    simpa only [add_sub_cancel] using hf
  have hz := tr_regular_secant P _ hp h₄ h₁ hx
    (tr (P+Q-U) f) a (by simpa only [add_sub_cancel] using hv)
  rw [tr_law, show U-P+(P+Q-U) = Q by abel] at hz
  exact hz


lemma one_order (P : W.Point) (hp : P ≠ 0) : ∃ f, orders P f = 1 := by
  obtain ⟨Q,h⟩ := ((Set.finite_singleton P).insert 0).exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
  exact order_one hp h.1 (Ne.symm h.2)

lemma tr_divisor (Q : W.Point) (f : W.FunctionFieldˣ) :
    divisor (Units.map (tr Q).toMonoidHom f) = shifted Q (divisor f) := by
  refine all_shifted (fun (R : W.Point) (g : W.FunctionFieldˣ) => Units.map (tr R).toMonoidHom g) divisor
    (by intro R T g; apply Units.ext; exact tr_law R T g.val) ?_
    (fun g => (rep_divisor g).2) (fun g => (principal_target _).mp ⟨g,(rep_divisor g).1⟩)
    unbounded_points Q f
  intro A P g hp hp'
  apply orders_preserved hp' hp (one_order _ hp') (one_order _ hp) (tr A).toRingEquiv
  intro t
  refine ⟨fun ⟨a,h⟩ => ⟨a,tr_regular P A hp hp' _ _ h⟩, ?_⟩
  rintro ⟨a,h⟩
  have hn : P+A+(-A) ≠ 0 := by simpa using hp
  have he := tr_regular (P+A) (-A) hp' hn (tr A t.val) a (by simpa using h)
  rw [tr_law,neg_add_cancel,tr_zero] at he
  exact ⟨a,by simpa using he⟩

lemma tr_iff (P Q : W.Point) (hp : P ≠ 0) (hp' : P+Q ≠ 0) (f : W.FunctionField) (a : L) :
    Regular (ev (P+Q) hp') f a ↔ Regular (ev P hp) (tr Q f) a := by
  refine ⟨tr_regular P Q hp hp' f a, fun h => ?_⟩
  have hn : P+Q+(-Q) ≠ 0 := by simpa using hp
  have he := tr_regular (P+Q) (-Q) hp' hn (tr Q f) a (by simpa using h)
  rwa [tr_law,neg_add_cancel,tr_zero] at he

end FixedDLP.Prove2Me.M05b
