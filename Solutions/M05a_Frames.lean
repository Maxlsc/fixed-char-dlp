import Solutions.M05a_Translation
import Solutions.M01.BinaryLogarithms.Formal.BinarySecant.DualDescent
import Solutions.M01.BinaryLogarithms.Formal.BinarySecant.DualPlane
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]

open BinarySecant.Dual Matrix
variable [DecidableEq K] {E : CubicModel K}

theorem pt (x y : Option K) : point x y = vecMulVec (p1Coordinates x) (p1Coordinates y) := by
  cases x <;> cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem pt_det (x y : Option K) : (point x y).det = 0 := by rw [pt,det_vecMulVec]

def lift4 {E : CubicModel K} : E.Point → Mat K
  | .zero => !![1,0;0,0]
  | .some x y _ => !![x^2,x;y,1]

def defect (X : Mat K) := X 0 0 * X 1 1 - X 0 1 ^ 2
def cubic (E : CubicModel K) (X : Mat K) :=
  X 0 0 * X 0 1 + E.a2 * X 0 1 ^ 2 + E.a1 * X 0 1 * X 1 1 + E.a0 * X 1 1 ^ 2 - X 1 0 ^ 2

def coord (E : CubicModel K) (a b : K) : Mat K →ₗ[K] Mat K where
  toFun X := !![X 0 0 + (a+E.a2)*X 0 1 + (a^2+E.a2*a+E.a1)*X 1 1,X 1 0+b*X 1 1;
    X 1 0-b*X 1 1,X 0 1-a*X 1 1]
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' t X := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

variable {a b : K} {P : E.Point}

theorem coord_det (hp : XY P a b) (X : Mat K) :
    (coord E a b X).det = cubic E X - a * defect X := by
  simp [coord,det_fin_two,cubic,defect]
  linear_combination (X 1 1)^2 * hp.eq

theorem coord_bij (E : CubicModel K) (h : (2:K) ≠ 0) (hb : b ≠ 0) (a : K) :
    Function.Bijective (coord E a b) := by
  suffices Function.Injective (coord E a b) from ⟨this,LinearMap.injective_iff_surjective.mp this⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro X e
  have g (i j : Fin 2) := congrFun (congrFun e i) j
  have z := g 0 0
  have w := g 0 1
  have y := g 1 0
  have x := g 1 1
  simp [coord] at x y z w
  have ht : X 1 1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero h hb)
    linear_combination w-y
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

theorem coord_point (hp : XY P a b) (h : (2:K) ≠ 0) (hb : b ≠ 0) (U : E.Point) :
    ∃ t : K, t ≠ 0 ∧ coord E a b (lift4 U) = t • point (pen P U) (pen (-P) U) := by
  by_cases hu : U = 0
  · subst U
    exact ⟨1,one_ne_zero,by
      rw [(pen_none _ _).mpr (.inl rfl),(pen_none _ _).mpr (.inl rfl)]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [coord,point,vector,seg,lift4]⟩
  obtain ⟨x,y,hxy⟩ := xy hu
  have hl : lift4 U = !![x^2,x;y,1] := by obtain ⟨_,rfl⟩ := hxy.repr; rfl
  have hn : P ≠ -P := by
    intro e
    have ee : b = -b := Option.some.inj (hp.Y.symm.trans ((congrArg pointY e).trans hp.neg.Y))
    exact mul_ne_zero h hb (by rw [two_mul,add_eq_zero_iff_eq_neg]; exact ee)
  by_cases he : x = a
  · subst x
    rcases hxy.y_cases hp with rfl|rfl
    · have eq := hxy.unique hp
      obtain ⟨m,hm⟩ := pen_exists hp.neg hxy (eq ▸ hn)
      have e := ((pen_some hp.neg hxy).mp hm).2
      refine ⟨_,mul_ne_zero h hb,?_⟩
      rw [hl,hm,(pen_none _ _).mpr (.inr eq)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [coord,point,vector,seg] <;>
        first | ring1 | linear_combination -e
    · have eq := hxy.unique hp.neg
      obtain ⟨m,hm⟩ := pen_exists hp hxy (eq ▸ Ne.symm hn)
      have e := ((pen_some hp hxy).mp hm).2
      refine ⟨_,neg_ne_zero.mpr (mul_ne_zero h hb),?_⟩
      rw [hl,hm,(pen_none _ _).mpr (.inr eq)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [coord,point,vector,seg] <;>
        first | ring1 | linear_combination -e
  have hn' : pointX U ≠ pointX P := by rw [hxy.X,hp.X]; exact mt Option.some.inj he
  obtain ⟨m,hm⟩ := pen_exists hp hxy (mt (congrArg pointX) hn')
  obtain ⟨n,hn⟩ := pen_exists hp.neg hxy (mt (congrArg pointX) (by rw [xneg]; exact hn'))
  obtain ⟨h₁,h₂⟩ := (pen_some hp hxy).mp hm
  have h₃ := ((pen_some hp.neg hxy).mp hn).1
  refine ⟨_,sub_ne_zero.mpr he,?_⟩
  rw [hl,hm,hn]
  ext i j; fin_cases i <;> fin_cases j <;> simp [coord,point,vector,seg]
  · linear_combination -h₂ - m*h₃
  · linear_combination -h₁
  · linear_combination -h₃

theorem lift_of_zero [E.curve.IsElliptic] {X : Mat K} (hn : X ≠ 0)
    (hd : defect X = 0) (hc : cubic E X = 0) :
    ∃ U : E.Point, ∃ t : K, t ≠ 0 ∧ X = t • lift4 U := by
  unfold cubic at hc
  unfold defect at hd
  by_cases h : X 1 1 = 0
  · have ha : X 0 1 = 0 := by simpa [h] using hd
    have hb : X 1 0 = 0 := by simpa [ha,h] using hc
    have hg : X = X 0 0 • lift4 (0 : E.Point) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lift4,h,ha,hb]
    exact ⟨0,_,fun e => hn (by rw [e,zero_smul] at hg; exact hg),hg⟩
  have hq : X 0 0 = (X 0 1)^2 / X 1 1 := (eq_div_iff h).mpr (sub_eq_zero.mp hd)
  have eq : E.curve.toAffine.Equation (X 0 1 / X 1 1) (X 1 0 / X 1 1) := by
    rw [equation_iff]; simp [CubicModel.curve]
    field_simp
    linear_combination -(X 1 1)*hc + (X 0 1)*hd
  refine ⟨Point.mk eq,_,h,?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Point.mk,lift4,hq] <;> field_simp

structure Frame (E : CubicModel K) (P : E.Point) (u v : E.Point → Option K) where
  F : Mat K ≃ₗ[K] Mat K
  a : K
  x : pointX P = some a
  c : K
  nz : c ≠ 0
  det : ∀ X, (F X).det = c * (cubic E X - a * defect X)
  proj : ∀ U, ∃ t : K, t ≠ 0 ∧ F (lift4 U) = t • point (u U) (v U)

theorem frame_of (h : (2:K) ≠ 0) (hp : P ≠ -P) {u v : E.Point → Option K}
    {L R : Mat K} (hl : L.det ≠ 0) (hr : R.det ≠ 0)
    (ul : ∀ U, ∃ t : K, t ≠ 0 ∧ L *ᵥ p1Coordinates (pen P U) = t • p1Coordinates (u U))
    (vr : ∀ U, ∃ t : K, t ≠ 0 ∧ R *ᵥ p1Coordinates (pen (-P) U) = t • p1Coordinates (v U)) :
    Nonempty (Frame E P u v) := by
  obtain ⟨a,b,hp'⟩ := xy (show P ≠ 0 by rintro rfl; simp at hp)
  have hb : b ≠ 0 := fun e => hp (hp'.unique (by simpa only [e,neg_zero] using hp'.neg))
  let G := (LinearMap.mulLeftRight K (L,Rᵀ)).comp (coord E a b)
  have hg (X) : G X = L * (coord E a b X) * Rᵀ := rfl
  have hj : Function.Injective G := by
    intro X Y e
    have ex := congrArg (fun Z => L⁻¹ * Z * (Rᵀ)⁻¹) e
    apply (coord_bij E h hb a).1
    simpa only [hg,← Matrix.mul_assoc,nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hl),one_mul,
      Matrix.mul_assoc _ Rᵀ, mul_nonsing_inv Rᵀ (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hr),mul_one] using ex
  refine ⟨⟨LinearEquiv.ofBijective G ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩,
    a,hp'.X,_,mul_ne_zero hl hr,fun X => ?_,fun U => ?_⟩⟩
  · change (G X).det = _
    rw [hg,det_mul,det_mul,det_transpose,coord_det hp']; ring
  obtain ⟨t,ht,et⟩ := coord_point hp' h hb U
  obtain ⟨l,hl',el⟩ := ul U
  obtain ⟨r,hr',er⟩ := vr U
  refine ⟨_,mul_ne_zero ht (mul_ne_zero hl' hr'),?_⟩
  change G _ = _
  rw [hg,et,pt,pt,Matrix.mul_smul,Matrix.smul_mul,mul_vecMulVec,vecMulVec_mul,vecMul_transpose,
    el,er,smul_vecMulVec,vecMulVec_smul,smul_smul l,smul_smul t]

theorem translate_frame (h : (2:K) ≠ 0) (hp : P ≠ -P) {H W B : E.Point}
    (hb : B ≠ 0) 
    (e : B = P-H-H) (f : B = -P-W-W) :
    Nonempty (Frame E P (fun U => pen B (U-H)) (fun U => pen B (U-W))) := by
  have hP : P ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨_,hl,ul⟩ := translate_all hP hb e
  obtain ⟨_,hr,vr⟩ := translate_all (neg_ne_zero.mpr hP) hb f
  exact frame_of h hp hl hr ul vr

