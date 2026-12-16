import Solutions.M05a_Zeros
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]
open BinarySecant.Dual Matrix

def line (x : Option K) : Vec K := ![p1Coordinates x 1,-p1Coordinates x 0]
theorem line_nz (x : Option K) : ∃ i, line x i ≠ 0 := by
  cases x with
  | none => exact ⟨1,by simp [line,p1Coordinates]⟩
  | some t => exact ⟨0,one_ne_zero⟩

theorem line_zero (x y : Option K) :
    (∑ i, p1Coordinates x i * line y i) = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [Fin.sum_univ_two,p1Coordinates,line,← sub_eq_add_neg,sub_eq_zero]

def bil (x y : Option K) : Mat K →ₗ[K] K where
  toFun X := ∑ i, ∑ j, p1Coordinates x i * X i j * p1Coordinates y j
  map_add' X Y := by simp [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' t X := by simp [Fin.sum_univ_two]; ring

theorem bil_rank (x y i j : Option K) :
    bil x y (vecMulVec (line i) (line j)) = 0 ↔ i=x ∨ j=y := by
  rw [eq_comm (a:=i),eq_comm (a:=j),← line_zero,← line_zero,← mul_eq_zero]
  apply iff_of_eq
  congr 1
  simp [bil,Fin.sum_univ_two,vecMulVec_apply]; ring

def flipMat : Mat K ≃ₗ[K] Mat K where
  toFun X := !![X 1 1,X 1 0;X 0 1,X 0 0]
  invFun X := !![X 1 1,X 1 0;X 0 1,X 0 0]
  left_inv X := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv X := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_smul' t X := by ext i j; fin_cases i <;> fin_cases j <;> rfl

def signs : Mat K ≃ₗ[K] Mat K where
  toFun X := !![X 0 0,-X 0 1;-X 1 0,X 1 1]
  invFun X := !![X 0 0,-X 0 1;-X 1 0,X 1 1]
  left_inv X := by ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv X := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' t X := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem flip_point (x y : Option K) : flipMat (point x y) = splitForm x y := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem signs_split (x y : Option K) :
    signs (splitForm x y) = vecMulVec (line x) (line y) := by
  cases x <;> cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [signs,splitForm,seg,vector,line,p1Coordinates]

variable {A : Type} [AddCommGroup A] {C : Chart A K} {r : A}

def Displays (C : Chart A K) (r : A) (F : Mat K ≃ₗ[K] Mat K) :=
  ∀ t, ∃ c : K, c ≠ 0 ∧ F (C.j t) =
    c • vecMulVec (line (C.h (t+r))) (line (C.h (t-r)))

theorem Displays.test {F : Mat K ≃ₗ[K] Mat K} (H : Displays C r F) (x y : Option K) (t) :
    bil x y (F (C.j t)) = 0 ↔ C.h (t+r) = x ∨ C.h (t-r) = y := by
  obtain ⟨a,ha,he⟩ := H t
  rw [he,map_smul,smul_eq_mul,mul_eq_zero,or_iff_right ha,bil_rank]

variable [DecidableEq K] {E : CubicModel K} {P Q : E.Point} {B : Chart E.Point K}
  {w : E.Point}

theorem frameDual [Infinite E.Point] (Z : E.Point)
    (M₀ : Frame E P (fun t => B.u (t+Z)) (fun t => B.v (t+Z)))
    (M₁ : Frame E Q (fun t => B.h (t+Z+w)) (fun t => B.h (t+Z-w)))
    (hne : P ≠ Q) (hne' : P ≠ -Q)
    (σ : E.Point →+ E.Point) (φ : K ≃+* K) (hr : σ w = w)
    (hu : ∀ t, B.u (σ t) = (B.v t).map φ)
    (hv : ∀ t, B.v (σ t) = (B.u t).map φ)
    (hh : ∀ t, B.h (σ t) = (B.h t).map φ) :
    ∃ F : Mat K ≃ₗ[K] Mat K, Displays B w F ∧
      (∀ x : Option K, (x.map φ).map φ = x → ∀ i j,
        φ (F (point x (x.map φ)) i j) = F (point x (x.map φ)) i j) ∧
      ∃ c : K, c ≠ 0 ∧ ∀ x y : Option K,
        (F (point x y)).det = c * defect (M₀.F.symm (point x y)) := by
  have hneA : M₀.a ≠ M₁.a := by
    intro h
    rcases (X_fiber Q P).mp (by rw [M₀.x,M₁.x,h]) with e|e
    · exact hne e
    · exact hne' e
  let L := (M₀.F.symm.trans M₁.F).trans flipMat
  have hl : B.Presents w L.toLinearMap := by
    intro t
    obtain ⟨a,ha,ea⟩ := M₀.proj (t-Z)
    obtain ⟨b,hb,eb⟩ := M₁.proj (t-Z)
    rw [sub_add_cancel] at ea eb
    refine ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero ha) hb,?_⟩
    change flipMat (M₁.F (M₀.F.symm (point (B.u t) (B.v t)))) = _
    rw [← inv_smul_smul₀ ha (point _ _),← ea,map_smul,M₀.F.symm_apply_apply,
      map_smul,eb,map_smul,map_smul,flip_point,smul_smul]
  obtain ⟨J,hj,hfix⟩ := hl.descend (finiteZeros Z M₀) σ φ hr hu hv hh
  obtain ⟨d,hd,ed⟩ := hl.unique hj (finiteZeros Z M₀)
  refine ⟨J.trans signs,fun t => ?_,fun x hx i j => ?_,d^2*M₁.c*(M₀.a-M₁.a),
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) M₁.nz) (sub_ne_zero.mpr hneA),fun x y => ?_⟩
  · obtain ⟨a,ha,ea⟩ := hj t
    refine ⟨a,ha,?_⟩
    change signs (J.toLinearMap _) = _
    rw [ea,map_smul,signs_split]
  · change φ (signs (J _) i j) = signs (J _) i j
    fin_cases i <;> fin_cases j <;> simp [signs,hfix x hx]
  · let X := M₀.F.symm (point x y)
    have e : cubic E X = M₀.a * defect X := by
      have e := M₀.det X
      rw [show M₀.F X = _ from M₀.F.apply_symm_apply _,pt_det] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left M₀.nz)
    change (signs (J.toLinearMap _)).det = _
    rw [ed,map_smul,det_smul,Fintype.card_fin]
    have g : (signs (L (point x y))).det = (M₁.F X).det := by
      change (signs (flipMat (M₁.F X))).det = _
      simp [det_fin_two,signs,flipMat]; ring
    rw [g,M₁.det,e]
    dsimp only [X]; ring

