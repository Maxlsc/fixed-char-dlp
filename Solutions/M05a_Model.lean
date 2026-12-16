import Solutions.M05a_Hermitian
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]

variable [DecidableEq K]

/-- Origin and torsion point are kept as the two points at infinity of the quartic. -/
abbrev model (A B : K) : CubicModel K := ⟨A,B,0⟩

theorem normalize (E : CubicModel K) (u : K) (hu : u ≠ 0) (e : K)
    (he : e^3 + E.a2*e^2 + E.a1*e + E.a0 = 0) :
    ∃ A B : K, ∃ m : E.Point ≃+ (model A B).Point,
      (∀ P, pointX (m P) = (pointX P).map (fun x => u^2*(x-e))) ∧
      (∀ P, pointY (m P) = (pointY P).map (fun y => u^3*y)) ∧
      A = u^2*(E.a2+3*e) ∧ B = u^4*(E.a1+2*e*E.a2+3*e^2) ∧
      (E.curve.IsElliptic → (model A B).curve.IsElliptic) := by
  let A := u^2*(E.a2+3*e)
  let B := u^4*(E.a1+2*e*E.a2+3*e^2)
  let v : VariableChange K := ⟨Units.mk0 u hu,-(u^2*e),0,0⟩
  let W := (model A B).curve
  have hv : v • W = E.curve := by
    apply WeierstrassCurve.ext <;>
      simp [v,variableChange_def,W,CubicModel.curve,A,B] <;>
      field_simp <;> first | ring1 | linear_combination -he
  have aux (V : WeierstrassCurve K) (h : v • W = V) :
      ∃ m : V.toAffine.Point ≃+ W.toAffine.Point,
      (∀ P, wx (m P) = (wx P).map (fun x => u^2*(x-e))) ∧
      (∀ P, wy (m P) = (wy P).map (fun y => u^3*y)) := by
    subst V
    refine ⟨Point.addEquivVariableChange W v,?_,?_⟩ <;> intro P <;> cases P <;>
      simp [Point.coe_addEquivVariableChange,wx,wy,← Point.zero_def,v] <;> ring
  obtain ⟨m,hx,hy⟩ := aux _ hv
  have x {D : CubicModel K} (U : D.Point) : wx U = pointX U := by cases U <;> rfl
  have y {D : CubicModel K} (U : D.Point) : wy U = pointY U := by cases U <;> rfl
  refine ⟨A,B,m,?_,?_,rfl,rfl,?_⟩
  · intro P; rw [← x,hx,x]
  · intro P; rw [← y,hy,y]
  · rw [← hv,isElliptic_iff,variableChange_Δ,isElliptic_iff]; exact fun h => isUnit_of_mul_isUnit_right h

structure Quartic (K : Type) [Field K] where
  A : K
  B : K
  nz : B ≠ 0
  ell : (model A B).curve.IsElliptic
  two : (2 : K) ≠ 0

namespace Quartic
variable (Q : Quartic K)
abbrev E := model Q.A Q.B
abbrev P := Q.E.Point
def C := Q.A^2-4*Q.B
theorem torsion_regular : Q.E.curve.toAffine.Nonsingular 0 0 := by
  simp [nonsingular_iff,equation_iff,CubicModel.curve,Q.nz.symm]

def b : Q.P := .some 0 0 Q.torsion_regular

theorem bneg : -Q.b = Q.b := by
  apply extPoint
  · rfl
  · rw [yneg]; simp [b,pointY]

def s : Q.P → Option K
  | .zero => none
  | .some x y _ => if x = 0 then none else some (y/x)

structure Aff (U : Q.P) (x t : K) : Prop where
  nz : x ≠ 0
  X : pointX U = some x
  Y : pointY U = some (x*t)

variable {Q} {U V : Q.P} {x y t v : K}
theorem Aff.value (h : Q.Aff U x t) : Q.s U = some t := by
  cases U with
  | zero => cases h.X
  | some a b h' =>
    obtain rfl := (Option.some.inj h.X : a = x).symm
    obtain rfl := (Option.some.inj h.Y : b = x*t)
    simp [s,h.nz,mul_div_cancel_left₀]

theorem Aff.eq (h : Q.Aff U x t) : x * (t^2-Q.A-x) = Q.B := by
  cases U with
  | zero => cases h.X
  | some a b h' =>
    obtain rfl := (Option.some.inj h.X : a = x).symm
    obtain rfl := (Option.some.inj h.Y : b = x*t)
    apply mul_left_cancel₀ h.nz
    have e := affine_eq (E := Q.E) h'
    dsimp at e
    linear_combination e

theorem Aff.neg (h : Q.Aff U x t) : Q.Aff (-U) x (-t) := by
  refine ⟨h.nz,(xneg U).trans h.X,?_⟩
  rw [yneg,h.Y]; simp

theorem Aff.unique (h : Q.Aff U x t) (g : Q.Aff V x t) : U = V :=
  extPoint (h.X.trans g.X.symm) (h.Y.trans g.Y.symm)

theorem casesP (U : Q.P) : U = 0 ∨ U = Q.b ∨ ∃ x t, Q.Aff U x t := by
  cases U with
  | zero => exact .inl rfl
  | some x y h =>
    right
    by_cases hx : x = 0
    · subst x
      have hy := affine_eq (E := Q.E) h
      simp at hy
      subst y; exact Or.inl rfl
    · exact Or.inr ⟨x,y/x,hx,rfl,congrArg some (mul_div_cancel₀ y hx).symm⟩

theorem Aff.swap (h : Q.Aff U x t) : Q.Aff (Q.b - U) (t^2-Q.A-x) t := by
  have hn : t^2-Q.A-x ≠ 0 := right_ne_zero_of_mul (h.eq ▸ Q.nz : x * (t^2-Q.A-x) ≠ 0)
  cases U with
  | zero => cases h.X
  | some a b h' =>
    obtain rfl := (Option.some.inj h.X : a = x).symm
    obtain rfl := (Option.some.inj h.Y : b = x*t)
    rw [sub_eq_add_neg,add_comm,b,Point.neg_some,Point.add_of_X_ne h.nz]
    refine ⟨hn,?_,?_⟩ <;>
      simp [pointX,pointY,addY,negAddY,addX,slope_of_X_ne h.nz,negY,CubicModel.curve,h.nz] <;> field_simp [h.nz] <;> ring

theorem fiber (U V : Q.P) : Q.s U = Q.s V ↔ V = U ∨ V = Q.b - U := by
  have hs (W : Q.P) : Q.s W = Q.s (Q.b - W) := by
    rcases casesP W with rfl | rfl | ⟨a,c,h⟩
    · rw [sub_zero]; simp [s,b]
    · rw [sub_self]; simp [s,b]
    · rw [h.value,h.swap.value]
  refine ⟨fun e => ?_,by rintro (rfl|rfl); exact rfl; exact hs U⟩
  rcases casesP U with rfl|rfl|⟨x,t,h⟩ <;> rcases casesP V with rfl|rfl|⟨y,v,g⟩
  all_goals try rw [h.value] at e
  all_goals try rw [g.value] at e
  all_goals try solve | simp [s,b] at e | simp
  have et := Option.some.inj e
  subst v
  have hxy : (y-x)*(y-(t^2-Q.A-x)) = 0 := by linear_combination h.eq - g.eq
  rcases mul_eq_zero.mp hxy with a | a
  · rw [sub_eq_zero.mp a] at g; exact Or.inl (g.unique h)
  · rw [sub_eq_zero.mp a] at g; exact Or.inr (g.unique h.swap)
