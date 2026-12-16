import Solutions.M05a_Samples
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]

variable [DecidableEq k] [DecidableEq K]

def wx {W : WeierstrassCurve k} : W.toAffine.Point → Option k
  | .zero => none
  | .some x _ _ => some x

def wy {W : WeierstrassCurve k} : W.toAffine.Point → Option k
  | .zero => none
  | .some _ y _ => some y

theorem transport (W : WeierstrassCurve k) (V : WeierstrassCurve K)
    (ρ : k →+* K) (he : W.map ρ = V) :
    ∃ m : W.toAffine.Point →+ V.toAffine.Point, Function.Injective m ∧
      (∀ U, wx (m U) = (wx U).map ρ) ∧ (∀ U, wy (m U) = (wy U).map ρ) ∧
      (∀ U, U ∈ m.range ↔ wx U ∈ Set.range (Option.map ρ) ∧ wy U ∈ Set.range (Option.map ρ)) := by
  subst V
  let m : W.toAffine.Point →+ (W.map ρ).toAffine.Point :=
    { toFun := Point.mapAlong ρ ρ.injective
      map_zero' := rfl
      map_add' := Point.mapAlong_add ρ ρ.injective }
  have hx (U) : wx (m U) = (wx U).map ρ := by cases U <;> rfl
  have hy (U) : wy (m U) = (wy U).map ρ := by cases U <;> rfl
  refine ⟨m,Point.mapAlong_injective ρ ρ.injective,hx,hy,fun U => ⟨?_,?_⟩⟩
  · rintro ⟨V,rfl⟩; exact ⟨⟨_,(hx V).symm⟩,⟨_,(hy V).symm⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    cases U with
    | zero => exact ⟨0,rfl⟩
    | some x y h =>
      cases a with
      | none => cases ha
      | some a =>
        cases b with
        | none => cases hb
        | some b =>
          obtain rfl := (Option.some.inj ha : ρ a = x)
          obtain rfl := (Option.some.inj hb : ρ b = y)
          exact ⟨.some _ _ ((Affine.map_nonsingular W.toAffine ρ.injective a b).mp h),rfl⟩

theorem scale (W V : WeierstrassCurve K) (u : Kˣ)
    (he : (⟨u,0,0,0⟩ : VariableChange K) • W = V) :
    ∃ m : V.toAffine.Point ≃+ W.toAffine.Point,
      (∀ U, wx (m U) = (wx U).map (fun x => (u : K)^2 * x)) ∧
      (∀ U, wy (m U) = (wy U).map (fun y => (u : K)^3 * y)) := by
  subst V
  refine ⟨Point.addEquivVariableChange W _,?_,?_⟩ <;> intro U <;>
    cases U <;> simp [Point.coe_addEquivVariableChange,wx,wy,← Point.zero_def]

theorem extPoint {E : CubicModel K} {U V : E.Point}
    (hx : pointX U = pointX V) (hy : pointY U = pointY V) : U = V := by
  cases U <;> cases V <;> simp_all [pointX,pointY]

theorem xneg {E : CubicModel K} (U : E.Point) : pointX (-U) = pointX U := by
  cases U <;> rfl

theorem yneg {E : CubicModel K} (U : E.Point) : pointY (-U) = (pointY U).map Neg.neg := by
  cases U with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    simp [pointY,negY,CubicModel.curve]

theorem base (E : CubicModel k) (D : CubicModel K) (ρ : k →+* K) (he : E.map ρ = D) :
    ∃ m : E.Point →+ D.Point, Function.Injective m ∧
      (∀ U, pointX (m U) = (pointX U).map ρ) ∧ (∀ U, pointY (m U) = (pointY U).map ρ) ∧
      (∀ U, U ∈ m.range ↔ pointX U ∈ Set.range (Option.map ρ) ∧ pointY U ∈ Set.range (Option.map ρ)) := by
  obtain ⟨m,mi,mx,my,mr⟩ := transport E.curve D.curve ρ (by
    subst D; simp [CubicModel.curve,CubicModel.map,WeierstrassCurve.map])
  have x {L : Type} [Field L] {A : CubicModel L} (U : A.Point) : wx U = pointX U := by cases U <;> rfl
  have y {L : Type} [Field L] {A : CubicModel L} (U : A.Point) : wy U = pointY U := by cases U <;> rfl
  exact ⟨m,mi,by simpa only [x] using mx,by simpa only [y] using my, by simpa only [x,y] using mr⟩

theorem untwist (E : CubicModel k) (ρ : k →+* K) {η : k} {u : K} (hu : u ≠ 0) (hs : u^2 = ρ η) :
    ∃ m : ((E.twist η).map ρ).Point ≃+ (E.map ρ).Point,
      (∀ U, pointX (m U) = (pointX U).map (fun x => x / ρ η)) ∧
      (∀ U, pointY (m U) = (pointY U).map (fun y => y / (ρ η * u))) := by
  let v := (Units.mk0 u hu)⁻¹
  have he : (⟨v,0,0,0⟩ : VariableChange K) • (E.map ρ).curve = ((E.twist η).map ρ).curve := by
    apply WeierstrassCurve.ext <;>
      simp [v,variableChange_def,CubicModel.curve,CubicModel.map,CubicModel.twist,← hs] <;> (left; ring)
  obtain ⟨m,hx,hy⟩ := scale _ _ v he
  have x {A : CubicModel K} (U : A.Point) : wx U = pointX U := by cases U <;> rfl
  have y {A : CubicModel K} (U : A.Point) : wy U = pointY U := by cases U <;> rfl
  refine ⟨m,?_,?_⟩
  · intro U
    rw [← x,hx,x]
    congr 1; funext z; simp [v,div_eq_mul_inv,hs,mul_comm]
  · intro U
    rw [← y,hy,y]
    congr 1; funext z; simp [v,div_eq_mul_inv,← hs,pow_succ]; ring
