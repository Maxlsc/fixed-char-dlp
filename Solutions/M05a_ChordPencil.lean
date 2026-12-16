import Solutions.M05ab_Geometric
import Solutions.M05a_Divisors
import Solutions.M01.BinaryLogarithms.Formal.BinarySecant.GeoThree
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]

variable [DecidableEq K] {E : CubicModel K}
abbrev pen {F : Type} [Field F] [DecidableEq F] {C : CubicModel F} (P U : C.Point) :=
  chordPencil C P U

structure XY (U : E.Point) (x y : K) : Prop where
  X : pointX U = some x
  Y : pointY U = some y

variable {U V P : E.Point} {x y a b m : K}

theorem xy (h : U ≠ 0) : ∃ x y, XY U x y := by
  cases U with
  | zero => exact (h rfl).elim
  | some x y h => exact ⟨x,y,rfl,rfl⟩

theorem XY.neg (h : XY U x y) : XY (-U) x (-y) :=
  ⟨(xneg U).trans h.X,by rw [yneg,h.Y]; rfl⟩

theorem XY.repr (h : XY U x y) : ∃ h' : E.curve.toAffine.Nonsingular x y,
    U = .some x y h' := by
  cases U with
  | zero => cases h.X
  | some u v h' =>
    obtain rfl := (Option.some.inj h.X : u = x)
    obtain rfl := (Option.some.inj h.Y : v = y)
    exact ⟨_,rfl⟩

theorem XY.eq (h : XY U x y) : y^2 = x^3+E.a2*x^2+E.a1*x+E.a0 := by
  obtain ⟨h',_⟩ := h.repr
  exact affine_eq h'

theorem XY.unique (h : XY U x y) (g : XY V x y) : U = V :=
  extPoint (h.X.trans g.X.symm) (h.Y.trans g.Y.symm)

theorem XY.y_cases (h : XY U x y) (g : XY V x b) : y = b ∨ y = -b :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (h.eq.trans g.eq.symm)

theorem X_fiber (U V : E.Point) :
    pointX U = pointX V ↔ V = U ∨ V = -U := by
  refine ⟨fun e => ?_,by rintro (rfl|rfl); exact rfl; exact (xneg _).symm⟩
  cases U <;> cases V <;> simp only [pointX,Option.some.injEq] at e
  · exact .inl rfl
  · cases e
  · cases e
  rename_i x y h z w g
  subst z
  have u : XY (E := E) (.some x y h) x y := ⟨rfl,rfl⟩
  have v : XY (E := E) (.some x w g) x w := ⟨rfl,rfl⟩
  rcases v.y_cases u with rfl|rfl
  · exact .inl rfl
  · exact .inr (v.unique u.neg)

theorem pen_none (P U : E.Point) : pen P U = none ↔ U = 0 ∨ U = P := by
  cases P <;> cases U <;>
    simp [pen,chordPencil,pointX,Point.zero_def]
  split <;> simp_all

theorem pen_some (h : XY P a b) (g : XY U x y) :
    pen P U = some m ↔
      m*(x-a) = y+b ∧ m*(y-b) = x^2+x*a+a^2+E.a2*(x+a)+E.a1 := by
  obtain ⟨hp,rfl⟩ := h.repr
  obtain ⟨hu,rfl⟩ := g.repr
  by_cases hx : x = a
  · subst x
    rcases g.y_cases h with rfl | rfl
    · simp [pen,chordPencil]
      have hn := (nonsingular_iff _ _).mp hp |>.2
      simp [CubicModel.curve] at hn
      intro he
      rcases hn with hn | hn
      · exact fun e => hn (by linear_combination e)
      · exact (hn (add_eq_zero_iff_eq_neg.mp he.symm)).elim
    · by_cases hy : -b = b
      · have hn := (nonsingular_iff _ _).mp hp |>.2
        simp [CubicModel.curve,hy] at hn
        simp only [pen,chordPencil,ite_eq_left hy,ite_true,reduceCtorEq,false_iff]
        rintro ⟨_,e⟩
        rw [hy,sub_self,mul_zero] at e
        exact hn (by linear_combination e)
      have hn : -2*b ≠ 0 := by rw [neg_mul,two_mul,neg_ne_zero,ne_eq,add_eq_zero_iff_eq_neg]; exact Ne.symm hy
      simp only [pen,chordPencil,ite_true,ite_eq_right hy,Option.some.injEq,sub_self,mul_zero,
        neg_add_cancel,true_and,eq_comm (a := _ / _),eq_div_iff hn]
      constructor <;> intro he <;> linear_combination he
  · simp only [pen,chordPencil,ite_eq_right hx,Option.some.injEq]
    rw [eq_comm,eq_div_iff (sub_ne_zero.mpr hx)]
    refine ⟨fun he => ⟨he,?_⟩,And.left⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination (y-b)*he + g.eq - h.eq

theorem pen_exists (_hp : XY P a b) (hu : XY U x y) (hn : U ≠ P) :
    ∃ m, pen P U = some m := by
  have nz : U ≠ 0 := by intro e; have hx := hu.X; rw [e] at hx; cases hx
  exact Option.ne_none_iff_exists'.mp (mt (pen_none _ _).mp (not_or.mpr ⟨nz,hn⟩))

theorem pen_sub (hp : XY P a b) (hu : XY U x y) (he : pen P U = some m) :
    let z := m^2-E.a2-x-a
    XY (U-P) z (-y-m*(z-x)) := by
  obtain ⟨hp',rfl⟩ := hp.repr
  obtain ⟨hu',rfl⟩ := hu.repr
  have hn : ¬(x = a ∧ y = b) := by
    rintro ⟨rfl,rfl⟩
    simp [pen,chordPencil] at he
  have hs : E.curve.toAffine.slope x a y (E.curve.toAffine.negY a b) = m := by
    by_cases hx : x = a
    · subst x
      have hne : y ≠ b := fun e => hn ⟨rfl,e⟩
      have eh := (hu.y_cases hp).resolve_left hne
      rw [slope_of_Y_ne rfl (by simpa [negY,CubicModel.curve] using hne)]
      simp [pen,chordPencil,hne] at he
      simp only [CubicModel.curve,negY,zero_mul,sub_zero,eh,neg_neg]
      rw [show -b-b = -2*b by ring,neg_mul]; exact he
    · rw [slope_of_X_ne hx]
      simpa [pen,chordPencil,hx,CubicModel.curve,negY,sub_neg_eq_add] using he
  rw [sub_eq_add_neg (Point.some x y hu'),Point.neg_some,Point.add_some (by simpa [negY,CubicModel.curve] using hn)]
  subst m
  constructor <;> simp [pointX,pointY,addY,negAddY,addX,negY,CubicModel.curve]; ring

theorem pen_mate (P U : E.Point) : pen P (P-U) = pen P U := by
  by_cases h : P = 0
  · subst P; rw [zero_sub]; exact xneg _
  obtain ⟨a,b,hp⟩ := xy h
  cases e : pen P U with
  | none => rw [pen_none] at e ⊢; rcases e with rfl|rfl <;> simp
  | some m =>
    obtain ⟨x,y,hu⟩ := xy (show U ≠ 0 by rintro rfl; rw [(pen_none _ _).mpr (.inl rfl)] at e; cases e)
    have hv := (pen_sub hp hu e).neg
    rw [neg_sub] at hv
    obtain ⟨h₁,h₂⟩ := (pen_some hp hu).mp e
    apply (pen_some hp hv).mpr
    constructor
    · linear_combination h₁
    · linear_combination h₂

theorem pen_fiber (P U V : E.Point) : pen P U = pen P V ↔ U = V ∨ U+V = P := by
  by_cases h : P = 0
  · subst P
    change pointX U = pointX V ↔ _
    rw [X_fiber,add_comm,add_eq_zero_iff_eq_neg,eq_comm (a := V)]
  obtain ⟨a,b,hp⟩ := xy h
  refine ⟨fun e => ?_,?_⟩
  · cases he : pen P V with
    | none =>
      have hu := (pen_none _ _).mp (e.trans he)
      rw [pen_none] at he
      rcases hu with rfl|rfl <;> rcases he with rfl|rfl <;> simp
    | some m =>
      replace e := e.trans he
      obtain ⟨x,y,hu⟩ := xy (show U ≠ 0 by rintro rfl; rw [(pen_none _ _).mpr (.inl rfl)] at e; cases e)
      obtain ⟨z,w,hv⟩ := xy (show V ≠ 0 by rintro rfl; rw [(pen_none _ _).mpr (.inl rfl)] at he; cases he)
      obtain ⟨h₁,h₂⟩ := (pen_some hp hu).mp e
      obtain ⟨h₃,h₄⟩ := (pen_some hp hv).mp he
      have hx : (z-x)*(z-(m^2-E.a2-x-a)) = 0 := by
        linear_combination m*h₁ + h₂ - m*h₃ - h₄
      rcases mul_eq_zero.mp hx with r|r
      · obtain rfl := sub_eq_zero.mp r
        have : w = y := by linear_combination h₁ - h₃
        subst w
        exact Or.inl (hu.unique hv)
      · obtain rfl := sub_eq_zero.mp r
        have hh := (pen_sub hp hu e).neg
        rw [neg_sub] at hh
        have : w = -(-y-m*(m^2-E.a2-x-a-x)) := by linear_combination h₁ - h₃
        subst w
        exact Or.inr (by rw [hv.unique hh,add_sub_cancel])
  · rintro (rfl|e)
    · rfl
    · rw [show V = P-U by rw [← e]; abel,pen_mate]

theorem pen_map [DecidableEq k] {C : CubicModel k} (ρ : k →+* K)
    (h2 : E.a2 = ρ C.a2) (h1 : E.a1 = ρ C.a1) (f : C.Point → E.Point)
    (hx : ∀ U, pointX (f U) = (pointX U).map ρ)
    (hy : ∀ U, pointY (f U) = (pointY U).map ρ) (P U : C.Point) :
    pen (f P) (f U) = (pen P U).map ρ := by
  have hz : f 0 = 0 := extPoint (hx 0) (hy 0)
  cases P with
  | zero => rw [← Point.zero_def,hz]; exact hx _
  | some a b h =>
    have hp : XY (f (.some a b h)) (ρ a) (ρ b) := ⟨hx _,hy _⟩
    obtain ⟨_,ep⟩ := hp.repr
    rw [ep]
    cases U with
    | zero => rw [← Point.zero_def,hz]; rfl
    | some x y g =>
      have hu : XY (f (.some x y g)) (ρ x) (ρ y) := ⟨hx _,hy _⟩
      obtain ⟨_,eu⟩ := hu.repr
      rw [eu]
      by_cases he : x = a <;> by_cases hf : y = b <;>
        simp [pen,chordPencil,ρ.injective.eq_iff,he,hf,h1,h2,map_ofNat]

