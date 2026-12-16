import Solutions.M05a_Covers
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]
open BinarySecant.Dual Matrix

/- Adapted from BinarySecant.DualSlice and DualPlane (MIT, kzoacn/binary-logarithms).
Use the alternating determinant on directions in odd characteristic. -/
private theorem span₂ {x y : Option K} (h : x ≠ y) (w : V K) :
    ∃ a b : K, w = a • vector x + b • vector y := by
  cases x <;> cases y
  · contradiction
  · rename_i y
    exact ⟨w.1-w.2*y,w.2,by ext <;> simp [vector]⟩
  · rename_i x
    exact ⟨w.2,w.1-w.2*x,by ext <;> simp [vector]⟩
  · rename_i x y
    have hn : x-y ≠ 0 := sub_ne_zero.mpr (mt (congrArg some) h)
    exact ⟨(w.1-w.2*y)/(x-y),(w.2*x-w.1)/(x-y),by ext <;> simp [vector] <;> field_simp <;> ring⟩

theorem bil_ne (F : Mat K ≃ₗ[K] Mat K) (x y : Option K) :
    (bil x y).comp F.toLinearMap ≠ 0 := by
  let opp : Option K → Option K := fun z => if z.isSome then none else some 0
  have hn (x) : opp x ≠ x := by cases x <;> simp [opp]
  obtain ⟨Z,he⟩ := F.surjective (vecMulVec (line (opp x)) (line (opp y)))
  intro e
  have g : bil x y (F Z) = 0 := LinearMap.congr_fun e Z
  rw [he,bil_rank] at g
  exact g.elim (hn _) (hn _)

section
variable {l : M K →ₗ[K] K} {a b i j u v : Option K}

private theorem ruling_one (hi : l (point a i) = 0) (hj : l (point a j) = 0)
    (hne : i ≠ j) (x : Option K) : l (point a x) = 0 := by
  obtain ⟨c,d,he⟩ := span₂ hne (vector x)
  let f := l.comp (fixedLeft (vector a))
  change f (vector x) = 0
  rw [he,map_add,map_smul,map_smul,show f (vector i) = 0 from hi,
    show f (vector j) = 0 from hj,smul_zero,smul_zero,add_zero]

private theorem ruling_two (hi : l (point i b) = 0) (hj : l (point j b) = 0)
    (hne : i ≠ j) (x : Option K) : l (point x b) = 0 := by
  obtain ⟨c,d,he⟩ := span₂ hne (vector x)
  let f := l.comp (fixedRight (vector b))
  change f (vector x) = 0
  rw [he,map_add,map_smul,map_smul,show f (vector i) = 0 from hi,
    show f (vector j) = 0 from hj,smul_zero,smul_zero,add_zero]

private theorem union_of_rulings (hn : l ≠ 0)
    (hi : l (point a i) = 0) (hj : l (point a j) = 0)
    (hu : l (point u b) = 0) (hv : l (point v b) = 0)
    (hr : i ≠ j ∨ u ≠ v)
    (hr₁ : i ≠ b ∨ j ≠ b) (hr₂ : u ≠ a ∨ v ≠ a)
    (x y : Option K) : l (point x y) = 0 ↔ a = x ∨ b = y := by
  have cross : l (point a b) = 0 :=
    hr.elim (fun h => ruling_one hi hj h b) (fun h => ruling_two hu hv h a)
  have h₁ : ∀ z, l (point a z) = 0 :=
    hr₁.elim (fun h => ruling_one hi cross h) (fun h => ruling_one hj cross h)
  have h₂ : ∀ z, l (point z b) = 0 :=
    hr₂.elim (fun h => ruling_two hu cross h) (fun h => ruling_two hv cross h)
  constructor
  · intro h
    by_cases hx : a = x
    · exact Or.inl hx
    right
    by_contra hy
    have h₃ := ruling_one (h₂ x) h hy
    exact hn (point_ext fun w z => ruling_two (h₁ z) (h₃ z) hx w)
  · rintro (rfl|rfl)
    · exact h₁ _
    · exact h₂ _


end
variable {G : Type} [AddCommGroup G] 
    {C : Chart G K} {F : Mat K ≃ₗ[K] Mat K} {r : G}

private theorem slice_of_sums {l : M K →ₗ[K] K}
    (hl : l ≠ 0) (hA : C.A + C.A ≠ 0) (hp : C.A ≠ r+r) (hm : C.A ≠ -(r+r))
    (hr : 4 • r ≠ 0)
    (p u q v : G) (hpu : p+u = C.b+C.A) (hqv : q+v = C.b-C.A)
    (hpq : p+q = C.b-(r+r)) (huv : u+v = C.b+(r+r))
    (h₁ : l (C.j p) = 0) (h₂ : l (C.j u) = 0)
    (h₃ : l (C.j q) = 0) (h₄ : l (C.j v) = 0)
    (x y : Option K) :
    l (point x y) = 0 ↔ C.u p = x ∨ C.v q = y := by
  have he : C.b+C.A ≠ C.b-C.A := by
    rw [sub_eq_add_neg,ne_eq,add_right_inj,← add_eq_zero_iff_eq_neg]
    exact hA
  have hi : p+q ≠ C.b+C.A := by
    rw [hpq,sub_eq_add_neg,ne_eq,add_right_inj]
    exact hm.symm
  have hj : u+v ≠ C.b+C.A := by
    rw [huv,ne_eq,add_right_inj]
    exact hp.symm
  have hk : p+q ≠ C.b-C.A := by
    rw [hpq,ne_eq,sub_right_inj]
    exact hp.symm
  have hw : u+v ≠ C.b-C.A := by
    rw [huv,sub_eq_add_neg,ne_eq,add_right_inj]
    exact fun h => hm ((congrArg Neg.neg h).trans (neg_neg _)).symm
  have hpn : p ≠ u ∨ q ≠ v := by
    by_cases ht : p=u
    · right
      intro hq
      have hh : p+q = u+v := by rw [ht,hq]
      rw [hpq,huv,sub_eq_add_neg,add_right_inj] at hh
      apply hr
      rw [show (4:ℕ) • r = r+r+(r+r) by abel,add_eq_zero_iff_eq_neg]
      exact hh.symm
    · exact Or.inl ht
  have hqn (h : p = q) : u ≠ v := by
    intro h'
    apply he
    rw [← hpu,← hqv,h,h']
  have ha : C.u p = C.u u := (C.plus _ _).mpr (Or.inr hpu)
  have hb : C.v q = C.v v := (C.minus _ _).mpr (Or.inr hqv)
  rw [Chart.j,← ha] at h₂
  rw [Chart.j,← hb] at h₄
  refine union_of_rulings (a:=C.u p) (b:=C.v q) hl h₁ h₂ h₃ h₄ ?_ ?_ ?_ x y
  · rw [ne_eq,ne_eq,C.minus,C.plus,hpu,hqv,or_iff_left he,or_iff_left he.symm]
    exact hpn
  · by_cases h : C.v p = C.v q
    · have h' := ((C.minus _ _).mp h).resolve_right hk
      right
      rw [hb,ne_eq,C.minus]
      exact not_or.mpr ⟨hqn h',hw⟩
    · exact Or.inl h
  · by_cases h : C.u q = C.u p
    · have h' := ((C.plus _ _).mp h.symm).resolve_right hi
      right
      intro h''
      exact hqn h' (((C.plus _ _).mp (ha.symm.trans h''.symm)).resolve_right hj)
    · exact Or.inl h

/-- The pullback of the evaluation zero test is the union of the two
indicated affine or projective ruling conditions. -/
theorem Displays.detects (H : Displays C r F)
    (hA : C.A + C.A ≠ 0) (hp : C.A ≠ r+r) (hm : C.A ≠ -(r+r))
    (hr : 4 • r ≠ 0) (x y : Option K) (t : G) :
    bil (C.h t) (C.h (t-C.A)) (F (point x y)) = 0 ↔
      C.u (t-r) = x ∨ C.v (C.b-t-r) = y := by
  let l := (bil (C.h t) (C.h (t-C.A))).comp F.toLinearMap
  have zero (w : G) : l (C.j w) = 0 ↔
      C.h (w+r) = C.h t ∨ C.h (w-r) = C.h (t-C.A) := H.test _ _ w
  refine slice_of_sums (l:=l) (bil_ne F _ _) hA hp hm hr
    (t-r) (C.b+C.A-t+r) (C.b-t-r) (t-C.A+r)
    (by abel) (by abel) (by abel) (by abel)
    ((zero _).mpr ?_) ((zero _).mpr ?_) ((zero _).mpr ?_) ((zero _).mpr ?_) x y
  · exact Or.inl (by rw [sub_add_cancel])
  · exact Or.inr ((C.middle _ _).mpr (Or.inr (by abel)))
  · exact Or.inl ((C.middle _ _).mpr (Or.inr (by abel)))
  · exact Or.inr (by rw [add_sub_cancel_right])


