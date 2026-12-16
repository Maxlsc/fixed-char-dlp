import Solutions.M04c_Map
namespace FixedDLP.Prove2Me.M04c
open FixedDLP FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K]

variable [NeZero (2 : K)] {E D : CubicModel K} {r a b s d e t u v w y z l c η : K}

namespace Frame
variable (A : Frame E r a b)
include A
def rootPt : E.Point := .some _ _ ((A.ns 0 0).mpr (by simp [rhs]))

lemma root_ne : A.rootPt ≠ 0 := Point.some_ne_zero _
lemma root_two : 2 • A.rootPt = 0 := (two_iff E _).mpr rfl

omit [DecidableEq K] [NeZero (2 : K)] in
lemma twist (hη : η ≠ 0) : Frame (E.twist η) (η*r) (η*a) (η^2*b) := by
  constructor
  · simp only [CubicModel.twist, A.a2]; ring
  · simp only [CubicModel.twist, A.a1]; ring
  · simp only [CubicModel.twist, A.a0]; ring
  · exact mul_ne_zero (pow_ne_zero _ hη) A.nz
  · rw [show (η*a)^2-4*(η^2*b) = η^2*(a^2-4*b) by ring]
    exact mul_ne_zero (pow_ne_zero _ hη) A.disc

end Frame

namespace Step
variable (S : Step E D r a b s e t d)
include S

omit [DecidableEq K] [NeZero (2 : K)] in
lemma twist (hη : η ≠ 0) : Step (E.twist η) (D.twist η) (η*r) (η*a) (η^2*b)
    (η*s) (η*e) (η^2*t) d :=
  ⟨S.src.twist hη,S.dst.twist hη,S.scale,by rw [S.ha]; ring,by rw [S.hb]; ring⟩

lemma ker (P : E.Point) : S.hom P = 0 ↔ P = 0 ∨ P = S.src.rootPt := by
  cases P with
  | zero => exact iff_of_true rfl (.inl rfl)
  | some x y h =>
    obtain ⟨u,rfl⟩ : ∃ u, x = u+r := ⟨x-r,(sub_add_cancel _ _).symm⟩
    change S.act (.some _ _ h) = 0 ↔ _
    rw [or_iff_right (Point.some_ne_zero _), Frame.rootPt, Point.some.injEq]
    by_cases hu : u = 0
    · subst u
      have hy := (S.src.ns _ _).mp h
      simp [rhs] at hy
      exact iff_of_true (S.act_zeroX h) ⟨rfl,hy⟩
    · rw [S.act_eq h hu]
      simp [Point.some_ne_zero, hu]

lemma fx_ne (h : E.curve.toAffine.Nonsingular (u+r) y) (hy : y ≠ 0) :
    u ≠ 0 ∧ fx a b d u ≠ 0 := by
  have hh := (S.src.ns _ _).mp h
  have hh' := mul_ne_zero_iff.mp (show u*(u^2+a*u+b) ≠ 0 by
    rw [← rhs, ← hh]; exact pow_ne_zero _ hy)
  exact ⟨hh'.1, div_ne_zero hh'.2 (mul_ne_zero hh'.1 (pow_ne_zero _ S.scale))⟩

/-- Two steps whose scales multiply to 2 give doubling, including the kernel. -/
lemma comp (T : Step D E s e t r a b c) (hd : d*c = 2) (P : E.Point) :
    T.hom (S.hom P) = 2 • P := by
  cases P with
  | zero => rw [← Point.zero_def, map_zero, map_zero, smul_zero]
  | some x y h =>
    obtain ⟨u,rfl⟩ : ∃ u, x = u+r := ⟨x-r,(sub_add_cancel _ _).symm⟩
    change T.act (S.act (.some _ _ h)) = _
    have H := (S.src.ns _ _).mp h
    by_cases hy : y = 0
    · rw [(two_iff E h).mpr hy]
      by_cases hu : u = 0
      · subst u; rw [S.act_zeroX h]; rfl
      have hz : fx a b d u = 0 := by
        unfold rhs at H
        rw [hy, zero_pow (by decide : 2 ≠ 0)] at H
        simp [fx,(mul_eq_zero.mp H.symm).resolve_left hu]
      rw [S.act_eq h hu]
      simp [act, hz]
    obtain ⟨hu,hx⟩ := S.fx_ne h hy
    have hn : y ≠ E.curve.toAffine.negY (u+r) y := by
      rw [negY_eq, Ne, ← add_eq_zero_iff_eq_neg, ← two_mul]
      exact mul_ne_zero (NeZero.ne _) hy
    have hl : E.curve.toAffine.slope (u+r) (u+r) y y =
        (3*u^2+2*a*u+b)/(2*y) := by
      rw [slope_of_Y_ne rfl hn, negY_eq]
      simp only [CubicModel.curve, S.src.a2, S.src.a1]
      ring
    rw [S.act_eq h hu, T.act_eq _ hx, two_nsmul, Point.add_self_of_Y_ne hn, Point.some.injEq,
      hl, addY, negY_eq]
    have hn2 := NeZero.ne (2 : K)
    have hd0 := S.scale
    have hc : c = 2/d := by rw [eq_div_iff hd0,mul_comm,hd]
    have hb : b = y^2/u - u^2 - a*u := by
      unfold rhs at H
      rw [H, mul_div_cancel_left₀ _ hu]; ring
    simp only [addX, negAddY, CubicModel.curve, S.src.a2, S.ha, S.hb, hc, fx, fy]
    have he : u^2+a*u+b = y^2/u := by rw [hb]; ring
    rw [he]
    simp only [hb]
    constructor <;> field_simp <;> ring

end Step

def ascended (a b : K) : CubicModel K := ⟨-2*a,a^2-4*b,0⟩

namespace Frame
variable (A : Frame E r a b)
include A

omit [DecidableEq K] in
lemma higher : Frame (ascended a b) 0 (-2*a) (a^2-4*b) := by
  refine ⟨by simp [ascended], by simp [ascended], by simp [ascended], A.disc, ?_⟩
  rw [show (-2*a)^2 - 4*(a^2-4*b) = 2^4*b by ring]
  exact mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) A.nz

omit [DecidableEq K] in
lemma up : Step E (ascended a b) r a b 0 (-2*a) (a^2-4*b) 1 :=
  ⟨A,A.higher,one_ne_zero,by simp,by simp⟩

omit [DecidableEq K] in
lemma down : Step (ascended a b) E 0 (-2*a) (a^2-4*b) r a b 2 :=
  ⟨A.higher,A,NeZero.ne _,by field_simp,by field_simp; ring⟩

lemma square_of_half {P : E.Point} (hp : 2 • P = A.rootPt) : ∃ u, b = u^2 := by
  have h2 : 2 • P ≠ 0 := hp.symm ▸ A.root_ne
  have hq : 2 • A.up.hom P = 0 := by
    rw [← map_nsmul, hp]
    exact (A.up.ker _).mpr (.inr rfl)
  cases P with
  | zero => exact False.elim (h2 (by rw [← Point.zero_def, smul_zero]))
  | some x y h =>
    obtain ⟨u,rfl⟩ : ∃ u, x = u+r := ⟨x-r,(sub_add_cancel _ _).symm⟩
    have hy := mt (two_iff E h).mpr h2
    have hu := (A.up.fx_ne h hy).1
    change 2 • A.up.act (.some _ _ h) = 0 at hq
    rw [A.up.act_eq h hu, two_iff (ascended a b),fy,div_eq_zero_iff] at hq
    have he := hq.resolve_right (by simp [hu])
    exact ⟨u,(sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hy)).symm⟩
end Frame

end
end FixedDLP.Prove2Me.M04c
