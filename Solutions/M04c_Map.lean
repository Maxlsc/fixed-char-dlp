import Solutions.M04c_Chord
namespace FixedDLP.Prove2Me.M04c
open FixedDLP FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K]

variable [NeZero (2 : K)] {E D : CubicModel K} {r a b s d e t u v w y z l c : K}

def fx (a b d u : K) := (u^2+a*u+b)/(u*d^2)
def fy (b d u y : K) := y*(u^2-b)/(u^2*d^3)

/-- A two-isogeny in shifted coordinates. The scale d is 1 for the quotient
and 2 for its dual. Scaling both frames by the twist parameter preserves this form. -/
structure Step (E D : CubicModel K) (r a b s e t d : K) : Prop where
  src : Frame E r a b
  dst : Frame D s e t
  scale : d ≠ 0
  ha : e = -2*a/d^2
  hb : t = (a^2-4*b)/d^4

namespace Step
variable (S : Step E D r a b s e t d)
include S

lemma liftNS (h : E.curve.toAffine.Nonsingular (u+r) y) (hu : u ≠ 0) :
    D.curve.toAffine.Nonsingular (fx a b d u+s) (fy b d u y) := by
  have hy := (S.src.ns _ _).mp h
  rw [S.dst.ns, fy, div_pow, mul_pow, hy, S.ha, S.hb]
  unfold fx rhs
  have := S.scale
  field_simp
  ring

def act : E.Point → D.Point
  | .zero => 0
  | .some x y h => if hx : x-r = 0 then 0 else
      Point.some _ _ (S.liftNS (u := x-r) (by rwa [sub_add_cancel]) hx)

lemma act_eq (h : E.curve.toAffine.Nonsingular (u+r) y) (hu : u ≠ 0) :
    S.act (.some _ _ h) = Point.some _ _ (S.liftNS h hu) := by
  simp only [act, add_sub_cancel_right, dite_eq_right hu]

lemma act_zeroX (h : E.curve.toAffine.Nonsingular (0+r) y) :
    S.act (.some _ _ h) = 0 := by simp [act]

lemma act_opposite (h : E.curve.toAffine.Nonsingular (u+r) y)
    (i : E.curve.toAffine.Nonsingular (v+r) z)
    (hu : u ≠ 0) (hv : v ≠ 0) (hb : b = u*v)
    (hy : y = l*u) (hz : z = l*v) :
    S.act (.some _ _ h) = -S.act (.some _ _ i) := by
  rw [S.act_eq h hu, S.act_eq i hv, Point.neg_some, Point.some.injEq, negY_eq, hy, hz, hb]
  have := S.scale
  unfold fx fy
  constructor <;> field_simp <;> ring

/-- A line with nonzero intercept c maps to a chord of slope (l - b/c)/d.
If c vanishes, one of the three points lies in the kernel. -/
lemma act_line (h : E.curve.toAffine.Nonsingular (u+r) y)
    (i : E.curve.toAffine.Nonsingular (v+r) z)
    (j : E.curve.toAffine.Nonsingular (w+r) (-(l*w+c)))
    (hy : y = l*u+c) (hz : z = l*v+c) (hs : u+v+w = l^2-a)
    (ht : u*v+u*w+v*w = b-2*l*c) (hp : u*v*w = c^2) :
    S.act (.some _ _ h) + S.act (.some _ _ i) = S.act (.some _ _ j) := by
  by_cases hc : c = 0
  · subst c
    simp only [add_zero, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_eq_zero] at hy hz ht hp
    have hn := S.src.nz
    rcases hp with (rfl | rfl) | rfl
    · simp only [zero_mul, zero_add] at ht
      have hh := mul_ne_zero_iff.mp (ht.symm ▸ hn : v*w ≠ 0)
      rw [S.act_zeroX h, zero_add, S.act_eq i hh.1, S.act_eq j hh.2, Point.some.injEq, hz, ← ht]
      have := S.scale
      unfold fx fy
      obtain ⟨h1,h2⟩ := hh
      constructor <;> field_simp <;> ring
    · simp only [mul_zero, zero_mul, zero_add, add_zero] at ht
      have hh := mul_ne_zero_iff.mp (ht.symm ▸ hn : u*w ≠ 0)
      rw [S.act_zeroX i, add_zero, S.act_eq h hh.1, S.act_eq j hh.2, Point.some.injEq, hy, ← ht]
      have := S.scale
      unfold fx fy
      obtain ⟨h1,h2⟩ := hh
      constructor <;> field_simp <;> ring
    · simp only [mul_zero, add_zero] at ht
      have hh := mul_ne_zero_iff.mp (ht.symm ▸ hn : u*v ≠ 0)
      rw [S.act_zeroX j, add_eq_zero_iff_eq_neg]
      exact S.act_opposite h i hh.1 hh.2 ht.symm hy hz
  have hne := mul_ne_zero_iff.mp (hp.symm ▸ pow_ne_zero 2 hc : u*v*w ≠ 0)
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hne.1
  have hw := hne.2
  have hd := S.scale
  let L := (l-b/c)/d
  let B := (c-a*l+b*l^2/c)/d^3
  have trans (x : K) (hx : x ≠ 0) (H : (l*x+c)^2 = rhs a b x) :
      fy b d x (l*x+c) = L * fx a b d x + B := by
    unfold L B fy fx
    unfold rhs at H
    field_simp
    linear_combination -b * H
  have hu' := trans u hu (hy ▸ (S.src.ns _ _).mp h)
  have hv' := trans v hv (hz ▸ (S.src.ns _ _).mp i)
  have hw' := trans w hw (by simpa only [neg_sq] using (S.src.ns _ _).mp j)
  have hw'' : fy b d w (-(l*w+c)) = -(L * fx a b d w + B) := by
    rw [← hw']; unfold fy; ring
  rw [S.act_eq h hu, S.act_eq i hv, S.act_eq j hw]
  have hj := S.liftNS j hw
  rw [hw''] at hj
  refine (S.dst.chord (j := hj) (by rw [hy,hu']) (by rw [hz,hv']) ?_ ?_).trans
    (by rw [Point.some.injEq]; exact ⟨rfl,hw''.symm⟩)
  all_goals
    have ha : a = l^2-u-v-w := by linear_combination hs
    have hb : b = u*v+u*w+v*w+2*l*c := by linear_combination -ht
    have he : w = c^2/(u*v) := by rw [eq_div_iff hne.1, mul_comm, hp]
    unfold L fx
    try unfold B
    simp only [S.ha, S.hb, ha, hb, he]
    field_simp
    ring

lemma act_add (P Q : E.Point) : S.act (P+Q) = S.act P + S.act Q := by
  cases P with
  | zero => rw [← Point.zero_def, zero_add]; exact (zero_add _).symm
  | some x y h =>
    cases Q with
    | zero => rw [← Point.zero_def, add_zero]; exact (add_zero _).symm
    | some x' z i =>
      obtain ⟨u,rfl⟩ : ∃ u, x = u+r := ⟨x-r,(sub_add_cancel _ _).symm⟩
      obtain ⟨v,rfl⟩ : ∃ v, x' = v+r := ⟨x'-r,(sub_add_cancel _ _).symm⟩
      by_cases hn : u = v ∧ y = -z
      · obtain ⟨rfl,rfl⟩ := hn
        rw [Point.add_of_Y_eq rfl (negY_eq E _ _).symm]
        change 0 = _
        by_cases hu : u = 0
        · subst u; rw [S.act_zeroX h, S.act_zeroX i, add_zero]
        rw [S.act_eq h hu, S.act_eq i hu, eq_comm, add_eq_zero_iff_eq_neg,
          Point.neg_some, Point.some.injEq, negY_eq]
        exact ⟨rfl, by unfold fy; ring⟩
      obtain ⟨l,c,w,hy,hz,hs,ht,hp,hw⟩ := S.src.line h i hn
      have j := (S.src.ns _ _).mpr hw
      rw [S.src.chord (j := j) hy hz hs ht]
      exact (S.act_line h i j hy hz hs ht hp).symm

def hom : E.Point →+ D.Point where
  toFun := S.act
  map_zero' := rfl
  map_add' := S.act_add

end Step

end
end FixedDLP.Prove2Me.M04c
