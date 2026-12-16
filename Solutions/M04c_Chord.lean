import Solutions.M04_Interface
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace FixedDLP.Prove2Me.M04c
open FixedDLP FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K]

variable {E : CubicModel K} {r a b u v w y z l c : K}

/-- Coordinates relative to a simple root r, with shifted equation y² = u(u²+au+b). -/
structure Frame (E : CubicModel K) (r a b : K) : Prop where
  a2 : E.a2 = a - 3*r
  a1 : E.a1 = b - 2*a*r + 3*r^2
  a0 : E.a0 = -r^3 + a*r^2 - b*r
  nz : b ≠ 0
  disc : a^2 - 4*b ≠ 0

def rhs (a b u : K) := u * (u^2 + a*u + b)

omit [DecidableEq K] in
lemma negY_eq (E : CubicModel K) (x y : K) : E.curve.toAffine.negY x y = -y := by
  simp [negY, CubicModel.curve]

lemma two_iff (E : CubicModel K) {x y : K} (h : E.curve.toAffine.Nonsingular x y)
    [NeZero (2 : K)] : 2 • Point.some x y h = 0 ↔ y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some]
  simp only [Point.some.injEq, true_and, negY_eq]
  rw [← add_eq_zero_iff_eq_neg, ← two_mul, mul_eq_zero, or_iff_right (NeZero.ne _)]

namespace Frame
variable [NeZero (2 : K)] (A : Frame E r a b)
include A

omit [DecidableEq K] [NeZero (2 : K)] in
lemma ev (u : K) : E.polynomial.eval (u+r) = rhs a b u := by
  simp [CubicModel.polynomial, A.a2, A.a1, A.a0, rhs]
  ring

lemma ns (u y : K) : E.curve.toAffine.Nonsingular (u+r) y ↔ y^2 = rhs a b u := by
  rw [nonsingular_iff, equation_iff]
  simp only [CubicModel.curve, zero_mul, add_zero, sub_zero, A.a2, A.a1, A.a0]
  have h : (u+r)^3 + (a-3*r)*(u+r)^2 + (b-2*a*r+3*r^2)*(u+r) +
      (-r^3 + a*r^2 - b*r) = rhs a b u := by unfold rhs; ring
  rw [h, and_iff_left_iff_imp]
  intro hu
  by_cases hy : y = -y
  · left
    have hy0 := (mul_eq_zero.mp (show 2*y = 0 by linear_combination hy)).resolve_left (NeZero.ne _)
    rw [hy0, rhs, zero_pow (by decide), eq_comm, mul_eq_zero] at hu
    intro hd
    rcases hu with hu | hu
    · subst u
      apply A.nz
      linear_combination -hd
    · have hne : u ≠ 0 := by
        intro h0
        apply A.nz
        simpa [h0] using hu
      have hx : 2*u + a = 0 := by
        apply mul_left_cancel₀ hne
        linear_combination -hd - hu
      apply A.disc
      linear_combination (2*u+a) * hx - 4 * hu
  · exact Or.inr hy

omit [NeZero (2 : K)] in
/-- The first two symmetric functions of the three abscissas determine the
sum. When two abscissas coincide, the second identity gives the tangent slope. -/
lemma chord {h : E.curve.toAffine.Nonsingular (u+r) y}
    {i : E.curve.toAffine.Nonsingular (v+r) z}
    {j : E.curve.toAffine.Nonsingular (w+r) (-(l*w+c))}
    (hy : y = l*u+c) (hz : z = l*v+c)
    (hs : u+v+w = l^2-a) (ht : u*v+u*w+v*w = b-2*l*c) :
    Point.some _ _ h + Point.some _ _ i = Point.some _ _ j := by
  have htang (he : u = v) : 3*u^2+2*a*u+b = 2*y*l := by
    subst v
    linear_combination 2*u * hs - ht - 2*l * hy
  have hn : ¬(u+r = v+r ∧ y = E.curve.toAffine.negY (v+r) z) := by
    rintro ⟨hx, he⟩
    have huv := add_right_cancel hx
    subst v
    have hyz : y = z := hy.trans hz.symm
    rw [← hyz] at he
    apply (nonsingular_iff _ _ |>.mp h).2.elim
    · intro hne
      apply hne
      rw [negY_eq] at he
      simp only [CubicModel.curve, A.a2, A.a1]
      linear_combination -(htang rfl) - l * he
    · exact fun hh => hh he
  have hsl : E.curve.toAffine.slope (u+r) (v+r) y z = l := by
    by_cases he : u+r = v+r
    · have hh := fun e => hn ⟨he,e⟩
      have hh' : y ≠ E.curve.toAffine.negY (u+r) y := by
        have ee := Y_eq_of_Y_ne h.1 i.1 he hh
        exact fun e => hh (by rw [← he, ← ee]; exact e)
      rw [slope_of_Y_ne he hh, div_eq_iff (sub_ne_zero.mpr hh')]
      rw [negY_eq]
      simp only [CubicModel.curve, A.a2, A.a1]
      linear_combination htang (add_right_cancel he)
    · rw [slope_of_X_ne he, div_eq_iff (sub_ne_zero.mpr he)]
      linear_combination hy - hz
  rw [Point.add_some hn, Point.some.injEq]
  rw [hsl, addY, negY_eq]
  simp only [negAddY, addX, CubicModel.curve, A.a2]
  constructor
  · linear_combination -hs
  · linear_combination l * hs - hy

/-- Vieta identities for a chord or a tangent. -/
lemma line (h : E.curve.toAffine.Nonsingular (u+r) y)
    (i : E.curve.toAffine.Nonsingular (v+r) z)
    (hn : ¬ (u = v ∧ y = -z)) :
    ∃ l c w : K, y = l*u+c ∧ z = l*v+c ∧
      u+v+w = l^2-a ∧ u*v+u*w+v*w = b-2*l*c ∧ u*v*w = c^2 ∧
      (-(l*w+c))^2 = rhs a b w := by
  have hu := (A.ns _ _).mp h
  have hv := (A.ns _ _).mp i
  unfold rhs at hu hv
  obtain ⟨l,c,hy,hz,ht⟩ : ∃ l c : K, y = l*u+c ∧ z = l*v+c ∧
      u*v+(u+v)*(l^2-a-u-v) = b-2*l*c := by
    by_cases he : u = v
    · subst v
      have hyz := Y_eq_of_Y_ne h.1 i.1 rfl (by rw [negY_eq]; exact fun h => hn ⟨rfl,h⟩)
      subst z
      have hny : 2*y ≠ 0 := by rw [two_mul, Ne, add_eq_zero_iff_eq_neg]; exact fun h => hn ⟨rfl,h⟩
      let l := (3*u^2+2*a*u+b)/(2*y)
      have hl : l*(2*y) = 3*u^2+2*a*u+b := div_mul_cancel₀ _ hny
      exact ⟨l,y-l*u,by ring,by ring,by linear_combination hl⟩
    · let l := (y-z)/(u-v)
      have hl : l*(u-v) = y-z := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
      refine ⟨l,y-l*u, by ring, by linear_combination hl, ?_⟩
      apply mul_left_cancel₀ (sub_ne_zero.mpr he)
      linear_combination hu - hv + (y+z-l*(u-v)) * hl
  let w := l^2-a-u-v
  have hs : u+v+w = l^2-a := by unfold w; ring
  have ht' : u*v+u*w+v*w = b-2*l*c := by unfold w; linear_combination ht
  have hp : u*v*w = c^2 := by
    linear_combination -hu + (y+l*u+c)*hy - u^2*hs + u*ht'
  refine ⟨l,c,w,hy,hz,hs,ht',hp,?_⟩
  unfold rhs
  linear_combination -w^2*hs + w*ht' - hp

end Frame

end
end FixedDLP.Prove2Me.M04c
