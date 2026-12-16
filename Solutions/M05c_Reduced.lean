import Solutions.M05c_Rows

namespace FixedDLP.Prove2Me.M05c
open FixedDLP
open FixedPrimeDLP (Word)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h} {G : CurvePackage I}
local notation "q" => auxiliaryQ p n
local notation "L" => roughPart p n
local notation "R" => ZMod (roughPart p n)
local notation "S" => ZMod (roughPart p n ^ 2)
local notation "K" => G.fiber.k
local notation "D₀" => Option G.fiber.k

variable (BP : BilinearQuarticPresentation G)
local notation "C" => BP.pres

open Matrix

variable (P : ParameterFacts p n) (U : PrecisionLift p n) (s : CircleSolution BP.pres)

include P U in
theorem boundary_term (r : T0Nonzero G) (a : D₀ × D₀) (t : T1 G) :
    (mult C r a (z C t):R) * s.point (z C t) =
      reduce L (wt C a) * (reduce L (mat C r a (z C t)) * s.point (z C t)) +
      ((if a.1 = v C (t+r.val) then boundaryValue C s t else 0) +
        (if a.2 = v C (t-r.val) then boundaryValue C s t else 0)) := by
  have he : reduce L ((q:S)+1)⁻¹ * s.point (z C t) =
      s.point (z C t) - boundaryValue C s t := by
    apply ((rho_unit P).map (reduce L)).mul_left_cancel
    rw [← mul_assoc,← map_mul,ZMod.mul_inv_of_unit _ (rho_unit P),map_one,one_mul,
      mul_sub,map_add,map_one,map_natCast,← boundary_elim C P U s]
    ring
  have hw : a.1 = v C (t+r.val) ∨ a.2 = v C (t-r.val) → wt C a = 1 :=
    outside_wt C _ _ _ _
  rw [mult_boundary BP P,boundary_mat]
  by_cases hi : a.1 = v C (t+r.val) <;> by_cases hj : a.2 = v C (t-r.val)
  · rw [hw (.inl hi)]
    simp [edge,hi,hj,sub_mul,add_mul,he]
    ring
  · rw [hw (.inl hi)]
    simp [edge,hi,hj,he]
  · rw [hw (.inr hj)]
    simp [edge,hi,hj,he]
  · simp [edge,hi,hj]

include P U in
theorem split_row [Fintype (T1 G)] (r : T0Nonzero G) (a : D₀ × D₀) :
    (∑ x, (mult C r a x:R) * s.point x) =
      reduce L (wt C a) * (∑ x, reduce L (mat C r a x) * s.point x) +
      ((∑ t, if a.1 = v C (t+r.val) then boundaryValue C s t else 0) +
       (∑ t, if a.2 = v C (t-r.val) then boundaryValue C s t else 0)) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_on_boundary (z_inj C) _ _ _ ?_ (boundary_term BP P U s r a)
  intro x hx
  have e := congrArg (reduce L) (mult_inner BP P r a x hx)
  rw [map_natCast,map_mul] at e
  rw [e,mul_assoc]

include P in
theorem reduced (r : T0Nonzero G) :
    (mat C r).map (reduce L) *ᵥ s.point =
    s.scalar (r.val+r.val) • (reduce L ∘ psi C U) := by
  let := ft C
  funext a
  change (∑ x, reduce L (mat C r a x) * s.point x) =
    s.scalar (r.val+r.val) * reduce L (psi C U a)
  have h := s.circle_equations r a.1 a.2
  have h1 := divisor_row C P U s r.val a.1
  have h2 := divisor_row C P U s (-r.val) a.2
  rw [map_neg,show -r.val + -r.val = -(r.val+r.val) by abel,s.even] at h2
  simp only [sub_neg_eq_add,← sub_eq_add_neg] at h2
  rw [h1,h2] at h
  have he := (split_row BP P U s r a).symm.trans h
  apply ((wt_unit C P a).map (reduce L)).mul_left_cancel
  rw [mul_left_comm (reduce L (wt C a)) (s.scalar _),← map_mul,wt_psi C U P,map_add]
  linear_combination he

end
end FixedDLP.Prove2Me.M05c
