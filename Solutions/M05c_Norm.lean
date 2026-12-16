import Solutions.M05c_Geometry
import Solutions.M05c_Algebra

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

variable (C : QuarticCirclePresentation G)
local notation "B" => C.twisted G.core.b
local notation "A" => C.rational G.core.Rstar

open Grid

def wt (a : D₀ × D₀) := secantWeight C a.1 a.2

def mat (r : T0Nonzero G) : Matrix (D₀ × D₀) (Option C.k2) S :=
  Matrix.of fun a x => secantIncidence C r a.1 a.2 x

theorem wt_eq (a : D₀ × D₀) :
    wt C a = if a ∈ Set.range (pair C) then (q : S) + 1 else 1 := by
  simp [wt,secantWeight,tangent_iff, mul_ite,add_ite,add_comm]

theorem wt_unit (P : ParameterFacts p n) (a : D₀ × D₀) : IsUnit (wt C a) := by
  rw [wt_eq]
  split
  · exact rho_unit P
  · exact isUnit_one

variable (U : PrecisionLift p n)

def psi (a : D₀ × D₀) := secantPsi C U a.1 a.2

def chi (t : Gamma C) : Sˣ := U.u⁻¹ ^ (C.index t).val

theorem chi_add (x y : Gamma C) : chi C U (x+y) = chi C U x * chi C U y := by
  have : NeZero (extensionDegree n) := ⟨by have := extensionDegree_ge_four n; omega⟩
  rw [chi,chi,chi,map_add,ZMod.val_add,mod_pow (show (U.u⁻¹)^extensionDegree n = 1 by
    rw [inv_pow,U.root,inv_one]),pow_add]

theorem chi_neg (x : Gamma C) : chi C U (-x) = (chi C U x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← chi_add,neg_add_cancel,chi,map_zero,ZMod.val_zero,pow_zero]

theorem chi_tw (x : T1 G) : chi C U (C.twisted x) = 1 := by
  rw [chi,index_tw,ZMod.val_zero,pow_zero]

theorem chi_A : chi C U A = (U.u ^ 2)⁻¹ := by
  have h : (2 : ZMod (extensionDegree n)).val = 2 := by
    simpa using (show (↑(2:ℕ) : ZMod (extensionDegree n)).val = 2 by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by have := extensionDegree_ge_four n; omega)])
  rw [chi,index_A,h,inv_pow]

def label (t : Trace C) := chi C U t.val

theorem shift_eq (t : Trace C) : label C U (shift C t) = label C U t * U.u ^ 2 := by
  change chi C U (t.val-A) = _
  rw [sub_eq_add_neg,chi_add,chi_neg,chi_A,inv_inv]
  rfl

def height (D : D₀) : S := ∑ t : Gamma C,
  if t + C.sigma t = B ∧ C.divisors D = {t,C.sigma t} then (chi C U t).val else 0

theorem height_fiber (D : D₀) :
    height C U D = ∑ t : Trace C with tv C t = D, (label C U t).val := by
  unfold height
  let F (t : Gamma C) := if C.divisors D = {t,C.sigma t} then (chi C U t).val else 0
  calc
    _ = ∑ t : Gamma C with t+C.sigma t=B, F t := by
      simp [F,Finset.sum_filter,ite_and]
    _ = ∑ t : Trace C, F t.val := Finset.sum_subtype _ (by simp) _
    _ = _ := by
      rw [Finset.sum_filter]
      apply Fintype.sum_congr
      intro t
      exact if_congr ((tv_iff C t D).trans eq_comm) rfl rfl

theorem height_tv (t : Trace C) :
    height C U (tv C t) = (label C U t).val + ((label C U t)⁻¹).val := by
  have hn : t ≠ trConj C t := fun e => tr_ne C t (congrArg Subtype.val e.symm)
  have hset : Finset.univ.filter (fun s => tv C s = tv C t) = {t,trConj C t} := by
    ext; simp [tv_eq]
  rw [height_fiber,hset,Finset.sum_pair hn]
  congr 2
  change chi C U (C.sigma t.val) = _
  rw [show C.sigma t.val = B + -t.val by rw [← sub_eq_add_neg,eq_sub_iff_add_eq,add_comm,t.property],
    chi_add,chi_tw,one_mul,chi_neg]
  rfl

theorem height_v (x : T1 G) : height C U (v C x) = 0 := by
  rw [height_fiber,Finset.sum_filter]
  exact Finset.sum_eq_zero fun t _ => if_neg (v_ne_tv C x t).symm

theorem height_sum (P : ParameterFacts p n) : ∑ D, height C U D = 0 := by
  obtain ⟨h₁,h₂,_⟩ := character_sums _ _ _ (shift_eq C U) (units_z P U).1 (units_z P U).2
  exact (pencil_moments _ _ _ (height_fiber C U) (height_tv C U) h₁ h₂).1

theorem wt_psi (P : ParameterFacts p n) (a : D₀ × D₀) :
    wt C a * psi C U a = height C U a.1 + height C U a.2 := by
  have e : psi C U a = (height C U a.1 + height C U a.2) * (wt C a)⁻¹ := by
    simp only [psi,secantPsi,height,chi,Units.val_pow_eq_pow_val,wt]
  rw [e,mul_left_comm,ZMod.mul_inv_of_unit _ (wt_unit C P a),mul_one]

theorem card_grid : (Fintype.card D₀ : S) = (q:S)+1 := by
  rw [Fintype.card_option,G.fiber.card_k,Nat.cast_add,Nat.cast_one]

theorem norm (P : ParameterFacts p n) :
    ∃ w : Sˣ, weighted (wt C) (psi C U) (psi C U) = (L:S) * w.val := by
  have he := norm_formula (q:S) (label C U) (tv C) (height C U) (shift C) (U.u^2) (wt C)
    (psi C U) (card_grid (G:=G)) (height_fiber C U) (height_tv C U) (shift_eq C U)
    (units_z P U).1 (units_z P U).2 (wt_psi C U P) (pair_inj C)
    (fun t => (wt_eq C _).trans (if_pos ⟨t,rfl⟩))
    (fun a h => (wt_eq C a).trans (if_neg h))
  rw [card_trace,Units.val_pow_eq_pow_val,U.defect,← inv_pow,Units.val_pow_eq_pow_val] at he
  have hm := G.core.count_upper
  have hl := G.core.count_lower
  have hq := big P
  have htwo : IsUnit (2:S) := by simpa using small_unit P (a:=2) (by decide) (by omega)
  have hu := (htwo.mul (small_unit P (a:=G.core.m) (by omega) (by omega))).mul
    (U.defectUnit.isUnit.mul U.opposite_defect)
  obtain ⟨b,hb⟩ := rho_unit P
  obtain ⟨w,hw⟩ := b⁻¹.isUnit.mul hu
  refine ⟨w,?_⟩
  rw [← hb] at he
  calc
    _ = (b⁻¹).val * (b.val * weighted (wt C) (psi C U) (psi C U)) := by
      rw [← mul_assoc,Units.inv_mul,one_mul]
    _ = _ := by rw [he,hw]; ring

end
end FixedDLP.Prove2Me.M05c

