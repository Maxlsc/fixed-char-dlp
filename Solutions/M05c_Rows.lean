import Solutions.M05c_Multiplicity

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

variable (P : ParameterFacts p n) (U : PrecisionLift p n) (s : CircleSolution C)

include P in
theorem theta_value (t : Gamma C) (a : T1 G)
    (ha : C.twisted a = B - t - C.sigma t) :
    theta C s.scalar t = reduce L (chi C U t).val * s.scalar a := by
  have : NeZero (extensionDegree n) := ⟨by have := extensionDegree_ge_four n; omega⟩
  have hx : ∃ b, C.twisted b = B - t - C.sigma t := ⟨a,ha⟩
  have he : Classical.choose hx = a := C.twisted_injective ((Classical.choose_spec hx).trans ha.symm)
  have hu : U.u ^ (extensionDegree n - (C.index t).val) = chi C U t := by
    rw [chi,inv_pow,← mul_right_inj (U.u ^ (C.index t).val),← pow_add,
      Nat.add_sub_of_le (ZMod.val_lt _).le,U.root,mul_inv_cancel]
  rw [theta,dite_eq_left hx,he,← hu,← red_u P U,← map_pow,← Units.val_pow_eq_pow_val,mod_pow U.root]

def boundaryValue (t : T1 G) := s.scalar (G.core.b - t - t)

theorem theta_tw (t : T1 G) :
    theta C s.scalar (C.twisted t) = boundaryValue C s t := by
  have hx : ∃ b, C.twisted b = B - C.twisted t - C.sigma (C.twisted t) :=
    ⟨G.core.b - t - t,by rw [map_sub,map_sub,C.twisted_fixed]⟩
  have he : Classical.choose hx = G.core.b - t - t :=
    C.twisted_injective (by rw [Classical.choose_spec hx,C.twisted_fixed,map_sub,map_sub])
  simp [theta,hx,he,index_tw,boundaryValue]

include P U in
theorem boundary_elim (t : T1 G) :
    (q:R) * s.point (z C t) = ((q:R)+1) * boundaryValue C s t := by
  have ht : C.twisted (-(G.core.b-t-t)) = B - (B+A-C.twisted t) - C.sigma (B+A-C.twisted t) := by
    rw [map_neg,map_sub,map_sub,map_sub,map_add,C.twisted_fixed,C.twisted_fixed,anti]
    abel
  have he : chi C U (B+A-C.twisted t) = (U.u ^ 2)⁻¹ := by
    rw [sub_eq_add_neg,chi_add,chi_add,chi_tw,chi_A,chi_neg,chi_tw,inv_one,one_mul,mul_one]
  have hq : (q:R) = reduce L (U.u ^ 2).val := by
    rw [Units.val_pow_eq_pow_val,map_pow,red_u P,auxiliaryQ,Nat.cast_pow]
  rw [z,s.fiber_equations,theta_tw,theta_value C P U s _ _ ht,he,s.even,hq,
    mul_add,← mul_assoc (reduce L _ : R),← map_mul,Units.mul_inv,map_one,add_mul]
  rfl

theorem v_shift (x t r : T1 G) :
    v C x = v C (t+r) ↔ t = x-r ∨ t = G.core.b-x-r := by
  rw [v_eq,eq_sub_iff_add_eq,eq_sub_iff_add_eq,eq_sub_iff_add_eq',eq_comm (a:=x)]

variable [Fintype (T1 G)]

theorem sum_v (x r : T1 G) :
    (∑ t, if v C x = v C (t+r) then boundaryValue C s t else 0) =
    boundaryValue C s (x-r) + boundaryValue C s (G.core.b-x-r) := by
  have hn : x-r ≠ G.core.b-x-r :=
    fun e => no_half x (eq_sub_iff_add_eq.mp (sub_left_injective e))
  have he : Finset.univ.filter (fun t => v C x = v C (t+r)) = {x-r,G.core.b-x-r} := by
    ext t; simp only [Finset.mem_filter,Finset.mem_univ,true_and,v_shift,Finset.mem_insert,
      Finset.mem_singleton]
  rw [← Finset.sum_filter,he,Finset.sum_pair hn]

omit [Fintype (T1 G)] in
include P U in
theorem theta_shift (t : Trace C) (r : T1 G) :
    theta C s.scalar (t.val - C.twisted r) = reduce L (label C U t).val * s.scalar (r+r) := by
  have ht : C.twisted (r+r) = B - (t.val-C.twisted r) - C.sigma (t.val-C.twisted r) := by
    rw [map_add,map_sub,C.twisted_fixed]
    calc
      _ = (t.val+C.sigma t.val) - (t.val-C.twisted r) - (C.sigma t.val-C.twisted r) := by abel
      _ = _ := by rw [t.property]
  rw [theta_value C P U s _ _ ht,sub_eq_add_neg,chi_add,chi_neg,chi_tw,inv_one,mul_one]
  rfl

include P U in
theorem divisor_row (r : T1 G) (D : D₀) :
    (((C.divisors D).map (fun t => t - C.twisted r)).map (theta C s.scalar)).sum =
      (∑ t, if D = v C (t+r) then boundaryValue C s t else 0) +
      s.scalar (r+r) * reduce L (height C U D) := by
  rcases pencil_cases C D with ⟨x,rfl⟩|⟨t,rfl⟩
  · rw [v_spec,height_v,map_zero,mul_zero,add_zero,sum_v]
    simp only [Multiset.map_cons,Multiset.map_singleton,Multiset.sum_cons,Multiset.sum_singleton,
      Multiset.insert_eq_cons,← map_sub,theta_tw]
  · have hs : (∑ u, if tv C t = v C (u+r) then boundaryValue C s u else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => if_neg (v_ne_tv C _ _).symm
    rw [hs,zero_add,tv_spec]
    have hh : height C U (tv C t) = (label C U t).val + (label C U (trConj C t)).val := by
      rw [height_tv]
      have e : label C U (trConj C t) = (label C U t)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        change chi C U (C.sigma t.val) * chi C U t.val = _
        rw [mul_comm,← chi_add,t.property,chi_tw]
      rw [e]
    rw [hh,map_add]
    simp only [Multiset.map_cons,Multiset.map_singleton,Multiset.sum_cons,Multiset.sum_singleton,
      Multiset.insert_eq_cons]
    change theta C s.scalar (t.val-C.twisted r) + theta C s.scalar ((trConj C t).val-C.twisted r) = _
    rw [theta_shift C P U,theta_shift C P U]; ring

end
end FixedDLP.Prove2Me.M05c

