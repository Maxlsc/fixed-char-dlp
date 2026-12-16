import Solutions.M05c_Gram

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

section
variable (C : QuarticCirclePresentation G)

def mult (r : T0Nonzero G) (a : D₀ × D₀) (x : Option C.k2) :=
  (C.planes r a.1 a.2).rootWeight q x

theorem mult_pos (P : ParameterFacts p n) (r : T0Nonzero G) (a : D₀ × D₀) (x) :
    0 < mult C r a x ↔ hit C r a.1 a.2 x := by
  let H := C.planes r a.1 a.2
  have hq := big P
  cases x with
  | some x =>
    change 0 < (H.polynomial q).rootMultiplicity x ↔ H.evalSegre q (some x) (some (x^q)) = 0
    rw [Polynomial.rootMultiplicity_pos (C.plane_nonzero _ _ _)]
    simp [Polynomial.IsRoot,HermitianPlane.polynomial,HermitianPlane.evalSegre,p1Coordinates,pow_succ]
    unfold H
    ring_nf
  | none =>
    change 0 < q+1-(H.polynomial q).natDegree ↔ H.evalSegre q none none = 0
    have e : (H.polynomial q).coeff (q+1) = algebraMap K C.k2 H.e := by
      simp [HermitianPlane.polynomial,-map_pow,Polynomial.coeff_C,show q ≠ 0 by omega]
    have hd : (H.polynomial q).natDegree ≤ q+1 := C.plane_degree _ _ _
    simp only [HermitianPlane.evalSegre,p1Coordinates,Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_one,mul_zero,add_zero,← e]
    constructor
    · exact fun h => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro h
      have h' : (H.polynomial q).natDegree ≤ q := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro i hi
        by_cases he : i=q+1
        · rwa [he]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      omega

theorem mult_special (P : ParameterFacts p n) (r : T0Nonzero G) (t : Trace C) :
    mult C r (pair C t) (loc C r t) = q+1 := by
  have he : (∑ x, mult C r (pair C t) x) = q+1 := C.plane_splits _ _ _
  rw [Finset.sum_eq_single (loc C r t)] at he
  · exact he
  · intro x _ hx
    exact Nat.eq_zero_of_not_pos (fun hp => hx ((special_hit C r t x).mp
      ((mult_pos C P r _ x).mp hp)))
  · simp

def inc (r : T0Nonzero G) (a : D₀ × D₀) (x : Option C.k2) : ℤ :=
  bit (hit C r a.1 a.2 x)

def extra (r : T0Nonzero G) (a : D₀ × D₀) (x : Option C.k2) : ℤ :=
  if a ∈ Set.range (pair C) then (q:ℤ) * inc C r a x else 0

theorem lower_mult (P : ParameterFacts p n) (r : T0Nonzero G) (a : D₀ × D₀) (x) :
    inc C r a x + extra C r a x ≤ (mult C r a x:ℤ) := by
  by_cases hx : hit C r a.1 a.2 x
  · have h := (mult_pos C P r a x).mpr hx
    by_cases ha : a ∈ Set.range (pair C)
    · rw [extra,if_pos ha,inc,bit,if_pos hx,mul_one]
      obtain ⟨t,rfl⟩ := ha
      rw [(special_hit C r t x).mp hx,mult_special C P]
      omega
    simp [extra,ha,inc,bit,hx]
    omega
  simp [extra,inc,bit,hx]

theorem extra_sum (r : T0Nonzero G) :
    ∑ a, ∑ x, extra C r a x = (G.core.m:ℤ) * q := by
  have he (a) : ∑ x, extra C r a x = if a ∈ Set.range (pair C) then (q:ℤ) else 0 := by
    by_cases ha : a ∈ Set.range (pair C)
    · simp only [extra,ha,↓reduceIte]
      obtain ⟨t,rfl⟩ := ha
      simp [inc,bit,pair,special_hit]
    · simp [extra,ha]
  have hs : Finset.univ.filter (fun a => a ∈ Set.range (pair C)) = Finset.univ.image (pair C) := by
    ext; simp [Set.mem_range]
  simp_rw [he]
  rw [← Finset.sum_filter,hs,Finset.sum_const,Finset.card_image_of_injective _ (pair_inj C),
    Finset.card_univ,card_trace,nsmul_eq_mul]
end

theorem cross_size {α : Type} [Fintype α] (a b : α) :
    (∑ t : α × α, bit (t.1=a ∨ t.2=b) : ℤ) = 2*(Fintype.card α:ℤ)-1 := by
  have e (i j : α) : (bit (i=a ∨ j=b):ℤ) =
      bit (i=a) + bit (j=b) - bit (i=a)*bit (j=b) := by
    by_cases hi : i=a <;> by_cases hj : j=b <;> simp [bit,hi,hj]
  rw [Fintype.sum_prod_type]
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [bit,nsmul_eq_mul]
  ring

variable (BP : BilinearQuarticPresentation G)
local notation "C" => BP.pres

/-- Count the same incidences by columns. A boundary column contributes
one row and one column of the grid, with the crossing counted once. -/
theorem total_inc (P : ParameterFacts p n) (r : T0Nonzero G) :
    (∑ a, ∑ x, inc C r a x) + (G.core.m:ℤ)*q = ((q:ℤ)+1)^3 := by
  let := ft C
  have hi (x) (hx : x ∉ Set.range (z C)) : (∑ a, inc C r a x) = (q:ℤ)+1 := by
    have hr (i : D₀) : (∑ j, inc C r (i,j) x) = 1 := by
      simp only [inc,hit_iff BP]
      exact bit_unique _ (graph_row _ (invF BP r x hx) i)
    rw [Fintype.sum_prod_type]
    simp [hr,Fintype.card_option,G.fiber.card_k]
  have hb (t : T1 G) : (∑ a, inc C r a (z C t)) = ((q:ℤ)+1) + q := by
    simp only [inc,hit_z BP]
    rw [cross_size,Fintype.card_option,G.fiber.card_k,Nat.cast_add,Nat.cast_one]; ring
  have hs := (sizeT P G).1
  rw [Nat.card_eq_fintype_card] at hs
  have hs' : (G.core.m:ℤ) + Fintype.card (T1 G) = 2 * ((q:ℤ)+1) := by exact_mod_cast hs
  rw [Finset.sum_comm,sum_on_boundary (z_inj C) (fun x => ∑ a, inc C r a x)
    (fun _ => (q:ℤ)+1) (fun _ => (q:ℤ)) hi hb]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_option,
    BP.pres.cardinality,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  linear_combination (q:ℤ) * hs'

/-- The lower bounds already exhaust the total multiplicity in all rows.
Consequently all ordinary incidences are simple, including at infinity. -/
theorem mult_eq (P : ParameterFacts p n) (r : T0Nonzero G) (a : D₀ × D₀) x :
    (mult C r a x:ℤ) = inc C r a x + extra C r a x := by
  have hs : (∑ a, ∑ x, (inc C r a x + extra C r a x)) = ∑ a, ∑ x, (mult C r a x:ℤ) := by
    have he (a) : (∑ x, (mult C r a x:ℤ)) = (q:ℤ)+1 := by
      rw [← Nat.cast_sum,show ∑ x, mult C r a x = q+1 from BP.pres.plane_splits _ _ _]
      simp
    simp only [Finset.sum_add_distrib,extra_sum,total_inc BP P,he,Finset.sum_const,Finset.card_univ,
      Fintype.card_prod,Fintype.card_option,G.fiber.card_k,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one]
    ring
  have e := (Finset.sum_eq_sum_iff_of_le (fun a _ => Finset.sum_le_sum
    (fun x _ => lower_mult C P r a x))).mp hs a (Finset.mem_univ _)
  exact ((Finset.sum_eq_sum_iff_of_le (fun x _ => lower_mult C P r a x)).mp e x
    (Finset.mem_univ _)).symm

theorem mult_inner (P : ParameterFacts p n) (r : T0Nonzero G) (a : D₀ × D₀) x
    (hx : ¬ IsBoundary C x) :
    (mult C r a x:S) = wt C a * mat C r a x := by
  have h := congrArg (fun i : ℤ => (i:S)) (mult_eq BP P r a x)
  rw [wt_eq,inner_mat C r x hx]
  by_cases ha : a ∈ Set.range (pair C) <;> by_cases he : hit C r a.1 a.2 x <;>
    simp [inc,extra,bit,ha,he,add_comm] at h ⊢ <;> exact h

theorem mult_boundary (P : ParameterFacts p n) (r : T0Nonzero G) (a : D₀ × D₀) (t : T1 G) :
    mult C r a (z C t) = if a.1 = v C (t+r.val) ∨ a.2 = v C (t-r.val) then 1 else 0 := by
  have h := mult_eq BP P r a (z C t)
  by_cases e : a.1 = v C (t+r.val) ∨ a.2 = v C (t-r.val)
  · have ha : a ∉ Set.range (pair C) := mt (tangent_iff C a.1 a.2).mpr (regular C _ _ _ _ e)
    simp [inc,extra,bit,ha,hit_z BP,e] at h ⊢
    exact h
  simp [inc,extra,bit,hit_z BP,e] at h ⊢
  exact h

end
end FixedDLP.Prove2Me.M05c
