import Solutions.M05c_Norm
import Solutions.M05c_Polar
import Solutions.M05c_Count
import Solutions.M05c_Tangent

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

open Grid

section
variable (C : QuarticCirclePresentation G)
theorem outside_wt (a b : T1 G) (i j : D₀) (h : i = v C a ∨ j = v C b) :
    wt C (i,j) = 1 := by
  simp [wt,secantWeight,regular C a b i j h]

theorem boundary_mat (r : T0Nonzero G) (t : T1 G) (a : D₀ × D₀) :
    mat C r a (z C t) = edge ((q:S)+1)⁻¹ (v C (t+r.val)) (v C (t-r.val)) a := by
  have hx : IsBoundary C (z C t) := ⟨t,rfl⟩
  have he : Classical.choose hx = t := z_inj C (Classical.choose_spec hx)
  change secantIncidence C r a.1 a.2 (z C t) = _
  rw [secantIncidence,dif_pos hx,he]
  by_cases h : IsTangentPair C a.1 a.2
  · have e := not_or.mp (mt (regular C (t+r.val) (t-r.val) a.1 a.2) (not_not.mpr h))
    simp [h,edge,e.1,e.2]
  · simp only [h,↓reduceIte,v_iff,edge]

theorem inner_mat (r : T0Nonzero G) (x) (hx : ¬ IsBoundary C x) (a : D₀ × D₀) :
    mat C r a x = bit (hit C r a.1 a.2 x) := by
  change secantIncidence C r a.1 a.2 x = _
  rw [secantIncidence,dif_neg hx]
  exact if_congr Iff.rfl rfl rfl

theorem special_sum (r s : T0Nonzero G) (x y) :
    (∑ a : D₀ × D₀, bit (IsTangentPair C a.1 a.2 ∧
      hit C r a.1 a.2 x ∧ hit C s a.1 a.2 y) : S) =
    bit (∃ i j, IsTangentPair C i j ∧ hit C r i j x ∧ hit C s i j y) := by
  by_cases e : ∃ i j, IsTangentPair C i j ∧ hit C r i j x ∧ hit C s i j y
  · rw [show (bit _ : S) = 1 from if_pos e]
    obtain ⟨i,j,h⟩ := e
    apply bit_unique
    refine ⟨(i,j),h,?_⟩
    rintro ⟨a,b⟩ ⟨hab,hx,_⟩
    obtain ⟨t,et⟩ := (tangent_iff C a b).mp hab
    obtain ⟨u,eu⟩ := (tangent_iff C i j).mp h.1
    have ex := h.2.1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj et
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eu
    exact congrArg (pair C) (loc_inj C r (((special_hit C r t x).mp hx).symm.trans
      ((special_hit C r u x).mp ex)))
  rw [show (bit _ : S) = 0 from if_neg e]
  exact Finset.sum_eq_zero (fun a _ => if_neg (fun h => e ⟨a.1,a.2,h⟩))

end

variable (BP : BilinearQuarticPresentation G)
local notation "C" => BP.pres

theorem inv_card (P : ParameterFacts p n) :
    (Fintype.card D₀ : S) * ((q:S) + 1)⁻¹ = 1 := by
  rw [card_grid,ZMod.mul_inv_of_unit _ (rho_unit P)]

theorem graph_mat (r : T0Nonzero G) (x) (hx : ¬ IsBoundary C x) (a : D₀ × D₀) :
    mat C r a x = bit (ev (F BP r x) a.1 a.2 = 0) := by
  rw [inner_mat C r x hx, hit_iff BP]

theorem marginals (r : T0Nonzero G) (x) (hx : ¬ IsBoundary C x) :
    (∀ i, ∑ j, mat C r (i,j) x = 1) ∧ (∀ j, ∑ i, mat C r (i,j) x = 1) := by
  constructor
  · intro i
    simp_rw [graph_mat BP r x hx]
    exact bit_unique _ (graph_row _ (invF BP r x hx) i)
  · intro j
    simp_rw [graph_mat BP r x hx]
    exact bit_unique _ (graph_col _ (invF BP r x hx) j)

theorem orth (P : ParameterFacts p n) (U : PrecisionLift p n) (r : T0Nonzero G) (x) :
    against (wt C) (mat C r) (psi C U) x = 0 := by
  by_cases hx : IsBoundary C x
  · obtain ⟨t,rfl⟩ := hx
    apply against_zero _ _ _ _ _ ((q:S)+1)⁻¹ ((q:S)+1)⁻¹ (wt_psi C U P) (height_sum C U P)
    · intro i
      simp_rw [show BP.pres.plus _ = z C t from rfl,boundary_mat]
      exact row_sum _ (inv_card (G:=G) P) _ _ _
    · intro j
      simp_rw [show BP.pres.plus _ = z C t from rfl,boundary_mat]
      exact col_sum _ (inv_card (G:=G) P) _ _ _
  exact against_zero _ _ _ _ _ 1 1 (wt_psi C U P) (height_sum C U P)
    (marginals BP r x hx).1 (marginals BP r x hx).2

theorem two_ne (P : ParameterFacts p n) : (2:K) ≠ 0 := by
  intro h
  have d := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide : 0 < 2) d
  have := P.odd_characteristic
  omega

theorem inner_entry (P : ParameterFacts p n) (r s : T0Nonzero G)
    (he : s.val ≠ r.val) (ho : s.val ≠ -r.val) (x y)
    (hx : ¬ IsBoundary C x) (hy : ¬ IsBoundary C y) :
    entry (wt C) (mat C r) (mat C s) x y =
    roots (quadraticDiscriminant (F BP r x) (F BP s y)) +
      (q:S) * bit (propM (F BP r x) (F BP s y)) +
      (q:S) * bit (propM (F BP s x) (F BP r y)) := by
  have ht : (∃ i j, IsTangentPair C i j ∧ hit C r i j x ∧ hit C s i j y) ↔
      propM (F BP s x) (F BP r y) := BP.tangent_ruling_equivalence r s he ho x y hx hy
  have h1 := common (T:=S) (two_ne (G:=G) P) _ _ (invF BP r x hx) (invF BP s y hy)
  rw [G.fiber.card_k] at h1
  rw [← ht, ← special_sum, ← h1,← Fintype.sum_prod_type' (fun i j =>
    (bit (ev (F BP r x) i j = 0) * bit (ev (F BP s y) i j = 0) : S)),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [inner_mat C r x hx,inner_mat C s y hy,bit_and,bit_and,← hit_iff BP,← hit_iff BP]
  have hw : wt C a = 1 + (q:S) * bit (IsTangentPair C a.1 a.2) := by
    unfold wt secantWeight bit
    congr 2
  rw [hw]; ring

theorem left_entry (P : ParameterFacts p n) (r s : T0Nonzero G)
    (he : s.val ≠ r.val) (ho : s.val ≠ -r.val) (t : T1 G) (y) :
    entry (wt C) (mat C r) (mat C s) (z C t) y =
    entry (wt C) (mat C s) (mat C r) (z C t) y := by
  unfold entry
  simp_rw [boundary_mat]
  by_cases hy : IsBoundary C y
  · obtain ⟨u,hu⟩ := hy
    change z C u = y at hu
    subst y
    simp_rw [boundary_mat]
    have h1 := odd_inj G.core.T0_odd r.property.1 s.property.1
    have h2 := odd_inj G.core.T0_odd r.property.1 ((twoImage _).neg_mem s.property.1)
    exact swap_edge _ (inv_card (G:=G) P) (v_eq C) no_half
      (fun h => he (h1 h).symm) (fun h => ho (by
        have hh := h2 (h.trans (neg_add _ _))
        rw [hh,neg_neg])) t u _ (outside_wt C)
  have hxy : mat C s (v C (t+r.val),v C (t-r.val)) y =
      mat C r (v C (t+s.val),v C (t-s.val)) y := by
    rw [graph_mat BP s y hy,graph_mat BP r y hy]
    simp only [← pol_z BP r t,← pol_z BP s t,polar_sym BP P r s]
  exact swap_mixed _ _ _ _ _ (wt C) (fun a => mat C s a y) (fun a => mat C r a y)
    (outside_wt C _ _) (outside_wt C _ _) (marginals BP s y hy).1 (marginals BP s y hy).2
    (marginals BP r y hy).1 (marginals BP r y hy).2 hxy

theorem gram (P : ParameterFacts p n) (r s : T0Nonzero G)
    (he : s.val ≠ r.val) (ho : s.val ≠ -r.val) (x y) :
    entry (wt C) (mat C r) (mat C s) x y = entry (wt C) (mat C s) (mat C r) x y := by
  by_cases hx : IsBoundary C x
  · obtain ⟨t,rfl⟩ := hx
    exact left_entry BP P r s he ho t y
  have ho' : r.val ≠ -s.val := fun e => ho (by rw [e,neg_neg])
  by_cases hy : IsBoundary C y
  · obtain ⟨u,rfl⟩ := hy
    have comm (r s : T0Nonzero G) (x y) :
        entry (wt C) (mat C r) (mat C s) x y = entry (wt C) (mat C s) (mat C r) y x :=
      Fintype.sum_congr _ _ fun a => mul_right_comm _ _ _
    rw [comm,comm s r x]
    exact left_entry BP P s r he.symm ho' u x
  rw [inner_entry BP P r s he ho x y hx hy,inner_entry BP P s r he.symm ho' x y hx hy,
    disc_sym BP P r s,add_right_comm]

end
end FixedDLP.Prove2Me.M05c

