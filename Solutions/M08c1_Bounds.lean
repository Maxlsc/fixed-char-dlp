import Solutions.M08c1_Split

/-! Degree and encoding bounds for the p-way traversal.
Adapted from the MIT-licensed BinaryPT.Roots. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

namespace Split
open Polynomial
variable {L : Type} [Field L] [DecidableEq L] {p : ℕ}

omit [DecidableEq L] in
theorem coprime_shift (g : L[X]) {a b : L} (h : a ≠ b) :
    IsCoprime (g - C a) (g - C b) := by
  have he : C ((b-a)⁻¹) * (C b - C a) = 1 := by
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h.symm),map_one]
  refine ⟨C ((b-a)⁻¹), -C ((b-a)⁻¹), ?_⟩
  linear_combination he

theorem factor_mass (p : ℕ) [CharP L p] (f g : List L) (hf : Synthetic.poly f ≠ 0) :
    ∑ c : Fin p, (Synthetic.poly (factor f g c.val)).natDegree ≤
      (Synthetic.poly f).natDegree := by
  let F (c : Fin p) := Synthetic.poly (factor f g c.val)
  have hd (c : Fin p) : F c ∣ Synthetic.poly f := by
    rw [show F c = _ from factor_eq f g c.val]
    exact EuclideanDomain.gcd_dvd_left _ _
  have hr (c : Fin p) : F c ∣ Synthetic.poly g - C (c.val : L) := by
    rw [show F c = _ from factor_eq f g c.val]
    exact EuclideanDomain.gcd_dvd_right _ _
  have hprod : (∏ c : Fin p, F c) ∣ Synthetic.poly f := by
    apply Finset.prod_dvd_of_coprime _ (fun c _ => hd c)
    intro a _ b _ hab
    have hn : (a.val : L) ≠ b.val := fun h =>
      hab (Fin.ext (CharP.natCast_injOn_Iio L p a.isLt b.isLt h))
    have h := (coprime_shift (Synthetic.poly g) hn).of_isCoprime_of_dvd_left (hr a)
    exact h.of_isCoprime_of_dvd_right (hr b)
  have h := natDegree_le_of_dvd hprod hf
  rw [natDegree_prod _ _ (fun _ _ => factor_ne hf _ _)] at h
  exact h

def mass (us : List (Node L)) : ℕ := (us.map fun u => (Dense.top u.2).1).sum

variable [Pack L] {w : ℕ} (hw : ∀ a : L, (encode a).width ≤ w)
include hw

theorem level_width (us : List (Node L))
    (h : ∀ u ∈ us, u.2.length ≤ (Dense.top u.2).1 + 1) :
    (encode us).width ≤ mass us * (w+1) + us.length * (2*w+4) + 1 := by
  induction us with
  | nil => simp [mass,Tree.width]
  | cons u us ih =>
    have ha := hw u.1
    have hb := (width_encode_list_le u.2 (fun a _ => hw a)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (h u List.mem_cons_self)) _)
    have hc := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [width_encode_cons,width_encode_prod,List.length_cons,mass,List.map_cons,
      List.sum_cons,Nat.add_mul,Nat.one_mul] at hb hc ⊢
    omega

variable [CharP L p]

theorem child_bounds (m : ℕ) (v : L × L) (u : Node L) :
    mass (children p m v u) ≤ (Dense.top u.2).1 ∧
      (encode (children p m v u)).width ≤
        (Dense.top u.2).1 * ((w+1) + p * (2*w+4)) + 1 := by
  unfold children
  split
  · simp [mass,Tree.width]
  rename_i hd
  have hf : Synthetic.poly u.2 ≠ 0 := by
    intro h
    simp [Dense.top_spec,h] at hd
  let g := traceMod p u.2 v.1 m
  let us : List (Node L) := List.ofFn fun c : Fin p =>
    (u.1 + (c.val : L) * v.2, factor u.2 g c.val)
  have hm : mass us ≤ (Dense.top u.2).1 := by
    simp only [us,mass,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Dense.top_spec]
    exact factor_mass p u.2 g hf
  refine ⟨hm, (level_width hw us ?_).trans ?_⟩
  · intro a ha
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp ha
    simp only [Dense.top_spec, factor,Dense.gcd_spec]
    exact Dense.gcd_length _ _
  · rw [show us.length = p from List.length_ofFn, Nat.mul_add (Dense.top u.2).1]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hm)
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd))) _

theorem advance_bounds (m : ℕ) (us : List (Node L)) (v : L × L) :
    mass (advance p m us v) ≤ mass us ∧
      (encode (advance p m us v)).width ≤ mass us * ((w+1) + p * (2*w+4)) + 1 := by
  induction us with
  | nil => simp [advance,mass,Tree.width]
  | cons u us ih =>
    have hc := child_bounds (p := p) hw m v u
    have ha := width_encode_append (children p m v u) (advance p m us v)
    rw [show advance p m (u::us) v = children p m v u ++ advance p m us v from List.flatMap_cons]
    simp only [mass,List.map_cons,List.sum_cons,List.map_append,List.sum_append,Nat.add_mul]
      at hc ih ⊢
    omega

theorem traversal_bound (m : ℕ) (vs : List (L × L)) (us : List (Node L)) :
    (encode (vs.foldl (advance p m) us)).width ≤
      max (encode us).width (mass us * ((w+1) + p * (2*w+4)) + 1) := by
  induction vs generalizing us with
  | nil => exact le_max_left _ _
  | cons v vs ih =>
    have hc := advance_bounds (p := p) hw m us v
    rw [List.foldl_cons]
    apply (ih _).trans
    apply le_trans _ (le_max_right _ _)
    exact max_le hc.2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc.1) _)

end Split
end FixedDLP.Prove2Me.M08c1
