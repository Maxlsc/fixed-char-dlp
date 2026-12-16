/- Adapted from kzoacn/binary-logarithms, BinarySecant and BinaryCircle.
MIT License

Copyright (c) 2026 Kaiyi Zhang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Solutions.M05c_Base

namespace FixedDLP.Prove2Me.M05c
open FixedDLP
open FixedPrimeDLP (Word)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

section Geometry

variable {T D : Type*} [AddCommGroup T] {v : T → D} {Z : T}

/-- The intersection of the two pairs of directions is empty for distinct
nonopposite doubled parameters and an odd pencil. -/
theorem no_double (fiber : ∀ x y, v x = v y ↔ x = y ∨ x + y = Z)
    (odd : ∀ z, z + z ≠ Z) {r s : T}
    (hne : r + r ≠ s + s) (hop : r + r ≠ -(s + s)) (t w : T)
    (h₁ : v (t+r) = v (w+s)) (h₂ : v (t-r) = v (w-s)) : False := by
  rcases (fiber _ _).mp h₁ with h₁ | h₁ <;> rcases (fiber _ _).mp h₂ with h₂ | h₂
  · apply hne
    calc
      r+r = (t+r) - (t-r) := by abel
      _ = (w+s) - (w-s) := by rw [h₁, h₂]
      _ = s+s := by abel
  · apply odd (w-r)
    calc
      (w-r) + (w-r) = ((w+s) - (r+r)) + (w-s) := by abel
      _ = ((t+r) - (r+r)) + (w-s) := by rw [← h₁]
      _ = (t-r) + (w-s) := by abel
      _ = Z := h₂
  · apply odd (w+r)
    calc
      (w+r) + (w+r) = ((w-s) + (r+r)) + (w+s) := by abel
      _ = ((t-r) + (r+r)) + (w+s) := by rw [← h₂]
      _ = (t+r) + (w+s) := by abel
      _ = Z := h₁
  · apply hop
    calc
      r+r = ((t+r) + (w+s)) - ((t-r) + (w-s)) - (s+s) := by abel
      _ = Z - Z - (s+s) := by rw [h₁, h₂]
      _ = -(s+s) := by abel

/-- The boundary polar incidence is unchanged under exchanging parameters. -/
theorem alignment (fiber : ∀ x y, v x = v y ↔ x = y ∨ x + y = Z) (r s t w : T) :
    (v (t+r) = v (w+s) ∨ v (t-r) = v (w-s)) ↔
    (v (t+s) = v (w+r) ∨ v (t-s) = v (w-r)) := by
  simp only [fiber]
  have plus (a b : T) : t+a = w+b ↔ t-b = w-a := by
    rw [← sub_eq_zero,← sub_eq_zero (a:=t-b)]
    abel_nf
  have sm : (t+r) + (w+s) = (t+s) + (w+r) := by abel
  have dm : (t-r) + (w-s) = (t-s) + (w-r) := by abel
  rw [plus r s,plus s r,sm,dm]
  tauto

end Geometry

section Incidence

variable {D R : Type*} [CommRing R] [DecidableEq D]

/-- The boundary coefficient at a grid position. The scalar v is 1/(q+1). -/
def edge (v : R) (a b : D) (p : D × D) : R :=
  let I := if p.1 = a then (1:R) else 0
  let J := if p.2 = b then (1:R) else 0
  (I+J)*v-I*J

theorem edge_flip (v : R) (a b i j : D) :
    edge v a b (i,j) = edge v b a (j,i) := by
  unfold edge
  dsimp only
  ring

variable [Fintype D]

theorem row_sum (v : R) (hv : (Fintype.card D : R)*v=1) (a b i : D) :
    ∑ j, edge v a b (i,j) = v := by
  by_cases e : i = a
  · simp only [edge,e, ↓reduceIte, one_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ite_mul, zero_mul]
    simp [nsmul_eq_mul,hv]
  · simp [edge,e]

theorem col_sum (v : R) (hv : (Fintype.card D : R)*v=1) (a b j : D) :
    ∑ i, edge v a b (i,j) = v := by
  simpa only [edge_flip v b a j] using row_sum v hv b a j

/-- A boundary functional on an arbitrary grid. On its support the weight
must be 1, so the special rows require no separate correction. -/
theorem test (v : R) (a b : D) (w X : D × D → R)
    (hw : ∀ i j, i = a ∨ j = b → w (i,j) = 1) :
    ∑ p, w p * edge v a b p * X p =
      v * ((∑ j, X (a,j)) + (∑ i, X (i,b))) - X (a,b) := by
  calc
    _ = ∑ i, ∑ j, (v * ((if i = a then X (i,j) else 0) +
        (if j = b then X (i,j) else 0)) -
        (if i = a then if j = b then X (i,j) else 0 else 0)) := by
      rw [Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
      by_cases h : i = a <;> by_cases k : j = b
      · rw [hw _ _ (.inl h)]
        simp only [edge,h,k,↓reduceIte]
        ring
      · rw [hw _ _ (.inl h)]
        simp only [edge,if_neg k,if_pos h]
        ring
      · rw [hw _ _ (.inr k)]
        simp only [edge,if_neg h,if_pos k]
        ring
      · simp [edge,h,k]
    _ = _ := by
      simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
      simp


/-- A graph of a permutation has all marginals equal to one. -/
theorem test_interior (v : R) (a b : D) (w X : D × D → R)
    (hw : ∀ i j, i = a ∨ j = b → w (i,j) = 1)
    (hx : ∀ i, ∑ j, X (i,j) = 1) (hy : ∀ j, ∑ i, X (i,j) = 1) :
    ∑ p, w p * edge v a b p * X p = 2 * v - X (a,b) := by
  rw [test v a b w X hw,hx,hy]
  ring

/-- Distinct crossings on the boundary can share at most one direction. -/
theorem test_boundary (v : R) (hv : (Fintype.card D : R)*v=1)
    (a b c d : D) (w : D × D → R)
    (hw : ∀ i j, i = a ∨ j = b → w (i,j) = 1)
    (hne : a = c → b = d → False) :
    ∑ p, w p * edge v a b p * edge v c d p =
      2 * v^2 - if a = c ∨ b = d then v else 0 := by
  rw [test v a b w (edge v c d) hw,row_sum v hv,col_sum v hv]
  have he : edge v c d (a,b) = if a = c ∨ b = d then v else 0 := by
    by_cases ha : a = c
    · have hb : b ≠ d := hne ha
      simp [edge,ha,hb]
    · by_cases hb : b = d <;> simp [edge,ha,hb]
  rw [he]
  ring

/-- The one-boundary contribution only needs equality of incidences at
the specified crossing. The two interior columns need not agree elsewhere. -/
theorem swap_mixed (v : R) (a b c d : D) (w X X' : D × D → R)
    (hw : ∀ i j, i = a ∨ j = b → w (i,j) = 1)
    (hw' : ∀ i j, i = c ∨ j = d → w (i,j) = 1)
    (hx : ∀ i, ∑ j, X (i,j) = 1) (hy : ∀ j, ∑ i, X (i,j) = 1)
    (hx' : ∀ i, ∑ j, X' (i,j) = 1) (hy' : ∀ j, ∑ i, X' (i,j) = 1)
    (hit : X (a,b) = X' (c,d)) :
    ∑ p, w p * edge v a b p * X p = ∑ p, w p * edge v c d p * X' p := by
  rw [test_interior v a b w X hw hx hy,test_interior v c d w X' hw' hx' hy',hit]

variable {T : Type*} [AddCommGroup T] {f : T → D} {Z : T}

/-- Both entries lie on the boundary. This identity uses no matrix
polarization assumption. -/
theorem swap_edge (v : R) (hv : (Fintype.card D : R)*v=1)
    (fiber : ∀ x y, f x = f y ↔ x = y ∨ x + y = Z)
    (odd : ∀ z, z + z ≠ Z) {r s : T}
    (hne : r+r ≠ s+s) (hop : r+r ≠ -(s+s)) (t u : T)
    (w : D × D → R) (hw : ∀ x y i j, i = f x ∨ j = f y → w (i,j) = 1) :
    ∑ p, w p * edge v (f (t+r)) (f (t-r)) p * edge v (f (u+s)) (f (u-s)) p =
    ∑ p, w p * edge v (f (t+s)) (f (t-s)) p * edge v (f (u+r)) (f (u-r)) p := by
  have hop' : s+s ≠ -(r+r) := fun he => hop (by rw [he,neg_neg])
  rw [test_boundary v hv _ _ _ _ w (hw _ _) (no_double fiber odd hne hop t u),
      test_boundary v hv _ _ _ _ w (hw _ _) (no_double fiber odd hne.symm hop' t u),
      if_congr (alignment fiber r s t u) rfl rfl]

end Incidence


section
open Finset
variable {R X T : Type*} [CommRing R] [Fintype T] [Fintype X]
/-- Sum the difference by pulling its support back along the injective
boundary parametrization. No choice of an inverse parametrization occurs. -/
theorem sum_on_boundary {z : T → X} (hz : Function.Injective z)
    (f g : X → R) (c : T → R)
    (inner : ∀ x, x ∉ Set.range z → f x = g x)
    (outer : ∀ t, f (z t) = g (z t) + c t) :
    (∑ x, f x) = (∑ x, g x) + ∑ t, c t := by
  classical
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  calc
    _ = ∑ x ∈ univ.image z, (f x - g x) := by
      symm
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      rw [inner x (by simpa using hx),sub_self]
    _ = ∑ t, c t := by
      rw [sum_image hz.injOn]
      exact Fintype.sum_congr _ _ fun t => by rw [outer,add_sub_cancel_left]


end

namespace Grid
open Matrix
variable {R X Y : Type*} [CommRing R] [Fintype Y]

def weighted (w f g : Y → R) := ∑ y, w y * f y * g y
theorem weighted_apply (w f g : Y → R) :
    weighted w f g = ∑ y, w y * f y * g y := rfl

/-- A weighted column product. -/
def entry (w : Y → R) (M N : Matrix Y X R) (x y : X) : R :=
  ∑ t, w t * M t x * N t y

/-- Weighted product of a column with the distinguished vector. -/
def against (w : Y → R) (M : Matrix Y X R) (H : Y → R) (x : X) : R :=
  ∑ t, w t * M t x * H t

variable [Fintype X]

theorem kills {w H : Y → R} {M : Matrix Y X R} (hk : ∀ x, against w M H x = 0) (p : X → R) :
    weighted w (M *ᵥ p) H = 0 := by
  calc
    _ = ∑ x, against w M H x * p x := by
      simp only [weighted_apply,against,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun y => ?_
      ring
    _ = 0 := by simp [hk]

theorem evaluate (w : Y → R) (M N : Matrix Y X R) (p r : X → R) :
    weighted w (M *ᵥ p) (N *ᵥ r) = ∑ x, ∑ y, entry w M N x y * p x * r y := by
  calc
    _ = ∑ t, ∑ x, ∑ y, w t * M t x * N t y * p x * r y := by
      simp only [weighted_apply,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
      refine Fintype.sum_congr _ _ fun t => ?_
      rw [Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun y => ?_
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun x => ?_
      rw [Finset.sum_comm]
      simp only [entry,Finset.sum_mul]

theorem mixed {w : Y → R} {M N : Matrix Y X R}
    (hc : ∀ x y, entry w M N x y = entry w N M x y) (p r : X → R) :
    weighted w (M *ᵥ p) (N *ᵥ r) = weighted w (N *ᵥ p) (M *ᵥ r) := by
  rw [evaluate,evaluate]
  simp only [hc]


variable {D N : Type*}

section Moments

variable [Fintype N]

/-- Orthogonality on the fiber by translating the summation variable. -/
theorem vanish {a : R} {f : N → R} (τ : N ≃ N)
    (ha : IsUnit (a-1)) (hf : ∀ x, f (τ x) = f x * a) : ∑ t, f t = 0 := by
  have e : ∑ x, f (τ x) = ∑ x, f x := Fintype.sum_equiv τ _ _ (fun _ => rfl)
  simp only [hf, ← Finset.sum_mul] at e
  apply ha.mul_right_eq_zero.mp
  rw [sub_mul, one_mul, mul_comm, e, sub_self]

/-- The first moment and the two square moments of the character. -/
theorem character_sums (χ : N → Rˣ) (τ : N ≃ N) (z : Rˣ)
    (shift : ∀ t, χ (τ t) = χ t * z)
    (hu : IsUnit (z.val-1)) (hu₂ : IsUnit (z.val^2-1)) :
    (∑ t, (χ t).val) = 0 ∧ (∑ t, (χ t).val^2) = 0 ∧
      (∑ t, ((χ t)⁻¹).val^2) = 0 := by
  refine ⟨vanish τ hu (fun t => ?_), vanish τ hu₂ (fun t => ?_), ?_⟩
  · rw [shift, Units.val_mul]
  · rw [shift, Units.val_mul, mul_pow]
  · have h : IsUnit ((z⁻¹).val^2 - 1) := by
      have e : (z⁻¹).val^2 - 1 = -((z⁻¹).val^2) * (z.val^2 - 1) := by
        rw [neg_mul, mul_sub, ← mul_pow, Units.inv_mul, one_pow, mul_one, neg_sub]
      rw [e]
      exact ((z⁻¹).isUnit.pow 2).neg.mul hu₂
    apply vanish τ h
    intro t
    rw [shift, mul_inv, Units.val_mul, mul_pow]

/-- Push the character onto the pencil. A nonempty fiber at v(t)
contributes χ(t) + χ(t)⁻¹. The diagonal terms in its square sum to
zero, leaving one cross term for every parameter. -/
theorem pencil_moments [Fintype D] [DecidableEq D]
    (χ : N → Rˣ) (v : N → D) (h : D → R)
    (fiber : ∀ i, h i = ∑ t with v t = i, (χ t).val)
    (value : ∀ t, h (v t) = (χ t).val + ((χ t)⁻¹).val)
    (h₁ : (∑ t, (χ t).val) = 0) (h₂ : (∑ t, (χ t).val^2) = 0) :
    (∑ i, h i) = 0 ∧ (∑ i, h i^2) = (Fintype.card N : R) := by
  constructor
  · simp_rw [fiber]
    rw [Finset.sum_fiberwise]
    exact h₁
  · calc
      _ = ∑ i, ∑ t with v t = i, (χ t).val * h (v t) := by
        refine Fintype.sum_congr _ _ fun i => ?_
        rw [pow_two, fiber i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [(Finset.mem_filter.mp ht).2, fiber i]
      _ = ∑ t, ((χ t).val^2 + 1) := by
        rw [Finset.sum_fiberwise]
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [value, mul_add, Units.mul_inv, pow_two]
      _ = _ := by simp [Finset.sum_add_distrib, h₂]

/-- Sum on the special rows indexed by the trace fiber. -/
theorem tangent_moment (χ : N → Rˣ) (v : N → D) (h : D → R)
    (τ : N → N) (z : Rˣ)
    (shift : ∀ t, χ (τ t) = χ t * z)
    (value : ∀ t, h (v t) = (χ t).val + ((χ t)⁻¹).val)
    (h₂ : (∑ t, (χ t).val^2) = 0)
    (hi : (∑ t, ((χ t)⁻¹).val^2) = 0) :
    ∑ t, (h (v t) + h (v (τ t)))^2 =
      2*(Fintype.card N : R)*(2+z.val+(z⁻¹).val) := by
  calc
    _ = ∑ t, ((1+z.val)^2*(χ t).val^2 +
          (1+(z⁻¹).val)^2*((χ t)⁻¹).val^2 + 2*(2+z.val+(z⁻¹).val)) := by
      refine Fintype.sum_congr _ _ fun t => ?_
      rw [value, value, shift, mul_inv, Units.val_mul, Units.val_mul]
      calc
        _ = (1+z.val)^2*(χ t).val^2 + (1+(z⁻¹).val)^2*((χ t)⁻¹).val^2 +
            2*((χ t).val*((χ t)⁻¹).val)*(1+z.val+(z⁻¹).val+z.val*(z⁻¹).val) := by ring
        _ = _ := by rw [Units.mul_inv, Units.mul_inv]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, h₂, hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end Moments

section Grid

variable [Fintype D]

/-- Orthogonality uses only a constant row sum and a constant column
sum of each array on the pencil grid. The two constants may differ. -/
theorem against_zero (w H : D × D → R) (M : Matrix (D × D) X R) (x : X)
    (h : D → R) (a b : R)
    (hw : ∀ y, w y * H y = h y.1 + h y.2) (hh : (∑ i, h i) = 0)
    (rows : ∀ i, ∑ j, M (i,j) x = a) (cols : ∀ j, ∑ i, M (i,j) x = b) :
    against w M H x = 0 := by
  calc
    _ = ∑ y : D × D, (M y x * h y.1 + M y x * h y.2) := by
      refine Fintype.sum_congr _ _ fun y => ?_
      rw [mul_comm (w y), mul_assoc, hw, mul_add]
    _ = (∑ i, (∑ j, M (i,j) x) * h i) + ∑ j, (∑ i, M (i,j) x) * h j := by
      simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
    _ = 0 := by simp only [rows, cols, ← Finset.mul_sum, hh, mul_zero, add_zero]

/-- The unweighted square of the sum of the two pencil entries. -/
theorem grid_moment (h : D → R) (hh : (∑ i, h i) = 0) :
    ∑ y : D × D, (h y.1 + h y.2)^2 =
      2 * (Fintype.card D : R) * ∑ i, h i^2 := by
  simp only [Fintype.sum_prod_type, add_sq, Finset.sum_add_distrib,
    ← Finset.mul_sum, hh, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- Restore the weight q+1 at the special pairs. The right side consists
of a sum over the entire grid and one correction on the special rows. -/
theorem weighted_moment [Fintype N] (q : R) (h : D → R) (w H : D × D → R)
    (S : N → D × D) (inj : Function.Injective S)
    (hw : ∀ y, w y * H y = h y.1 + h y.2)
    (special : ∀ t, w (S t) = q+1)
    (regular : ∀ y, y ∉ Set.range S → w y = 1) :
    (q+1) * weighted w H H = (q+1) * (∑ y : D × D, (h y.1 + h y.2)^2)
      - q * ∑ t, (h (S t).1 + h (S t).2)^2 := by
  classical
  let I := Finset.univ.image S
  let g := fun y : D × D => (h y.1 + h y.2)^2
  have pointwise (y : D × D) :
      (q+1)*(w y*H y*H y) =
        (q+1)*g y - q*(if y ∈ I then g y else 0) := by
    dsimp only [g]
    rw [← hw]
    by_cases e : y ∈ I
    · obtain ⟨t, _, he⟩ := Finset.mem_image.mp e
      rw [if_pos e, ← he, special]
      ring
    · have hn : y ∉ Set.range S := by
        rintro ⟨t, rfl⟩
        exact e (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [if_neg e, regular y hn]
      ring
  rw [weighted_apply, Finset.mul_sum]
  simp_rw [pointwise]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_image inj.injOn]

end Grid

section Assembly

variable [Fintype D] [Fintype N]

/-- The norm over an arbitrary commutative ring, scaled by q+1.
The special rows are exactly the graph of τ after projection to D.
In particular this uses the actual number of trace labels, not the
number of divisor classes that they represent. -/
theorem norm_formula [DecidableEq D]
    (q : R) (χ : N → Rˣ) (v : N → D) (h : D → R)
    (τ : N ≃ N) (z : Rˣ) (w H : D × D → R)
    (card : (Fintype.card D : R) = q+1)
    (fiber : ∀ i, h i = ∑ t with v t = i, (χ t).val)
    (value : ∀ t, h (v t) = (χ t).val + ((χ t)⁻¹).val)
    (shift : ∀ t, χ (τ t) = χ t * z)
    (hu : IsUnit (z.val-1)) (hu₂ : IsUnit (z.val^2-1))
    (hw : ∀ y, w y * H y = h y.1 + h y.2)
    (inj : Function.Injective (fun t => (v t, v (τ t))))
    (special : ∀ t, w (v t, v (τ t)) = q+1)
    (regular : ∀ y, y ∉ Set.range (fun t => (v t, v (τ t))) → w y = 1) :
    (q+1) * weighted w H H = 2*(Fintype.card N : R)*(q-z.val)*(q-(z⁻¹).val) := by
  obtain ⟨h₁,h₂,hi⟩ := character_sums χ τ z shift hu hu₂
  obtain ⟨hm₁,hm₂⟩ := pencil_moments χ v h fiber value h₁ h₂
  rw [weighted_moment q h w H _ inj hw special regular, grid_moment h hm₁, hm₂, card]
  dsimp only
  rw [tangent_moment χ v h τ z shift value h₂ hi]
  calc
    _ = 2*(Fintype.card N : R)*(q-z.val)*(q-(z⁻¹).val)
        + 2*(Fintype.card N : R)*(1-z.val*(z⁻¹).val) := by ring
    _ = _ := by rw [Units.mul_inv, sub_self, mul_zero, add_zero]

end Assembly


end Grid

end
end FixedDLP.Prove2Me.M05c

