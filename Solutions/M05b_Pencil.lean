import Solutions.M05b_Poles
noncomputable section
namespace FixedDLP.Prove2Me.M05b
open FixedPrimeDLP WeierstrassCurve WeierstrassCurve.Affine
open BinaryCircle.Weight.Divisors BinaryCircle.Weight.Divisors.Weierstrass BinaryCircle.Plane.Local
open FreeAbelianGroup
open Point (xCoord yCoord)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
  {W V : Affine L} [W.IsElliptic] [V.IsElliptic]
  {E D : CubicModel L} [E.curve.IsElliptic] [D.curve.IsElliptic]

lemma pos_iff {P : W.Point} (hp : P ≠ 0) {a : L} (f : W.FunctionFieldˣ)
    (h : Regular (ev P hp) f.val a) : 0 < coeff P (divisor f) ↔ a = 0 := by
  refine ⟨fun e => by_contra fun hn => e.ne' (regular_unit hp h hn),fun ha => ?_⟩
  by_contra! hn
  obtain ⟨b,hb⟩ := (regular_iff hp f⁻¹).mpr (by rw [divisor_inv,map_neg]; omega)
  have hh := h.mul hb
  rw [← Units.val_mul,mul_inv_cancel,Units.val_one,ha,zero_mul] at hh
  exact zero_ne_one (hh.unique (by simpa using regular_coeff hp 1))

lemma reg_pos {P : W.Point} (hp : P ≠ 0) {f : W.FunctionFieldˣ}
    (h : 0 < coeff P (divisor f)) : Regular (ev P hp) f.val 0 := by
  obtain ⟨a,ha⟩ := (regular_iff hp f).mpr h.le
  rwa [← (pos_iff hp f ha).mp h]

def pencil (A : E.Point) : E.curve.toAffine.FunctionField :=
  if A = 0 then fieldX E.curve else
    (fieldY E.curve + coefficient E.curve (yCoord A)) /
    (fieldX E.curve - coefficient E.curve (xCoord A))

lemma chord_none (A P : E.Point) : chordPencil E A P = none ↔ P = 0 ∨ P = A := by
  cases A <;> cases P <;> simp [chordPencil,pointX,← Point.zero_def,Point.some_ne_zero]
  split_ifs <;> simp_all

lemma pencil_square (A : E.Point) (ha : A ≠ 0) :
    pencil A ^ 2 = tr (-A) (fieldX E.curve) + fieldX E.curve +
      coefficient E.curve (E.a2 + xCoord A) := by
  rw [pencil,ite_eq_right ha]
  cases A with
  | zero => exact (ha rfl).elim
  | some x y h =>
    simp only [tr, Point.neg_some,Point.equivBaseChangeSelf_some,fieldX_eq,fieldY_eq,
      translation_apply_genericX_some,slope_of_X_ne (genericX_ne_algebraMap E.curve x),
      addX,negY,Point.xCoord_some,Point.yCoord_some,WeierstrassCurve.baseChange,
      WeierstrassCurve.map,toAffine, Generic.coeff_alg,
      show E.curve.a₁ = 0 from rfl,show E.curve.a₃ = 0 from rfl,
      show E.curve.a₂ = E.a2 from rfl,map_add,map_neg,map_zero,zero_mul,
      sub_zero,sub_neg_eq_add]
    ring

lemma pencil_regular {A P : E.Point} {z : L} (hp : P ≠ 0)
    (h : chordPencil E A P = some z) : Regular (ev P hp) (pencil A) z := by
  by_cases ha : A = 0
  · subst A
    rw [pencil,ite_eq_left rfl]
    cases P with
    | zero => exact (hp rfl).elim
    | some x y g => cases h; exact rx hp
  rw [pencil,ite_eq_right ha]
  cases A with
  | zero => exact (ha rfl).elim
  | some a b f =>
    cases P with
    | zero => exact (hp rfl).elim
    | some x y g =>
      simp only [chordPencil] at h
      split_ifs at h with hx hy
      · cases h
        subst x
        have hn := sub_ne_zero.mpr hy
        have hy' : y = -b := by
          have t := weq hp
          have s := weq ha
          simp only [Point.yCoord_some,Point.xCoord_some] at t s
          exact (sq_eq_sq_iff_eq_or_eq_neg.mp (t.trans s.symm)).resolve_left hy
        let c := coefficient E.curve
        let X := fieldX E.curve
        let Y := fieldY E.curve
        have hreg : Regular (ev _ hp) Y y := ry hp
        have hxr : Regular (ev _ hp) X a := rx hp
        have he : Y^2 = X^3 + c E.a2 * X^2 + c E.a1 * X + c E.a0 := by
          have h := Generic.field_equation E.curve
          rw [show E.curve.toAffine.a₁ = 0 from rfl, show E.curve.toAffine.a₃ = 0 from rfl,
            map_zero,zero_mul,add_zero,zero_mul,add_zero] at h
          exact h
        have hf := congrArg c (weq ha)
        simp only [Point.yCoord_some,Point.xCoord_some,map_pow,map_add,map_mul] at hf
        have hs : (Y+c b)/(X-c a) =
            (X^2 + X*c a + (c a)^2 + c E.a2*(X+c a) + c E.a1)/(Y-c b) := by
          rw [div_eq_div_iff (sub_ne_zero.mpr (Generic.nonconstant _ _))
            ((hreg.sub (regular_coeff hp b)).ne_zero hn)]
          linear_combination he - hf
        change Regular _ ((Y+c b)/(X-c a)) _
        rw [hs]
        have t := (((((hxr.power 2).add (hxr.mul (regular_coeff hp a))).add
          ((regular_coeff hp a).power 2)).add ((regular_coeff hp E.a2).mul
            (hxr.add (regular_coeff hp a)))).add (regular_coeff hp E.a1)).div
              (hreg.sub (regular_coeff hp b)) hn
        convert t using 1
        rw [hy']; ring
      · cases h
        exact ((ry hp).add (regular_coeff hp b)).div ((rx hp).sub (regular_coeff hp a))
          (sub_ne_zero.mpr hx)

lemma x_pole {T S : W.Point} (ht : T ≠ 0) (h : T+S = 0)
    {r : W.FunctionField} {a : L} (hr : Regular (ev T ht) r a) :
    ∃ u : W.FunctionFieldˣ, u.val = tr S (fieldX W) + r ∧ coeff T (divisor u) = -2 := by
  let w := Units.map (tr S).toMonoidHom (vertical W (xCoord T))
  have hw : coeff T (divisor w) = -2 := by
    unfold w
    rw [tr_divisor,shifted_coeff,h,vert T ht]
    simp [Ne.symm ht,Ne.symm (neg_ne_zero.mpr ht)]
  have hvr := reg_pos ht (f := w⁻¹) (by rw [divisor_inv,map_neg,hw]; decide)
  let g := tr S (fieldX W) + r
  have hg : Regular (ev T ht) (g * (w⁻¹).val) 1 := by
    have he : w.val = tr S (fieldX W) - coefficient W (xCoord T) := by
      change tr S (vertical W _).val = _
      rw [vert_val,map_sub,tr_coeff]
    rw [show g = w.val + (coefficient W (xCoord T) + r) by unfold g; rw [he]; ring,
      add_mul,← Units.val_mul,mul_inv_cancel,Units.val_one]
    simpa only [map_one,mul_zero,add_zero] using (regular_coeff ht 1).add
      (((regular_coeff ht _).add hr).mul hvr)
  have hn := left_ne_zero_of_mul (hg.ne_zero one_ne_zero)
  let u := Units.mk0 g hn
  have h0 := regular_unit ht (f := u*w⁻¹) hg one_ne_zero
  rw [divisor_mul,map_add,divisor_inv,map_neg,hw] at h0
  exact ⟨u,rfl,by omega⟩


abbrev poles (A : E.Point) := of (0 : E.Point) + of A

lemma pencil_pole {T S A : E.Point} (ht : T ≠ 0) (h : chordPencil E A (T+S) = none) :
    ∃ u : E.curve.toAffine.FunctionFieldˣ, u.val = tr S (pencil A) ∧
      coeff T (divisor u) = -coeff (T+S) (poles A) ∧ coeff T (divisor u) < 0 := by
  rw [chord_none] at h
  let X := fieldX E.curve
  by_cases ha : A = 0
  · subst A
    have hh := h.elim id id
    obtain ⟨u,hu,he⟩ := x_pole ht hh (regular_coeff ht 0)
    exact ⟨u,by simpa [pencil] using hu,by simp [he,hh,poles],by omega⟩
  let a := E.a2 + xCoord A
  have hs : tr S (pencil A) ^ 2 =
      tr (S + -A) X + tr S X + coefficient E.curve a := by
    rw [← map_pow,pencil_square A ha,map_add,map_add,tr_law,tr_coeff]
  have he : ∃ u : E.curve.toAffine.FunctionFieldˣ, u.val = (tr S (pencil A))^2 ∧
      coeff T (divisor u) = -2 := by
    rw [hs]
    rcases h with h|h
    · have hn : T + (S + -A) ≠ 0 := by rw [← add_assoc,h,zero_add]; exact neg_ne_zero.mpr ha
      rw [add_comm (tr (S + -A) X),add_assoc]
      exact x_pole ht h ((tr_regular _ _ ht hn _ _ (rx hn)).add (regular_coeff ht a))
    · have hn : T + S ≠ 0 := by rwa [h]
      rw [add_assoc]
      exact x_pole ht (by rw [← add_assoc,h,add_neg_cancel])
        ((tr_regular _ _ ht hn _ _ (rx hn)).add (regular_coeff ht a))
  obtain ⟨u,hu,he⟩ := he
  let v := Units.mk0 (tr S (pencil A)) (fun e => u.ne_zero (by rw [hu,e]; simp))
  rw [show u = v*v from Units.ext (by rw [hu,sq]; rfl),divisor_mul,map_add] at he
  have hv : coeff T (divisor v) = -1 := by omega
  exact ⟨v,rfl,by rcases h with h|h <;> simp [hv,h,poles,ha,Ne.symm ha],by omega⟩

lemma pencil_nc (A : E.Point) (z : L) : pencil A ≠ coefficient E.curve z := by
  obtain ⟨T,hT⟩ := (Set.finite_singleton (0 : E.Point)).exists_notMem
  have ht : T ≠ 0 := hT
  obtain ⟨u,hu,_,he⟩ := pencil_pole (A := A) (S := -T) ht ((chord_none ..).mpr (.inl (add_neg_cancel _)))
  intro hf
  rw [hf,tr_coeff] at hu
  exact he.not_ge (regular_nonnegative ht (f := u) (c := z) (by rw [hu]; exact regular_coeff ht z))

lemma chart {T : E.Point} (ht : T ≠ 0) (A S : E.Point) :
    let x := chordPencil E A (T+S)
    ∃ d : E.curve.toAffine.FunctionFieldˣ, coeff T (divisor d) = coeff (T+S) (poles A) ∧
      Regular (ev T ht) (tr S (pencil A)*d.val) (p1Coordinates x 0) ∧
      Regular (ev T ht) d.val (p1Coordinates x 1) := by
  dsimp only
  cases h : chordPencil E A (T+S) with
  | none =>
    obtain ⟨u,hu,he,hn⟩ := pencil_pole ht h
    refine ⟨u⁻¹,by rw [divisor_inv,map_neg,he,neg_neg],?_,reg_pos ht (by rw [divisor_inv,map_neg]; omega)⟩
    rw [← hu,← Units.val_mul,mul_inv_cancel,Units.val_one]
    simpa [p1Coordinates] using regular_coeff ht 1
  | some z =>
    have hn := (chord_none A (T+S)).not.mp (by simp [h])
    rw [not_or] at hn
    refine ⟨1,by simp [divisor_one,poles,hn.1,hn.2],?_,?_⟩
    · rw [Units.val_one,mul_one]
      exact tr_regular T S ht hn.1 _ _ (pencil_regular hn.1 h)
    · simpa [p1Coordinates] using regular_coeff ht 1

lemma local_order {P S : W.Point} {g : W.FunctionFieldˣ} {Z : FreeAbelianGroup W.Point}
    {a : L} (hp : P ≠ 0) (d : W.FunctionFieldˣ)
    (hd : coeff P (divisor d) = coeff (P+S) Z)
    (hr : Regular (ev P hp) (tr S g.val * d.val) a) :
    0 ≤ coeff (P+S) (divisor g + Z) ∧ (0 < coeff (P+S) (divisor g + Z) ↔ a = 0) := by
  let u := Units.map (tr S).toMonoidHom g * d
  have hu : Regular (ev P hp) u.val a := hr
  have h := And.intro (regular_nonnegative hp (f := u) hu) (pos_iff hp u hu)
  unfold u at h
  rw [divisor_mul,map_add,tr_divisor,shifted_coeff,hd] at h
  rw [map_add]
  exact h


section Effective
variable {G : Type} [AddCommGroup G] {Z : FreeAbelianGroup G}
lemma last_point (h : ∀ x, 0 ≤ coeff x Z) (hd : deg₁ G Z = 1) :
    Z = of (cls₁ G Z) := by
  obtain ⟨s,rfl⟩ := eff Z h
  rw [effdeg] at hd
  obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
  simp [cls₁]

lemma remove_point (h : ∀ x, 0 ≤ coeff x Z) {a : G} (ha : 0 < coeff a Z) :
    ∀ x, 0 ≤ coeff x (Z - of a) := by
  intro x
  by_cases hx : x = a
  · subst x; simp; omega
  · simpa [hx] using h x

lemma four_points (a b c d : G) (hab : a ≠ b) (hcd : c ≠ d) (hs : a+b ≠ c+d)
    (h : ∀ x, 0 ≤ coeff x Z) (hd : deg₁ G Z = 4) (hc : cls₁ G Z = a+b+c+d)
    (ha : 0 < coeff a Z) (hb : 0 < coeff b Z) (hu : 0 < coeff c Z) (hv : 0 < coeff d Z) :
    Z = of a + of b + (of c + of d) := by
  have h' := remove_point (remove_point h ha)
    (a := b) (by simpa [Ne.symm hab] using hb)
  have aux (x y : G) (hx : x ≠ a ∧ x ≠ b) (he : c+d = x+y) (hp : 0 < coeff x Z) :
      Z = of a + of b + (of x + of y) := by
    have ht := remove_point h' (a := x) (by simpa [hx.1,hx.2] using hp)
    have hr := last_point ht (by simp [deg₁] at hd ⊢; omega)
    have hcl : cls₁ G (Z-of a-of b-of x) = y := by
      rw [map_sub,map_sub,map_sub,hc,add_assoc (a+b),he]
      simp only [cls₁,lift_apply_of,id_eq]; abel
    rw [hcl] at hr
    rw [← hr]; abel
  by_cases hm : c ≠ a ∧ c ≠ b
  · exact aux c d hm rfl hu
  have hm' : d ≠ a ∧ d ≠ b := by
    by_contra hd
    simp only [not_and_or,not_not] at hm hd
    rcases hm with hm|hm <;> rcases hd with hd|hd <;> subst c <;> subst d <;>
      first | exact hcd rfl | exact hs rfl | exact hs (add_comm ..)
  rw [add_comm (of c)]
  exact aux d c hm' (add_comm ..) hv
end Effective

def fibre (A : E.Point) : Option L → FreeAbelianGroup E.Point
  | none => poles A
  | some z => divisor (Units.mk0 _ (sub_ne_zero.mpr (pencil_nc A z))) + poles A

lemma fibre_order (A U : E.Point) (z : L) :
    0 ≤ coeff U (fibre A (some z)) ∧
      (0 < coeff U (fibre A (some z)) ↔ chordPencil E A U = some z) := by
  obtain ⟨T,hT⟩ := (Set.finite_singleton (0 : E.Point)).exists_notMem
  have ht : T ≠ 0 := hT
  let S := U-T
  have he : T+S = U := add_sub_cancel _ _
  obtain ⟨d,hd,hx,hy⟩ := chart ht A S
  have hr := hx.sub ((regular_coeff ht z).mul hy)
  rw [← sub_mul,← tr_coeff S z,← map_sub] at hr
  have h := local_order ht (g := Units.mk0 _ (sub_ne_zero.mpr (pencil_nc A z))) d hd hr
  rw [he] at h
  rw [fibre]
  refine ⟨h.1,h.2.trans ?_⟩
  cases chordPencil E A U <;> simp [p1Coordinates,sub_eq_zero]

lemma fibre_at (A U : E.Point) :
    fibre A (chordPencil E A U) = of U + of (A-U) := by
  cases h : chordPencil E A U with
  | none =>
    rw [fibre,poles]
    rcases (chord_none ..).mp h with h|h <;> rw [h] <;> simp [add_comm]
  | some z =>
    let g := Units.mk0 _ (sub_ne_zero.mpr (pencil_nc A z))
    have hd := (rep_divisor g).2
    have hc := (principal_target _).mp ⟨g,(rep_divisor g).1⟩
    have hn := remove_point (Z := fibre A (some z)) (fun x => (fibre_order A x z).1)
      ((fibre_order A U z).2.mpr h)
    have he := last_point hn (by
      change deg₁ _ (divisor g + poles A - of U) = _
      rw [map_sub,map_add,hd]; simp [deg₁,poles])
    change divisor g + poles A - of U = of (cls₁ _ (divisor g + poles A - of U)) at he
    rw [map_sub,map_add,hc] at he
    simp [poles,cls₁] at he
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm ..)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {q : ℕ}
def form {F : Type} [Field F] (H : HermitianPlane (k := k) (k2 := K))
    (q : ℕ) (i : K →+* F) (x y : F) :=
  i (algebraMap k K H.e)*x*y + i H.lambda*x + i (H.lambda^q)*y + i (algebraMap k K H.f)

def formAt (H : HermitianPlane (k := k) (k2 := K)) (q : ℕ) (i : K →+* L)
    (x y : Option L) :=
  let u := p1Coordinates x
  let v := p1Coordinates y
  i (algebraMap k K H.e)*u 0*v 0 + i H.lambda*u 0*v 1 +
    i (H.lambda^q)*u 1*v 0 + i (algebraMap k K H.f)*u 1*v 1

lemma formAt_map (H : HermitianPlane (k := k) (k2 := K)) (q : ℕ) (i : K →+* L)
    (x y : Option K) : formAt H q i (x.map i) (y.map i) = 0 ↔ H.evalSegre q x y = 0 := by
  rw [← map_eq_zero_iff i i.injective (x := H.evalSegre q x y)]
  cases x <;> cases y <;> simp [formAt,HermitianPlane.evalSegre,p1Coordinates]

lemma form_order (H : HermitianPlane (k := k) (k2 := K)) (q : ℕ) (i : K →+* L)
    (A R U : E.Point) :
    let g := form H q ((coefficient E.curve).comp i) (pencil A) (tr R (pencil A))
    (g = 0 → formAt H q i (chordPencil E A U) (chordPencil E A (U+R)) = 0) ∧
    ∀ u : E.curve.toAffine.FunctionFieldˣ, u.val = g →
      0 ≤ coeff U (divisor u + (poles A + shifted R (poles A))) ∧
      (0 < coeff U (divisor u + (poles A + shifted R (poles A))) ↔ formAt H q i (chordPencil E A U) (chordPencil E A (U+R)) = 0) := by
  intro g
  obtain ⟨T,hT⟩ := (Set.finite_singleton (0 : E.Point)).exists_notMem
  have ht : T ≠ 0 := hT
  let S := U-T
  have he : T+S = U := add_sub_cancel _ _
  obtain ⟨d,hd,hx₀,hx₁⟩ := chart ht A S
  obtain ⟨b,hb,hy₀,hy₁⟩ := chart ht A (S+R)
  rw [← add_assoc,he] at hy₀ hy₁
  rw [he] at hx₀ hx₁
  let c := fun a => regular_coeff ht (i a)
  have hr := ((((c (algebraMap k K H.e)).mul hx₀).mul hy₀).add
    (((c H.lambda).mul hx₀).mul hy₁)).add
      (((c (H.lambda^q)).mul hx₁).mul hy₀) |>.add (((c (algebraMap k K H.f)).mul hx₁).mul hy₁)
  have hreg : Regular (ev T ht) (tr S g * (d*b).val) (formAt H q i (chordPencil E A U) (chordPencil E A (U+R))) := by
    simp only [g,form,formAt,map_add,map_mul,RingHom.comp_apply,
      tr_coeff,tr_law,Units.val_mul]
    convert hr using 1
    ring
  constructor
  · intro h
    rw [h,map_zero,zero_mul] at hreg
    exact hreg.zero
  intro u hu
  rw [← hu] at hreg
  have ht' := local_order ht (g := u) (S := S) (Z := poles A + shifted R (poles A)) (d*b)
    (by rw [divisor_mul,map_add,hd,hb,map_add _ _ (shifted R _),shifted_coeff,add_assoc]) hreg
  rw [he] at ht'
  exact ht'


open Polynomial

/-- Factor the graph polynomial with the multiplicities in the presentation. -/
lemma graph [Fintype K] (H : HermitianPlane (k := k) (k2 := K)) (q : ℕ) (i : K →+* L)
    (A : E.Point) (hn : H.polynomial q ≠ 0)
    (hs : ∑ x, H.rootWeight q x = q+1) :
    ∃ g : E.curve.toAffine.FunctionFieldˣ,
      g.val = form H q ((coefficient E.curve).comp i) (pencil A) (pencil A ^ q) ∧
      divisor g = (∑ x, H.rootWeight q x • fibre A (x.map i)) - (q+1) • poles A := by
  classical
  let p := H.polynomial q
  have hdeg : p.natDegree ≤ q+1 := by
    unfold p HermitianPlane.polynomial
    compute_degree!
  have hp : p.Splits := by
    rw [splits_iff_card_roots]
    have he : ∑ x, H.rootWeight q (some x) = p.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq]
      simp only [HermitianPlane.rootWeight,← count_roots]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ h
      exact Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr h)
    rw [Fintype.sum_option,he] at hs
    change q+1-p.natDegree + _ = _ at hs
    omega
  let c := (coefficient E.curve).comp i
  let u := fun x => Units.mk0 _ (sub_ne_zero.mpr (pencil_nc A (i x)))
  let w := scalar E.curve (Units.mk0 (i p.leadingCoeff)
    ((map_ne_zero_iff i i.injective).mpr (leadingCoeff_ne_zero.mpr hn)))
  let v (x : Option K) : E.curve.toAffine.FunctionFieldˣ := Option.elim x 1 u
  refine ⟨w * ∏ x, (v x) ^ H.rootWeight q x,?_,?_⟩
  · have hfac : p = C p.leadingCoeff * ∏ a : K, (X-C a)^p.rootMultiplicity a := by
      refine hp.eq_prod_roots.trans ?_
      rw [Finset.prod_multiset_map_count]
      simp only [← count_roots]
      congr 1
      apply Finset.prod_subset (Finset.subset_univ _)
      intro a _ ha
      rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr ha),pow_zero]
    have he := congrArg (eval₂RingHom c (pencil A)) hfac
    simp only [map_mul,map_prod,map_pow,map_sub,coe_eval₂RingHom,eval₂_C,eval₂_X] at he
    rw [Fintype.prod_option,Units.val_mul,Units.val_mul,Units.coe_prod]
    simp only [v,Option.elim,one_pow,Units.val_one,one_mul,Units.val_pow_eq_pow_val]
    change c p.leadingCoeff * ∏ x, (pencil A - c x)^p.rootMultiplicity x = _
    rw [← he]
    simp only [p,HermitianPlane.polynomial,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      form,c,pow_succ]
    ring
  · let δ : Additive E.curve.toAffine.FunctionFieldˣ →+ FreeAbelianGroup E.Point :=
      { toFun := fun a => divisor a.toMul
        map_zero' := divisor_one
        map_add' := fun x y => divisor_mul _ _ }
    have hd (x) : divisor (v x) = fibre A (x.map i) - poles A := by
      cases x <;> simp [v,fibre,u,divisor_one]
    have hw : divisor w = 0 := (divisor_zero_iff _).mpr ⟨_,rfl⟩
    rw [divisor_mul,hw,zero_add,← hs,Finset.sum_smul,← Finset.sum_sub_distrib]
    change δ (Additive.ofMul (∏ x, (v x) ^ H.rootWeight q x)) = _
    rw [ofMul_prod,map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [ofMul_pow,map_nsmul,← smul_sub,← hd]
    rfl

lemma chord_map {K : Type} [Field K] [DecidableEq K] {C : CubicModel K}
    (i : K →+* L) (m : C.Point →+ E.Point)
    (mx : ∀ U, pointX (m U) = (pointX U).map i)
    (my : ∀ U, pointY (m U) = (pointY U).map i)
    (hE : C.map i = E) (A U : C.Point) :
    chordPencil E (m A) (m U) = (chordPencil C A U).map i := by
  have hm (x y) (h : C.curve.toAffine.Nonsingular x y) :
      ∃ h', m (.some x y h) = .some (i x) (i y) h' := by
    have hx := mx (.some x y h)
    have hy := my (.some x y h)
    cases he : m (.some x y h) <;> simp_all only [pointX,pointY,Option.map_some,Option.some.injEq,
      reduceCtorEq,exists_prop]
    subst_vars; exact ⟨by assumption,trivial⟩
  cases A with
  | zero => rw [← Point.zero_def,map_zero]; exact mx U
  | some a b h =>
    obtain ⟨h',e⟩ := hm a b h
    rw [e]
    cases U with
    | zero => rw [← Point.zero_def,map_zero]; rfl
    | some x y f =>
      obtain ⟨f',e'⟩ := hm x y f
      rw [e']
      subst E
      simp only [chordPencil,i.injective.eq_iff]
      split_ifs <;> simp [CubicModel.map, map_ofNat]

section Support
variable {G : Type} [AddCommGroup G] (π : G →+ G)
def small : AddSubgroup (FreeAbelianGroup G) where
  carrier := {Z | ∀ x, π (π (π (π x))) ≠ x → coeff x Z = 0}
  zero_mem' := fun x _ => map_zero _
  add_mem' := fun {x y} hx hy z h => by rw [map_add,hx z h,hy z h,zero_add]
  neg_mem' := fun {x} hx z h => by rw [map_neg,hx z h,neg_zero]

lemma small_point {x : G} (hx : π (π (π (π x))) = x) : of x ∈ small π := by
  intro y hy
  have hn : y ≠ x := by rintro rfl; contradiction
  simp [hn]

lemma small_rotate (Z : FreeAbelianGroup G) (h : Z ∈ small π) : conjugate π Z ∈ small π := by
  have he := Z.eq_sum_support_coeff_smul_of
  rw [he]
  rw [map_sum]
  apply AddSubgroup.sum_mem
  intro x hx
  have hf : π (π (π (π x))) = x := by_contra fun hn => (mem_support_iff ..).mp hx (h x hn)
  rw [map_zsmul,conjugate,map_of_apply]
  exact (small π).zsmul_mem (small_point π (congrArg π hf)) _
end Support

structure Frobenius (E : CubicModel L) (π : E.Point →+ E.Point) (σ : L ≃+* L) (q : ℕ) : Prop where
  stable : E.map σ.toRingHom = E
  power : ∀ x, σ x = x^q
  inj : Function.Injective π
  X : ∀ U, pointX (π U) = (pointX U).map σ
  Y : ∀ U, pointY (π U) = (pointY U).map σ

namespace Frobenius
variable {π : E.Point →+ E.Point} {σ : L ≃+* L} (F : Frobenius E π σ q)
include F
lemma curve : E.curve.map σ.toRingHom = E.curve := by
  have he := congrArg CubicModel.curve F.stable
  simpa [CubicModel.curve,CubicModel.map,WeierstrassCurve.map] using he

lemma coords (x y : L) (h : E.curve.toAffine.Nonsingular x y) :
    ∃ h', π (.some x y h) = .some (σ x) (σ y) h' := by
  have hx := F.X (.some x y h)
  have hy := F.Y (.some x y h)
  cases he : π (.some x y h) <;> simp_all only [pointX,pointY,Option.map_some,
    Option.some.injEq,reduceCtorEq,exists_prop]
  subst_vars; exact ⟨by assumption,trivial⟩

lemma px (U) : xCoord (π U) = xCoord U ^ q := by
  rw [← F.power]
  cases U with
  | zero => rw [← Point.zero_def,map_zero]; simp
  | some x y h => rw [(F.coords x y h).choose_spec]; rfl

lemma py (U) : yCoord (π U) = yCoord U ^ q := by
  rw [← F.power]
  cases U with
  | zero => rw [← Point.zero_def,map_zero]; simp
  | some x y h => rw [(F.coords x y h).choose_spec]; rfl

lemma pencil_fixed {A} (ha : π A = A) : coefficientAction σ F.curve (pencil A) = pencil A := by
  have hx : σ (xCoord A) = xCoord A := by rw [F.power,← F.px,ha]
  have hy : σ (yCoord A) = yCoord A := by rw [F.power,← F.py,ha]
  unfold pencil
  split <;> simp only [map_div₀,map_add,map_sub,Translation.act_X,Translation.act_Y,act_coeff,hx,hy]

lemma fibre_small {A} (ha : π A = A) (z : Option L) (hz : (z.map σ).map σ = z) :
    fibre A z ∈ small π := by
  cases z with
  | none =>
    exact (small π).add_mem (small_point π (by simp)) (small_point π (by simp [ha]))
  | some z =>
    intro x hx
    by_contra hn
    have he := (fibre_order A x z).2.mp (lt_of_le_of_ne (fibre_order A x z).1 (Ne.symm hn))
    have hc (U) : chordPencil E A (π U) = (chordPencil E A U).map σ := by
      have h := chord_map σ.toRingHom π F.X F.Y F.stable A U
      rw [ha] at h; exact h
    have he' : chordPencil E A (π (π x)) = some z := by rw [hc,hc,he,hz]
    have hh := fibre_at A x
    rw [he] at hh
    have hp := (fibre_order A _ _).2.mpr he'
    rw [hh,map_add] at hp
    by_cases h : π (π x) = x
    · exact hx (by rw [h,h])
    by_cases h' : π (π x) = A-x
    · exact hx (by rw [h',map_sub,map_sub,ha,ha,h',sub_sub_cancel])
    simp [h,h'] at hp

lemma norm_ground {u : E.curve.toAffine.FunctionFieldˣ} (hs : divisor u ∈ small π)
    (hf : action σ F.curve (action σ F.curve u) = u) :
    ∃ g : Ground π (action σ F.curve), g.fn = u * action σ F.curve u ∧
      g.divisor = divisor u + conjugate π (divisor u) := by
  have hr := (rep_divisor u).mul ((rep_divisor u).rotate σ F.curve F.coords)
  have ht := (small π).add_mem hs (small_rotate π _ hs)
  exact ⟨⟨(_, _),hr,by rw [map_mul,hf,mul_comm],
    fun x hx => by_contra fun h => (mem_support_iff ..).mp hx (ht x h)⟩,rfl,rfl⟩
end Frobenius


section Comparison
variable {π : E.Point →+ E.Point} {σ : L ≃+* L} (F : Frobenius E π σ q)
  {A R : E.Point} (ha : π A = A) (hr : π R = R)
  (i : K →+* L) (hi : ∀ a, σ (σ (i a)) = i a)
  (H : HermitianPlane (k := k) (k2 := K))

lemma form_reg {P : E.Point} (hp : P ≠ 0) {f g : E.curve.toAffine.FunctionField} {x y : L}
    (hx : Regular (ev P hp) f x) (hy : Regular (ev P hp) g y) :
    Regular (ev P hp) (form H q ((coefficient E.curve).comp i) f g) (form H q i x y) :=
  (((((regular_coeff hp _).mul hx).mul hy).add ((regular_coeff hp _).mul hx)).add
    ((regular_coeff hp _).mul hy)).add (regular_coeff hp _)

lemma form_action {f g : E.curve.toAffine.FunctionField}
    (hf : coefficientAction σ F.curve f = f) (hg : coefficientAction σ F.curve g = g) :
    coefficientAction σ F.curve (form H q ((coefficient E.curve).comp i) f g) =
      form H q ((coefficient E.curve).comp (σ.toRingHom.comp i)) f g := by
  simp only [form,map_add,map_mul,hf,hg,RingHom.comp_apply,act_coeff,RingEquiv.toRingHom_eq_coe]
  rfl

include hi in
lemma norm_form (u : E.curve.toAffine.FunctionFieldˣ) {f g : E.curve.toAffine.FunctionField}
    (hv : u.val = form H q ((coefficient E.curve).comp i) f g)
    (hf : coefficientAction σ F.curve f = f) (hg : coefficientAction σ F.curve g = g)
    (hs : divisor u ∈ small π) :
    ∃ t : Ground π (action σ F.curve),
      t.divisor = divisor u + conjugate π (divisor u) ∧
      ∀ (P : E.Point) (hp : P ≠ 0) x y, Regular (ev P hp) f x → Regular (ev P hp) g y →
        Regular (ev P hp) t.fn.val (form H q i x y * form H q (σ.toRingHom.comp i) x y) := by
  have hact : (action σ F.curve u).val =
      form H q ((coefficient E.curve).comp (σ.toRingHom.comp i)) f g := by
    change coefficientAction σ F.curve u.val = _
    rw [hv,form_action F i H hf hg]
  have he : σ.toRingHom.comp (σ.toRingHom.comp i) = i := RingHom.ext hi
  have hfix : action σ F.curve (action σ F.curve u) = u := by
    apply Units.ext
    change coefficientAction σ F.curve (action σ F.curve u).val = _
    rw [hact,form_action F _ H hf hg,he,hv]
  obtain ⟨t,ht,hd⟩ := F.norm_ground hs hfix
  refine ⟨t,hd,?_⟩
  intro P hp x y hx hy
  rw [ht,Units.val_mul,hv,hact]
  exact (form_reg i H hp hx hy).mul (form_reg _ H hp hx hy)

include ha hr hi in
lemma compare_forms [Fintype K] {B : Type} [CommRing B]
    (w : FreeAbelianGroup E.Point →+ B) (wc : ∀ Z, w (conjugate π Z) = w Z)
    (hw : ∀ t t' : Ground π (action σ F.curve),
      (∀ P (hp : P ≠ 0), π (π (π (π P))) ≠ P → π P = P+R →
        At.value (ev P hp) t.fn = At.value (ev P hp) t'.fn) → w t.divisor = w t'.divisor)
    (hn : H.polynomial q ≠ 0) (hs : ∑ x, H.rootWeight q x = q+1)
    (v : E.curve.toAffine.FunctionFieldˣ)
    (hv : v.val = form H q ((coefficient E.curve).comp i) (pencil A) (tr R (pencil A)))
    (hvs : divisor v ∈ small π) :
    2 * w ((∑ x, H.rootWeight q x • fibre A (x.map i)) - (q+1) • poles A) =
      2 * w (divisor v) := by
  obtain ⟨u,hu,hd⟩ := graph H q i A hn hs
  have hus : divisor u ∈ small π := by
    rw [hd]
    refine (small π).sub_mem ((small π).sum_mem fun x _ =>
      (small π).nsmul_mem (F.fibre_small ha _ ?_) _) ((small π).nsmul_mem
        (F.fibre_small ha none rfl) _)
    cases x <;> simp [hi]
  have hf := F.pencil_fixed ha
  have hg : coefficientAction σ F.curve (tr R (pencil A)) = tr R (pencil A) := by
    let z := Units.mk0 (pencil A) (by simpa using sub_ne_zero.mpr (pencil_nc A 0))
    exact congrArg Units.val (tr_fixed σ F.curve F.coords F.inj hr
      (f := z) (Units.ext hf))
  obtain ⟨t,ht,hu'⟩ := norm_form F i hi H u hu hf (by rw [map_pow,hf]) hus
  obtain ⟨t',ht',hv'⟩ := norm_form F i hi H v hv hf hg hvs
  suffices he : w t.divisor = w t'.divisor by
    rw [ht,ht',map_add,map_add,wc,wc,hd] at he
    simpa only [two_mul] using he
  apply hw
  intro P hp haway hl
  have hn : chordPencil E A P ≠ none := by
    intro h
    rcases (chord_none ..).mp h with h|h
    · exact hp h
    · exact haway (by simp [h,ha])
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp hn
  have hxr := pencil_regular hp hx
  have hp' : π P ≠ 0 := (map_ne_zero_iff π F.inj).mpr hp
  have hy := Regular.action σ F.curve F.coords hp hp' hxr
  rw [hf,F.power] at hy
  have hy' := tr_regular P R hp (by rwa [← hl]) (pencil A) (x^q) (by simpa only [hl] using hy)
  have h₁ := hu' P hp x (x^q) hxr (hxr.power q)
  have h₂ := hv' P hp x (x^q) hxr hy'
  have hh := At.at_value (t.represents.1.off_fourth haway t.support)
  have hne := (At.value (ev P hp) t.fn).ne_zero
  have hz := Regular.unique (show Regular (ev P hp) t.fn.val (At.value (ev P hp) t.fn).val from hh) h₁
  apply Units.ext
  exact hz.trans (h₂.value (hz ▸ hne)).symm
end Comparison

