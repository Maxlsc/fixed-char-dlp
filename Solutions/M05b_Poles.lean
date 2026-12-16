import Solutions.M05b_Quotient
import Solutions.M05b_Descent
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

lemma eff {A : Type} (Z : FreeAbelianGroup A) (hn : ∀ x, 0 ≤ coeff x Z) :
    ∃ s : Multiset A, (s.map of).sum = Z := by
  classical
  refine ⟨(Z.support.val.bind fun x => Multiset.replicate (coeff x Z).toNat x), ?_⟩
  conv_rhs => rw [Z.eq_sum_support_coeff_smul_of]
  simp only [Multiset.map_bind,Multiset.map_replicate,Multiset.sum_bind,Multiset.sum_replicate]
  change ∑ x ∈ Z.support, (coeff x Z).toNat • of x = _
  apply Finset.sum_congr rfl
  intro x _
  rw [← natCast_zsmul,Int.toNat_of_nonneg (hn x)]

lemma effdeg {A : Type} (s : Multiset A) : deg₁ A (s.map of).sum = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add,ih,deg₁,lift_apply_of,Multiset.card_cons]
    push_cast; abel

abbrev Unram (φ : W.Point →+ V.Point) (ρ : V.FunctionField →+* W.FunctionField) :=
  ∀ U g, coeff U (divisor (Units.map ρ.toMonoidHom g)) = coeff (φ U) (divisor g)

lemma onto_of_orders {φ : W.Point →+ V.Point} {ρ : V.FunctionField →+* W.FunctionField}
    (hu : Unram φ ρ) : Function.Surjective φ := by
  intro A
  by_contra h
  have ha : A ≠ 0 := fun e => h ⟨0,(map_zero φ).trans e.symm⟩
  let g := (Units.map ρ.toMonoidHom (vertical V (xCoord A)))⁻¹
  have he (U) : coeff U (divisor g) = (if φ U = 0 then 2 else 0) := by
    have hn : φ U ≠ -A := fun e => h ⟨-U,by rw [map_neg,e,neg_neg]⟩
    unfold g
    rw [divisor_inv,map_neg,hu U _,vert A ha]
    by_cases h0 : φ U = 0 <;> simp [h0,Ne.symm ha,Ne.symm (neg_ne_zero.mpr ha),hn,show φ U ≠ A from fun e => h ⟨_,e⟩]
  obtain ⟨s,hs⟩ := eff (divisor g) (by intro x; rw [he]; split <;> decide)
  have hd := effdeg s
  rw [hs,(rep_divisor g).2] at hd
  have hz : s = 0 := Multiset.card_eq_zero.mp (by omega)
  have ht := he 0
  simp [← hs,hz] at ht

lemma vord {U : W.Point} (h : U ≠ -U) :
    coeff U (divisor (vertical W (xCoord U))) = 1 := by
  have hn : U ≠ 0 := fun e => h (by rw [e,neg_zero])
  simp [vert U hn,hn,h]

open Polynomial Filter

theorem quotient_orders {d : ℕ} (M : RationalPointMap E D d) (hd : 0 < d)
    (h2 : (2 : L) ≠ 0) (Q : E.Point) (ho : addOrderOf Q = d)
    (hk : ∀ U, M.map U = 0 ↔ ∃ i : ℕ, U = i • Q) :
    ∃ ρ, PullLaw M.map ρ ∧ ρ (fieldX D.curve) = ratX M ∧ Unram M.map ρ ∧ Function.Surjective M.map := by
  let : NeZero d := ⟨hd.ne'⟩
  have hf : ∀ R, {P | M.map P = R}.Finite := by
    apply finite_fiber
    refine (Set.finite_range (fun i : Fin d => i.val • Q)).subset ?_
    intro U hU
    obtain ⟨i,rfl⟩ := (hk U).mp hU
    exact ⟨⟨i%d,Nat.mod_lt _ hd⟩, (nsmul_eq_nsmul_iff_modEq ..).mpr (by rw [ho]; exact Nat.mod_modEq ..)⟩
  obtain ⟨ρ,H,hX⟩ := rat_pull M hd h2 hf
  obtain ⟨e,he⟩ := H.factors
  have ha : ∀ᶠ U in cofinite, ∀ i : Fin d, M.denominator.eval (xCoord (U + i.val • Q)) ≠ 0 :=
    eventually_all.mpr fun i => (Equiv.addRight (i.val • Q)).injective.tendsto_cofinite.eventually
      (poly_avoid (denom_ne M hd) E)
  obtain ⟨U,hn,ha⟩ := ((avoid_sign hf).and ha).exists
  let A (i : Fin d) := U + i.val • Q
  have hA (i) : M.map (A i) = M.map U := by
    rw [show A i = _ from rfl,map_add,(hk _).mpr ⟨i.val,rfl⟩,add_zero]
  have hn' (i) : A i ≠ -A i := by
    intro h
    have he := congrArg M.map h
    rw [map_neg,hA] at he
    exact hn he
  have hp (i) := (two_free (hn' i)).1
  let x (i) := xCoord (A i)
  have hi : Function.Injective x := by
    intro i j h
    rcases Point.eq_or_eq_neg_of_xCoord_eq (hp i) (hp j) h with h|h
    · have he := nsmul_eq_nsmul_iff_modEq.mp (add_left_cancel h : i.val • Q = j.val • Q)
      rwa [ho,Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,← Fin.ext_iff] at he
    · have he := congrArg M.map h
      rw [map_neg,hA,hA] at he
      exact (hn he).elim
  let a := xCoord (M.map U)
  let B := M.numerator - C a * M.denominator
  have hb (i) : B.eval (x i) = 0 := by
    have h := (rat_value M (hp i) (ha i)).2
    rw [hA,eq_div_iff (ha i)] at h
    rw [show B = _ from rfl,eval_sub,eval_mul,eval_C,sub_eq_zero]
    exact h.symm
  obtain ⟨b,hb'⟩ := dvd_iff_isRoot.mpr (show B.IsRoot (x 0) from hb 0)
  let g := Units.map ρ.toMonoidHom (vertical D.curve a)
  let v := vertical E.curve (x 0)
  let evp := eval₂RingHom (coefficient E.curve) (fieldX E.curve)
  have hd' : evp M.denominator ≠ 0 := (reg_poly (hp 0) _).ne_zero (ha 0)
  have heq : g.val * evp M.denominator = evp B := by
    change ρ (vertical D.curve a).val * _ = _
    rw [vert_val,map_sub,hX,H.1]
    change (evp M.numerator / evp M.denominator - _) * _ = _
    rw [sub_mul, div_mul_cancel₀ _ hd',show B = M.numerator - _ from rfl,map_sub,map_mul]
    simp [evp]
  have hbn : B ≠ 0 := fun h => (mul_ne_zero g.ne_zero hd') (by rw [heq,h,map_zero])
  have hdeg : B.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans ((max_le_max le_rfl (natDegree_C_mul_le _ _)).trans_eq M.rational_degree)
  have hbi : b.eval (x 0) ≠ 0 := by
    intro hz
    have hne : b ≠ 0 := fun h => hbn (by rw [hb',h,mul_zero])
    apply hne
    apply b.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hi
    · intro i
      by_cases h : i = 0
      · rwa [h]
      have hh := hb i
      rw [hb',eval_mul,eval_sub,eval_X,eval_C] at hh
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (mt (fun e => hi e) h))
    rw [Fintype.card_fin]
    rw [hb',natDegree_mul (X_sub_C_ne_zero _) hne,natDegree_X_sub_C] at hdeg
    omega
  have hw : (g / v).val = evp b / evp M.denominator := by
    rw [Units.val_div_eq_div_val,div_eq_div_iff v.ne_zero hd',heq,hb',map_mul,map_sub,vert_val,mul_comm]
    simp [evp]
  have hz := regular_unit (hp 0) (f := g / v)
    (hw.symm ▸ (reg_poly (hp 0) b).div (reg_poly (hp 0) _) (ha 0)) (div_ne_zero hbi (ha 0))
  rw [divisor_div,map_sub,show coeff (A 0) (divisor v) = 1 from vord (hn' 0)] at hz
  unfold g a at hz
  rw [he,hA,vord hn] at hz
  have hu : Unram M.map ρ := by intro P f; rw [he,show e = 1 by omega,mul_one]
  exact ⟨ρ,H,hX,hu,onto_of_orders hu⟩


theorem lang_orders {q p : ℕ} [Fact p.Prime] [CharP L p]
    (hq : 1 < q) (hq' : ∃ n, q = p^n) (h2 : (2 : L) ≠ 0)
    (π : E.Point →+ E.Point) (hi : Function.Injective π)
    (hx : ∀ U, xCoord (π U) = xCoord U ^ q) (hy : ∀ U, yCoord (π U) = yCoord U ^ q)
    (Q : E.Point) (hf : π Q = Q) (hn : Q ≠ -Q) :
    let l := π - AddMonoidHom.id _
    ∃ ξ, PullLaw l ξ ∧ Unram l ξ ∧ Function.Surjective l := by
  intro l
  have hb : (X^q - X : L[X]) ≠ 0 := sub_ne_zero.mpr fun h => by
    have := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_X] at this
    omega
  have ha : ∀ᶠ U in cofinite, xCoord (π U) ≠ xCoord U := by
    filter_upwards [poly_avoid hb E] with U h
    simpa [hx,sub_ne_zero] using h
  have hk : ∀ R, {U | l U = R}.Finite := finite_fiber (by
    apply Set.Finite.subset (show {U | ¬ xCoord (π U) ≠ xCoord U}.Finite from ha)
    intro U h
    exact fun hn => hn (congrArg xCoord (sub_eq_zero.mp h)))
  let X := fieldX E.curve
  let Y := fieldY E.curve
  let c := coefficient E.curve
  let r := (Y^q + Y) / (X^q - X)
  let u := r^2 - c E.a2 - X^q - X
  let v := -(r*(u-X^q)+Y^q)
  have hreg : ∀ᶠ P in cofinite, ∃ hP : P ≠ 0, l P ≠ 0 ∧
      Regular (ev P hP) u (xCoord (l P)) ∧ Regular (ev P hP) v (yCoord (l P)) := by
    filter_upwards [ha,eventually_cofinite_ne 0] with P h hp
    have hp' := (map_ne_zero_iff π hi).mpr hp
    have he := secant hp' (neg_ne_zero.mpr hp) (by rwa [Point.xCoord_neg])
    rw [hx] at h
    simp only [Point.xCoord_neg,neg_y,hx,hy,sub_neg_eq_add,addY,negAddY,negY,addX,
      show E.curve.a₁ = 0 from rfl,show E.curve.a₃ = 0 from rfl,zero_mul,add_zero,sub_zero] at he
    refine ⟨hp,sub_ne_zero.mpr (fun e => h ((hx P).symm.trans (congrArg xCoord e))),?_⟩
    change Regular _ _ (xCoord (π P + -P)) ∧ Regular _ _ (yCoord (π P + -P))
    rw [he.1,he.2]
    have hr := (((ry hp).power q).add (ry hp)).div (((rx hp).power q).sub (rx hp)) (sub_ne_zero.mpr h)
    have ht := (((hr.power 2).sub (regular_coeff hp E.a2)).sub ((rx hp).power q)).sub (rx hp)
    exact ⟨ht,((hr.mul (ht.sub ((rx hp).power q))).add ((ry hp).power q)).neg⟩
  obtain ⟨ξ,H,hX⟩ := field_of_regular l hk u v hreg
  obtain ⟨e,he⟩ := H.factors
  have hp := (two_free hn).1
  let w := vertical E.curve (xCoord Q)
  let g := Units.map ξ.toMonoidHom w
  have hw : w.val = X - c (xCoord Q) := vert_val _
  have hs : X^q - X = w.val * (w.val^(q-1) - 1) := by
    have h : w.val^q = X^q - c (xCoord Q) := by
      obtain ⟨m,hm⟩ := hq'
      have hh : xCoord Q ^ q = xCoord Q := by rw [← hx,hf]
      have : CharP E.curve.toAffine.FunctionField p := ⟨fun n => by
        rw [← map_natCast (coefficient E.curve), map_eq_zero_iff _ (coefficient E.curve).injective,CharP.cast_eq_zero_iff L p]⟩
      rw [hw,hm,sub_pow_char_pow (p := p),← map_pow,← hm,hh]
    rw [mul_sub,← pow_succ',Nat.sub_add_cancel hq.le,h,mul_one,hw]
    ring
  have hr : Regular (ev Q hp) w.val 0 := by
    rw [hw]
    simpa only [sub_self] using (rx hp).sub (regular_coeff hp (xCoord Q))
  have hyq : yCoord Q ^ q = yCoord Q := by rw [← hy,hf]
  have hnum := ((ry hp).power q).add (ry hp)
  rw [hyq,← two_mul] at hnum
  have hd := (hr.power (q-1)).sub (regular_coeff hp 1)
  rw [map_one,zero_pow (by omega : q-1 ≠ 0),zero_sub] at hd
  have ht := (hnum.div hd (neg_ne_zero.mpr one_ne_zero)).power 2
  have hzero := (((ht.sub ((regular_coeff hp E.a2).mul (hr.power 2))).sub
    (((rx hp).power q).mul (hr.power 2))).sub ((rx hp).mul (hr.power 2)))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at hzero
  have hgv : (g * (w*w)).val =
      ((Y^q+Y)/(w.val^(q-1)-1))^2 - c E.a2*w.val^2 - X^q*w.val^2 - X*w.val^2 -
        c (xCoord Q)*w.val^2 := by
    rw [Units.val_mul, Units.val_mul,← sq]
    change ξ w.val * _ = _
    conv_lhs => lhs; arg 2; rw [hw]
    rw [map_sub,H.1,hX]
    unfold u r
    rw [hs,div_mul_eq_div_div_swap]
    field_simp
    ring
  have hfinal := hzero.sub ((regular_coeff hp (xCoord Q)).mul (hr.power 2))
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hfinal
  have ho := regular_unit hp (f := g*(w*w)) (by rw [hgv]; exact hfinal)
    (pow_ne_zero 2 (div_ne_zero (mul_ne_zero h2 (two_free hn).2) (neg_ne_zero.mpr one_ne_zero)))
  have hw0 : coeff (0 : E.Point) (divisor w) = -2 := by
    simp [w,vert Q hp,Ne.symm hp,Ne.symm (neg_ne_zero.mpr hp)]
  rw [divisor_mul,divisor_mul,map_add,map_add,show coeff Q (divisor w) = 1 from vord hn] at ho
  unfold g at ho
  rw [he,show l Q = 0 from sub_eq_zero.mpr hf,hw0] at ho
  have hu : Unram l ξ := by intro U f; rw [he,show e = 1 by omega,mul_one]
  exact ⟨ξ,H,hu,onto_of_orders hu⟩
