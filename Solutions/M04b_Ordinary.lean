import Solutions.M04b_Basic

noncomputable section
namespace FixedDLP.Prove2Me.M04b
open FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
set_option maxHeartbeats 1200000

variable {k K : Type} [Field k] [Field K]

open _root_.FiniteField
variable [Fintype k] [DecidableEq k]

lemma two_ne (h : ringChar k ≠ 2) : (2 : k) ≠ 0 := by
  intro hh
  have hd := (CharP.cast_eq_zero_iff k (ringChar k) 2).mp (by simpa using hh)
  exact h ((Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_left (by intro he; have := CharP.cast_eq_zero k (ringChar k); simp [he] at this))

lemma roots_count (z : k) (h : ringChar k ≠ 2) :
    (Nat.card {y : k // y ^ 2 = z} : k) = 1 + z ^ (Fintype.card k / 2) := by
  have hq := odd_card_of_char_ne_two h
  have hpos := Fintype.card_pos (α := k)
  have hq' := Fintype.one_lt_card (α := k)
  by_cases hz : z = 0
  · subst z
    have hu : Nat.card {y : k // y ^ 2 = 0} = 1 := by
      simp [Nat.card_eq_one_iff_unique, show ∀ y : k, y^2 = 0 ↔ y = 0 from fun y => by simp]
    simp [hu, zero_pow (show Fintype.card k / 2 ≠ 0 by omega)]
  rcases pow_dichotomy h hz with he|he
  · obtain ⟨u,hu⟩ := IsSquare.exists_sq _ ((isSquare_iff h hz).mpr he)
    have ht : (2 : k) ≠ 0 := two_ne h
    have hn : u ≠ -u := by
      intro e
      have hh : 2 * u = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp e.symm
      exact hz (by rw [hu,(mul_eq_zero.mp hh).resolve_left ht]; simp)
    have hc : Nat.card {y : k // y ^ 2 = z} = 2 := by
      apply Nat.card_eq_two_iff.mpr
      refine ⟨⟨u,hu.symm⟩,⟨-u,by simp [hu]⟩,fun e => hn (congrArg Subtype.val e),?_⟩
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.ext_iff]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (y.property.trans hu)
    rw [hc,he]; norm_num
  · haveI : IsEmpty {y : k // y ^ 2 = z} := ⟨fun y => by
      have hh := (isSquare_iff h hz).mp (by exact ⟨y.val, by rw [← sq, y.property]⟩)
      rw [he] at hh
      exact two_ne h (by simpa [one_add_one_eq_two] using neg_eq_iff_add_eq_zero.mp hh)⟩
    simp [he]

lemma sumPowers (i : ℕ) (hi : 0 < i) :
    ∑ x : k, x ^ i = if Fintype.card k - 1 ∣ i then (-1 : k) else 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, zero_pow hi.ne', zero_add,
    ← _root_.FiniteField.sum_pow_units]
  exact Fintype.sum_equiv (show {x : k // x ≠ 0} ≃ kˣ from
    ⟨fun x => Units.mk0 x.val x.property, fun u => ⟨u.val,u.ne_zero⟩,
      fun _ => rfl,fun _ => Units.ext rfl⟩) _ _ (fun _ => rfl)

lemma sum_eval (G : k[X]) (hb : G.natDegree < 2 * (Fintype.card k - 1))
    (hl : Fintype.card k - 1 ≤ G.natDegree) :
    ∑ x : k, G.eval x = -G.coeff (Fintype.card k - 1) := by
  have hq := Fintype.one_lt_card (α := k)
  simp_rw [eval_eq_sum_range]
  rw [Finset.sum_comm,Finset.sum_eq_single (Fintype.card k - 1)]
  · rw [← Finset.mul_sum,sumPowers _ (by omega),if_pos (dvd_refl _),mul_neg_one]
  · intro i hi hn
    rw [← Finset.mul_sum]
    by_cases hz : i = 0
    · simp [hz,cast_card_eq_zero]
    rw [sumPowers _ (by omega), if_neg, mul_zero]
    intro he
    have := Nat.le_of_dvd (by omega : 0 < i) he
    have hh : Fintype.card k - 1 ∣ i - (Fintype.card k - 1) := Nat.dvd_sub he (dvd_refl _)
    have := Nat.le_of_dvd (by omega : 0 < i - (Fintype.card k - 1)) hh
    simp at hi
    omega
  · simp; omega

lemma card_mod (E : CubicModel k) [E.curve.IsElliptic] (h : ringChar k ≠ 2) :
    (Nat.card E.Point : k) = 1 - (E.polynomial ^ (Fintype.card k / 2)).coeff (Fintype.card k - 1) := by
  classical
  let e : {r : k × k // E.curve.toAffine.Equation r.1 r.2} ≃
      Σ x : k, {y : k // y^2 = E.polynomial.eval x} :=
    { toFun := fun r => ⟨r.val.1,r.val.2,(eqn E).mp (equation_iff_nonsingular.mp r.property)⟩
      invFun := fun r => ⟨(r.1,r.2.val),equation_iff_nonsingular.mpr ((eqn E).mpr r.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← WeierstrassCurve.pointCount_eq_card_point, WeierstrassCurve.pointCount_def,
    Nat.card_congr e,Nat.card_sigma,Nat.cast_add,Nat.cast_sum,Nat.cast_one]
  simp_rw [roots_count _ h, ← eval_pow]
  have hq := odd_card_of_char_ne_two h
  have hq' := Fintype.one_lt_card (α := k)
  rw [Finset.sum_add_distrib, sum_eval _ (by rw [natDegree_pow,poly_degree]; omega)
    (by rw [natDegree_pow,poly_degree]; omega)]
  simp [cast_card_eq_zero, sub_eq_add_neg,add_comm]

variable {p : ℕ} [Fact p.Prime] [CharP k p]

lemma step (G H : k[X]) (a : ℕ) (hb : G.natDegree < 2*p - 1) :
    (G * H ^ p).coeff (p - 1 + a*p) = G.coeff (p-1) * H.coeff a ^ p := by
  have hp := (Fact.out : p.Prime).pos
  rw [← map_frobenius_expand,coeff_mul,Finset.sum_eq_single (p-1,a*p)]
  · rw [coeff_map,coeff_expand_mul hp]; rfl
  · rintro ⟨i,j⟩ hij hn
    simp at hij
    simp only [coeff_map,coeff_expand hp]
    split_ifs with hj
    · obtain ⟨b,rfl⟩ := hj
      have hi : 2*p - 1 ≤ i := by
        rcases lt_trichotomy a b with h|h|h
        · have := Nat.mul_le_mul_left p h
          rw [Nat.mul_succ,mul_comm p a] at this
          omega
        · subst b
          rw [mul_comm p a] at hij
          exact False.elim (hn (Prod.ext (by simpa using hij) (by simp [mul_comm])))
        · have := Nat.mul_le_mul_left p h
          rw [Nat.mul_succ,mul_comm p a] at this
          omega
      rw [coeff_eq_zero_of_natDegree_lt (hb.trans_le hi),zero_mul]
    · simp
  · simp

lemma ordinary_iff (E : CubicModel k) [E.curve.IsElliptic] (hp3 : 3 ≤ p)
    (m : ℕ) (hm : Fintype.card k = p^m) :
    E.Ordinary p ↔ (Nat.card E.Point : k) ≠ 1 := by
  have hp := (Fact.out : p.Prime)
  have hh : ringChar k ≠ 2 := by rw [ringChar.eq k p]; omega
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := hp.odd_of_ne_two (by omega)
  have hi (i : ℕ) : (E.polynomial ^ (p^(i+1)/2)).coeff (p^(i+1)-1) ≠ 0 ↔ E.Ordinary p := by
    induction i with
    | zero =>
      simp only [zero_add,pow_one,CubicModel.Ordinary]
      rw [show p/2 = (p-1)/2 by omega]
    | succ i ih =>
      set a := p^(i+1)
      have ha : Odd a := ho.pow
      have h1 : a*p/2 = (p-1)/2 + a/2 * p := by
        obtain ⟨b,hb⟩ := ha
        have hx : a*p = 2*(b*p) + p := by rw [hb]; ring
        rw [hx,show a/2 = b by omega]
        omega
      have h2 : a*p-1 = p-1+(a-1)*p := by
        rw [Nat.sub_mul,one_mul]; have : p ≤ a*p := by nlinarith [show 0 < a from ha.pos]
        omega
      rw [pow_succ p (i+1),h1,h2,pow_add,pow_mul,step _ _ _ (by rw [natDegree_pow,poly_degree]; omega),
        mul_ne_zero_iff, pow_ne_zero_iff hp.pos.ne',ih]
      exact and_self_iff
  obtain _|m := m
  · simp at hm
    exact False.elim ((Fintype.one_lt_card (α := k)).ne' hm)
  rw [card_mod _ hh, hm]
  simpa only [ne_eq, sub_eq_self] using (hi m).symm

