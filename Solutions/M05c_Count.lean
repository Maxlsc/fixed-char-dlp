import Solutions.M05c_Forms

namespace FixedDLP.Prove2Me.M05c
open FixedDLP
open FixedPrimeDLP (Word)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {k T : Type} [Field k] [Fintype k] [CommRing T]

def bit (P : Prop) : T := if P then 1 else 0

theorem bit_unique {α : Type} [Fintype α] (P : α → Prop) (h : ∃! a, P a) :
    (∑ a, bit (P a) : T) = 1 := by
  obtain ⟨a,ha,hu⟩ := h
  have he (b) : P b ↔ b=a := ⟨hu b,fun e => e.symm ▸ ha⟩
  simp [he,bit]

theorem bit_and (P Q : Prop) : (bit (P ∧ Q) : T) = bit P * bit Q := by
  by_cases h : P <;> simp [bit,h]

def roots (d : k) : T := ∑ x : k, bit (x^2=d)

theorem binary_quad (h : (2:k) ≠ 0) (a b c : k) :
    (∑ i : Option k, bit (a * p1Coordinates i 0 ^ 2 +
      b * p1Coordinates i 0 * p1Coordinates i 1 + c * p1Coordinates i 1 ^ 2 = 0) : T) =
    roots (b^2-4*a*c) + (Fintype.card k:T) * bit (a=0 ∧ b=0 ∧ c=0) := by
  rw [Fintype.sum_option]
  simp only [p1Coordinates,Matrix.cons_val_zero,Matrix.cons_val_one,one_pow,zero_pow (by decide : 2≠0),
    mul_one,mul_zero,add_zero]
  by_cases ha : a=0
  · subst a
    simp only [zero_mul,zero_add,mul_zero,sub_zero,true_and]
    by_cases hb : b=0
    · subst b
      have hs : (roots (0:k) : T) = 1 := by simp [roots,bit]
      by_cases hc : c=0 <;> simp [hs,hc,bit,nsmul_eq_mul]
    have hu : (∑ i : k, bit (b*i+c=0) : T) = 1 :=
      bit_unique _ ⟨-c/b,by dsimp; rw [mul_div_cancel₀ _ hb,neg_add_cancel],fun i e =>
        (eq_div_iff hb).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left e)⟩
    have hne : b ≠ -b := by
      intro he
      exact mul_ne_zero h hb (by rw [two_mul,← sub_neg_eq_add,← he,sub_self])
    have hs : (roots (b^2) : T) = 1+1 := by
      have step (x : k) : (bit (x^2=b^2) : T) = bit (x=b)+bit (x= -b) := by
        by_cases hx : x=b
        · subst x; simp [bit,hne]
        simp [bit,sq_eq_sq_iff_eq_or_eq_neg,hx]
      unfold roots
      simp_rw [step,Finset.sum_add_distrib]
      simp [bit]
    rw [hu,hs]
    simp [bit,hb]
  · let e : k ≃ k := (Equiv.mulLeft₀ (2*a) (mul_ne_zero h ha)).trans (Equiv.addRight b)
    have he (x : k) : a*x^2+b*x+c=0 ↔ e x ^ 2 = b^2 - 4*a*c := by
      change _ ↔ (2*a*x+b)^2 = _
      rw [← sub_eq_zero (a:=(2*a*x+b)^2),
        show (2*a*x+b)^2 - (b^2-4*a*c) = (2^2*a) * (a*x^2+b*x+c) by ring,
        mul_eq_zero,or_iff_right (mul_ne_zero (pow_ne_zero _ h) ha)]
    rw [show (bit (a=0) : T) = 0 by simp [bit,ha],zero_add,
      show (bit (a=0 ∧ b=0 ∧ c=0) : T) = 0 by simp [bit,ha],mul_zero,add_zero]
    exact Fintype.sum_equiv e _ _ (fun x => congrArg bit (propext (he x)))

def propM (F H : M k) : Prop := ∃ u : k, u ≠ 0 ∧ F = u • H

omit [Fintype k] in
theorem wedge_zero (F H : M k) (hf : F.det ≠ 0) (hh : H.det ≠ 0) :
    (F 0 0 * H 0 1 - F 0 1 * H 0 0 = 0 ∧
     F 0 0 * H 1 1 - F 0 1 * H 1 0 + (F 1 0 * H 0 1 - F 1 1 * H 0 0) = 0 ∧
     F 1 0 * H 1 1 - F 1 1 * H 1 0 = 0) ↔ propM F H := by
  constructor
  · rintro ⟨a,b,c⟩
    let u := (F 0 0 * H 1 1 - F 0 1 * H 1 0) / H.det
    have he : F = u • H := by
      ext i j
      rw [Matrix.smul_apply,smul_eq_mul]
      unfold u
      rw [div_mul_eq_mul_div,eq_div_iff hh, Matrix.det_fin_two]
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one]
      · linear_combination -H 1 0 * a
      · linear_combination -H 1 1 * a
      · linear_combination H 0 0 * c - H 1 0 * b
      · linear_combination H 0 1 * c - H 1 1 * b
    exact ⟨u,fun hu => hf (by rw [he,hu,zero_smul,Matrix.det_fin_two]; simp),he⟩
  · rintro ⟨u,_,rfl⟩
    simp only [Matrix.smul_apply,smul_eq_mul]
    exact ⟨by ring,by ring,by ring⟩

omit [Fintype k] in
theorem wedge_eval (a b c d : k) (y : Option k) (he : a*p1Coordinates y 0 + b*p1Coordinates y 1 = 0)
    (hu : ∃! j : Option k, a*p1Coordinates j 0 + b*p1Coordinates j 1 = 0) :
    c*p1Coordinates y 0 + d*p1Coordinates y 1 = 0 ↔ a*d-b*c = 0 := by
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! e
    exact (by simp : (none : Option k) ≠ some 0) (hu.unique (y₁:=none) (y₂:=some 0) (by simp [e]) (by simp [e]))
  cases y with
  | none =>
    simp [p1Coordinates] at he ⊢
    rw [he,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero,or_iff_right (hn.resolve_left (by simp [he]))]
  | some x =>
    simp [p1Coordinates] at he ⊢
    have hb := eq_neg_of_add_eq_zero_right he
    have ha : a ≠ 0 := fun h => (hn.resolve_left (by simp [h])) (by simp [h,hb])
    rw [hb,show a*d- -(a*x)*c = a*(c*x+d) by ring,mul_eq_zero,or_iff_right ha]

/-- Eliminate the right projective coordinate using the first graph. The
remaining binary quadratic counts the common eigenlines. -/
theorem common (h : (2:k) ≠ 0) (F H : M k) (hf : F.det ≠ 0) (hh : H.det ≠ 0) :
    (∑ i, ∑ j, bit (ev F i j = 0) * bit (ev H i j = 0) : T) =
    roots (quadraticDiscriminant F H) + (Fintype.card k:T) * bit (propM F H) := by
  let a := F 0 0 * H 0 1 - F 0 1 * H 0 0
  let b := F 0 0 * H 1 1 - F 0 1 * H 1 0 + (F 1 0 * H 0 1 - F 1 1 * H 0 0)
  let c := F 1 0 * H 1 1 - F 1 1 * H 1 0
  have hd : quadraticDiscriminant F H = b^2 - 4*a*c := by
    rw [quadraticDiscriminant,pol,Matrix.det_fin_two,Matrix.det_fin_two]
    unfold a b c
    ring
  rw [hd,← wedge_zero F H hf hh,← binary_quad h a b c]
  apply Fintype.sum_congr
  intro i
  let u (A : M k) (j : Fin 2) := p1Coordinates i 0 * A 0 j + p1Coordinates i 1 * A 1 j
  have e (A : M k) (y : Option k) : ev A i y =
      u A 0 * p1Coordinates y 0 + u A 1 * p1Coordinates y 1 := by
    simp only [ev,u,Fin.sum_univ_two]; ring
  have hu := graph_row F hf i
  simp_rw [e] at hu ⊢
  obtain ⟨y,hy,uniq⟩ := hu
  rw [Finset.sum_eq_single y]
  · rw [show (bit (_ = (0:k)) : T) = 1 from if_pos hy,one_mul,
      wedge_eval _ _ _ _ _ hy ⟨y,hy,uniq⟩]
    congr 2
    unfold a b c u
    ring
  · intro j _ hj
    simp [bit,show ¬ (u F 0 * p1Coordinates j 0 + u F 1 * p1Coordinates j 1 = 0) from
      fun hj' => hj (uniq j hj')]
  · simp

end
end FixedDLP.Prove2Me.M05c
