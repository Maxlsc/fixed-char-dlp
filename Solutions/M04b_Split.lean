import Solutions.M04b_Frob

noncomputable section
namespace FixedDLP.Prove2Me.M04b
open FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
set_option maxHeartbeats 500000

variable {k K : Type} [Field k] [Field K]
local instance : DecidableEq k := Classical.decEq k
local instance : DecidableEq K := Classical.decEq K

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

abbrev D (A : Type) [AddCommGroup A] := (nsmulAddMonoidHom (α := A) 2).ker

lemma two_form (x : A) : x ∈ D A ↔ 2 • x = 0 := Iff.rfl

lemma count_hom (f : A →+ B) : Nat.card A = Nat.card f.range * Nat.card f.ker := by
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

lemma two_count : Nat.card A = Nat.card (twoImage A) * Nat.card (D A) := by
  let f : A →+ A := nsmulAddMonoidHom 2
  have hr : f.range = twoImage A := by
    ext x
    change (∃ y : A, f y = x) ↔ ∃ y : A, 2 • y = x
    rfl
  have hk : f.ker = D A := rfl
  rw [← hr, ← hk]
  exact count_hom f

lemma two_classify (h : Nat.card (D A) = 2) {x : A} (hx : x ≠ 0)
    (hx2 : 2 • x = 0) {y : A} (hy2 : 2 • y = 0) : y = 0 ∨ y = x := by
  let X : D A := ⟨x,hx2⟩
  let Y : D A := ⟨y,hy2⟩
  obtain ⟨a,b,hab,hset⟩ := Nat.card_eq_two_iff.mp h
  have hX : X = a ∨ X = b := by
    have : X ∈ ({a,b} : Set (D A)) := by rw [hset]; simp
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have h0 : (0 : D A) = a ∨ 0 = b := by
    have : (0 : D A) ∈ ({a,b} : Set (D A)) := by rw [hset]; simp
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hX0 : X ≠ 0 := fun e => hx (congrArg Subtype.val e)
  rcases hX with hXa|hXb <;> rcases h0 with h0a|h0b
  · exact False.elim (hX0 (hXa.trans h0a.symm))
  · have hY : Y = a ∨ Y = b := by
      have : Y ∈ ({a,b} : Set (D A)) := by rw [hset]; simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    rcases hY with hYa|hYb
    · right; exact congrArg Subtype.val (hYa.trans hXa.symm)
    · left; exact congrArg Subtype.val (hYb.trans h0b.symm)
  · have hY : Y = a ∨ Y = b := by
      have : Y ∈ ({a,b} : Set (D A)) := by rw [hset]; simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    rcases hY with hYa|hYb
    · left; exact congrArg Subtype.val (hYa.trans h0a.symm)
    · right; exact congrArg Subtype.val (hYb.trans hXb.symm)
  · exact False.elim (hX0 (hXb.trans h0b.symm))

lemma even_pt [Finite A] (he : 2 ∣ Nat.card A) :
    ∃ x : A, x ≠ 0 ∧ 2 • x = 0 := by
  letI := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at he
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card 2 he
  exact ⟨x,by rintro rfl; simp at hx, hx ▸ addOrderOf_nsmul_eq_zero x⟩

lemma two_ge [Finite A] (he : 2 ∣ Nat.card A) : 2 ∣ Nat.card (D A) := by
  obtain ⟨x,hx,h2⟩ := even_pt he
  let y : D A := ⟨x,h2⟩
  have hy : addOrderOf y = 2 :=
    addOrderOf_eq_prime (Subtype.ext h2) (fun h => hx (congrArg Subtype.val h))
  exact hy ▸ addOrderOf_dvd_natCard y

lemma odd_image [Finite A] (hd : Nat.card (D A) ∣ 4)
    (hp : Nat.card A % 4 = 2 ∨ (Nat.card A % 8 = 4 ∧ Nat.card (D A) = 4)) :
    Odd (Nat.card (twoImage A)) ∧
      ∃ b : A, b ≠ 0 ∧ 2 • b = 0 ∧ b ∉ twoImage A := by
  have he : 2 ∣ Nat.card A := by omega
  have h2 := two_ge he
  have hc := two_count (A := A)
  have ho : Odd (Nat.card (twoImage A)) := by
    rw [Nat.odd_iff]
    have hu := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < Nat.card (D A) := Nat.card_pos
    rcases hp with hp|⟨hp,ht⟩
    · have hdcase : Nat.card (D A) = 2 ∨ Nat.card (D A) = 4 := by omega
      rcases hdcase with hd2|hd4
      · rw [hd2] at hc
        omega
      · rw [hd4] at hc
        omega
    · rw [ht] at hc
      omega
  obtain ⟨b,hb,h2b⟩ := even_pt he
  refine ⟨ho,b,hb,h2b,fun hm => ?_⟩
  let x : twoImage A := ⟨b,hm⟩
  have hx : addOrderOf x = 2 :=
    addOrderOf_eq_prime (Subtype.ext h2b) (fun h => hb (congrArg Subtype.val h))
  have hdv := addOrderOf_dvd_natCard x
  rw [hx] at hdv
  rw [Nat.odd_iff] at ho
  omega
end

variable [Fintype k] [Algebra k K]

lemma geometric_two (W : WeierstrassCurve K) [W.IsElliptic] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) :
    Nat.card (D W.toAffine.Point) = 4 := by
  have e : D W.toAffine.Point = AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := by
    ext x
    change 2 • x = 0 ↔ (2 : ℤ) • x = 0
    norm_num [two_smul]
  rw [e]
  have h := W.natCard_torsionBy (n := (2 : ℤ)) (by norm_num; exact h2)
  simpa using h

lemma two_dvd (W : WeierstrassCurve k) [W.IsElliptic] (h2 : (2 : k) ≠ 0) :
    Nat.card (D W.toAffine.Point) ∣ 4 := by
  classical
  let L := AlgebraicClosure k
  have hl : (2 : L) ≠ 0 := by
    intro hz
    apply h2
    apply (algebraMap k L).injective
    have hcast : algebraMap k L (2 : k) = (2 : L) := rfl
    rw [hcast, hz]
    simp
  have sub : (D W.toAffine.Point).map (inc W (algebraMap k L)) ≤ D (W.map (algebraMap k L)).toAffine.Point := by
    rintro _ ⟨x,hx,rfl⟩
    rw [two_form, ← map_nsmul, (two_form _).mp hx, map_zero]
  have hm := AddSubgroup.card_map_of_injective
    (K := D W.toAffine.Point) (f := inc W (algebraMap k L)) (inc_inj W (algebraMap k L))
  have hd := AddSubgroup.card_dvd_of_le sub
  rw [hm, geometric_two (W := W.map (algebraMap k L)) hl] at hd
  exact hd

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma uniqueKilled [Finite A] (f : A →+ B) (hD : Nat.card (D A) = 2)
    (hker : 2 ∣ Nat.card f.ker) (z : A) (hz : 2 • z = 0) : f z = 0 := by
  obtain ⟨x,hx,hx2⟩ := even_pt (A := f.ker) hker
  let b : A := x.val
  have hb : b ≠ 0 := fun e => hx (Subtype.ext e)
  have hb2 : 2 • b = 0 := congrArg Subtype.val hx2
  rcases two_classify hD hb hb2 hz with h|h
  · rw [h,map_zero]
  · rw [h]
    exact x.property

end

end FixedDLP.Prove2Me.M04b

