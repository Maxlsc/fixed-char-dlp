import Solutions.M04b_Split

noncomputable section
namespace FixedDLP.Prove2Me.M04b
open WeierstrassCurve WeierstrassCurve.Affine TauCeti
set_option maxHeartbeats 1000000

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma two_map (f : A →+ B) (hi : Function.Injective f) (x : A) :
    2 • f x = 0 ↔ 2 • x = 0 := by
  rw [← map_nsmul, ← map_zero f, hi.eq_iff]

lemma kernel_size (f : A →+ B) (Q : A) (hq : 0 < addOrderOf Q)
    (hk : ∀ U, f U = 0 ↔ ∃ j : ℕ, U = j • Q) :
    Nat.card f.ker = addOrderOf Q := by
  have e : f.ker = AddSubgroup.zmultiples Q := by
    ext x
    exact (hk x).trans (cyclic_iff hq).symm
  rw [e, Nat.card_zmultiples]

lemma eq_of_two {C : Type} (hc : Nat.card C = 2) (z x y : C) (hx : x ≠ z) (hy : y ≠ z) :
    x = y := by
  obtain ⟨a,b,_,hu⟩ := Nat.card_eq_two_iff.mp hc
  have h (u : C) : u = a ∨ u = b := by
    change u ∈ ({a,b} : Set C)
    rw [hu]
    trivial
  have := h x
  have := h y
  have := h z
  grind

/-- A nonzero two-torsion point outside an even order image forces full splitting. -/
lemma split_of_outside [Finite B] (f : A →+ B) (he : 2 ∣ Nat.card f.range)
    (hd : Nat.card (D B) ∣ 4) (y : B) (hy : 2 • y = 0) (ho : y ∉ f.range) :
    Nat.card (D B) = 4 := by
  obtain ⟨x,hx,h2⟩ := even_pt he
  have hx0 : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hx2 : 2 • x.val = 0 := congrArg Subtype.val h2
  have hn : Nat.card (D B) ≠ 2 := by
    intro h
    rcases two_classify h hx0 hx2 hy with h'|h'
    · exact ho (h' ▸ f.range.zero_mem)
    · exact ho (h' ▸ x.property)
  have hpos : 0 < Nat.card (D B) := Nat.card_pos
  have hle := Nat.le_of_dvd (by decide) hd
  have hxo : addOrderOf x.val = 2 := addOrderOf_eq_prime hx2 hx0
  have hd2 := two_ge (A := B) (hxo ▸ addOrderOf_dvd_natCard x.val)
  omega

end

variable {k : Type} [Field k] [Fintype k] [dec : DecidableEq k]
  {W V : WeierstrassCurve k} [W.IsElliptic] [V.IsElliptic]

lemma two_bound (W : WeierstrassCurve k) [W.IsElliptic] (h2 : (2 : k) ≠ 0) :
    Nat.card (D W.toAffine.Point) ∣ 4 := by
  cases Subsingleton.elim (Classical.decEq k) dec
  exact two_dvd W h2

/-- On geometric two-torsion the quotient has kernel exactly the two rational points.
Its image therefore has just one nonzero element, which Frobenius fixes. -/
lemma quotient_split (φ : Isogeny W.toAffine V.toAffine) (Q : W.toAffine.Point)
    (h2 : (2 : k) ≠ 0) (hq : 0 < addOrderOf Q) (he : 2 ∣ addOrderOf Q)
    (hm : 2 * addOrderOf Q ∣ Nat.card W.toAffine.Point)
    (hf : Nat.card (D W.toAffine.Point) = 2)
    (hk : ∀ U, proj φ U = 0 ↔ ∃ j : ℕ, U = j • Q)
    (hL : ∀ (L : Type) [Field L] [DecidableEq L] [Algebra k L] U,
      extMap φ L U = 0 ↔ ∃ j : ℕ, U = j • up W L Q) :
    Nat.card (D V.toAffine.Point) = 4 := by
  classical
  have hc := kernel_size (proj φ) Q hq hk
  rw [count_hom (proj φ), hc] at hm
  have hr := Nat.dvd_of_mul_dvd_mul_right hq hm
  let K := AlgebraicClosure k
  let H := D (W⁄K).toAffine.Point
  let g := (extMap φ K).comp H.subtype
  have ht : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr h2
  have hH : Nat.card H = 4 := geometric_two _ ht
  have hker : g.ker.map H.subtype = (D W.toAffine.Point).map (up W K) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨j,hj⟩ := (hL K a.val).mp ha
      rw [← map_nsmul] at hj
      refine ⟨j • Q,(two_map (up W K) up_inj _).mp ?_,hj.symm⟩
      rw [← hj]
      exact a.property
    · rintro ⟨a,ha,rfl⟩
      have hz := uniqueKilled (proj φ) hf (hc.symm ▸ he) a ha
      refine ⟨⟨up W K a,(two_map (up W K) up_inj _).mpr ha⟩,?_,rfl⟩
      change extMap φ K (up W K a) = 0
      rw [ext_up,hz,map_zero]
  have hg := congrArg (fun S : AddSubgroup (W⁄K).toAffine.Point => Nat.card S) hker
  rw [AddSubgroup.card_map_of_injective H.subtype_injective,
    AddSubgroup.card_map_of_injective up_inj, hf] at hg
  rw [count_hom g,hg] at hH
  have hcard : Nat.card g.range = 2 := by omega
  have : Finite g.range := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨y,hy,_⟩ := even_pt (A := g.range) (by omega)
  obtain ⟨a,ha⟩ := y.property
  have hne : g a ≠ 0 := fun hz => hy (Subtype.ext (ha.symm.trans hz))
  have hfr : fr V K (g a) = g a := by
    let b : H := ⟨fr W K a.val, by
      rw [two_form,← map_nsmul,show 2 • a.val = 0 from a.property,map_zero]⟩
    have hb : g b = fr V K (g a) := fr_geo φ a.val
    have hn : g b ≠ 0 := by
      rw [hb]
      intro h
      apply hne
      apply Point.map_injective (W' := V.toAffine) (_root_.FiniteField.frobeniusAlgHom k K)
      rw [map_zero]
      exact h
    rw [← hb]
    exact congrArg Subtype.val (eq_of_two hcard 0 ⟨g b,⟨b,rfl⟩⟩ ⟨g a,⟨a,rfl⟩⟩
      (fun h => hn (congrArg Subtype.val h)) (fun h => hne (congrArg Subtype.val h)))
  obtain ⟨t,ht⟩ := (fixed_iff _).mp hfr
  refine split_of_outside (proj φ) hr (two_bound V h2) t ((two_map (up V K) up_inj _).mp ?_) ?_
  · rw [ht, ← map_nsmul, show 2 • a = 0 from Subtype.ext a.property, map_zero]
  · rintro ⟨s,rfl⟩
    have hs : extMap φ K (a.val - up W K s) = 0 := by
      rw [map_sub,ext_up,ht]
      exact sub_self _
    obtain ⟨j,hj⟩ := (hL K _).mp hs
    have ha' : a.val = up W K (j • Q + s) := by
      rw [map_add,map_nsmul,← hj,sub_add_cancel]
    have hz := uniqueKilled (proj φ) hf (hc.symm ▸ he) (j • Q + s)
      ((two_map (up W K) up_inj _).mp (by rw [← ha']; exact a.property))
    apply hne
    change extMap φ K a.val = 0
    rw [ha',ext_up,hz,map_zero]

end FixedDLP.Prove2Me.M04b
