import Solutions.M04b_Frob

noncomputable section
namespace FixedDLP.Prove2Me.M04b
open FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
set_option maxHeartbeats 1200000

variable {k K : Type} [Field k] [Field K]

variable [Fintype k] [DecidableEq k] [DecidableEq K] [Algebra k K]
  {W V : WeierstrassCurve k} [W.IsElliptic] [V.IsElliptic]
  {d : ℕ} (φ : Isogeny W.toAffine V.toAffine) (Q : W.toAffine.Point)

lemma lang_degree (hq : addOrderOf Q = d) (hd : 2 < d)
    (P : (W⁄K).toAffine.Point) (hp : fr W K P = P + up W K Q) (i : ℕ) :
    P.xCoord ^ (Fintype.card k ^ i) = P.xCoord ↔ d ∣ i := by
  have hi := Hom.xCoord_pow_ofIsogeny_baseChangeFrobenius_pointMap W i P
  rw [fr_iter Q P hp, Nat.card_eq_fintype_card] at hi
  have ho : addOrderOf (up W K Q) = d := (addOrderOf_injective _ up_inj _).trans hq
  have pn : P ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_add] at hp
    rw [← hp, addOrderOf_zero] at ho
    omega
  rw [← hi, ← ho, addOrderOf_dvd_iff_nsmul_eq_zero]
  have hn : P + i • up W K Q ≠ 0 := by
    intro h
    have he : P = -(i • up W K Q) := eq_neg_of_add_eq_zero_left h
    rw [he, map_neg, map_nsmul, fr_lift] at hp
    have hz := (left_eq_add).mp hp
    rw [hz, addOrderOf_zero] at ho
    omega
  refine ⟨fun he => ?_, by intro h; rw [h, add_zero]⟩
  have hrep : (P + i • up W K Q).xRep = P.xRep := by
    rw [← Point.some_coords hn, Point.xRep_some, he]
    conv => rhs; rw [← Point.some_coords pn, Point.xRep_some]
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hrep with h|h
  · exact (add_left_cancel (h.trans (add_zero P).symm))
  have hh := congrArg (fr W K) h
  rw [map_add, map_nsmul, fr_lift, map_neg, hp] at hh
  have hz : 2 • up W K Q = 0 := by
    calc _ = (P + up W K Q + i • up W K Q) + (P + up W K Q) -
          (P + i • up W K Q + P) := by abel
         _ = 0 := by rw [hh,h]; abel
  have := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  rw [ho] at this
  exact False.elim (hd.not_ge (Nat.le_of_dvd (by decide) this))

lemma index_exists [IsAlgClosed K] (hq : addOrderOf Q = d)
    (hk : ∀ U, extMap φ K U = 0 ↔ ∃ j : ℕ, U = j • up W K Q) :
    ∃ c : V.toAffine.Point →+ ZMod d,
      (∀ R, c R = 0 ↔ R ∈ (proj φ).range) ∧
      ∀ R U, extMap φ K U = up V K R → fr W K U = U + up W K Q → c R = 1 := by
  have ho : addOrderOf (up W K Q) = d := (addOrderOf_injective _ up_inj _).trans hq
  have sur : Function.Surjective (extMap φ K) := geo_surj φ
  have ex (R : V.toAffine.Point) : ∃ j : ℕ, ∀ U, extMap φ K U = up V K R →
      fr W K U - U = j • up W K Q := by
    obtain ⟨A,hA⟩ := sur (up V K R)
    change extMap φ K A = _ at hA
    obtain ⟨j,hj⟩ := (hk (fr W K A - A)).mp (by rw [map_sub, fr_geo,hA,fr_lift,sub_self])
    refine ⟨j,fun U hU => ?_⟩
    obtain ⟨i,hi⟩ := (hk (U - A)).mp (by rw [map_sub,hU,hA,sub_self])
    rw [← hj, sub_eq_iff_eq_add.mp hi, map_add, map_nsmul, fr_lift]
    abel
  choose j hj using ex
  have spec (R : V.toAffine.Point) (U) (hU : extMap φ K U = up V K R)
      (i : ℕ) (hi : fr W K U - U = i • up W K Q) : (j R : ZMod d) = i := by
    have he := nsmul_eq_nsmul_iff_modEq.mp ((hj R U hU).symm.trans hi)
    rw [ho] at he
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  let c : V.toAffine.Point →+ ZMod d := AddMonoidHom.mk' (fun R => (j R : ZMod d)) (by
    intro R S
    obtain ⟨A,hA⟩ := sur (up V K R)
    obtain ⟨B,hB⟩ := sur (up V K S)
    change extMap φ K A = _ at hA
    change extMap φ K B = _ at hB
    rw [← Nat.cast_add]
    apply spec _ (A+B) (by rw [map_add,hA,hB,map_add])
    rw [map_add,add_smul,← hj R A hA,← hj S B hB]
    abel)
  refine ⟨c,fun R => ⟨?_,?_⟩, fun R U hu he => ?_⟩
  · intro hc
    obtain ⟨U,hu⟩ := sur (up V K R)
    have hz := (ZMod.natCast_eq_zero_iff (j R) d).mp hc
    rw [← ho,addOrderOf_dvd_iff_nsmul_eq_zero] at hz
    obtain ⟨A,rfl⟩ := (fixed_iff U).mp (sub_eq_zero.mp ((hj R U hu).trans hz))
    exact ⟨A,up_inj ((ext_up φ A).symm.trans hu)⟩
  · rintro ⟨A,rfl⟩
    exact (spec _ (up W K A) (ext_up φ A) 0 (by rw [fr_lift,sub_self,zero_smul])).trans (Nat.cast_zero)
  · exact (spec R U hu 1 (by rw [he,add_sub_cancel_left,one_smul])).trans (Nat.cast_one)

lemma lang_index (J : Type) [Field J] [Fintype J] [DecidableEq J] [Algebra k J]
    (hq : addOrderOf Q = d) (hd : Module.finrank k J = d)
    (hk : ∀ (L : Type) [Field L] [DecidableEq L] [Algebra k L] U,
      extMap φ L U = 0 ↔ ∃ j : ℕ, U = j • up W L Q) :
    ∃ (P : (W⁄J).toAffine.Point) (R : V.toAffine.Point) (c : V.toAffine.Point →+ ZMod d),
    fr W J P = P + up W J Q ∧ extMap φ J P = up V J R ∧ Function.Surjective c ∧
    (∀ A, c A = 0 ↔ A ∈ (proj φ).range) ∧ c R = 1 := by
  classical
  obtain ⟨P,hp⟩ := lang J Q (hq.trans hd.symm)
  have hz := (hk J (up W J Q)).mpr ⟨1, (one_smul _ _).symm⟩
  obtain ⟨R,hr⟩ := (fixed_iff (W := V) (extMap φ J P)).mp (by
    rw [← fr_geo, hp, map_add, hz, add_zero])
  let L := AlgebraicClosure J
  let σ := IsScalarTower.toAlgHom k J L
  obtain ⟨c,hc,hi⟩ := index_exists (K := L) φ Q hq (hk L)
  have h1 : c R = 1 := by
    apply hi R (Point.map (W' := W) σ P)
    · exact (geo_map φ σ P).trans ((congrArg (Point.map (W' := V) σ) hr.symm).trans (map_lift σ R))
    · have he : fr W L (Point.map (W' := W) σ P) = Point.map (W' := W) σ (fr W J P) := by
        cases P with
        | zero => rfl
        | some x y h => simp [fr, Point.map_some, _root_.FiniteField.frobeniusAlgHom_apply, σ]
      rw [he,hp,map_add,show Point.map (W' := W) σ (up W J Q) = up W L Q from map_lift σ Q]
  refine ⟨P,R,c,hp,hr.symm,?_,hc,h1⟩
  haveI : NeZero d := ⟨hd ▸ (Module.finrank_pos (R := k) (M := J)).ne'⟩
  intro a
  exact ⟨a.val • R, by rw [map_nsmul,h1,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]⟩

