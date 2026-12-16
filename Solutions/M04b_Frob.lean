import Solutions.M04b_Maps

noncomputable section
namespace FixedDLP.Prove2Me.M04b
open FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
set_option maxHeartbeats 1200000

variable {k K : Type} [Field k] [Field K]

variable [Fintype k] [DecidableEq k] [DecidableEq K] [Algebra k K]
  {W V : WeierstrassCurve k}

abbrev up (W : WeierstrassCurve k) (L : Type) [Field L] [DecidableEq L] [Algebra k L] :
    W.toAffine.Point →+ (W⁄L).toAffine.Point := liftPt W L

lemma up_inj : Function.Injective (up W K) := inc_inj W (algebraMap k K)

abbrev extMap [W.IsElliptic] [V.IsElliptic] (φ : Isogeny W.toAffine V.toAffine)
    (L : Type) [Field L] [DecidableEq L] [Algebra k L] :
    (W⁄L).toAffine.Point →+ (V⁄L).toAffine.Point := geo φ L

lemma ext_up [W.IsElliptic] [V.IsElliptic] (φ : Isogeny W.toAffine V.toAffine) (A : W.toAffine.Point) :
    extMap φ K (up W K A) = up V K (proj φ A) := geo_lift φ A

abbrev fr (W : WeierstrassCurve k) (K : Type) [Field K] [DecidableEq K] [Algebra k K] :=
  Point.map (W' := W) (_root_.FiniteField.frobeniusAlgHom k K)

lemma fr_lift [W.IsElliptic] (A : W.toAffine.Point) :
    fr W K (up W K A) = up W K A := map_lift _ _

lemma fr_geo [W.IsElliptic] [V.IsElliptic] (φ : Isogeny W.toAffine V.toAffine)
    (P : (W⁄K).toAffine.Point) : extMap φ K (fr W K P) = fr V K (extMap φ K P) :=
  geo_map _ _ _

lemma fixed_iff [W.IsElliptic] (P : (W⁄K).toAffine.Point) :
    fr W K P = P ↔ ∃ A, up W K A = P := by
  refine ⟨?_, by rintro ⟨A,rfl⟩; exact fr_lift A⟩
  cases P with
  | zero => exact fun _ => ⟨0, map_zero _⟩
  | some x y h =>
    intro hp
    unfold fr at hp
    rw [Point.map_some] at hp
    obtain ⟨hx,hy⟩ := Point.some.inj hp
    rw [_root_.FiniteField.frobeniusAlgHom_apply, ← Nat.card_eq_fintype_card,
      TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := k)] at hx hy
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    have hs : W.toAffine.Nonsingular a b :=
      (Affine.map_nonsingular _ (algebraMap k K).injective _ _).mp h
    exact ⟨.some a b hs,rfl⟩

lemma fr_iter [W.IsElliptic] (Q : W.toAffine.Point) (P : (W⁄K).toAffine.Point)
    (hp : fr W K P = P + up W K Q) (i : ℕ) :
    (Hom.ofIsogeny (baseChangeFrobenius K W) ^ i).pointMap P =
      P + i • up W K Q := by
  rw [Hom.pow_pointMap]
  have hf := Hom.pow_ofIsogeny_baseChangeFrobenius_pointMap (K := K) W 1
  simp only [pow_one] at hf
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, hf]
    change fr W K _ = _
    rw [map_add, hp, map_nsmul, fr_lift, succ_nsmul]
    abel

lemma lang [W.IsElliptic] (J : Type) [Field J] [Fintype J] [DecidableEq J] [Algebra k J]
    (Q : W.toAffine.Point) (hq : addOrderOf Q = Module.finrank k J) :
    ∃ P, fr W J P = P + up W J Q := by
  classical
  let L := AlgebraicClosure J
  have hne := Hom.one_sub_pow_ofIsogeny_baseChangeFrobenius_ne_zero (K := L) W 1 (by decide)
  rw [pow_one] at hne
  obtain ⟨U,hu⟩ := Hom.pointMap_surjective hne (-up W L Q)
  rw [Hom.sub_pointMap, Hom.one_def, Hom.id_pointMap] at hu
  have hf := Hom.pow_ofIsogeny_baseChangeFrobenius_pointMap (K := L) W 1 U
  rw [pow_one, pow_one] at hf
  rw [hf] at hu
  have hu' : fr W L U = U + up W L Q := by
    change U - fr W L U = _ at hu
    calc _ = U - (U - fr W L U) := by abel
         _ = _ := by rw [hu, sub_neg_eq_add]
  have he := fr_iter Q U hu' (Module.finrank k J)
  rw [← map_nsmul, ← hq, addOrderOf_nsmul_eq_zero, map_zero, add_zero, hq] at he
  obtain ⟨P,rfl⟩ :=
    (Hom.pow_ofIsogeny_baseChangeFrobenius_pointMap_eq_self_iff_mem_range_map (E := J) W U).mp he
  let σ := IsScalarTower.toAlgHom k J L
  refine ⟨P, Point.map_injective (W' := W) σ ?_⟩
  rw [map_add, show Point.map (W' := W) σ (up W J Q) = up W L Q from map_lift σ Q, ← hu']
  cases P with
  | zero => rfl
  | some x y h =>
    simp [fr, Point.map_some, _root_.FiniteField.frobeniusAlgHom_apply, σ]

