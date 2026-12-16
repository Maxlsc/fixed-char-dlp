import Solutions.M08c2_Floor
import Solutions.M04_CoreAndSplit
noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny TauCeti.VeluPointMap M04b
set_option maxHeartbeats 2000000

variable {k : Type} [Field k] [DecidableEq k]
variable {W T : WeierstrassCurve k} {E : CubicModel k} {d : ℕ}

lemma reduce_mul {G : Type} [AddCommGroup G] {Q : G} (hq : addOrderOf Q = d)
    (hd : 0 < d) (U : G) :
    (∃ j : ℕ, U = j • Q) ↔ ∃ j : Fin d, U = j.val • Q := by
  refine ⟨?_,fun ⟨j,h⟩ => ⟨_,h⟩⟩
  rintro ⟨j,rfl⟩
  exact ⟨⟨j%d,Nat.mod_lt _ hd⟩,nsmul_eq_nsmul_iff_modEq.mpr (by rw [hq]; exact (Nat.mod_modEq j d).symm)⟩

def vSum {W : WeierstrassCurve k} (d : ℕ) (Q U : W.toAffine.Point)
    (f : W.toAffine.Point → k) := ∑ j : Fin d, (f (U + j.val • Q) - f (j.val • Q))

def Sums {W T : WeierstrassCurve k} (d : ℕ) (Q : W.toAffine.Point)
    (φ : W.toAffine.Point →+ T.toAffine.Point) : Prop :=
  ∀ U, φ U ≠ 0 → (φ U).xCoord = vSum d Q U Point.xCoord ∧
    (φ U).yCoord = vSum d Q U Point.yCoord

lemma velu_sums [W.IsElliptic] [T.IsElliptic]
    (Q : W.toAffine.Point) (hd : 0 < d) (hq : addOrderOf Q = d)
    (H : AddSubgroup (W⁄k).toAffine.Point) [Finite H]
    (mem : ∀ U, Point.equivBaseChangeSelf W U ∈ H ↔ ∃ j : ℕ, U = j • Q)
    (φ : Isogeny W.toAffine T.toAffine)
    (hx : φ.fieldPullback T.toAffine.genericX = W.toAffine.veluX H)
    (hy : φ.fieldPullback T.toAffine.genericY = W.toAffine.veluY H) :
    (∀ U, proj φ U = 0 ↔ ∃ j : ℕ, U = j • Q) ∧ Sums d Q (proj φ) := by
  let e := Point.equivBaseChangeSelf W
  have ker U := (pointMap_velu_eq_zero_iff H φ hx U).trans (mem U)
  refine ⟨ker,?_⟩
  let f (i : Fin d) : H := ⟨e (i.val • Q), (mem _).mpr ⟨_,rfl⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      have h := nsmul_eq_nsmul_iff_modEq.mp (e.injective (congrArg Subtype.val he))
      rw [hq] at h
      exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h)
    · rintro ⟨R,hR⟩
      obtain ⟨U,rfl⟩ := e.surjective R
      obtain ⟨i,rfl⟩ := (reduce_mul hq hd U).mp ((mem _).mp hR)
      exact ⟨i,rfl⟩
  intro U hn
  have hr : e U ∉ H := fun h => hn ((ker _).mpr ((mem _).mp h))
  let := Fintype.ofFinite H
  obtain ⟨_,h1,h2⟩ := pointMap_velu_coords H φ hx hy hr
  refine ⟨h1.trans ?_,h2.trans ?_⟩ <;> symm <;>
    apply Fintype.sum_equiv (Equiv.ofBijective f hb) <;>
    intro i <;> simp [f,e,-map_nsmul,Point.xCoord_equivBaseChangeSelf,Point.yCoord_equivBaseChangeSelf]

lemma range_size {G A : Type} [AddCommGroup G] [AddCommGroup A] (φ : G →+ A)
    {Q : G} (hd : 0 < d) (hq : addOrderOf Q = d)
    (hk : ∀ U, φ U = 0 ↔ ∃ j : ℕ, U = j • Q) :
    Nat.card G = Nat.card φ.range * d := by
  have he : φ.ker = AddSubgroup.zmultiples Q := by
    ext U
    exact (hk U).trans (cyclic_iff (hq.symm ▸ hd)).symm
  rw [φ.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv,he,Nat.card_zmultiples,hq]

lemma many_x [Fintype k] {s : Finset W.toAffine.Point} (hn : ∀ U ∈ s, U ≠ 0) :
    s.card ≤ 2 * (s.image Point.xCoord).card := by
  apply Finset.card_le_mul_card_image
  intro b hb
  obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp hb
  refine le_trans (Finset.card_le_card (t := {P,-P}) ?_) (by
    exact (Finset.card_insert_le ..).trans (by simp))
  intro U hu
  obtain ⟨hu,h⟩ := Finset.mem_filter.mp hu
  have he : U.xRep = P.xRep := by
    rw [← Point.some_coords (hn U hu), Point.xRep_some, h]
    conv => rhs; rw [← Point.some_coords (hn P hp), Point.xRep_some]
  simpa using Point.eq_or_eq_neg_of_xRep_eq_xRep he

lemma image_x [Fintype k] (φ : W.toAffine.Point →+ T.toAffine.Point) {n : ℕ}
    (h : 2*n+1 < Nat.card φ.range) :
    ∃ s : Finset k, n < s.card ∧ ∀ x ∈ s, ∃ U, φ U ≠ 0 ∧ (φ U).xCoord = x := by
  classical
  let := Fintype.ofFinite φ.range
  let s := Finset.univ.erase (0 : φ.range)
  have hh := many_x (s := s.image (fun U => U.val)) (by
    intro U hu
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hu
    exact fun he => (Finset.mem_erase.mp hA).1 (Subtype.ext he))
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.image_image] at hh
  rw [Nat.card_eq_fintype_card] at h
  have hs : s.card = Fintype.card φ.range - 1 := by simp [s]
  refine ⟨s.image (Point.xCoord ∘ fun U => U.val),by omega,?_⟩
  intro x hx
  obtain ⟨⟨_,U,rfl⟩,hu,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨U,fun he => (Finset.mem_erase.mp hu).1 (Subtype.ext he),rfl⟩


lemma vSum_neg (Q U : E.Point) (hq : addOrderOf Q = d) (hd : 0 < d) :
    vSum d Q (-U) Point.yCoord = -vSum d Q U Point.yCoord := by
  let : NeZero d := ⟨hd.ne'⟩
  have hy (A : E.Point) : (-A).yCoord = -A.yCoord := by
    cases A with
    | zero => exact (neg_zero : -(0 : k) = 0).symm
    | some x y h => rw [Point.neg_some]; simp [Point.yCoord, negY, CubicModel.curve]
  unfold vSum
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.neg (Fin d))
  intro i
  have hh : (-i).val • Q = -(i.val • Q) := by
    rw [← add_eq_zero_iff_eq_neg, ← add_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero,hq]
    by_cases h : i.val = 0
    · have : i = 0 := Fin.ext h
      simp [this]
    simp [Fin.val_neg,show i ≠ 0 from fun he => h (congrArg Fin.val he), Nat.sub_add_cancel i.isLt.le]
  rw [Equiv.neg_apply,hh,hy,show -U + i.val • Q = -(U + -(i.val • Q)) by abel,hy]
  ring

/-- Negation on the Vélu sums forces the two mixed coefficients of the target to vanish. -/
lemma cubic_target [Fintype k] (Q : E.Point) (hq : addOrderOf Q = d) (hd : 0 < d)
    (φ : E.Point →+ T.toAffine.Point) (hs : Sums d Q φ) (hl : 3 < Nat.card φ.range) :
    ∃ V : CubicModel k, T = V.curve := by
  have lin (U : E.Point) (hn : φ U ≠ 0) : T.a₁ * (φ U).xCoord + T.a₃ = 0 := by
    have he := (hs (-U) (by rw [map_neg]; exact neg_ne_zero.mpr hn)).2
    rw [map_neg, Point.yCoord_neg hn, vSum_neg Q U hq hd, ← (hs U hn).2, negY] at he
    linear_combination -he
  obtain ⟨s,hs',he⟩ := image_x φ (n := 1) hl
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hs'
  obtain ⟨U,hu,rfl⟩ := he x hx
  obtain ⟨V,hv,rfl⟩ := he y hy
  have ha : T.a₁ = 0 := (mul_eq_zero.mp (show T.a₁ * ((φ U).xCoord - (φ V).xCoord) = 0 by
    linear_combination lin U hu - lin V hv)).resolve_right (sub_ne_zero.mpr hne)
  have hb := lin U hu
  rw [ha,zero_mul,zero_add] at hb
  exact ⟨⟨T.a₂,T.a₄,T.a₆⟩, WeierstrassCurve.ext ha rfl hb rfl rfl⟩

structure QuotData (E : CubicModel k) [E.curve.IsElliptic] (Q : E.Point) (d : ℕ) where
  V : CubicModel k
  [ell : V.curve.IsElliptic]
  φ : Isogeny E.curve.toAffine V.curve.toAffine
  degree : φ.degree = d
  ker : ∀ U, proj φ U = 0 ↔ ∃ j : ℕ, U = j • Q
  sums : Sums d Q (proj φ)
  base : ∀ (L : Type) [Field L] [DecidableEq L] [Algebra k L],
    (∀ U, extMap φ L U = 0 ↔ ∃ j : ℕ, U = j • up E.curve L Q) ∧
    Sums d (up E.curve L Q) (extMap φ L)

attribute [instance] QuotData.ell

lemma quotient_exists_with_velu [Fintype k] [E.curve.IsElliptic] (Q : E.Point)
    (hq : addOrderOf Q = d) (hd : 0 < d) (hl : 7*d < Nat.card E.Point) :
    Nonempty (QuotData E Q d) := by
  let W := E.curve
  let e := Point.equivBaseChangeSelf W
  let H := AddSubgroup.zmultiples (e Q)
  have hh : Nat.card H = d := (Nat.card_zmultiples _).trans
    ((addOrderOf_injective e.toAddMonoidHom e.injective Q).trans hq)
  have : Finite H := Nat.finite_of_card_ne_zero (hh ▸ hd.ne' : Nat.card H ≠ 0)
  have mem (U : W.toAffine.Point) : e U ∈ H ↔ ∃ j : ℕ, U = j • Q := by
    rw [cyclic_iff (Q := e Q) (by rw [show addOrderOf (e Q) = _ from
      (Nat.card_zmultiples _).symm.trans hh]; exact hd)]
    simp only [← map_nsmul, e.injective.eq_iff]
  suffices ∀ (T : WeierstrassCurve k) [T.IsElliptic] (φ : Isogeny W.toAffine T.toAffine),
      φ.degree = d → φ.fieldPullback T.toAffine.genericX = W.toAffine.veluX H →
      φ.fieldPullback T.toAffine.genericY = W.toAffine.veluY H → Nonempty (QuotData E Q d) from
    this _ (veluIsogeny W H) ((degree_veluIsogeny W H).trans hh)
      (fieldPullback_veluIsogeny_genericX W H) (fieldPullback_veluIsogeny_genericY W H)
  intro T _ φ hdeg hx hy
  obtain ⟨hk,hs⟩ := velu_sums Q hd hq H mem φ hx hy
  rw [range_size _ hd hq hk] at hl
  have hlarge : 7 < Nat.card (proj φ).range := Nat.lt_of_mul_lt_mul_right hl
  obtain ⟨V,rfl⟩ := cubic_target Q hq hd _ hs (by omega)
  refine ⟨⟨V,φ,hdeg,hk,hs,?_⟩⟩
  intro L _ _ _
  let f := algebraMap k L
  let H' := H.map (mapAlongSelfHom W f)
  have : Finite H' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite H)).image (mapAlongSelfHom W f))
  have hx' : (φ.map f).fieldPullback (V.curve.map f).toAffine.genericX =
      (W.map f).toAffine.veluX H' := by
    rw [← Affine.FunctionField.map_genericX V.curve, map_fieldPullback_map, hx]
    exact (functionField_map_veluX_veluY W H f).1
  have hy' : (φ.map f).fieldPullback (V.curve.map f).toAffine.genericY =
      (W.map f).toAffine.veluY H' := by
    rw [← Affine.FunctionField.map_genericY V.curve, map_fieldPullback_map, hy]
    exact (functionField_map_veluX_veluY W H f).2
  unfold extMap geo
  rw [Hom.ofIsogeny_map]
  apply velu_sums (inc W f Q) hd ((addOrderOf_injective _ (inc_inj W f) _).trans hq) H' _ _ hx' hy'
  intro U
  let e' := Point.equivBaseChangeSelf (W.map f)
  have hc' (P : W.toAffine.Point) : mapAlongSelfHom W f (e P) = e' (inc W f P) := by
    unfold e
    rw [mapAlongSelfHom_apply, AddEquiv.symm_apply_apply]
    rfl
  constructor
  · rintro ⟨P,hP,he⟩
    obtain ⟨A,rfl⟩ := e.surjective P
    obtain ⟨j,rfl⟩ := (mem A).mp hP
    rw [hc',map_nsmul] at he
    exact ⟨j, (e'.injective he).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨e (j • Q), (mem _).mpr ⟨j,rfl⟩, by rw [hc',map_nsmul]⟩

end FixedDLP.Prove2Me.M08c2
