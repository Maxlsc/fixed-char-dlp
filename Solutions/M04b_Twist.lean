import Solutions.M04b_Descent
import Solutions.M04b_Volcano

noncomputable section
namespace FixedDLP.Prove2Me.M04b

open Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
set_option maxHeartbeats 1000000

variable {k K : Type} [Field k] [Field K] [Fintype k] [DecidableEq k] [DecidableEq K]
  [Algebra k K] {E V : CubicModel k} [E.curve.IsElliptic] [V.curve.IsElliptic]
  {η : k} (S : Untwist E η K) (R : Untwist V η K)
  (φ : Isogeny E.curve.toAffine V.curve.toAffine)

omit [E.curve.IsElliptic] in
lemma Untwist.frob (U) : fr E.curve K (S.T U) = -S.T U := (S.anti _).mpr ⟨U,rfl⟩

/-- On two-torsion the fixed and anti-fixed conditions coincide. -/
lemma Untwist.two_image :
    (D (E.twist η).Point).map S.T = (D E.Point).map (up E.curve K) := by
  ext P
  constructor
  · rintro ⟨a,ha,rfl⟩
    have h : 2 • S.T a = 0 := (two_map S.T S.inj a).mpr ha
    obtain ⟨b,hb⟩ := (fixed_iff (S.T a)).mp (by
      rw [S.frob,neg_eq_iff_add_eq_zero]
      exact (two_smul ℕ _).symm.trans h)
    exact ⟨b,(two_map (up E.curve K) up_inj b).mp (by rw [hb]; exact h),hb⟩
  · rintro ⟨a,ha,rfl⟩
    have h : 2 • up E.curve K a = 0 := (two_map (up E.curve K) up_inj a).mpr ha
    obtain ⟨b,hb⟩ := (S.anti (up E.curve K a)).mp (by
      rw [fr_lift,eq_neg_iff_add_eq_zero]
      exact (two_smul ℕ _).symm.trans h)
    exact ⟨b,(two_map S.T S.inj b).mp (by rw [hb]; exact h),hb⟩

include S in
lemma Untwist.card_two : Nat.card (D (E.twist η).Point) = Nat.card (D E.Point) := by
  rw [← AddSubgroup.card_map_of_injective (K := D (E.twist η).Point) S.inj, S.two_image,
      AddSubgroup.card_map_of_injective up_inj]

include S R φ in
lemma twist_map_exists :
    ∃ t : (E.twist η).Point →+ (V.twist η).Point, ∀ U, R.T (t U) = extMap φ K (S.T U) := by
  have h (U) : ∃ A, R.T A = extMap φ K (S.T U) := by
    apply (R.anti _).mp
    rw [← fr_geo, S.frob, map_neg]
  choose t ht using h
  exact ⟨AddMonoidHom.mk' t (fun x y => R.inj (by
    simp only [ht, map_add])), ht⟩

omit [Fintype k] [DecidableEq k] in
lemma ext_coord (x : k) (P : (E.curve⁄K).toAffine.Point)
    (hx : wx P = some (algebraMap k K x)) (hn : φ.xRatFunc.denom.eval x ≠ 0) :
    wx (extMap φ K P) =
      some (algebraMap k K (φ.xRatFunc.num.eval x / φ.xRatFunc.denom.eval x)) := by
  cases P with
  | zero => cases hx
  | some a b h =>
    obtain rfl := (Option.some.inj hx : a = algebraMap k K x)
    obtain ⟨num,den⟩ := rat_parts φ (algebraMap k K)
    have hd : (φ.map (algebraMap k K)).xRatFunc.denom.eval (algebraMap k K x) ≠ 0 := by
      rw [den, eval_map_apply]
      exact (_root_.map_ne_zero _).mpr hn
    obtain ⟨_,_,hp⟩ := ratCoord (φ.map (algebraMap k K)) h hd
    unfold extMap geo
    rw [Hom.ofIsogeny_map]
    change wx (proj _ _) = _
    erw [hp]
    simp only [wx,num,den,eval_map_apply,map_div₀]

variable {t : (E.twist η).Point →+ (V.twist η).Point}
    (ht : ∀ U, R.T (t U) = extMap φ K (S.T U))

include ht in
lemma twist_coord (U) (x : k) (hx : twistX E η U = some x) (hn : φ.xRatFunc.denom.eval x ≠ 0) :
    twistX V η (t U) = some (φ.xRatFunc.num.eval x / φ.xRatFunc.denom.eval x) := by
  apply Option.map_injective (algebraMap k K).injective
  rw [← R.coord,ht,Option.map_some]
  exact ext_coord φ x _ (by rw [S.coord,hx]; rfl) hn

include ht in
/-- The geometric kernel is rational. Its intersection with the anti-fixed
points consists precisely of rational two-torsion, since the kernel is even. -/
lemma twist_kernel (Q : E.Point) (hq : 0 < addOrderOf Q) (he : 2 ∣ addOrderOf Q)
    (hf : Nat.card (D E.Point) = 2)
    (hk : ∀ U, proj φ U = 0 ↔ ∃ j : ℕ, U = j • Q)
    (hK : ∀ U, extMap φ K U = 0 ↔ ∃ j : ℕ, U = j • up E.curve K Q) :
    ∃ Z : (E.twist η).Point, Z ≠ 0 ∧ 2 • Z = 0 ∧ ∀ U, t U = 0 ↔ U = 0 ∨ U = Z := by
  have hc := kernel_size (proj φ) Q hq hk
  have hd := S.card_two.trans hf
  obtain ⟨Z,hz,hz2⟩ := even_pt (A := (E.twist η).Point) (by rw [two_count,hd]; simp)
  refine ⟨Z,hz,hz2,fun U => ⟨fun h => two_classify hd hz hz2 ?_,?_⟩⟩
  · obtain ⟨j,hj⟩ := (hK (S.T U)).mp (by rw [← ht,h,map_zero])
    have hfr := S.frob U
    rw [hj,map_nsmul,fr_lift,← hj,eq_neg_iff_add_eq_zero] at hfr
    exact (two_map S.T S.inj _).mp ((two_smul ℕ _).trans hfr)
  · rintro (rfl|rfl)
    · exact map_zero _
    have hm : S.T U ∈ (D (E.twist η).Point).map S.T := ⟨U,hz2,rfl⟩
    rw [S.two_image] at hm
    obtain ⟨a,ha,ha'⟩ := hm
    have hz' := uniqueKilled (proj φ) hf (hc.symm ▸ he) a ha
    apply R.inj
    rw [ht,← ha',ext_up,hz',map_zero,map_zero]

end FixedDLP.Prove2Me.M04b
