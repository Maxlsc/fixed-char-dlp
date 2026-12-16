import Solutions.M05a_Maps
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]

variable [Fintype k] [Algebra k K]

abbrev fr (k K : Type) [Field k] [Fintype k] [Field K] [Algebra k K] : K →+* K :=
  (FiniteField.frobeniusAlgHom k K).toRingHom

theorem fr_base (x : k) : fr k K (algebraMap k K x) = algebraMap k K x :=
  (FiniteField.frobeniusAlgHom k K).commutes x

theorem fr2 [Fintype K] (hc : Fintype.card K = Fintype.card k ^ 2) (x : K) :
    fr k K (fr k K x) = x := by
  change (x ^ Fintype.card k) ^ Fintype.card k = _
  rw [← pow_mul,← sq,← hc,FiniteField.pow_card]

theorem fr_root {a : k} {u : K} (hs : u^2 = algebraMap k K a)
    (hn : ¬ ∃ x, algebraMap k K x = u) : fr k K u = -u := by
  have h : (fr k K u)^2 = u^2 := by rw [← map_pow,hs,fr_base]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left fun he =>
    hn ((TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := k) u).mp he)

theorem fix_opt (z : Option K) :
    z.map (fr k K) = z ↔ z ∈ Set.range (Option.map (algebraMap k K)) := by
  cases z with
  | none => exact ⟨fun _ => ⟨none,rfl⟩,fun _ => rfl⟩
  | some t =>
    rw [Option.map_some,Option.some.injEq]
    change t ^ Fintype.card k = t ↔ _
    rw [TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := k)]
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨some a,rfl⟩
    · rintro ⟨_|a,h⟩
      · cases h
      · exact ⟨a,Option.some.inj h⟩

variable [DecidableEq k] [DecidableEq K]
abbrev EC (E : CubicModel k) (K : Type) [Field K] [Algebra k K] :=
  (E.map (algebraMap k K)).Point

structure Descent (E : CubicModel k) (η : k) (K : Type) [Field K] [DecidableEq K]
    [Algebra k K] (u : K) where
  σ : EC E K →+ EC E K
  inv : Function.Involutive σ
  sx : ∀ U, pointX (σ U) = (pointX U).map (fr k K)
  sy : ∀ U, pointY (σ U) = (pointY U).map (fun y => -fr k K y)
  R : E.Point →+ EC E K
  ri : Function.Injective R
  rx : ∀ U, pointX (R U) = (pointX U).map (algebraMap k K)
  ry : ∀ U, pointY (R U) = (pointY U).map (algebraMap k K)
  T : (E.twist η).Point →+ EC E K
  ti : Function.Injective T
  tx : ∀ U, pointX (T U) = (pointX U).map (fun x => algebraMap k K (x / η))
  ty : ∀ U, pointY (T U) = (pointY U).map (fun y => algebraMap k K y / (algebraMap k K η * u))
  fix : ∀ U, σ U = U ↔ U ∈ T.range
  anti : ∀ U, σ U = -U ↔ U ∈ R.range

theorem descent [Fintype K] (E : CubicModel k) {η : k} {u : K} (he : η ≠ 0)
    (hs : u^2 = algebraMap k K η) (hn : ¬ ∃ x, algebraMap k K x = u)
    (hc : Fintype.card K = Fintype.card k ^ 2) : Nonempty (Descent E η K u) := by
  let i := algebraMap k K
  have hu : u ≠ 0 := fun e => hn ⟨0,(map_zero _).trans e.symm⟩
  have hi : i η ≠ 0 := (map_ne_zero i).mpr he
  obtain ⟨R,ri,rx,ry,rr⟩ := base E _ i rfl
  obtain ⟨S,si,sx,sy,sr⟩ := base (E.twist η) _ i rfl
  obtain ⟨m,mx,my⟩ := untwist E i hu hs
  have hf : (E.map i).map (fr k K) = E.map i := by simp [i,CubicModel.map]
  obtain ⟨π,_,px,py,_⟩ := base _ _ _ hf
  let σ := -π
  have ax (U) : pointX (σ U) = (pointX U).map (fr k K) := (xneg _).trans (px U)
  have ay (U) : pointY (σ U) = (pointY U).map (fun y => -fr k K y) := by
    change pointY (-π U) = _
    rw [yneg,py,Option.map_map]; rfl
  let T := m.toAddMonoidHom.comp S
  refine ⟨⟨σ,?_,ax,ay,R,ri,rx,ry,T,m.injective.comp si,?_,?_,?_,?_⟩⟩
  · intro U
    apply extPoint
    · rw [ax,ax]; cases pointX U <;> simp only [Option.map_none,Option.map_some,fr2 hc]
    · rw [ay,ay]; cases pointY U <;> simp only [Option.map_none,Option.map_some,map_neg,neg_neg,fr2 hc]
  · intro U; change pointX (m (S U)) = _
    rw [mx,sx]; cases pointX U <;> simp [i]
  · intro U; change pointY (m (S U)) = _
    rw [my,sy]; cases pointY U <;> rfl
  · intro U
    obtain ⟨V,rfl⟩ := m.surjective U
    have er : m V ∈ T.range ↔ V ∈ S.range :=
      ⟨fun ⟨W,hw⟩ => ⟨W,m.injective hw⟩,fun ⟨W,hw⟩ => ⟨W,congrArg m hw⟩⟩
    rw [er,sr,← fix_opt,← fix_opt]
    have ex : pointX (σ (m V)) = pointX (m V) ↔ (pointX V).map (fr k K) = pointX V := by
      rw [ax,mx]; cases pointX V <;> simp only [Option.map_some,Option.map_none,Option.some.injEq,map_div₀,show fr k K (i η) = i η from fr_base _,div_left_inj₀ hi]
    have ey : pointY (σ (m V)) = pointY (m V) ↔ (pointY V).map (fr k K) = pointY V := by
      rw [ay,my]; cases pointY V <;>
        simp only [Option.map_some,Option.map_none,Option.some.injEq,map_div₀,map_mul,mul_neg,div_neg,neg_neg,show fr k K (i η) = i η from fr_base _, fr_root hs hn,div_left_inj₀ (mul_ne_zero hi hu)]
    rw [← ex,← ey]
    exact ⟨fun e => by rw [e]; exact ⟨rfl,rfl⟩,fun ⟨x,y⟩ => extPoint x y⟩
  · intro U
    change -π U = -U ↔ _
    rw [neg_inj,rr,← fix_opt,← fix_opt,← px,← py]
    exact ⟨fun e => by rw [e]; exact ⟨rfl,rfl⟩,fun ⟨x,y⟩ => extPoint x y⟩

namespace Descent
variable [Fintype K] {E : CubicModel k} {η : k} {u : K} (D : Descent E η K u)

theorem tfix (U) : D.σ (D.T U) = D.T U := (D.fix _).mpr ⟨U,rfl⟩
theorem ranti (U) : D.σ (D.R U) = -D.R U := (D.anti _).mpr ⟨U,rfl⟩

theorem trace (hc : Nat.card (EC E K) = Nat.card E.Point * Nat.card (E.twist η).Point)
    (U) : ∃ V, V + D.σ V = D.T U := by
  let f := AddMonoidHom.id (EC E K) + D.σ
  have hk : f.ker = D.R.range := by
    ext x
    change x + D.σ x = 0 ↔ _
    rw [add_comm,add_eq_zero_iff_eq_neg,D.anti]
  have hr : f.range ≤ D.T.range := by
    rintro _ ⟨x,rfl⟩
    apply (D.fix _).mp
    change D.σ (x + D.σ x) = x + D.σ x
    rw [map_add,D.inv,add_comm]
  have hf : f.range = D.T.range := by
    apply AddSubgroup.eq_of_le_of_card_ge hr
    have h := (card_hom f).symm.trans hc
    rw [hk, ← Nat.card_congr (AddMonoidHom.ofInjective D.ri).toEquiv,mul_comm] at h
    rw [← Nat.card_congr (AddMonoidHom.ofInjective D.ti).toEquiv]
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h).symm.le
  change D.T U ∈ f.range
  rw [hf]; exact ⟨U,rfl⟩

def diff : EC E K →+ E.Point :=
  (AddMonoidHom.ofInjective D.ri).symm.toAddMonoidHom.comp
    ((AddMonoidHom.id _ - D.σ).codRestrict D.R.range (fun U => by
      apply (D.anti _).mp
      change D.σ (U - D.σ U) = -(U - D.σ U)
      rw [map_sub,D.inv,neg_sub]))

theorem agrees (U V) (hv : U - D.σ U = D.R V) : D.diff U = V := by
  apply (AddMonoidHom.ofInjective D.ri).injective
  change (AddMonoidHom.ofInjective D.ri) ((AddMonoidHom.ofInjective D.ri).symm _) = _
  rw [AddEquiv.apply_symm_apply]
  exact Subtype.ext hv
end Descent

theorem card_EC (G : CurvePackage I) (hp : 3 ≤ p) (L : Extension G.fiber.k G.core.eta) :
    Nat.card (EC G.core.E1 L.L) = Nat.card G.core.E1.Point * Nat.card (T1 G) := by
  rw [card_quadratic G.core.E1 (mkElliptic _ G.core.E1_separable (two_ne hp)) L.degree L.size,
    G.fiber.card_k,G.core.quotient_count,G.core.quotient_twist_count]

theorem twiceR (G : CurvePackage I) : 2 • G.core.Rstar ≠ 0 := by
  intro e
  have h := congrArg G.core.coset_index e
  rw [map_nsmul, G.core.Rstar_index, map_zero, nsmul_one] at h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := extensionDegree_ge_four n
  omega

