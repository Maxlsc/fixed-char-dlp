import Solutions.M08c2_CircleProg
noncomputable section
namespace FixedDLP.Prove2Me.M08c2.Circle
open FixedPrimeDLP BinaryPT M08c.Circle
set_option maxHeartbeats 1500000

variable {p : ℕ} [NeZero p] {B : BaseFieldsProg p}
  {G : ∀ x, CurvePackage (B.model x)} {U : ∀ x, QuarticCirclePresentation (G x)}
  [∀ x, Pack (G x).fiber.k] [∀ x, FaithfulPack (G x).fiber.k]
  [∀ x, Pack (U x).k2] [∀ x, FaithfulPack (U x).k2]
  {v : ∀ x, RawSamples (G x) → T1 (G x)}

local instance lpos (x : RoughInput p) : NeZero (roughPart p x.val.n) :=
  ⟨(Nat.zero_lt_of_lt x.property.2).ne'⟩

variable {J : Type} {Y : J → Tree} {σ : J → RoughInput p}
    {c : ∀ j, Column (U (σ j))}
    {a : ∀ j, T1 (G (σ j))} {z : ∀ j, Option (U (σ j)).k2}

lemma singleP {V : J → Type} [∀ j, Pack (V j)] [∀ j, FaithfulPack (V j)]
    [∀ j, DecidableEq (V j)] {i k : ∀ j, V j} {m : J → ℕ} [∀ j, NeZero (m j)]
    (hm : P Y m) (hi : P Y i) (hk : P Y k) :
    P Y (fun j => (Pi.single (i j) 1 : V j → ZMod (m j)) (k j)) :=
  ((hk.eq hi).ite hm.zone hm.zzero).congr fun _ => (Pi.single_apply ..).symm

lemma scalarP (H : Params p) (h : BinaryPT.Sub (roughWord p) Y σ)
    (ha : P Y a) (hc : P Y c) :
    P Y (fun j => scalar (U (σ j)) (a j) (c j)) :=
  singleP (H.L.pull h) ha.inl.inl hc

lemma pointP (H : Params p) (h : BinaryPT.Sub (roughWord p) Y σ)
    (hz : P Y z) (hc : P Y c) :
    P Y (fun j => point (U (σ j)) (z j) (c j)) :=
  singleP (H.L.pull h) hz.inr.inl hc

lemma plane_entry {n : ℕ} {f g h : Word p} {I : FieldModel p n f g h}
    {W : CurvePackage I} (F : QuarticCirclePresentation W) (s : Sec F) (c : Column F) :
    (∑ z, (weight F s z : ZMod (roughPart p n)) • point F z) c =
      Sum.elim (Sum.elim (fun _ => 0) (fun z => (weight F s z : ZMod (roughPart p n))))
        (fun _ => 0) c := by
  rcases c with (a|x)|r <;>
    simp [Finset.sum_apply,point,Pi.single_apply]

structure Inputs (U : ∀ x, QuarticCirclePresentation (G x))
    [∀ x, Pack (U x).k2] (v : ∀ x, RawSamples (G x) → T1 (G x)) : Prop where
  H : Params p
  k : PField (roughWord p) (fun x => (G x).fiber.k)
  k2 : PField (roughWord p) (fun x => (U x).k2)
  E : P (roughWord p) (fun x => (G x).core.E1.map (algebraMap (G x).fiber.k (U x).k2))
  plus : PF (roughWord p) (fun x => (U x).plus)
  twist : PF (roughWord p) (fun x a => (U x).twisted a)
  sigma : PF (roughWord p) (fun x a => (U x).sigma a)
  b : P (roughWord p) (fun x => (G x).core.b)
  R : P (roughWord p) (fun x => (U x).rational (G x).core.Rstar)
  index : PF (roughWord p) (fun x t => ((U x).index t).val)
  base : P (roughWord p) (fun x => (G x).rawBase)
  lift : PF (roughWord p) v
  plane : PF₂ (roughWord p) (fun x => weight (U x))

lemma theta_entry {n : ℕ} {f g h : Word p} {I : FieldModel p n f g h}
    {W : CurvePackage I} (F : QuarticCirclePresentation W) (t : Gamma F) (c : Column F) :
    thetaRow F t c =
      Sum.elim (Sum.elim (fun a => if F.twisted a = F.twisted W.core.b - t - F.sigma t
        then (auxiliaryS p n : ZMod (roughPart p n)) ^
          ((extensionDegree n - (F.index t).val) % extensionDegree n)
        else 0) (fun _ => 0)) (fun _ => 0) c := by
  classical
  unfold thetaRow
  split
  · rename_i h
    have hh := Classical.choose_spec h
    rcases c with (a|x)|z
    · simp only [Pi.smul_apply,scalar,Pi.single_apply,Sum.inl.injEq,Sum.elim_inl,smul_eq_mul]
      have eq : F.twisted a = F.twisted W.core.b - t - F.sigma t ↔ a = Classical.choose h :=
        ⟨fun h1 => F.twisted_injective (h1.trans hh.symm),fun h1 => (congrArg F.twisted h1).trans hh⟩
      simp only [eq]
      split <;> simp
    · simp [scalar]
    · simp [scalar]
  · rename_i h
    push Not at h
    rcases c with (a|x)|z <;> simp [h]

lemma thetaP (F : Inputs U v) (h : BinaryPT.Sub (roughWord p) Y σ)
    {t : ∀ j, Gamma (U (σ j))} (ht : P Y t) (hc : P Y c) :
    P Y (fun j => thetaRow (U (σ j)) (t j) (c j)) := by
  simp_rw [theta_entry]
  have k := F.k2.pull h
  have E := F.E.pull h
  have y := subPt k E (subPt k E (F.twist h (F.b.pull h)) ht) (F.sigma h ht)
  have hd := F.H.d.pull h
  have hl := F.H.L.pull h
  have pw := hl.zpow (hl.znatCast (F.H.s.pull h)) ((hd.nsub (F.index h ht)).nmod hd)
  apply hc.sumElim
  · intro L Z τ g w hw
    apply hw.sumElim
    · intro M V υ i a ha
      have s := g.trans i
      exact ((F.twist (h.trans s) ha).eq (y.pull s)).ite (pw.pull s) (hl.zzero.pull s)
    · intro M V υ i _ _
      exact hl.zzero.pull (g.trans i)
  · intro L Z τ g _ _
    exact hl.zzero.pull g

lemma weightP (F : Inputs U v) (h : BinaryPT.Sub (roughWord p) Y σ)
    {r : ∀ j, Sec (U (σ j))} (hr : P Y r) (hc : P Y c) :
    P Y (fun j => (∑ z, (weight (U (σ j)) (r j) z : ZMod (roughPart p (σ j).val.n)) •
      point (U (σ j)) z) (c j)) := by
  simp_rw [plane_entry]
  apply hc.sumElim
  · intro L Z τ g w hw
    apply hw.sumElim
    · intro M V υ i _ _
      exact F.H.L.zzero.pull (h.trans (g.trans i))
    · intro M V υ i z hz
      have b := h.trans (g.trans i)
      exact (F.H.L.pull b).znatCast (F.plane b (hr.pull (g.trans i)) hz)
  · intro L Z τ g _ _
    exact F.H.L.zzero.pull (h.trans g)

lemma outputP (H : Params p) (h : BinaryPT.Sub (roughWord p) Y σ)
    {z : ∀ j, RawSamples (G (σ j))} (hz : P Y z) (hc : P Y c) :
    P Y (fun j => output (U (σ j)) (z j) (c j)) :=
  singleP (H.L.pull h) hz.inr hc

theorem rowP (F : Inputs U v) :
    PF₂ (roughWord p) (fun x j c => row (U x) (v x) j c) := by
  intro J Y σ a j c hj hc
  apply hj.sumCases
  · intro L Z τ g w hw hp
    have h := a.trans g
    have h1 := scalarP F.H h (negPt (F.k.pull h) hp) (hc.pull g)
    have h2 := scalarP F.H h hp (hc.pull g)
    exact ((F.H.L.pull h).zsub h1 h2).congr fun i => by rw [hw]; rfl
  intro L Z τ g w hw hp
  simp_rw [hw]
  apply hp.sumCases
  · intro M V υ i t ht hpt
    have b := g.trans i
    have h := a.trans b
    have hm := F.H.L.pull h
    have k := F.k2.pull h
    have E := F.E.pull h
    have hs := subPt k E (addPt k E (F.twist h (F.b.pull h)) (F.R.pull h)) hpt
    have h1 := thetaP F h hpt (hc.pull b)
    have h2 := thetaP F h hs (hc.pull b)
    exact (hm.zsub (pointP F.H h (F.plus h hpt) (hc.pull b)) (hm.zadd h1 h2)).congr
      fun j => by rw [ht]; rfl
  intro M V υ i s hs hps
  simp_rw [hs]
  apply hps.sumCases
  · intro N W ρ l r hr hpr
    have b := g.trans (i.trans l)
    have h := a.trans b
    have hm := F.H.L.pull h
    have k := F.k2.pull h
    have E := F.E.pull h
    have tq := F.twist h hpr.fst.subtypeVal
    have d := hpr.snd.fst.subtypeVal
    have e := hpr.snd.snd.subtypeVal
    have h1 := thetaP F h (subPt k E d.fst tq) (hc.pull b)
    have h2 := thetaP F h (subPt k E d.snd tq) (hc.pull b)
    have h3 := thetaP F h (addPt k E e.fst tq) (hc.pull b)
    have h4 := thetaP F h (addPt k E e.snd tq) (hc.pull b)
    exact (hm.zsub (weightP F h hpr (hc.pull b))
      (hm.zadd (hm.zadd h1 h2) (hm.zadd h3 h4))).congr fun j => by rw [hr]; rfl
  · intro N W ρ l z hz hpz
    have b := g.trans (i.trans l)
    have h := a.trans b
    have hm := F.H.L.pull h
    have h1 := scalarP F.H h (F.lift h hpz) (hc.pull b)
    have h2 := scalarP F.H h (F.lift h (F.base.pull h)) (hc.pull b)
    have hw := hm.zmul (hm.znatCast (P.const W 2)) (hm.zinv (hm.znatCast (F.H.s.pull h)))
    exact (hm.zsub (outputP F.H h hpz (hc.pull b))
      (hm.zmul hw (hm.zsub h1 h2))).congr fun j => by
      rw [hz]
      rfl


end FixedDLP.Prove2Me.M08c2.Circle
