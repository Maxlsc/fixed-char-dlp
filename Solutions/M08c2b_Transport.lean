import Solutions.M08c2_ExecPackage
import Solutions.M05_Presentation

noncomputable section
namespace FixedDLP.Prove2Me.M08c2.Pipeline
open FixedPrimeDLP BinaryPT
set_option maxHeartbeats 2000000

section Fields
variable {I : Type} {X : I → Tree} {K L : I → Type}
  [∀ i, Field (K i)] [∀ i, Field (L i)] [∀ i, Pack (K i)] [∀ i, Pack (L i)]

lemma transfer (H : PField X K) (e : ∀ i, L i ≃+* K i)
    (he : ∀ i z, encode (e i z) = encode z) : PField X L := by
  have back {J : Type} {Y : J → Tree} {σ : J → I} {z : ∀ j, L (σ j)} (hz : P Y z) :
      P Y (fun j => e (σ j) (z j)) := hz.of_encode fun _ => (he ..).symm
  refine ⟨?_, fun i => ⟨fun a b h => (e i).injective (@encode_injective _ _ (H.faithful i)
    _ _ (by rw [he,he,h]))⟩, H.zero.of_encode (fun i => by rw [← he,map_zero]),
    H.one.of_encode (fun i => by rw [← he,map_one]), ?_, ?_, ?_, ?_⟩
  · obtain ⟨d,hd⟩ := H.bounded
    exact ⟨d,fun i z => by rw [← he]; exact hd i _⟩
  · intro J Y σ h a b ha hb
    exact ((H.pull h).add (back ha) (back hb)).of_encode fun j => by rw [← he,map_add]
  · intro J Y σ h a b ha hb
    exact ((H.pull h).mul (back ha) (back hb)).of_encode fun j => by rw [← he,map_mul]
  · intro J Y σ h a ha
    exact ((H.pull h).neg (back ha)).of_encode fun j => by rw [← he,map_neg]
  · intro J Y σ h a ha
    exact ((H.pull h).inv (back ha)).of_encode fun j => by rw [← he,map_inv₀]

lemma mapCurve [∀ i, Algebra (K i) (L i)] {E : ∀ i, CubicModel (K i)}
    (h : PF X (fun i z => algebraMap (K i) (L i) z)) (hE : P X E) :
    P X (fun i => (E i).map (algebraMap (K i) (L i))) := by
  have a := coeffs hE
  exact (h (.self X) a.fst).pair ((h (.self X) a.snd.fst).pair (h (.self X) a.snd.snd))

lemma chord [∀ i, DecidableEq (K i)] {E : ∀ i, CubicModel (K i)}
    {a b : ∀ i, (E i).Point} (H : PField X K) (hE : P X E) (ha : P X a) (hb : P X b) :
    P X (fun i => chordPencil (E i) (a i) (b i)) := by
  have x := coordX H ha
  have y := coordY H ha
  have u := coordX H hb
  have v := coordY H hb
  have h2 : P X (fun i => (2 : K i)) := (H.add H.one H.one).congr fun _ => by norm_num
  have h3 : P X (fun i => (3 : K i)) := (H.add h2 H.one).congr fun _ => by norm_num
  have t := H.div (H.add (H.add (H.mul h3 (H.pow x (P.const X 2)))
    (H.mul (H.mul h2 (coeffs hE).fst) x)) (coeffs hE).snd.fst) (H.mul (H.neg h2) y)
  have s := H.div (H.add v y) (H.sub u x)
  have l := (H.eq u x).ite ((H.eq v y).ite (P.none X K) t.some) s.some
  apply ((code ha).isNone.bite (optX H hb)
    ((code hb).isNone.bite (P.none X K) l)).congr
  intro i
  cases a i <;> cases b i <;> rfl

end Fields

variable {p : ℕ} [NeZero p] {FR : FieldsAndRootsPackage p} (EP : ExecCurvePackage p FR)

abbrev extCurve (x : RoughInput p) :=
  (EP.G x).core.E1.map (algebraMap (EP.G x).fiber.k (EP.k2 x))

lemma etaP : P (roughWord p) (fun x => (EP.G x).core.eta) := by
  apply (EP.coords_k2_P (.self _) (EP.pfield_k2.pow EP.sqrtEta_P (P.const _ 2))).fst.congr
  intro x
  dsimp only [id]
  generalize he : EP.coords_k2 x (EP.sqrtEta x ^ 2) = a
  have h := EP.coords_k2_spec x (EP.sqrtEta x ^ 2)
  rw [he, EP.sqrtEta_sq] at h
  let i := algebraMap (EP.G x).fiber.k (EP.k2 x)
  by_cases hz : a.2 = 0
  · rw [hz,map_zero,zero_mul,add_zero] at h
    exact i.injective h.symm
  · exfalso
    apply EP.sqrtEta_outside x
    refine ⟨((EP.G x).core.eta - a.1) / a.2,?_⟩
    rw [map_div₀,map_sub,div_eq_iff ((map_ne_zero i).mpr hz),h]
    ring

def desc (x : RoughInput p) : M05a.Descent (EP.G x).core.E1 (EP.G x).core.eta
    (EP.k2 x) (EP.sqrtEta x) :=
  Classical.choice (M05a.descent _ (EP.G x).core.eta_nonzero (EP.sqrtEta_sq x)
    (EP.sqrtEta_outside x) (by rw [(EP.G x).fiber.card_k,EP.card_k2]))

lemma sx (x : RoughInput p) (a : (extCurve EP x).Point) :
    pointX ((desc EP x).σ a) = (pointX a).map (fun z => z ^ auxiliaryQ p x.val.n) := by
  rw [← (EP.G x).fiber.card_k]; exact (desc EP x).sx a

lemma sy (x : RoughInput p) (a : (extCurve EP x).Point) :
    pointY ((desc EP x).σ a) = (pointY a).map (fun z => -(z ^ auxiliaryQ p x.val.n)) := by
  rw [← (EP.G x).fiber.card_k]; exact (desc EP x).sy a

lemma sigmaP : PF (roughWord p) (fun x a => (desc EP x).σ a) := by
  intro J Y σ h a ha
  apply ofXY (EP.pfield_k2.pull h)
  · simp_rw [sx]
    exact (optX (EP.pfield_k2.pull h) ha).optionMap fun {_ _ _} g {_} hz =>
      EP.frob_k2_P (h.trans g) hz
  · simp_rw [sy]
    exact (optY (EP.pfield_k2.pull h) ha).optionMap fun {_ _ _} g {_} hz =>
      (EP.pfield_k2.pull (h.trans g)).neg (EP.frob_k2_P (h.trans g) hz)

lemma rationalP : PF (roughWord p) (fun x a => (desc EP x).R a) := by
  intro J Y σ h a ha
  apply ofXY (EP.pfield_k2.pull h)
  · simp_rw [M05a.Descent.rx]
    exact (optX (EP.pfield_k.pull h) ha).optionMap fun {_ _ _} g {_} hz =>
      EP.embed_k2_P (h.trans g) hz
  · simp_rw [M05a.Descent.ry]
    exact (optY (EP.pfield_k.pull h) ha).optionMap fun {_ _ _} g {_} hz =>
      EP.embed_k2_P (h.trans g) hz

lemma twistedP : PF (roughWord p) (fun x a => (desc EP x).T a) := by
  intro J Y σ h a ha
  apply ofXY (EP.pfield_k2.pull h)
  · simp_rw [M05a.Descent.tx]
    apply (optX (EP.pfield_k.pull h) ha).optionMap
    intro L Z τ g z hz
    have b := h.trans g
    exact EP.embed_k2_P b ((EP.pfield_k.pull b).div hz ((etaP EP).pull b))
  · simp_rw [M05a.Descent.ty]
    apply (optY (EP.pfield_k.pull h) ha).optionMap
    intro L Z τ g z hz
    have b := h.trans g
    have K := EP.pfield_k2.pull b
    exact K.div (EP.embed_k2_P b hz) (K.mul (EP.embed_k2_P b ((etaP EP).pull b))
      (EP.sqrtEta_P.pull b))

lemma centers (hp3 : 3 ≤ p) :
    ∃ a : ∀ x, (extCurve EP x).Point × (EP.G x).core.E1.Point, P (roughWord p) a ∧
      ∀ x, (a x).1 + (desc EP x).σ (a x).1 = (desc EP x).T (EP.G x).core.b ∧
        (a x).1 - (desc EP x).σ (a x).1 = (desc EP x).R (a x).2 ∧
        (a x).2 ≠ (EP.G x).core.Rstar := by
  have he x := M05a.mkElliptic _ (EP.G x).core.E1_separable (M05a.two_ne hp3)
  have hE := mapCurve EP.embed_k2_P EP.prog.E1_P
  obtain ⟨l,hl,cl⟩ := points EP.pfield_k EP.elems_k_P EP.elems_k_complete EP.prog.E1_P he
  obtain ⟨m,hm,cm⟩ := points EP.pfield_k2 EP.elems_k2_P EP.elems_k2_complete hE
    (fun x => M05a.ell_map _ _ (he x))
  refine pick (r := fun x z => z.1 + (desc EP x).σ z.1 = (desc EP x).T (EP.G x).core.b ∧
      z.1 - (desc EP x).σ z.1 = (desc EP x).R z.2 ∧ z.2 ≠ (EP.G x).core.Rstar)
    (hm.product hl) ?_ ?_
  · intro J Y σ h z _ hz
    have K := EP.pfield_k2.pull h
    have E := hE.pull h
    have s := sigmaP EP h hz.fst
    exact (((addPt K E hz.fst s).eq (twistedP EP h (EP.prog.b_P.pull h))).band
      (((subPt K E hz.fst s).eq (rationalP EP h hz.snd)).band
      (hz.snd.eq (EP.prog.Rstar_P.pull h)).bnot)).congr fun _ => by simp
  · intro x
    let L : M05a.Extension (EP.G x).fiber.k (EP.G x).core.eta :=
      { L := EP.k2 x, u := EP.sqrtEta x, square := EP.sqrtEta_sq x
        outside := EP.sqrtEta_outside x, degree := EP.finrank_k2 x
        size := by rw [(EP.G x).fiber.card_k,EP.card_k2] }
    obtain ⟨t,w,hw⟩ := M05a.choose_center (EP.G x) L (desc EP x) hp3
    exact ⟨(t,w),List.mem_product.mpr ⟨cm ..,cl ..⟩,hw⟩

section Plane
open Polynomial
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  (e : K ≃ₐ[k] L) (H : HermitianPlane (k := k) (k2 := L)) (q : ℕ)

def backPlane : HermitianPlane (k := k) (k2 := K) := ⟨H.e,H.f,e.symm H.lambda⟩

lemma backPoly : ((backPlane e H).polynomial q).map e.toRingEquiv.toRingHom =
    H.polynomial q := by
  simp [backPlane,HermitianPlane.polynomial]

lemma backEval (x y : Option K) :
    e ((backPlane e H).evalSegre q x y) = H.evalSegre q (x.map e) (y.map e) := by
  cases x <;> cases y <;> simp [HermitianPlane.evalSegre,backPlane,p1Coordinates]

lemma backWeight (hn : (backPlane e H).polynomial q ≠ 0)
    (hh : H.polynomial q ≠ 0) (z : Option K) :
    (backPlane e H).rootWeight q z = H.rootWeight q (z.map e) := by
  cases z with
  | none =>
    simp only [HermitianPlane.rootWeight,Option.map_none,← backPoly e H q,natDegree_map]
  | some w =>
    simp only [HermitianPlane.rootWeight,Option.map_some]
    apply eq_of_forall_le_iff
    intro j
    rw [le_rootMultiplicity_iff hn, le_rootMultiplicity_iff hh, ← backPoly e H q,
      ← map_dvd_map e.toRingEquiv.toRingHom e.toRingEquiv.toRingHom.injective
        ((monic_X_sub_C w).pow j)]
    simp

end Plane

def UniqueWeights {n : ℕ} {f g h : Word p} {I : FieldModel p n f g h}
    {G : CurvePackage I} (U : QuarticCirclePresentation G) : Prop :=
  ∀ (r : T0Nonzero G) D E (H : HermitianPlane (k := G.fiber.k) (k2 := U.k2)),
    H.polynomial (auxiliaryQ p n) ≠ 0 →
    (∀ t, t ∈ (U.divisors D).map (· - U.twisted r.val) +
        (U.divisors E).map (· + U.twisted r.val) →
      H.evalSegre (auxiliaryQ p n) (U.plus t) (U.minus t) = 0) →
    ∀ z, H.rootWeight (auxiliaryQ p n) z =
      (U.planes r D E).rootWeight (auxiliaryQ p n) z

structure Ready (U : ∀ x, QuarticCirclePresentation (EP.G x))
    [∀ x, Pack (U x).k2] : Prop where
  K : PField (roughWord p) (fun x => (U x).k2)
  embed : PF (roughWord p) (fun x a => algebraMap (EP.G x).fiber.k (U x).k2 a)
  elems : ∃ l : ∀ x, List (U x).k2, P (roughWord p) l ∧ ∀ x z, z ∈ l x
  plus : PF (roughWord p) (fun x => (U x).plus)
  twist : PF (roughWord p) (fun x a => (U x).twisted a)
  sigma : PF (roughWord p) (fun x a => (U x).sigma a)
  rat : PF (roughWord p) (fun x a => (U x).rational a)
  unique : ∀ x, UniqueWeights (U x)

lemma encodePoint {K L : Type} [Field K] [Field L] [Pack K] [Pack L]
    {E : CubicModel K} {D : CubicModel L} (a : E.Point) (b : D.Point)
    (e : K → L) (he : ∀ z, encode (e z) = encode z)
    (hx : pointX b = (pointX a).map e) (hy : pointY b = (pointY a).map e) :
    encode a = encode b := by
  cases a <;> cases b <;> simp [pointX,pointY] at hx hy
  · rfl
  · simp [hx,hy,he]

theorem ready (hp3 : 3 ≤ p)
    (hc : ∀ x : RoughInput p, ∀ G : CurvePackage (FR.base.model x), CenteredCircleTableExists G) :
    ∃ T : ∀ x, CircleTable (EP.G x), ∃ _ : ∀ x, Pack (T x).presentation.k2,
      Ready EP (fun x => (T x).presentation) := by
  obtain ⟨a,ha,hs⟩ := centers EP hp3
  choose T e F h using fun x =>
    hc x (EP.G x) (EP.k2 x) (EP.sqrtEta x) (EP.sqrtEta_sq x) (EP.sqrtEta_outside x)
      (EP.finrank_k2 x) (EP.card_k2 x) (desc EP x).σ (desc EP x).R (desc EP x).T
      (sx EP x) (sy EP x) (desc EP x).rx (desc EP x).ry (desc EP x).tx (desc EP x).ty
      (a x).1 (a x).2 (hs x).1 (hs x).2.1 (hs x).2.2
  let U x := (T x).presentation
  let pk : ∀ x, Pack (U x).k2 := fun x => ⟨fun z => encode ((e x).symm z)⟩
  have enc x z : encode (e x z) = encode z :=
    congrArg encode ((e x).symm_apply_apply z)
  have fwd : PF (roughWord p) (fun x z => e x z) :=
    fun {_ _ _} _ {_} hz => hz.of_encode fun j => (enc ..).symm
  have pt x t : encode t = encode (F x t) :=
    encodePoint t (F x t) (e x) (enc x) ((h x).2.1 t) ((h x).2.2.1 t)
  have go : PF (roughWord p) (fun x t => F x t) :=
    fun {_ _ _} _ {_} ht => ht.of_encode fun j => pt ..
  have back : PF (roughWord p) (fun x t => (F x).symm t) := by
    intro J Y σ g t ht
    exact ht.of_encode fun j => by rw [pt (σ j) ((F (σ j)).symm _),AddEquiv.apply_symm_apply]
  have plus x := (h x).2.2.2.2.2.2.1
  have rat x := (h x).2.2.2.2.1
  refine ⟨T,pk,transfer EP.pfield_k2 (fun x => (e x).symm.toRingEquiv) (fun _ _ => rfl),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro J Y σ g z hz
    exact (fwd g (EP.embed_k2_P g hz)).congr fun j => (e (σ j)).commutes _
  · refine ⟨fun x => (EP.elems_k2 x).map (e x),EP.elems_k2_P.map ?_,?_⟩
    · intro J Y σ g z _ hz
      exact fwd g hz
    · intro x z
      exact List.mem_map.mpr ⟨_,EP.elems_k2_complete x _,(e x).apply_symm_apply z⟩
  · intro J Y σ g t ht
    have E := (mapCurve EP.embed_k2_P EP.prog.E1_P).pull g
    have R := rationalP EP g (subPt (EP.pfield_k.pull g) (EP.prog.E1_P.pull g)
      (EP.prog.Rstar_P.pull g) (ha.snd.pull g))
    have K := EP.pfield_k2.pull g
    have z := chord K E R (subPt K E (back g ht) (ha.fst.pull g))
    apply (z.optionMap (f := fun j w => e (σ j) w)
      (fun {_ _ _} i {_} hw => fwd (g.trans i) hw)).congr
    intro j
    rw [← plus, AddEquiv.apply_symm_apply]
  · intro J Y σ g t ht
    exact (go g (twistedP EP g ht)).congr fun j => (h (σ j)).2.2.2.2.2.1 _
  · intro J Y σ g t ht
    exact (go g (sigmaP EP g (back g ht))).congr fun j => by
      dsimp only
      rw [(h (σ j)).2.2.2.1,AddEquiv.apply_symm_apply]
  · intro J Y σ g t ht
    exact (go g (rationalP EP g ht)).congr fun j => rat _ _
  · intro x r d b H hn hv z
    have nz : (backPlane (e x) H).polynomial (auxiliaryQ p x.val.n) ≠ 0 := by
      intro he
      apply hn
      rw [← backPoly (e x),he,Polynomial.map_zero]
    have hm := (h x).2.2.2.2.2.2.2 r d b (backPlane (e x) H) nz
    have hh : ∀ t, (U x).minus (F x t) =
        (chordPencil (extCurve EP x) ((desc EP x).R ((EP.G x).core.Rstar - (a x).2))
          (t - (a x).1 + (desc EP x).R (EP.G x).core.Rstar)).map (e x) := by
      intro t
      rw [(U x).minus_translation,← rat,← map_add,plus,add_sub_right_comm]
    have hw := hm (by
      intro t ht
      apply (e x).injective
      rw [backEval,map_zero,← plus,← hh]
      exact hv _ ht)
    obtain ⟨w,rfl⟩ : ∃ w, Option.map (e x) w = z :=
      ⟨z.map (e x).symm, by cases z <;> simp⟩
    exact (backWeight (e x) H _ nz hn w).symm.trans (hw w)

end FixedDLP.Prove2Me.M08c2.Pipeline
