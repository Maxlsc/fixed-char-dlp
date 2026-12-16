import Solutions.M08c2_ExecPackage
import Solutions.M08c2a_Quot
import Solutions.M08c2a_Branch

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP

noncomputable section
namespace M08c2
open BinaryPT BinaryTwo Polynomial M04c
set_option maxHeartbeats 650000

variable {p : ℕ} [NeZero p] {B : BaseFieldsProg p}
  {cs : ∀ x, List (B.k x)} {AF : AmbientFiberProg p B cs}

private lemma quadraticList {K : Type} [Field K] (u v : K) :
    Synthetic.poly [v,u,1] = quad u v := by
  simp [Synthetic.poly,quad]
  ring

private lemma linearList {K : Type} [Field K] (a : K) :
    Synthetic.poly [-a,1] = X - C a := by
  simp [Synthetic.poly]
  ring

private lemma branchProg (H : Params p) (W : CoreProg AF) :
    ∃ L : ∀ x, Branch (W.S x).core,
      P (roughWord p) (fun x => (L x).D.cubic) ∧
      PolyP (roughWord p) (fun x => (L x).D.factor) ∧
      PF (roughWord p) (fun x => (L x).π) := by
  obtain ⟨r,a,b,L,hr,ha,hb,h⟩ := branches H W
  have K := B.pfield_k
  have J := AF.pfield_J
  have raw : P (roughWord p) (fun x => (x.val.n,(x.val.f,x.val.g,x.val.h))) := P.input _
  have h4 := (P.const _ 4).ndvd raw.fst
  have htwo : P (roughWord p) (fun x => (2 : B.k x)) :=
    (K.add K.one K.one).congr fun _ => by norm_num
  have hfour : P (roughWord p) (fun x => (4 : B.k x)) :=
    (K.add htwo htwo).congr fun _ => by norm_num
  have hA := K.mul (K.neg htwo) ha
  have hB := K.sub (K.pow ha (P.const _ 2)) (K.mul hfour hb)
  have hC : P (roughWord p) (fun x => ascended (a x) (b x)) := hA.pair (hB.pair K.zero)
  have hsq := K.pow htwo (P.const _ 2)
  have h₂ : P (roughWord p) (fun x => lead (B.k x)) := K.div K.one hsq
  have h₁ : P (roughWord p) (fun x => mid (r x) (a x)) :=
    K.add (K.div (K.sub hA (K.mul htwo K.zero)) hsq) hr
  have h₀ : P (roughWord p) (fun x => lastCoeff (r x) (a x) (b x)) :=
    K.sub (K.div (K.add (K.sub (K.pow K.zero (P.const _ 2)) (K.mul hA K.zero)) hB) hsq)
      (K.mul hr K.zero)
  refine ⟨L,?_,?_,?_⟩
  · exact (h4.ite hC W.eP).congr fun x => (h x).1.symm
  · have emb : PF (roughWord p) (fun x => algebraMap (B.k x) (AF.J x)) := AF.embed_kJ_P
    have hu := J.div (J.sub (emb.apply h₁) W.aP) (emb.apply h₂)
    have hv := J.div (emb.apply h₀) (emb.apply h₂)
    refine ⟨_,h4.ite (hv.cons (hu.cons J.one.singleton)) ((J.neg W.aP).cons J.one.singleton),?_⟩
    intro x
    refine Eq.trans ?_ (h x).2.1.symm
    by_cases ht : 4 ∣ x.val.n
    · simp only [ht,↓reduceIte]
      exact quadraticList (K := AF.J x) _ _
    · simp only [ht,↓reduceIte]
      exact linearList (K := AF.J x) _
  · intro I Y σ u z hz
    have k := K.pull u
    have hx := k.div (k.add (k.add (k.mul (h₂.pull u) (k.pow hz (P.const _ 2)))
      (k.mul (h₁.pull u) hz)) (h₀.pull u)) hz
    refine ((h4.pull u).ite hx hz).congr fun i => ?_
    refine Eq.trans ?_ (congrFun (h (σ i)).2.2 (z i)).symm
    dsimp only
    by_cases ht : 4 ∣ (σ i).val.n <;> simp only [ht,↓reduceIte] <;> rfl

private lemma samplesProg (H : Params p) (D : ∀ x, InterpolationInstance (AF.toFiber x))
    (hc : P (roughWord p) (fun x => (D x).cubic)) :
    ∃ m : ∀ x, List (Samples (D x)), P (roughWord p) m ∧ ∀ x z, z ∈ m x := by
  classical
  let r x (z : B.k x) := z ∈ omega (auxiliaryQ p x.val.n) (D x).cubic
  refine restrictList (r := r) B.elems_k_P ?_ (fun _ _ _ => B.elems_k_complete _ _)
  intro I Y σ u z _ hz
  have k := B.pfield_k.pull u
  have he := ((H.q.pull u).nsub (P.const Y 1)).ndiv (P.const Y 2)
  refine (k.eq (k.pow (evalCubic k (hc.pull u) hz) he) (k.neg k.one)).congr
    fun i => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,fun h => (Finset.mem_filter.mp h).2⟩



private def assembleAt {n : ℕ} {f g h : Word p} {I : FieldModel p n f g h}
    {F : Fiber p n I} (U : CurveCore F) (L : Branch U) (z : Samples L.D) : CurvePackage I where
  fiber := F
  core := U
  interpolation := L.D
  branch := L.geom
  rawSamples := (omega (auxiliaryQ p n) L.D.cubic).image L.π
  rawSamples_description := L.desc
  rawBase := ⟨L.π z.val, Finset.mem_image_of_mem _ z.property⟩
  alpha_away := fun x _ => alpha_away' U x
  pullback := fun x => ⟨L.π x.val, Finset.mem_image_of_mem _ x.property⟩
  pullback_surjective := by
    rintro ⟨w,hw⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨⟨x,hx⟩,rfl⟩
  sampleBase := z
  pullback_base := rfl
  pullback_power := fun j _ x => L.power _ _ x.property z.property j

private lemma rawProg (D : ∀ x, InterpolationInstance (AF.toFiber x))
    (π : ∀ x, B.k x → B.k x) (hπ : PF (roughWord p) π)
    (m : ∀ x, List (Samples (D x))) (hm : P (roughWord p) m) (hall : ∀ x z, z ∈ m x) :
    ∃ l : ∀ x, List {z : B.k x // z ∈ (omega (auxiliaryQ p x.val.n) (D x).cubic).image (π x)},
      P (roughWord p) l ∧ ∀ x z, z ∈ l x := by
  classical
  let r x (z : B.k x) := z ∈ (omega (auxiliaryQ p x.val.n) (D x).cubic).image (π x)
  have ht : P (roughWord p) (fun x => (m x).map (fun z => π x z.val)) := by
    apply hm.map
    intro I Y σ u z _ hz
    exact hπ u hz.subtypeVal
  refine restrictList (r := r) B.elems_k_P ?_ (fun _ _ _ => B.elems_k_complete _ _)
  intro I Y σ u z _ hz
  refine (hz.mem (ht.pull u)).congr fun i => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq,decide_eq_true_eq,List.mem_map]
  exact ⟨fun ⟨a,_,h⟩ => Finset.mem_image.mpr ⟨a.val,a.property,h⟩,fun h => by
    obtain ⟨a,ha,h'⟩ := Finset.mem_image.mp h
    exact ⟨⟨a,ha⟩,hall _ _,h'⟩⟩


/-- Assemble only after computing the sample list. The same base sample
therefore supplies the base of the raw table in either branch. -/
theorem execOfCore (FR : FieldsAndRootsPackage p) (H : Params p)
    {s : ∀ x, List (FR.base.k x)} (F : AmbientFiberProg p FR.base s)
    (W : CoreProg F) : Nonempty (ExecCurvePackage p FR) := by
  obtain ⟨L,hc,hf,hπ⟩ := branchProg H W
  let D x := (L x).D
  obtain ⟨m,hm,hall⟩ := samplesProg (AF := F) H D hc
  obtain ⟨l,hl,hl'⟩ := rawProg (AF := F) D (fun x => (L x).π) hπ m hm hall
  have hn x : m x ≠ [] := by
    obtain ⟨z,hz⟩ := (D x).sample_nonempty
    exact List.ne_nil_of_mem (hall x ⟨z,hz⟩)
  let z x := (m x).head (hn x)
  let G x := assembleAt (W.S x).core (L x) (z x)
  let _ : ∀ x, Pack (G x).fiber.k := FR.base.pack_k
  let _ : ∀ x, Pack (G x).fiber.J := F.pack_J
  have hz : P (roughWord p) z := hm.head hn
  have hp : P (roughWord p) (fun x => (L x).π (z x).val) :=
    PF.apply (f := fun x => (L x).π) hπ hz.subtypeVal
  refine ⟨{
    H := H
    G := G
    pack_k := FR.base.pack_k
    faithful_k := FR.base.faithful_k
    pfield_k := FR.base.pfield_k
    elems_k := FR.base.elems_k
    elems_k_P := FR.base.elems_k_P
    elems_k_complete := FR.base.elems_k_complete
    pack_J := F.pack_J
    faithful_J := F.faithful_J
    pfield_J := F.pfield_J
    embed_kJ_P := F.embed_kJ_P
    embed_FJ_P := F.embed_FJ_P
    k2 := FR.base.k2
    field_k2 := FR.base.field_k2
    finite_k2 := FR.base.finite_k2
    dec_k2 := FR.base.dec_k2
    alg_k2 := FR.base.alg_k2
    pack_k2 := FR.base.pack_k2
    faithful_k2 := FR.base.faithful_k2
    pfield_k2 := FR.base.pfield_k2
    embed_k2_P := FR.base.embed_k2_P
    frob_k2_P := FR.base.frob_k2_P
    coords_k2 := FR.base.coords_k2
    coords_k2_P := FR.base.coords_k2_P
    sqrtEta := FR.base.sqrtEta
    sqrtEta_P := FR.base.sqrtEta_P
    sqrtEta_sq := fun x => (FR.base.sqrtEta_sq x).trans
      (congrArg (algebraMap (FR.base.k x) (FR.base.k2 x)) (W.eta x).symm)
    sqrtEta_outside := FR.base.sqrtEta_outside
    coords_k2_spec := FR.base.coords_k2_spec
    finrank_k2 := FR.base.finrank_k2
    card_k2 := FR.base.card_k2
    elems_k2 := FR.base.elems_k2
    elems_k2_P := FR.base.elems_k2_P
    elems_k2_complete := FR.base.elems_k2_complete
    prog := {
      E_P := W.eP
      Q_P := W.qP
      E1_P := W.vP
      b_P := W.bP
      Rstar_P := W.rP
      coset_P := W.cP
      quot_num_P := W.nP
      quot_den_P := W.dP
      rawSamples_list := l
      rawSamples_P := hl
      rawSamples_complete := hl'
      rawBase_P := hp
      samples_list := m
      samples_P := hm
      samples_complete := hall
      pullback_P := ?_
      factor_P := hf
    }
  }⟩
  intro I Y σ u x hx
  exact hπ u (P.subtypeVal hx)

end M08c2
end

theorem sol_m08c2a_exec_package (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (A : OddIngredients p)
    (FR : FieldsAndRootsPackage p) :
    Nonempty (ExecCurvePackage p FR) := by
  have H := M08c2.params hp A
  obtain ⟨T⟩ := M08c2.quotProg hp hp3 FR.base H
  obtain ⟨s,⟨F⟩⟩ := M08c2.ambient FR T
  obtain ⟨W⟩ := M08c2.coreProg H F T
  exact M08c2.execOfCore FR H F W

#print axioms sol_m08c2a_exec_package

end FixedDLP.Prove2Me

