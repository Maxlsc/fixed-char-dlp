import Solutions.M08c2_Enumerate
noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open BinaryPT WeierstrassCurve
set_option maxHeartbeats 650000
variable {p : ℕ} [NeZero p]

omit [NeZero p] in
lemma two_ne {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F p] (h : 3 ≤ p) : (2 : F) ≠ 0 :=
  M04b.two_ne (by rw [ringChar.eq F p]; omega)

lemma sepP {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    [∀ i, DecidableEq (K i)] {E : ∀ i, CubicModel (K i)}
    (H : PField X K) (hE : P X E) (h2 : ∀ i, (2 : K i) ≠ 0) :
    P X (fun i => @decide (E i).polynomial.Separable (Classical.propDecidable _)) := by
  have h := coeffs hE
  have hn (n : ℕ) := H.natCast (P.const X n)
  have ht := H.sub (H.mul (H.pow h.fst (P.const X 2)) (H.pow h.snd.fst (P.const X 2)))
    (H.mul (hn 4) (H.pow h.snd.fst (P.const X 3)))
  have hu := H.sub ht (H.mul (H.mul (hn 4) (H.pow h.fst (P.const X 3))) h.snd.snd)
  have hv := H.sub hu (H.mul (hn 27) (H.pow h.snd.snd (P.const X 2)))
  have hd := H.add hv (H.mul (H.mul (H.mul (hn 18) h.fst) h.snd.fst) h.snd.snd)
  refine (H.isZero hd).bnot.congr fun i => Bool.eq_iff_iff.mpr ?_
  have he : (E i).curve.Δ = 2^4 * (M04b.cubic (E i)).discr := by
    simp [CubicModel.curve, M04b.cubic, Cubic.discr, Δ, b₂, b₄, b₆, b₈]
    ; ring
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
    ← M04b.elliptic_iff _ (h2 i),isElliptic_iff,isUnit_iff_ne_zero, he,
    mul_ne_zero_iff,and_iff_right (pow_ne_zero 4 (h2 i))]
  norm_num [M04b.cubic,Cubic.discr]

def Good {K : Type} [Field K] [DecidableEq K] (p n : ℕ) (E : CubicModel K) : Prop :=
  let m := Nat.card E.Point
  E.polynomial.Separable ∧ E.Ordinary p ∧ auxiliaryQ p n < m ∧
    m ≤ auxiliaryQ p n + 16 * extensionDegree n ∧ extensionDegree n ∣ m ∧
    (¬4 ∣ n → m % 4 = 2) ∧ (4 ∣ n → 8 * extensionDegree n ∣ m) ∧
    ∃ G : E.Point, addOrderOf G = m

open M04a in
private theorem cyclic_cubic {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p : ℕ} (hp : p.Prime) [CharP K p] (hp3 : 3 ≤ p)
    (hK : ringChar K ≠ 2) (h2 : (2 : K) ≠ 0) (m : ℕ)
    (ht : ¬ (p : ℤ) ∣ (Nat.card K : ℤ) + 1 - m)
    (hH : ((Nat.card K : ℤ) + 1 - m) ^ 2 < 4 * (Nat.card K : ℤ)) :
    ∃ E : CubicModel K, E.polynomial.Separable ∧ E.Ordinary p ∧
      Nat.card E.Point = m ∧ IsAddCyclic E.Point := by
  obtain ⟨W, hW, hw, hcyc⟩ := exists_cyclic K hp _ ht hH
  let _ := invertibleOfNonzero h2
  obtain ⟨C, hC⟩ := W.exists_variableChange_isCharNeTwoNF
  let V := C • W
  let E : CubicModel K := ⟨V.a₂, V.a₄, V.a₆⟩
  have he : E.curve = V := WeierstrassCurve.ext
    V.a₁_of_isCharNeTwoNF.symm rfl V.a₃_of_isCharNeTwoNF.symm rfl rfl
  have hell : E.curve.IsElliptic := by rw [he]; unfold V; infer_instance
  have hequiv : Nonempty (E.Point ≃+ W.toAffine.Point) := by
    unfold CubicModel.Point
    rw [he]
    exact ⟨Affine.Point.addEquivVariableChange W C⟩
  obtain ⟨e⟩ := hequiv
  have hm : Nat.card E.Point = m := by
    rw [Nat.card_congr e.toEquiv]
    rw [frobeniusTrace_def, pointCount_eq_card_point] at hw
    omega
  refine ⟨E, (elliptic_iff h2 E).mp hell, ordinary hp hp3 hK E ?_, hm,
    isAddCyclic_of_surjective e.symm e.symm.surjective⟩
  rw [frobeniusTrace_def, pointCount_eq_card_point, hm]
  exact ht

omit [NeZero p] in
lemma exists_good {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K p]
    {n : ℕ} (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (hcard : Fintype.card K = auxiliaryQ p n) : ∃ E : CubicModel K, Good p n E := by
  have hp3 := P.odd_characteristic
  have hq : Nat.card K = auxiliaryQ p n := by rw [Nat.card_eq_fintype_card, hcard]
  obtain ⟨m, hl, hu, hd, hfull, hvolc, ht⟩ := M04a.target P hL
  have hs := M04a.s_large P
  obtain ⟨E, hsep, hord, hm, hcyc⟩ := cyclic_cubic P.prime hp3
    (K := K) (by rw [ringChar.eq K p]; omega) (two_ne hp3) m
    (by rwa [hq]) (by rw [hq]; exact M04a.hasse_interval rfl hs hl hu)
  exact ⟨E,hsep,hord,hm.symm ▸ hl,hm.symm ▸ hu,hm.symm ▸ hd,
    fun h => hm.symm ▸ (hfull h).2, fun h => hm.symm ▸ hvolc h,
    isAddCyclic_iff_exists_addOrderOf_eq_natCard.mp hcyc⟩

omit [NeZero p] in
lemma tests {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    [∀ i, DecidableEq (K i)] [∀ i, Fintype (K i)] [∀ i, CharP (K i) p]
    {E : ∀ i, CubicModel (K i)} {n : I → ℕ} {l : ∀ i, List (K i)}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (H : PField X K) (hE : P X E)
    (hl : P X l) (hc : ∀ i x, x ∈ l i) (hk : ∀ i, Fintype.card (K i) = auxiliaryQ p (n i))
    (hn : P X n) (hd : P X (fun i => extensionDegree (n i)))
    (hq : P X (fun i => auxiliaryQ p (n i))) :
    P X (fun i => @decide (Good p (n i) (E i)) (Classical.propDecidable _)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  apply (sepP H hE (fun _ => two_ne hp3)).boolCases
  · intro J Y σ a hs
    have he j := of_decide_eq_true (hs j)
    have hell (j : J) : (E (σ j)).curve.IsElliptic :=
      (M04b.elliptic_iff _ (two_ne hp3)).mpr (he j)
    have k := H.pull a
    have := k.faithful
    obtain ⟨m,hm,hm'⟩ := points k (hl.pull a) (fun _ => hc _) (hE.pull a) hell
    have hc' := cardP hm hm'
    have hcs : Small Y (fun j => Nat.card (E (σ j)).Point) := by
      refine hm.dedup.length_small.congr fun i => ?_
      let _ := Fintype.ofList (m i) (hm' i)
      rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup (List.nodup_dedup _),
        show (m i).dedup.toFinset = Finset.univ by ext; simp [hm'],Finset.card_univ]
    have hcyc : P Y (fun j => (m j).any (fun z => decide
        (addOrderOf z = Nat.card (E (σ j)).Point))) := by
      apply hm.any
      intro L Z τ b z _ hz
      exact orderP (k.pull b) (hE.pull (a.trans b)) hz (hc'.pull b) (hcs.pull b)
        (fun _ => Nat.card_pos)
    have hd' := hd.pull a
    have hq' := hq.pull a
    have h4 := (P.const Y 4).ndvd (hn.pull a)
    have ht := h4.bor ((hc'.nmod (P.const Y 4)).eq (P.const Y 2))
    have hv := h4.bnot.bor (((P.const Y 8).nmul hd').ndvd hc')
    have ho := (k.eq (k.natCast hc') k.one).bnot
    have hu := hc'.nle (hq'.nadd ((P.const Y 16).nmul hd'))
    refine (ho.band ((hq'.nlt hc').band (hu.band ((hd'.ndvd hc').band
      (ht.band (hv.band hcyc)))))).congr fun j => Bool.eq_iff_iff.mpr ?_
    have hh : Fintype.card (K (σ j)) = p^(auxiliaryExponent p (n (σ j))*2) := by
      rw [hk,pow_mul]; rfl
    simp only [decide_eq_true_eq]
    simp only [Good,he j,true_and,M04b.ordinary_iff _ hp3 _ hh, Bool.and_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,List.any_eq_true,hm']
    tauto
  · intro J Y σ a hs
    exact (P.const Y false).congr fun j => by
      have h := of_decide_eq_false (hs j)
      simp [Good,h]

private theorem selectCurve (hp : Nat.Prime p) (hp3 : 3 ≤ p) (B : BaseFieldsProg p) (H : Params p) :
    ∃ E : ∀ x, CubicModel (B.k x), P (roughWord p) E ∧ ∀ x, Good p x.val.n (E x) := by
  classical
  let l (x : RoughInput p) := B.elems_k x
  let curves (x : RoughInput p) :=
    ((l x).product ((l x).product (l x))).map
      (fun z => (⟨z.1,z.2.1,z.2.2⟩ : CubicModel (B.k x)))
  have hl := B.elems_k_P
  have hc : P (roughWord p) curves := by
    apply (hl.product (hl.product hl)).map
    intro J Y σ h z _ hz
    exact hz
  have raw : P (roughWord p) (fun x => (x.val.n, (x.val.f, (x.val.g,x.val.h)))) := P.input _
  have ht : PFOnList (roughWord p) curves (fun x E => decide (Good p x.val.n E)) := by
    intro J Y σ h E _ he
    exact tests (n := fun j => (σ j).val.n) (E := E) hp hp3 (B.pfield_k.pull h) he (hl.pull h) (fun j => B.elems_k_complete _)
      (fun j => B.card_k _) (raw.fst.pull h) (H.d.pull h) (H.q.pull h)
  have hex x : ∃ E ∈ curves x, Good p x.val.n E := by
    obtain ⟨E,h⟩ := exists_good (K := B.k x) (H.facts x) x.property.2 (B.card_k x)
    exact ⟨E,List.mem_map.mpr ⟨(E.a2,E.a1,E.a0),List.mem_product.mpr ⟨B.elems_k_complete _ _,List.mem_product.mpr ⟨B.elems_k_complete _ _,B.elems_k_complete _ _⟩⟩,rfl⟩,h⟩
  apply pick (l := curves) (r := fun x E => Good p x.val.n E) hc
  · exact ht
  · exact hex

omit [NeZero p] in
private lemma good_order {K : Type} [Field K] [DecidableEq K] {n : ℕ} {E : CubicModel K}
    (he : Good p n E) : ∃ Q : E.Point, addOrderOf Q = extensionDegree n := by
  obtain ⟨_,_,hl,_,hd,_,_,G,hg⟩ := he
  have hpos : 0 < Nat.card E.Point := Nat.zero_lt_of_lt hl
  have hk : Nat.card E.Point / extensionDegree n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hpos hd) (by have := extensionDegree_ge_four n; omega)).ne'
  refine ⟨(Nat.card E.Point / extensionDegree n) • G,?_⟩
  rw [addOrderOf_nsmul' G hk,hg,Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd hpos.ne']

theorem floorP (hp : Nat.Prime p) (hp3 : 3 ≤ p) (B : BaseFieldsProg p) (H : Params p) :
    ∃ (E : ∀ x, CubicModel (B.k x)) (Q : ∀ x, (E x).Point),
      P (roughWord p) E ∧ P (roughWord p) Q ∧
      ∀ x, Good p x.val.n (E x) ∧ addOrderOf (Q x) = extensionDegree x.val.n := by
  obtain ⟨E,hE,he⟩ := selectCurve hp hp3 B H
  have hl := B.elems_k_P
  have hell x := (M04b.elliptic_iff (E x) (two_ne hp3)).mpr (he x).1
  obtain ⟨m,hm,hm'⟩ := points B.pfield_k hl B.elems_k_complete hE hell
  have hs (x : RoughInput p) : 0 < extensionDegree x.val.n := by have := extensionDegree_ge_four x.val.n; omega
  have hx (x) : ∃ z ∈ m x, addOrderOf z = extensionDegree x.val.n := by
    obtain ⟨z,hz⟩ := good_order (he x)
    exact ⟨z,hm' x _,hz⟩
  have ho : PFOnList (roughWord p) m (fun x z => decide (addOrderOf z = extensionDegree x.val.n)) := by
    intro J Y σ h z _ hz
    exact orderP (B.pfield_k.pull h) (hE.pull h) hz (H.d.pull h) (H.ds.pull h) (fun j => hs _)
  obtain ⟨Q,hQ,hord⟩ := pick (r := fun x z => addOrderOf z = extensionDegree x.val.n) hm ho hx
  exact ⟨E,Q,hE,hQ,fun x => ⟨he x,hord x⟩⟩

#print axioms floorP
end FixedDLP.Prove2Me.M08c2
