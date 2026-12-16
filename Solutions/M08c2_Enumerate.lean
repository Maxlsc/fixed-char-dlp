import Solutions.M08c2_CurveProg
import Solutions.M08c2_Readout
import Solutions.M04_FloorCurve
import Solutions.M04b_Ordinary

noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open BinaryPT WeierstrassCurve
set_option maxHeartbeats 1200000

section List
variable {I : Type} {X : I → Tree} {V : I → Type} [∀ i, Pack (V i)]
    {l : ∀ i, List (V i)} {r : ∀ i, V i → Prop}

lemma restrictList [∀ i, DecidablePred (r i)] (hl : P X l)
    (hr : PFOnList X l (fun i x => decide (r i x)))
    (hc : ∀ i x, r i x → x ∈ l i) :
    ∃ m : ∀ i, List (Subtype (r i)), P X m ∧ ∀ i x, x ∈ m i := by
  let s i := (l i).filter (fun x => decide (r i x))
  have hs : P X s := hl.filter hr
  have h i : ∀ x ∈ s i, r i x := fun x h => of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨fun i => (s i).pmap (fun x h => ⟨x,h⟩) (h i),?_,?_⟩
  · apply hs.pmap (h := h)
    intro J Y σ a x hx hp
    exact hp
  · intro i x
    exact List.mem_pmap.mpr ⟨x.val,List.mem_filter.mpr
      ⟨hc i x.val x.property,decide_eq_true x.property⟩,rfl⟩

lemma pick [∀ i, DecidablePred (r i)] (hl : P X l)
    (hr : PFOnList X l (fun i x => decide (r i x)))
    (hc : ∀ i, ∃ x ∈ l i, r i x) :
    ∃ v : ∀ i, V i, P X v ∧ ∀ i, r i (v i) := by
  have hx (i) : ∃ x, (l i).find? (fun z => decide (r i z)) = some x := by
    cases he : (l i).find? (fun z => decide (r i z)) with
    | some x => exact ⟨x,rfl⟩
    | none =>
      obtain ⟨z,hz,h⟩ := hc i
      exact (List.find?_eq_none.mp he z hz (decide_eq_true h)).elim
  choose v hv using hx
  refine ⟨v,?_,fun i => by have hh := List.find?_some (hv i); exact of_decide_eq_true hh⟩
  have hf : P X (fun i => some (v i)) := (hl.find? hr).congr hv
  exact hf.raw.left

lemma cardP [∀ i, FaithfulPack (V i)] [∀ i, DecidableEq (V i)]
    (hl : P X l) (hc : ∀ i x, x ∈ l i) :
    P X (fun i => Nat.card (V i)) := by
  apply hl.dedup.length.congr
  intro i
  let := Fintype.ofList (l i) (hc i)
  rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup (List.nodup_dedup _),
    show (l i).dedup.toFinset = Finset.univ by ext; simp [hc],Finset.card_univ]

end List

section Cubic
variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  [∀ i, DecidableEq (K i)] {E : ∀ i, CubicModel (K i)}
  {l : ∀ i, List (K i)}

theorem points (H : PField X K) (hl : P X l) (hc : ∀ i x, x ∈ l i) (hE : P X E)
    (he : ∀ i, (E i).curve.IsElliptic) :
    ∃ m : ∀ i, List (E i).Point, P X m ∧ ∀ i x, x ∈ m i := by
  let r i (z : K i × K i) := z.2^2 = (E i).polynomial.eval z.1
  have hr : PFOnList X (fun i => (l i).product (l i)) (fun i z => decide (r i z)) := by
    intro J Y σ a z _ hp
    have k := H.pull a
    exact k.eq (k.pow hp.snd (P.const Y 2)) (evalCubic k (hE.pull a) hp.fst)
  obtain ⟨m,hm,hm'⟩ := restrictList (r := r) (hl.product hl) hr
    (fun i z _ => List.mem_product.mpr ⟨hc ..,hc ..⟩)
  let f (i) (z : Subtype (r i)) : (E i).Point :=
    .some z.val.1 z.val.2 ((M04b.eqn (E i)).mpr z.property)
  refine ⟨fun i => 0 :: (m i).map (f i),(zeroPt X E).cons (hm.map ?_),?_⟩
  · intro J Y σ a z _ hp
    exact hp.subtypeVal.some
  · intro i x
    cases x with
    | zero => exact List.mem_cons_self ..
    | some x y h =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨⟨(x,y),(M04b.eqn _).mp h⟩,hm' i _,rfl⟩)

lemma orderP {a : ∀ i, (E i).Point} {m : I → ℕ} (H : PField X K)
    (hE : P X E) (ha : P X a) (hm : P X m) (hs : Small X m) (hpos : ∀ i, 0 < m i) :
    P X (fun i => decide (addOrderOf (a i) = m i)) := by
  have := H.faithful
  have hh : P X (fun i => (List.range (m i)).all
      (fun j => decide (j = 0) || !(decide (j • a i = 0)))) := by
    apply (hm.range hs).all
    intro J Y σ h j _ hj
    exact (hj.eq (P.const Y 0)).bor
      ((mulPt (H.pull h) (hE.pull h) hj (ha.pull h)).eq ((zeroPt X E).pull h)).bnot
  apply (((mulPt H hE hm ha).eq (zeroPt X E)).band hh).congr
  intro i
  have hp := hpos i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,← addOrderOf_dvd_iff_nsmul_eq_zero]
  constructor
  · rintro ⟨hd,h⟩
    have := Nat.le_of_dvd hp hd
    by_contra he
    have hz := (h _ (by omega : addOrderOf (a i) < m i)).resolve_right (not_not.mpr (dvd_refl _))
    simp [hz] at hd
    omega
  · intro he
    rw [he]
    exact ⟨dvd_refl _,fun j hj => or_iff_not_imp_left.mpr fun hn hd =>
      hj.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)⟩

end Cubic
end FixedDLP.Prove2Me.M08c2
