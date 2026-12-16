import Solutions.M08c2a_Fit
noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny TauCeti.VeluPointMap M04b
set_option maxHeartbeats 800000

open BinaryPT Polynomial

section
variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  [∀ i, DecidableEq (K i)] {E V : ∀ i, CubicModel (K i)}
  {Q : ∀ i, (E i).Point} {d : I → ℕ}
  {φ : ∀ i, (E i).Point →+ (V i).Point}

lemma mapP (H : PField X K) (hE : P X E) (hQ : P X Q) (hd : P X d) (hs : Small X d)
    (hp : ∀ i, 0 < d i) (ho : ∀ i, addOrderOf (Q i) = d i)
    (hk : ∀ i U, φ i U = 0 ↔ ∃ j : ℕ, U = j • Q i)
    (hv : ∀ i, Sums (d i) (Q i) (φ i)) :
    PF X (fun i U => φ i U) := by
  intro J Y σ a U hu
  have k := H.pull a
  have := k.faithful
  let L j := List.ofFn (fun t : Fin (d (σ j)) => t.val • Q (σ j))
  have hl : P Y L := by
    apply (hd.pull a).ofFn (hs.pull a)
    intro M Z τ b i hi
    exact mulPt (H.pull (a.trans b)) (hE.pull (a.trans b)) hi.finVal (hQ.pull (a.trans b))
  have hz : P Y (fun j => decide (φ (σ j) (U j) = 0)) := by
    refine (hu.mem hl).congr fun j => Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq,hk,reduce_mul (ho _) (hp _),L,List.mem_ofFn]
    exact exists_congr fun _ => eq_comm
  have hx : P Y (fun j => vSum (d (σ j)) (Q (σ j)) (U j) Point.xCoord) := by
    apply P.congr (k.sum (hl.map (f := fun j A => (U j + A).xCoord - A.xCoord) ?_))
    · intro j; unfold L; rw [List.map_ofFn,Fin.sum_ofFn]; rfl
    intro M Z τ b A _ hA
    have l := k.pull b
    exact l.sub (coordX l (addPt l (hE.pull (a.trans b)) (hu.pull b) hA)) (coordX l hA)
  have hy : P Y (fun j => vSum (d (σ j)) (Q (σ j)) (U j) Point.yCoord) := by
    apply P.congr (k.sum (hl.map (f := fun j A => (U j + A).yCoord - A.yCoord) ?_))
    · intro j; unfold L; rw [List.map_ofFn,Fin.sum_ofFn]; rfl
    intro M Z τ b A _ hA
    have l := k.pull b
    exact l.sub (coordY l (addPt l (hE.pull (a.trans b)) (hu.pull b) hA)) (coordY l hA)
  refine (hz.ite (P.none Y _) (hx.pair hy).some).of_encode ?_
  intro j
  dsimp only
  split
  · rename_i h; rw [h]; rfl
  · rename_i h
    obtain ⟨h1,h2⟩ := hv _ _ h
    rw [← h1,← h2]
    generalize φ (σ j) (U j) = R at *
    cases R with
    | zero => exact (h rfl).elim
    | some => rfl

lemma on_curve {F : Type} [Field F] (V : CubicModel F) [V.curve.IsElliptic] (R : V.Point)
    (h : R ≠ 0) : R.yCoord ^ 2 = V.polynomial.eval R.xCoord := by
  cases R with
  | zero => exact (h rfl).elim
  | some _ _ h' => exact (eqn V).mp h'

lemma cubic_inj {F : Type} [Field F] {V W : CubicModel F} (h : V.polynomial = W.polynomial) : V = W := by
  have h2 := congrArg (fun f : F[X] => f.coeff 2) h
  have h1 := congrArg (fun f : F[X] => f.coeff 1) h
  have h0 := congrArg (fun f : F[X] => f.coeff 0) h
  cases V; cases W
  simp [CubicModel.polynomial,coeff_X_pow,coeff_C] at h2 h1 h0
  simp [h2,h1,h0]

lemma targetP [∀ i, Fintype (K i)] [∀ i, (V i).curve.IsElliptic]
    {l : ∀ i, List (K i)} {m : ∀ i, List (E i).Point}
    (H : PField X K) (hl : P X l) (hc : ∀ i z, z ∈ l i)
    (hm : P X m) (hm' : ∀ i z, z ∈ m i)
    (hf : PF X (fun i U => φ i U)) (hb : ∀ i, 7 < Nat.card (φ i).range) :
    P X V := by
  classical
  have := H.faithful
  let curves i := ((l i).product ((l i).product (l i))).map
    (fun z => (⟨z.1,z.2.1,z.2.2⟩ : CubicModel (K i)))
  have hC : P X curves := by
    apply (hl.product (hl.product hl)).map
    intro J Y σ a z _ hz
    exact hz
  let r i (W : CubicModel (K i)) := ∀ U, φ i U ≠ 0 →
    (φ i U).yCoord ^ 2 = W.polynomial.eval (φ i U).xCoord
  have ht : PFOnList X curves (fun i W => decide (r i W)) := by
    intro J Y σ a W _ hw
    have hu : P Y (fun j => (m (σ j)).all fun U => decide (φ (σ j) U = 0) ||
        decide ((φ (σ j) U).yCoord ^ 2 = (W j).polynomial.eval (φ (σ j) U).xCoord)) := by
      apply (hm.pull a).all
      intro M Z τ b U _ hU
      have k := H.pull (a.trans b)
      have hy := hf (a.trans b) hU
      exact (hy.eq ((zeroPt X V).pull (a.trans b))).bor
        (k.eq (k.pow (coordY k hy) (P.const Z 2)) (evalCubic k (hw.pull b) (coordX k hy)))
    exact hu.congr fun j => Bool.eq_iff_iff.mpr (by
      simp only [List.all_eq_true,hm',forall_const,Bool.or_eq_true,decide_eq_true_eq,r,
        or_iff_not_imp_left])
  have hex i : ∃ W ∈ curves i, r i W :=
    ⟨V i,List.mem_map.mpr ⟨((V i).a2,(V i).a1,(V i).a0),List.mem_product.mpr
      ⟨hc ..,List.mem_product.mpr ⟨hc ..,hc ..⟩⟩,rfl⟩,fun _ => on_curve _ _⟩
  obtain ⟨W,hw,he⟩ := pick (r := r) hC ht hex
  refine hw.congr fun i => cubic_inj ?_
  obtain ⟨s,hs,h⟩ := image_x (φ i) (n := 3) (hb i)
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun z : s => z.val) Subtype.val_injective
  · rintro ⟨x,hx⟩
    obtain ⟨U,hu,rfl⟩ := h x hx
    exact (he i U hu).symm.trans (on_curve _ _ hu)
  · simpa [poly_degree] using hs
end

variable {k : Type} [Field k] [DecidableEq k] {E V : CubicModel k}
  [E.curve.IsElliptic] [V.curve.IsElliptic] {d : ℕ}

lemma eval_rat (φ : Isogeny E.curve.toAffine V.curve.toAffine) (U : E.Point)
    (h : proj φ U ≠ 0) :
    φ.xRatFunc.num.eval U.xCoord = (proj φ U).xCoord * φ.xRatFunc.denom.eval U.xCoord := by
  cases U with
  | zero => exact (h (map_zero _)).elim
  | some x y hu =>
    have hd := (pointMap_ofIsogeny_some_eq_zero_iff (φ := φ) hu).not.mp h
    exact ((eq_div_iff hd).mp (xCoord_pointMap_ofIsogeny_some (φ := φ) hu hd)).symm

lemma enough [Fintype k] {Q : E.Point} (A : QuotData E Q d)
    (hp : 0 < d) (hq : addOrderOf Q = d) (hl : 7*d < Nat.card E.Point)
    (f g : k[X]) (hf : f.natDegree ≤ 2*d) (hg : g.natDegree ≤ 2*d)
    (he : ∀ U : {U // proj A.φ U ≠ 0}, f.eval U.val.xCoord = g.eval U.val.xCoord) :
    f = g := by
  classical
  let φ := proj A.φ
  have hk : φ.ker = AddSubgroup.zmultiples Q := by
    ext U
    exact (A.ker U).trans (cyclic_iff (hq.symm ▸ hp)).symm
  let := Fintype.ofFinite E.Point
  let s := Finset.univ.filter (fun U => φ U ≠ 0)
  have hc : Nat.card φ.ker = d := by rw [hk,Nat.card_zmultiples,hq]
  have hsz : s.card = Nat.card E.Point - d := by
    rw [← hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change _ = _ - Fintype.card {u // φ u = 0}
    rw [← Fintype.card_subtype_compl, Fintype.card_subtype]
  have h := many_x (s := s) (by
    intro U hu hz
    exact (Finset.mem_filter.mp hu).2 (by rw [hz,map_zero]))
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun z : s.image Point.xCoord => z.val)
    Subtype.val_injective
  · rintro ⟨x,hx⟩
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hx
    exact he ⟨U,(Finset.mem_filter.mp hu).2⟩
  · rw [Fintype.card_coe]; omega



variable {p : ℕ} [NeZero p]

structure QuotProg (B : BaseFieldsProg p) where
  E : ∀ x, CubicModel (B.k x)
  [ell : ∀ x, (E x).curve.IsElliptic]
  Q : ∀ x, (E x).Point
  good : ∀ x, Good p x.val.n (E x)
  ord : ∀ x, addOrderOf (Q x) = extensionDegree x.val.n
  A : ∀ x, QuotData (E x) (Q x) (extensionDegree x.val.n)
  eP : P (roughWord p) E
  qP : P (roughWord p) Q
  vP : P (roughWord p) (fun x => (A x).V)
  fP : PF (roughWord p) (fun x U => proj (A x).φ U)
  nP : PolyP (roughWord p) (fun x => (A x).φ.xRatFunc.num)
  dP : PolyP (roughWord p) (fun x => (A x).φ.xRatFunc.denom)

attribute [instance] QuotProg.ell

lemma posD (n : ℕ) : 0 < extensionDegree n := by have := extensionDegree_ge_four n; omega

lemma quotProg (hp : p.Prime) (hp3 : 3 ≤ p) (B : BaseFieldsProg p) (H : Params p) :
    Nonempty (QuotProg B) := by
  have hfloor := floorP hp hp3 B H
  cases hfloor with | intro E h1 =>
  cases h1 with | intro Q h2 =>
  cases h2 with | intro hE h3 =>
  cases h3 with | intro hQ h =>
  have hell x := (elliptic_iff (E x) (two_ne hp3)).mpr (h x).1.1
  have hl x : 7 * extensionDegree x.val.n < Nat.card (E x).Point := by
    apply lt_trans _ (h x).1.2.2.1
    have := M04a.s_large (H.facts x)
    unfold auxiliaryQ
    nlinarith
  have hA_nonempty : Nonempty (∀ x, QuotData (E x) (Q x) (extensionDegree x.val.n)) :=
    ⟨fun x => Classical.choice (quotient_exists_with_velu (Q x) (h x).2 (posD _) (hl x))⟩
  rcases hA_nonempty with ⟨A⟩
  let φ x := proj (A x).φ
  have k := B.pfield_k
  have hf : PF (roughWord p) (fun x U => φ x U) :=
    mapP (φ := φ) k hE hQ H.d H.ds (fun _ => posD _) (fun i => (h i).2)
      (fun i => (A i).ker) (fun i => (A i).sums)
  obtain ⟨m,hm,hc⟩ := points k B.elems_k_P B.elems_k_complete hE hell
  have hv := targetP (φ := φ) k B.elems_k_P B.elems_k_complete hm hc hf (fun i => by
    have hh := hl i
    rw [range_size _ (posD _) (h i).2 (A i).ker] at hh
    exact Nat.lt_of_mul_lt_mul_right hh)
  have := k.faithful
  let r i (U : (E i).Point) := φ i U ≠ 0
  have hr : PFOnList (roughWord p) m (fun i U => decide (r i U)) := by
    intro J Y σ a U _ hu
    exact ((hf a hu).eq ((zeroPt _ (fun i => (A i).V)).pull a)).bnot.congr
      fun i => by simp [r]
  obtain ⟨l,hL,hc'⟩ := restrictList (r := r) hm hr (fun i z _ => hc i z)
  have ht : PF (roughWord p) (fun i (U : Subtype (r i)) => U.val.xCoord) := by
    intro J Y σ a U hu
    exact coordX (k.pull a) hu.subtypeVal
  have hR : PF (roughWord p) (fun i (U : Subtype (r i)) => (φ i U.val).xCoord) := by
    intro J Y σ a U hu
    exact coordX (k.pull a) (hf a hu.subtypeVal)
  have hND : ∃ (N D : ∀ x, Polynomial (B.k x)),
      (∀ x, N x = (A x).φ.xRatFunc.num) ∧ (∀ x, D x = (A x).φ.xRatFunc.denom) :=
    ⟨fun x => (A x).φ.xRatFunc.num, fun x => (A x).φ.xRatFunc.denom, fun _ => rfl, fun _ => rfl⟩
  rcases hND with ⟨N, D, hN_eq, hD_eq⟩
  have hn i : (N i).natDegree = extensionDegree i.val.n := by
    rw [hN_eq]; exact (A i).φ.degree_eq_natDegree_num_xRatFunc.symm.trans (A i).degree
  have hd i : (D i).natDegree ≤ extensionDegree i.val.n := by
    rw [hD_eq]; exact (A i).φ.natDegree_denom_lt_natDegree_num_xRatFunc.le.trans
      (((A i).φ.degree_eq_natDegree_num_xRatFunc.symm.trans (A i).degree).le)
  have hm_mon i : (D i).Monic := by rw [hD_eq]; exact RatFunc.monic_denom _
  have hc_cop i : IsCoprime (N i) (D i) := by rw [hN_eq, hD_eq]; exact RatFunc.isCoprime_num_denom _
  have he_ev i (z : Subtype (r i)) : (N i).eval z.val.xCoord = (φ i z.val).xCoord * (D i).eval z.val.xCoord := by
    rw [hN_eq, hD_eq]; exact eval_rat _ _ z.property
  obtain ⟨hn',hd'⟩ := RatFit.recoverP (Z := fun i => Subtype (r i))
    (t := fun i (U : Subtype (r i)) => U.val.xCoord)
    (R := fun i (U : Subtype (r i)) => (φ i U.val).xCoord) k H.d H.ds hL ht hR hc' N D (fun _ => posD _)
    hn hd hm_mon hc_cop he_ev
    (fun i => enough (A i) (posD _) (h i).2 (hl i))
  have hn'' : PolyP (roughWord p) (fun x => (A x).φ.xRatFunc.num) := by
    simpa [funext hN_eq] using hn'
  have hd'' : PolyP (roughWord p) (fun x => (A x).φ.xRatFunc.denom) := by
    simpa [funext hD_eq] using hd'
  exact ⟨⟨E,Q,fun i => (h i).1,fun i => (h i).2,A,hE,hQ,hv,hf,hn'',hd''⟩⟩

end FixedDLP.Prove2Me.M08c2
