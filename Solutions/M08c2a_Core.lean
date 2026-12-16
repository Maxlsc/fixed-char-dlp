import Solutions.M08c2_ExecPackage
import Solutions.M08c2a_Quot
noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open BinaryPT BinaryTwo Polynomial M04b WeierstrassCurve WeierstrassCurve.Affine TauCeti
set_option maxHeartbeats 1200000
open scoped IntermediateField
variable {k : Type} [Field k] {d : ℕ}

private lemma extension (k : Type) [Field k] [Fintype k] (hd : 0 < d) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra k L), Module.finrank k L = d := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : Algebra (ZMod p) k := ZMod.algebra (R := k) p
  let n := Module.finrank (ZMod p) k
  have hn : 0 < n := Module.finrank_pos
  let L := GaloisField p (n * d)
  let : Fintype L := Fintype.ofFinite L
  have he : Module.finrank (ZMod p) L = n*d := GaloisField.finrank p (Nat.mul_pos hn hd).ne'
  have hv : Module.finrank (ZMod p) k ∣ Module.finrank (ZMod p) L := by rw [he]; exact dvd_mul_right _ _
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hv
  let : Algebra k L := φ.toRingHom.toAlgebra
  let : IsScalarTower (ZMod p) k L := IsScalarTower.of_algHom φ
  exact ⟨L, inferInstance, inferInstance, inferInstance,
    Nat.mul_left_cancel hn ((Module.finrank_mul_finrank (ZMod p) k L).trans he)⟩

private lemma irreducible_of_period [Fintype k] {L : Type} [Field L] [Fintype L] [Algebra k L]
    {g : k[X]} {a : L} (hm : g.Monic) (hg : g.natDegree = d)
    (hr : aeval a g = 0) (h : ∀ i : ℕ, a ^ (Fintype.card k ^ i) = a ↔ d ∣ i) :
    Irreducible g := by
  classical
  have ha : IsIntegral k a := ⟨g,hm,hr⟩
  let := Fintype.ofFinite k⟮a⟯
  have hf := _root_.FiniteField.pow_card (⟨a,IntermediateField.mem_adjoin_simple_self k a⟩ : k⟮a⟯)
  rw [Module.card_eq_pow_finrank (K := k),IntermediateField.adjoin.finrank ha] at hf
  have hd := (h (minpoly k a).natDegree).mp (congrArg (fun z : k⟮a⟯ => (z : L)) hf)
  have he := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ha) hm (minpoly.dvd k a hr)
    (hg.le.trans (Nat.le_of_dvd (minpoly.natDegree_pos ha) hd))
  exact he.symm ▸ minpoly.irreducible ha

section Geometry
open TauCeti.Isogeny
variable [DecidableEq k] {E : CubicModel k} [E.curve.IsElliptic] {Q : E.Point}
  (A : QuotData E Q d)

private def fiberPoly (z : k) :=
  A.φ.xRatFunc.num - C z * A.φ.xRatFunc.denom

private lemma fiberDeg (z : k) : (fiberPoly A z).natDegree = d := by
  rw [fiberPoly,natDegree_sub_eq_left_of_natDegree_lt
    ((natDegree_C_mul_le _ _).trans_lt A.φ.natDegree_denom_lt_natDegree_num_xRatFunc)]
  exact A.φ.degree_eq_natDegree_num_xRatFunc.symm.trans A.degree

private def monicPoly (z : k) :=
  fiberPoly A z * C (fiberPoly A z).leadingCoeff⁻¹

private lemma monicSpec (hd : 0 < d) (z : k) :
    (monicPoly A z).Monic ∧ (monicPoly A z).natDegree = d := by
  have hn : fiberPoly A z ≠ 0 := ne_zero_of_natDegree_gt (by rwa [fiberDeg])
  exact ⟨monic_mul_leadingCoeff_inv hn,
    (natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hn))).trans (fiberDeg A z)⟩

variable [Fintype k] {L : Type} [Field L] [DecidableEq L] [Algebra k L]

private lemma fiberRoot (R : A.V.Point) (U : (E.curve⁄L).toAffine.Point)
    (h : extMap A.φ L U = up A.V.curve L R) (hn : R ≠ 0) :
    aeval U.xCoord (monicPoly A R.xCoord) = 0 := by
  have hz : extMap A.φ L U ≠ 0 := by
    rw [h]; exact fun he => hn (up_inj (he.trans (map_zero _).symm))
  have hx : (extMap A.φ L U).xCoord = algebraMap k L R.xCoord := by
    rw [h]; cases R with
    | zero => exact (hn rfl).elim
    | some => rfl
  unfold extMap geo at hz hx
  rw [Hom.ofIsogeny_map] at hz hx
  obtain ⟨hnum,hden⟩ := rat_parts A.φ (algebraMap k L)
  rw [monicPoly,map_mul,fiberPoly,map_sub,map_mul,aeval_C,← eval_map_algebraMap,
    ← eval_map_algebraMap,← hnum,← hden,← hx]
  apply mul_eq_zero_of_left
  apply sub_eq_zero.mpr
  cases U with
  | zero => exact (hz (map_zero _)).elim
  | some x y hu =>
    have hd := (pointMap_ofIsogeny_some_eq_zero_iff (φ := A.φ.map (algebraMap k L)) hu).not.mp hz
    exact ((eq_div_iff hd).mp (xCoord_pointMap_ofIsogeny_some
      (φ := A.φ.map (algebraMap k L)) hu hd)).symm

private lemma goodFiber (hd : 2 < d) (ho : addOrderOf Q = d) :
    ∃ z, Irreducible (monicPoly A z) := by
  classical
  obtain ⟨J,_,_,_,hj⟩ := extension k (show 0 < d by omega)
  obtain ⟨U,R,c,hfr,hR,_,_,hi⟩ := lang_index A.φ Q J ho hj (fun K _ _ _ => (A.base K).1)
  have : NeZero d := ⟨by omega⟩
  have : Fact (1 < d) := ⟨by omega⟩
  have hn : R ≠ 0 := fun hz => zero_ne_one ((map_zero c).symm.trans (hz ▸ hi))
  obtain ⟨hm,hg⟩ := monicSpec A (by omega) R.xCoord
  exact ⟨_, irreducible_of_period hm hg (fiberRoot A R U hR hn) (lang_degree Q ho hd U hfr)⟩

end Geometry

variable {p : ℕ} [NeZero p] {B : BaseFieldsProg p}

private def coeffList {K : Type} [Field K] [DecidableEq K] (n m : List K) (z : K) :=
  let a := Dense.add n (Dense.scale (-z) m)
  Dense.scale (Dense.top a).2⁻¹ a

private lemma fiberLists (T : QuotProg B) :
    ∃ l : ∀ x, B.k x → List (B.k x), PF (roughWord p) l ∧
      ∀ x z, Synthetic.poly (l x z) = monicPoly (T.A x) z := by
  obtain ⟨n,hn,hn'⟩ := T.nP
  obtain ⟨m,hm,hm'⟩ := T.dP
  refine ⟨fun x => coeffList (n x) (m x),?_,?_⟩
  · intro I Y σ a z hz
    have K := B.pfield_k.pull a
    have h := K.denseAdd (hn.pull a) (K.denseScale (K.neg hz) (hm.pull a))
    exact K.denseScale (K.inv (K.denseTop h).snd) h
  · intro x z
    simp only [coeffList,Dense.scale_spec,Dense.top_spec,Dense.add_spec,hn',hm',map_neg,
      neg_mul,← sub_eq_add_neg,monicPoly,fiberPoly]
    exact mul_comm _ _

theorem ambient (FR : FieldsAndRootsPackage p) (T : QuotProg FR.base) :
    ∃ cs, Nonempty (AmbientFiberProg p FR.base cs) := by
  classical
  obtain ⟨l,hl,he⟩ := fiberLists T
  have hs x z := monicSpec (T.A x) (posD _) z
  let r x (z : FR.base.k x) := Irreducible (monicPoly (T.A x) z)
  have ht : PFOnList (roughWord p) FR.base.elems_k (fun x z => decide (r x z)) := by
    intro I Y σ a z _ hz
    refine (FR.base.rabin_k_P a (hl a hz)).congr fun i => Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_eq]
    apply (FR.base.rabin_k_spec _ _ (by rw [he]; exact (hs _ _).1)
      (by rw [he,(hs _ _).2]; exact posD _)).trans
    rw [he]
  have hex x : ∃ z ∈ FR.base.elems_k x, r x z := by
    obtain ⟨z,hz⟩ := goodFiber (T.A x) (by have := extensionDegree_ge_four x.val.n; omega) (T.ord x)
    exact ⟨z,FR.base.elems_k_complete _ _,hz⟩
  obtain ⟨z,hz,h⟩ := pick (r := r) FR.base.elems_k_P ht hex
  refine ⟨_,FR.buildAmbient _ (hl.apply hz) ?_ ?_ ?_⟩ <;> intro x <;> rw [he]
  · exact (hs _ _).1
  · exact (hs _ _).2
  · exact h x

private lemma mappedP {I : Type} {Y : I → Tree} {K L : I → Type}
    [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, Field (L i)] [∀ i, Pack (L i)]
    {E : ∀ i, CubicModel (K i)} {f : ∀ i, K i →+* L i}
    (he : P Y E) (hf : PF Y (fun i z => f i z)) :
    P Y (fun i => (E i).map (f i)) :=
  (hf.apply (coeffs he).fst).pair
    ((hf.apply (coeffs he).snd.fst).pair (hf.apply (coeffs he).snd.snd))

private lemma liftP {I : Type} {Y : I → Tree} {K L : I → Type}
    [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, Field (L i)] [∀ i, Pack (L i)]
    [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (L i)] [∀ i, Algebra (K i) (L i)]
    {E : ∀ i, CubicModel (K i)} {U : ∀ i, (E i).Point}
    (H : PField Y K) (hf : PF Y (fun i => algebraMap (K i) (L i))) (hu : P Y U) :
    P Y (fun i => up (E i).curve (L i) (U i)) := by
  refine ((code hu).isSome.bite
    ((hf.apply (coordX H hu)).pair (hf.apply (coordY H hu))).some (P.none Y _)).of_encode ?_
  intro i
  cases U i <;> rfl

section Transport
variable {I : Type} {Y : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  [∀ i, DecidableEq (K i)] {E V : ∀ i, CubicModel (K i)}
  {W D : ∀ i, WeierstrassCurve (K i)} {d : I → ℕ}

/-- Transfer the point algorithms across the equality of the two base changes. -/
private lemma transfer (H : PField Y K) (he : P Y E)
    (hw : ∀ i, W i = (E i).curve) (hv : ∀ i, D i = (V i).curve)
    (Q : ∀ i, (W i).toAffine.Point) (hq : P Y Q)
    (hd : P Y d) (hs : Small Y d) (hp : ∀ i, 0 < d i) (ho : ∀ i, addOrderOf (Q i) = d i)
    (φ : ∀ i, (W i).toAffine.Point →+ (D i).toAffine.Point)
    (hk : ∀ i U, φ i U = 0 ↔ ∃ j : ℕ, U = j • Q i)
    (hm : ∀ i, Sums (d i) (Q i) (φ i)) :
    PF Y (fun i U => φ i U) ∧ PF Y (fun i U => U + Q i) := by
  have ew : W = fun i => (E i).curve := funext hw
  have ev : D = fun i => (V i).curve := funext hv
  subst W D
  refine ⟨mapP (E := E) (V := V) (φ := φ) H he hq hd hs hp ho hk hm,?_⟩
  intro M Z σ a U hu
  exact addPt (H.pull a) (he.pull a) hu (hq.pull a)

end Transport

variable {cs : ∀ x, List (B.k x)} (F : AmbientFiberProg p B cs) (T : QuotProg B)

def matchesLang (x : RoughInput p) (R : (T.A x).V.Point) (a b : F.J x) : Prop :=
  ∃ h : ((T.E x).curve⁄(F.J x)).toAffine.Nonsingular a b,
    fr (T.E x).curve (F.J x) (.some a b h) =
      Point.some a b h + up (T.E x).curve (F.J x) (T.Q x) ∧
    extMap (T.A x).φ (F.J x) (.some a b h) = up (T.A x).V.curve (F.J x) R

private lemma matchP (H : Params p) {I : Type} {Y : I → Tree} {σ : I → RoughInput p}
    (u : BinaryPT.Sub (roughWord p) Y σ) {R : ∀ i, (T.A (σ i)).V.Point}
    {a b : ∀ i, F.J (σ i)} (hr : P Y R) (ha : P Y a) (hb : P Y b)
    (hn : ∀ i, ((T.E (σ i)).curve⁄(F.J (σ i))).toAffine.Nonsingular (a i) (b i)) :
    P Y (fun i => @decide (matchesLang F T (σ i) (R i) (a i) (b i)) (Classical.propDecidable _)) := by
  classical
  let f x := algebraMap (B.k x) (F.J x)
  let Q x := up (T.E x).curve (F.J x) (T.Q x)
  have he := mappedP (f := f) T.eP F.embed_kJ_P
  have hq : P (roughWord p) Q := liftP B.pfield_k F.embed_kJ_P T.qP
  have ho x : addOrderOf (Q x) = extensionDegree x.val.n :=
    (addOrderOf_injective _ up_inj _).trans (T.ord x)
  obtain ⟨hm,hadd⟩ := transfer
    (W := fun x => (T.E x).curve⁄(F.J x)) (D := fun x => (T.A x).V.curve⁄(F.J x))
    (V := fun x => (T.A x).V.map (f x))
    F.pfield_J he (fun x => curve_map _ _) (fun x => curve_map _ _)
    Q hq H.d H.ds (fun _ => posD _) ho (fun x => extMap (T.A x).φ (F.J x))
    (fun x => ((T.A x).base _).1) (fun x => ((T.A x).base _).2)
  let U i := Point.some (a i) (b i) (hn i)
  have hu : P Y U := (ha.pair hb).some
  have hfr : P Y (fun i => fr (T.E (σ i)).curve (F.J (σ i)) (U i)) := by
    refine ((F.qFrob_P u ha).pair (F.qFrob_P u hb)).some.of_encode ?_
    intro i
    simp only [U,fr,Point.map_some,_root_.FiniteField.frobeniusAlgHom_apply,
      F.qFrob_apply,B.card_k]
    rfl
  have ht := liftP (E := fun i => (T.A (σ i)).V) (B.pfield_k.pull u) (L := fun i => F.J (σ i)) (fun {_ _ _} v {_} h => F.embed_kJ_P (u.trans v) h) hr
  refine ((hfr.eq (hadd u hu)).band ((hm u hu).eq ht)).congr fun i => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨hn i,h⟩
  · rintro ⟨_,h⟩; exact h

private lemma sqrtSpec (x : RoughInput p) (a b : F.J x) :
    b ∈ F.rootsJ x [-((T.E x).map (algebraMap _ (F.J x))).polynomial.eval a,0,1] ↔
      ((T.E x).curve⁄(F.J x)).toAffine.Nonsingular a b := by
  let E := (T.E x).map (algebraMap (B.k x) (F.J x))
  have he : (T.E x).curve⁄(F.J x) = E.curve := curve_map _ _
  have : E.curve.IsElliptic := by rw [← he]; infer_instance
  have eq (v : F.J x) : Synthetic.poly [-v,0,1] = X^2 - C v := by
    simp [Synthetic.poly]; ring
  rw [he,eqn,F.rootsJ_spec _ _ (by rw [eq]; exact X_pow_sub_C_ne_zero (by decide) _),
    eq,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]


private def yRoots (x : RoughInput p) (a : F.J x) :=
  F.rootsJ x [-((T.E x).map (algebraMap _ (F.J x))).polynomial.eval a,0,1]

private def goodX (x : RoughInput p) (R : (T.A x).V.Point) (a : F.J x) :=
  ∃ b ∈ yRoots F T x a, matchesLang F T x R a b

private lemma goodXP (H : Params p) {I : Type} {Y : I → Tree} {σ : I → RoughInput p}
    (u : BinaryPT.Sub (roughWord p) Y σ) {R : ∀ i, (T.A (σ i)).V.Point}
    {a : ∀ i, F.J (σ i)} (hr : P Y R) (ha : P Y a) :
    P Y (fun i => @decide (goodX F T (σ i) (R i) (a i)) (Classical.propDecidable _)) := by
  classical
  have K := F.pfield_J.pull u
  have he := mappedP (f := fun x => algebraMap (B.k x) (F.J x)) T.eP F.embed_kJ_P
  have hy : P Y (fun i => yRoots F T (σ i) (a i)) :=
    F.rootsJ_P u ((K.neg (evalCubic K (he.pull u) ha)).cons (K.zero.cons K.one.singleton))
  apply P.congr (hy.any (p := fun i b => decide (matchesLang F T (σ i) (R i) (a i) b)) ?_)
  · intro i; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; simp only [List.any_eq_true,decide_eq_true_eq,goodX]
  intro M Z τ v b h hb
  exact matchP F T H (u.trans v) (hr.pull v) (ha.pull v) hb
    (fun j => (sqrtSpec F T _ _ _).mp (h j))

private lemma xLists :
    ∃ l : ∀ x, (T.A x).V.Point → List (F.J x), PF (roughWord p) l ∧
      ∀ x R a, a ∈ l x R ↔ aeval a (monicPoly (T.A x) R.xCoord) = 0 := by
  obtain ⟨g,hg,he⟩ := fiberLists T
  let f x := algebraMap (B.k x) (F.J x)
  refine ⟨fun x R => F.rootsJ x ((g x R.xCoord).map (f x)),?_,?_⟩
  · intro I Y σ u R hr
    apply F.rootsJ_P u
    apply (hg u (coordX (B.pfield_k.pull u) hr)).map
    intro M Z τ v a _ ha
    exact F.embed_kJ_P (u.trans v) ha
  · intro x R a
    have eq (s : List (B.k x)) : Synthetic.poly (s.map (f x)) = (Synthetic.poly s).map (f x) := by
      induction s with
      | nil => simp [Synthetic.poly]
      | cons z s ih => simp [Synthetic.poly,ih]
    rw [F.rootsJ_spec _ _ (by
      rw [eq,he]
      exact (Polynomial.map_ne_zero_iff (f x).injective).mpr (monicSpec _ (posD _) _).1.ne_zero),
      eq,he,eval_map_algebraMap]

/-- Search all rational targets and both coordinates of their lifts. This keeps
the generator fixed even when the ambient builder chooses a different root. -/
theorem langP (H : Params p) :
    ∃ (R : ∀ x, (T.A x).V.Point) (a : ∀ x, F.J x),
      P (roughWord p) R ∧ P (roughWord p) a ∧
      ∀ x, ∃ b, matchesLang F T x (R x) (a x) b := by
  classical
  obtain ⟨m,hm,hc⟩ := points B.pfield_k B.elems_k_P B.elems_k_complete T.vP (fun x => (T.A x).ell)
  obtain ⟨l,hl,he⟩ := xLists F T
  let r x (R : (T.A x).V.Point) := ∃ a ∈ l x R, goodX F T x R a
  have ht : PFOnList (roughWord p) m (fun x R => decide (r x R)) := by
    intro I Y σ u R _ hr
    refine ((hl u hr).any (p := fun i a => decide (goodX F T (σ i) (R i) a)) ?_).congr ?_
    · intro M Z τ v a _ ha
      exact goodXP F T H (u.trans v) (hr.pull v) ha
    intro i; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true,r,decide_eq_true_eq]
  have hex x : ∃ R ∈ m x, r x R := by
    obtain ⟨U,R,c,hfr,hR,_,_,hi⟩ := lang_index (T.A x).φ (T.Q x) (F.J x)
      (T.ord x) (F.finrank_J x) (fun K _ _ _ => ((T.A x).base K).1)
    have : Fact (1 < extensionDegree x.val.n) := ⟨by have := extensionDegree_ge_four x.val.n; omega⟩
    have hn : R ≠ 0 := fun hz => zero_ne_one ((map_zero c).symm.trans (hz ▸ hi))
    have hx := (he x R _).mpr (fiberRoot (T.A x) R U hR hn)
    cases U with
    | zero =>
      rw [← Point.zero_def,map_zero] at hR
      exact (hn (up_inj (hR.symm.trans (map_zero _).symm))).elim
    | some a b h =>
      exact ⟨R,hc _ _,a,hx,b,(sqrtSpec F T _ _ _).mpr h,h,hfr,hR⟩
  obtain ⟨R,hr,h⟩ := pick (r := r) hm ht hex
  obtain ⟨a,ha,h'⟩ := pick (r := fun x => goodX F T x (R x)) (hl.apply hr)
    (by intro I Y σ u a _ ha; exact goodXP F T H u (hr.pull u) ha) h
  exact ⟨R,a,hr,ha,fun x => by obtain ⟨b,_,hb⟩ := h' x; exact ⟨b,hb⟩⟩



lemma cosetProg (H : Params p) (R : ∀ x, (T.A x).V.Point) (hR : P (roughWord p) R)
    (c : ∀ x, (T.A x).V.Point →+ ZMod (extensionDegree x.val.n))
    (hk : ∀ x U, c x U = 0 ↔ U ∈ (proj (T.A x).φ).range) (hi : ∀ x, c x (R x) = 1) :
    PF (roughWord p) (fun x U => (c x U).val) := by
  classical
  obtain ⟨m,hm,hc⟩ := points B.pfield_k B.elems_k_P B.elems_k_complete T.eP T.ell
  have hl : P (roughWord p) (fun x => (m x).map (proj (T.A x).φ)) := by
    apply hm.map
    intro I Y σ u A _ ha
    exact T.fP u ha
  intro I Y σ u U hu
  let r i (j : Fin (extensionDegree (σ i).val.n)) := (c (σ i) (U i)).val = j.val
  have ht : PFOnList Y (fun i => List.finRange (extensionDegree (σ i).val.n))
      (fun i j => decide (r i j)) := by
    intro M Z τ v j _ hj
    have K := B.pfield_k.pull (u.trans v)
    have he := T.vP.pull (u.trans v)
    have ha := mulPt K he hj.finVal (hR.pull (u.trans v))
    refine ((subPt K he (hu.pull v) ha).mem (hl.pull (u.trans v))).congr
      fun i => Bool.eq_iff_iff.mpr ?_
    let x := σ (τ i)
    have : NeZero (extensionDegree x.val.n) := ⟨(posD _).ne'⟩
    rw [decide_eq_true_eq,decide_eq_true_eq,List.mem_map]
    simp only [hc,true_and]
    change _ ∈ (proj (T.A x).φ).range ↔ _
    rw [← hk,map_sub,map_nsmul,hi,nsmul_eq_mul,mul_one,sub_eq_zero]
    exact ⟨fun h => by unfold r; rw [h,ZMod.val_natCast,Nat.mod_eq_of_lt (j i).isLt],
      fun h => by unfold r at h; rw [← h,ZMod.natCast_zmod_val]⟩
  have hex i : ∃ j ∈ List.finRange (extensionDegree (σ i).val.n), r i j := by
    have : NeZero (extensionDegree (σ i).val.n) := ⟨(posD _).ne'⟩
    exact ⟨⟨_,(c (σ i) (U i)).val_lt⟩,List.mem_finRange _,rfl⟩
  obtain ⟨j,hj,h⟩ := pick (r := r) ((H.d.finRange H.ds).pull u) ht hex
  exact hj.finVal.congr fun i => (h i).symm

end FixedDLP.Prove2Me.M08c2
