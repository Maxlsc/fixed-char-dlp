import Solutions.M05ab_Geometric
import Solutions.M05_TrueSolution
import Solutions.M05b_Bridge

noncomputable section
namespace FixedDLP.Prove2Me.M05b
open FixedPrimeDLP WeierstrassCurve WeierstrassCurve.Affine
open BinaryCircle.Weight.Divisors BinaryCircle.Weight.Divisors.Weierstrass BinaryCircle.Plane.Local
open FreeAbelianGroup
open Point (xCoord yCoord)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
  {W V : Affine L} [W.IsElliptic] [V.IsElliptic]
  {E D : CubicModel L} [E.curve.IsElliptic] [D.curve.IsElliptic]

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
    {G : CurvePackage I}

open Polynomial
local notation "q" => auxiliaryQ p n
local notation "d" => extensionDegree n
local notation "Z" => ZMod (roughPart p n)
variable [Algebra G.fiber.k L]
variable [(CubicModel.curve (G.core.E.map (algebraMap G.fiber.k L))).IsElliptic] [(CubicModel.curve (G.core.E1.map (algebraMap G.fiber.k L))).IsElliptic]
    {π : CubicModel.Point (G.core.E.map (algebraMap G.fiber.k L)) →+ CubicModel.Point (G.core.E.map (algebraMap G.fiber.k L))} {τ : CubicModel.Point (G.core.E1.map (algebraMap G.fiber.k L)) →+ CubicModel.Point (G.core.E1.map (algebraMap G.fiber.k L))}
    {σ : L ≃+* L}


variable (F : Frobenius (G.core.E.map (algebraMap G.fiber.k L)) π σ (auxiliaryQ p n)) (F' : Frobenius (G.core.E1.map (algebraMap G.fiber.k L)) τ σ (auxiliaryQ p n))
    {ρ : ((G.core.E1.map (algebraMap G.fiber.k L))).curve.toAffine.FunctionField →+* ((G.core.E.map (algebraMap G.fiber.k L))).curve.toAffine.FunctionField}
    (H : PullLaw (G.core.quotientExt L).map ρ) (hX : ρ (fieldX ((G.core.E1.map (algebraMap G.fiber.k L))).curve) = ratX (G.core.quotientExt L))
    {χ : G.fiber.Jˣ →* Multiplicative (ZMod (roughPart p n))}
    (w : Weights π τ σ F' χ)

structure Quad (R : QuarticCirclePresentation G) (L : Type) [Field L] [DecidableEq L]
    [Algebra G.fiber.k L] (τ : ((G.core.E1.map (algebraMap G.fiber.k L))).Point →+ ((G.core.E1.map (algebraMap G.fiber.k L))).Point) (σ : L ≃+* L) where
  i : R.k2 →+* L
  base : ∀ a, i (algebraMap G.fiber.k R.k2 a) = (algebraMap G.fiber.k L) a
  square : ∀ a, σ (σ (i a)) = i a
  m : Gamma R →+ ((G.core.E1.map (algebraMap G.fiber.k L))).Point
  X : ∀ U, pointX (m U) = (pointX U).map i
  inj : Function.Injective m
  rat : ∀ U, m (R.rational U) = (G.core.inclusion1Ext L) U
  comm : ∀ U, τ (m U) = m (-R.sigma U)
  onto : ∀ U, τ (τ U) = U → ∃ v, m v = U
  chord : ∀ A U, chordPencil (G.core.E1.map (algebraMap G.fiber.k L)) (m A) (m U) =
    (chordPencil (G.core.E1.map (algebraMap G.fiber.k R.k2)) A U).map i

include F' in
lemma quad_exists (R : QuarticCirclePresentation G) : Nonempty (Quad R L τ σ) := by
  let j : R.k2 →ₐ[G.fiber.k] L := IsAlgClosed.lift
  let i := j.toRingHom
  have hi : ∀ a, i (algebraMap G.fiber.k R.k2 a) = (algebraMap G.fiber.k L) a := j.commutes
  have he : (G.core.E1.map (algebraMap G.fiber.k R.k2)).map i = (G.core.E1.map (algebraMap G.fiber.k L)) := by
    simp [CubicModel.map,hi]
  obtain ⟨m,mi,mx,my,_⟩ := base _ _ _ he
  refine ⟨⟨i,hi,?_,m,mx,mi,?_,?_,?_,chord_map i m mx my he⟩⟩
  · intro a
    rw [F'.power,F'.power,← pow_mul,← sq,← R.cardinality,← map_pow,FiniteField.pow_card]
  · intro U
    apply extPoint
    · rw [mx,R.rational_x,G.core.inclusion1Ext_x,Option.map_map]
      exact congrArg (fun f => (pointX U).map f) (funext hi)
    · rw [my,R.rational_y,G.core.inclusion1Ext_y,Option.map_map]
      exact congrArg (fun f => (pointY U).map f) (funext hi)
  · intro U
    apply extPoint
    · rw [F'.X,mx,mx,xneg,R.sigma_x]
      cases pointX U <;> simp [F'.power]
    · rw [F'.Y,my,my,yneg,R.sigma_y]
      cases pointY U <;> simp [F'.power]
  · intro U h
    exact (frob_range he mx my F' R.cardinality U).mpr h

variable {R : QuarticCirclePresentation G} (B : Quad R L τ σ)

include F in
lemma anti_point (P : ParameterFacts p n) (z : RawSamples G) :
    ∃ T : ((G.core.E.map (algebraMap G.fiber.k L))).Point, T ≠ 0 ∧ xCoord T = (algebraMap G.fiber.k L) z.val ∧ π T = -T ∧ T ≠ -T := by
  have hq : 1 < q := G.fiber.card_k ▸ Fintype.one_lt_card
  have hp0 : Odd p := P.prime.odd_of_ne_two (by have := P.odd_characteristic; omega)
  have hp : Odd q := by
    unfold auxiliaryQ auxiliaryS
    change Odd ((p ^ auxiliaryExponent p n)^2)
    obtain ⟨r,hr⟩ := hp0.pow
    refine ⟨2*r*(r+1),?_⟩
    rw [hr]
    ring
  have hz := (Finset.mem_filter.mp ((G.rawSamples_description z.val).mp z.property).1).2
  have hn : G.core.E.polynomial.eval z.val ≠ 0 := by
    intro he
    rw [he,zero_pow (by obtain ⟨r,hr⟩ := hp; omega : (q-1)/2 ≠ 0)] at hz
    exact neg_ne_zero.mpr one_ne_zero hz.symm
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((algebraMap G.fiber.k L) (G.core.E.polynomial.eval z.val)) (by decide : 0 < 2)
  have hy' : y ≠ 0 := fun h => (map_ne_zero_iff (algebraMap G.fiber.k L) (algebraMap G.fiber.k L).injective).mpr hn
    (by rw [← hy,h]; simp)
  have hyq : y ^ q = -y := by
    obtain ⟨r,hr⟩ := hp
    have he : (q-1)/2 = r := by omega
    rw [hr,pow_succ,pow_mul,hy]
    have hz' : (G.core.E.polynomial.eval z.val) ^ r = -1 := by
      have ht : (q-1)/2 = r := he
      simpa [ht] using hz
    rw [← map_pow,hz',map_neg,map_one,neg_one_mul]
  have hs : ((G.core.E.map (algebraMap G.fiber.k L))).curve.toAffine.Nonsingular ((algebraMap G.fiber.k L) z.val) y := by
    rw [← equation_iff_nonsingular,equation_iff]
    simpa [CubicModel.curve,CubicModel.map,CubicModel.polynomial] using hy
  let T := Point.some _ _ hs
  have ht := Point.some_ne_zero hs
  have hx : xCoord T = (algebraMap G.fiber.k L) z.val := rfl
  have h2 : (2 : L) ≠ 0 := by
    simpa [map_ofNat] using (map_ne_zero_iff (algebraMap G.fiber.k L) (algebraMap G.fiber.k L).injective).mpr (two_ne (k := G.fiber.k) P.odd_characteristic)
  refine ⟨T,ht,hx,Point.eq_of_coords ((map_ne_zero_iff π F.inj).mpr ht)
    (neg_ne_zero.mpr ht) ?_ ?_,?_⟩
  · rw [F.px,Point.xCoord_neg,hx,← map_pow,← G.fiber.card_k,FiniteField.pow_card]
  · rw [F.py,neg_y]; exact hyq
  · intro h
    have hh := congrArg yCoord h
    rw [neg_y] at hh
    exact mul_ne_zero h2 hy' ((two_mul _).trans (add_eq_zero_iff_eq_neg.mpr hh))

include H hX F B in
lemma sample_point (P : ParameterFacts p n) (z : RawSamples G) :
    ∃ T : ((G.core.E.map (algebraMap G.fiber.k L))).Point, T ≠ 0 ∧ xCoord T = (algebraMap G.fiber.k L) z.val ∧ π T = -T ∧
      (G.core.quotientExt L).map T = B.m (R.twisted (G.core.twist_map (R.sampleLift z))) := by
  obtain ⟨T,ht,hz,ha,hn⟩ := anti_point F P z
  have hv : (G.core.quotientExt L).map T ≠ 0 := by
    intro h
    obtain ⟨a,h'⟩ := (G.core.quotientExt_kernel L T).mp h
    apply hn
    rw [← ha,h',map_nsmul,fixed₀ F]
  have hd := rat_away (G.core.quotientExt L) H hX (dpos n) hv
  have he := (rat_value (G.core.quotientExt L) ht hd).2
  rw [hz,G.core.quotientExt_denominator,eval_map_apply] at hd
  have hw := G.core.twist_map_coordinates _ _ (R.sampleLift_x z)
    ((map_ne_zero_iff _ (algebraMap G.fiber.k L).injective).mp hd)
  let A := G.core.twist_map (R.sampleLift z)
  have hx : pointX (R.twisted A) = some (algebraMap G.fiber.k R.k2
      (G.core.quotient.numerator.eval z.val / G.core.quotient.denominator.eval z.val)) := by
    rw [R.twisted_x]
    change (pointX A).map _ = _
    change (pointX A).map _ = _ at hw
    rw [← Function.comp_def (algebraMap G.fiber.k R.k2) (fun x => x / G.core.eta),
      ← Option.map_map,hw]; rfl
  have hxx := mapX_some (show pointX (B.m (R.twisted A)) = some (xCoord ((G.core.quotientExt L).map T)) by
    rw [B.X,hx,Option.map_some,B.base,map_div₀,he,hz,G.core.quotientExt_numerator,
      G.core.quotientExt_denominator,eval_map_apply,eval_map_apply])
  rcases Point.eq_or_eq_neg_of_xCoord_eq hv hxx.1 hxx.2.symm with h|h
  · exact ⟨T,ht,hz,ha,h⟩
  · exact ⟨-T,neg_ne_zero.mpr ht,by rw [Point.xCoord_neg,hz],
      by rw [map_neg,ha],by rw [map_neg,h,neg_neg]⟩




theorem algebraic_quotient_setup_aux (P : ParameterFacts p n) (G : CurvePackage I)
    {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Algebra G.fiber.k L] [Algebra G.fiber.J L] [IsScalarTower G.fiber.k G.fiber.J L]
    [(G.core.E.map (algebraMap G.fiber.k L)).curve.toAffine.IsElliptic]
    [(G.core.E1.map (algebraMap G.fiber.k L)).curve.toAffine.IsElliptic] :
    ∃ (σ : L ≃+* L)
      (π : (G.core.E.map (algebraMap G.fiber.k L)).Point →+
        (G.core.E.map (algebraMap G.fiber.k L)).Point)
      (τ : (G.core.E1.map (algebraMap G.fiber.k L)).Point →+
        (G.core.E1.map (algebraMap G.fiber.k L)).Point)
      (ρ : (G.core.E1.map (algebraMap G.fiber.k L)).curve.toAffine.FunctionField →+*
        (G.core.E.map (algebraMap G.fiber.k L)).curve.toAffine.FunctionField),
      Frobenius (G.core.E.map (algebraMap G.fiber.k L)) π σ (auxiliaryQ p n) ∧
      Frobenius (G.core.E1.map (algebraMap G.fiber.k L)) τ σ (auxiliaryQ p n) ∧
      PullLaw (G.core.quotientExt L).map ρ ∧
      ρ (fieldX (G.core.E1.map (algebraMap G.fiber.k L)).curve) = ratX (G.core.quotientExt L) ∧
      Unram (G.core.quotientExt L).map ρ ∧ Function.Surjective (G.core.quotientExt L).map := by
  have hq : Fintype.card G.fiber.k = auxiliaryQ p n := G.fiber.card_k
  obtain ⟨σ,hpow,hbase⟩ := frob_exists (L := L) hq
  letI : CharP L p := CharP.of_ringHom_of_ne_zero
    (algebraMap G.fiber.k L) p P.prime.ne_zero
  have h2 : (2 : L) ≠ 0 := two_ne (k := L) P.odd_characteristic
  let C₀ := G.core.E.map (algebraMap G.fiber.k L)
  let C₁ := G.core.E1.map (algebraMap G.fiber.k L)
  obtain ⟨π,F⟩ := frob_model G.core.E hpow hbase
  obtain ⟨τ,F'⟩ := frob_model G.core.E1 hpow hbase
  let M := G.core.quotientExt L
  let j₀ := G.core.inclusionExt L
  have hQ : addOrderOf (j₀ G.core.Q) = extensionDegree n :=
    (addOrderOf_injective _ (ext_inj (k := G.fiber.k) (C := G.core.E)
      (i := algebraMap G.fiber.k L) (m := G.core.inclusionExt L)
      (G.core.inclusionExt_x L) (G.core.inclusionExt_y L)) _).trans G.core.Q_order
  obtain ⟨ρ,H,hX,ho,hon⟩ := quotient_orders M (dpos n) h2 (j₀ G.core.Q)
    hQ (G.core.quotientExt_kernel L)
  exact ⟨σ,π,τ,ρ,F,F',H,hX,ho,hon⟩

/-- The sample is twice a twisted point, which suffices for the trivial character. -/
private lemma trivial_sections (AP : AlgebraicQuarticPresentation G)
    (χ : G.fiber.Jˣ →* Multiplicative Z) (hL : roughPart p n = 1) :
    Nonempty (SectionWeights AP.bp.pres χ) := by
  let R := AP.bp.pres
  let : Subsingleton Z := by rw [hL]; infer_instance
  refine ⟨{ D := PUnit, W := 0, pt := fun _ => 0, center := AP.center,
            trace := AP.center_trace, frob := fun _ => rfl,
            translate := fun _ _ _ => Subsingleton.elim _ _,
            fiber := fun _ => 0, fiber_at := fun _ => (zero_add _).symm,
            shiftedPole := 0, pole_weight := Subsingleton.elim _ _,
            norm := fun _ _ _ => 1, graph := fun _ _ _ => Subsingleton.elim _ _,
            plane := fun _ _ _ => Subsingleton.elim _ _, vertical := ?_ }⟩
  intro z
  obtain ⟨a,ha⟩ := (R.sampleLift_image z).1
  refine ⟨R.twisted (-a), ?_, ?_, Subsingleton.elim _ _⟩
  · rw [R.twisted_fixed, ← map_add, ← ha, two_nsmul, ← neg_add, map_neg]
  · rw [R.index_agrees _ 0 (by rw [R.twisted_fixed,sub_self,map_zero]),map_zero]

include F F' H hX B w in
/-- A Lang preimage of an anti-fixed point is quadratic. Its trace descends
to the source curve, so its image under the quotient has index zero. -/
private lemma sample_weight (P : ParameterFacts p n)
    (jon : Function.Surjective (π - AddMonoidHom.id (G.core.E.map (algebraMap G.fiber.k L)).Point))
    (z : RawSamples G) :
    ∃ v : Gamma R, v + R.sigma v = -R.twisted (G.core.twist_map (R.sampleLift z)) ∧
      R.index v = 0 ∧
      2 * (w.W (of (B.m v)) - w.W (of (B.m 0))) = (χ (alphaUnit G z)).toAdd := by
  obtain ⟨T,ht,hz,ha,he⟩ := sample_point F H hX B P z
  obtain ⟨x,hx⟩ := jon T
  change π x - x = T at hx
  have hx' : π (π x) = x := by
    have e := congrArg π hx
    rw [map_sub,ha,← hx,neg_sub] at e
    exact sub_left_inj.mp e
  have hc := quotient_comm F F' H hX P
  obtain ⟨v,hv⟩ := B.onto ((G.core.quotientExt L).map x) (by rw [← hc,← hc,hx'])
  have hs : B.m (R.sigma v) = -(G.core.quotientExt L).map (π x) := by
    rw [hc,← hv,B.comm,map_neg,neg_neg]
  refine ⟨v,?_,?_,?_⟩
  · apply B.inj
    rw [map_add,hv,hs,map_neg,← he,← hx,map_sub,neg_sub,sub_eq_add_neg]
  · have hr : x + π x ∈ (G.core.inclusionExt L).range :=
      (frob_range rfl (G.core.inclusionExt_x L) (G.core.inclusionExt_y L) F
        (n := 1) (by rw [pow_one,G.fiber.card_k]) _).mpr
          (by rw [Function.iterate_one,map_add,hx',add_comm])
    obtain ⟨y,hy⟩ := hr
    refine (R.index_agrees v (G.core.quotient.map y) ?_).trans
      ((G.core.coset_kernel _).mpr ⟨y,rfl⟩)
    apply B.inj
    rw [map_sub,hv,hs,sub_neg_eq_add,← map_add,← hy,G.core.quotientExt_commutes,B.rat]
  · rw [map_zero]
    exact w.vertical z T _ ht ha hz (by rw [hv,w.left,hx])

include F w B in
/-- For a rational translate of coset index j, the circle index is 2j.
Thus the character factor cancels the power of q in the shift law. -/
private lemma translate_weight (P : ParameterFacts p n) (t v : Gamma R)
    (hv : v + R.sigma v = 0) :
    w.W (of (B.m (t + v))) = characterFactor R v * w.W (of (B.m t)) := by
  let : NeZero d := ⟨(dpos n).ne'⟩
  have hs : R.sigma v = -v := eq_neg_of_add_eq_zero_left ((add_comm ..).trans hv)
  obtain ⟨y,hy⟩ := (R.anti_fixed_image v).mp hs
  let j := (G.core.coset_index y).val
  have hj : (j : ZMod d) = G.core.coset_index y := ZMod.natCast_zmod_val _
  have hk : G.core.coset_index (y - j • G.core.Rstar) = 0 := by
    rw [map_sub,map_nsmul,G.core.Rstar_index,nsmul_one,hj,sub_self]
  obtain ⟨x,hx⟩ := (G.core.coset_kernel _).mp hk
  have hν : w.ν (B.m v) = j • G.core.inclusionExt L G.core.Q := by
    have he := w.left (G.core.inclusionExt L x)
    rw [G.core.quotientExt_commutes,hx,map_sub,map_nsmul,map_sub,map_nsmul,
      w.mark,fixed₀ F,sub_self] at he
    rw [← hy,B.rat]
    exact sub_eq_zero.mp he
  have hi : R.index v = (2 * j : ℕ) := by
    rw [R.index_agrees v (y+y) (by rw [map_add,hy,hs,sub_neg_eq_add]),map_add,
      Nat.cast_mul,Nat.cast_two,hj,two_mul]
  have hp : (auxiliaryS p n : Z) ^ (R.index v).val = (q : Z) ^ j := by
    rw [auxiliaryQ,Nat.cast_pow,← pow_mul]
    apply pow_eq_pow_of_modEq _ (s_period P)
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,hi]
  have hc := char_cancel P R v
  rw [hp] at hc
  rw [map_add,← w.shift (B.m t) (B.m v) j hν,mul_left_comm,hc,mul_one]

include w in
private lemma pole_weight (A : (G.core.E1.map (algebraMap G.fiber.k L)).Point) :
    w.W (shifted (G.core.inclusion1Ext L G.core.Rstar) (poles A)) =
      (q : Z) * w.W (poles A) := by
  let S := G.core.inclusion1Ext L G.core.Rstar
  have h (x) : w.W (of (x - S)) = (q : Z) * w.W (of x) := by
    have e := w.shift (x - S) S 1 (by rw [one_smul]; exact w.mark)
    rw [sub_add_cancel,pow_one,mul_comm] at e
    exact e.symm
  rw [poles,map_add,shifted_point,shifted_point,map_add,map_add,h,h,mul_add]

private lemma four_twist_ne (R : QuarticCirclePresentation G) (r : T0Nonzero G) :
    4 • R.twisted r.val ≠ 0 := by
  let a : twoImage (T1 G) := ⟨r.val,r.property.1⟩
  rw [← map_nsmul,map_ne_zero_iff _ R.twisted_injective]
  intro h
  have hd : addOrderOf a ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (Subtype.ext h)
  have hc : Nat.Coprime 4 (Nat.card (twoImage (T1 G))) :=
    (Nat.coprime_two_left.mpr G.core.T0_odd).pow_left 2
  have he := (hc.coprime_dvd_left hd).eq_one_of_dvd (addOrderOf_dvd_natCard a)
  exact r.property.2 (congrArg Subtype.val (show a = 0 by
    simpa [he] using addOrderOf_nsmul_eq_zero a))

private lemma off_section (P : ParameterFacts p n) (R : QuarticCirclePresentation G)
    (s : Multiset (Gamma R)) (hs : s.card = 4) : ∃ t, t ∉ s := by
  classical
  by_contra! hall
  have he : s.toFinset = Finset.univ := by ext x; simp [hall]
  have hle := s.toFinset_card_le
  rw [he,Finset.card_univ,← Nat.card_eq_fintype_card,hs] at hle
  have hi := Nat.card_le_card_of_injective R.rational R.rational_injective
  rw [G.core.quotient_count] at hi
  have hm : G.core.m ≤ 4 := hi.trans hle
  have := G.core.count_lower
  have := bounds P
  have := extensionDegree_ge_four n
  omega

private lemma divisor_pair (R : QuarticCirclePresentation G) (D : Option G.fiber.k) :
    ∃ a b : Gamma R, R.divisors D = {a,b} ∧ a ≠ b ∧ a+b = R.twisted G.core.b := by
  obtain ⟨a,b,h⟩ := Multiset.card_eq_two.mp (R.divisor_degree D)
  exact ⟨a,b,h,by simpa [h] using R.divisor_distinct D,
    by simpa [h] using R.divisor_sum D⟩

include B in
private lemma quad_small (t : Gamma R) : of (B.m t) ∈ small τ := by
  apply small_point
  simp only [B.comm,map_neg,neg_neg]
  rw [R.involution,R.involution]

include B w in
/-- The two translates of the degree-two divisors give all four zeros,
including multiplicity when a point belongs to both translates. -/
private lemma compare_section (P : ParameterFacts p n) (c A : Gamma R)
    (hf : τ (B.m A) = B.m A)
    (ha : A = R.twisted G.core.b + R.rational G.core.Rstar - c - c)
    (hp : ∀ t, R.plus t = chordPencil (G.core.E1.map (algebraMap G.fiber.k R.k2)) A (t-c))
    (r : T0Nonzero G) (D₁ D₂ : Option G.fiber.k) :
    let S := G.core.inclusion1Ext L G.core.Rstar
    let U := fun t => B.m (t-c)
    let V := B.m A
    2 * w.W ((∑ x, (R.planes r D₁ D₂).rootWeight q x • fibre V (x.map B.i)) -
      (q+1) • poles V) =
    2 * w.W ((((R.divisors D₁).map (fun t => t - R.twisted r.val)).map
          (fun t => of (U t))).sum +
      (((R.divisors D₂).map (fun t => t + R.twisted r.val)).map
          (fun t => of (U t))).sum - poles V - shifted S (poles V)) := by
  intro S U V
  let M := R.planes r D₁ D₂
  let Y := R.twisted r.val
  let s := (R.divisors D₁).map (fun t => t-Y) + (R.divisors D₂).map (fun t => t+Y)
  let C := G.core.E1.map (algebraMap G.fiber.k L)
  have hplus (t) : chordPencil C V (U t) = (R.plus t).map B.i := by
    rw [hp,← B.chord]
  have hit (t) : formAt M q B.i (chordPencil C V (U t))
      (chordPencil C V (U t + S)) = 0 ↔ t ∈ s := by
    have hadd : U t + S = U (t + R.rational G.core.Rstar) := by
      dsimp only [S,U]
      rw [← B.rat,← map_add,sub_add_eq_add_sub]
    rw [hadd,hplus,hplus,← R.minus_translation,formAt_map]
    exact R.plane_section r D₁ D₂ t
  let g := form M q ((coefficient C.curve).comp B.i) (pencil V) (tr S (pencil V))
  have hg : g ≠ 0 := by
    obtain ⟨t,ht⟩ := off_section P R s (by simp [s,R.divisor_degree])
    exact fun h => ht ((hit t).mp ((form_order M q B.i V S (U t)).1 h))
  let u := Units.mk0 g hg
  let Z₀ := divisor u + (poles V + shifted S (poles V))
  have pos (t) (ht : t ∈ s) : 0 < coeff (U t) Z₀ :=
    ((form_order M q B.i V S (U t)).2 u rfl).2.mpr ((hit t).mpr ht)
  obtain ⟨a,b,hab,hn₁,hs₁⟩ := divisor_pair R D₁
  obtain ⟨e,f,hef,hn₂,hs₂⟩ := divisor_pair R D₂
  have heq : s = {a-Y,b-Y} + {e+Y,f+Y} := by
    simp only [s,hab,hef,Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton]
  have ht : U (a-Y) + U (b-Y) ≠ U (e+Y) + U (f+Y) := by
    intro h
    simp only [U,← map_add,B.inj.eq_iff] at h
    apply four_twist_ne R r
    change 4 • Y = 0
    calc
      _ = ((e+Y-c)+(f+Y-c)) - ((a-Y-c)+(b-Y-c)) + (a+b) - (e+f) := by abel
      _ = 0 := by rw [h,hs₁,hs₂]; abel
  have hdiv : Z₀ = of (U (a-Y)) + of (U (b-Y)) + (of (U (e+Y)) + of (U (f+Y))) := by
    refine four_points _ _ _ _ (fun h => hn₁ (sub_left_inj.mp (sub_left_inj.mp (B.inj h))))
      (fun h => hn₂ (add_right_cancel (sub_left_inj.mp (B.inj h)))) ht
      (fun x => ((form_order M q B.i V S x).2 u rfl).1) ?_ ?_
      (pos _ (by simp [heq])) (pos _ (by simp [heq]))
      (pos _ (by simp [heq])) (pos _ (by simp [heq]))
    · dsimp only [Z₀]
      rw [map_add,(rep_divisor u).2]
      simp [poles,shifted_point,deg₁]
    · have hc := (principal_target _).mp ⟨u,(rep_divisor u).1⟩
      dsimp only [Z₀]
      rw [map_add,hc,zero_add]
      simp only [poles,map_add,shifted_point,cls₁,lift_apply_of,id_eq]
      dsimp only [S,U,V]
      rw [← B.rat,ha]
      simp only [map_sub,map_add]
      have hx := congrArg B.m hs₁
      have hy := congrArg B.m hs₂
      rw [map_add] at hx hy
      rw [← hx] at hy
      rw [← hx]
      rw [show B.m f = B.m a + B.m b - B.m e by rw [← hy]; abel]
      abel
  have hu : divisor u = of (U (a-Y)) + of (U (b-Y)) + (of (U (e+Y)) + of (U (f+Y))) -
      poles V - shifted S (poles V) := by rw [← hdiv]; dsimp only [Z₀]; abel
  have hsmall : divisor u ∈ small τ := by
    rw [hu]
    dsimp only [poles,S,V,U]
    rw [map_add,shifted_point,shifted_point,← B.rat,← map_zero B.m,← map_sub,← map_sub]
    repeat' first | apply (small τ).sub_mem | apply (small τ).add_mem | exact quad_small B _
  have h := compare_forms F' hf (fixed₁ F' G.core.Rstar) B.i B.square M w.W w.conj w.equal
    (R.plane_nonzero r D₁ D₂) (R.plane_splits r D₁ D₂) u rfl hsmall
  rw [hu] at h
  rw [hab,hef]
  simpa only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,
    Multiset.sum_cons,Multiset.sum_singleton] using h

include F F' H hX w in
private lemma build_sections (P : ParameterFacts p n) (AP : AlgebraicQuarticPresentation G)
    (B : Quad AP.bp.pres L τ σ) (hs : Function.Surjective χ)
    (jon : Function.Surjective (π - AddMonoidHom.id (G.core.E.map (algebraMap G.fiber.k L)).Point)) :
    Nonempty (SectionWeights AP.bp.pres χ) := by
  let R := AP.bp.pres
  let A := R.rational (G.core.Rstar - AP.cb)
  let V := B.m A
  have hf : τ (B.m A) = B.m A := by
    dsimp only [A]
    rw [B.rat,fixed₁ F']
  have ha : A = R.twisted G.core.b + R.rational G.core.Rstar - AP.center - AP.center := by
    dsimp only [A,R]
    rw [map_sub,← AP.cb_diff,← AP.center_trace]
    abel
  let row (r : T0Nonzero G) (D E : Option G.fiber.k) :=
    2 * w.W ((∑ x, (R.planes r D E).rootWeight q x • fibre V (x.map B.i)) -
      (q+1) • poles V)
  -- The interface only uses the character of the norm. Choose one preimage
  -- of the common graph and plane weight for each row.
  let N := fun r D E => Function.surjInv hs (Multiplicative.ofAdd (row r D E))
  have hN (r D E) : row r D E = (χ (N r D E)).toAdd :=
    congrArg Multiplicative.toAdd (Function.surjInv_eq hs (Multiplicative.ofAdd (row r D E))).symm
  refine ⟨{
    D := FreeAbelianGroup (G.core.E1.map (algebraMap G.fiber.k L)).Point
    W := w.W
    pt := fun t => of (B.m t)
    center := AP.center
    trace := AP.center_trace
    frob := fun t => by rw [← B.comm,w.frob]
    translate := translate_weight F F' w B P
    fiber := fun x => fibre V (x.map B.i)
    fiber_at := ?_
    shiftedPole := shifted (G.core.inclusion1Ext L G.core.Rstar) (poles V)
    pole_weight := pole_weight F' w V
    norm := N
    graph := hN
    plane := fun r D E => (compare_section F' w B P AP.center A hf ha AP.plus_eq r D E).symm.trans
      (hN r D E)
    vertical := sample_weight F F' H hX w B P jon }⟩
  intro t
  dsimp only [V,A,R]
  rw [AP.plus_eq,← B.chord,fibre_at,← map_sub]
  congr 3
  dsimp only [A,R] at ha
  rw [ha]
  abel

private lemma algebraic_sections (P : ParameterFacts p n) (AP : AlgebraicQuarticPresentation G)
    (χ : G.fiber.Jˣ →* Multiplicative Z) (hs : Function.Surjective χ)
    (hL : 1 < roughPart p n) :
    Nonempty (SectionWeights AP.bp.pres χ) := by
  classical
  let L := AlgebraicClosure G.fiber.J
  let : Fact p.Prime := ⟨P.prime⟩
  let : CharP L p := CharP.of_ringHom_of_ne_zero
    (algebraMap G.fiber.k L) p P.prime.ne_zero
  have h2 : (2 : L) ≠ 0 := two_ne (k := L) P.odd_characteristic
  let : (G.core.E.map (algebraMap G.fiber.k L)).curve.IsElliptic :=
    mapped_elliptic G.core.E G.core.E_separable _ h2
  let : (G.core.E1.map (algebraMap G.fiber.k L)).curve.IsElliptic :=
    mapped_elliptic G.core.E1 G.core.E1_separable _ h2
  obtain ⟨σ,π,τ,ρ,F,F',H,hX,ho,hon⟩ := algebraic_quotient_setup_aux (L := L) P G
  have hq : 1 < q := G.fiber.card_k ▸ Fintype.one_lt_card
  have hpow : ∃ i, q = p^i := ⟨auxiliaryExponent p n * 2, (pow_mul ..).symm⟩
  let Q := G.core.inclusionExt L G.core.Q
  have hn : Q ≠ -Q := by
    intro he
    have ht : 2 • Q = 0 := by rw [two_nsmul,add_eq_zero_iff_eq_neg]; exact he
    have hQ : addOrderOf Q = d :=
      (addOrderOf_injective _ (ext_inj (G.core.inclusionExt_x L)
        (G.core.inclusionExt_y L)) _).trans G.core.Q_order
    have hd := Nat.le_of_dvd (by decide : 0 < 2) (addOrderOf_dvd_of_nsmul_eq_zero ht)
    have := extensionDegree_ge_four n
    omega
  obtain ⟨ξ,J,jo,jon⟩ := lang_orders (p := p) hq hpow h2 π F.inj F.px F.py Q
    (fixed₀ F G.core.Q) hn
  obtain ⟨w⟩ := make_weights F F' H hX P hL (algebraMap G.fiber.J L)
    (fun a => (IsScalarTower.algebraMap_apply G.fiber.k G.fiber.J L a).symm) χ ho hon J jo jon
  obtain ⟨B⟩ := quad_exists F' AP.bp.pres
  exact build_sections F F' H hX w P AP B hs jon

end FixedDLP.Prove2Me.M05b

namespace FixedDLP.Prove2Me
open FixedPrimeDLP

set_option linter.unusedVariables false in
theorem sol_m05b_algebraic_true_solution {p n : Nat} [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hn2 : 2 ≤ n)
    (P : ParameterFacts p n)
    {f g h : Word p} {I : FieldModel p n f g h}
    (G : CurvePackage I)
    (AP : AlgebraicQuarticPresentation G)
    (dec : TwoRoundDecoder G.interpolation) :
    Nonempty (TrueSolutionData G AP.bp.pres) := by
  apply sol_m05b_true_solution_of_weights P G AP.bp.pres dec
  intro χ hs
  rcases (show 1 ≤ roughPart p n from P.rough_pos).eq_or_lt with hL | hL
  · exact M05b.trivial_sections AP χ hL.symm
  · exact M05b.algebraic_sections P AP χ hs hL

#print axioms sol_m05b_algebraic_true_solution

end FixedDLP.Prove2Me
