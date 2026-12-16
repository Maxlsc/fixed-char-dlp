import Solutions.M08c2a_Core
import Solutions.M04c_Assembly

noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open FixedPrimeDLP FixedDLP BinaryPT M04b WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1200000

variable {p n : ℕ} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I}

private def floorData (F : Fiber p n I) (P : ParameterFacts p n) (hl : 1 < roughPart p n)
    (E : CubicModel F.k) (Q : E.Point) (η : F.k) (hE : Good p n E)
    (ho : addOrderOf Q = extensionDegree n) (hη : η ≠ 0) (hn : ¬∃ y, y^2 = η) :
    FloorCurveData F := by
  have hp3 := P.odd_characteristic
  have hK : ringChar F.k ≠ 2 := by rw [ringChar.eq F.k p]; omega
  have h2 : (2 : F.k) ≠ 0 := M04b.two_ne hK
  have hb (D : CubicModel F.k) :
      auxiliaryQ p n ≤ 2 * ((omega (auxiliaryQ p n) D).card + auxiliaryS p n) + 3 := by
    rw [← F.card_k]
    exact M04a.omega_bound hK h2 F.card_k D
  refine {
    E := E
    E_separable := hE.1
    E_ordinary := hE.2.1
    m := Nat.card E.Point
    point_count := rfl
    count_lower := hE.2.2.1
    count_upper := hE.2.2.2.1
    cyclic_generator := hE.2.2.2.2.2.2.2
    two_torsion_floor := ?_
    Q := Q
    Q_order := ho
    parity_not_four := ?_
    parity_four := hE.2.2.2.2.2.2.1
    eta := η
    eta_nonzero := hη
    eta_nonsquare := hn
    twist_point_count := ?_
    omega_lower_bound := fun D _ => hb D
    omega_nonempty := ?_ }
  · have : IsAddCyclic E.Point :=
      isAddCyclic_iff_exists_addOrderOf_eq_natCard.mpr hE.2.2.2.2.2.2.2
    change Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker = 2
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.gcd_eq_right (P.d_even.trans hE.2.2.2.2.1)]
  · intro h4
    obtain ⟨_,_,_,_,hh,_⟩ := M04a.target P hl
    exact ⟨(hh h4).1,hE.2.2.2.2.2.1 h4⟩
  · intro D hd
    rw [← F.card_k]
    apply M04a.twist_count hK h2 hη _ D hd
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rintro ⟨y,hy⟩
    exact hn ⟨y,by rw [sq,← hy]⟩
  · intro D _
    apply Finset.card_pos.mp
    have hs := M04a.s_large P
    have hlarge : 2 * auxiliaryS p n + 3 < auxiliaryQ p n := by
      unfold auxiliaryQ
      nlinarith
    have := hb D
    omega

private def special {G : Type} [AddCommGroup G] (b : G) :=
  b ≠ 0 ∧ 2 • b = 0 ∧ b ∉ twoImage G

private lemma specialP {B : BaseFieldsProg p} {V : ∀ x, CubicModel (B.k x)}
    (hv : P (roughWord p) V) (he : ∀ x, (V x).curve.IsElliptic)
    (hex : ∀ x, ∃ b : (V x).Point, special b) :
    ∃ b : ∀ x, (V x).Point, P (roughWord p) b ∧ ∀ x, special (b x) := by
  classical
  obtain ⟨m,hm,hc⟩ := points B.pfield_k B.elems_k_P B.elems_k_complete hv he
  have hd : P (roughWord p) (fun x => (m x).map (fun y => 2 • y)) := by
    apply hm.map
    intro J Y σ u y _ hy
    exact mulPt (B.pfield_k.pull u) (hv.pull u) (P.const Y 2) hy
  apply pick (r := fun _ => special) hm
  · intro J Y σ u b _ hb
    have hz := (zeroPt _ V).pull u
    have h2 := mulPt (B.pfield_k.pull u) (hv.pull u) (P.const Y 2) hb
    refine ((hb.eq hz).bnot.band ((h2.eq hz).band (hb.mem (hd.pull u)).bnot)).congr
      fun i => Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_eq]
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      decide_eq_true_eq,List.mem_map,hc,true_and,special]
    rfl
  · intro x
    obtain ⟨b,hb⟩ := hex x
    exact ⟨b,hc _ _,hb⟩
private lemma q_mod_four {p n : ℕ} (P : ParameterFacts p n) : auxiliaryQ p n % 4 = 1 := by
  have hp := P.odd_characteristic
  have hs : Odd (auxiliaryS p n) := (P.prime.odd_of_ne_two (by omega)).pow
  obtain ⟨a,ha⟩ := hs
  have h : auxiliaryQ p n = 4 * (a^2 + a) + 1 := by rw [auxiliaryQ,ha]; ring
  omega

/-- Keep the selected abscissa and rational target in the core. Translation
between two solutions of the same Lang equation is rational. -/
private lemma coreAt (P : ParameterFacts p n) (FC : FloorCurveData F)
    [FC.E.curve.IsElliptic] (A : QuotData FC.E FC.Q (extensionDegree n))
    (R : A.V.Point) (α β : F.J)
    (hU : (FC.E.curve⁄F.J).toAffine.Nonsingular α β)
    (hfr : fr FC.E.curve F.J (.some α β hU) = Point.some α β hU + up FC.E.curve F.J FC.Q)
    (hR : extMap A.φ F.J (.some α β hU) = up A.V.curve F.J R) :
    ∃ c : A.V.Point →+ ZMod (extensionDegree n),
      (∀ U, c U = 0 ↔ U ∈ (proj A.φ).range) ∧ c R = 1 ∧
      (∃ b : (A.V.twist FC.eta).Point, special b) ∧
      ∀ b : (A.V.twist FC.eta).Point, special b →
        ∃ S : CoreAndSplitData F FC,
          S.core.E1 = A.V ∧ pointCode S.core.Q = pointCode FC.Q ∧
          pointCode S.core.Rstar = pointCode R ∧ pointCode S.core.b = pointCode b ∧
          HEq S.core.coset_index c ∧ S.core.alpha = α ∧
          S.core.quotient.numerator = A.φ.xRatFunc.num ∧
          S.core.quotient.denominator = A.φ.xRatFunc.denom := by
  classical
  have hp3 := P.odd_characteristic
  have : Fact p.Prime := ⟨P.prime⟩
  have h2 : (2 : F.k) ≠ 0 := M04b.two_ne (by rw [ringChar.eq F.k p]; omega)
  have hgt : 2 < extensionDegree n := by have := extensionDegree_ge_four n; omega
  have hQ : 0 < addOrderOf FC.Q := by rw [FC.Q_order]; omega
  have he : 2 ∣ addOrderOf FC.Q := FC.Q_order.symm ▸ P.d_even
  let V := A.V
  let φ := A.φ
  have hker := A.ker
  have hd := A.degree
  have hk (K : Type) [Field K] [DecidableEq K] [Algebra F.k K] := (A.base K).1
  have hsep := (elliptic_iff V h2).mp A.ell
  have hcount : Nat.card V.Point = FC.m := by
    rw [← FC.point_count, ← WeierstrassCurve.pointCount_eq_card_point,
      ← WeierstrassCurve.pointCount_eq_card_point]
    exact φ.pointCount_eq.symm
  have hsize : Fintype.card F.k = p ^ (auxiliaryExponent p n * 2) := by
    rw [F.card_k, pow_mul]; rfl
  have hord : V.Ordinary p := by
    rw [ordinary_iff V hp3 _ hsize,hcount,← FC.point_count,← ordinary_iff FC.E hp3 _ hsize]
    exact FC.E_ordinary

  obtain ⟨U,R₀,c,hu,hr,hsur,hc,h₀⟩ := lang_index φ FC.Q F.J FC.Q_order F.degree hk
  let W := Point.some α β hU
  have hidx : c R = 1 := by
    obtain ⟨Z,hz⟩ := (fixed_iff (W - U)).mp (by
      rw [map_sub,show fr FC.E.curve F.J W = W + _ from hfr,hu]; abel)
    have hZ : proj φ Z = R - R₀ := by
      apply up_inj (K := F.J)
      rw [← ext_up,hz,map_sub,show extMap φ F.J W = _ from hR,hr,map_sub]
    have hh := (hc (R - R₀)).mpr ⟨Z,hZ⟩
    rw [map_sub,h₀,sub_eq_zero] at hh
    exact hh
  have hαdeg (i : ℕ) : α ^ (auxiliaryQ p n ^ i) = α ↔ extensionDegree n ∣ i := by
    rw [← F.card_k]
    exact lang_degree FC.Q FC.Q_order hgt W hfr i
  let e := curve_map FC.E (algebraMap F.k F.J)
  obtain ⟨hα,ht⟩ := tr_some e hU
  have hcoord : ∃ hf : (FC.E.map (algebraMap F.k F.J)).curve.toAffine.Nonsingular
        (α ^ auxiliaryQ p n) (β ^ auxiliaryQ p n),
      Point.some _ _ hf = Point.some _ _ hα + incl FC.E F.J FC.Q := by
    rw [← F.card_k]
    unfold fr at hfr
    rw [Point.map_some] at hfr
    have rel := congrArg (tr e) hfr
    erw [map_add] at rel
    obtain ⟨hf,hf'⟩ := tr_some e (show (FC.E.curve⁄F.J).toAffine.Nonsingular
      (α ^ Fintype.card F.k) (β ^ Fintype.card F.k) from
      (FC.E.curve.toAffine.baseChange_nonsingular
        (_root_.FiniteField.frobeniusAlgHom F.k F.J).injective ..).mpr hU)
    exact ⟨hf, by rw [← hf',← ht]; exact rel⟩
  obtain ⟨hβ,hrel⟩ := hcoord
  have hfiber : (ratExt φ hd F.J).map (Point.some _ _ hα) = incl V F.J R := by
    rw [← ht]
    change tr (curve_map V _) (extMap φ F.J ((tr e).symm (tr e _))) = _
    rw [AddEquiv.symm_apply_apply]
    exact congrArg (tr (curve_map V (algebraMap F.k F.J))) hR
  -- Descend the quotient on the anti-fixed points of Frobenius.
  let L := AlgebraicClosure F.k
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F.k L FC.eta) (n := 2) (by decide)
  obtain ⟨S⟩ := untwist_exists FC.E FC.eta_nonzero FC.eta_nonsquare hu
  obtain ⟨T⟩ := untwist_exists V FC.eta_nonzero FC.eta_nonsquare hu
  obtain ⟨t,ht⟩ := twist_map_exists S T φ
  obtain ⟨Z,hZ,hZ2,hZker⟩ :=
    twist_kernel S T φ ht FC.Q hQ he FC.two_torsion_floor hker (hk L)
  have hsplit (h4 : 4 ∣ n) : Nat.card (D V.Point) = 4 := by
    apply quotient_split φ FC.Q h2 hQ he _ FC.two_torsion_floor hker hk
    rw [FC.Q_order, FC.point_count]
    exact dvd_trans (Nat.mul_dvd_mul_right (by decide : 2 ∣ 8) _) (FC.parity_four h4)
  have htwSplit (h4 : 4 ∣ n) : Nat.card (D (V.twist FC.eta).Point) = 4 :=
    T.card_two.trans (hsplit h4)
  have count (E : CubicModel F.k) (hs : E.polynomial.Separable) (hm : Nat.card E.Point = FC.m) :
      Nat.card (E.twist FC.eta).Point = 2 * (auxiliaryQ p n + 1) - FC.m := by
    rw [← FC.twist_point_count E hs,hm,Nat.add_sub_cancel]
  have hsum := FC.twist_point_count V hsep
  rw [hcount] at hsum
  have hdiv : Nat.card (D (V.twist FC.eta).Point) ∣ 4 := by
    rw [T.card_two]
    exact two_bound V.curve h2
  obtain ⟨hodd,hex⟩ := odd_image hdiv (by
    have hq := q_mod_four P
    by_cases h4 : 4 ∣ n
    · have hm : 8 ∣ FC.m := dvd_trans (Nat.dvd_mul_right _ _) (FC.parity_four h4)
      exact Or.inr ⟨by omega, htwSplit h4⟩
    · have hm := (FC.parity_not_four h4).2
      exact Or.inl (by omega))

  refine ⟨c,hc,hidx,hex,?_⟩
  rintro b ⟨hb,hb2,hbout⟩
  let core : CurveCore F := {
    E := FC.E
    E_separable := FC.E_separable
    E_ordinary := FC.E_ordinary
    m := FC.m
    point_count := FC.point_count
    count_lower := FC.count_lower
    count_upper := FC.count_upper
    cyclic_generator := FC.cyclic_generator
    two_torsion_floor := FC.two_torsion_floor
    Q := FC.Q
    Q_order := FC.Q_order
    E1 := V
    E1_separable := hsep
    E1_ordinary := hord
    quotient := rat φ hd
    quotient_kernel := hker
    quotient_count := hcount
    Rstar := R
    coset_index := c
    coset_surjective := hsur
    coset_kernel := hc
    Rstar_index := hidx
    eta := FC.eta
    eta_nonzero := FC.eta_nonzero
    eta_nonsquare := FC.eta_nonsquare
    twist_map := t
    twist_map_coordinates := twist_coord S T φ ht
    twist_count := count FC.E FC.E_separable FC.point_count
    quotient_twist_count := count V hsep hcount
    T0_odd := hodd
    b := b
    b_nonzero := hb
    b_two_torsion := hb2
    b_outside_T0 := hbout
    inclusion := incl FC.E F.J
    inclusion_x := incl_x FC.E
    inclusion_y := incl_y FC.E
    inclusion1 := incl V F.J
    inclusion1_x := incl_x V
    inclusion1_y := incl_y V
    quotientJ := ratExt φ hd F.J
    quotientJ_numerator := rfl
    quotientJ_denominator := rfl
    quotient_commutes := rat_comm φ hd
    inclusionExt := incl FC.E
    inclusionExt_x := fun K _ _ _ => incl_x (K := K) FC.E
    inclusionExt_y := fun K _ _ _ => incl_y (K := K) FC.E
    inclusion1Ext := incl V
    inclusion1Ext_x := fun K _ _ _ => incl_x (K := K) V
    inclusion1Ext_y := fun K _ _ _ => incl_y (K := K) V
    quotientExt := ratExt φ hd
    quotientExt_numerator := fun _ _ _ _ => rfl
    quotientExt_denominator := fun _ _ _ _ => rfl
    quotientExt_commutes := fun K _ _ _ => rat_comm (K := K) φ hd
    quotientExt_kernel := fun K _ _ _ => rat_ker (K := K) φ hd FC.Q (hk K)
    alpha := α
    beta := β
    lang_point_nonsingular := hα
    QJ := incl FC.E F.J FC.Q
    QJ_order := (incl_order FC.E F.J FC.Q).trans FC.Q_order
    QJ_inclusion := rfl
    frobenius_nonsingular := hβ
    lang_relation := hrel
    Rstar_fiber := hfiber
    alpha_degree := hαdeg
  }

  exact ⟨⟨core,rfl,rfl,rfl,Z,hZ,hZ2,hZker,hsplit,htwSplit⟩,
    rfl,rfl,rfl,rfl,HEq.rfl,rfl,rfl,rfl⟩

variable {B : BaseFieldsProg p} {cs : ∀ x, List (B.k x)} {AF : AmbientFiberProg p B cs}

scoped instance fiberPackK (AF : AmbientFiberProg p B cs) (x : RoughInput p) :
    Pack (AF.toFiber x).k := B.pack_k x

scoped instance fiberPackJ (AF : AmbientFiberProg p B cs) (x : RoughInput p) :
    Pack (AF.toFiber x).J := AF.pack_J x

structure CoreProg (AF : AmbientFiberProg p B cs) where
  FC : ∀ x, FloorCurveData (AF.toFiber x)
  S : ∀ x, CoreAndSplitData (AF.toFiber x) (FC x)
  eta : ∀ x, (S x).core.eta = B.eta x
  eP : P (roughWord p) (fun x => (S x).core.E)
  qP : P (roughWord p) (fun x => (S x).core.Q)
  vP : P (roughWord p) (fun x => (S x).core.E1)
  bP : P (roughWord p) (fun x => (S x).core.b)
  rP : P (roughWord p) (fun x => (S x).core.Rstar)
  cP : PF (roughWord p) (fun x U => ((S x).core.coset_index U).val)
  nP : PolyP (roughWord p) (fun x => (S x).core.quotient.numerator)
  dP : PolyP (roughWord p) (fun x => (S x).core.quotient.denominator)
  aP : P (roughWord p) (fun x => (S x).core.alpha)

private lemma transferIndex {E V : ∀ x, CubicModel (B.k x)}
    {c : ∀ x, (E x).Point →+ ZMod (extensionDegree x.val.n)}
    {c' : ∀ x, (V x).Point →+ ZMod (extensionDegree x.val.n)}
    (h : ∀ x, E x = V x) (hc : ∀ x, HEq (c x) (c' x))
    (hp : PF (roughWord p) (fun x U => (c' x U).val)) :
    PF (roughWord p) (fun x U => (c x U).val) := by
  obtain rfl := funext h
  have e : c = c' := funext fun x => eq_of_heq (hc x)
  rw [e]
  exact @hp

theorem coreProg (H : Params p) (AF : AmbientFiberProg p B cs) (T : QuotProg B) :
    Nonempty (CoreProg AF) := by
  let FC x := floorData (AF.toFiber x) (H.facts x) x.property.2 (T.E x) (T.Q x) (B.eta x)
    (T.good x) (T.ord x) (B.eta_nonzero x) (B.eta_nonsquare x)
  have hell x : (FC x).E.curve.IsElliptic := T.ell x
  obtain ⟨R,a,hr,ha,hex⟩ := langP AF T H
  choose β hβ using hex
  unfold matchesLang at hβ
  choose hU hu using hβ
  have data x := coreAt (H.facts x) (FC x) (T.A x) (R x) (a x) (β x)
    (hU x) (hu x).1 (hu x).2
  choose c hc using data
  have hcp : PF (roughWord p) (fun x U => (c x U).val) := cosetProg T H R hr c (fun x => (hc x).1) (fun x => (hc x).2.1)
  obtain ⟨b,hb,hb'⟩ := specialP (B := B) (twist B.pfield_k T.vP B.eta_P)
    (fun x => twist_elliptic _ (B.eta_nonzero x)) (fun x => (hc x).2.2.1)
  choose S hs using fun x => (hc x).2.2.2 (b x) (hb' x)
  refine ⟨⟨FC,S,fun x => (S x).core_eta,T.eP.congr (fun x => (S x).core_E.symm),?_,
    T.vP.congr (fun x => (hs x).1.symm),?_,?_,?_,?_,?_,?_⟩⟩
  · exact (code T.qP).congr fun x => (hs x).2.1.symm
  · exact (code hb).congr fun x => (hs x).2.2.2.1.symm
  · exact (code hr).congr fun x => (hs x).2.2.1.symm
  · exact transferIndex (B := B) (E := fun x => (S x).core.E1) (V := fun x => (T.A x).V)
      (c := fun x => (S x).core.coset_index) (c' := c) (fun x => (hs x).1)
      (fun x => (hs x).2.2.2.2.1) hcp
  · exact T.nP.congr fun x => (hs x).2.2.2.2.2.2.1.symm
  · exact T.dP.congr fun x => (hs x).2.2.2.2.2.2.2.symm
  · exact ha.congr fun x => (hs x).2.2.2.2.2.1.symm



open M04c Polynomial

local notation "ι" => algebraMap F.k F.J
local notation "q" => auxiliaryQ p n

/-- The data that can depend on the branch, before choosing a sample base. -/
structure Branch (U : CurveCore F) where
  D : InterpolationInstance F
  geom : GeometricBranch U D
  π : F.k → F.k
  desc : ∀ z, z ∈ (omega q D.cubic).image π ↔ z ∈ omega q U.E ∧
    (4 ∣ n → ∃ V : (U.E.twist U.eta).Point,
      V ∈ twoImage (U.E.twist U.eta).Point ∧ twistX U.E U.eta V = some z)
  power : ∀ (x y : F.k), x ∈ omega q D.cubic → y ∈ omega q D.cubic → ∀ j : ℕ,
    ((U.alpha - ι (π x)) / (U.alpha - ι (π y))) ^
        ((fiberGroupSize p n / roughPart p n) * j) =
    (D.factor.eval (ι x) / D.factor.eval (ι y)) ^
        ((fiberGroupSize p n / roughPart p n) * j)

def branchSpec (U : CurveCore F) (r a b : F.k) (L : Branch U) : Prop :=
  L.D.cubic = (if 4 ∣ n then ascended a b else U.E) ∧
  L.D.factor = (if 4 ∣ n then polyQ (F := F) (lead F.k) (mid r a) (lastCoeff r a b) U.alpha
    else X - C U.alpha) ∧
  L.π = (if 4 ∣ n then M04c.proj r a b else id)

private lemma linearBranch (P : ParameterFacts p n) (FC : FloorCurveData F)
    (CS : CoreAndSplitData F FC) (r a b : F.k) (h4 : ¬4 ∣ n) :
    ∃ L, branchSpec CS.core r a b L := by
  have hc : ringChar F.k ≠ 2 := by rw [ringChar.eq F.k p]; have := P.odd_characteristic; omega
  have ho := FiniteField.odd_card_of_char_ne_two hc
  rw [F.card_k] at ho
  obtain ⟨hd,hm⟩ := FC.parity_not_four h4
  rw [← CS.core_m] at hm
  have ht := FC.twist_point_count CS.core.E CS.core.E_separable
  rw [← CS.core_eta,CS.core.point_count] at ht
  have hr := full_range CS.core.twist_map CS.Z0_twist_nonzero CS.twist_map_kernel
    (CS.core.twist_count.trans CS.core.quotient_twist_count.symm) (by omega)
  refine ⟨⟨ linearData CS.core FC h4,
    .full ⟨h4,hd,hm,rfl,rfl,hr⟩,id,?_,?_⟩, by
      unfold branchSpec
      rw [ite_eq_right h4,ite_eq_right h4,ite_eq_right h4]
      exact ⟨rfl,rfl,rfl⟩⟩
  · intro z
    simp [linearData,h4]
  · intro x y _ _ j
    simp only [id,linearData, eval_sub,eval_X,eval_C]
    rw [← neg_sub (ι x), ← neg_sub (ι y),neg_div_neg_eq]

private lemma quadBranch (P : ParameterFacts p n) (FC : FloorCurveData F)
    (CS : CoreAndSplitData F FC) {r a b : F.k} (A : Frame CS.core.E r a b) (h4 : 4 ∣ n) :
    ∃ L, branchSpec CS.core r a b L := by
  have : Fact p.Prime := ⟨P.prime⟩
  have hp3 := P.odd_characteristic
  have hc : ringChar F.k ≠ 2 := by rw [ringChar.eq F.k p]; omega
  have : NeZero (2 : F.k) := ⟨by
    intro he
    have h := (CharP.cast_eq_zero_iff F.k p 2).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega⟩
  have ho := FiniteField.odd_card_of_char_ne_two hc
  rw [F.card_k] at ho
  let U := CS.core
  have hm : 8 * extensionDegree n ∣ U.m := by rw [show U.m = FC.m from CS.core_m]; exact FC.parity_four h4
  have hm4 : 4 ∣ U.m := dvd_trans (by exact ⟨2*extensionDegree n, by ring⟩) hm
  have hZ := even_half U.two_torsion_floor (by rw [U.point_count]; exact hm4) A.root_ne A.root_two
  obtain ⟨W,hw⟩ := hZ
  obtain ⟨hs,hf,hsplit⟩ := A.split (A.square_of_half hw)
  have hord := A.ordinary hp3 U.E_ordinary
  have ht := A.twist_two U.eta_nonzero U.two_torsion_floor
  have he (E : CubicModel F.k) (h : E.polynomial.Separable) :
      Nat.card (E.twist U.eta).Point + Nat.card E.Point = 2 * (q+1) := by
    rw [show U.eta = FC.eta from CS.core_eta]
    exact FC.twist_point_count E h
  have h1 := he U.E U.E_separable
  have h2 := he _ hs
  have ht4 : 4 ∣ Nat.card (U.E.twist U.eta).Point := by
    have hcnt := U.point_count
    omega
  have hz := even_half ht ht4 CS.Z0_twist_nonzero CS.Z0_twist_two_torsion
  -- Each step weakly increases the point count. The sums for both twist
  -- pairs are equal, so the twisted dual has exactly the doubling image.
  have hle := (A.up.compare A.down (by ring) U.two_torsion_floor).1
  obtain ⟨hle',hr⟩ := (A.up.twist U.eta_nonzero).compare (A.down.twist U.eta_nonzero) (by ring) ht
  have hr' := hr (by dsimp only [U] at h1 h2 hle hle' ⊢; omega)
  have hl : lead F.k ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero _ (NeZero.ne _))
  let D := quadData U FC h4 _ hs hord hsplit (lead F.k) (mid r a) (lastCoeff r a b) hl (last_ne A)
  have B : VolcanoData U D := {
    condition := h4
    count_divisible := hm
    quotient_two_torsion_split := CS.volcano_E1_split h4
    twist_two_torsion_split := CS.volcano_twist_split h4
    Z0 := A.rootPt
    Z0_nonzero := A.root_ne
    Z0_order := addOrderOf_eq_prime A.root_two A.root_ne
    tilde := ascended a b
    tilde_separable := hs
    tilde_ordinary := hord
    tilde_two_torsion_split := hf
    psi := A.up.rational
    dual := A.down.rational
    psi_kernel := A.up.ker
    dual_after_psi := A.up.comp A.down (by ring)
    psi_after_dual := A.down.comp A.up (by ring)
    dual_twist := (A.down.twist U.eta_nonzero).hom
    dual_twist_image := hr'
    dual_twist_coordinates := dual_coord A U.eta_nonzero
    Z0_twist := CS.Z0_twist
    Z0_twist_nonzero := CS.Z0_twist_nonzero
    Z0_twist_two_torsion := CS.Z0_twist_two_torsion
    Z0_twist_in_twoImage := hz
    twist_twoImage_kernel := fun x _ => CS.twist_map_kernel x
    twist_twoImage_range := by
      rintro _ ⟨V,rfl⟩
      exact ⟨U.twist_map V,(map_nsmul _ _ _).symm⟩
    t0 := 0
    p2 := lead F.k
    p1 := mid r a
    p0 := lastCoeff r a b
    p2_nonzero := hl
    numerator_eq := rfl
    denominator_eq := rfl
    numerator_at_t0 := by simpa [Step.rational,lastCoeff] using last_ne A
    cubic_eq := rfl
    factor_eq := by
      rw [map_zero,mul_zero,add_zero]
      rfl
    denominator_cancelled := m04_denominator_cancelled P
  }
  refine ⟨⟨D,.volcano B,M04c.proj r a b,?_,?_⟩, by
      unfold branchSpec
      rw [ite_eq_left h4,ite_eq_left h4,ite_eq_left h4]
      exact ⟨rfl,rfl,rfl⟩⟩
  · intro z
    simp only [h4,true_implies]
    exact A.sample_image hc F.card_k U.eta_nonzero U.eta_nonsquare ht hr' z
  · intro x y hx hy j
    rw [div_pow,div_pow]
    exact congrArg₂ (· / ·) (M04c.cancel U P hl (sample_nz hc F.card_k hx) j)
      (M04c.cancel U P hl (sample_nz hc F.card_k hy) j)


/-- Compute a frame by selecting the unique rational nonzero point of order two. -/
lemma frameP (H : Params p) (W : CoreProg AF) :
    ∃ r a b : ∀ x, B.k x, P (roughWord p) r ∧ P (roughWord p) a ∧ P (roughWord p) b ∧
      ∀ x, Frame (W.S x).core.E (r x) (a x) (b x) := by
  let E x : CubicModel (B.k x) := (W.S x).core.E
  have : ∀ x, NeZero (2 : B.k x) := fun x => ⟨two_ne (H.facts x).odd_characteristic⟩
  have hex x := frame_of_two (E x) (W.S x).core.E_separable (W.S x).core.two_torsion_floor
  choose r a b h using hex
  have K := B.pfield_k
  have hr : P (roughWord p) r := by
    let t x (z : B.k x) := (E x).polynomial.eval z = 0
    have ht : PFOnList (roughWord p) B.elems_k (fun x z => decide (t x z)) := by
      intro J Y σ u z _ hz
      exact (K.pull u).isZero (evalCubic (K.pull u) (W.eP.pull u) hz)
    have hx x : ∃ z ∈ B.elems_k x, t x z := by
      refine ⟨r x,B.elems_k_complete _ _,?_⟩
      have he := (h x).ev 0
      simpa [t,rhs] using he
    obtain ⟨z,hz,hz'⟩ := pick (r := t) B.elems_k_P ht hx
    refine hz.congr fun x => ?_
    have hns := ((h x).eval_iff (z x) 0).mpr (by rw [show (E x).polynomial.eval (z x) = 0 from hz' x]; simp)
    have he := unique_two (W.S x).core.two_torsion_floor (Point.some_ne_zero hns)
      ((two_iff (E x) hns).mpr rfl) (h x).root_ne (h x).root_two
    exact (Point.some.inj he).1.trans (zero_add _)
  have hc := coeffs (E := E) W.eP
  have h2 : P (roughWord p) (fun x => (2 : B.k x)) :=
    (K.add K.one K.one).congr fun _ => by norm_num
  have h3 : P (roughWord p) (fun x => (3 : B.k x)) :=
    (K.add h2 K.one).congr fun _ => by norm_num
  have ha : P (roughWord p) a :=
    (K.add hc.fst (K.mul h3 hr)).congr fun x => by dsimp only; rw [(h x).a2,sub_add_cancel]
  refine ⟨r,a,b,hr,ha,?_,h⟩
  exact (K.sub (K.add hc.snd.fst (K.mul (K.mul h2 ha) hr))
    (K.mul h3 (K.pow hr (P.const _ 2)))).congr fun x => by dsimp only; rw [(h x).a1]; ring

theorem branches (H : Params p) (W : CoreProg AF) :
    ∃ (r a b : ∀ x, B.k x) (L : ∀ x, Branch (W.S x).core),
      P (roughWord p) r ∧ P (roughWord p) a ∧ P (roughWord p) b ∧
      ∀ x, branchSpec (W.S x).core (r x) (a x) (b x) (L x) := by
  obtain ⟨r,a,b,hr,ha,hb,h⟩ := frameP H W
  have hex x : ∃ L, branchSpec (W.S x).core (r x) (a x) (b x) L := by
    by_cases h4 : 4 ∣ x.val.n
    · exact quadBranch (H.facts x) (W.FC x) (W.S x) (h x) h4
    · exact linearBranch (H.facts x) (W.FC x) (W.S x) _ _ _ h4
  choose L hL using hex
  exact ⟨r,a,b,L,hr,ha,hb,hL⟩

end FixedDLP.Prove2Me.M08c2


