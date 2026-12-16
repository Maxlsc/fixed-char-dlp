import Solutions.M08c2b_Transport
import Solutions.M04b_Descent
import Solutions.M05b_Quotient
import Solutions.M08_CofactorCoordsProg
import Solutions.M04c_Groups

noncomputable section
namespace FixedDLP.Prove2Me.M08c2.Pipeline
open FixedPrimeDLP BinaryPT M08c2.Circle
set_option maxHeartbeats 2000000

section Lists
variable {I : Type} {X : I → Tree} {A B : I → Type}
  [∀ i, Pack (A i)] [∀ i, Pack (B i)]

def Listed (X : I → Tree) (A : I → Type) [∀ i, Pack (A i)] :=
  ∃ l : ∀ i, List (A i), P X l ∧ ∀ i a, a ∈ l i

lemma Listed.prod (ha : Listed X A) (hb : Listed X B) : Listed X (fun i => A i × B i) := by
  obtain ⟨a,pa,ca⟩ := ha
  obtain ⟨b,pb,cb⟩ := hb
  exact ⟨_,pa.product pb, fun _ _ => List.mem_product.mpr ⟨ca ..,cb ..⟩⟩

lemma Listed.sum (ha : Listed X A) (hb : Listed X B) : Listed X (fun i => A i ⊕ B i) := by
  obtain ⟨a,pa,ca⟩ := ha
  obtain ⟨b,pb,cb⟩ := hb
  refine ⟨fun i => (a i).map Sum.inl ++ (b i).map Sum.inr,
    (pa.map ?_).append (pb.map ?_),?_⟩
  · intro J Y σ h z _ hz
    exact hz.inl
  · intro J Y σ h z _ hz
    exact hz.inr
  · rintro i (z|z) <;> simp [ca,cb]

lemma Listed.option (ha : Listed X A) : Listed X (fun i => Option (A i)) := by
  obtain ⟨a,pa,ca⟩ := ha
  refine ⟨fun i => none :: (a i).map some,(P.none X A).cons (pa.map ?_),?_⟩
  · intro J Y σ h z _ hz
    exact hz.some
  · rintro i (_|z) <;> simp [ca]

lemma Listed.select (hb : Listed X B) (r : ∀ i, A i → B i → Prop)
    [∀ i a, DecidablePred (r i a)]
    (hr : PF₂ X (fun i a b => decide (r i a b))) (he : ∀ i a, ∃ b, r i a b) :
    ∃ v : ∀ i, A i → B i, PF X v ∧ ∀ i a, r i a (v i a) := by
  obtain ⟨l,hl,cl⟩ := hb
  have hf i a : ∃ b, (l i).find? (fun z => decide (r i a z)) = some b := by
    cases e : (l i).find? (fun z => decide (r i a z)) with
    | some b => exact ⟨b,rfl⟩
    | none =>
      obtain ⟨b,hb⟩ := he i a
      exact (List.find?_eq_none.mp e b (cl ..) (decide_eq_true hb)).elim
  choose v hv using hf
  refine ⟨v,?_,fun i a => by have hh := List.find?_some (hv i a); exact of_decide_eq_true hh⟩
  intro J Y σ h a ha
  have hp : P Y (fun j => some (v (σ j) (a j))) := by
    simp_rw [← hv]
    apply (hl.pull h).find?
    intro L Z τ g b _ hb
    exact hr (h.trans g) (ha.pull g) hb
  exact hp.raw.left

end Lists

variable {p : ℕ} [NeZero p] {FR : FieldsAndRootsPackage p} {EP : ExecCurvePackage p FR}
  {U : ∀ x, QuarticCirclePresentation (EP.G x)} [∀ x, Pack (U x).k2]

section Samples
open M05b Polynomial WeierstrassCurve.Affine

lemma finiteX {k : Type} [Field k] {C : CubicModel k} {U : C.Point} {a}
    (h : pointX U = some a) : U ≠ 0 ∧ U.xCoord = a := by
  cases U with
  | zero => cases h
  | some x y e => exact ⟨Point.some_ne_zero e,Option.some.inj h⟩

/-- A non-kernel point cannot be a pole of the reduced quotient map. -/
lemma away {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    {E D : CubicModel L} [E.curve.IsElliptic] [D.curve.IsElliptic] {d : ℕ}
    (M : RationalPointMap E D d) (hd : 0 < d) (h2 : (2 : L) ≠ 0)
    (hk : {U | M.map U = 0}.Finite) {T : E.Point} (ht : M.map T ≠ 0) :
    M.denominator.eval T.xCoord ≠ 0 := by
  obtain ⟨ρ,H,hX⟩ := rat_pull M hd h2 (finite_fiber hk)
  have hn : T ≠ 0 := fun e => ht (by rw [e,map_zero])
  have hv := (H.regular hn ht (rx ht)).mul (reg_poly hn M.denominator)
  obtain ⟨V,hu,ht'⟩ := ((poly_avoid (denom_ne M hd) E).and (Filter.eventually_cofinite_ne 0)).exists
  rw [hX,ratX,div_mul_cancel₀ _ ((reg_poly ht' _).ne_zero hu)] at hv
  have he := (reg_poly hn M.numerator).unique hv
  intro hz
  have hc := M.coprime.map (evalRingHom T.xCoord)
  rw [hz,mul_zero] at he
  change IsCoprime (M.numerator.eval _) (M.denominator.eval _) at hc
  rw [he,hz,isCoprime_zero_right] at hc
  exact hc.ne_zero rfl

lemma denominator {n : ℕ} {f g h : Word p} {I : FieldModel p n f g h}
    {G : CurvePackage I} (P : ParameterFacts p n) (z : RawSamples G) :
    G.core.quotient.denominator.eval z.val ≠ 0 := by
  classical
  let L := AlgebraicClosure G.fiber.k
  let i := algebraMap G.fiber.k L
  have h2 := M05a.two_ne (k := G.fiber.k) P.odd_characteristic
  let _ := M05a.ell_map _ i (M05a.mkElliptic _ G.core.E_separable h2)
  let _ := M05a.ell_map _ i (M05a.mkElliptic _ G.core.E1_separable h2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (i (G.core.E.polynomial.eval z.val))
    (by decide : 0 < 2)
  have hs : (G.core.E.map i).curve.toAffine.Nonsingular (i z.val) y := by
    rw [← equation_iff_nonsingular,equation_iff]
    simpa [CubicModel.curve,CubicModel.map,CubicModel.polynomial] using hy
  let T := Point.some _ _ hs
  let M := G.core.quotientExt L
  have hk : {U | M.map U = 0}.Finite := by
    refine (Set.finite_range (G.core.inclusionExt L)).subset ?_
    intro U hU
    obtain ⟨a,rfl⟩ := (G.core.quotientExt_kernel L U).mp hU
    exact ⟨a • G.core.Q,map_nsmul ..⟩
  have hv : M.map T ≠ 0 := by
    intro h
    obtain ⟨a,ha⟩ := (G.core.quotientExt_kernel L T).mp h
    rw [← map_nsmul] at ha
    have hx := G.core.inclusionExt_x L (a • G.core.Q)
    rw [← ha] at hx
    have hx' : pointX (a • G.core.Q) = some z.val :=
      Option.map_injective i.injective hx.symm
    have hz := (Finset.mem_filter.mp ((G.rawSamples_description _).mp z.property).1).2
    have hc : ringChar G.fiber.k ≠ 2 := fun e => h2 (by
      simpa [e] using ringChar.Nat.cast_ringChar (R := G.fiber.k))
    have ho := FiniteField.odd_card_of_char_ne_two hc
    rw [G.fiber.card_k] at ho
    let w := (auxiliaryQ p n - 1) / 2
    let _ := M05a.mkElliptic _ G.core.E_separable h2
    have hq : (auxiliaryQ p n - 1) / 2 = w := rfl
    have hy' : (a • G.core.Q).yCoord ^ 2 = G.core.E.polynomial.eval z.val := by
      have hh := finiteX hx'
      rw [← hh.2]
      exact (M04b.eqn _).mp (Point.nonsingular_coords hh.1)
    rw [← hy',hq,← pow_mul,show 2*w = Fintype.card G.fiber.k - 1 by
      rw [G.fiber.card_k]; unfold w; omega] at hz
    by_cases he : (a • G.core.Q).yCoord = 0
    · rw [he,zero_pow (by have := Fintype.one_lt_card (α := G.fiber.k); omega)] at hz
      exact neg_ne_zero.mpr one_ne_zero hz.symm
    rw [FiniteField.pow_card_sub_one_eq_one _ he] at hz
    exact h2 (by rw [← one_add_one_eq_two,add_eq_zero_iff_eq_neg]; exact hz)
  have hd := away M (by have := extensionDegree_ge_four n; omega)
    (by simpa only [map_ofNat] using (map_ne_zero i).mpr h2) hk hv
  change (G.core.quotientExt L).denominator.eval (i z.val) ≠ 0 at hd
  rw [G.core.quotientExt_denominator,eval_map_apply] at hd
  exact (map_ne_zero_iff _ i.injective).mp hd

lemma lifts (U : ∀ x, QuarticCirclePresentation (EP.G x))
    (ht : Listed (roughWord p) (fun x => T1 (EP.G x))) :
    ∃ v : ∀ x, RawSamples (EP.G x) → T1 (EP.G x),
      PF (roughWord p) v ∧ ∀ x, Lift (U x) (v x) := by
  let u x (z : RawSamples (EP.G x)) :=
    (EP.G x).core.quotient.numerator.eval z.val / (EP.G x).core.quotient.denominator.eval z.val
  let r x (z : RawSamples (EP.G x)) (t : T1 (EP.G x)) :=
    pointX t = some (u x z * (EP.G x).core.eta)
  have hr x z : r x z ((EP.G x).core.twist_map ((U x).sampleLift z)) := by
    have hh := (EP.G x).core.twist_map_coordinates _ _ ((U x).sampleLift_x z)
      (denominator (EP.H.facts x) z)
    unfold r
    unfold twistX at hh
    cases e : pointX ((EP.G x).core.twist_map ((U x).sampleLift z)) with
    | none => rw [e] at hh; contradiction
    | some a => rw [e,Option.map_some,Option.some.injEq] at hh
                exact congrArg some ((div_eq_iff (EP.G x).core.eta_nonzero).mp hh)
  have hp : PF₂ (roughWord p) (fun x z t => decide (r x z t)) := by
    intro J Y σ h z t hz ht
    have k := EP.pfield_k.pull h
    have a := (EP.prog.quot_num_P.pull h).eval k hz.subtypeVal
    have b := (EP.prog.quot_den_P.pull h).eval k hz.subtypeVal
    exact (optX k ht).eq (k.mul (k.div a b) ((etaP EP).pull h)).some
  obtain ⟨v,hv,he⟩ := ht.select r hp (fun x z => ⟨_,hr x z⟩)
  refine ⟨v,hv,fun x z => ?_⟩
  have a := finiteX (he x z)
  have b := finiteX (hr x z)
  exact Point.eq_or_eq_neg_of_xCoord_eq a.1 b.1 (a.2.trans b.2.symm)
end Samples

lemma indexP (F : Ready EP U) (hp3 : 3 ≤ p) :
    PF (roughWord p) (fun x t => ((U x).index t).val) := by
  obtain ⟨l,hl,cl⟩ := points EP.pfield_k EP.elems_k_P EP.elems_k_complete EP.prog.E1_P
    (fun x => M05a.mkElliptic _ (EP.G x).core.E1_separable (M05a.two_ne hp3))
  intro J Y σ h t ht
  have E := (mapCurve F.embed EP.prog.E1_P).pull h
  have hd := subPt (F.K.pull h) E ht (F.sigma h ht)
  let _ := F.K.faithful
  obtain ⟨v,hv,he⟩ := pick (r := fun j a => t j - (U (σ j)).sigma (t j) =
      (U (σ j)).rational a) (hl.pull h)
    (by intro L Z τ g a _ ha; exact (hd.pull g).eq (F.rat (h.trans g) ha))
    (by
      intro j
      obtain ⟨a,ha⟩ := ((U (σ j)).anti_fixed_image (t j - (U (σ j)).sigma (t j))).mp
        (by rw [map_sub,(U (σ j)).involution,neg_sub])
      exact ⟨a,cl ..,ha.symm⟩)
  exact (EP.prog.coset_P h hv).congr fun j =>
    congrArg ZMod.val ((U (σ j)).index_agrees _ _ (he j)).symm

section InputAssembly
variable {hp : Nat.Prime p} {A : OddIngredients p} {FR : FieldsAndRootsPackage p}
  {EP : ExecCurvePackage p FR} {U : ∀ x, QuarticCirclePresentation (EP.G x)}
  [∀ x, Pack (U x).k2]

theorem makeInputs (F : Ready EP U) (hp3 : 3 ≤ p)
    (v : ∀ x, RawSamples (EP.G x) → T1 (EP.G x))
    (hv : PF (roughWord p) v) (hl : ∀ x, Lift (U x) (v x))
    (plane : PF₂ (roughWord p) (fun x => Circle.weight (U x)))
    : M08c2.Circle.Inputs U v := by
  have he x := M05a.mkElliptic _ (EP.G x).core.E1_separable (M05a.two_ne hp3)
  let eqcurve x := (EP.G x).core.E1.map
    (algebraMap (EP.G x).fiber.k (U x).k2)
  refine ⟨EP.H,EP.pfield_k,F.K,?_,F.plus,F.twist,F.sigma,EP.prog.b_P,
    ?_, indexP F hp3,EP.prog.rawBase_P,hv,plane⟩
  · exact mapCurve F.embed EP.prog.E1_P
  · exact F.rat (.self _) EP.prog.Rstar_P
end InputAssembly

section Solve
variable {A : OddIngredients p} {FR : FieldsAndRootsPackage p}
  {EP : ExecCurvePackage p FR} {T : ∀ x, CircleTable (EP.G x)}
  [∀ x, Pack (T x).presentation.k2]
  {v : ∀ x, RawSamples (EP.G x) → T1 (EP.G x)}
  {rs : ∀ x, List (M08c2.Circle.Rows (T x).presentation)}
  {fs : ∀ x, List (M08c.Circle.Aux (T x).presentation)}
  {os : ∀ x, List (RawSamples (EP.G x))}

local instance finiteTwist (x : RoughInput p) : Finite (T1 (EP.G x)) :=
  M04c.finitePoints _
local instance fintypeTwist (x : RoughInput p) : Fintype (T1 (EP.G x)) :=
  Fintype.ofFinite _
local instance fintypeT0 (x : RoughInput p) : Fintype (T0Nonzero (EP.G x)) :=
  Fintype.ofFinite _
local instance rawFinite (x : RoughInput p) : Fintype (RawSamples (EP.G x)) :=
  Finset.Subtype.fintype (EP.G x).rawSamples
local instance lpos (x : RoughInput p) : NeZero (roughPart p x.val.n) :=
  ⟨(Nat.zero_lt_of_lt x.property.2).ne'⟩

theorem solveReadout (A : OddIngredients p) (F : M08c2.Circle.Inputs (fun x => (T x).presentation) v)
    (hl : ∀ x, M08c2.Circle.Lift (T x).presentation (v x))
    (hr : P (roughWord p) rs) (hrc : ∀ x j, j ∈ rs x)
    (hf : P (roughWord p) fs) (hfc : ∀ x a, a ∈ fs x)
    (ho : P (roughWord p) os) (hoc : ∀ x z, z ∈ os x) :
    ∃ coords : RoughInput p → Nat × Nat,
      P (roughWord p) coords ∧
      ∀ (x : RoughInput p) (I : FieldModel p x.val.n x.val.f x.val.g x.val.h),
        CoordinatesCorrect I (some (coords x)) := by
  letI : ∀ x, FaithfulPack (T x).presentation.k2 := F.k2.faithful
  let row := fun x => M08c2.Circle.row (T x).presentation (v x)
  have hsolveP : PF₂ (roughWord p)
      (fun x j c => row x j c) :=
    M08c2.Circle.rowP F
  have hsol : PF (roughWord p) (fun x =>
      BinaryCircle.Stream.Cached.solve (row x) (rs x) (fs x) (os x)) :=
    BinaryPT.cachedSolve F.H.L hsolveP hr hf ho
  have hh x := M08c2.Circle.solve_spec (T x) (hl x) (hrc x) (hfc x) (hoc x)
  choose c hc using hh
  let g := fun x => (FR.base.model x).gUnit
  let h := fun x => (FR.base.model x).hUnit
  have hg : P (roughWord p) (fun x => (EP.G x).fiber.embed (g x : (FR.base.model x).F)) :=
    EP.embed_FJ_P (.self _) FR.base.gP
  have hh' : P (roughWord p) (fun x => (EP.G x).fiber.embed (h x : (FR.base.model x).F)) :=
    EP.embed_FJ_P (.self _) FR.base.hP
  have cg := M08c2.readoutP A EP.H EP.decodeData T c hc EP.prog.pullback_P hsol g hg
  have ch := M08c2.readoutP A EP.H EP.decodeData T c hc EP.prog.pullback_P hsol h hh'
  let ca x := (scaledCoordinate (T x).coordinates (c x * (T x).kappa) (g x)).val
  let cb x := (scaledCoordinate (T x).coordinates (c x * (T x).kappa) (h x)).val
  have hca : P (roughWord p) ca := cg.congr fun _ => rfl
  have hcb : P (roughWord p) cb := ch.congr fun _ => rfl
  let coords x := (ca x, cb x)
  refine ⟨coords,hca.pair hcb,?_⟩
  intro x I
  apply M08c.CoordinateTransport.transport I
  exact CoordinatesCorrect.recovered x.property.2 (T x).coordinates
    (c x * (T x).kappa) rfl rfl
end Solve

end FixedDLP.Prove2Me.M08c2.Pipeline
