import Solutions.M08_Interface
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Matrix

namespace FixedDLP.Prove2Me.M08c

open FixedPrimeDLP FixedDLP
noncomputable section

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
  {G : CurvePackage I}

namespace Circle
variable (P : QuarticCirclePresentation G)

abbrev Aux := T1 G ⊕ Option P.k2
abbrev Column := Aux P ⊕ RawSamples G
abbrev Row := T1 G ⊕ Gamma P ⊕ (T0Nonzero G × Option G.fiber.k × Option G.fiber.k) ⊕ RawSamples G
abbrev Vector := Column P → ZMod (roughPart p n)

variable [DecidableEq (T1 G)]
def scalar (a : T1 G) : Vector P := Pi.single (.inl (.inl a)) 1
def point (x : Option P.k2) : Vector P := Pi.single (.inl (.inr x)) 1
def output (z : RawSamples G) : Vector P := Pi.single (.inr z) 1

def thetaRow (t : Gamma P) : Vector P := by
  classical
  exact if h : ∃ a : T1 G, P.twisted a = P.twisted G.core.b - t - P.sigma t then
    (auxiliaryS p n : ZMod (roughPart p n)) ^
      ((extensionDegree n - (P.index t).val) % extensionDegree n) • scalar P (Classical.choose h)
  else 0

def tableRow (z : RawSamples G) : Vector P :=
  (2 * (auxiliaryS p n : ZMod (roughPart p n))⁻¹) •
    (scalar P (G.core.twist_map (P.sampleLift z)) -
      scalar P (G.core.twist_map (P.sampleLift G.rawBase)))

/-- The last block defines the actual projected entries, allowing elimination
to use a primitive projection even if the auxiliary variables are nonunique. -/
def matrix : Row P → Vector P
  | .inl a => scalar P (-a) - scalar P a
  | .inr (.inl t) => point P (P.plus t) -
      (thetaRow P t + thetaRow P (P.twisted G.core.b + P.rational G.core.Rstar - t))
  | .inr (.inr (.inl (r, D, E))) =>
      (∑ x : Option P.k2, ((P.planes r D E).rootWeight (auxiliaryQ p n) x :
        ZMod (roughPart p n)) • point P x) -
      ((((P.divisors D).map (fun t => t - P.twisted r.val)).map (thetaRow P)).sum +
       (((P.divisors E).map (fun t => t + P.twisted r.val)).map (thetaRow P)).sum)
  | .inr (.inr (.inr z)) => output P z - tableRow P z

def vector (v : CircleSolution P) : Vector P :=
  Sum.elim (Sum.elim v.scalar v.point) (tableProjection v)

variable [Fintype (T1 G)]

theorem theta_dot (t : Gamma P) (v : Vector P) :
    thetaRow P t ⬝ᵥ v = theta P (fun a => v (.inl (.inl a))) t := by
  classical
  unfold thetaRow theta
  split
  · rw [smul_dotProduct, scalar, single_dotProduct, one_mul, smul_eq_mul]
  · rw [zero_dotProduct]

theorem terms_dot (s : Multiset (Gamma P)) (v : Vector P) :
    (s.map (thetaRow P)).sum ⬝ᵥ v =
      (s.map (theta P (fun a => v (.inl (.inl a))))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_dotProduct, theta_dot, ih,
      Multiset.map_cons, Multiset.sum_cons]

theorem kernel (v : Vector P) :
    (∀ j, matrix P j ⬝ᵥ v = 0) ↔
      ∃ s : CircleSolution P, vector P s = v := by
  constructor
  · intro h
    let s : CircleSolution P := {
      scalar := fun a => v (.inl (.inl a))
      point := fun x => v (.inl (.inr x))
      even := by
        intro a
        simpa only [matrix, scalar, sub_dotProduct, single_dotProduct, one_mul, sub_eq_zero]
          using h (.inl a)
      fiber_equations := by
        intro t
        simpa only [matrix, point, sub_dotProduct, add_dotProduct, single_dotProduct,
          one_mul, theta_dot, sub_eq_zero] using h (.inr (.inl t))
      circle_equations := by
        intro r D E
        simpa only [matrix, point, sub_dotProduct, add_dotProduct, sum_dotProduct,
          smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, terms_dot,
          sub_eq_zero] using h (.inr (.inr (.inl (r, D, E)))) }
    refine ⟨s, ?_⟩
    funext c
    rcases c with (a | x) | z
    · rfl
    · rfl
    · have hz := h (.inr (.inr (.inr z)))
      simp only [matrix, output, tableRow, scalar, sub_dotProduct, smul_dotProduct,
        single_dotProduct, one_mul, smul_eq_mul, sub_eq_zero] at hz
      exact hz.symm
  · rintro ⟨s, rfl⟩ j
    rcases j with a | t | ⟨r,D,E⟩ | z
    · simpa only [matrix, scalar, sub_dotProduct, single_dotProduct, one_mul, sub_eq_zero,
        vector, Sum.elim_inl] using s.even a
    · simpa only [matrix, point, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul,
        theta_dot, sub_eq_zero, vector, Sum.elim_inl, Sum.elim_inr] using s.fiber_equations t
    · simpa only [matrix, point, sub_dotProduct, add_dotProduct, sum_dotProduct, smul_dotProduct,
        single_dotProduct, one_mul, smul_eq_mul, terms_dot, sub_eq_zero, vector, Sum.elim_inl,
        Sum.elim_inr] using s.circle_equations r D E
    · simp only [matrix, output, tableRow, scalar, sub_dotProduct, smul_dotProduct,
        single_dotProduct, one_mul, smul_eq_mul, sub_eq_zero]
      rfl

end Circle

private theorem finitePoint {K : Type} [Field K] [Fintype K] (E : CubicModel K) :
    Finite E.Point := by
  classical
  apply Finite.of_injective (fun U : E.Point => (pointX U, pointY U))
  intro U V h
  cases U with
  | zero =>
    cases V with
    | zero => rfl
    | some x y hy => simp [pointX, pointY] at h
  | some x y hx =>
    cases V with
    | zero => simp [pointX, pointY] at h
    | some x' y' hy =>
      simp only [pointX, pointY, Prod.mk.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      cases h₁
      cases h₂
      rfl

namespace Circle
open BinaryLog.Linear BinaryKummer.Presentation BinaryHecke BinaryCircle

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
    {G : CurvePackage I}

theorem target_primitive (T : CircleTable G) :
    Primitive ((vector T.presentation T.solution) ∘ Sum.inr) := by
  classical
  let P := T.presentation
  letI : Finite (T1 G) := finitePoint (G.core.E1.twist G.core.eta)
  have hunit : (∑ z : RawSamples G, T.pivot z * tableProjection T.solution z) = 1 :=
    T.unit_pivot
  intro r hr
  have hmul : (r : ZMod (roughPart p n)) = 0 := by
    calc
      (r : ZMod (roughPart p n)) =
          (∑ z : RawSamples G, T.pivot z * tableProjection T.solution z) *
            (r : ZMod (roughPart p n)) := by
              calc
                (r : ZMod (roughPart p n)) = 1 * (r : ZMod (roughPart p n)) := by ring
                _ = _ := by rw [← hunit]
      _ = ∑ z : RawSamples G, T.pivot z *
            (tableProjection T.solution z * (r : ZMod (roughPart p n))) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro z hz
          ring
      _ = 0 := by
          apply Finset.sum_eq_zero
          intro z hz
          have hrz := hr z
          change (vector T.presentation T.solution (.inr z)) *
            (r : ZMod (roughPart p n)) = 0 at hrz
          simpa [vector] using calc
            T.pivot z * (tableProjection T.solution z * (r : ZMod (roughPart p n))) =
                T.pivot z * (vector T.presentation T.solution (.inr z) *
                  (r : ZMod (roughPart p n))) := by simp [vector]
            _ = 0 := by rw [hrz, mul_zero]
  exact (ZMod.natCast_eq_zero_iff r (roughPart p n)).mp hmul

theorem target_kernel (T : CircleTable G) [Fintype (T1 G)] :
    ∀ j, (fun c => matrix T.presentation j c) ⬝ᵥ
      vector T.presentation T.solution = 0 := by
  classical
  letI : Fintype (RawSamples G) := Finset.Subtype.fintype G.rawSamples
  exact (kernel T.presentation _).mpr ⟨T.solution, rfl⟩

theorem matrix_compatible (T : CircleTable G) [Fintype (T1 G)]:
    BinaryHecke.OddCertified.Compatible
      (fun j c => matrix T.presentation j c) := by
  classical
  letI : Fintype (RawSamples G) := Finset.Subtype.fintype G.rawSamples
  intro x y hx hy z z'
  obtain ⟨v, rfl⟩ := (kernel T.presentation x).mp hx
  obtain ⟨w, rfl⟩ := (kernel T.presentation y).mp hy
  simpa [vector] using T.secants.proportional_solutions v w z z'

theorem abstract_table_compute (T : CircleTable G)
    [Fintype (T1 G)] [Fintype (T0Nonzero G)] :
    ∃ c : ZMod (roughPart p n), IsUnit c ∧
      ∀ z : RawSamples G,
        BinaryCircle.Stream.solve (fun j c' => matrix T.presentation j c')
            (Finset.univ.toList : List (Row T.presentation))
            (Finset.univ.toList : List (Aux T.presentation))
            (@Finset.univ (RawSamples G) (Finset.Subtype.fintype G.rawSamples)).toList z =
          c * tableProjection T.solution z := by
  classical
  letI : Fintype (RawSamples G) := Finset.Subtype.fintype G.rawSamples
  letI : NeZero (roughPart p n) := ⟨by
    rw [← T.coordinates.generator_order]
    exact (orderOf_pos T.coordinates.generator).ne'⟩
  let rows : List (Row T.presentation) := Finset.univ.toList
  let fs : List (Aux T.presentation) := Finset.univ.toList
  let ops : List (RawSamples G) :=
    (@Finset.univ (RawSamples G) (Finset.Subtype.fintype G.rawSamples)).toList
  let R : Row T.presentation → BinaryLog.Linear.Vec (roughPart p n)
      (Aux T.presentation ⊕ RawSamples G) :=
    fun j c => matrix T.presentation j c
  have hr : ∀ j : Row T.presentation, j ∈ rows := by intro j; simp [rows]
  have hf : ∀ c : Aux T.presentation, c ∈ fs := by intro c; simp [fs]
  have hi : ∀ z : RawSamples G, z ∈ ops := by intro z; simp [ops]
  have hz : ∀ j, R j ⬝ᵥ vector T.presentation T.solution = 0 := by
    intro j
    exact target_kernel T j
  have hh := BinaryCircle.Stream.solve_correct R rows fs ops hr hf hi
    (vector T.presentation T.solution) hz (target_primitive T) (matrix_compatible T)
  rcases hh with ⟨c, hc, hsolve⟩
  refine ⟨c, hc, fun z => ?_⟩
  simpa [R, rows, fs, ops, vector] using hsolve z

end Circle

namespace CoordinateTransport
/-- Transport a coordinate system by an isomorphism of groups. -/
def push {B B' : Type} [CommGroup B] [CommGroup B'] {S L : ℕ}
    (e : B ≃* B') (C : CyclicLCoordinates B S L) : CyclicLCoordinates B' S L where
  generator := e C.generator
  generator_order := (orderOf_injective e.toMonoidHom e.injective _).trans C.generator_order
  generator_in_lPart := by
    change (e C.generator) ^ L = 1
    rw [← map_pow, show C.generator ^ L = 1 from C.generator_in_lPart, map_one]
  subgroup_cardinality := by
    refine (Nat.card_congr (α := lPart B L) ?_).symm.trans C.subgroup_cardinality
    exact ⟨fun b => ⟨e b.val, show (e b.val) ^ L = 1 by
                rw [← map_pow, show b.val ^ L = 1 from b.property, map_one]⟩,
           fun b => ⟨e.symm b.val, show (e.symm b.val) ^ L = 1 by
                rw [← map_pow, show b.val ^ L = 1 from b.property, map_one]⟩,
           fun b => Subtype.ext (e.symm_apply_apply b.val),
           fun b => Subtype.ext (e.apply_symm_apply b.val)⟩
  coordinate := C.coordinate.comp e.symm.toMonoidHom
  surjective := C.surjective.comp e.symm.surjective
  projection := by
    intro w
    have h := congrArg e (C.projection (e.symm w))
    rwa [map_pow, e.apply_symm_apply, map_pow] at h
  unique := by
    intro w x hx
    apply C.unique (e.symm w)
    apply e.injective
    rw [map_pow, map_pow, e.apply_symm_apply, hx]

variable {p n : ℕ} [NeZero p] {f g h : Word p}

/-- It suffices to compute the coordinates in any one model of the input. -/
theorem transport {I : FieldModel p n f g h} (I' : FieldModel p n f g h)
    {v : Option (ℕ × ℕ)} (hv : CoordinatesCorrect I v) : CoordinatesCorrect I' v := by
  let e := Units.mapEquiv (I.quotient.symm.trans I'.quotient).toMulEquiv
  have hg : e.symm I'.gUnit = I.gUnit := by
    apply Units.ext
    change I.quotient (I'.quotient.symm (I'.gUnit : I'.F)) = _
    rw [I'.g_rep, I'.quotient.symm_apply_apply, I.g_rep]
  have hh : e.symm I'.hUnit = I.hUnit := by
    apply Units.ext
    change I.quotient (I'.quotient.symm (I'.hUnit : I'.F)) = _
    rw [I'.h_rep, I'.quotient.symm_apply_apply, I.h_rep]
  cases hv with
  | trivial hL => exact .trivial hL
  | recovered hL C κ ha hb =>
    refine .recovered hL (push e C) κ ?_ ?_
    · exact ha.trans (congrArg (fun w => (scaledCoordinate C κ w).val) hg.symm)
    · exact hb.trans (congrArg (fun w => (scaledCoordinate C κ w).val) hh.symm)

variable {I : FieldModel p n f g h} {G : CurvePackage I}

/-- A table may be computed up to a single unit modulo the rough cofactor. -/
def powers (G : CurvePackage I) (v : RawSamples G → ZMod (roughPart p n))
    (w : I.Fˣ) (z : Samples G.interpolation) : G.fiber.J :=
  G.fiber.embed (w : I.F) ^ (S0 p n * (v (G.pullback z)).val)

def readout (v : RawSamples G → ZMod (roughPart p n))
    (D : TwoRoundDecoder G.interpolation) (w : I.Fˣ) : ℕ :=
  D.recover (powers G v w) / (fiberGroupSize p n / roughPart p n)

theorem readout_eq (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (T : CircleTable G) (D : TwoRoundDecoder G.interpolation)
    {v : RawSamples G → ZMod (roughPart p n)} (c : (ZMod (roughPart p n))ˣ)
    (hc : ∀ z, v z = c.val * tableProjection T.solution z) (w : I.Fˣ) :
    readout v D w = (scaledCoordinate T.coordinates (c * T.kappa) w).val := by
  let : NeZero (roughPart p n) := ⟨P.rough_pos.ne'⟩
  have hw : (w ^ S0 p n) ^ roughPart p n = 1 := by
    rw [← pow_mul, ← P.factorization,
      show groupSize p n = Nat.card I.Fˣ by
        rw [Nat.card_units, Nat.card_eq_fintype_card, I.cardinality]; rfl]
    exact pow_card_eq_one'
  have ht : powers G v w = powerTable T (w ^ c.val.val) := by
    funext z
    unfold powers powerTable
    rw [Units.val_pow_eq_pow_val, Units.coe_map]
    change G.fiber.embed (w : I.F) ^ _ = G.fiber.embed (↑(w ^ c.val.val) : I.F) ^ _
    rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
    apply congrArg (fun u : I.Fˣ => G.fiber.embed (u : I.F))
    rw [pow_mul, pow_mul (w ^ _), pow_right_comm w c.val.val, ← pow_mul (w ^ S0 p n)]
    apply (pow_eq_pow_iff_modEq).mpr
    apply Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hw)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hc]
  rw [readout, ht, ← recoveredCoordinate, recoveredCoordinate_eq P hL]
  simp only [scaledCoordinate, map_pow, Units.val_mul]
  congr 1
  change T.kappa.val * (c.val.val • (T.coordinates.coordinate w).toAdd) = _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  ring



theorem abstract_coordinates_correct (P₀ : ParameterFacts p n)
    (hL : 1 < roughPart p n) (T : CircleTable G)
    [Fintype (T1 G)] [Fintype (T0Nonzero G)]
    (D : TwoRoundDecoder G.interpolation) :
    CoordinatesCorrect I
      (some (readout
        (fun z => BinaryCircle.Stream.solve
          (fun j c => Circle.matrix T.presentation j c)
          (Finset.univ.toList : List (Circle.Row T.presentation))
          (Finset.univ.toList : List (Circle.Aux T.presentation))
          (@Finset.univ (RawSamples G) (Finset.Subtype.fintype G.rawSamples)).toList z)
        D I.gUnit,
        readout
        (fun z => BinaryCircle.Stream.solve
          (fun j c => Circle.matrix T.presentation j c)
          (Finset.univ.toList : List (Circle.Row T.presentation))
          (Finset.univ.toList : List (Circle.Aux T.presentation))
          (@Finset.univ (RawSamples G) (Finset.Subtype.fintype G.rawSamples)).toList z)
        D I.hUnit)) := by
  classical
  letI : Fintype (RawSamples G) := Finset.Subtype.fintype G.rawSamples
  letI : NeZero (roughPart p n) := ⟨P₀.rough_pos.ne'⟩
  obtain ⟨c, hc, htable⟩ := Circle.abstract_table_compute T
  let cunit : (ZMod (roughPart p n))ˣ := hc.unit
  let v : RawSamples G → ZMod (roughPart p n) := fun z =>
    BinaryCircle.Stream.solve (fun j c => Circle.matrix T.presentation j c)
      (Finset.univ.toList : List (Circle.Row T.presentation))
      (Finset.univ.toList : List (Circle.Aux T.presentation))
      (@Finset.univ (RawSamples G) (Finset.Subtype.fintype G.rawSamples)).toList z
  have hv (z : RawSamples G) : v z = cunit.val * tableProjection T.solution z := by
    have hz := htable z
    simpa [v, cunit, IsUnit.unit_spec] using hz
  refine .recovered hL T.coordinates (cunit * T.kappa) ?_ ?_
  · exact (readout_eq P₀ hL T D cunit hv I.gUnit)
  · exact (readout_eq P₀ hL T D cunit hv I.hUnit)


structure ChosenData (A : OddIngredients p) (x : RoughInput p) where
  model : FieldModel p x.val.n x.val.f x.val.g x.val.h
  parameters : ParameterFacts p x.val.n
  lift : PrecisionLift p x.val.n
  curve : CurvePackage model
  table : CircleTable curve
  decoder : TwoRoundDecoder curve.interpolation

noncomputable def chooseData (A : OddIngredients p) (x : RoughInput p) :
    ChosenData A x := by
  classical
  let hx := x.property.1
  let hmath : MathValid x.val.n x.val.f x.val.g x.val.h :=
    (A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp hx
  let I := Classical.choice
    (A.bridge.2.2 x.val.n x.val.f x.val.g x.val.h hmath)
  let schedule := A.schedule x.val.n hmath.1
  let U := Classical.choice (schedule.2 x.property.2)
  let G := Classical.choice
    (A.curve hmath.1 I schedule.1 x.property.2)
  let T := Classical.choice
    (A.circle hmath.1 I schedule.1 x.property.2 U G)
  let D := Classical.choice
    (A.recovery hmath.1 I schedule.1 G.fiber G.interpolation).2
  exact ⟨I, schedule.1, U, G, T, D⟩

noncomputable def rowValues {A : OddIngredients p} {x : RoughInput p}
    (W : ChosenData A x) :
    RawSamples W.curve → ZMod (roughPart p x.val.n) := by
  classical
  letI : Finite (T1 W.curve) :=
    finitePoint (W.curve.core.E1.twist W.curve.core.eta)
  letI : Fintype (T1 W.curve) := Fintype.ofFinite _
  letI : Fintype (T0Nonzero W.curve) := Fintype.ofFinite _
  exact BinaryCircle.Stream.solve
    (fun j c => Circle.matrix W.table.presentation j c)
    (Finset.univ.toList : List (Circle.Row W.table.presentation))
    (Finset.univ.toList : List (Circle.Aux W.table.presentation))
    (@Finset.univ (RawSamples W.curve)
      (Finset.Subtype.fintype W.curve.rawSamples)).toList

noncomputable def coordinatesOf {A : OddIngredients p} {x : RoughInput p}
    (W : ChosenData A x) : Nat × Nat :=
  (readout (rowValues W) W.decoder W.model.gUnit,
   readout (rowValues W) W.decoder W.model.hUnit)

theorem coordinatesOf_correct {A : OddIngredients p} {x : RoughInput p}
    (W : ChosenData A x) :
    CoordinatesCorrect W.model (some (coordinatesOf W)) := by
  classical
  letI : Finite (T1 W.curve) :=
    finitePoint (W.curve.core.E1.twist W.curve.core.eta)
  letI : Fintype (T1 W.curve) := Fintype.ofFinite _
  letI : Fintype (T0Nonzero W.curve) := Fintype.ofFinite _
  have hc := abstract_coordinates_correct W.parameters x.property.2 W.table W.decoder
  simpa [coordinatesOf, rowValues] using hc

noncomputable def coordinates (A : OddIngredients p) (x : RoughInput p) :
    Nat × Nat :=
  coordinatesOf (chooseData A x)

theorem coordinates_correct (A : OddIngredients p) (x : RoughInput p)
    (I : FieldModel p x.val.n x.val.f x.val.g x.val.h) :
    CoordinatesCorrect I (some (coordinates A x)) := by
  exact transport I (coordinatesOf_correct (chooseData A x))

theorem correct_coordinates_exist (A : OddIngredients p) :
    ∃ coords : RoughInput p → Nat × Nat,
      ∀ x (I : FieldModel p x.val.n x.val.f x.val.g x.val.h),
        CoordinatesCorrect I (some (coords x)) :=
  ⟨coordinates A, coordinates_correct A⟩

end CoordinateTransport

end
end FixedDLP.Prove2Me.M08c

