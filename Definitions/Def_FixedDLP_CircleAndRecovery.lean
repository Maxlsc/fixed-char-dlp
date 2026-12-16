import Definitions.Def_FixedDLP_CurveAndVolcano
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Polynomial.Basic

/-! The circle table is a generator of a specified finite linear system. The
recovery interface records both interpolation rounds and the centered shift.
All exponent conventions refer to the same L-part generator. -/
namespace FixedDLP

open FixedPrimeDLP Polynomial
open scoped BigOperators

noncomputable section

/-- The order-L subgroup is described by powers, including composite L. -/
def lPart (A : Type) [CommGroup A] (L : Nat) : Subgroup A where
  carrier := {x | x ^ L = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a ^ L = 1 at ha
    change b ^ L = 1 at hb
    change (a * b) ^ L = 1
    simp [mul_pow, ha, hb]
  inv_mem' := by intro a ha; simpa [ha] using congrArg Inv.inv ha

structure CyclicLCoordinates (A : Type) [CommGroup A] (S L : Nat) where
  generator : A
  generator_order : orderOf generator = L
  generator_in_lPart : generator ∈ lPart A L
  subgroup_cardinality : Nat.card (lPart A L) = L
  coordinate : A →* Multiplicative (ZMod L)
  surjective : Function.Surjective coordinate
  projection : ∀ w : A, w ^ S = generator ^ (Multiplicative.toAdd (coordinate w)).val
  unique : ∀ (w : A) (x : ZMod L), generator ^ x.val = w ^ S →
    x = Multiplicative.toAdd (coordinate w)

def scaledCoordinate {A : Type} [CommGroup A] {S L : Nat}
    (C : CyclicLCoordinates A S L) (kappa : (ZMod L)ˣ) (w : A) : ZMod L :=
  (kappa : ZMod L) * Multiplicative.toAdd (C.coordinate w)

/-- Homogeneous coordinates [x,1] and [1,0] represent P¹. -/
def p1Coordinates {K : Type} [Field K] : Option K → Fin 2 → K
  | none => ![1, 0]
  | some x => ![x, 1]

structure HermitianPlane {k k2 : Type} [Field k] [Field k2] [Algebra k k2] where
  e : k
  f : k
  lambda : k2

def HermitianPlane.polynomial {k k2 : Type} [Field k] [Field k2] [Algebra k k2]
    (q : Nat) (H : HermitianPlane (k := k) (k2 := k2)) : Polynomial k2 :=
  Polynomial.C (algebraMap k k2 H.e) * X ^ (q + 1) + Polynomial.C H.lambda * X +
    Polynomial.C (H.lambda ^ q) * X ^ q + Polynomial.C (algebraMap k k2 H.f)

def HermitianPlane.evalSegre {k k2 : Type} [Field k] [Field k2] [Algebra k k2]
    (q : Nat) (H : HermitianPlane (k := k) (k2 := k2)) (x y : Option k2) : k2 :=
  let u := p1Coordinates x
  let v := p1Coordinates y
  algebraMap k k2 H.e * u 0 * v 0 + H.lambda * u 0 * v 1 +
    H.lambda ^ q * u 1 * v 0 + algebraMap k k2 H.f * u 1 * v 1

def HermitianPlane.rootWeight {k k2 : Type} [Field k] [Field k2] [Algebra k k2]
    (q : Nat) (H : HermitianPlane (k := k) (k2 := k2)) : Option k2 → Nat
  | none => q + 1 - (H.polynomial q).natDegree
  | some x => (H.polynomial q).rootMultiplicity x

/-- The two pencils and every row of the circle system are explicit data. -/
structure QuarticCirclePresentation {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (G : CurvePackage I) where
  k2 : Type
  [field_k2 : Field k2]
  [finite_k2 : Fintype k2]
  [decidable_k2 : DecidableEq k2]
  [algebra_k2 : Algebra G.fiber.k k2]
  [finite_points : Fintype (G.core.E1.map (algebraMap G.fiber.k k2)).Point]
  sqrtEta : k2
  sqrtEta_square : sqrtEta ^ 2 = algebraMap G.fiber.k k2 G.core.eta
  sqrtEta_not_base : ¬ ∃ x : G.fiber.k, algebraMap G.fiber.k k2 x = sqrtEta
  quadratic_degree : Module.finrank G.fiber.k k2 = 2
  cardinality : Fintype.card k2 = auxiliaryQ p n ^ 2
  sigma : (G.core.E1.map (algebraMap G.fiber.k k2)).Point →+
    (G.core.E1.map (algebraMap G.fiber.k k2)).Point
  involution : Function.Involutive sigma
  sigma_x : ∀ U, pointX (sigma U) = (pointX U).map (fun x => x ^ auxiliaryQ p n)
  sigma_y : ∀ U, pointY (sigma U) = (pointY U).map (fun y => -(y ^ auxiliaryQ p n))
  rational : G.core.E1.Point →+ (G.core.E1.map (algebraMap G.fiber.k k2)).Point
  rational_injective : Function.Injective rational
  rational_x : ∀ U, pointX (rational U) = (pointX U).map (algebraMap G.fiber.k k2)
  rational_y : ∀ U, pointY (rational U) = (pointY U).map (algebraMap G.fiber.k k2)
  twisted : (G.core.E1.twist G.core.eta).Point →+
    (G.core.E1.map (algebraMap G.fiber.k k2)).Point
  twisted_x : ∀ U, pointX (twisted U) =
    (pointX U).map (fun x => algebraMap G.fiber.k k2 (x / G.core.eta))
  twisted_y : ∀ U, pointY (twisted U) =
    (pointY U).map (fun y => algebraMap G.fiber.k k2 y /
      (algebraMap G.fiber.k k2 G.core.eta * sqrtEta))
  twisted_injective : Function.Injective twisted
  twisted_fixed : ∀ U, sigma (twisted U) = twisted U
  fixed_image : ∀ U, sigma U = U ↔ U ∈ twisted.range
  anti_fixed_image : ∀ U, sigma U = -U ↔ U ∈ rational.range
  trace_surjective : ∀ U : (G.core.E1.twist G.core.eta).Point,
    ∃ V, V + sigma V = twisted U
  index : (G.core.E1.map (algebraMap G.fiber.k k2)).Point →+ ZMod (extensionDegree n)
  index_agrees : ∀ U V, U - sigma U = rational V → index U = G.core.coset_index V
  plus : (G.core.E1.map (algebraMap G.fiber.k k2)).Point → Option k2
  minus : (G.core.E1.map (algebraMap G.fiber.k k2)).Point → Option k2
  minus_translation : ∀ U, minus U = plus (U + rational G.core.Rstar)
  plus_fibers : ∀ U V, plus U = plus V ↔
    V = U ∨ V = twisted G.core.b + rational G.core.Rstar - U
  minus_fibers : ∀ U V, minus U = minus V ↔
    V = U ∨ V = twisted G.core.b - rational G.core.Rstar - U
  quartic_embedding : Function.Injective (fun U => (plus U, minus U))
  descent : ∀ U, plus (sigma U) = (minus U).map (fun x => x ^ auxiliaryQ p n)
  divisors : Option G.fiber.k → Multiset (G.core.E1.map (algebraMap G.fiber.k k2)).Point
  divisor_degree : ∀ D, (divisors D).card = 2
  divisor_distinct : ∀ D, (divisors D).Nodup
  divisor_sum : ∀ D, (divisors D).sum = twisted G.core.b
  divisor_fixed : ∀ D, (divisors D).map sigma = divisors D
  divisor_complete : ∀ U V, U + V = twisted G.core.b →
    ({U, V} : Multiset _).map sigma = {U, V} →
      ∃! D, divisors D = {U, V}
  planes : {r : (G.core.E1.twist G.core.eta).Point //
      r ∈ twoImage (G.core.E1.twist G.core.eta).Point ∧ r ≠ 0} →
    Option G.fiber.k → Option G.fiber.k → HermitianPlane (k := G.fiber.k) (k2 := k2)
  plane_nonzero : ∀ r D E, ((planes r D E).polynomial (auxiliaryQ p n)) ≠ 0
  plane_degree : ∀ r D E, ((planes r D E).polynomial (auxiliaryQ p n)).natDegree ≤
    auxiliaryQ p n + 1
  plane_splits : ∀ r D E,
    ∑ x : Option k2, (planes r D E).rootWeight (auxiliaryQ p n) x = auxiliaryQ p n + 1
  plane_section : ∀ r D E U,
    (planes r D E).evalSegre (auxiliaryQ p n) (plus U) (minus U) = 0 ↔
      U ∈ (divisors D).map (fun t => t - twisted r.val) +
        (divisors E).map (fun t => t + twisted r.val)
  sampleLift : RawSamples G → (G.core.E.twist G.core.eta).Point
  sampleLift_x : ∀ z, twistX G.core.E G.core.eta (sampleLift z) = some z.val
  sampleLift_image : ∀ z,
    G.core.twist_map (sampleLift z) ∈ twoImage (G.core.E1.twist G.core.eta).Point ∧
      G.core.twist_map (sampleLift z) ≠ 0

attribute [instance] QuarticCirclePresentation.field_k2 QuarticCirclePresentation.finite_k2
  QuarticCirclePresentation.decidable_k2 QuarticCirclePresentation.algebra_k2
  QuarticCirclePresentation.finite_points

abbrev Gamma {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I} (P : QuarticCirclePresentation G) :=
  (G.core.E1.map (algebraMap G.fiber.k P.k2)).Point

abbrev T1 {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (G : CurvePackage I) := (G.core.E1.twist G.core.eta).Point

abbrev T0Nonzero {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (G : CurvePackage I) :=
  {r : T1 G // r ∈ twoImage (T1 G) ∧ r ≠ 0}

/-- The scalar is indexed by the unique T1 point b - t - sigma(t). -/
def theta {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I} (P : QuarticCirclePresentation G)
    (d : T1 G → ZMod (roughPart p n)) (t : Gamma P) : ZMod (roughPart p n) := by
  classical
  exact if h : ∃ a : T1 G, P.twisted a = P.twisted G.core.b - t - P.sigma t then
    (auxiliaryS p n : ZMod (roughPart p n)) ^
      ((extensionDegree n - (P.index t).val) % extensionDegree n) * d (Classical.choose h)
  else 0

structure CircleSolution {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I} (P : QuarticCirclePresentation G) where
  scalar : T1 G → ZMod (roughPart p n)
  point : Option P.k2 → ZMod (roughPart p n)
  even : ∀ a, scalar (-a) = scalar a
  fiber_equations : ∀ t : Gamma P,
    point (P.plus t) = theta P scalar t +
      theta P scalar (P.twisted G.core.b + P.rational G.core.Rstar - t)
  circle_equations : ∀ (r : T0Nonzero G) D E,
    ∑ x : Option P.k2,
      ((P.planes r D E).rootWeight (auxiliaryQ p n) x : ZMod (roughPart p n)) * point x =
    (((P.divisors D).map (fun t => t - P.twisted r.val)).map (theta P scalar)).sum +
      (((P.divisors E).map (fun t => t + P.twisted r.val)).map (theta P scalar)).sum

def tableProjection {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I} {P : QuarticCirclePresentation G}
    (v : CircleSolution P) (z : RawSamples G) : ZMod (roughPart p n) :=
  2 * (auxiliaryS p n : ZMod (roughPart p n))⁻¹ *
    (v.scalar (G.core.twist_map (P.sampleLift z)) -
      v.scalar (G.core.twist_map (P.sampleLift G.rawBase)))

def IsBoundary {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I}
    (P : QuarticCirclePresentation G) (x : Option P.k2) : Prop :=
  ∃ t : T1 G, P.plus (P.twisted t) = x

def IsTangentPair {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I}
    (P : QuarticCirclePresentation G) (D E : Option G.fiber.k) : Prop :=
  ∃ t : Gamma P, t + P.sigma t = P.twisted G.core.b ∧
    P.divisors D = {t, P.sigma t} ∧
    P.divisors E = {t - P.rational G.core.Rstar, P.sigma (t - P.rational G.core.Rstar)}

def secantWeight {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I}
    (P : QuarticCirclePresentation G) (D E : Option G.fiber.k) : ZMod (roughPart p n ^ 2) := by
  classical
  exact 1 + auxiliaryQ p n * (if IsTangentPair P D E then 1 else 0)

/-- The boundary correction and the interior incidence have fixed formulas. -/
def secantIncidence {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I}
    (P : QuarticCirclePresentation G) (r : T0Nonzero G)
    (D E : Option G.fiber.k) (x : Option P.k2) : ZMod (roughPart p n ^ 2) := by
  classical
  exact if hx : IsBoundary P x then
    if IsTangentPair P D E then 0 else
      let t := Classical.choose hx
      let i : ZMod (roughPart p n ^ 2) := if P.divisors D =
        {P.twisted (t + r.val), P.twisted (G.core.b - (t + r.val))} then 1 else 0
      let j : ZMod (roughPart p n ^ 2) := if P.divisors E =
        {P.twisted (t - r.val), P.twisted (G.core.b - (t - r.val))} then 1 else 0
      (i + j) * (auxiliaryQ p n + 1 : ZMod (roughPart p n ^ 2))⁻¹ - i * j
  else if (P.planes r D E).evalSegre (auxiliaryQ p n) x
      (x.map (fun z => z ^ auxiliaryQ p n)) = 0 then 1 else 0

def polarizedDet {K : Type} [Field K] (A B : Matrix (Fin 2) (Fin 2) K) : K :=
  (A + B).det - A.det - B.det

def quadraticDiscriminant {K : Type} [Field K] (A B : Matrix (Fin 2) (Fin 2) K) : K :=
  polarizedDet A B ^ 2 - 4 * A.det * B.det

def secantPsi {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I}
    (P : QuarticCirclePresentation G) (U : PrecisionLift p n)
    (D E : Option G.fiber.k) : ZMod (roughPart p n ^ 2) := by
  classical
  let h0 (B : Option G.fiber.k) : ZMod (roughPart p n ^ 2) :=
    ∑ t : Gamma P, if t + P.sigma t = P.twisted G.core.b ∧
      P.divisors B = {t, P.sigma t} then
        ((U.u⁻¹ : (ZMod (roughPart p n ^ 2))ˣ) : ZMod (roughPart p n ^ 2)) ^ (P.index t).val
      else 0
  exact (h0 D + h0 E) * (secantWeight P D E)⁻¹

/-- Incidence, character weights, and Gram entries are tied to the circle data. -/
structure SecantGramCertificate {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I} (P : QuarticCirclePresentation G) where
  lift : PrecisionLift p n
  matrices : T0Nonzero G → Option P.k2 → Matrix (Fin 2) (Fin 2) G.fiber.k
  interior_invertible : ∀ r x, ¬ IsBoundary P x → (matrices r x).det ≠ 0
  interior_graph : ∀ r D E x, ¬ IsBoundary P x →
    ((P.planes r D E).evalSegre (auxiliaryQ p n) x
      (x.map (fun z => z ^ auxiliaryQ p n)) = 0 ↔
      ∑ i : Fin 2, ∑ j : Fin 2,
        p1Coordinates D i * matrices r x i j * p1Coordinates E j = 0)
  polar_symmetry : ∀ r r' x y,
    polarizedDet (matrices r x) (matrices r' y) =
      polarizedDet (matrices r' x) (matrices r y)
  determinant_symmetry : ∀ r r' x y,
    (matrices r x).det * (matrices r' y).det =
      (matrices r' x).det * (matrices r y).det
  discriminant_symmetry : ∀ r r' x y,
    quadraticDiscriminant (matrices r x) (matrices r' y) =
      quadraticDiscriminant (matrices r' x) (matrices r y)
  gram_symmetry : ∀ (r r' : T0Nonzero G), r'.val ≠ r.val → r'.val ≠ -r.val → ∀ x y,
    (∑ D : Option G.fiber.k, ∑ E : Option G.fiber.k,
      secantIncidence P r D E x * secantWeight P D E * secantIncidence P r' D E y) =
    ∑ D : Option G.fiber.k, ∑ E : Option G.fiber.k,
      secantIncidence P r' D E x * secantWeight P D E * secantIncidence P r D E y
  character_orthogonality : ∀ r x,
    ∑ D : Option G.fiber.k, ∑ E : Option G.fiber.k,
      secantIncidence P r D E x * secantWeight P D E * secantPsi P lift D E = 0
  norm_unit : ∃ v : (ZMod (roughPart p n ^ 2))ˣ,
    (∑ D : Option G.fiber.k, ∑ E : Option G.fiber.k,
      secantPsi P lift D E * secantWeight P D E * secantPsi P lift D E) =
        (roughPart p n : ZMod (roughPart p n ^ 2)) * (v : ZMod (roughPart p n ^ 2))
  proportional_solutions : ∀ (v w : CircleSolution P) (z z' : RawSamples G),
    tableProjection v z * tableProjection w z' = tableProjection v z' * tableProjection w z

def factorUnit {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I} (D : InterpolationInstance F)
    (z : Samples D) : F.Jˣ :=
  Units.mk0 (D.factor.eval (algebraMap F.k F.J z.val)) (D.eval_nonzero _ z.property)

/-- The multiplier kappa belongs to this table, and works for every input unit. -/
structure CircleTable {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (G : CurvePackage I) where
  presentation : QuarticCirclePresentation G
  secants : SecantGramCertificate presentation
  solution : CircleSolution presentation
  pivot : RawSamples G → ZMod (roughPart p n)
  unit_pivot : ∑ z : RawSamples G, pivot z * tableProjection solution z = 1
  rank_one : ∀ v : CircleSolution presentation, ∃ c : ZMod (roughPart p n),
    ∀ z, tableProjection v z = c * tableProjection solution z
  coordinates : CyclicLCoordinates I.Fˣ (S0 p n) (roughPart p n)
  kappa : (ZMod (roughPart p n))ˣ
  character : G.fiber.Jˣ →* Multiplicative (ZMod (roughPart p n))
  character_surjective : Function.Surjective character
  character_power : ∀ v : G.fiber.Jˣ,
    v ^ (fiberGroupSize p n / roughPart p n) =
      (Units.map G.fiber.embed.toMonoidHom coordinates.generator) ^
        (Multiplicative.toAdd (character v)).val
  table_logarithms : ∀ z : RawSamples G,
    tableProjection solution z =
      (kappa : ZMod (roughPart p n)) * Multiplicative.toAdd (character (rawRatio G z))
  power_identity : ∀ (w : I.Fˣ) (z : Samples G.interpolation),
    (Units.map G.fiber.embed.toMonoidHom w) ^
      (S0 p n * (tableProjection solution (G.pullback z)).val) =
    (factorUnit G.interpolation G.sampleBase)⁻¹ ^
        ((fiberGroupSize p n / roughPart p n) * (scaledCoordinate coordinates kappa w).val) *
      factorUnit G.interpolation z ^
        ((fiberGroupSize p n / roughPart p n) * (scaledCoordinate coordinates kappa w).val)

def powerTable {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {G : CurvePackage I} (T : CircleTable G)
    (w : I.Fˣ) (z : Samples G.interpolation) : G.fiber.J :=
  ((Units.map G.fiber.embed.toMonoidHom w) ^
    (S0 p n * (tableProjection T.solution (G.pullback z)).val) : G.fiber.Jˣ)

/-- A linear-system solution is normalized at zero in the first polynomial. -/
structure RoundPair {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I}
    (D : InterpolationInstance F) (R : Samples D → F.J) where
  left : Polynomial F.J
  right : Polynomial F.J
  left_nonzero : left ≠ 0
  right_nonzero : right ≠ 0
  normalization : left.coeff 0 = 1
  left_degree : left.natDegree ≤ factorDegree n * extensionDegree n * auxiliaryS p n
  right_degree : right.natDegree ≤ factorDegree n * extensionDegree n * auxiliaryS p n
  equations : ∀ z : Samples D,
    left.eval ((algebraMap F.k F.J z.val) ^ auxiliaryS p n) =
      R z * right.eval (algebraMap F.k F.J z.val)

/-- Repeated division has this finite total denotation on nonzero polynomials. -/
def factorMultiplicity {K : Type} [Field K] (P A : Polynomial K) : Nat := by
  classical
  exact ((List.range (A.natDegree + 1)).filter (fun m => decide (P ^ m ∣ A))).foldl max 0

def qFactor {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I}
    (D : InterpolationInstance F) (i : Fin (extensionDegree n)) : Polynomial F.J :=
  D.factor.map (F.qFrobenius ^ i.val)

def sFactor {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I}
    (D : InterpolationInstance F) (i : Fin (extensionDegree n)) : Polynomial F.J :=
  (qFactor D i).map F.sFrobenius

def centeredShift {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I}
    {D : InterpolationInstance F} {R : Samples D → F.J} (v : RoundPair D R) : Nat :=
  let s := auxiliaryS p n
  let c := (s - 1) / 2
  (∑ i : Fin (extensionDegree n),
    (s * ((c + s - factorMultiplicity (sFactor D i) v.left % s) % s) +
      (c + factorMultiplicity (qFactor D i) v.right + 1) % s) * auxiliaryQ p n ^ i.val) %
        fiberGroupSize p n

def readShiftedExponent {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I}
    {D : InterpolationInstance F} {R : Samples D → F.J} (v : RoundPair D R) : Nat :=
  ∑ i : Fin (extensionDegree n),
    (auxiliaryS p n * (factorMultiplicity (sFactor D i) v.left - 1) +
      (auxiliaryS p n - factorMultiplicity (qFactor D i) v.right)) * auxiliaryQ p n ^ i.val

/-- A trace exposes both rounds, the shift, and the recovered integer. -/
structure TwoRoundTrace {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I}
    (D : InterpolationInstance F) (R : Samples D → F.J) where
  first : RoundPair D R
  shift : Nat
  shift_eq : shift = centeredShift first
  shift_bound : shift < fiberGroupSize p n
  second : RoundPair D (fun z => R z *
    D.factor.eval (algebraMap F.k F.J z.val) ^ shift)
  second_minimal : ∀ v : RoundPair D (fun z => R z *
      D.factor.eval (algebraMap F.k F.J z.val) ^ shift),
    second.left.natDegree ≤ v.left.natDegree
  shiftedExponent : Nat
  shifted_eq : shiftedExponent = readShiftedExponent second
  shifted_bound : shiftedExponent < fiberGroupSize p n
  exponent : Nat
  exponent_bound : exponent < fiberGroupSize p n
  unshift : exponent = (shiftedExponent + fiberGroupSize p n - shift) % fiberGroupSize p n

/-- Recovery is specified only on matching tables. The function itself is total. -/
structure TwoRoundDecoder {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I} (D : InterpolationInstance F) where
  recover : (Samples D → F.J) → Nat
  correct : ∀ (x : Nat), x < fiberGroupSize p n → ∀ lambda : F.Jˣ,
    recover (fun z => (lambda : F.J) * D.factor.eval (algebraMap F.k F.J z.val) ^ x) = x
  traces : ∀ (x : Nat) (_hx : x < fiberGroupSize p n) (lambda : F.Jˣ),
    ∃ tr : TwoRoundTrace D (fun z =>
      (lambda : F.J) * D.factor.eval (algebraMap F.k F.J z.val) ^ x),
      tr.exponent = recover (fun z =>
        (lambda : F.J) * D.factor.eval (algebraMap F.k F.J z.val) ^ x)
  uniqueness : ∀ (x y : Nat), x < fiberGroupSize p n → y < fiberGroupSize p n →
    ∀ lambda mu : F.Jˣ,
      (∀ z : Samples D,
        (lambda : F.J) * D.factor.eval (algebraMap F.k F.J z.val) ^ x =
        (mu : F.J) * D.factor.eval (algebraMap F.k F.J z.val) ^ y) → x = y

/-- Branch points are excluded explicitly from the multiplicity estimate. -/
def MultiplicityEstimate {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I} (D : InterpolationInstance F) : Prop :=
  ∀ W A : Polynomial F.J, W ≠ 0 →
    W.natDegree ≤ multiplicityParameter n * auxiliaryS p n →
    A.natDegree ≤ multiplicityParameter n * auxiliaryS p n →
    (∀ z : Samples D, W.eval (algebraMap F.k F.J z.val) =
      A.eval ((algebraMap F.k F.J z.val) ^ auxiliaryS p n)) →
    ∀ (K : Type) [Field K] (phi : F.J →+* K) (xi : K),
      ((D.cubic.polynomial.map (algebraMap F.k F.J)).map phi).eval xi ≠ 0 →
        (W.map phi).rootMultiplicity xi % auxiliaryS p n ≤ 2 * multiplicityParameter n + 10

end
end FixedDLP
