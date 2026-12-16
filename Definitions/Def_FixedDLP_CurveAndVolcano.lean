import Definitions.Def_FixedDLP_Parameters
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Geometric interfaces use actual cubic equations and Mathlib's elliptic-curve
point groups. The two branches share one interpolation domain and one pullback
identity. No hypothesis excludes j = 0 or j = 1728. -/
namespace FixedDLP

open FixedPrimeDLP Polynomial

noncomputable section

structure CubicModel (K : Type) [Field K] where
  a2 : K
  a1 : K
  a0 : K

def CubicModel.polynomial {K : Type} [Field K] (E : CubicModel K) : Polynomial K :=
  X ^ 3 + C E.a2 * X ^ 2 + C E.a1 * X + C E.a0

def CubicModel.curve {K : Type} [Field K] (E : CubicModel K) : WeierstrassCurve K :=
  ⟨0, E.a2, 0, E.a1, E.a0⟩

abbrev CubicModel.Point {K : Type} [Field K] (E : CubicModel K) := E.curve.toAffine.Point

def CubicModel.Ordinary {K : Type} [Field K] (E : CubicModel K) (p : Nat) : Prop :=
  (E.polynomial ^ ((p - 1) / 2)).coeff (p - 1) ≠ 0

def CubicModel.map {K L : Type} [Field K] [Field L]
    (E : CubicModel K) (phi : K →+* L) : CubicModel L :=
  ⟨phi E.a2, phi E.a1, phi E.a0⟩

def CubicModel.twist {K : Type} [Field K] (E : CubicModel K) (eta : K) : CubicModel K :=
  ⟨eta * E.a2, eta ^ 2 * E.a1, eta ^ 3 * E.a0⟩

def pointX {K : Type} [Field K] {E : CubicModel K} : E.Point → Option K
  | .zero => none
  | .some x _ _ => some x

def pointY {K : Type} [Field K] {E : CubicModel K} : E.Point → Option K
  | .zero => none
  | .some _ y _ => some y

def twistX {K : Type} [Field K] (E : CubicModel K) (eta : K) :
    (E.twist eta).Point → Option K := fun U => (pointX U).map (· / eta)

def twoImage (A : Type) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ∃ y : A, 2 • y = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, nsmul_add _ _ _⟩
  neg_mem' := by
    rintro a ⟨x, rfl⟩
    exact ⟨-x, by simp⟩

/-- Both fields and the input-field embedding belong to the same fiber. -/
structure Fiber (p n : Nat) [NeZero p] {f g h : Word p} (I : FieldModel p n f g h) where
  k : Type
  [field_k : Field k]
  [finite_k : Fintype k]
  [decidable_k : DecidableEq k]
  [char_k : CharP k p]
  card_k : Fintype.card k = auxiliaryQ p n
  J : Type
  [field_J : Field J]
  [finite_J : Fintype J]
  [decidable_J : DecidableEq J]
  [char_J : CharP J p]
  [algebra : Algebra k J]
  [finite_dimension : FiniteDimensional k J]
  degree : Module.finrank k J = extensionDegree n
  card_J : Fintype.card J = auxiliaryQ p n ^ extensionDegree n
  embed : I.F →+* J
  iota : AdjoinRoot (poly f) →+* J
  iota_agrees : iota = embed.comp I.quotient.toRingHom
  qFrobenius : J →+* J
  qFrobenius_apply : ∀ x, qFrobenius x = x ^ auxiliaryQ p n
  sFrobenius : J →+* J
  sFrobenius_apply : ∀ x, sFrobenius x = x ^ auxiliaryS p n

attribute [instance] Fiber.field_k Fiber.finite_k Fiber.decidable_k Fiber.char_k
  Fiber.field_J Fiber.finite_J Fiber.decidable_J Fiber.char_J Fiber.algebra Fiber.finite_dimension

def omega {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (q : Nat) (E : CubicModel K) : Finset K :=
  Finset.univ.filter fun z => E.polynomial.eval z ^ ((q - 1) / 2) = -1

/-- Exact hypotheses for the common linear/quadratic two-round interpolator. -/
structure InterpolationInstance {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (F : Fiber p n I) where
  cubic : CubicModel F.k
  cubic_separable : cubic.polynomial.Separable
  cubic_ordinary : cubic.Ordinary p
  factor : Polynomial F.J
  factor_monic : factor.Monic
  factor_separable : factor.Separable
  factor_degree : factor.natDegree = factorDegree n
  conjugate_coprime : ∀ i j : Fin (extensionDegree n), i ≠ j →
    IsCoprime (factor.map (F.qFrobenius ^ i.val)) (factor.map (F.qFrobenius ^ j.val))
  conjugate_nonzero_constant : ∀ i : Fin (extensionDegree n),
    (factor.map (F.qFrobenius ^ i.val)).coeff 0 ≠ 0
  conjugate_away_from_branch : ∀ i : Fin (extensionDegree n),
    IsCoprime (factor.map (F.qFrobenius ^ i.val))
      (cubic.polynomial.map (algebraMap F.k F.J))
  sample_nonempty : (omega (auxiliaryQ p n) cubic).Nonempty
  sample_size : auxiliaryQ p n ≤
    2 * ((omega (auxiliaryQ p n) cubic).card + auxiliaryS p n) + 3
  eval_nonzero : ∀ z ∈ omega (auxiliaryQ p n) cubic,
    factor.eval (algebraMap F.k F.J z) ≠ 0

abbrev Samples {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I} (D : InterpolationInstance F) :=
  {z : F.k // z ∈ omega (auxiliaryQ p n) D.cubic}

/-- A rational x-coordinate map together with its actual group map. -/
structure RationalPointMap {K : Type} [Field K] [DecidableEq K]
    (E E' : CubicModel K) (degree : Nat) where
  numerator : Polynomial K
  denominator : Polynomial K
  coprime : IsCoprime numerator denominator
  rational_degree : max numerator.natDegree denominator.natDegree = degree
  map : E.Point →+ E'.Point
  coordinates : ∀ U : E.Point, ∀ x : K, pointX U = some x →
    denominator.eval x ≠ 0 →
      pointX (map U) = some (numerator.eval x / denominator.eval x)

/-- Finite-curve, Lang-fiber and quotient data common to both geometric branches. -/
structure CurveCore {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (F : Fiber p n I) where
  E : CubicModel F.k
  E_separable : E.polynomial.Separable
  E_ordinary : E.Ordinary p
  m : Nat
  point_count : Nat.card E.Point = m
  count_lower : auxiliaryQ p n < m
  count_upper : m ≤ auxiliaryQ p n + 16 * extensionDegree n
  cyclic_generator : ∃ G : E.Point, addOrderOf G = m
  two_torsion_floor : Nat.card {U : E.Point // 2 • U = 0} = 2
  Q : E.Point
  Q_order : addOrderOf Q = extensionDegree n
  E1 : CubicModel F.k
  E1_separable : E1.polynomial.Separable
  E1_ordinary : E1.Ordinary p
  quotient : RationalPointMap E E1 (extensionDegree n)
  quotient_kernel : ∀ U, quotient.map U = 0 ↔ ∃ j : Nat, U = j • Q
  quotient_count : Nat.card E1.Point = m
  Rstar : E1.Point
  coset_index : E1.Point →+ ZMod (extensionDegree n)
  coset_surjective : Function.Surjective coset_index
  coset_kernel : ∀ U, coset_index U = 0 ↔ U ∈ quotient.map.range
  Rstar_index : coset_index Rstar = 1
  eta : F.k
  eta_nonzero : eta ≠ 0
  eta_nonsquare : ¬ ∃ y : F.k, y ^ 2 = eta
  twist_map : (E.twist eta).Point →+ (E1.twist eta).Point
  twist_map_coordinates : ∀ U : (E.twist eta).Point, ∀ x : F.k,
    twistX E eta U = some x → quotient.denominator.eval x ≠ 0 →
      twistX E1 eta (twist_map U) =
        some (quotient.numerator.eval x / quotient.denominator.eval x)
  twist_count : Nat.card (E.twist eta).Point = 2 * (auxiliaryQ p n + 1) - m
  quotient_twist_count : Nat.card (E1.twist eta).Point = 2 * (auxiliaryQ p n + 1) - m
  T0_odd : Odd (Nat.card (twoImage (E1.twist eta).Point))
  b : (E1.twist eta).Point
  b_nonzero : b ≠ 0
  b_two_torsion : 2 • b = 0
  b_outside_T0 : b ∉ twoImage (E1.twist eta).Point
  inclusion : E.Point →+ (E.map (algebraMap F.k F.J)).Point
  inclusion_x : ∀ U, pointX (inclusion U) = (pointX U).map (algebraMap F.k F.J)
  inclusion_y : ∀ U, pointY (inclusion U) = (pointY U).map (algebraMap F.k F.J)
  inclusion1 : E1.Point →+ (E1.map (algebraMap F.k F.J)).Point
  inclusion1_x : ∀ U, pointX (inclusion1 U) = (pointX U).map (algebraMap F.k F.J)
  inclusion1_y : ∀ U, pointY (inclusion1 U) = (pointY U).map (algebraMap F.k F.J)
  quotientJ : RationalPointMap (E.map (algebraMap F.k F.J))
    (E1.map (algebraMap F.k F.J)) (extensionDegree n)
  quotientJ_numerator : quotientJ.numerator = quotient.numerator.map (algebraMap F.k F.J)
  quotientJ_denominator : quotientJ.denominator = quotient.denominator.map (algebraMap F.k F.J)
  quotient_commutes : ∀ U, quotientJ.map (inclusion U) = inclusion1 (quotient.map U)
  inclusionExt : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K],
    E.Point →+ (E.map (algebraMap F.k K)).Point
  inclusionExt_x : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K] (U : E.Point),
    pointX (inclusionExt K U) = (pointX U).map (algebraMap F.k K)
  inclusionExt_y : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K] (U : E.Point),
    pointY (inclusionExt K U) = (pointY U).map (algebraMap F.k K)
  inclusion1Ext : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K],
    E1.Point →+ (E1.map (algebraMap F.k K)).Point
  inclusion1Ext_x : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K] (U : E1.Point),
    pointX (inclusion1Ext K U) = (pointX U).map (algebraMap F.k K)
  inclusion1Ext_y : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K] (U : E1.Point),
    pointY (inclusion1Ext K U) = (pointY U).map (algebraMap F.k K)
  quotientExt : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K],
    RationalPointMap (E.map (algebraMap F.k K))
      (E1.map (algebraMap F.k K)) (extensionDegree n)
  quotientExt_numerator : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K],
    (quotientExt K).numerator = quotient.numerator.map (algebraMap F.k K)
  quotientExt_denominator : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K],
    (quotientExt K).denominator = quotient.denominator.map (algebraMap F.k K)
  quotientExt_commutes : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K] (U : E.Point),
    (quotientExt K).map (inclusionExt K U) = inclusion1Ext K (quotient.map U)
  quotientExt_kernel : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F.k K]
    (U : (E.map (algebraMap F.k K)).Point),
      (quotientExt K).map U = 0 ↔ ∃ j : Nat, U = j • inclusionExt K Q
  alpha : F.J
  beta : F.J
  lang_point_nonsingular : (E.map (algebraMap F.k F.J)).curve.toAffine.Nonsingular alpha beta
  QJ : (E.map (algebraMap F.k F.J)).curve.toAffine.Point
  QJ_order : addOrderOf QJ = extensionDegree n
  QJ_inclusion : QJ = inclusion Q
  frobenius_nonsingular : (E.map (algebraMap F.k F.J)).curve.toAffine.Nonsingular
    (alpha ^ auxiliaryQ p n) (beta ^ auxiliaryQ p n)
  lang_relation :
    WeierstrassCurve.Affine.Point.some (alpha ^ auxiliaryQ p n) (beta ^ auxiliaryQ p n)
      frobenius_nonsingular =
    WeierstrassCurve.Affine.Point.some alpha beta lang_point_nonsingular + QJ
  Rstar_fiber : quotientJ.map
    (WeierstrassCurve.Affine.Point.some alpha beta lang_point_nonsingular) = inclusion1 Rstar
  alpha_degree : ∀ i : Nat, alpha ^ (auxiliaryQ p n ^ i) = alpha ↔ extensionDegree n ∣ i

structure FullTwistData {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I}
    (C : CurveCore F) (D : InterpolationInstance F) where
  condition : ¬ 4 ∣ n
  degree_parity : extensionDegree n % 4 = 2
  point_count_parity : C.m % 4 = 2
  cubic_eq : D.cubic = C.E
  factor_eq : D.factor = X - Polynomial.C C.alpha
  twist_image : C.twist_map.range = twoImage (C.E1.twist C.eta).Point

structure VolcanoData {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I}
    (C : CurveCore F) (D : InterpolationInstance F) where
  condition : 4 ∣ n
  count_divisible : 8 * extensionDegree n ∣ C.m
  quotient_two_torsion_split : Nat.card {U : C.E1.Point // 2 • U = 0} = 4
  twist_two_torsion_split : Nat.card {U : (C.E1.twist C.eta).Point // 2 • U = 0} = 4
  Z0 : C.E.Point
  Z0_nonzero : Z0 ≠ 0
  Z0_order : addOrderOf Z0 = 2
  tilde : CubicModel F.k
  tilde_separable : tilde.polynomial.Separable
  tilde_ordinary : tilde.Ordinary p
  tilde_two_torsion_split : Nat.card {U : tilde.Point // 2 • U = 0} = 4
  psi : RationalPointMap C.E tilde 2
  dual : RationalPointMap tilde C.E 2
  psi_kernel : ∀ U, psi.map U = 0 ↔ U = 0 ∨ U = Z0
  dual_after_psi : ∀ U, dual.map (psi.map U) = 2 • U
  psi_after_dual : ∀ U, psi.map (dual.map U) = 2 • U
  dual_twist : (tilde.twist C.eta).Point →+ (C.E.twist C.eta).Point
  dual_twist_image : dual_twist.range = twoImage (C.E.twist C.eta).Point
  dual_twist_coordinates : ∀ U : (tilde.twist C.eta).Point, ∀ x : F.k,
    twistX tilde C.eta U = some x → dual.denominator.eval x ≠ 0 →
      twistX C.E C.eta (dual_twist U) =
        some (dual.numerator.eval x / dual.denominator.eval x)
  Z0_twist : (C.E.twist C.eta).Point
  Z0_twist_nonzero : Z0_twist ≠ 0
  Z0_twist_two_torsion : 2 • Z0_twist = 0
  Z0_twist_in_twoImage : Z0_twist ∈ twoImage (C.E.twist C.eta).Point
  twist_twoImage_kernel : ∀ U ∈ twoImage (C.E.twist C.eta).Point,
    C.twist_map U = 0 ↔ U = 0 ∨ U = Z0_twist
  twist_twoImage_range : ∀ U ∈ twoImage (C.E.twist C.eta).Point,
    C.twist_map U ∈ twoImage (C.E1.twist C.eta).Point
  t0 : F.k
  p2 : F.k
  p1 : F.k
  p0 : F.k
  p2_nonzero : p2 ≠ 0
  numerator_eq : dual.numerator = Polynomial.C p2 * X ^ 2 + Polynomial.C p1 * X + Polynomial.C p0
  denominator_eq : dual.denominator = X - Polynomial.C t0
  numerator_at_t0 : dual.numerator.eval t0 ≠ 0
  cubic_eq : D.cubic = tilde
  factor_eq : D.factor = X ^ 2 +
    Polynomial.C ((algebraMap F.k F.J p1 - C.alpha) / algebraMap F.k F.J p2) * X +
    Polynomial.C ((algebraMap F.k F.J p0 + C.alpha * algebraMap F.k F.J t0) /
      algebraMap F.k F.J p2)
  denominator_cancelled : auxiliaryQ p n - 1 ∣ fiberGroupSize p n / roughPart p n

inductive GeometricBranch {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} {F : Fiber p n I}
    (C : CurveCore F) (D : InterpolationInstance F) where
  | full (data : FullTwistData C D)
  | volcano (data : VolcanoData C D)

/-- The raw circle table and the interpolator share this exact pullback. -/
structure CurvePackage {p n : Nat} [NeZero p] {f g h : Word p}
    (I : FieldModel p n f g h) where
  fiber : Fiber p n I
  core : CurveCore fiber
  interpolation : InterpolationInstance fiber
  branch : GeometricBranch core interpolation
  rawSamples : Finset fiber.k
  rawSamples_description : ∀ z, z ∈ rawSamples ↔
    z ∈ omega (auxiliaryQ p n) core.E ∧
      (4 ∣ n → ∃ U : (core.E.twist core.eta).Point,
        U ∈ twoImage (core.E.twist core.eta).Point ∧ twistX core.E core.eta U = some z)
  rawBase : {z : fiber.k // z ∈ rawSamples}
  alpha_away : ∀ z ∈ rawSamples, core.alpha - algebraMap fiber.k fiber.J z ≠ 0
  pullback : Samples interpolation → {z : fiber.k // z ∈ rawSamples}
  pullback_surjective : Function.Surjective pullback
  sampleBase : Samples interpolation
  pullback_base : pullback sampleBase = rawBase
  pullback_power : ∀ a : Nat, a < roughPart p n → ∀ z : Samples interpolation,
    ((core.alpha - algebraMap fiber.k fiber.J (pullback z).val) /
      (core.alpha - algebraMap fiber.k fiber.J rawBase.val)) ^
        ((fiberGroupSize p n / roughPart p n) * a) =
    (interpolation.factor.eval (algebraMap fiber.k fiber.J z.val) /
      interpolation.factor.eval (algebraMap fiber.k fiber.J sampleBase.val)) ^
        ((fiberGroupSize p n / roughPart p n) * a)

abbrev RawSamples {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (G : CurvePackage I) :=
  {z : G.fiber.k // z ∈ G.rawSamples}

def rawRatio {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (G : CurvePackage I) (z : RawSamples G) : G.fiber.Jˣ :=
  Units.mk0 ((G.core.alpha - algebraMap G.fiber.k G.fiber.J z.val) /
    (G.core.alpha - algebraMap G.fiber.k G.fiber.J G.rawBase.val))
    (div_ne_zero (G.alpha_away _ z.property) (G.alpha_away _ G.rawBase.property))

end
end FixedDLP
