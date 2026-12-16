import Definitions.Def_FixedDLP_CurveAndVolcano
import Solutions.M04_Arithmetic
import Solutions.M04_Fiber

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP

noncomputable section

/-- Leaf M04a output: ordinary cyclic floor curve over `F.k` with Waterhouse parity,
nonsquare `eta`, quadratic-twist point-count sum, and Hasse lower bound on `omega`. -/
structure FloorCurveData {p n : Nat} [NeZero p] {f g h : Word p}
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
  parity_not_four : ¬ 4 ∣ n → extensionDegree n % 4 = 2 ∧ m % 4 = 2
  parity_four : 4 ∣ n → 8 * extensionDegree n ∣ m
  eta : F.k
  eta_nonzero : eta ≠ 0
  eta_nonsquare : ¬ ∃ y : F.k, y ^ 2 = eta
  twist_point_count : ∀ (E' : CubicModel F.k), E'.polynomial.Separable →
    Nat.card (E'.twist eta).Point + Nat.card E'.Point = 2 * (auxiliaryQ p n + 1)
  omega_lower_bound : ∀ (E' : CubicModel F.k), E'.polynomial.Separable →
    auxiliaryQ p n ≤ 2 * ((omega (auxiliaryQ p n) E').card + auxiliaryS p n) + 3
  omega_nonempty : ∀ (E' : CubicModel F.k), E'.polynomial.Separable →
    (omega (auxiliaryQ p n) E').Nonempty

/-- Leaf M04b output: `CurveCore F` together with the `4 ∣ n` two-torsion split
on the degree-`d` quotient curve `E1` and its quadratic twist, plus explicit
kernel characterization of `core.twist_map` on `(core.E.twist core.eta).Point`. -/
structure CoreAndSplitData {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (F : Fiber p n I) (FC : FloorCurveData F) where
  core : CurveCore F
  core_E : core.E = FC.E
  core_m : core.m = FC.m
  core_eta : core.eta = FC.eta
  Z0_twist : (core.E.twist core.eta).Point
  Z0_twist_nonzero : Z0_twist ≠ 0
  Z0_twist_two_torsion : 2 • Z0_twist = 0
  twist_map_kernel : ∀ U : (core.E.twist core.eta).Point,
    core.twist_map U = 0 ↔ U = 0 ∨ U = Z0_twist
  volcano_E1_split : 4 ∣ n → Nat.card {U : core.E1.Point // 2 • U = 0} = 4
  volcano_twist_split : 4 ∣ n → Nat.card {U : (core.E1.twist core.eta).Point // 2 • U = 0} = 4

end

end FixedDLP.Prove2Me
