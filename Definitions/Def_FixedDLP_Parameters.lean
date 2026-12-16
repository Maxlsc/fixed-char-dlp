import Definitions.Def_FixedDLP_SpecBridge
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Units

/-! All numerical choices have a fixed total denotation. No solver or machine is
assumed in the parameter interface. Full prime powers enter the smooth part. -/
namespace FixedDLP

open scoped BigOperators

def extensionDegree (n : Nat) : Nat := max 4 (Nat.lcm 2 n)
def factorDegree (n : Nat) : Nat := if 4 ∣ n then 2 else 1

def multiplicityParameter (n : Nat) : Nat := 2 * factorDegree n * extensionDegree n

/-- Both the Hasse-shift bound and the two-Frobenius-graph bound are available. -/
def interpolationThreshold (p n : Nat) : Nat :=
  max (8 * multiplicityParameter n + 40) ((4 * multiplicityParameter n + 16) * p)

def auxiliaryExponent (p n : Nat) : Nat :=
  max 2 (Nat.log p (interpolationThreshold p n) + 1)

def auxiliaryS (p n : Nat) : Nat := p ^ auxiliaryExponent p n
def auxiliaryQ (p n : Nat) : Nat := auxiliaryS p n ^ 2
def groupSize (p n : Nat) : Nat := p ^ n - 1
def fiberGroupSize (p n : Nat) : Nat := auxiliaryQ p n ^ extensionDegree n - 1

def smoothPart (N bound : Nat) : Nat :=
  ∏ r ∈ Finset.range (bound + 1), r ^ N.factorization r

def S0 (p n : Nat) : Nat := smoothPart (groupSize p n) (2 * auxiliaryQ p n)
def roughPart (p n : Nat) : Nat := groupSize p n / S0 p n

def PrimeDivisorsAtMost (bound x : Nat) : Prop :=
  ∀ r : Nat, Nat.Prime r → r ∣ x → r ≤ bound

def PrimeDivisorsAbove (bound x : Nat) : Prop :=
  ∀ r : Nat, Nat.Prime r → r ∣ x → bound < r

/-- Arithmetic facts about the specified schedule, rather than alternative choices. -/
structure ParameterFacts (p n : Nat) : Prop where
  prime : Nat.Prime p
  odd_characteristic : 3 ≤ p
  degree_pos : 0 < n
  n_dvd_d : n ∣ extensionDegree n
  d_even : 2 ∣ extensionDegree n
  s_large : interpolationThreshold p n ≤ auxiliaryS p n
  s_upper : auxiliaryS p n ≤ p ^ 2 * (interpolationThreshold p n + 1)
  size_pos : 0 < groupSize p n
  smooth_pos : 0 < S0 p n
  rough_pos : 0 < roughPart p n
  factorization : groupSize p n = S0 p n * roughPart p n
  smooth : PrimeDivisorsAtMost (2 * auxiliaryQ p n) (S0 p n)
  rough : PrimeDivisorsAbove (2 * auxiliaryQ p n) (roughPart p n)
  coprime : Nat.Coprime (S0 p n) (roughPart p n)
  denominator_coprime : Nat.Coprime (roughPart p n)
    (2 * auxiliaryQ p n * (auxiliaryQ p n ^ 2 - 1))
  rough_dvd_fiber : roughPart p n ∣ fiberGroupSize p n
  rough_dvd_s_power : roughPart p n ∣ auxiliaryS p n ^ extensionDegree n - 1
  lift_coprime : Nat.Coprime (roughPart p n)
    (extensionDegree n * auxiliaryS p n *
      ((auxiliaryS p n ^ extensionDegree n - 1) / roughPart p n))
  small_degree_smooth : n ≤ 4 → roughPart p n = 1
  full_branch_parity : 1 < roughPart p n → ¬ 4 ∣ n → extensionDegree n % 4 = 2
  volcano_branch_parity : 4 ∣ n → 4 ∣ extensionDegree n

/-- The square-root congruence is modulo L. Its nonzero first-order defect is
measured modulo L². Keeping these two precisions separate is essential. -/
structure PrecisionLift (p n : Nat) where
  u : (ZMod (roughPart p n ^ 2))ˣ
  reduction : (u : ZMod (roughPart p n ^ 2)).val % roughPart p n =
    auxiliaryS p n % roughPart p n
  square_mod_L : ((u : ZMod (roughPart p n ^ 2)).val ^ 2) % roughPart p n =
    auxiliaryQ p n % roughPart p n
  root : u ^ extensionDegree n = 1
  defectUnit : (ZMod (roughPart p n ^ 2))ˣ
  defect : (auxiliaryQ p n : ZMod (roughPart p n ^ 2)) -
    (u : ZMod (roughPart p n ^ 2)) ^ 2 =
      (roughPart p n : ZMod (roughPart p n ^ 2)) *
        (defectUnit : ZMod (roughPart p n ^ 2))
  opposite_defect : IsUnit ((auxiliaryQ p n : ZMod (roughPart p n ^ 2)) -
    ((u⁻¹ : (ZMod (roughPart p n ^ 2))ˣ) : ZMod (roughPart p n ^ 2)) ^ 2)

theorem extensionDegree_ge_four (n : Nat) : 4 ≤ extensionDegree n :=
  Nat.le_max_left _ _

theorem auxiliaryExponent_ge_two (p n : Nat) : 2 ≤ auxiliaryExponent p n :=
  Nat.le_max_left _ _

theorem factorDegree_cases (n : Nat) : factorDegree n = 1 ∨ factorDegree n = 2 := by
  unfold factorDegree
  split <;> simp

theorem auxiliaryS_pos {p n : Nat} (hp : Nat.Prime p) : 0 < auxiliaryS p n :=
  Nat.pow_pos hp.pos

theorem auxiliaryQ_pos {p n : Nat} (hp : Nat.Prime p) : 0 < auxiliaryQ p n :=
  Nat.pow_pos (auxiliaryS_pos hp)

/-- Cancellation is valid for composite L and includes L = 1. -/
theorem denominator_cancellation (q d L : Nat)
    (hc : Nat.Coprime L (q - 1)) (hL : L ∣ q ^ d - 1) :
    q - 1 ∣ (q ^ d - 1) / L := by
  have hdiv : q - 1 ∣ q ^ d - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow q 1 d
  have hm : L * ((q ^ d - 1) / L) = q ^ d - 1 := Nat.mul_div_cancel' hL
  exact hc.symm.dvd_of_dvd_mul_left (hm.symm ▸ hdiv)

end FixedDLP
