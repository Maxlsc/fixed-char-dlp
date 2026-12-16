import Solutions.M04_Interface
import Solutions.M04c_Assembly

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP

-- Keep the milestone signature. P already gives hp, hp3 and hn, and the
-- Frobenius argument needs only the unconditional bound 4 ≤ extensionDegree n.
set_option linter.unusedVariables false in
/-- Assemble the linear or quadratic interpolation domain and its raw sample table
from the floor curve and the Lang fiber with quotient data. -/
theorem sol_m04c_package_of_core (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (F : Fiber p n I) (FC : FloorCurveData F) (CS : CoreAndSplitData F FC) :
    Nonempty (CurvePackage I) := by
  by_cases h4 : 4 ∣ n
  · exact M04c.volcano_package P FC CS h4
  · exact M04c.full_package P FC CS h4

#print axioms sol_m04c_package_of_core

end FixedDLP.Prove2Me
