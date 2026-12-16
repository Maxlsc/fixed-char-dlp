import Definitions.Def_FixedDLP_CurveAndVolcano
import Solutions.M04_Fiber
import Solutions.M04_FloorCurve
import Solutions.M04_CoreAndSplit
import Solutions.M04_PackageAssembly

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP

theorem m04_impl (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n) :
    Nonempty (CurvePackage I) := by
  let F := m04_fiber hp I P
  obtain ⟨FC⟩ := sol_m04a_floor_curve p hp hp3 hn I P hL F
  obtain ⟨CS⟩ := sol_m04b_core_and_split p hp hp3 hn I P hL F FC
  exact sol_m04c_package_of_core p hp hp3 hn I P hL F FC CS

end FixedDLP.Prove2Me
