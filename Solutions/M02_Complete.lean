import Definitions.Def_FixedDLP_SpecBridge
import Solutions.M02_Algebra

namespace FixedDLP.Prove2Me

open FixedDLP FixedPrimeDLP

set_option linter.unusedVariables false in
theorem m02_impl (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) : AlgebraicBridge p := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n f g h
    change FixedPrimeDLP.Valid n f g h ↔ MathValid n f g h
    constructor
    · intro hv
      exact FixedDLP.valid_iff_mathValid (p := p) hp hv.1 f g h |>.mp hv
    · intro hv
      exact FixedDLP.valid_iff_mathValid (p := p) hp hv.1 f g h |>.mpr hv
  · intro f g j h
    exact FixedDLP.eqmod_iff_poly_dvd f g h j
  · intro n f g h hv
    exact ⟨FixedDLP.adjoinRootModel hp hv⟩

end FixedDLP.Prove2Me
