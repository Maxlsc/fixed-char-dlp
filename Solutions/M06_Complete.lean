import Definitions.Def_FixedDLP_CircleAndRecovery
import Solutions.M06_Multiplicity
import Solutions.M06_TwoRound

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP

theorem m06_impl (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n)
    (F : Fiber p n I) (D : InterpolationInstance F) :
    MultiplicityEstimate D ∧ Nonempty (TwoRoundDecoder D) := by
  have hm := sol_m06a_multiplicity_estimate p hp hp3 hn I P F D
  exact ⟨hm, sol_m06b_two_round_decoder p hp hp3 hn I P F D hm⟩

end FixedDLP.Prove2Me
