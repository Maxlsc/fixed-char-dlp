import Definitions.Def_FixedDLP_CircleAndRecovery
import Solutions.M06_Complete

namespace FixedDLP.Prove2Me

open FixedPrimeDLP

theorem m06_odd_kummer_two_round_recovery (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n)
    (F : Fiber p n I) (D : InterpolationInstance F) :
    MultiplicityEstimate D ∧ Nonempty (TwoRoundDecoder D) :=
  m06_impl p hp hp3 hn I P F D

end FixedDLP.Prove2Me
