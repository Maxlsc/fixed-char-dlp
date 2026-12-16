import Solutions.M05_Presentation
import Solutions.M05b_SectionWeights
import Solutions.M05_SecantGram
import Solutions.M08_CenteredBridge
import Solutions.M06_Complete

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP

theorem m05_impl (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (U : PrecisionLift p n) (G : CurvePackage I) :
    Nonempty (CircleTable G) := by
  have hn2 : 2 ≤ n := by
    by_contra h
    have h4 : n ≤ 4 := by omega
    rw [P.small_degree_smooth h4] at hL
    omega
  obtain ⟨AP⟩ := sol_m05a_algebraic_presentation p hp hp3 hn I P hL G
  obtain ⟨dec⟩ := (m06_impl p hp hp3 hn I P G.fiber G.interpolation).2
  obtain ⟨TS⟩ := sol_m05b_algebraic_true_solution hp hp3 hn2 P G AP dec
  obtain ⟨Sec⟩ := sol_m05c_secant_gram p hp hp3 hn I P hL U G AP.bp
  exact ⟨circleTableOfAlgebraic AP TS Sec⟩

#print axioms m05_impl

end FixedDLP.Prove2Me
