import Theorems.Thm_M07_SmoothCofactorGroupAssembly
import Theorems.Thm_M08_OddTM0PolynomialTimeRealization

namespace FixedDLP.Prove2Me

open FixedPrimeDLP

variable {p : Nat} [NeZero p]

/-- A single table and a single decoder serve both units. The two invocations
of recoveredCoordinate_eq include the strict exponent bound and exact division. -/
theorem oddCoordinates_correct (A : OddIngredients p) {n : Nat} {f g h : Word p}
    (I : FieldModel p n f g h) (P : ParameterFacts p n) :
    CoordinatesCorrect I (oddCoordinates A I P) := by
  unfold oddCoordinates
  split
  · exact .trivial ‹_›
  · rename_i hL
    have hbig : 1 < roughPart p n := lt_of_le_of_ne P.rough_pos (Ne.symm hL)
    let U := Classical.choice ((A.schedule n P.degree_pos).2 hbig)
    let G := Classical.choice (A.curve P.degree_pos I P hbig)
    let T := Classical.choice (A.circle P.degree_pos I P hbig U G)
    let D := Classical.choice (A.recovery P.degree_pos I P G.fiber G.interpolation).2
    exact .recovered hbig T.coordinates T.kappa
      (recoveredCoordinate_eq P hbig T D I.gUnit) (recoveredCoordinate_eq P hbig T D I.hUnit)

theorem oddFieldSolver_correct (A : OddIngredients p) {n : Nat} {f g h : Word p}
    (I : FieldModel p n f g h) (hn : 0 < n) :
    GroupCorrect I.gUnit I.hUnit (oddFieldSolver A I hn) := by
  let P := (A.schedule n hn).1
  exact m07_smooth_cofactor_group_assembly P I (solveSmooth P I) _
    (oddCoordinates_correct A I P)

theorem oddValidSolver_correct (A : OddIngredients p) (x : RawInput p) (hx : x.Valid) :
    MathAnswer x.f x.g x.h (encodeResult (oddValidSolver A x hx)) := by
  have valid := (A.bridge.1 x.n x.f x.g x.h).mp hx
  let I := Classical.choice (A.bridge.2.2 x.n x.f x.g x.h valid)
  exact field_result_answer I _ (oddFieldSolver_correct A I valid.1)

/-- Separate the parser from the algebra. A successful parse is uniquely
determined by the lengths of any valid decomposition of the same word. -/
theorem oddMathSolver_correct (A : OddIngredients p) (w : Word p) :
    FixedPrimeDLP.Correct w (oddMathSolver p A w) := by
  apply (mathCorrect_iff_spec A.bridge w _).mp
  have complete (n : Nat) (f g h : Word p) (hv : MathValid n f g h) (hw : w = f ++ g ++ h) :
      decode w = some ⟨n, f, g, h⟩ :=
    decode_complete ⟨n, f, g, h⟩ ((A.bridge.1 _ _ _ _).mpr hv) hw
  unfold oddMathSolver
  split
  · rename_i hd
    have invalid : ¬ ∃ n f g h, MathValid n f g h ∧ w = f ++ g ++ h := by
      rintro ⟨n, f, g, h, hv, hw⟩
      have contra := complete n f g h hv hw
      rw [hd] at contra
      contradiction
    exact ⟨iff_of_true rfl invalid, fun n f g h hv hw =>
      (invalid ⟨n, f, g, h, hv, hw⟩).elim⟩
  · rename_i x hd
    obtain ⟨hx, hw⟩ := decode_sound hd
    refine ⟨iff_of_false (encodeResult_ne_rejection _) (fun hn =>
      hn ⟨x.n, x.f, x.g, x.h, (A.bridge.1 _ _ _ _).mp hx, hw⟩), ?_⟩
    intro n f g h hv heq
    have hinput := Option.some.inj (hd.symm.trans (complete n f g h hv heq))
    subst x
    exact oddValidSolver_correct A ⟨n, f, g, h⟩ hx

theorem sol_odd_solver_correctness (p : Nat) [NeZero p] (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    ∀ w : Word p, FixedPrimeDLP.Correct w (oddMathSolver p (oddIngredients p hp hp3) w) :=
  oddMathSolver_correct (oddIngredients p hp hp3)

#print axioms oddMathSolver_correct

end FixedDLP.Prove2Me
