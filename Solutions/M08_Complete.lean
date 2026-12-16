import Theorems.Thm_M07_SmoothCofactorGroupAssembly
import Solutions.M08_BasePTapeCompiler
import Solutions.M08_InputAndSmoothProg
import Solutions.M08c_FieldsAndRoots
import Solutions.M08c2_VeluAndPackage
import Solutions.M08c_Pipeline
import Solutions.M08_CenteredBridge
import Solutions.M05b_SectionWeights

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP

noncomputable section

private theorem oddCoordinates_correct_for {p : Nat} [NeZero p]
    (A : OddIngredients p) {n : Nat} {f g h : Word p}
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

private theorem oddFieldSolver_correct_for {p : Nat} [NeZero p]
    (A : OddIngredients p) {n : Nat} {f g h : Word p}
    (I : FieldModel p n f g h) (hn : 0 < n) :
    GroupCorrect I.gUnit I.hUnit (oddFieldSolver A I hn) := by
  let P := (A.schedule n hn).1
  exact m07_smooth_cofactor_group_assembly P I (solveSmooth P I) _
    (oddCoordinates_correct_for A I P)

private theorem oddValidSolver_correct_for {p : Nat} [NeZero p]
    (A : OddIngredients p) (x : RawInput p) (hx : x.Valid) :
    MathAnswer x.f x.g x.h (encodeResult (oddValidSolver A x hx)) := by
  have valid := (A.bridge.1 x.n x.f x.g x.h).mp hx
  let I := Classical.choice (A.bridge.2.2 x.n x.f x.g x.h valid)
  exact field_result_answer I _ (oddFieldSolver_correct_for A I valid.1)

private theorem oddMathSolver_correct_for {p : Nat} [NeZero p]
    (A : OddIngredients p) (w : Word p) :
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
    exact oddValidSolver_correct_for A ⟨n, f, g, h⟩ hx

/-- Polynomial-time `TM0` realization of `oddMathSolver p A` for any `A : OddIngredients p`. -/
theorem m08_impl (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hodd : Odd p)
    (A : OddIngredients p) :
    TMRealizes p (oddMathSolver p A) := by
  obtain ⟨FR⟩ := sol_m08c1_fields_and_roots p hp hp3 A
  obtain ⟨EP⟩ := sol_m08c2a_exec_package p hp hp3 A FR
  have hCentered : ∀ (x : RoughInput p) (G : CurvePackage (FR.base.model x)),
      CenteredCircleTableExists G := by
    intro x G
    have hmv : MathValid x.val.n x.val.f x.val.g x.val.h :=
      (A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property.1
    have hn : 0 < x.val.n := hmv.1
    have hL : 1 < roughPart p x.val.n := x.property.2
    let P := (A.schedule x.val.n hn).1
    obtain ⟨U_lift⟩ := (A.schedule x.val.n hn).2 hL
    have hn2 : 2 ≤ x.val.n := by
      by_contra hlt
      have h4 : x.val.n ≤ 4 := by omega
      rw [P.small_degree_smooth h4] at hL
      omega
    obtain ⟨dec⟩ := (A.recovery hn (FR.base.model x) P G.fiber G.interpolation).2
    exact sol_centered_circle_table_exists p hp hp3 hn (FR.base.model x) P hL U_lift G
      (fun AP => sol_m05b_algebraic_true_solution hp hp3 hn2 P G AP dec)
  obtain ⟨C⟩ := sol_m08c2b_pipeline_of_exec p hp hp3 A FR EP hCentered
  obtain ⟨solver, hP, hCorr⟩ := sol_m08b_total_solver_prog p hp hp3 hodd A C
  have hEq : oddMathSolver p A = solver := by
    funext w
    exact sol_m08a_correct_unique p A.bridge w (oddMathSolver p A w) (solver w)
      (oddMathSolver_correct_for A w) (hCorr w)
  rw [hEq]
  exact sol_m08a_tmRealizes_of_binaryPT p solver hP

#print axioms m08_impl

end

end FixedDLP.Prove2Me
