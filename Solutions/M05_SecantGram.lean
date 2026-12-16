import Solutions.M05_Interface
import Solutions.M05c_Proportional

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP
open FixedDLP.Prove2Me.M05c
open scoped BigOperators

theorem sol_m05c_secant_gram (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (U : PrecisionLift p n) (G : CurvePackage I)
    (BP : BilinearQuarticPresentation G) :
    Nonempty (SecantGramCertificate BP.pres) := by
  let C := BP.pres
  let matrices : T0Nonzero G → Option C.k2 → Matrix (Fin 2) (Fin 2) G.fiber.k :=
    fun r x => Matrix.of fun i j => ∑ l : Fin 4, BP.planeCoeffs r i j l * BP.segre x l
  have ht : 0 < roughPart p n := P.rough_pos
  letI : NeZero (roughPart p n) := ⟨ht.ne'⟩
  refine ⟨{
    lift := U
    matrices := matrices
    interior_invertible := ?_
    interior_graph := ?_
    polar_symmetry := ?_
    determinant_symmetry := ?_
    discriminant_symmetry := ?_
    gram_symmetry := ?_
    character_orthogonality := ?_
    norm_unit := ?_
    proportional_solutions := ?_
  }⟩
  · intro r x hx
    exact BP.interior_det_nonzero r x hx
  · intro r D E x hx
    have he := BP.plane_bilinear_eval r D E x
    change ((BP.pres.planes r D E).evalSegre (auxiliaryQ p n) x
        (x.map (fun z => z ^ auxiliaryQ p n)) = _) ↔ _
    rw [he]
    constructor
    · intro hval
      have hraw :
          (∑ i : Fin 2, ∑ j : Fin 2,
            p1Coordinates D i * (∑ l : Fin 4,
              BP.planeCoeffs r i j l * BP.segre x l) * p1Coordinates E j) = 0 := by
        apply (algebraMap G.fiber.k C.k2).injective
        simpa using hval
      simpa [matrices] using hraw
    · intro hsum
      have hm := congrArg (algebraMap G.fiber.k C.k2) hsum
      simpa [matrices] using hm
  · intro r s x y
    exact polar_sym BP P r s x y
  · intro r s x y
    exact det_sym BP r s x y
  · intro r s x y
    exact disc_sym BP P r s x y
  · intro r s hrs hsn x y
    simpa [Grid.entry, wt, mat, Fintype.sum_prod_type, mul_assoc, mul_left_comm,
      mul_comm] using gram BP P r s hrs hsn x y
  · intro r x
    calc
      (∑ D : Option G.fiber.k, ∑ E : Option G.fiber.k,
          secantIncidence C r D E x * secantWeight C D E * secantPsi C U D E) =
        Grid.against (wt C) (mat C r) (psi C U) x := by
          unfold Grid.against
          rw [Fintype.sum_prod_type]
          apply Fintype.sum_congr
          intro D
          apply Fintype.sum_congr
          intro E
          simp only [wt, mat, Matrix.of_apply, psi]
          ring
      _ = 0 := orth BP P U r x
  · obtain ⟨w,hw⟩ := FixedDLP.Prove2Me.M05c.norm C U P
    refine ⟨w,?_⟩
    calc
      (∑ D : Option G.fiber.k, ∑ E : Option G.fiber.k,
        secantPsi C U D E * secantWeight C D E * secantPsi C U D E) =
          Grid.weighted (wt C) (psi C U) (psi C U) := by
        simp only [Grid.weighted, wt, psi, Fintype.sum_prod_type]
        apply Fintype.sum_congr
        intro D
        apply Fintype.sum_congr
        intro E
        ring_nf
      _ = _ := hw
  · intro v w z z'
    exact table_minor P U hL BP v w z z'

#print axioms sol_m05c_secant_gram

end FixedDLP.Prove2Me
