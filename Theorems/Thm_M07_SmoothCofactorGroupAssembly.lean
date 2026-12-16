import Definitions.Def_FixedDLP_Algorithm

namespace FixedDLP.Prove2Me

open FixedPrimeDLP

/-- No generator or subgroup membership premise is needed for either input. -/
theorem m07_smooth_cofactor_group_assembly {p n : Nat} [NeZero p] {f g h : Word p}
    (P : ParameterFacts p n) (I : FieldModel p n f g h) (s : SmoothPartDLP I)
    (xy : Option (Nat × Nat)) (hxy : CoordinatesCorrect I xy) :
    GroupCorrect I.gUnit I.hUnit (assemble P s xy) := by
  cases hxy with
  | trivial hL =>
    simpa only [assemble, hL, pow_one] using s.correct
  | recovered hL C κ ha hb =>
    subst_vars
    exact mergeResults_correct P.coprime s.correct
      (scaledProjection_correct C κ I.gUnit I.hUnit P.rough_pos) _

#print axioms m07_smooth_cofactor_group_assembly

end FixedDLP.Prove2Me
