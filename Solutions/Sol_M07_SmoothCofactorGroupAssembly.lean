import Definitions.Def_P2M_Util
import Theorems.Thm_M07_SmoothCofactorGroupAssembly

namespace FixedDLP.Prove2Me

open FixedPrimeDLP

theorem sol_m07_smooth_cofactor_group_assembly {p n : Nat} [NeZero p] {f g h : Word p}
    (P : ParameterFacts p n) (I : FieldModel p n f g h) (s : SmoothPartDLP I)
    (xy : Option (Nat × Nat)) (hxy : CoordinatesCorrect I xy) :
    GroupCorrect I.gUnit I.hUnit (assemble P s xy) :=
  m07_smooth_cofactor_group_assembly P I s xy hxy

end FixedDLP.Prove2Me

#p2m_type_eq FixedDLP.Prove2Me.m07_smooth_cofactor_group_assembly FixedDLP.Prove2Me.sol_m07_smooth_cofactor_group_assembly
#print axioms FixedDLP.Prove2Me.sol_m07_smooth_cofactor_group_assembly
