import Solutions.M08c_Interface
import Solutions.M08c1_Ambient

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP
open M08c1

theorem sol_m08c1_fields_and_roots (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (A : OddIngredients p) :
    Nonempty (FieldsAndRootsPackage p) := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨base A hp3, ?_⟩
  intro cs hc hm hd hi
  let N := fun x => normalized (cs x) (hm x) (hd x) (hi x)
  exact ⟨ambient A hp3 cs N (normalizedP (programs A) cs hc hm hd hi)
    (fun x => normalized_poly (cs x) (hm x) (hd x) (hi x))⟩

#print axioms sol_m08c1_fields_and_roots

end FixedDLP.Prove2Me
