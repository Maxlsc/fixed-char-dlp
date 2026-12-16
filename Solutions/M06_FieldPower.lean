import Definitions.Def_FixedDLP_CircleAndRecovery

namespace FixedDLP

variable {p n : Nat} [NeZero p] {f g h : FixedPrimeDLP.Word p}
variable {I : FieldModel p n f g h} (F : Fiber p n I)

/-- The `s`-power on the quadratic finite field is an involution. -/
theorem m06_sPower_involutive (x : F.k) :
    (x ^ auxiliaryS p n) ^ auxiliaryS p n = x := by
  have hcard : auxiliaryS p n * auxiliaryS p n = Fintype.card F.k := by
    rw [F.card_k, auxiliaryQ]
    simp [Nat.pow_two]
  calc
    (x ^ auxiliaryS p n) ^ auxiliaryS p n =
        x ^ (auxiliaryS p n * auxiliaryS p n) := by rw [pow_mul]
    _ = x ^ Fintype.card F.k := by rw [hcard]
    _ = x := FiniteField.pow_card x

theorem m06_sPower_bijective :
    Function.Bijective (fun x : F.k => x ^ auxiliaryS p n) := by
  constructor
  · intro x y hxy
    have hx := congrArg (fun z : F.k => z ^ auxiliaryS p n) hxy
    simpa only [m06_sPower_involutive F] using hx
  · intro y
    refine ⟨y ^ auxiliaryS p n, ?_⟩
    exact m06_sPower_involutive F y

end FixedDLP
