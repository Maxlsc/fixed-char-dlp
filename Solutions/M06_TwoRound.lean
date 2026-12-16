import Solutions.M06b_Read

noncomputable section
namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP Polynomial M06

namespace M06

variable {p n : Nat} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I} {D : InterpolationInstance F}
  {x : ℕ}

private theorem m06_finite_nonzero_pow {K : Type} [Field K] [Fintype K]
    (x : K) (hx : x ≠ 0) : x ^ (Fintype.card K - 1) = 1 := by
  have hcard : x ^ Fintype.card K = x := FiniteField.pow_card x
  have hcardpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨x⟩
  have hmul : x * x ^ (Fintype.card K - 1) = x := by
    calc
      x * x ^ (Fintype.card K - 1) =
          x ^ (Fintype.card K - 1) * x := mul_comm _ _
      _ = x ^ ((Fintype.card K - 1) + 1) := by rw [pow_succ]
      _ = x ^ Fintype.card K := by
        congr 1
        exact Nat.sub_add_cancel (by omega)
      _ = x := hcard
  have hmul' : x * x ^ (Fintype.card K - 1) = x * 1 := by simpa [mul_one] using hmul
  exact mul_left_cancel₀ hx hmul'

private def shifted (D : InterpolationInstance F) (R : Samples D → F.J)
    (t : Nat) (z : Samples D) : F.J :=
  R z * D.factor.eval (point D z) ^ t

private theorem shift_table (D : InterpolationInstance F) (u : F.Jˣ) (t : Nat) :
    shifted D (table D x u) t = table D ((x + t) % fiberGroupSize p n) u := by
  funext z
  let a := D.factor.eval (point D z)
  have ha : a ≠ 0 := D.eval_nonzero z.val z.property
  have hp : a ^ fiberGroupSize p n = 1 := by
    rw [fiberGroupSize, ← F.card_J]
    exact m06_finite_nonzero_pow a ha
  change (u : F.J) * a^x * a^t = (u : F.J) * a^((x+t) % fiberGroupSize p n)
  rw [mul_assoc, ← pow_add]
  conv => lhs; rhs; rhs; rw [← Nat.mod_add_div (x+t) (fiberGroupSize p n)]
  rw [pow_add, pow_mul, hp, one_pow, mul_one]

private theorem second_round (P : ParameterFacts p n) (hm : MultiplicityEstimate D)
    (hx : x < fiberGroupSize p n) {u : F.Jˣ} (v : RoundPair D (table D x u)) :
    Nonempty (RoundPair D (shifted D (table D x u) (centeredShift v))) ∧
    ∀ w : RoundPair D (shifted D (table D x u) (centeredShift v)), Minimal w →
      readShiftedExponent w = (x + centeredShift v) % fiberGroupSize p n := by
  have hy := Nat.mod_lt (x + centeredShift v) (Nat.zero_lt_of_lt hx)
  have hc := first_centered P hm hx v
  rw [shift_table]
  obtain ⟨w, _⟩ := m06_true_pair D P hy u
  exact ⟨⟨w⟩, fun w hw => read_minimal P hm hy hc w hw⟩

private theorem exists_minimal {R : Samples D → F.J} (hR : Nonempty (RoundPair D R)) :
    ∃ w : RoundPair D R, Minimal w := by
  classical
  have hex : ∃ k, ∃ w : RoundPair D R, w.left.natDegree = k :=
    ⟨_, Classical.choice hR, rfl⟩
  obtain ⟨w, hw⟩ := Nat.find_spec hex
  refine ⟨w, fun v => ?_⟩
  rw [hw]
  exact Nat.find_min' hex ⟨v, rfl⟩

/-- Use only the input table to choose the two solutions. Zero totalizes
the function if either interpolation problem has no solution. -/
private def recover (D : InterpolationInstance F) (R : Samples D → F.J) : Nat := by
  classical
  exact if h₁ : Nonempty (RoundPair D R) then
    let t := centeredShift (Classical.choice h₁)
    if h₂ : Nonempty (RoundPair D (shifted D R t)) then
      (readShiftedExponent (Classical.choose (exists_minimal h₂)) + fiberGroupSize p n - t) %
        fiberGroupSize p n
    else 0
  else 0

private theorem decode (P : ParameterFacts p n) (hm : MultiplicityEstimate D)
    (hx : x < fiberGroupSize p n) (u : F.Jˣ) :
    recover D (table D x u) = x ∧
      ∃ tr : TwoRoundTrace D (table D x u), tr.exponent = x := by
  classical
  obtain ⟨v₀, _⟩ := m06_true_pair D P hx u
  have h₁ : Nonempty (RoundPair D (table D x u)) := ⟨v₀⟩
  let v := Classical.choice h₁
  let t := centeredShift v
  have ht : t < fiberGroupSize p n := Nat.mod_lt _ (Nat.zero_lt_of_lt hx)
  obtain ⟨h₂, hread⟩ := second_round P hm hx v
  let w := Classical.choose (exists_minimal h₂)
  have hw : Minimal w := Classical.choose_spec (exists_minimal h₂)
  let y := (x + t) % fiberGroupSize p n
  have hy : y < fiberGroupSize p n := Nat.mod_lt _ (Nat.zero_lt_of_lt hx)
  have he : readShiftedExponent w = y := hread w hw
  constructor
  · unfold recover
    rw [dite_eq_left h₁]
    dsimp only
    rw [dite_eq_left h₂]
    change (readShiftedExponent w + fiberGroupSize p n - t) % fiberGroupSize p n = x
    rw [he]
    exact undo hx ht
  · exact ⟨⟨v, t, rfl, ht, w, hw, y, he.symm, hy, x, hx, (undo hx ht).symm⟩, rfl⟩

end M06

/-- Nonemptiness of the two-round decoder from the supplied multiplicity
estimate. -/
theorem sol_m06b_two_round_decoder (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n)
    (F : Fiber p n I) (D : InterpolationInstance F)
    (hMult : MultiplicityEstimate D) :
    Nonempty (TwoRoundDecoder D) := by
  let params : ParameterFacts p n :=
    { P with prime := hp, odd_characteristic := hp3, degree_pos := hn }
  have correct (x) (hx : x < fiberGroupSize p n) (u : F.Jˣ) :
      recover D (M06.table D x u) = x := (M06.decode params hMult hx u).1
  refine ⟨⟨recover D, correct, ?_, ?_⟩⟩
  · intro x hx u
    obtain ⟨he, tr, ht⟩ := M06.decode params hMult hx u
    exact ⟨tr, ht.trans he.symm⟩
  · intro x y hx hy u w he
    have ht : M06.table D x u = M06.table D y w := funext he
    exact (correct x hx u).symm.trans ((congrArg (recover D) ht).trans (correct y hy w))

#print axioms sol_m06b_two_round_decoder

end FixedDLP.Prove2Me
