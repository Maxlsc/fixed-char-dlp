/- MIT License. Adapted from kzoacn/binary-logarithms, BinaryTwo/Carry. -/
import Solutions.M06_Arithmetic
import Solutions.M01.BinaryLogarithms.Formal.BinaryTwo.Carry

namespace FixedDLP.Prove2Me.M06

open BinaryLog.Radix BinaryTwo

variable {s d x δ : ℕ}

/-- The first multiplicity determines the shifted high half up to a
one-sided error and its incoming carry. -/
private theorem high_exact (hsize : 8*δ+44 ≤ s) {a ν c : ℕ} (ha : a < s) (hc : c ≤ 1)
    (hν : (ν+s-a)%s ≤ 2*δ+10) :
    (a + (s/2+s-ν%s)%s + c) % s = s/2 - (ν+s-a)%s + c := by
  have hs : 0 < s := by omega
  have hδ : a + (ν+s-a)%s ≡ ν [MOD s] := by
    calc
      _ ≡ a + (ν+s-a) [MOD s] := (Nat.mod_modEq _ _).add_left _
      _ = ν+s := by omega
      _ ≡ ν [MOD s] := Nat.add_mod_right _ _
  have hw : ν + (s/2+s-ν%s)%s ≡ s/2 [MOD s] := by
    calc
      _ ≡ ν%s + (s/2+s-ν%s) [MOD s] := (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
      _ = s/2+s := by have := Nat.mod_lt ν hs; omega
      _ ≡ s/2 [MOD s] := Nat.add_mod_right _ _
  have heq : a + (s/2+s-ν%s)%s + c ≡ s/2 - (ν+s-a)%s + c [MOD s] := by
    apply Nat.ModEq.add_right_cancel' ((ν+s-a)%s)
    calc
      _ = a + (ν+s-a)%s + (s/2+s-ν%s)%s + c := by omega
      _ ≡ ν + (s/2+s-ν%s)%s + c [MOD s] := (hδ.add_right _).add_right _
      _ ≡ s/2+c [MOD s] := hw.add_right _
      _ = _ := by omega
  exact ((Nat.mod_modEq _ _).trans heq).eq_of_lt_of_lt (Nat.mod_lt _ hs) (by omega)

/-- The second multiplicity places the low half on the other side of
the center. -/
private theorem low_exact (hsize : 8*δ+44 ≤ s) {b μ c : ℕ} (hc : c ≤ 1)
    (hμ : (μ+b+1)%s ≤ 2*δ+10) :
    (b + (s/2+μ+1)%s + c) % s = s/2 + (μ+b+1)%s + c := by
  have hs : 0 < s := by omega
  have heq : b + (s/2+μ+1)%s + c ≡ s/2 + (μ+b+1)%s + c [MOD s] := by
    calc
      _ ≡ b + (s/2+μ+1) + c [MOD s] := ((Nat.mod_modEq _ _).add_left _).add_right _
      _ = s/2 + (μ+b+1) + c := by omega
      _ ≡ _ [MOD s] := ((Nat.mod_modEq _ _).symm.add_left _).add_right _
  exact ((Nat.mod_modEq _ _).trans heq).eq_of_lt_of_lt (Nat.mod_lt _ hs) (by omega)

/-- Both the desired powers and their complements are large after centering. -/
def Central (s d δ x : ℕ) : Prop :=
  ∀ i : Fin d, 2*δ+11 ≤ high s d x i + 1 ∧ 2*δ+11 ≤ s - low s d x i ∧
    2*δ+11 ≤ s - high s d x i ∧ 2*δ+11 ≤ low s d x i + 1

private theorem center (hsize : 8*δ+44 ≤ s) (hx : x < (s*s)^d - 1)
    (ν μ : Fin d → ℕ)
    (hap : ∀ i, (ν i + s - high s d x i) % s ≤ 2*δ+10 ∧
      (μ i + low s d x i + 1) % s ≤ 2*δ+10) :
    Central s d δ ((x + movement s ν μ) % ((s*s)^d-1)) := by
  have hs : 0 < s := by omega
  intro i
  have hhi : high s d x i < s :=
    (Nat.div_lt_iff_lt_mul hs).mpr (unpack_lt (Nat.mul_pos hs hs) i)
  obtain ⟨hν, hμ⟩ := hap i
  obtain ⟨a, b, ha, hb, heq, heq'⟩ := Carry.split_carries hs hx
    (fun i => (s/2+s-ν i%s)%s) (fun i => (s/2+μ i+1)%s)
    (fun _ => Nat.mod_lt _ hs) (fun _ => Nat.mod_lt _ hs) i
  rw [movement, heq, heq', high_exact hsize hhi ha hν, low_exact hsize hb hμ]
  omega

theorem undo {N t : Nat} (hx : x < N) (ht : t < N) :
    ((x + t) % N + N - t) % N = x := by
  rw [Nat.add_sub_assoc ht.le, Nat.mod_add_mod, Nat.add_assoc,
    Nat.add_sub_of_le ht.le, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

open FixedPrimeDLP

variable {p n : Nat} [NeZero p] {f g h : Word p}
  {I : FieldModel p n f g h} {F : Fiber p n I} {D : InterpolationInstance F}

abbrev hi (p n x : Nat) := high (auxiliaryS p n) (extensionDegree n) x
abbrev lo (p n x : Nat) := low (auxiliaryS p n) (extensionDegree n) x

omit [NeZero p] in
theorem digit_lt (P : ParameterFacts p n) (i : Fin (extensionDegree n)) :
    hi p n x i < auxiliaryS p n ∧ lo p n x i < auxiliaryS p n := by
  have hs : 0 < auxiliaryS p n := auxiliaryS_pos P.prime
  exact ⟨(Nat.div_lt_iff_lt_mul hs).mpr (unpack_lt (Nat.mul_pos hs hs) i),
    Nat.mod_lt _ hs⟩

theorem centered {R : Samples D → F.J} (P : ParameterFacts p n)
    (hx : x < fiberGroupSize p n) (v : RoundPair D R)
    (hap : ∀ i,
      (factorMultiplicity (sFactor D i) v.left + auxiliaryS p n - hi p n x i) %
        auxiliaryS p n ≤ 2*multiplicityParameter n+10 ∧
      (factorMultiplicity (qFactor D i) v.right + lo p n x i + 1) %
        auxiliaryS p n ≤ 2*multiplicityParameter n+10) :
    Central (auxiliaryS p n) (extensionDegree n) (multiplicityParameter n)
      ((x + centeredShift v) % fiberGroupSize p n) := by
  have hodd : Odd (auxiliaryS p n) :=
    (P.prime.odd_of_ne_two (by have := P.odd_characteristic; omega)).pow
  have hc : (auxiliaryS p n - 1)/2 = auxiliaryS p n/2 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  let ν := fun i => factorMultiplicity (sFactor D i) v.left
  let μ := fun i => factorMultiplicity (qFactor D i) v.right
  have hshift : centeredShift v = movement (auxiliaryS p n) ν μ % fiberGroupSize p n := by
    simp only [centeredShift, hc, movement, pack, auxiliaryQ, pow_two, ν, μ]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => Nat.mul_comm _ _)
  rw [hshift, Nat.add_mod_mod]
  simp only [fiberGroupSize, auxiliaryQ, pow_two] at hx ⊢
  have hscale := (Nat.mul_le_mul_left _ P.odd_characteristic).trans
    (m06_interpolation_scale_bounds p n P).2
  exact center (by omega) hx ν μ hap

end FixedDLP.Prove2Me.M06
