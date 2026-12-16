import Definitions.Def_FixedDLP_CurveAndVolcano
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Frobenius

namespace FixedDLP.Prove2Me

open FixedDLP

noncomputable def m04_fiber {p n : Nat} [NeZero p] (hp : Nat.Prime p)
    {f g h : FixedPrimeDLP.Word p} (I : FieldModel p n f g h)
    (P : ParameterFacts p n) : Fiber p n I := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let e := auxiliaryExponent p n
  let d := extensionDegree n
  let k := GaloisField p (2 * e)
  let J := GaloisField p (2 * e * d)
  letI : Fintype k := Fintype.ofFinite k
  letI : DecidableEq k := Classical.decEq k
  letI : Fintype J := Fintype.ofFinite J
  letI : DecidableEq J := Classical.decEq J
  have hepos : 0 < e := by dsimp [e]; have := auxiliaryExponent_ge_two p n; omega
  have hdpos : 0 < d := by dsimp [d]; have := extensionDegree_ge_four n; omega
  have hke : 2 * e ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) hepos)
  have hje : 2 * e * d ≠ 0 := Nat.ne_of_gt (Nat.mul_pos
    (Nat.mul_pos (by omega) hepos) hdpos)
  have hdiv : Module.finrank (ZMod p) (GaloisField p (2 * e)) ∣
      Module.finrank (ZMod p) J := by
    rw [GaloisField.finrank p hke, GaloisField.finrank p hje]
    exact ⟨d, by ring⟩
  let φ : GaloisField p (2 * e) →ₐ[ZMod p] J :=
    Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd hdiv)
  letI : Algebra k J := φ.toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) k J := IsScalarTower.of_algHom φ
  have hspan : Submodule.span k (Set.univ : Set J) = ⊤ := by
    ext x
    simp
  haveI : FiniteDimensional k (⊤ : Submodule k J) :=
    hspan ▸ Module.Finite.span_of_finite k (Set.toFinite _)
  letI : FiniteDimensional k J := Module.Finite.of_surjective
    (Submodule.subtype (⊤ : Submodule k J)) (by
      intro x
      exact ⟨⟨x, by simp⟩, rfl⟩)
  have hnd : n ∣ 2 * e * d := by
    obtain ⟨a, ha⟩ := P.n_dvd_d
    change n ∣ 2 * e * extensionDegree n
    exact ⟨2 * e * a, by rw [ha]; ring⟩
  letI : Algebra (ZMod p) I.F := ZMod.algebra (R := I.F) p
  let eqF : I.F ≃ₐ[ZMod p] GaloisField p n :=
    GaloisField.algEquivGaloisFieldOfFintype p n I.cardinality
  have hne : n ≠ 0 := Nat.ne_of_gt P.degree_pos
  have hdivF : Module.finrank (ZMod p) (GaloisField p n) ∣
      Module.finrank (ZMod p) J := by
    rw [GaloisField.finrank p hne, GaloisField.finrank p hje]
    simpa [d] using hnd
  let ψ : GaloisField p n →ₐ[ZMod p] J :=
    Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd hdivF)
  let embed : I.F →+* J := (ψ.comp eqF.toAlgHom).toRingHom
  let qFrob : J →+* J := iterateFrobenius J p (2 * e)
  let sFrob : J →+* J := iterateFrobenius J p e
  refine {
    k := k
    field_k := inferInstance
    finite_k := inferInstance
    decidable_k := inferInstance
    char_k := inferInstance
    card_k := ?_
    J := J
    field_J := inferInstance
    finite_J := inferInstance
    decidable_J := inferInstance
    char_J := inferInstance
    algebra := inferInstance
    finite_dimension := inferInstance
    degree := ?_
    card_J := ?_
    embed := embed
    iota := embed.comp I.quotient.toRingHom
    iota_agrees := rfl
    qFrobenius := qFrob
    qFrobenius_apply := ?_
    sFrobenius := sFrob
    sFrobenius_apply := ?_ }
  · calc
      Fintype.card k = Nat.card k := Fintype.card_eq_nat_card
      _ = p ^ (2 * e) := GaloisField.card p (2 * e) hke
      _ = auxiliaryQ p n := by
        have hpow : p ^ (2 * e) = (p ^ e) ^ 2 := by
          calc
            p ^ (2 * e) = p ^ (e * 2) := by congr 1; omega
            _ = (p ^ e) ^ 2 := Nat.pow_mul p e 2
        simpa [auxiliaryQ, auxiliaryS, e] using hpow
  · have htower := Module.finrank_mul_finrank (ZMod p) k J
    rw [GaloisField.finrank p hke, GaloisField.finrank p hje] at htower
    exact Nat.mul_left_cancel (by omega) htower
  · calc
      Fintype.card J = Nat.card J := Fintype.card_eq_nat_card
      _ = p ^ (2 * e * d) := GaloisField.card p (2 * e * d) hje
      _ = auxiliaryQ p n ^ extensionDegree n := by
        have hbase : p ^ (e * 2) = (p ^ e) ^ 2 :=
          Nat.pow_mul p e 2
        have hpow : p ^ (2 * e * d) = ((p ^ e) ^ 2) ^ d := by
          calc
            p ^ (2 * e * d) = p ^ ((2 * e) * d) := rfl
            _ = (p ^ (2 * e)) ^ d := Nat.pow_mul p (2 * e) d
            _ = ((p ^ e) ^ 2) ^ d := congrArg (fun z : Nat => z ^ d) (by
              calc
            p ^ (2 * e) = p ^ (e * 2) := by congr 1; omega
                _ = (p ^ e) ^ 2 := hbase)
        simpa [auxiliaryQ, auxiliaryS, e, d] using hpow
  · intro x
    change iterateFrobenius J p (2 * e) x = x ^ auxiliaryQ p n
    rw [iterateFrobenius_def]
    have hpow : p ^ (2 * e) = (p ^ e) ^ 2 := by
      calc
        p ^ (2 * e) = p ^ (e * 2) := by congr 1; omega
        _ = (p ^ e) ^ 2 := Nat.pow_mul p e 2
    simpa [auxiliaryQ, auxiliaryS, e] using congrArg (fun z : Nat => x ^ z) hpow
  · intro x
    change iterateFrobenius J p e x = x ^ auxiliaryS p n
    rw [iterateFrobenius_def]
    simp [auxiliaryS, e]

end FixedDLP.Prove2Me
