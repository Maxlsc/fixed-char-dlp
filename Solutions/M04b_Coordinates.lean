import Solutions.M04b_Lang

noncomputable section
namespace FixedDLP.Prove2Me.M04b
open WeierstrassCurve WeierstrassCurve.Affine TauCeti
set_option maxHeartbeats 1000000

variable {k J : Type} [Field k] [Field J] [DecidableEq k] [DecidableEq J] [Algebra k J]

lemma incl_order (E : CubicModel k) (J : Type) [Field J] [DecidableEq J] [Algebra k J]
    (Q : E.Point) : addOrderOf (incl E J Q) = addOrderOf Q :=
  addOrderOf_injective _ ((tr (curve_map E (algebraMap k J))).injective.comp (inc_inj _ _)) Q

variable [Fintype k] {E V : CubicModel k} [E.curve.IsElliptic] [V.curve.IsElliptic]

/-- Express the Lang point and its Frobenius translate on the mapped cubic,
transporting the fiber equation along the same curve equality as the quotient. -/
lemma lang_coords {d q : ℕ} (φ : Isogeny E.curve.toAffine V.curve.toAffine)
    (hd : φ.degree = d) (hcard : Fintype.card k = q) (hgt : 2 < d)
    (Q : E.Point) (hQ : addOrderOf Q = d) (R : V.Point) (P : (E.curve⁄J).toAffine.Point)
    (hp : fr E.curve J P = P + up E.curve J Q)
    (hr : extMap φ J P = up V.curve J R) :
    ∃ (a b : J) (h : (E.map (algebraMap k J)).curve.toAffine.Nonsingular a b)
      (hf : (E.map (algebraMap k J)).curve.toAffine.Nonsingular (a ^ q) (b ^ q)),
      Point.some (a ^ q) (b ^ q) hf = Point.some a b h + incl E J Q ∧
      (ratExt φ hd J).map (Point.some a b h) = incl V J R ∧
      ∀ i : ℕ, a ^ (q ^ i) = a ↔ d ∣ i := by
  subst q
  have hdeg := lang_degree Q hQ hgt P hp
  cases P with
  | zero =>
    rw [← Point.zero_def,map_zero,zero_add] at hp
    have hz := up_inj (hp.symm.trans (map_zero (up E.curve J)).symm)
    rw [hz,addOrderOf_zero] at hQ
    omega
  | some a b h =>
    let e := curve_map E (algebraMap k J)
    obtain ⟨h',ht⟩ := tr_some e h
    unfold fr at hp
    rw [Point.map_some] at hp
    have rel := congrArg (tr e) hp
    erw [map_add] at rel
    obtain ⟨hf,hf'⟩ := tr_some e (show (E.curve⁄J).toAffine.Nonsingular
      (a ^ Fintype.card k) (b ^ Fintype.card k) from
      (E.curve.toAffine.baseChange_nonsingular (_root_.FiniteField.frobeniusAlgHom k J).injective ..).mpr h)
    refine ⟨a,b,h',hf,?_,?_,hdeg⟩
    · rw [← hf',← ht]
      exact rel
    · rw [← ht]
      change tr (curve_map V _) (extMap φ J ((tr e).symm (tr e _))) = _
      rw [AddEquiv.symm_apply_apply]
      exact congrArg (tr (curve_map V (algebraMap k J))) hr

end FixedDLP.Prove2Me.M04b
