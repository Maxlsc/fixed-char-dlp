import Solutions.M04_Interface
import Solutions.M04a_Target
import Solutions.M04a_Cyclic
import Solutions.M04a_Ordinary

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP

namespace M04a

open WeierstrassCurve

/-- Complete the square in odd characteristic and transport the point group. -/
private theorem cyclic_cubic {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p : ℕ} (hp : p.Prime) [CharP K p] (hp3 : 3 ≤ p)
    (hK : ringChar K ≠ 2) (h2 : (2 : K) ≠ 0) (m : ℕ)
    (ht : ¬ (p : ℤ) ∣ (Nat.card K : ℤ) + 1 - m)
    (hH : ((Nat.card K : ℤ) + 1 - m) ^ 2 < 4 * (Nat.card K : ℤ)) :
    ∃ E : CubicModel K, E.polynomial.Separable ∧ E.Ordinary p ∧
      Nat.card E.Point = m ∧ IsAddCyclic E.Point := by
  obtain ⟨W, hW, hw, hcyc⟩ := exists_cyclic K hp _ ht hH
  let _ := invertibleOfNonzero h2
  obtain ⟨C, hC⟩ := W.exists_variableChange_isCharNeTwoNF
  let V := C • W
  let E : CubicModel K := ⟨V.a₂, V.a₄, V.a₆⟩
  have he : E.curve = V := WeierstrassCurve.ext
    V.a₁_of_isCharNeTwoNF.symm rfl V.a₃_of_isCharNeTwoNF.symm rfl rfl
  have hell : E.curve.IsElliptic := by rw [he]; unfold V; infer_instance
  have hequiv : Nonempty (E.Point ≃+ W.toAffine.Point) := by
    unfold CubicModel.Point
    rw [he]
    exact ⟨Affine.Point.addEquivVariableChange W C⟩
  obtain ⟨e⟩ := hequiv
  have hm : Nat.card E.Point = m := by
    rw [Nat.card_congr e.toEquiv]
    rw [frobeniusTrace_def, pointCount_eq_card_point] at hw
    omega
  refine ⟨E, (elliptic_iff h2 E).mp hell, ordinary hp hp3 hK E ?_, hm,
    isAddCyclic_of_surjective e.symm e.symm.surjective⟩
  rw [frobeniusTrace_def, pointCount_eq_card_point, hm]
  exact ht

end M04a

theorem sol_m04a_floor_curve (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (F : Fiber p n I) :
    Nonempty (FloorCurveData F) := by
  have hK : ringChar F.k ≠ 2 := by rw [ringChar.eq F.k p]; omega
  have h2 : (2 : F.k) ≠ 0 := by
    intro he
    have hd := (CharP.cast_eq_zero_iff F.k p 2).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hq : Nat.card F.k = auxiliaryQ p n := by rw [Nat.card_eq_fintype_card, F.card_k]
  obtain ⟨m, hl, hu, hd, hfull, hvolc, ht⟩ := M04a.target P hL
  have hs := M04a.s_large P
  obtain ⟨E, hsep, hord, hm, hcyc⟩ := M04a.cyclic_cubic hp hp3 hK h2 m
    (by rwa [hq]) (by rw [hq]; exact M04a.hasse_interval rfl hs hl hu)
  obtain ⟨G, hg⟩ := isAddCyclic_iff_exists_addOrderOf_eq_natCard.mp hcyc
  rw [hm] at hg
  have htwo : 2 ∣ Nat.card E.Point := hm.symm ▸ P.d_even.trans hd
  have hfloor : Nat.card {U : E.Point // 2 • U = 0} = 2 := by
    change Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker = 2
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.gcd_eq_right htwo]
  have hmpos : 0 < m := by omega
  have hdpos : 0 < extensionDegree n :=
    hn.trans_le (Nat.le_of_dvd (by have := extensionDegree_ge_four n; omega) P.n_dvd_d)
  have hk : m / extensionDegree n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hmpos hd) hdpos).ne'
  obtain ⟨η, hη⟩ := quadraticChar_exists_neg_one hK
  have hnonsq := quadraticChar_neg_one_iff_not_isSquare.mp hη
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  have hb (E' : CubicModel F.k) :
      auxiliaryQ p n ≤ 2 * ((omega (auxiliaryQ p n) E').card + auxiliaryS p n) + 3 := by
    rw [← F.card_k]
    exact M04a.omega_bound hK h2 F.card_k E'
  refine ⟨{
    E := E
    E_separable := hsep
    E_ordinary := hord
    m := m
    point_count := hm
    count_lower := hl
    count_upper := hu
    cyclic_generator := ⟨G, hg⟩
    two_torsion_floor := hfloor
    Q := (m / extensionDegree n) • G
    Q_order := ?_
    parity_not_four := hfull
    parity_four := hvolc
    eta := η
    eta_nonzero := hη0
    eta_nonsquare := ?_
    twist_point_count := ?_
    omega_lower_bound := fun E' _ => hb E'
    omega_nonempty := ?_
  }⟩
  · rw [addOrderOf_nsmul' G hk, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
      Nat.div_div_self hd hmpos.ne']
  · rintro ⟨y, hy⟩
    exact hnonsq ⟨y, by rw [← sq, hy]⟩
  · intro E' hE'
    rw [← F.card_k]
    exact M04a.twist_count hK h2 hη0 hη E' hE'
  · intro E' _
    apply Finset.card_pos.mp
    have hlarge : 2 * auxiliaryS p n + 3 < auxiliaryQ p n := by
      unfold auxiliaryQ
      nlinarith
    have := hb E'
    omega

#print axioms sol_m04a_floor_curve

end FixedDLP.Prove2Me
