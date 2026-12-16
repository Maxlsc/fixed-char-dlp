import Definitions.Def_FixedDLP_CurveAndVolcano

namespace FixedDLP.Prove2Me

/-- A nontrivial rough part forces the extension degree past the quartic
threshold used to keep the Lang point away from points over the fourth
extension. -/
theorem m05_extensionDegree_gt_four {p n : Nat} (P : ParameterFacts p n)
    (hL : 1 < roughPart p n) : 4 < extensionDegree n := by
  have hn_not_le : ¬ n ≤ 4 := by
    intro hn
    have hrough := P.small_degree_smooth hn
    rw [hrough] at hL
    omega
  have hn4 : 4 < n := by omega
  have hdpos : 0 < extensionDegree n :=
    lt_of_lt_of_le (by decide : 0 < 4) (extensionDegree_ge_four n)
  have hnd : n ≤ extensionDegree n := Nat.le_of_dvd hdpos P.n_dvd_d
  omega

/-- The extension degree cannot divide four once it is strictly larger
than four. -/
theorem m05_extensionDegree_not_dvd_four {p n : Nat} (P : ParameterFacts p n)
    (hL : 1 < roughPart p n) : ¬ extensionDegree n ∣ 4 := by
  intro hdvd
  have hdle : extensionDegree n ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) hdvd
  have hbig := m05_extensionDegree_gt_four P hL
  omega

/-- The extension degree is at least six, using its evenness. -/
theorem m05_extensionDegree_ge_six {p n : Nat} (P : ParameterFacts p n)
    (hL : 1 < roughPart p n) : 6 ≤ extensionDegree n := by
  have hbig := m05_extensionDegree_gt_four P hL
  have heven : extensionDegree n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp P.d_even
  omega

/-- The Lang-point x-coordinate is not fixed by the fourth Frobenius. -/
theorem m05_alpha_not_fourth_frobenius {p n : Nat} [NeZero p]
    {f g h : FixedPrimeDLP.Word p} {I : FieldModel p n f g h}
    (P : ParameterFacts p n) (hL : 1 < roughPart p n) (G : CurvePackage I) :
    G.core.alpha ^ (auxiliaryQ p n ^ 4) ≠ G.core.alpha := by
  intro hfix
  apply m05_extensionDegree_not_dvd_four P hL
  exact (G.core.alpha_degree 4).mp hfix

end FixedDLP.Prove2Me
