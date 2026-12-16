import Solutions.M04_Interface
import Solutions.M04b_Coordinates
import Solutions.M04b_Ordinary
import Solutions.M04b_Twist

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP M04b
set_option maxHeartbeats 2000000

private lemma q_mod_four {p n : ℕ} (P : ParameterFacts p n) : auxiliaryQ p n % 4 = 1 := by
  have hp := P.odd_characteristic
  have hs : Odd (auxiliaryS p n) := (P.prime.odd_of_ne_two (by omega)).pow
  obtain ⟨a,ha⟩ := hs
  have h : auxiliaryQ p n = 4 * (a^2 + a) + 1 := by rw [auxiliaryQ,ha]; ring
  omega

theorem sol_m04b_core_and_split (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (F : Fiber p n I) (FC : FloorCurveData F) :
    Nonempty (CoreAndSplitData F FC) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : F.k) ≠ 0 := two_ne (by rw [ringChar.eq F.k p]; omega)
  have hgt : 2 < extensionDegree n := by have := m04_extension_degree_ge_six P hL; omega
  have hQ : 0 < addOrderOf FC.Q := by
    rw [FC.Q_order]
    exact lt_of_lt_of_le (Nat.lcm_pos (by decide : 0 < 2) hn) (Nat.le_max_right _ _)
  have he : 2 ∣ addOrderOf FC.Q := FC.Q_order.symm ▸ P.d_even
  have : FC.E.curve.IsElliptic := (elliptic_iff FC.E h2).mpr FC.E_separable
  -- Vélu's quotient and its kernel over every extension.
  obtain ⟨V,hV,φ,hdeg,hker,hbase⟩ := quotient_exists FC.E.curve h2 FC.Q hQ
  have hd := hdeg.trans FC.Q_order
  have hk (K : Type) [Field K] [DecidableEq K] [Algebra F.k K] (U) :
      extMap φ K U = 0 ↔ ∃ j : ℕ, U = j • up FC.E.curve K FC.Q :=
    hbase K (algebraMap F.k K) U
  have hsep := (elliptic_iff V h2).mp hV
  have hcount : Nat.card V.Point = FC.m := by
    rw [← FC.point_count, ← WeierstrassCurve.pointCount_eq_card_point,
      ← WeierstrassCurve.pointCount_eq_card_point]
    exact φ.pointCount_eq.symm
  have hsize : Fintype.card F.k = p ^ (auxiliaryExponent p n * 2) := by
    rw [F.card_k, pow_mul]; rfl
  have hord : V.Ordinary p := by
    rw [ordinary_iff V hp3 _ hsize,hcount,← FC.point_count,← ordinary_iff FC.E hp3 _ hsize]
    exact FC.E_ordinary
  -- A Lang fiber gives both the index homomorphism and the degree-d abscissa.
  obtain ⟨U,R,c,hfr,hR,hsur,hc,hidx⟩ := lang_index φ FC.Q F.J FC.Q_order F.degree hk
  obtain ⟨α,β,hα,hβ,hrel,hfiber,hαdeg⟩ :=
    lang_coords φ hd F.card_k hgt FC.Q FC.Q_order R U hfr hR
  -- Descend the quotient on the anti-fixed points of Frobenius.
  let L := AlgebraicClosure F.k
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F.k L FC.eta) (n := 2) (by decide)
  obtain ⟨S⟩ := untwist_exists FC.E FC.eta_nonzero FC.eta_nonsquare hu
  obtain ⟨T⟩ := untwist_exists V FC.eta_nonzero FC.eta_nonsquare hu
  obtain ⟨t,ht⟩ := twist_map_exists S T φ
  obtain ⟨Z,hZ,hZ2,hZker⟩ :=
    twist_kernel S T φ ht FC.Q hQ he FC.two_torsion_floor hker (hk L)
  have hsplit (h4 : 4 ∣ n) : Nat.card (D V.Point) = 4 := by
    apply quotient_split φ FC.Q h2 hQ he _ FC.two_torsion_floor hker hk
    rw [FC.Q_order, FC.point_count]
    exact dvd_trans (Nat.mul_dvd_mul_right (by decide : 2 ∣ 8) _) (FC.parity_four h4)
  have htwSplit (h4 : 4 ∣ n) : Nat.card (D (V.twist FC.eta).Point) = 4 :=
    T.card_two.trans (hsplit h4)
  have count (E : CubicModel F.k) (hs : E.polynomial.Separable) (hm : Nat.card E.Point = FC.m) :
      Nat.card (E.twist FC.eta).Point = 2 * (auxiliaryQ p n + 1) - FC.m := by
    rw [← FC.twist_point_count E hs,hm,Nat.add_sub_cancel]
  have hsum := FC.twist_point_count V hsep
  rw [hcount] at hsum
  have hdiv : Nat.card (D (V.twist FC.eta).Point) ∣ 4 := by
    rw [T.card_two]
    exact two_bound V.curve h2
  obtain ⟨hodd,b,hb,hb2,hbout⟩ := odd_image hdiv (by
    have hq := q_mod_four P
    by_cases h4 : 4 ∣ n
    · have hm : 8 ∣ FC.m := dvd_trans (Nat.dvd_mul_right _ _) (FC.parity_four h4)
      exact Or.inr ⟨by omega, htwSplit h4⟩
    · have hm := (FC.parity_not_four h4).2
      exact Or.inl (by omega))
  let core : CurveCore F := {
    E := FC.E
    E_separable := FC.E_separable
    E_ordinary := FC.E_ordinary
    m := FC.m
    point_count := FC.point_count
    count_lower := FC.count_lower
    count_upper := FC.count_upper
    cyclic_generator := FC.cyclic_generator
    two_torsion_floor := FC.two_torsion_floor
    Q := FC.Q
    Q_order := FC.Q_order
    E1 := V
    E1_separable := hsep
    E1_ordinary := hord
    quotient := rat φ hd
    quotient_kernel := hker
    quotient_count := hcount
    Rstar := R
    coset_index := c
    coset_surjective := hsur
    coset_kernel := hc
    Rstar_index := hidx
    eta := FC.eta
    eta_nonzero := FC.eta_nonzero
    eta_nonsquare := FC.eta_nonsquare
    twist_map := t
    twist_map_coordinates := twist_coord S T φ ht
    twist_count := count FC.E FC.E_separable FC.point_count
    quotient_twist_count := count V hsep hcount
    T0_odd := hodd
    b := b
    b_nonzero := hb
    b_two_torsion := hb2
    b_outside_T0 := hbout
    inclusion := incl FC.E F.J
    inclusion_x := incl_x FC.E
    inclusion_y := incl_y FC.E
    inclusion1 := incl V F.J
    inclusion1_x := incl_x V
    inclusion1_y := incl_y V
    quotientJ := ratExt φ hd F.J
    quotientJ_numerator := rfl
    quotientJ_denominator := rfl
    quotient_commutes := rat_comm φ hd
    inclusionExt := incl FC.E
    inclusionExt_x := fun K _ _ _ => incl_x (K := K) FC.E
    inclusionExt_y := fun K _ _ _ => incl_y (K := K) FC.E
    inclusion1Ext := incl V
    inclusion1Ext_x := fun K _ _ _ => incl_x (K := K) V
    inclusion1Ext_y := fun K _ _ _ => incl_y (K := K) V
    quotientExt := ratExt φ hd
    quotientExt_numerator := fun _ _ _ _ => rfl
    quotientExt_denominator := fun _ _ _ _ => rfl
    quotientExt_commutes := fun K _ _ _ => rat_comm (K := K) φ hd
    quotientExt_kernel := fun K _ _ _ => rat_ker (K := K) φ hd FC.Q (hk K)
    alpha := α
    beta := β
    lang_point_nonsingular := hα
    QJ := incl FC.E F.J FC.Q
    QJ_order := (incl_order FC.E F.J FC.Q).trans FC.Q_order
    QJ_inclusion := rfl
    frobenius_nonsingular := hβ
    lang_relation := hrel
    Rstar_fiber := hfiber
    alpha_degree := hαdeg
  }
  exact ⟨⟨core,rfl,rfl,rfl,Z,hZ,hZ2,hZker,hsplit,htwSplit⟩⟩

#print axioms sol_m04b_core_and_split

end FixedDLP.Prove2Me
