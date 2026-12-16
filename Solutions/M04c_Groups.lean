import Solutions.M04c_Double
import Mathlib.GroupTheory.Sylow
namespace FixedDLP.Prove2Me.M04c
open FixedDLP FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K]


section Groups
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

abbrev Tor (G : Type) [AddCommGroup G] := {x : G // 2 • x = 0}

lemma unique_two (h : Nat.card (Tor G) = 2) {x y : G}
    (hx : x ≠ 0) (hx2 : 2 • x = 0) (hy : y ≠ 0) (hy2 : 2 • y = 0) : x = y := by
  obtain ⟨z,_,hz⟩ := (Nat.card_eq_two_iff' (⟨0,by simp⟩ : Tor G)).mp h
  exact congrArg Subtype.val ((hz ⟨x,hx2⟩ (fun e => hx (congrArg Subtype.val e))).trans
    (hz ⟨y,hy2⟩ (fun e => hy (congrArg Subtype.val e))).symm)

lemma card_map (f : G →+ H) : Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

lemma half_range (f : G →+ H) {Z : G} (hz : Z ≠ 0)
    (hk : ∀ x, f x = 0 ↔ x = 0 ∨ x = Z) : Nat.card G = Nat.card f.range * 2 := by
  have he : (f.ker : Set G) = {0,Z} := by ext; exact hk _
  have hc : Nat.card f.ker = 2 := (Nat.card_coe_set_eq (f.ker : Set G)).trans
    (he ▸ Set.ncard_pair hz.symm)
  exact (card_map f).trans (by rw [hc])

lemma card_double (G : Type) [AddCommGroup G] :
    Nat.card G = Nat.card (twoImage G) * Nat.card (Tor G) := by
  let f : G →+ G := ⟨⟨fun x => 2 • x, by simp⟩, fun x y => nsmul_add _ _ _⟩
  exact card_map f

lemma even_half [Finite G] (ht : Nat.card (Tor G) = 2) (h4 : 4 ∣ Nat.card G)
    {Z : G} (hz : Z ≠ 0) (h2 : 2 • Z = 0) : Z ∈ twoImage G := by
  have hh := card_double G
  rw [ht] at hh
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' (G := twoImage G) 2 (by omega)
  obtain ⟨h0,hn⟩ := addOrderOf_eq_prime_iff.mp hx
  rw [unique_two ht hz h2 (y := x.val) (fun h => hn (Subtype.ext h)) (congrArg Subtype.val h0)]
  exact x.property

lemma full_range [Finite G] [Finite H] (f : G →+ H) {Z : G} (hz : Z ≠ 0)
    (hk : ∀ x, f x = 0 ↔ x = 0 ∨ x = Z)
    (hc : Nat.card G = Nat.card H) (h2 : Nat.card G % 4 = 2) :
    f.range = twoImage H := by
  have hf := half_range f hz hk
  have ha : Nat.card f.range = 2*(Nat.card f.range/2)+1 := by omega
  have hl : f.range ≤ twoImage H := by
    intro x hx
    let y : f.range := ⟨x,hx⟩
    have hh : Nat.card f.range • y = 0 := card_nsmul_eq_zero'
    rw [ha, add_smul, one_smul, mul_smul] at hh
    refine ⟨-((Nat.card f.range/2) • x),?_⟩
    rw [smul_neg]
    exact congrArg Subtype.val (neg_eq_of_add_eq_zero_right hh)
  have hd := card_double H
  have ht : 2 ≤ Nat.card (Tor H) := by
    obtain ⟨z,hz'⟩ := exists_prime_addOrderOf_dvd_card' (G := H) 2 (by omega)
    obtain ⟨hz2,hne⟩ := addOrderOf_eq_prime_iff.mp hz'
    have : Nontrivial (Tor H) := ⟨⟨⟨z,hz2⟩,⟨0,by simp⟩,fun e => hne (congrArg Subtype.val e)⟩⟩
    let _ := Fintype.ofFinite (Tor H)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have := Nat.mul_le_mul_left (Nat.card (twoImage H)) ht
  exact AddSubgroup.eq_of_le_of_card_ge hl (by omega)
end Groups

instance finitePoints [Finite K] (E : CubicModel K) : Finite E.Point :=
  Finite.of_equiv (Option {xy : K × K // E.curve.toAffine.Nonsingular xy.1 xy.2}) E.curve.toAffine.nonsingularPointEquiv.symm

variable [NeZero (2 : K)] {E D : CubicModel K} {r a b s d e t u v w y z l c η : K}

/-- The dual image contains all doubles, and both the dual and doubling
have two-element kernels. Applying this inequality also to twists will force
equality by the point-count sum. -/
lemma Step.compare [Finite K] (S : Step E D r a b s e t d) (T : Step D E s e t r a b c)
    (hd : d*c = 2) (ht : Nat.card (Tor E.Point) = 2) :
    Nat.card E.Point ≤ Nat.card D.Point ∧
      (Nat.card E.Point = Nat.card D.Point → T.hom.range = twoImage E.Point) := by
  have le : twoImage E.Point ≤ T.hom.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨S.hom x, S.comp T hd x⟩
  have h1 := card_double E.Point
  rw [ht] at h1
  have h2 := half_range T.hom T.src.root_ne T.ker
  have h3 := AddSubgroup.card_le_of_le le
  exact ⟨by omega,fun h => (AddSubgroup.eq_of_le_of_card_ge le (by omega)).symm⟩

lemma frame_of_two (E : CubicModel K) (hs : E.polynomial.Separable) (ht : Nat.card (Tor E.Point) = 2) :
    ∃ r a b, Frame E r a b := by
  obtain ⟨⟨P,hP⟩,hn,_⟩ := (Nat.card_eq_two_iff' (⟨0,by simp⟩ : Tor E.Point)).mp ht
  cases P with
  | zero => exact (hn rfl).elim
  | some r y h =>
    have hy := (two_iff E h).mp hP
    subst y
    let a := E.a2+3*r
    let b := E.a1+2*a*r-3*r^2
    have h0 := (equation_iff _ _).mp h.1
    simp only [CubicModel.curve, zero_mul,zero_pow (by decide : 2 ≠ 0), add_zero] at h0
    have ha : E.a2 = a-3*r := by unfold a; ring
    have hb : E.a1 = b-2*a*r+3*r^2 := by unfold b; ring
    have hc : E.a0 = -r^3+a*r^2-b*r := by rw [ha,hb] at h0; linear_combination -h0
    have reg (x : K) (hx : E.polynomial.eval x = 0) : (derivative E.polynomial).eval x ≠ 0 := by
      intro hz
      obtain ⟨i,j,hij⟩ := hs
      have := congrArg (eval x) hij
      simp [hx,hz] at this
    have reg' (x : K) (hx : rhs a b x = 0) : 3*x^2+2*a*x+b ≠ 0 := by
      have hr := reg (x+r) (by
        simp [CubicModel.polynomial,ha,hb,hc]
        unfold rhs at hx
        linear_combination hx)
      intro hh
      apply hr
      simp [CubicModel.polynomial,derivative_pow,ha,hb,hc]
      linear_combination hh
    refine ⟨r,a,b,ha,hb,hc, by simpa using reg' 0 (by simp [rhs]),?_⟩
    intro hd
    apply reg' (-a/2)
    · unfold rhs; field_simp; linear_combination a*hd
    · field_simp; linear_combination -hd

lemma Frame.twist_two (A : Frame E r a b) (hη : η ≠ 0) (ht : Nat.card (Tor E.Point) = 2) :
    Nat.card (Tor (E.twist η).Point) = 2 := by
  let B := A.twist hη
  apply (Nat.card_eq_two_iff' (⟨0,by simp⟩ : Tor (E.twist η).Point)).mpr
  refine ⟨⟨B.rootPt,B.root_two⟩,fun e => B.root_ne (congrArg Subtype.val e),?_⟩
  rintro ⟨P,hP⟩ hn
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    obtain ⟨u,rfl⟩ : ∃ u, x = u+η*r := ⟨x-η*r,(sub_add_cancel _ _).symm⟩
    have hy := (two_iff _ h).mp hP
    subst y
    have hh := (B.ns _ _).mp h
    have h' : E.curve.toAffine.Nonsingular (u/η+r) 0 := by
      rw [A.ns]
      unfold rhs at *
      simp only [zero_pow (by decide : 2 ≠ 0)] at *
      field_simp
      linear_combination hh
    have he := unique_two ht (Point.some_ne_zero h') ((two_iff E h').mpr rfl) A.root_ne A.root_two
    rw [Frame.rootPt, Point.some.injEq] at he
    have hu := (div_eq_zero_iff.mp (add_right_cancel he.1)).resolve_right hη
    subst u
    rfl

end
end FixedDLP.Prove2Me.M04c
