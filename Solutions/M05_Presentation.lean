import Solutions.M05ab_Geometric
import Solutions.M05a_Field
import Solutions.M05a_Frobenius
import Solutions.M05a_Incidence

noncomputable section
namespace FixedDLP.Prove2Me
open FixedPrimeDLP FixedDLP
set_option maxHeartbeats 3000000

namespace M05a
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
    (G : CurvePackage I) (X : Extension G.fiber.k G.core.eta)
    (D : Descent G.core.E1 G.core.eta X.L X.u)

theorem double_ne {t : T1 G} (ht : t ∈ twoImage (T1 G)) (hn : t ≠ 0) :
    2 • t ≠ 0 := by
  intro e
  let z : twoImage (T1 G) := ⟨t,ht⟩
  have h : addOrderOf z ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (Subtype.ext e)
  have h' := (Nat.prime_two.eq_one_or_self_of_dvd _ h).resolve_left
    (fun eq => hn (congrArg Subtype.val (show z = 0 by simpa [eq] using addOrderOf_nsmul_eq_zero z)))
  have hd := addOrderOf_dvd_natCard z
  rw [h'] at hd
  exact (by decide : 2 ≠ 1) ((Nat.coprime_two_left.mpr G.core.T0_odd).eq_one_of_dvd hd)

theorem four_ne (r : T0Nonzero G) : 4 • D.T r.val ≠ 0 := by
  rw [← map_nsmul,map_ne_zero_iff _ D.ti,show 4 = 2*2 from rfl,mul_smul]
  exact double_ne G ((twoImage _).nsmul_mem r.property.1 _) (double_ne G r.property.1 r.property.2)

theorem sqrt_ne : X.u ≠ 0 := fun e => X.outside ⟨0,(map_zero _).trans e.symm⟩

theorem two_ext (hp : 3 ≤ p) : (2 : X.L) ≠ 0 := by
  simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap G.fiber.k X.L)).mpr (two_ne hp)

theorem chord_shift {center : EC G.core.E1 X.L} {cb : G.core.E1.Point}
    (hc : center + D.σ center = D.T G.core.b) (hd : center - D.σ center = D.R cb) :
    D.T G.core.b + D.R G.core.Rstar - center - center = D.R (G.core.Rstar - cb) := by
  rw [map_sub,← hd,← hc]; abel

abbrev centered (center : EC G.core.E1 X.L) :=
  chart X.u (sqrt_ne G X) (D.T G.core.b) (D.R G.core.Rstar) center

open scoped Classical in
open BinarySecant.Dual in
theorem scene_at (hp : 3 ≤ p) {center : EC G.core.E1 X.L} {cb : G.core.E1.Point}
    (hc : center + D.σ center = D.T G.core.b) (hd : center - D.σ center = D.R cb)
    (hne : cb ≠ G.core.Rstar) :
    ∃ B : Chart (EC (G.core.E1.map (algebraMap G.fiber.k X.L)) (AlgebraicClosure X.L))
        (AlgebraicClosure X.L),
      Nonempty (Scene G.fiber.k X.L (AlgebraicClosure X.L) D.σ (centered G X D center) B) := by
  classical
  let E := G.core.E1.map (algebraMap G.fiber.k X.L)
  let C := centered G X D center
  have : E.curve.IsElliptic := ell_map _ _ (mkElliptic _ G.core.E1_separable (two_ne hp))
  have hn : C.b ≠ 0 := (map_ne_zero_iff _ D.ti).mpr G.core.b_nonzero
  have bn : -C.b = C.b := by
    have he : 2 • C.b = 0 := by
      change 2 • D.T G.core.b = _
      rw [← map_nsmul,G.core.b_two_torsion,map_zero]
    rw [two_nsmul,add_eq_zero_iff_eq_neg] at he
    exact he.symm
  have sb : D.σ C.b = C.b := D.tfix _
  have sa : D.σ C.A = -C.A := D.ranti _
  have na : C.A ≠ -C.A := by
    rw [ne_eq,← add_eq_zero_iff_eq_neg,← two_nsmul]
    change 2 • D.R G.core.Rstar ≠ 0
    rw [← map_nsmul,map_ne_zero_iff _ D.ri]
    exact twiceR G
  have nd (t) (ht : D.σ t = t) : t+t ≠ C.b := by
    obtain ⟨z,rfl⟩ := (D.fix _).mp ht
    exact fun e => G.core.b_outside_T0 ⟨z,by rw [two_nsmul]; exact D.ti ((map_add _ _ _).trans e)⟩
  have h2 := two_ext G X hp
  obtain ⟨a,y,hxy⟩ := xy hn
  have hy : y = 0 := by
    have e := hxy.neg.Y
    rw [bn,hxy.Y,Option.some.injEq] at e
    exact (mul_eq_zero.mp (show 2*y = 0 by rw [two_mul,add_eq_zero_iff_eq_neg]; exact e)).resolve_left h2
  subst y
  have fa : fr G.fiber.k X.L a = a := by
    have e := D.sx C.b
    rw [sb,hxy.X,Option.map_some,Option.some.injEq] at e
    exact e.symm
  have hs : C.b + C.A - center - center ≠ 0 := by
    change D.T G.core.b + D.R G.core.Rstar - center - center ≠ 0
    rw [chord_shift G X D hc hd,map_ne_zero_iff _ D.ri]
    exact sub_ne_zero.mpr hne.symm
  have em : E.map (fr G.fiber.k X.L) = E := by simp [E,CubicModel.map]
  have fu := fr_root X.square X.outside
  obtain ⟨B,⟨J⟩⟩ := link (E:=E) (L:=AlgebraicClosure X.L) h2 inferInstance X.size em
    D.σ D.sx D.sy (sqrt_ne G X) fu hxy bn sb sa na hc hs
  change Link G.fiber.k X.L (AlgebraicClosure X.L) D.σ C B at J
  have fh (t) : C.h (D.σ t) = (C.h t).map (fr G.fiber.k X.L) := by
    apply Option.map_injective (algebraMap X.L (AlgebraicClosure X.L)).injective
    rw [← J.eh,← J.comm,J.fh,J.eh,fr_opt]
  obtain ⟨dv⟩ := divisors D.σ C.b C.h sb nd (by
    intro t w
    rw [C.middle,eq_comm (a:=t),eq_sub_iff_add_eq,add_comm w t]) fh
    (mid_onto (E:=E) X.size h2 hxy fa (fr_base _) (fr_base _) (sqrt_ne G X) fu)
  exact ⟨B,⟨⟨J,X.size,sb,sa,na,nd,dv⟩⟩⟩

theorem choose_center (hp : 3 ≤ p) :
    ∃ (center : EC G.core.E1 X.L) (cb : G.core.E1.Point),
      center + D.σ center = D.T G.core.b ∧ center - D.σ center = D.R cb ∧ cb ≠ G.core.Rstar := by
  obtain ⟨z,hz⟩ := D.trace (card_EC G hp X) G.core.b
  obtain ⟨w,hw⟩ := (D.anti (z-D.σ z)).mp (by rw [map_sub,D.inv,neg_sub])
  by_cases he : w = G.core.Rstar
  · subst w
    refine ⟨z + D.R G.core.Rstar,G.core.Rstar + 2 • G.core.Rstar,?_,?_,?_⟩
    · rw [map_add,D.ranti,← hz]; abel
    · rw [map_add,D.ranti,map_add,map_nsmul,hw]; abel
    · exact fun e => twiceR G (add_left_cancel (e.trans (add_zero _).symm))
  exact ⟨z,w,hz,hw.symm,he⟩

end M05a

open M05a

set_option linter.unusedVariables false in
/-- Assemble the presentation over the supplied quadratic field, keeping its maps and
the chosen center as definitional projections. -/
noncomputable def buildAlgebraicPresentationAt (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (G : CurvePackage I)
    (X : M05a.Extension G.fiber.k G.core.eta)
    (D : M05a.Descent G.core.E1 G.core.eta X.L X.u)
    (center : M05a.EC G.core.E1 X.L) (cb : G.core.E1.Point)
    (hcenter : center + D.σ center = D.T G.core.b)
    (hcb : center - D.σ center = D.R cb)
    (hcb_ne : cb ≠ G.core.Rstar) : AlgebraicQuarticPresentation G := by
  classical
  let C := centered G X D center
  let B := Classical.choose (scene_at G X D hp3 hcenter hcb hcb_ne)
  let S : Scene G.fiber.k X.L (AlgebraicClosure X.L) D.σ C B :=
    Classical.choice (Classical.choose_spec (scene_at G X D hp3 hcenter hcb hcb_ne))
  have fu := fr_root X.square X.outside
  have coords := segre_coords (L:=AlgebraicClosure X.L) X.size fu
  let s := Classical.choose coords
  have hs := Classical.choose_spec coords
  let R (r : T0Nonzero G) : PlaneRow S s (D.T r.val) :=
    Classical.choice (plane_row S (two_ext G X hp3) (sqrt_ne G X) fu hs.2
      (D.tfix _) (four_ne G X D r))
  let Q : QuarticCirclePresentation G := {
    k2 := X.L
    finite_points := Fintype.ofFinite _
    sqrtEta := X.u
    sqrtEta_square := X.square
    sqrtEta_not_base := X.outside
    quadratic_degree := X.degree
    cardinality := by rw [← G.fiber.card_k]; exact X.size
    sigma := D.σ
    involution := D.inv
    sigma_x := by rw [← G.fiber.card_k]; exact D.sx
    sigma_y := by rw [← G.fiber.card_k]; exact D.sy
    rational := D.R
    rational_injective := D.ri
    rational_x := D.rx
    rational_y := D.ry
    twisted := D.T
    twisted_x := D.tx
    twisted_y := D.ty
    twisted_injective := D.ti
    twisted_fixed := D.tfix
    fixed_image := D.fix
    anti_fixed_image := D.anti
    trace_surjective := D.trace (card_EC G hp3 X)
    index := G.core.coset_index.comp D.diff
    index_agrees := fun t v e => congrArg G.core.coset_index (D.agrees t v e)
    plus := C.u
    minus := C.v
    minus_translation := fun _ => rfl
    plus_fibers := by
      intro t v
      rw [C.plus,eq_comm (a:=t),eq_sub_iff_add_eq,add_comm v t]; rfl
    minus_fibers := by
      intro t v
      rw [C.minus,eq_comm (a:=t),eq_sub_iff_add_eq (a:=v),add_comm v t]; rfl
    quartic_embedding := pair_inj S.na
    descent := by rw [← G.fiber.card_k]; exact S.descent
    divisors := S.dv.div
    divisor_degree := S.dv.card
    divisor_distinct := S.dv.nodup
    divisor_sum := S.dv.sum
    divisor_fixed := S.dv.fix
    divisor_complete := S.dv.complete
    planes := fun r => (R r).row.plane
    plane_nonzero := by rw [← G.fiber.card_k]; exact fun r => (R r).row.nz
    plane_degree := fun _ _ _ => degree _ _
    plane_splits := by rw [← G.fiber.card_k]; exact fun _ _ _ => split_sum _ X.size
    plane_section := by rw [← G.fiber.card_k]; exact fun r => (R r).section_iff
    sampleLift := fun z => Classical.choose (sample G hp3 z)
    sampleLift_x := fun z => (Classical.choose_spec (sample G hp3 z)).1
    sampleLift_image := fun z => (Classical.choose_spec (sample G hp3 z)).2 }
  have interior {x : Option X.L} (hx : ¬ IsBoundary Q x) (t) (ht : D.σ t = t) :
      C.u t ≠ x := by
    obtain ⟨w,rfl⟩ := (D.fix _).mp ht
    exact fun e => hx ⟨w,e⟩
  let bp : BilinearQuarticPresentation G := {
    pres := Q
    segre := s
    segre_nonzero := hs.1
    planeCoeffs := fun r => (R r).row.coeff
    plane_bilinear_eval := by
      rw [← G.fiber.card_k]
      exact fun r => (R r).row.grid_eval
    boundary_rank_one_line := by
      intro t
      obtain ⟨d,hd⟩ := S.label (Or.inl (D.tfix t))
      refine ⟨line d,line_nz _,fun e => ?_⟩
      change S.dv.div e = {D.T t,D.T (G.core.b-t)} ↔ _
      rw [map_sub]; exact S.rank_line hd e
    boundary_tensor_factor := by
      intro r t
      obtain ⟨a,u,v,ha,hu,hv,hd,he,hm⟩ := (R r).factor (D.tfix t)
      refine ⟨a,u,v,ha,hu,hv,?_,?_,hm⟩
      · intro d
        change S.dv.div d = {D.T (t+r.val),D.T (G.core.b-(t+r.val))} ↔ _
        rw [map_sub,map_add]; exact hd d
      · intro e
        change S.dv.div e = {D.T (t-r.val),D.T (G.core.b-(t-r.val))} ↔ _
        simp only [map_sub]; exact he e
    interior_det_nonzero := fun r _ hx => (R r).det_ne (interior hx)
    det_proportional_on_quadric := fun r w => (R r).det_scale (R w)
    curve_vanishing_principle := by
      rintro c ⟨t₁,t₂,t₃,t₄,t₅,hn',hz⟩
      exact S.vanishing D.T D.ti D.tfix c _ (hs.2 c) [t₁,t₂,t₃,t₄,t₅] hn' rfl hz
    tangent_ruling_equivalence := by
      intro r w hd ha x y hx hy
      have h₁ : 2 • (D.T w.val - D.T r.val) ≠ 0 := by
        rw [← map_sub,← map_nsmul,map_ne_zero_iff _ D.ti]
        exact double_ne G ((twoImage _).sub_mem w.property.1 r.property.1) (sub_ne_zero.mpr hd)
      have h₂ : 2 • (D.T w.val + D.T r.val) ≠ 0 := by
        rw [← map_add,← map_nsmul,map_ne_zero_iff _ D.ti]
        exact double_ne G ((twoImage _).add_mem w.property.1 r.property.1)
          (mt add_eq_zero_iff_eq_neg.mp ha)
      rw [← G.fiber.card_k]
      exact (R r).tangent_iff (R w) h₁ h₂ (interior hx) (interior hy) }
  refine ⟨bp,center,hcenter,cb,hcb,fun t => ?_⟩
  change pen (D.T G.core.b + D.R G.core.Rstar - center - center) (t-center) =
    pen (D.R (G.core.Rstar - cb)) (t-center)
  rw [chord_shift G X D hcenter hcb]


/-- The centered construction preserves all seven supplied data by reduction. -/
theorem sol_m05a_algebraic_presentation_at (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (G : CurvePackage I)
    (X : M05a.Extension G.fiber.k G.core.eta)
    (D : M05a.Descent G.core.E1 G.core.eta X.L X.u)
    (center : M05a.EC G.core.E1 X.L) (cb : G.core.E1.Point)
    (hcenter : center + D.σ center = D.T G.core.b)
    (hcb : center - D.σ center = D.R cb)
    (hcb_ne : cb ≠ G.core.Rstar) :
    let AP := buildAlgebraicPresentationAt p hp hp3 hn I P hL G X D center cb hcenter hcb hcb_ne
    AP.bp.pres.k2 = X.L ∧ AP.bp.pres.sqrtEta = X.u ∧ AP.bp.pres.sigma = D.σ ∧
      AP.bp.pres.rational = D.R ∧ AP.bp.pres.twisted = D.T ∧ AP.center = center ∧ AP.cb = cb :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sol_m05a_algebraic_presentation (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (G : CurvePackage I) :
    Nonempty (AlgebraicQuarticPresentation G) := by
  obtain ⟨X⟩ := M05a.extension G.core.eta_nonsquare
  obtain ⟨D⟩ := M05a.descent G.core.E1 G.core.eta_nonzero X.square X.outside X.size
  obtain ⟨center,cb,hcenter,hcb,hne⟩ := choose_center G X D hp3
  exact ⟨buildAlgebraicPresentationAt p hp hp3 hn I P hL G X D center cb hcenter hcb hne⟩

theorem sol_m05a_presentation (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (G : CurvePackage I) :
    Nonempty (BilinearQuarticPresentation G) := by
  obtain ⟨AP⟩ := sol_m05a_algebraic_presentation p hp hp3 hn I P hL G
  exact ⟨AP.bp⟩

#print axioms buildAlgebraicPresentationAt
#print axioms sol_m05a_algebraic_presentation_at
#print axioms sol_m05a_algebraic_presentation
#print axioms sol_m05a_presentation

end FixedDLP.Prove2Me
