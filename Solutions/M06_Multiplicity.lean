import Definitions.Def_FixedDLP_CircleAndRecovery
import Solutions.M06_Arithmetic
import Solutions.M06_FieldPower
import Solutions.M06a_Algebra
import Solutions.M06a_Local
import Solutions.M06a_Indicator
import Solutions.M06a_Projection
import Solutions.M06a_Residue
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Multiplicity estimate for the odd-characteristic interpolation domain. -/
namespace OddCharCore
open Polynomial

/-- The one-variable estimate, with the base field, coefficient field and
field of the root kept distinct. -/
theorem cubic_multiplicity {p e s d : ℕ} [Fact p.Prime]
    {k J K : Type*} [Field k] [Fintype k] [Field J] [Field K]
    [CharP k p] [CharP J p] (ι : k →+* J) (φ : J →+* K)
    (hp3 : 3 ≤ p) (he : 2 ≤ e) (hs : s = p^e)
    (hsize : 8*d+40 ≤ s) (hd : (4*d+16)*p ≤ s)
    (hc : Fintype.card k = s*s) (hfix : ∀ x : k, (x^s)^s = x)
    (f : k[X]) (hf : f.natDegree = 3) (hsep : f.Separable)
    (hord : (f^((p-1)/2)).coeff (p-1) ≠ 0)
    (W G : J[X]) (hw : W ≠ 0) (dw : W.natDegree ≤ d*s) (dg : G.natDegree ≤ d*s)
    (hm : ∀ x : k, f.eval x ^ ((s*s-1)/2) = -1 → W.eval (ι x) = G.eval (ι x ^ s))
    (ξ : K) (hξ : ((f.map ι).map φ).eval ξ ≠ 0) :
    (W.map φ).rootMultiplicity ξ % s ≤ 2*d+5 := by
  have hp : p.Prime := Fact.out
  have ho : Odd s := by rw [hs]; exact (hp.odd_of_ne_two (by omega)).pow
  let : CharP K p := CharP.of_ringHom_of_ne_zero φ p hp.ne_zero
  obtain ⟨τ,hz,hn⟩ := cubic_power_hasse_shift p hp hp3 f hf.le hord
  let F := taylor τ f
  let W₁ := taylor (ι τ) W
  let G₁ := taylor (ι τ ^ s) G
  have hF : F.natDegree = 3 := (natDegree_taylor f τ).trans hf
  have hnF : F ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hF
    contradiction
  have hsF : F.rootMultiplicity 0 ≤ 1 := by
    have ht := taylor_order f τ τ
    rw [sub_self] at ht
    exact ht.trans_le (rootMultiplicity_le_one_of_separable hsep τ)
  obtain ⟨δ,g,hδ,hfg,hg⟩ := simple_origin F hnF hsF
  have hmap (i : ℕ) : ((F.map ι)^((p-1)/2)).coeff i =
      ι (((f^((p-1)/2)).comp (X+C τ)).coeff i) := by
    rw [← Polynomial.map_pow, coeff_map, ← taylor_apply, taylor_pow]
  obtain ⟨t,R,hpivot⟩ := cubic_pivot hp3 he hs hd (F.map ι)
    (by rwa [natDegree_map]) (by rw [hmap,hz,map_zero])
    (by rw [hmap]; exact (map_ne_zero_iff ι ι.injective).mpr hn)
    δ (g.map ι) hδ (by rw [hfg, Polynomial.map_mul, Polynomial.map_pow, map_X])
    (by rw [coeff_map]; exact (map_ne_zero_iff ι ι.injective).mpr hg)
  have hm₁ (x : k) (hx : F.eval x ^ ((s*s-1)/2) = -1) :
      W₁.eval (ι x) = G₁.eval (ι x ^ s) := by
    unfold F at hx
    rw [taylor_eval] at hx
    have hsum : (ι x + ι τ)^s = ι x ^ s + ι τ ^ s := by rw [hs, add_pow_char_pow]
    simpa only [W₁, G₁, taylor_eval, map_add, hsum] using hm (x+τ) hx
  have dw₁ : W₁.natDegree ≤ d*s := by simpa only [W₁, natDegree_taylor] using dw
  have dg₁ : G₁.natDegree ≤ d*s := by simpa only [G₁, natDegree_taylor] using dg
  obtain ⟨A,B,ha,hb,da,db,hcon⟩ := indicator_fold ι hs ho hc hfix hsize F W₁ G₁
    _ rfl hpivot.u_lt dg₁ hm₁
  obtain ⟨P,Q,hP,hQ,hshort⟩ := hpivot.decompose hs ha hb da db dw₁ hcon
  have hshort' := congrArg (Polynomial.map φ) hshort
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow] at hshort'
  have hw₁ : W₁.map φ ≠ 0 := Polynomial.map_ne_zero ((taylor_eq_zero _ _).not.mpr hw)
  have hξ' : ((F.map ι).map φ).eval (ξ-φ (ι τ)) ≠ 0 := by
    unfold F
    rwa [map_taylor, map_taylor, taylor_eval_sub]
  have hbound := short_pair_bound hs ho (by omega : 0 < d+2) _ (by rwa [natDegree_map,
    natDegree_map]) _ hξ' (hP.map φ) (hQ.map φ) (hshort' ▸ hw₁)
  rw [← hshort', show W₁.map φ = taylor (φ (ι τ)) (W.map φ) from map_taylor ..,
    taylor_order] at hbound
  omega
end OddCharCore

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP Polynomial

theorem sol_m06a_multiplicity_estimate (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) {n : Nat} {f g h : Word p} (hn : 0 < n)
    (I : FieldModel p n f g h) (P : ParameterFacts p n)
    (F : Fiber p n I) (D : InterpolationInstance F) :
    MultiplicityEstimate D := by
  let : Fact p.Prime := ⟨hp⟩
  -- The estimate uses only the scale bounds from the positive-degree schedule.
  have _ := hn
  intro W A hW dw da hm K inst φ ξ hξ
  obtain ⟨hsize,hd⟩ := m06_interpolation_scale_bounds p n P
  have hc : Fintype.card F.k = auxiliaryS p n * auxiliaryS p n := by
    rw [F.card_k, auxiliaryQ, pow_two]
  have hf : D.cubic.polynomial.natDegree = 3 := by
    simpa only [CubicModel.polynomial, map_one, one_mul] using
      natDegree_cubic (b := D.cubic.a2) (c := D.cubic.a1) (d := D.cubic.a0)
        (one_ne_zero : (1 : F.k) ≠ 0)
  refine (OddCharCore.cubic_multiplicity (algebraMap F.k F.J) φ hp3
    (auxiliaryExponent_ge_two p n) rfl hsize hd hc (m06_sPower_involutive F)
    _ hf D.cubic_separable D.cubic_ordinary W A hW dw da ?_ ξ hξ).trans (by omega)
  intro x hx
  apply hm ⟨x, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [auxiliaryQ, pow_two]⟩

#print axioms sol_m06a_multiplicity_estimate

end FixedDLP.Prove2Me
