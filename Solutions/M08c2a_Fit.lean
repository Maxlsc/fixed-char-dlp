import Solutions.M08c2a_Velu
noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny TauCeti.VeluPointMap M04b
set_option maxHeartbeats 2000000
open BinaryPT Polynomial BinaryTwo

namespace RatFit
open Matrix
variable {K Z : Type} [Field K] {d : ℕ}

def col (d : ℕ) : Fit.Col d 1 := .inl ⟨d,by simp⟩

def mat (d : ℕ) (t R : Z → K) : Matrix (Option Z) (Fit.Col d 1) K :=
  Matrix.of fun j => match j with
    | none => Pi.single (col d) 1
    | some z => Fit.line d 1 (t z) (t z) (R z)

def Fits (d : ℕ) (t R : Z → K) (l r : K[X]) : Prop :=
  l.coeff d = 1 ∧ ∀ z, l.eval (t z) = R z * r.eval (t z)

lemma spec (t R : Z → K) (v : Fit.Col d 1 → K) :
    mat d t R *ᵥ v = FitLeft.rhs ↔
    Fits d t R (toPoly (Fit.decode v)).1 (toPoly (Fit.decode v)).2 := by
  rw [funext_iff, Option.forall]
  have he := (toPoly_coeff (Fit.decode v) ⟨d,by simp⟩).1
  simp only [mulVec,mat, of_apply, single_dotProduct, one_mul, Fit.line_dot, FitLeft.rhs,
    Option.elim, sub_eq_zero,Fits,show (toPoly (Fit.decode v)).1.coeff d = v (col d) from he]

variable [DecidableEq K]

def sol (d : ℕ) (zs : List Z) (t R : Z → K) :=
  BinaryLog.Eliminate.solve (mat d t R) FitLeft.rhs (none :: zs.map some) (Fit.cols d 1)

/-- Fix the coefficient of degree d of the numerator in the system.
Rescale both outputs by the leading coefficient of the denominator. -/
lemma recover (zs : List Z) (hz : ∀ z, z ∈ zs) (t R : Z → K) (N D : K[X])
    (hd : 0 < d) (hn : N.natDegree = d) (hb : D.natDegree ≤ d) (hm : D.Monic)
    (hc : IsCoprime N D) (he : ∀ z, N.eval (t z) = R z * D.eval (t z))
    (hu : ∀ f g : K[X], f.natDegree ≤ 2*d → g.natDegree ≤ 2*d →
      (∀ z, f.eval (t z) = g.eval (t z)) → f = g) :
    let v := toPoly (Fit.decode (sol d zs t R))
    v.1 * C v.2.leadingCoeff⁻¹ = N ∧ v.2 * C v.2.leadingCoeff⁻¹ = D := by
  let a := N.leadingCoeff⁻¹
  have hn0 : N ≠ 0 := by intro h; simp [h] at hn; omega
  have hf : Fits d t R (N*C a) (D*C a) := by
    refine ⟨?_,fun z => by simp [he,mul_assoc]⟩
    rw [coeff_mul_C,← hn,coeff_natDegree]
    exact mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hn0)
  have hsol : mat d t R *ᵥ sol d zs t R = FitLeft.rhs := by
    apply BinaryLog.Eliminate.solve_correct _ _ _ _ _ Fit.mem_cols
    · refine ⟨Fit.encode d 1 (N*C a) (D*C a),?_⟩
      have h1 := (natDegree_mul_C_le N a).trans (by simp [hn] : N.natDegree ≤ d*1)
      have h2 := (natDegree_mul_C_le D a).trans (by simpa using hb : D.natDegree ≤ d*1)
      rwa [spec,Fit.decode_encode h1 h2]
    · rintro (_|z) <;> simp [hz]
  let v := Fit.decode (sol d zs t R)
  let l := (toPoly v).1
  let r := (toPoly v).2
  obtain ⟨hl,hr⟩ : Fits d t R l r := (spec ..).mp hsol
  have h0 : l ≠ 0 := by intro h; simp [h] at hl
  have hl' : l.natDegree ≤ d := by simpa using (toPoly_degree v).1
  have hr' : r.natDegree ≤ d := by simpa using (toPoly_degree v).2
  have hx : l*D = N*r := by
    apply hu
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
    · intro z
      simp only [eval_mul,hr,he]; ring
  obtain ⟨b,h⟩ := hc.dvd_of_dvd_mul_right (show N ∣ l*D from ⟨_,hx⟩)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (h ▸ h0 : N*b ≠ 0)
  rw [h,natDegree_mul hn0 hb0,hn] at hl'
  have heq : b = C b.leadingCoeff := by
    have he : b.natDegree = 0 := by omega
    rw [leadingCoeff,he]; exact eq_C_of_natDegree_eq_zero he
  have hrb : r = D*b := mul_left_cancel₀ hn0 (by rw [← hx,h]; ring)
  change l * C r.leadingCoeff⁻¹ = N ∧ r * C r.leadingCoeff⁻¹ = D
  rw [h,hrb,leadingCoeff_mul,hm.leadingCoeff,one_mul,mul_assoc,mul_assoc,
    show b * C b.leadingCoeff⁻¹ = 1 by
      conv => lhs; lhs; rw [heq]
      rw [← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hb0),C_1]]
  simp

variable {I : Type} {T : I → Tree} {K Z : I → Type}
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, Pack (K i)] [∀ i, Pack (Z i)]
  {d : I → ℕ} {zs : ∀ i, List (Z i)} {t R : ∀ i, Z i → K i}

theorem solP (hK : PField T K) (hd : P T d) (hd' : Small T d)
    (hz : P T zs) (ht : PF T t) (hR : PF T R) :
    PF T (fun i => sol (d i) (zs i) (t i) (R i)) := by
  have hc := BinaryPT.Decode.cols hd hd' (P.const T 1) (Small.const T 1)
  have hj : P T (fun i => none :: (zs i).map some) :=
    (P.none T Z).cons (hz.map (by intro J Y σ h a ha hp; exact hp.some))
  have hi : P T (fun i => col (d i)) := by
    have h : P T (fun i => (⟨d i,by simp⟩ : Fin (d i*1+1))) := hd
    exact h.inl
  unfold sol
  apply hK.solve (A := fun i => mat (d i) (t i) (R i))
    (b := fun _ => FitLeft.rhs) (rs := _) (cs := _)
  · intro J Y σ h a b ha hb
    apply ha.optionCases
    · intro L X τ g h0
      have k := hK.pull (h.trans g)
      exact (((hb.pull g).eq (hi.pull (h.trans g))).ite k.one k.zero).congr fun j => by
        rw [h0]; simp [mat,Pi.single_apply]
    · intro L X τ g z hz' hp
      have k := hK.pull (h.trans g)
      have hv := ht (h.trans g) hp
      exact (BinaryPT.Decode.line k hv hv
        (hR (h.trans g) hp) (hb.pull g)).congr fun j => by rw [hz']; rfl
  · intro J Y σ h a ha
    exact (ha.isNone.bite (hK.one.pull h) (hK.zero.pull h)).congr fun j => by
      cases a j <;> rfl
  · exact hj
  · exact hc
  · exact fun _ => Fit.mem_cols

theorem recoverP (hK : PField T K) (hd : P T d) (hd' : Small T d)
    (hz : P T zs) (ht : PF T t) (hR : PF T R)
    (hl : ∀ i z, z ∈ zs i) (N D : ∀ i, Polynomial (K i))
    (hp : ∀ i, 0 < d i) (hn : ∀ i, (N i).natDegree = d i)
    (hb : ∀ i, (D i).natDegree ≤ d i) (hm : ∀ i, (D i).Monic)
    (hc : ∀ i, IsCoprime (N i) (D i))
    (he : ∀ i z, (N i).eval (t i z) = R i z * (D i).eval (t i z))
    (hu : ∀ i (f g : Polynomial (K i)), f.natDegree ≤ 2*d i → g.natDegree ≤ 2*d i →
      (∀ z, f.eval (t i z) = g.eval (t i z)) → f = g) :
    PolyP T N ∧ PolyP T D := by
  let v i := Fit.decode (sol (d i) (zs i) (t i) (R i))
  have hs : PF T (fun i => sol (d i) (zs i) (t i) (R i)) := solP hK hd hd' hz ht hR
  have h1 : PF T (fun i => (v i).1) := by intro J Y σ a j hj; exact hs a hj.inl
  have h2 : PF T (fun i => (v i).2) := by intro J Y σ a j hj; exact hs a hj.inr
  have hn' := (hd.nmul (P.const T 1)).succ
  have hns := (hd'.mul (Small.const T 1)).succ
  have ha := hn'.ofFn (f := fun i => (v i).1) hns h1
  have hb' := hn'.ofFn (f := fun i => (v i).2) hns h2
  have hp1 : PolyP T (fun i => (toPoly (v i)).1) := ⟨_,ha,fun i => Synthetic.poly_ofFn _⟩
  have hp2 : PolyP T (fun i => (toPoly (v i)).2) := ⟨_,hb',fun i => Synthetic.poly_ofFn _⟩
  have htop : P T (fun i => (toPoly (v i)).2.leadingCoeff) :=
    (hK.denseTop hb').snd.congr fun i => by rw [Dense.top_spec,Synthetic.poly_ofFn]; rfl
  have hC := PolyP.constant (hK.inv htop)
  have hh i := recover _ (hl i) _ _ _ _ (hp i) (hn i) (hb i) (hm i) (hc i) (he i) (hu i)
  exact ⟨(hp1.mul hC hK).congr (fun i => (hh i).1),(hp2.mul hC hK).congr (fun i => (hh i).2)⟩

end RatFit
end FixedDLP.Prove2Me.M08c2
