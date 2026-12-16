import Solutions.M08c_Interface
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Decode
import Solutions.M01.BinaryLogarithms.Formal.BinaryTwo.FitMinimum

noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open FixedPrimeDLP Polynomial BinaryTwo BinaryPT Matrix
set_option maxHeartbeats 1200000

namespace FitLeft

variable {K Z : Type} [Field K] {d s : ℕ}

/-- Eliminate with all right coefficients before the left ones. -/
def cols (d s : ℕ) := (Fit.cols d s).map Sum.swap

lemma mem (i : Fit.Col d s) : i ∈ cols d s :=
  List.mem_map.mpr ⟨i.swap, Fit.mem_cols _, Sum.swap_swap _⟩

def mat (d s : ℕ) (t R : Z → K) : Matrix (Option Z) (Fit.Col d s) K :=
  Matrix.of fun j => match j with
    | none => Fit.line d s 0 0 0
    | some z => Fit.line d s (t z ^ s) (t z) (R z)

def rhs : Option Z → K := (Option.elim · 1 (fun _ => 0))

def Fits (s : ℕ) (t R : Z → K) (l r : K[X]) : Prop :=
  l.coeff 0 = 1 ∧ ∀ z, l.eval (t z ^ s) = R z * r.eval (t z)

lemma spec (t R : Z → K) (v : Fit.Col d s → K) :
    mat d s t R *ᵥ v = rhs ↔
    Fits s t R (toPoly (Fit.decode v)).1 (toPoly (Fit.decode v)).2 := by
  rw [funext_iff, Option.forall]
  simp only [mulVec, mat, of_apply, Fit.line_dot, rhs, Option.elim, zero_mul,
    sub_zero, ← coeff_zero_eq_eval_zero, sub_eq_zero, Fits]

variable [DecidableEq K]

def sol (d s : ℕ) (zs : List Z) (t R : Z → K) :=
  BinaryLog.Eliminate.solve (mat d s t R) rhs (none :: zs.map some) (cols d s)

lemma minimal (zs : List Z) (t R : Z → K) (l r : K[X])
    (hl : l.natDegree ≤ d*s) (hr : r.natDegree ≤ d*s) (hf : Fits s t R l r) :
    (toPoly (Fit.decode (sol d s zs t R))).1.natDegree ≤ l.natDegree := by
  have he : mat d s t R *ᵥ Fit.encode d s l r = rhs := by
    rwa [spec, Fit.decode_encode hl hr]
  have hz := BinaryLog.Eliminate.solve_prefix (mat d s t R) rhs
    (none :: zs.map some) (cols d s) ((Fit.front d s l.natDegree).map Sum.swap)
    mem ((Fit.front_prefix ..).map _) ⟨_,he,by
      rintro (i|i) hi
      · apply coeff_eq_zero_of_natDegree_lt
        exact lt_of_not_ge fun h => hi (List.mem_map.mpr
          ⟨.inr i,(Fit.front_inr ..).mpr h,rfl⟩)
      · exact (hi (List.mem_map.mpr ⟨.inl i,Fit.front_inl ..,rfl⟩)).elim⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases hb : k < d*s+1
  · let i : Fin (d*s+1) := ⟨k,hb⟩
    refine (toPoly_coeff _ i).1.trans (hz (.inl i) ?_)
    rintro hm
    obtain ⟨a,ha,he'⟩ := List.mem_map.mp hm
    have ha' : a = .inr i := (Sum.swap_swap a).symm.trans (congrArg Sum.swap he')
    exact hk.not_ge ((Fit.front_inr _ i).mp (ha' ▸ ha))
  · exact coeff_eq_zero_of_natDegree_lt ((toPoly_degree _).1.trans_lt (by omega))

lemma fits_sol (zs : List Z) (hz : ∀ z, z ∈ zs) (t R : Z → K) (l r : K[X])
    (hl : l.natDegree ≤ d*s) (hr : r.natDegree ≤ d*s) (hf : Fits s t R l r) :
    Fits s t R (toPoly (Fit.decode (sol d s zs t R))).1
      (toPoly (Fit.decode (sol d s zs t R))).2 := by
  apply (spec ..).mp
  apply BinaryLog.Eliminate.solve_correct _ _ _ _ _ mem
  · exact ⟨Fit.encode d s l r, by rwa [spec, Fit.decode_encode hl hr]⟩
  · rintro (_|z) <;> simp [hz]

variable {I : Type} {T : I → Tree} {K Z : I → Type}
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, Pack (K i)] [∀ i, Pack (Z i)]
  {d s : I → ℕ} {zs : ∀ i, List (Z i)} {t R : ∀ i, Z i → K i}

theorem solP (hK : PField T K) (hd : P T d) (hd' : Small T d)
    (hs : P T s) (hs' : Small T s) (hz : P T zs) (ht : PF T t) (hR : PF T R) :
    PF T (fun i => sol (d i) (s i) (zs i) (t i) (R i)) := by
  have hc : P T (fun i => cols (d i) (s i)) := by
    apply (Decode.cols hd hd' hs hs').map
    intro J Y σ h a _ ha
    apply ha.sumCases
    · intro L X τ g b hb hp
      exact hp.inr.congr fun j => by rw [hb]; rfl
    · intro L X τ g b hb hp
      exact hp.inl.congr fun j => by rw [hb]; rfl
  have hj : P T (fun i => none :: (zs i).map some) :=
    (P.none T Z).cons (hz.map (by intro J Y σ h a ha hp; exact hp.some))
  unfold sol
  apply hK.solve (A := fun i => mat (d i) (s i) (t i) (R i))
    (b := fun _ => rhs) (rs := _) (cs := _)
  · intro J Y σ h a b ha hb
    apply ha.optionCases
    · intro L X τ g h0
      have k := hK.pull (h.trans g)
      exact (Decode.line k k.zero k.zero k.zero (hb.pull g)).congr fun j => by rw [h0]; rfl
    · intro L X τ g z hz' hp
      have k := hK.pull (h.trans g)
      have hv := ht (h.trans g) hp
      exact (Decode.line k (k.pow hv (hs.pull (h.trans g))) hv
        (hR (h.trans g) hp) (hb.pull g)).congr fun j => by rw [hz']; rfl
  · intro J Y σ h a ha
    exact (ha.isNone.bite (hK.one.pull h) (hK.zero.pull h)).congr fun j => by
      cases a j <;> rfl

  · exact hj
  · exact hc
  · exact fun _ => mem

end FitLeft
end FixedDLP.Prove2Me.M08c2
