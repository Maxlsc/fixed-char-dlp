import Solutions.M08c1_Rabin
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Fit
import Mathlib.FieldTheory.Finite.Trace

/-! Trace coordinates in fixed prime characteristic. The trace dual witnesses
consistency, while the program computes its weights by solving over the large field.
Adapted from the MIT-licensed BinaryHecke.BinaryRoots and BinaryPT.TraceGram. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

namespace Split
open Matrix BinaryLog

section
variable {L : Type} [Field L] {p m : ℕ}

def tr (p m : ℕ) (x : L) := ∑ j ∈ Finset.range m, x ^ (p ^ j)

theorem tr_succ [Fact p.Prime] [CharP L p] (x : L) (m : ℕ) :
    tr p (m+1) x = tr p m x ^ p + x := by
  unfold tr
  rw [Finset.sum_range_succ',← frobenius_def p,map_sum]
  simp only [pow_succ p, pow_mul, frobenius_def,pow_zero,pow_one]

def gram (p : ℕ) (b : Fin m → L) : Matrix (Fin m) (Fin m) L :=
  Matrix.of fun i j => tr p m (b i * b j)

def weights [DecidableEq L] (p : ℕ) (b : Fin m → L) : Fin m → L :=
  Eliminate.solve (gram p b) b (List.finRange m) (List.finRange m)

def pairs [DecidableEq L] (p : ℕ) (b : Fin m → L) : List (L × L) :=
  List.ofFn fun i => (b i, weights p b i)

def decode (p m : ℕ) (vs : List (L × L)) (z : L) : L :=
  (vs.map fun v => tr p m (z * v.1) * v.2).sum

variable [Fact p.Prime] [Fintype L] [Algebra (ZMod p) L]

theorem tr_eq (hm : Module.finrank (ZMod p) L = m) (x : L) :
    tr p m x = algebraMap (ZMod p) L (Algebra.trace (ZMod p) L x) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, hm]
  rfl

theorem tr_digit (hm : Module.finrank (ZMod p) L = m) (x : L) :
    ∃ c : Fin p, tr p m x = (c.val : L) := by
  rw [tr_eq hm]
  let u := Algebra.trace (ZMod p) L x
  refine ⟨⟨u.val,ZMod.val_lt _⟩,?_⟩
  change algebraMap (ZMod p) L u = (u.val : L)
  rw [← map_natCast (algebraMap (ZMod p) L), ZMod.natCast_zmod_val]

omit [Fintype L] in
theorem rank (b : Module.Basis (Fin m) (ZMod p) L) : Module.finrank (ZMod p) L = m := by
  rw [Module.finrank_eq_card_basis b,Fintype.card_fin]

theorem dual (b : Module.Basis (Fin m) (ZMod p) L) (z : L) :
    ∑ j, tr p m (z * b j) * b.traceDual j = z := by
  refine Eq.trans ?_ (b.traceDual.sum_repr z)
  apply Finset.sum_congr rfl
  intro j _
  rw [Module.Basis.traceDual_repr_apply,Algebra.traceForm_apply,Algebra.smul_def,tr_eq (rank b)]

theorem decode_pairs [DecidableEq L] (b : Module.Basis (Fin m) (ZMod p) L) (z : L) :
    decode p m (pairs p b) z = z := by
  have hs : gram p b *ᵥ weights p b = ⇑b := by
    apply Eliminate.solve_correct _ _ _ _ (fun j => List.mem_finRange j)
      (fun j => List.mem_finRange j)
    exact ⟨b.traceDual,funext fun i => dual b (b i)⟩
  have he (i : Fin m) : ∑ j, tr p m (b i * b j) * weights p b j = b i :=
    congrFun hs i
  rw [decode,pairs,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply]
  calc
    _ = ∑ j, tr p m ((∑ i, b.repr z i • b i) * b j) * weights p b j := by rw [b.sum_repr]
    _ = ∑ i, b.repr z i • (∑ j, tr p m (b i * b j) * weights p b j) := by
      simp only [tr_eq (rank b), Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
        Finset.smul_sum]
      simp only [smul_eq_mul, Algebra.smul_def, map_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = z := by simp only [he,b.sum_repr]

end

variable {I : Type} {T : I → Tree} {F : I → Type} [∀ i, Field (F i)] [∀ i, Pack (F i)]
  {m : I → ℕ} {b : ∀ i, Fin (m i) → F i}

theorem trP (p : ℕ) (hF : PField T F) (hm : P T m) (hs : Small T m)
    {x : ∀ i, F i} (hx : P T x) :
    P T (fun i => tr p (m i) (x i)) := by
  let st (i : I) (j : ℕ) := (tr p j (x i), (x i) ^ (p ^ j : ℕ))
  refine (hm.loop hs st ?_ ?_ ?_).fst
  · obtain ⟨k, hk⟩ := hF.bounded.prod hF.bounded
    exact ⟨k, fun i j _ => hk i (st i j)⟩
  · exact (hF.zero.pair hx).congr fun i => by simp [st,tr]
  · intro J Y σ h j _ _ hst
    have k := hF.pull h
    refine ((k.add hst.fst hst.snd).pair (k.pow hst.snd (P.const Y p))).congr ?_
    intro t
    simp only [st,tr,Finset.sum_range_succ,pow_succ p,pow_mul]

theorem pairsP [∀ i, DecidableEq (F i)] (p : ℕ) (hF : PField T F) (hm : P T m)
    (hs : Small T m) (hb : PF T b) : P T (fun i => pairs p (b i)) := by
  have hg : PF₂ T (fun i j k => gram p (b i) j k) := by
    intro J Y σ h u v hu hv
    exact trP p (hF.pull h) (hm.pull h) (hs.pull h) ((hF.pull h).mul (hb h hu) (hb h hv))
  have hc := hm.finRange hs
  have hw : PF T (fun i => weights p (b i)) :=
    hF.solve (A := fun i => gram p (b i)) hg hb hc hc (fun _ j => List.mem_finRange j)
  apply hm.ofFn hs
  intro J Y σ h j hj
  exact (hb h hj).pair (hw h hj)

end Split
end FixedDLP.Prove2Me.M08c1
