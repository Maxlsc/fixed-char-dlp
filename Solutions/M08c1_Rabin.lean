import Solutions.M08c_Interface
import Solutions.M08b_FieldProg

/-! Variable-cardinality version of the M08b Rabin program. Since the cardinality
is small, even the unreduced power has polynomial length between reductions. -/

noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

open M08b Polynomial

variable {I : Type} {T : I → Tree} {K : I → Type}
  [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {f v : ∀ i, List (K i)} {q j : I → ℕ}

theorem power_length {L : Type} [Field L] (u : List L) (n : ℕ) :
    (power u n).length ≤ n * u.length + 1 := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power, Nat.succ_mul]
    exact (Dense.mul_length _ _).trans (by omega)

theorem powerProgram (hK : PField T K) (hv : P T v) (hq : P T q) (hs : Small T q) :
    P T (fun i => power (v i) (q i)) := by
  refine hq.loop (A := fun i _ => List (K i)) hs (fun i => power (v i)) ?_
    hK.one.singleton ?_
  · obtain ⟨k,hk⟩ := hK.bounded.list (hs.mul hv.length_small).succ
    exact ⟨k,fun i r hr => hk i ⟨_, (power_length _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _)⟩⟩
  · intro J Y σ h k _ _ hu
    exact (hK.pull h).denseMul hu (hv.pull h)

variable [∀ i, DecidableEq (K i)]

theorem frobProgram (hq : P T q) (hqs : Small T q) (hK : PField T K) (hf : P T f)
    (hd : ∀ i, 0 < (Synthetic.poly (f i)).natDegree) (hj : P T j) (hs : Small T j) :
    P T (fun i => frob (q i) (f i) (j i)) := by
  refine hj.loop (A := fun i _ => List (K i)) hs (fun i => frob (q i) (f i)) ?_
    (hK.zero.cons hK.one.singleton) ?_
  · obtain ⟨k,hk⟩ := hK.bounded.list (hf.length_small.max (Small.const T 2))
    refine ⟨k,fun i r _ => hk i ⟨_, ?_⟩⟩
    cases r with
    | zero => exact le_max_right _ _
    | succ r =>
      rw [frob]
      refine (Dense.rem_length _ _).trans (le_trans ?_ (le_max_left _ _))
      have hp := hd i
      have ht := VectorField.Cost.top_lt (f i) (fun he => by simp [he] at hp)
      have hu := natDegree_mod_lt (Synthetic.poly (power (frob (q i) (f i) r) (q i))) hp.ne'
      omega
  · intro J Y σ h k _ _ hv
    exact (hK.pull h).denseRem
      (powerProgram (hK.pull h) hv (hq.pull h) (hqs.pull h)) (hf.pull h)

theorem rabinProgram (hq : P T q) (hqs : Small T q) (hK : PField T K) :
    PF T (fun i => rabin (K := K i) (q i)) := by
  intro L Z τ g f hf
  have hk := hK.pull g
  have hd := (hk.denseTop hf).fst
  have hs := hk.smallDenseTop hf
  apply ((P.const Z 0).nlt hd).boolCases
  · intro J Y σ h ht
    have hpos (i : J) : 0 < (Synthetic.poly (f (σ i))).natDegree := by
      simpa only [Dense.top_spec] using of_decide_eq_true (ht i)
    have hb := (hs.div (fun _ => 2)).pull h
    have hr := ((hd.ndiv (P.const Z 2)).pull h).range hb
    refine (hr.all (p := fun i k =>
      Rabin.compareX (f (σ i)) (frob (q (τ (σ i))) (f (σ i)) (k+1))) ?_).congr
      (fun i => by simp only [rabin, ht i, Bool.true_and])
    intro U V ρ u j hj hp
    have hu := hk.pull (h.trans u)
    have ha := hf.pull (h.trans u)
    have t := g.trans (h.trans u)
    exact hu.rabinCompare ha (frobProgram (hq.pull t) (hqs.pull t) hu ha
      (fun i => hpos (ρ i)) hp.succ ((hb.pull u).mono fun i => List.mem_range.mp (hj i)))
  · intro J Y σ _ hz
    exact (P.const Y false).congr fun i => by simp only [rabin, hz i, Bool.false_and]

end FixedDLP.Prove2Me.M08c1
