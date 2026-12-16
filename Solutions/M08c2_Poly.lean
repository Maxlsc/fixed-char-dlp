import Solutions.M08c2_Fit
import Solutions.M06b_Read

noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open Polynomial BinaryTwo BinaryPT
set_option maxHeartbeats 1000000

variable {I : Type} {T : I → Tree} {K : I → Type}
  [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {f g : ∀ i, Polynomial (K i)} {v : ∀ i, K i} {n : I → ℕ}

/-- A computed list of coefficients, allowing trailing zeros. -/
def PolyP (T : I → Tree) {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    (f : ∀ i, Polynomial (K i)) : Prop :=
  ∃ a : ∀ i, List (K i), P T a ∧ ∀ i, Synthetic.poly (a i) = f i

namespace PolyP

theorem pull {J : Type} {Y : J → Tree} {σ : J → I} (hf : PolyP T f)
    (h : BinaryPT.Sub T Y σ) : PolyP Y (fun j => f (σ j)) := by
  obtain ⟨a,ha,he⟩ := hf
  exact ⟨_,ha.pull h,fun j => he (σ j)⟩

theorem congr (hf : PolyP T f) (h : ∀ i, f i = g i) : PolyP T g := funext h ▸ hf

theorem constant (hv : P T v) : PolyP T (fun i => C (v i)) :=
  ⟨_,hv.singleton,by simp [Synthetic.poly]⟩

theorem mon (hK : PField T K) (hn : P T n) (hs : Small T n) (hv : P T v) :
    PolyP T (fun i => C (v i) * X ^ n i) :=
  ⟨_,hK.denseMon hn hs hv, fun _ => Dense.mon_spec ..⟩

theorem var (hK : PField T K) : PolyP T (fun i => (X : Polynomial (K i))) :=
  ⟨_,hK.zero.cons hK.one.singleton,by simp [Synthetic.poly]⟩

theorem add (hf : PolyP T f) (hg : PolyP T g) (hK : PField T K) :
    PolyP T (fun i => f i + g i) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨_,hK.denseAdd ha hb,by simp [Dense.add_spec, he,hb']⟩

theorem mul (hf : PolyP T f) (hg : PolyP T g) (hK : PField T K) :
    PolyP T (fun i => f i * g i) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨_,hK.denseMul ha hb,by simp [Dense.mul_spec, he,hb']⟩

private def powers {F : Type} [Field F] (a : List F) : ℕ → List F
  | 0 => [1]
  | j+1 => Dense.mul (powers a j) a

theorem pow (hf : PolyP T f) (hK : PField T K) (hn : P T n) (hs : Small T n) :
    PolyP T (fun i => f i ^ n i) := by
  obtain ⟨a,ha,he⟩ := hf
  refine ⟨fun i => powers (a i) (n i),?_,?_⟩
  · apply hn.loop (A := fun i _ => List (K i)) hs (fun i => powers (a i))
    · obtain ⟨k,hk⟩ := hK.bounded.list ((hs.mul ha.length_small).succ)
      refine ⟨k,fun i j hj => hk i ⟨_,?_⟩⟩
      have hl : (powers (a i) j).length ≤ j * (a i).length + 1 := by
        clear hj
        induction j with
        | zero => simp [powers]
        | succ j ih =>
          rw [powers,Nat.succ_mul]
          exact (Dense.mul_length ..).trans (by omega)
      exact hl.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hj))
    · exact hK.one.singleton
    · intro J Y σ h j hj hp hx
      exact (hK.pull h).denseMul hx (ha.pull h)
  · intro i
    dsimp only
    generalize n i = m
    induction m with
    | zero => simp [powers, Synthetic.poly]
    | succ j ih => rw [powers,Dense.mul_spec,ih,he,pow_succ]

theorem eval (hf : PolyP T f) (hK : PField T K) (hv : P T v) :
    P T (fun i => (f i).eval (v i)) := by
  obtain ⟨a,ha,he⟩ := hf
  exact (Decode.divide hK hv ha).fst.congr fun i => by rw [← he, Synthetic.remainder]

theorem map {L : I → Type} [∀ i, Field (L i)] [∀ i, Pack (L i)] (hf : PolyP T f)
    {φ : ∀ i, K i →+* L i} (hφ : PF T (fun i z => φ i z)) :
    PolyP T (fun i => (f i).map (φ i)) := by
  obtain ⟨a,ha,he⟩ := hf
  refine ⟨_,ha.map (f := fun i z => φ i z) (by intro J Y σ h x _ hx; exact hφ h hx),fun i => ?_⟩
  dsimp only
  rw [← he]
  generalize a i = l
  induction l with
  | nil => simp [Synthetic.poly]
  | cons x xs ih => simp [Synthetic.poly, ih]

variable [∀ i, DecidableEq (K i)]

theorem deg (hf : PolyP T f) (hK : PField T K) : P T (fun i => (f i).natDegree) := by
  obtain ⟨a,ha,he⟩ := hf
  exact (hK.denseTop ha).fst.congr fun i => by rw [Dense.top_spec,he]

theorem small (hf : PolyP T f) (hK : PField T K) : Small T (fun i => (f i).natDegree) := by
  obtain ⟨a,ha,he⟩ := hf
  exact (hK.smallDenseTop ha).congr fun i => by rw [Dense.top_spec,he]

theorem testDvd (hf : PolyP T f) (hg : PolyP T g) (hK : PField T K) :
    P T (fun i => @decide (f i ∣ g i) (Classical.propDecidable _)) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  refine (hK.isZero (hK.denseTop (hK.denseRem hb ha)).snd).congr fun i =>
    Bool.eq_iff_iff.mpr ?_
  simp only [Dense.top_spec, Dense.rem_spec, he,hb',decide_eq_true_eq,
    leadingCoeff_eq_zero, EuclideanDomain.mod_eq_zero]

private lemma foldBound (l : List ℕ) (a : ℕ) : l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.mem_cons]
    rcases ih (max a x) with h|h
    · rw [h]; omega
    · exact .inr (.inr h)

theorem mult (hf : PolyP T f) (hg : PolyP T g) (hK : PField T K) :
    P T (fun i => factorMultiplicity (f i) (g i)) := by
  classical
  have hd := (hg.deg hK).succ
  have hds := (hg.small hK).succ
  let l := fun i => (List.range ((g i).natDegree+1)).filter (fun j => decide (f i ^ j ∣ g i))
  have hl : P T l := by
    apply (hd.range hds).filter
    intro J Y σ h j hj hp
    have k := hK.pull h
    have hj' : Small Y j := (hds.pull h).mono fun t => (List.mem_range.mp (hj t)).le
    exact ((hf.pull h).pow k hp hj').testDvd (hg.pull h) k
  apply hl.foldl (f := fun _ => max) (P.const T 0)
  · intro J Y σ h a b ha hb
    exact ha.nmax hb
  · obtain ⟨k,hk⟩ := (Bounded.fin hd)
    refine ⟨k, fun i j _ => hk i ⟨_, ?_⟩⟩
    rcases foldBound ((l i).take j) 0 with he | hmem
    · rw [he]; omega
    exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hmem)).1

end PolyP
end FixedDLP.Prove2Me.M08c2
