import Solutions.M08c1_Bounds

/-! Uniform polynomial-time implementation of the p-way root finder.
Adapted from the MIT-licensed BinaryPT.Roots. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

namespace Split

variable {I : Type} {T : I → Tree} {F : I → Type}
  [∀ i, Field (F i)] [∀ i, Pack (F i)] [∀ i, DecidableEq (F i)]
  {m : I → ℕ} {f : ∀ i, List (F i)}

theorem traceModP (p : ℕ) (hF : PField T F) (hf : P T f)
    (hd : ∀ i, (Dense.top (f i)).1 ≠ 0) {a : ∀ i, F i} (ha : P T a) (hm : P T m)
    (hs : Small T m) : P T (fun i => traceMod p (f i) (a i) (m i)) := by
  refine hm.loop hs (fun i => traceMod p (f i) (a i)) ?_ P.nil ?_
  · obtain ⟨d, h⟩ := hF.bounded.list (hF.smallDenseTop hf)
    refine ⟨d, fun i j _ => ?_⟩
    have hdeg := hd i
    simp only [Dense.top_spec] at hdeg
    exact h i ⟨_,by rw [Dense.top_spec]; exact traceMod_length _ _ _ _ hdeg⟩
  · intro J Y σ h j _ _ ht
    have k := hF.pull h
    have mon := k.denseMon (P.const Y 1) (Small.const Y 1) (ha.pull h)
    exact k.denseRem (k.denseAdd (powerProgram k ht (P.const Y p) (Small.const Y p)) mon)
      (hf.pull h)

theorem childrenP (p : ℕ) (hF : PField T F) (hm : P T m) (hs : Small T m)
    {v : ∀ i, F i × F i} {u : ∀ i, Node (F i)} (hv : P T v) (hu : P T u) :
    P T (fun i => children p (m i) (v i) (u i)) := by
  apply ((hF.denseTop hu.snd).fst.eq (P.const T 0)).boolCases
  · intro J Y σ h hz
    exact P.nil.congr fun i => (ite_eq_left (of_decide_eq_true (hz i))).symm
  · intro J Y σ h hn
    have k := hF.pull h
    have f' := hu.snd.pull h
    have g := traceModP p k f' (fun i => of_decide_eq_false (hn i)) (hv.fst.pull h)
      (hm.pull h) (hs.pull h)
    unfold children
    simp only [ite_eq_right (of_decide_eq_false (hn _))]
    apply (P.const Y p).ofFn (Small.const Y p)
    intro L Z τ t c hc
    have l := k.pull t
    have a := l.natCast hc.finVal
    have x := l.add (hu.fst.pull (h.trans t)) (l.mul a (hv.snd.pull (h.trans t)))
    exact x.pair (l.denseGcd (f'.pull t) (l.denseAdd (g.pull t) (l.neg a).singleton))

theorem rootsP (p : ℕ) [∀ i, CharP (F i) p] (hF : PField T F)
    (hm : P T m) (hs : Small T m) {b : ∀ i, Fin (m i) → F i} (hb : PF T b) :
    PF T (fun i => roots p (m i) (pairs p (b i))) := by
  have hv := pairsP p hF hm hs hb
  intro J Y σ h f hf
  have k := hF.pull h
  have h₀ := (k.zero.pair hf).singleton
  have hlevel : P Y (fun i =>
      (pairs p (b (σ i))).foldl (advance p (m (σ i))) [(0, f i)]) := by
    refine (hv.pull h).foldl h₀ ?_ ?_
    · intro L Z τ t us v hu hv'
      apply hu.flatMap
      intro R W ρ g u _ hu'
      have s := h.trans (t.trans g)
      exact childrenP p (hF.pull s) (hm.pull s) (hs.pull s) (hv'.pull g) hu'
    · obtain ⟨w, hw⟩ := k.bounded
      have sw := (Small.width Y).cap w
      have hc := sw.succ.add ((Small.const Y p).mul
        (((Small.const Y 2).mul sw).add (Small.const Y 4)))
      obtain ⟨d, hd⟩ := h₀.width.max ((k.smallDenseTop hf).mul hc).succ
      refine ⟨d, fun i j _ => ?_⟩
      apply (traversal_bound (p := p) (hw i) _ _ _).trans
      simpa only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero] using hd i
  unfold roots
  apply P.filter
  · exact hlevel.map fun {_ _ _} _ {_} _ hu => hu.fst
  · intro L Z τ t z _ hz
    have l := k.pull t
    exact l.isZero (Decode.divide l hz (hf.pull t)).fst

end Split
end FixedDLP.Prove2Me.M08c1
