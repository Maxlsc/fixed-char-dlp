import Solutions.M08c1_Rabin
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.ListMapDedup
import Mathlib.FieldTheory.PrimitiveElement

/-! Enumeration of coefficient vectors with a prescribed suffix. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

open Polynomial M08b

variable {p d : ℕ} [NeZero p] [Fact p.Prime]

def words (t : List (ZMod p)) : ℕ → List (List (ZMod p))
  | 0 => [t]
  | n+1 => (words t n).flatMap fun w => (List.finRange p).map fun i => (i.val : ZMod p) :: w

omit [NeZero p] in
theorem words_length (t : List (ZMod p)) (n : ℕ) : (words t n).length = p ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.length_flatMap]
    simp only [List.length_map,List.length_finRange,List.map_const',List.sum_replicate,
      smul_eq_mul,ih,pow_succ]

omit [NeZero p] in
theorem word_length {t w : List (ZMod p)} (hw : w ∈ words t d) :
    w.length = d + t.length := by
  induction d generalizing w with
  | zero => simp [words] at hw; simp [hw]
  | succ n ih =>
    rw [words,List.mem_flatMap] at hw
    obtain ⟨u,hu,h⟩ := hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [List.length_cons,ih hu]
    omega

theorem words_mem (t : List (ZMod p)) (a : Fin d → ZMod p) :
    List.ofFn a ++ t ∈ words t d := by
  induction d with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.ofFn_succ,List.cons_append,List.mem_flatMap]
    refine ⟨_, ih (fun i => a i.succ), List.mem_map.mpr ⟨⟨(a 0).val, ZMod.val_lt _⟩,
      List.mem_finRange _, ?_⟩⟩
    simp

variable {I : Type} {T : I → Tree} {n : I → ℕ}

omit [NeZero p] in
theorem wordsP (t : List (ZMod p)) (hn : P T n) (hs : Small T (fun i => p ^ n i)) :
    P T (fun i => words t (n i)) := by
  have hp := (Fact.out : Nat.Prime p)
  have hsn := hs.mono (g := n) fun i => (Nat.lt_pow_self hp.one_lt).le
  have hk : PField T (fun _ => ZMod p) := PField.zmod (P.const T p)
  refine hn.loop (A := fun _ _ => List (List (ZMod p))) hsn (fun _ => words t) ?_
    (P.const T [t]) ?_
  · obtain ⟨k,hk'⟩ := hk.bounded.list (hsn.add (Small.const T t.length))
    obtain ⟨l,hl⟩ := (hs.mul (((Small.width T).cap k).succ)).succ
    refine ⟨l,fun i j hj => le_trans (width_encode_list_le (words t j)
      (w := ((T i).width + 2)^k) ?_) (le_trans ?_ (hl i))⟩
    · intro w hw
      exact hk' i ⟨w,by rw [word_length hw]; exact Nat.add_le_add_right hj _⟩
    · rw [words_length]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hj)) _
  · intro J Y σ h j _ _ hw
    apply hw.flatMap
    intro L Z τ g u _ hu
    exact (P.const Z (List.finRange p)).map fun {_ _ _} a {_} _ hc =>
      (((hk.pull (h.trans g)).pull a).natCast hc.finVal).cons (hu.pull a)

theorem choose_spec {α : Type} {l : List α} {b : α → Bool} (a : α)
    (h : ∃ u ∈ l, b u = true) :
    (l.find? b).getD a ∈ l ∧ b ((l.find? b).getD a) = true := by
  obtain ⟨u,hu,hb⟩ := h
  cases he : l.find? b with
  | none => exact False.elim (List.find?_eq_none.mp he u hu hb)
  | some y => exact ⟨List.mem_of_find?_eq_some he,List.find?_some he⟩

theorem poly_of_coeffs {L : Type} [Field L] (f : L[X]) (hd : f.natDegree = d) :
    Synthetic.poly (List.ofFn fun i : Fin (d+1) => f.coeff i.val) = f := by
  ext j
  rw [Synthetic.coeff_poly, List.getElem?_ofFn]
  split
  · rfl
  · simp [coeff_eq_zero_of_natDegree_lt (p := f) (show f.natDegree < j by omega)]

def firstPoly (p d : ℕ) [NeZero p] [Fact p.Prime] : List (ZMod p) :=
  ((words [1] d).find? (rabin (Nat.card (ZMod p)))).getD []

theorem firstPoly_spec (hd : 0 < d) :
    firstPoly p d ∈ words [1] d ∧ Irreducible (Synthetic.poly (firstPoly p d)) := by
  let B := Field.powerBasisOfFiniteOfSeparable (ZMod p) (GaloisField p d)
  let f := minpoly (ZMod p) B.gen
  have hf : f.natDegree = d :=
    B.natDegree_minpoly.trans (B.finrank.symm.trans (GaloisField.finrank p hd.ne'))
  have hi := Algebra.IsIntegral.isIntegral (R := ZMod p) B.gen
  have hm : f.coeff d = 1 := hf ▸ (minpoly.monic hi).coeff_natDegree
  unfold firstPoly
  rw [← rabin_iff]
  apply choose_spec
  refine ⟨List.ofFn fun i : Fin (d+1) => f.coeff i.val, ?_, ?_⟩
  · rw [List.ofFn_succ', List.concat_eq_append]
    simp only [Fin.val_last,hm]
    exact words_mem _ _
  · rw [rabin_iff,poly_of_coeffs f hf]
    exact minpoly.irreducible hi

omit [NeZero p] in
theorem monic_word {w : List (ZMod p)} (hw : w ∈ words [1] d) :
    (Synthetic.poly w).Monic ∧ (Synthetic.poly w).natDegree = d := by
  have hc : (Synthetic.poly w).coeff d = 1 := by
    rw [Synthetic.coeff_poly]
    induction d generalizing w with
    | zero => simp [words] at hw; simp [hw]
    | succ n ih =>
      rw [words,List.mem_flatMap] at hw
      obtain ⟨u,hu,h⟩ := hw
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ih hu
  have hne : Synthetic.poly w ≠ 0 := fun h => by simp [h] at hc
  have hdeg : (Synthetic.poly w).natDegree = d := by
    have h := VectorField.Cost.top_lt w hne
    rw [word_length hw,List.length_singleton] at h
    exact le_antisymm (by omega) (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  exact ⟨by change (Synthetic.poly w).coeff _ = 1; rwa [hdeg], hdeg⟩

def primeMod (p d : ℕ) [NeZero p] [Fact p.Prime] (hd : 0 < d) : Rabin.Modulus (ZMod p) d :=
  let h := firstPoly_spec (p := p) hd
  ⟨firstPoly p d,(monic_word h.1).1,h.2,(monic_word h.1).2,word_length h.1⟩

theorem firstPolyP (hn : P T n) (hs : Small T (fun i => p ^ n i)) :
    P T (fun i => firstPoly p (n i)) := by
  unfold firstPoly
  apply P.getD _ P.nil
  apply (wordsP [1] hn hs).find?
  intro J Y σ h f _ hf
  exact rabinP _ (PField.zmod (P.const Y p)) hf

def fieldList (M : Rabin.Modulus (ZMod p) d) : List M.Extension :=
  ((words [] d).map (VectorField.ofList M.cs d)).dedup

theorem fieldList_mem (M : Rabin.Modulus (ZMod p) d) (z : M.Extension) :
    z ∈ fieldList M := by
  rw [fieldList,List.mem_dedup,List.mem_map]
  refine ⟨List.ofFn z.coeffs, by simpa using words_mem [] z.coeffs, ?_⟩
  apply VectorField.E.ext
  intro j
  simp [VectorField.ofList]

theorem fieldListP (M : ∀ i, Rabin.Modulus (ZMod p) (n i)) (hn : P T n)
    (hs : Small T (fun i => p ^ n i)) : P T (fun i => fieldList (M i)) := by
  have hsn : Small T n := hs.mono fun i => (Nat.lt_pow_self (Fact.out : Nat.Prime p).one_lt).le
  unfold fieldList
  apply P.dedup
  apply (wordsP [] hn hs).map
  intro J Y σ h w _ hw
  exact (PField.zmod (P.const Y p)).vectorOfList (cs := fun j => (M (σ j)).cs)
    (hn.pull h) (hsn.pull h) hw

end FixedDLP.Prove2Me.M08c1
