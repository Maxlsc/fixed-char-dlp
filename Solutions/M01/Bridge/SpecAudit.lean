/- Verified binary specification bridge adapted from SpecAudit.lean. -/
import Init
import Spec.FixedPrimeDLPStatement
import Solutions.M01.Bridge.ReferenceTritDLP
import Solutions.M01.BinaryLogarithms.Bare.BitDLPStatement
set_option autoImplicit true

namespace FixedPrimeDLP


theorem trit_coeff (f : Word 3) (i : Nat) :
    coeff f i = ReferenceTritDLP.coeff f i := by rfl

theorem trit_mul (f g : Nat → Fin 3) (i : Nat) :
    mul f g i = ReferenceTritDLP.mul f g i := by rfl

theorem trit_pow (g : Word 3) (n i : Nat) :
    pow g n i = ReferenceTritDLP.pow g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    unfold pow ReferenceTritDLP.pow
    have h : pow g n = ReferenceTritDLP.pow g n := by
      funext j
      exact ih j
    rw [h]
    rfl

theorem trit_eqmod (f g h : Word 3) (j : Nat) :
    EqMod f g j h ↔ ReferenceTritDLP.EqMod f g j h := by
  unfold EqMod ReferenceTritDLP.EqMod
  simp only [trit_pow]
  rfl

theorem trit_digits (fuel v : Nat) :
    @digits 3 ⟨by decide⟩ fuel v = ReferenceTritDLP.digits fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ fuel ih =>
    unfold digits ReferenceTritDLP.digits
    split
    · rfl
    · rw [ih]
      rfl

theorem trit_number (v : Nat) :
    @number 3 ⟨by decide⟩ v = ReferenceTritDLP.number v := by
  unfold number ReferenceTritDLP.number
  rw [trit_digits]
  rfl

theorem trit_answer (f g h out : Word 3) :
    Answer f g h out ↔ ReferenceTritDLP.Answer f g h out := by
  unfold Answer ReferenceTritDLP.Answer
  simp only [trit_eqmod, trit_number]
  rfl

def encodeBit (b : Bool) : Fin 2 := if b then 1 else 0

theorem encodeBit_injective {b c : Bool} (h : encodeBit b = encodeBit c) : b = c := by
  cases b <;> cases c <;> first | rfl | contradiction

theorem binary_coeff (w : BinarySolver.Word) (i : Nat) :
    coeff (w.map encodeBit) i = encodeBit (BinarySolver.bit w i) := by
  unfold coeff BinarySolver.bit
  rw [List.getElem?_map]
  cases w[i]? with
  | none => rfl
  | some b => rfl

theorem binary_add (a b : Bool) :
    addDigit (encodeBit a) (encodeBit b) = encodeBit (Bool.xor a b) := by
  cases a <;> cases b <;> rfl

theorem binary_neg (a : Bool) :
    negDigit (encodeBit a) = encodeBit a := by
  cases a <;> rfl

theorem binary_product (a b : Bool) :
    (⟨((encodeBit a).val * (encodeBit b).val) % 2,
       Nat.mod_lt _ (by decide)⟩ : Fin 2) = encodeBit (a && b) := by
  cases a <;> cases b <;> rfl

theorem binary_mul (f g : Nat → Bool) (i : Nat) :
    mul (fun j => encodeBit (f j)) (fun j => encodeBit (g j)) i =
      encodeBit (BinarySolver.mul f g i) := by
  unfold mul BinarySolver.mul
  have loop (xs : List Nat) (b : Bool) :
      xs.foldl (fun z j => addDigit z
        (⟨((encodeBit (f j)).val * (encodeBit (g (i-j))).val) % 2,
          Nat.mod_lt _ (by decide)⟩ : Fin 2)) (encodeBit b) =
      encodeBit (xs.foldl (fun z j => Bool.xor z (f j && g (i-j))) b) := by
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [binary_product, binary_add]
      exact ih _
  exact loop _ false

theorem binary_pow (g : BinarySolver.Word) (n i : Nat) :
    pow (g.map encodeBit) n i = encodeBit (BinarySolver.pow g n i) := by
  induction n generalizing i with
  | zero =>
    simp only [pow, BinarySolver.pow]
    cases i with
    | zero => rfl
    | succ i => rfl
  | succ n ih =>
    unfold pow BinarySolver.pow
    have hp : pow (g.map encodeBit) n = fun i => encodeBit (BinarySolver.pow g n i) :=
      funext ih
    have hc : coeff (g.map encodeBit) = fun i => encodeBit (BinarySolver.bit g i) :=
      funext (binary_coeff g)
    rw [hp,hc,binary_mul]



theorem binary_digits (fuel v : Nat) :
    @digits 2 ⟨by decide⟩ fuel v = (BinarySolver.digits fuel v).map encodeBit := by
  induction fuel generalizing v with
  | zero => rfl
  | succ fuel ih =>
    unfold digits BinarySolver.digits
    split
    · rfl
    · rw [List.map_cons, ih]
      congr 1
      apply Fin.ext
      change v % 2 % 2 = (encodeBit (decide (v % 2 = 1))).val
      have hv := Nat.mod_lt v (by decide : 0 < 2)
      unfold encodeBit
      split <;> simp_all <;> omega

theorem binary_number (v : Nat) :
    @number 2 ⟨by decide⟩ v = (BinarySolver.number v).map encodeBit := by
  unfold number BinarySolver.number
  rw [binary_digits]
  simp only [List.map_append, List.map_flatMap, List.flatMap_map]
  rfl

def decodeBit (c : Fin 2) : Bool := decide (c.val = 1)

theorem encode_decodeBit (c : Fin 2) : encodeBit (decodeBit c) = c := by
  apply Fin.ext
  have hc := c.isLt
  unfold encodeBit decodeBit
  split <;> simp_all <;> omega

theorem map_encode_decodeBit (w : Word 2) :
    (w.map decodeBit).map encodeBit = w := by
  simp only [List.map_map]
  have h : (encodeBit ∘ decodeBit) = id := by
    funext c
    exact encode_decodeBit c
  rw [h, List.map_id]

theorem binary_eqmod (f g h : BinarySolver.Word) (j : Nat) :
    EqMod (f.map encodeBit) (g.map encodeBit) j (h.map encodeBit) ↔
      BinarySolver.EqMod f g j h := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t.map decodeBit, ?_⟩
    intro i
    have hi := ht i
    have tm : t = (t.map decodeBit).map encodeBit :=
      (map_encode_decodeBit t).symm
    rw [tm] at hi
    have htm : coeff ((t.map decodeBit).map encodeBit) =
        fun i => encodeBit (BinarySolver.bit (t.map decodeBit) i) :=
      funext (binary_coeff _)
    have hfm : coeff (f.map encodeBit) = fun i => encodeBit (BinarySolver.bit f i) :=
      funext (binary_coeff _)
    rw [binary_pow, binary_coeff, binary_neg, binary_add,
        hfm, htm, binary_mul] at hi
    exact encodeBit_injective hi
  · rintro ⟨t, ht⟩
    refine ⟨t.map encodeBit, ?_⟩
    intro i
    have htm : coeff (t.map encodeBit) =
        fun i => encodeBit (BinarySolver.bit t i) :=
      funext (binary_coeff _)
    have hfm : coeff (f.map encodeBit) =
        fun i => encodeBit (BinarySolver.bit f i) :=
      funext (binary_coeff _)
    rw [binary_pow, binary_coeff, binary_neg, binary_add,
        hfm, htm, binary_mul, ht i]

theorem map_encodeBit_injective {w v : BinarySolver.Word}
    (h : w.map encodeBit = v.map encodeBit) : w = v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons x xs => contradiction
  | cons x xs ih =>
    cases v with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hx := encodeBit_injective h.1
      have hxs := ih h.2
      rw [hx,hxs]

variable {p : Nat} [NeZero p]

private theorem answer_unique (f g h out out' : Word p)
    (a : Answer f g h out) (b : Answer f g h out') : out = out' := by
  rcases a with ⟨e,ep,eo,emin,apos⟩
  rcases b with ⟨e',ep',eo',emin',bpos⟩
  have ee : e = e' := Nat.le_antisymm (emin e' ep' eo') (emin' e ep eo)
  subst e'
  rcases apos with apos | aneg
  · rcases apos with ⟨j,jlt,ej,least,eqout⟩
    rcases bpos with bpos | bneg
    · rcases bpos with ⟨j',j'lt,ej',least',eqout'⟩
      have jj : j = j' := Nat.le_antisymm (least j' ej') (least' j ej)
      subst j'
      rw [eqout,eqout']
    · rcases bneg with ⟨noLog,notPeriod,outEq⟩
      exact False.elim (noLog j ej)
  · rcases bpos with bpos | bneg
    · rcases bpos with ⟨j,jlt,ej,least,ejleast⟩
      exact False.elim (aneg.1 j ej)
    · rcases aneg with ⟨noLog,notPeriod,outEq⟩
      rcases bneg with ⟨noLog',notPeriod',outEq'⟩
      rw [outEq,outEq']

theorem correct_unique (w out out' : Word p) (h : Correct w out)
    (h' : Correct w out') : out = out' := by
  classical
  by_cases hv : ∃ n f g h0, Valid n f g h0 ∧ w = f ++ g ++ h0
  · obtain ⟨n,f,g,h0,hv0,hw⟩ := hv
    exact answer_unique f g h0 out out'
      (h.2 n f g h0 hv0 hw) (h'.2 n f g h0 hv0 hw)
  · have a := (h.1).mpr hv
    have b := (h'.1).mpr hv
    exact a.trans b.symm

private def o3 : Fin 3 := ⟨1, by decide⟩
private def o5 : Fin 5 := ⟨1, by decide⟩
private def o7 : Fin 7 := ⟨1, by decide⟩

theorem valid_three : @Valid 3 ⟨by decide⟩ 1 [o3,o3] [o3] [o3] := by decide
theorem valid_five : @Valid 5 ⟨by decide⟩ 1 [o5,o5] [o5] [o5] := by decide
theorem valid_seven : @Valid 7 ⟨by decide⟩ 1 [o7,o7] [o7] [o7] := by decide

end FixedPrimeDLP

namespace FixedPrimeDLP

theorem trit_sameCoefficients (f g : Word 3) :
    sameCoefficients f g = ReferenceTritDLP.sameCoefficients f g := by rfl

theorem trit_allWords (n : Nat) :
    @allWords 3 ⟨by decide⟩ n = ReferenceTritDLP.allTritWords n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold allWords ReferenceTritDLP.allTritWords
    rw [ih]
    rfl

theorem trit_productWord (f g : Word 3) :
    productWord f g = ReferenceTritDLP.productWord f g := by rfl

theorem trit_unit (u : Word 3) :
    IsUnit u ↔ ReferenceTritDLP.isUnit u := by
  unfold IsUnit ReferenceTritDLP.isUnit
  constructor
  · rintro ⟨hc, ht⟩
    have hcval : (coeff u 0).val = 1 ∨ (coeff u 0).val = 2 := by
      have hlt := (coeff u 0).isLt
      have hne : (coeff u 0).val ≠ 0 := by
        intro he
        apply hc
        exact Fin.ext he
      omega
    rcases hcval with hcval | hcval
    · left
      intro i
      cases i with
      | zero => exact Fin.ext hcval
      | succ i => exact ht _ (by omega)
    · right
      intro i
      cases i with
      | zero => exact Fin.ext hcval
      | succ i => exact ht _ (by omega)
  · intro h
    rcases h with h | h
    · constructor
      · rw [trit_coeff, h 0]
        decide
      · intro i hi
        rw [trit_coeff, h i]
        cases i with
        | zero => omega
        | succ i => rfl
    · constructor
      · rw [trit_coeff, h 0]
        decide
      · intro i hi
        rw [trit_coeff, h i]
        cases i with
        | zero => omega
        | succ i => rfl

theorem trit_wordUnit (u : Word 3) :
    wordUnit u = ReferenceTritDLP.wordUnit u := by
  apply Bool.eq_iff_iff.mpr
  rw [wordUnit_iff, trit_unit]
  unfold ReferenceTritDLP.wordUnit ReferenceTritDLP.isUnit
  simp only [Bool.or_eq_true, ← trit_sameCoefficients, sameCoefficients_iff,
    trit_coeff]

theorem trit_nofactors (f : Word 3) :
    NoFactors f ↔ ReferenceTritDLP.NoFactors f := by
  unfold NoFactors ReferenceTritDLP.NoFactors
  rw [trit_allWords]
  simp only [trit_sameCoefficients, trit_productWord, trit_wordUnit]

theorem trit_valid (n : Nat) (f g h : Word 3) :
    Valid n f g h ↔ ReferenceTritDLP.Valid n f g h := by
  unfold Valid ReferenceTritDLP.Valid
  rw [trit_nofactors]
  rfl

theorem trit_correct (w out : Word 3) :
    Correct w out ↔ ReferenceTritDLP.Correct w out := by
  unfold Correct ReferenceTritDLP.Correct
  simp only [trit_valid, trit_answer]
  rfl

theorem binary_answer (f g h out : BinarySolver.Word) :
    Answer (f.map encodeBit) (g.map encodeBit) (h.map encodeBit)
      (out.map encodeBit) ↔ BinarySolver.Answer f g h out := by
  unfold Answer BinarySolver.Answer
  have hperiod (x : BinarySolver.Word) (e : Nat) :
      EqMod (f.map encodeBit) (x.map encodeBit) e [done] ↔
        BinarySolver.EqMod f x e [true] := binary_eqmod f x [true] e
  simp only [hperiod, binary_eqmod, binary_number]
  have hsuccess (e j : Nat) :
      out.map encodeBit =
        [dzero, done, dzero, done] ++ (BinarySolver.number e).map encodeBit ++
          [dzero, done] ++ (BinarySolver.number j).map encodeBit ++
          [dzero, dzero, dzero, dzero] ↔
      out = [false, true, false, true] ++ BinarySolver.number e ++
        [false, true] ++ BinarySolver.number j ++ [false, false, false, false] := by
    have hh := (show out.map encodeBit =
      ([false,true,false,true] ++ BinarySolver.number e ++ [false,true] ++
        BinarySolver.number j ++ [false,false,false,false]).map encodeBit ↔ _ from
      ⟨map_encodeBit_injective, congrArg (List.map encodeBit)⟩)
    simpa only [List.map_append, List.map_cons, List.map_nil, show encodeBit false = (dzero : Fin 2) by rfl,
      show encodeBit true = (done : Fin 2) by rfl] using hh
  have hfailure (e : Nat) :
      out.map encodeBit =
        [dzero, done, dzero, done] ++ (BinarySolver.number e).map encodeBit ++
          [dzero, dzero, dzero, dzero] ↔
      out = [false, true, false, true] ++ BinarySolver.number e ++
        [false, false, false, false] := by
    have hh := (show out.map encodeBit =
      ([false,true,false,true] ++ BinarySolver.number e ++ [false,false,false,false]).map
        encodeBit ↔ _ from
      ⟨map_encodeBit_injective, congrArg (List.map encodeBit)⟩)
    simpa only [List.map_append, List.map_cons, List.map_nil, show encodeBit false = (dzero : Fin 2) by rfl,
      show encodeBit true = (done : Fin 2) by rfl] using hh
  simp only [hsuccess, hfailure]

end FixedPrimeDLP


namespace BinarySolver

/-- Length of the nonzero support, ignoring trailing zeros. -/
def supportLength : Word → Nat
  | [] => 0
  | b::w => if supportLength w = 0 then (if b then 1 else 0)
      else supportLength w + 1

theorem support_spec (w : Word) :
    supportLength w ≤ w.length ∧
    (∀ i, supportLength w ≤ i → bit w i = false) ∧
    (0 < supportLength w → bit w (supportLength w-1) = true) := by
  induction w with
  | nil => simp [supportLength,bit]
  | cons b w ih =>
    rcases ih with ⟨hb,hzero,htop⟩
    by_cases hz : supportLength w = 0
    · simp only [supportLength,hz,ite_true]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · refine ⟨by omega, ?_, by omega⟩
        intro i _
        cases i with
        | zero => rfl
        | succ i => exact hzero i (by omega)
      · refine ⟨by simp, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => omega
          | succ i => exact hzero i (by omega)
        · intro _; rfl
    · simp only [supportLength,hz,ite_false]
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => omega
        | succ i => exact hzero i (by omega)
      · intro _
        have hh : supportLength w + 1 - 1 = (supportLength w-1)+1 := by omega
        rw [hh]
        exact htop (by omega)

theorem xor_range_singleton (k n : Nat) :
    (List.range n).foldl (fun b j => Bool.xor b (decide (j=k))) false =
      decide (k<n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    by_cases hkn : k<n
    · simp [hkn,show n≠k by omega,show k<n+1 by omega]
    · by_cases hnk : n=k
      · subst n; simp
      · simp [hkn,hnk,show ¬ k<n+1 by omega]

private theorem fold_congr_on (xs : List Nat) (f g : Nat → Bool)
    (hh : ∀ i ∈ xs, f i = g i) (b : Bool) :
    xs.foldl (fun b i => Bool.xor b (f i)) b =
      xs.foldl (fun b i => Bool.xor b (g i)) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [hh x (by simp)]
    exact ih (fun i hi => hh i (by simp [hi])) _

/-- The highest coefficient of a nonzero binary Cauchy product is true. -/
theorem product_top (u v : Word) (hu : 0 < supportLength u)
    (hv : 0 < supportLength v) :
    mul (bit u) (bit v) ((supportLength u-1)+(supportLength v-1)) = true := by
  obtain ⟨_,uz,ut⟩ := support_spec u
  obtain ⟨_,vz,vt⟩ := support_spec v
  unfold mul
  rw [fold_congr_on _ _ (fun j => decide (j=supportLength u-1)) ?_ false]
  · rw [xor_range_singleton]
    simp; omega
  · intro j _
    by_cases hj : j=supportLength u-1
    · rw [hj,ut hu,show supportLength u-1+(supportLength v-1)-(supportLength u-1) =
        supportLength v-1 by omega,vt hv]
      simp
    · by_cases hju : supportLength u ≤ j
      · rw [uz j hju]; simp [hj]
      · rw [vz _ (by omega)]
        simp [hj]

end BinarySolver

namespace FixedPrimeDLP

/-- Every word in the enumeration has the specified length. -/
theorem mem_allWords_length {p : Nat} [NeZero p] (w : Word p) (n : Nat)
    (h : w ∈ allWords n) : w.length = n := by
  induction n generalizing w with
  | zero => simpa [allWords] using h
  | succ n ih =>
    simp only [allWords,List.mem_flatMap,List.mem_map] at h
    obtain ⟨c,_,v,hv,rfl⟩ := h
    simp [ih v hv]

/-- Conversely every word of the specified length is enumerated. -/
theorem mem_allWords {p : Nat} [NeZero p] (w : Word p) :
    w ∈ allWords w.length := by
  induction w with
  | nil => simp [allWords]
  | cons c w ih =>
    simp only [List.length_cons,allWords,List.mem_flatMap,List.mem_map,List.mem_range]
    refine ⟨c.val,c.isLt,w,ih,?_⟩
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt c.isLt

/-- A coefficientwise constant word of nonzero binary constant has value one. -/
theorem binary_unit (w : BinarySolver.Word) :
    IsUnit (w.map encodeBit) ↔ ∀ i, BinarySolver.bit w i = BinarySolver.bit [true] i := by
  unfold IsUnit
  simp only [binary_coeff]
  constructor
  · rintro ⟨h0,ht⟩ i
    cases i with
    | zero =>
      have hh := h0
      cases h : BinarySolver.bit w 0 <;> first | rfl | exact False.elim (hh (by rw [h]; rfl))
    | succ i =>
      exact encodeBit_injective (ht _ (by omega))
  · intro h
    constructor
    · rw [h 0]; decide
    · intro i hi
      rw [h i]
      cases i with
      | zero => omega
      | succ i => rfl

end FixedPrimeDLP

namespace BinarySolver

private theorem fold_identity (xs : List Nat) (b : Bool) :
    xs.foldl (fun b _ => b) b = b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem mul_zero_left (f g : Nat → Bool) (hf : ∀ i, f i = false) (i : Nat) :
    mul f g i = false := by
  unfold mul
  have hh : (fun b j => Bool.xor b (f j && g (i-j))) = fun b _ => b := by
    funext b j
    rw [hf j]
    simp
  rw [hh]
  exact fold_identity _ _

theorem mul_zero_right (f g : Nat → Bool) (hg : ∀ i, g i = false) (i : Nat) :
    mul f g i = false := by
  unfold mul
  have hh : (fun b j => Bool.xor b (f j && g (i-j))) = fun b _ => b := by
    funext b j
    rw [hg (i-j)]
    simp
  rw [hh]
  exact fold_identity _ _

theorem bit_past_length (w : Word) (i : Nat) (hi : w.length ≤ i) : bit w i = false := by
  unfold bit
  rw [List.getElem?_eq_none hi]
  rfl

theorem mul_past_length (u v : Word) (i : Nat) (hi : u.length+v.length ≤ i) :
    mul (bit u) (bit v) i = false := by
  unfold mul
  rw [fold_congr_on _ _ (fun _ => false) ?_ false]
  · simp only [Bool.xor_false]; exact fold_identity _ _
  · intro j hj
    have hjb : j ≤ i := by have hh := List.mem_range.mp hj; omega
    by_cases hu : u.length ≤ j
    · rw [bit_past_length u j hu]; rfl
    · rw [bit_past_length v (i-j) (by omega)]; simp

def pad (N : Nat) (w : Word) : Word := (List.range N).map (bit w)

theorem pad_length (N : Nat) (w : Word) : (pad N w).length = N := by simp [pad]

theorem pad_bit (N : Nat) (w : Word) (hb : supportLength w ≤ N) (i : Nat) :
    bit (pad N w) i = bit w i := by
  unfold pad bit
  rw [List.getElem?_map]
  by_cases hi : i<N
  · rw [List.getElem?_range hi]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    exact ((support_spec w).2.1 i (by omega)).symm

theorem factor_support_bounds (f u v : Word) (hfn : ∃ i, bit f i = true)
    (hfac : ∀ i, bit f i = mul (bit u) (bit v) i) :
    supportLength u ≤ f.length ∧ supportLength v ≤ f.length := by
  have hu : 0 < supportLength u := by
    by_cases h : 0 < supportLength u
    · exact h
    · obtain ⟨i,hi⟩ := hfn
      have hz := (support_spec u).2.1
      rw [hfac,mul_zero_left _ _ (fun j => hz j (by omega))] at hi
      contradiction
  have hv : 0 < supportLength v := by
    by_cases h : 0 < supportLength v
    · exact h
    · obtain ⟨i,hi⟩ := hfn
      have hz := (support_spec v).2.1
      rw [hfac,mul_zero_right _ _ (fun j => hz j (by omega))] at hi
      contradiction
  have ht := product_top u v hu hv
  have hh : (supportLength u-1)+(supportLength v-1) < f.length := by
    by_cases h : (supportLength u-1)+(supportLength v-1) < f.length
    · exact h
    · rw [← hfac,bit_past_length f _ (by omega)] at ht
      contradiction
  omega

end BinarySolver

namespace FixedPrimeDLP

theorem binary_productWord_coeff (u v : BinarySolver.Word) (i : Nat) :
    coeff (productWord (u.map encodeBit) (v.map encodeBit)) i =
      encodeBit (BinarySolver.mul (BinarySolver.bit u) (BinarySolver.bit v) i) := by
  have hu : coeff (u.map encodeBit) = fun i => encodeBit (BinarySolver.bit u i) :=
    funext (binary_coeff u)
  have hv : coeff (v.map encodeBit) = fun i => encodeBit (BinarySolver.bit v i) :=
    funext (binary_coeff v)
  unfold productWord coeff
  rw [List.getElem?_map]
  simp only [List.length_map]
  by_cases hi : i < u.length+v.length
  · rw [List.getElem?_range hi]
    change mul (coeff (u.map encodeBit)) (coeff (v.map encodeBit)) i = _
    rw [hu,hv,binary_mul]
  · rw [List.getElem?_eq_none (by simp; omega)]
    rw [BinarySolver.mul_past_length u v i (by omega)]
    rfl

/-- Universal factorization semantics imply the finite factor test. -/
theorem binary_nofactors_forward (f : BinarySolver.Word) (hf : BinarySolver.NoFactors f) :
    NoFactors (f.map encodeBit) := by
  unfold NoFactors
  apply List.all_eq_true.mpr
  intro u _
  apply List.all_eq_true.mpr
  intro v _
  split
  · next h =>
      have hm := (sameCoefficients_iff _ _).mp h
      have du := map_encode_decodeBit u
      have dv := map_encode_decodeBit v
      have hm' (i : Nat) : BinarySolver.bit f i =
          BinarySolver.mul (BinarySolver.bit (u.map decodeBit)) (BinarySolver.bit (v.map decodeBit)) i := by
        apply encodeBit_injective
        have hh := hm i
        rw [binary_coeff,← du,← dv,binary_productWord_coeff] at hh
        exact hh
      obtain hunit | hunit := hf _ _ hm'
      · apply (Bool.or_eq_true _ _).mpr
        left
        apply (wordUnit_iff _).mpr
        rw [← du]
        exact (binary_unit _).mpr hunit
      · apply (Bool.or_eq_true _ _).mpr
        right
        apply (wordUnit_iff _).mpr
        rw [← dv]
        exact (binary_unit _).mpr hunit
  · rfl

/-- For every nonzero input polynomial the finite factor test has the
unbounded factorization semantics of the independent Bool specification. -/
theorem binary_nofactors_reverse (f : BinarySolver.Word)
    (hfn : ∃ i, BinarySolver.bit f i = true) (hf : NoFactors (f.map encodeBit)) :
    BinarySolver.NoFactors f := by
  intro u v hfac
  obtain ⟨hu,hv⟩ := BinarySolver.factor_support_bounds f u v hfn hfac
  let U := BinarySolver.pad f.length u
  let V := BinarySolver.pad f.length v
  have hU : U.map encodeBit ∈ @allWords 2 ⟨by decide⟩ (f.map encodeBit).length := by
    have hh := mem_allWords (U.map encodeBit)
    simpa [U,BinarySolver.pad_length] using hh
  have hV : V.map encodeBit ∈ @allWords 2 ⟨by decide⟩ (f.map encodeBit).length := by
    have hh := mem_allWords (V.map encodeBit)
    simpa [V,BinarySolver.pad_length] using hh
  have hUbit : BinarySolver.bit U = BinarySolver.bit u := funext (BinarySolver.pad_bit _ _ hu)
  have hVbit : BinarySolver.bit V = BinarySolver.bit v := funext (BinarySolver.pad_bit _ _ hv)
  have heq : sameCoefficients (f.map encodeBit)
      (productWord (U.map encodeBit) (V.map encodeBit)) = true := by
    apply (sameCoefficients_iff _ _).mpr
    intro i
    rw [binary_coeff,binary_productWord_coeff,hUbit,hVbit,hfac]
  unfold NoFactors at hf
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hf _ hU) _ hV
  rw [heq] at hh
  simp only [ite_true,Bool.or_eq_true] at hh
  rcases hh with h | h
  · left
    have hi := (binary_unit U).mp ((wordUnit_iff _).mp h)
    rw [hUbit] at hi
    exact hi
  · right
    have hi := (binary_unit V).mp ((wordUnit_iff _).mp h)
    rw [hVbit] at hi
    exact hi

end FixedPrimeDLP


namespace FixedPrimeDLP

theorem binary_nonzero (w : BinarySolver.Word) :
    (∃ c ∈ w.map encodeBit, c ≠ (dzero : Fin 2)) ↔ true ∈ w := by
  constructor
  · rintro ⟨c,hc,hn⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    cases b with
    | false => exact False.elim (hn rfl)
    | true => exact hb
  · intro h
    exact ⟨encodeBit true, List.mem_map.mpr ⟨true,h,rfl⟩, by decide⟩

theorem binary_valid (n : Nat) (f g h : BinarySolver.Word) :
    Valid n (f.map encodeBit) (g.map encodeBit) (h.map encodeBit) ↔
      BinarySolver.Valid n f g h := by
  unfold Valid BinarySolver.Valid
  simp only [List.length_map,binary_coeff,binary_nonzero]
  have htop : encodeBit (BinarySolver.bit f n) = (done : Fin 2) ↔ BinarySolver.bit f n = true :=
    ⟨fun h => @encodeBit_injective (BinarySolver.bit f n) true h, congrArg encodeBit⟩
  rw [htop]
  constructor
  · rintro ⟨hn,hl,ht,hf,rest⟩
    exact ⟨hn,hl,ht,binary_nofactors_reverse f ⟨n,ht⟩ hf,rest⟩
  · rintro ⟨hn,hl,ht,hf,rest⟩
    exact ⟨hn,hl,ht,binary_nofactors_forward f hf,rest⟩

theorem decode_encodeBit (b : Bool) : decodeBit (encodeBit b) = b := by
  cases b <;> rfl

theorem binary_parse (w : BinarySolver.Word) (n : Nat) (f g h : Word 2) :
    (Valid n f g h ∧ w.map encodeBit = f++g++h) ↔
    (BinarySolver.Valid n (f.map decodeBit) (g.map decodeBit) (h.map decodeBit) ∧
      w = f.map decodeBit ++ g.map decodeBit ++ h.map decodeBit) := by
  have hf := map_encode_decodeBit f
  have hg := map_encode_decodeBit g
  have hh := map_encode_decodeBit h
  have hv : Valid n f g h ↔
      BinarySolver.Valid n (f.map decodeBit) (g.map decodeBit) (h.map decodeBit) := by
    have hb := binary_valid n (f.map decodeBit) (g.map decodeBit) (h.map decodeBit)
    simpa only [hf,hg,hh] using hb
  rw [hv]
  have he : w.map encodeBit = f++g++h ↔
      w = f.map decodeBit ++ g.map decodeBit ++ h.map decodeBit := by
    constructor
    · intro he
      apply map_encodeBit_injective
      simpa only [List.map_append,hf,hg,hh] using he
    · intro he
      have hm := congrArg (List.map encodeBit) he
      simpa only [List.map_append,hf,hg,hh] using hm
  rw [he]

theorem binary_correct (w out : BinarySolver.Word) :
    Correct (w.map encodeBit) (out.map encodeBit) ↔ BinarySolver.Correct w out := by
  have hv : (∃ n f g h, Valid n f g h ∧ w.map encodeBit = f++g++h) ↔
      (∃ n f g h, BinarySolver.Valid n f g h ∧ w = f++g++h) := by
    constructor
    · rintro ⟨n,f,g,h,hv,hw⟩
      exact ⟨n,f.map decodeBit,g.map decodeBit,h.map decodeBit,
        (binary_parse w n f g h).mp ⟨hv,hw⟩⟩
    · rintro ⟨n,f,g,h,hv,hw⟩
      refine ⟨n,f.map encodeBit,g.map encodeBit,h.map encodeBit,
        (binary_valid n f g h).mpr hv, ?_⟩
      simpa only [List.map_append] using congrArg (List.map encodeBit) hw
  have hout : out.map encodeBit = [dzero,dzero] ↔ out = [false,false] :=
    ⟨fun h => @map_encodeBit_injective out [false,false] h,congrArg (List.map encodeBit)⟩
  unfold Correct BinarySolver.Correct
  rw [hv,hout]
  constructor
  · rintro ⟨hbad,hgood⟩
    refine ⟨hbad,?_⟩
    intro n f g h hval hw
    apply (binary_answer f g h out).mp
    apply hgood n _ _ _ ((binary_valid n f g h).mpr hval)
    simpa only [List.map_append] using congrArg (List.map encodeBit) hw
  · rintro ⟨hbad,hgood⟩
    refine ⟨hbad,?_⟩
    intro n f g h hval hw
    have hparse := (binary_parse w n f g h).mp ⟨hval,hw⟩
    have ha := (binary_answer _ _ _ out).mpr (hgood n _ _ _ hparse.1 hparse.2)
    simpa only [map_encode_decodeBit] using ha

end FixedPrimeDLP


namespace FixedPrimeDLP

def fromTritAction {a : Nat} : ReferenceTritDLP.Action a → Action (p := 3) a
  | .left => .left
  | .right => .right
  | .write b => .write b

def toTritAction {a : Nat} : Action (p := 3) a → ReferenceTritDLP.Action a
  | .left => .left
  | .right => .right
  | .write b => .write b

def fromTritTable {a s : Nat} (M : ReferenceTritDLP.Table a s) : Table 3 a s :=
  fun q b => (M q b).map (fun (r,A) => (r,fromTritAction A))

def toTritTable {a s : Nat} (M : Table 3 a s) : ReferenceTritDLP.Table a s :=
  fun q b => (M q b).map (fun (r,A) => (r,toTritAction A))

theorem trit_cells {a : Nat} (w : Word 3) (h : Int) :
    @cells 3 a w h = ReferenceTritDLP.cells w h := by
  funext i
  unfold cells ReferenceTritDLP.cells
  cases i-h with
  | negSucc n => apply Fin.ext; simp [cellSymbol]
  | ofNat n =>
    dsimp only
    cases hh : w[n]? with
    | none => apply Fin.ext; simp [cellSymbol]
    | some c => rfl

theorem trit_step {a s : Nat} (M : ReferenceTritDLP.Table a s) (z : State (p:=3) a s) :
    step (fromTritTable M) z = ReferenceTritDLP.step M z := by
  obtain ⟨q,i,t⟩ := z
  simp only [step,fromTritTable,ReferenceTritDLP.step]
  cases M q (t i) with
  | none => simp
  | some v => obtain ⟨r,A⟩ := v; cases A <;> simp [fromTritAction]

theorem trit_run {a s : Nat} (M : ReferenceTritDLP.Table a s) (w : Word 3) (j : Nat) :
    run (fromTritTable M) w j = ReferenceTritDLP.run M w j := by
  induction j with
  | zero => simp only [run,ReferenceTritDLP.run,trit_cells]
  | succ j ih =>
    simp only [run,ReferenceTritDLP.run,ih]
    cases ReferenceTritDLP.run M w j with
    | none => rfl
    | some z => exact trit_step M z

theorem trit_table_inverse {a s : Nat} (M : Table 3 a s) :
    fromTritTable (toTritTable M) = M := by
  funext q b
  unfold fromTritTable toTritTable
  cases M q b with
  | none => rfl
  | some v => obtain ⟨r,A⟩ := v; cases A <;> rfl

theorem ternary_polynomialTime : PolynomialTime 3 ↔ ReferenceTritDLP.PolynomialTime := by
  unfold PolynomialTime MachinePolynomialTime ReferenceTritDLP.PolynomialTime
  constructor
  · rintro ⟨_,a,s,k,M,hM⟩
    refine ⟨a,s,k,toTritTable M,?_⟩
    intro w
    obtain ⟨j,hj,q,i,out,hr,hs,hc⟩ := hM w
    refine ⟨j,hj,q,i,out,?_,?_,(trit_correct w out).mp hc⟩
    · rw [← trit_run, trit_table_inverse]
      simpa only [trit_cells] using hr
    · rw [← trit_step, trit_table_inverse]
      simpa only [trit_cells] using hs
  · rintro ⟨a,s,k,M,hM⟩
    refine ⟨⟨by decide⟩,a,s,k,fromTritTable M,?_⟩
    intro w
    obtain ⟨j,hj,q,i,out,hr,hs,hc⟩ := hM w
    refine ⟨j,hj,q,i,out,?_,?_,(trit_correct w out).mpr hc⟩
    · rw [trit_run]; simpa only [trit_cells] using hr
    · rw [trit_step]; simpa only [trit_cells] using hs

end FixedPrimeDLP

namespace FixedPrimeDLP

def fromBitAction {a : Nat} : BinarySolver.Action a → Action (p := 2) a
  | .left => .left
  | .right => .right
  | .write b => .write b

def toBitAction {a : Nat} : Action (p := 2) a → BinarySolver.Action a
  | .left => .left
  | .right => .right
  | .write b => .write b

def fromBitTable {a s : Nat} (M : BinarySolver.Table a s) : Table 2 a s :=
  fun q b => (M q b).map (fun (r,A) => (r,fromBitAction A))

def toBitTable {a s : Nat} (M : Table 2 a s) : BinarySolver.Table a s :=
  fun q b => (M q b).map (fun (r,A) => (r,toBitAction A))

theorem bit_cells {a : Nat} (w : BinarySolver.Word) (h : Int) :
    @cells 2 a (w.map encodeBit) h = BinarySolver.cells w h := by
  funext i
  unfold cells BinarySolver.cells
  cases i-h with
  | negSucc n => apply Fin.ext; simp [cellSymbol]
  | ofNat n =>
    dsimp only
    rw [List.getElem?_map]
    cases hh : w[n]? with
    | none => apply Fin.ext; simp [cellSymbol]
    | some b =>
      cases b <;> apply Fin.ext <;> simp [cellSymbol,encodeBit]

theorem bit_step {a s : Nat} (M : BinarySolver.Table a s) (z : State (p:=2) a s) :
    step (fromBitTable M) z = BinarySolver.step M z := by
  obtain ⟨q,i,t⟩ := z
  simp only [step,fromBitTable,BinarySolver.step]
  cases M q (t i) with
  | none => simp
  | some v => obtain ⟨r,A⟩ := v; cases A <;> simp [fromBitAction]

theorem bit_run {a s : Nat} (M : BinarySolver.Table a s) (w : BinarySolver.Word) (j : Nat) :
    run (fromBitTable M) (w.map encodeBit) j = BinarySolver.run M w j := by
  induction j with
  | zero => simp only [run,BinarySolver.run,bit_cells]
  | succ j ih =>
    simp only [run,BinarySolver.run,ih]
    cases BinarySolver.run M w j with
    | none => rfl
    | some z => exact bit_step M z

theorem bit_table_inverse {a s : Nat} (M : Table 2 a s) :
    fromBitTable (toBitTable M) = M := by
  funext q b
  unfold fromBitTable toBitTable
  cases M q b with
  | none => rfl
  | some v => obtain ⟨r,A⟩ := v; cases A <;> rfl

theorem binary_polynomialTime : PolynomialTime 2 ↔ BinarySolver.PolynomialTime := by
  unfold PolynomialTime MachinePolynomialTime BinarySolver.PolynomialTime
  constructor
  · rintro ⟨_,a,s,k,M,hM⟩
    refine ⟨a,s,k,toBitTable M,?_⟩
    intro w
    obtain ⟨j,hj,q,i,out,hr,hs,hc⟩ := hM (w.map encodeBit)
    have hout := map_encode_decodeBit out
    have hcells : @cells 2 a out i = BinarySolver.cells (out.map decodeBit) i := by
      calc
        cells out i = cells ((out.map decodeBit).map encodeBit) i := congrArg (fun z => cells z i) hout.symm
        _ = _ := bit_cells _ _
    refine ⟨j,by simpa only [List.length_map] using hj,q,i,out.map decodeBit,?_,?_,?_⟩
    · rw [← bit_run, bit_table_inverse,← hcells]
      exact hr
    · rw [← bit_step, bit_table_inverse,← hcells]
      exact hs
    · apply (binary_correct w (out.map decodeBit)).mp
      simpa only [hout] using hc
  · rintro ⟨a,s,k,M,hM⟩
    refine ⟨⟨by decide⟩,a,s,k,fromBitTable M,?_⟩
    intro w
    obtain ⟨j,hj,q,i,out,hr,hs,hc⟩ := hM (w.map decodeBit)
    have hw := map_encode_decodeBit w
    refine ⟨j,by simpa only [List.length_map] using hj,q,i,out.map encodeBit,?_,?_,?_⟩
    · rw [← hw,bit_run,bit_cells]
      exact hr
    · rw [bit_step,bit_cells]
      exact hs
    · have hh := (binary_correct (w.map decodeBit) out).mpr hc
      simpa only [hw] using hh

end FixedPrimeDLP
