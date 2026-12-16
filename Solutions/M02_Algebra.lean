import Definitions.Def_FixedDLP_SpecBridge

namespace FixedDLP

open FixedPrimeDLP Polynomial

variable {p : Nat} [NeZero p]

theorem poly_coeff_word (w : FixedPrimeDLP.Word p) (i : Nat) :
    (poly w).coeff i = (FixedPrimeDLP.coeff w i : ZMod p) := by
  induction w generalizing i with
  | nil =>
      cases i <;> simp [poly, FixedPrimeDLP.coeff, FixedPrimeDLP.dzero,
        FixedPrimeDLP.digitOf]
  | cons c cs ih =>
      cases i with
      | zero =>
          simp [poly, FixedPrimeDLP.coeff]
      | succ i =>
          simp [poly, FixedPrimeDLP.coeff, ih]


theorem digitOf_cast (n : Nat) : (FixedPrimeDLP.digitOf (p := p) n : ZMod p) = n := by
  simp [FixedPrimeDLP.digitOf, ZMod.natCast_eq_natCast_iff]

theorem addDigit_cast (a b : Fin p) :
    (FixedPrimeDLP.addDigit (p := p) a b : ZMod p) = (a : ZMod p) + (b : ZMod p) := by
  simp [FixedPrimeDLP.addDigit, digitOf_cast]

theorem mul_cast (u v : Nat → Fin p) (i : Nat) :
    (FixedPrimeDLP.mul u v i : ZMod p) =
      ∑ j ∈ Finset.range (i + 1), (u j : ZMod p) * (v (i - j) : ZMod p) := by
  let F : Nat → ZMod p := fun j => (u j : ZMod p) * (v (i - j) : ZMod p)
  have loop (k : Nat) :
      ((List.range k).foldl
        (fun z j => FixedPrimeDLP.addDigit (p := p) z
          (FixedPrimeDLP.digitOf (p := p) ((u j).val * (v (i - j)).val)))
        (FixedPrimeDLP.dzero (p := p)) : Fin p) = ∑ j ∈ Finset.range k, F j := by
    induction k with
    | zero => simp [FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf]
    | succ k ih =>
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [addDigit_cast (p := p), digitOf_cast (p := p), ih,
          Finset.sum_range_succ]
        simp [F]
  unfold FixedPrimeDLP.mul
  simpa [F] using loop (i + 1)

theorem poly_mul_coeff_words (u v : FixedPrimeDLP.Word p) (i : Nat) :
    (poly u * poly v).coeff i =
      (FixedPrimeDLP.mul (FixedPrimeDLP.coeff u) (FixedPrimeDLP.coeff v) i : ZMod p) := by
  rw [Polynomial.coeff_mul]
  rw [mul_cast]
  apply Finset.sum_bij (fun a ha => a.1)
  · intro a ha
    simp only [Finset.mem_range]
    have hmem := (Finset.mem_antidiagonal.mp ha)
    omega
  · intro a ha b hb hab
    exact Prod.ext (congrArg id hab) (by
      have h₁ := (Finset.mem_antidiagonal.mp ha)
      have h₂ := (Finset.mem_antidiagonal.mp hb)
      omega)
  · intro b hb
    refine ⟨(b, i - b), ?_, ?_⟩
    · simp only [Finset.mem_antidiagonal]
      have := (Finset.mem_range.mp hb)
      omega
    · rfl
  · intro a ha
    simp only [poly_coeff_word]
    congr 1
    have h := (Finset.mem_antidiagonal.mp ha)
    have hy : a.2 = i - a.1 := by omega
    rw [hy]


theorem negDigit_cast (a : Fin p) :
    (FixedPrimeDLP.negDigit (p := p) a : ZMod p) = -(a : ZMod p) := by
  simp [FixedPrimeDLP.negDigit, digitOf_cast]

theorem poly_mul_coeff_seq (P : Polynomial (ZMod p)) (c : Nat → Fin p)
    (hP : ∀ i, P.coeff i = (c i : ZMod p))
    (g : FixedPrimeDLP.Word p) (i : Nat) :
    (P * poly g).coeff i =
      (FixedPrimeDLP.mul c (FixedPrimeDLP.coeff g) i : ZMod p) := by
  rw [Polynomial.coeff_mul]
  rw [mul_cast]
  apply Finset.sum_bij (fun a ha => a.1)
  · intro a ha
    simp only [Finset.mem_range]
    have hmem := (Finset.mem_antidiagonal.mp ha)
    omega
  · intro a ha b hb hab
    exact Prod.ext (congrArg id hab) (by
      have h₁ := (Finset.mem_antidiagonal.mp ha)
      have h₂ := (Finset.mem_antidiagonal.mp hb)
      omega)
  · intro b hb
    refine ⟨(b, i - b), ?_, ?_⟩
    · simp only [Finset.mem_antidiagonal]
      have := (Finset.mem_range.mp hb)
      omega
    · rfl
  · intro a ha
    rw [hP, poly_coeff_word]
    have h := (Finset.mem_antidiagonal.mp ha)
    have hy : a.2 = i - a.1 := by omega
    rw [hy]

theorem poly_pow_coeff_word (g : FixedPrimeDLP.Word p) (j i : Nat) :
    (poly g ^ j).coeff i = (FixedPrimeDLP.pow g j i : ZMod p) := by
  induction j generalizing i with
  | zero =>
      cases i <;> simp [FixedPrimeDLP.pow, FixedPrimeDLP.done,
        FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf, Polynomial.coeff_one]
  | succ j ih =>
      rw [pow_succ]
      exact (poly_mul_coeff_seq (poly g ^ j) (FixedPrimeDLP.pow g j)
        (fun k => ih k) g i)

def polyWord (P : Polynomial (ZMod p)) : FixedPrimeDLP.Word p :=
  List.ofFn fun i : Fin (P.natDegree + 1) =>
    FixedPrimeDLP.digitOf (p := p) (P.coeff i.val).val

theorem poly_polyWord (P : Polynomial (ZMod p)) : poly (polyWord P) = P := by
  apply Polynomial.ext
  intro i
  rw [poly_coeff_word]
  unfold polyWord FixedPrimeDLP.coeff
  rw [List.getElem?_ofFn]
  by_cases hi : i < P.natDegree + 1
  · simp only [hi, dite_true, Option.getD_some]
    simp [FixedPrimeDLP.digitOf, ZMod.natCast_zmod_val]
  · have hdeg : P.natDegree < i := by omega
    simp only [hi, dite_false, Option.getD_none]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    simp [FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf]

theorem fin_zmod_injective {a b : Fin p} (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  apply Fin.ext
  have hv := congrArg ZMod.val h
  have hv' : a.val % p = b.val % p := by simpa using hv
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hv'
  exact hv' 

theorem eqmod_coeff_cast (f g h t : FixedPrimeDLP.Word p) (j i : Nat) :
    (FixedPrimeDLP.addDigit
      (FixedPrimeDLP.pow g j i) (FixedPrimeDLP.negDigit (FixedPrimeDLP.coeff h i)) : ZMod p) =
      (FixedPrimeDLP.mul (FixedPrimeDLP.coeff f) (FixedPrimeDLP.coeff t) i : ZMod p) ↔
      (poly g ^ j - poly h).coeff i = (poly f * poly t).coeff i := by
  constructor
  · intro hc
    rw [addDigit_cast, negDigit_cast, ← poly_pow_coeff_word, ← poly_coeff_word,
      ← poly_mul_coeff_words] at hc
    rw [Polynomial.coeff_sub]
    simpa only [sub_eq_add_neg] using hc
  · intro hc
    rw [addDigit_cast, negDigit_cast, ← poly_pow_coeff_word, ← poly_coeff_word,
      ← poly_mul_coeff_words]
    rw [Polynomial.coeff_sub] at hc
    simpa only [sub_eq_add_neg] using hc

theorem eqmod_coeff (f g h t : FixedPrimeDLP.Word p) (j i : Nat) :
    FixedPrimeDLP.addDigit (FixedPrimeDLP.pow g j i)
      (FixedPrimeDLP.negDigit (FixedPrimeDLP.coeff h i)) =
      FixedPrimeDLP.mul (FixedPrimeDLP.coeff f) (FixedPrimeDLP.coeff t) i ↔
      (poly g ^ j - poly h).coeff i = (poly f * poly t).coeff i := by
  constructor
  · intro he
    apply (eqmod_coeff_cast f g h t j i).mp
    exact congrArg (fun x : Fin p => (x : ZMod p)) he
  · intro he
    apply fin_zmod_injective
    exact (eqmod_coeff_cast f g h t j i).mpr he

theorem eqmod_iff_poly_dvd (f g h : FixedPrimeDLP.Word p) (j : Nat) :
    FixedPrimeDLP.EqMod f g j h ↔ poly f ∣ poly g ^ j - poly h := by
  constructor
  · rintro ⟨t, ht⟩
    have heq : poly g ^ j - poly h = poly f * poly t := by
      apply Polynomial.ext
      intro i
      exact (eqmod_coeff f g h t j i).mp (ht i)
    exact ⟨poly t, heq⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨polyWord Q, ?_⟩
    intro i
    apply (eqmod_coeff f g h (polyWord Q) j i).mpr
    rw [poly_polyWord]
    exact congrArg (fun P => P.coeff i) hQ

end FixedDLP

namespace FixedDLP

open FixedPrimeDLP Polynomial

variable {p : Nat} [NeZero p]

theorem poly_append_dzero (w : FixedPrimeDLP.Word p) :
    poly (w ++ [FixedPrimeDLP.dzero]) = poly w := by
  induction w with
  | nil => simp [poly, FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf]
  | cons c cs ih => simp [poly, ih]

theorem poly_replicate_dzero (k : Nat) :
    poly (List.replicate k (FixedPrimeDLP.dzero (p := p))) = 0 := by
  induction k with
  | zero => simp [poly]
  | succ k ih =>
      rw [List.replicate_succ, poly]
      rw [ih]
      simp [FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf]

theorem poly_append_zeros (w : FixedPrimeDLP.Word p) (k : Nat) :
    poly (w ++ List.replicate k (FixedPrimeDLP.dzero (p := p))) = poly w := by
  induction w with
  | nil => simpa [poly] using poly_replicate_dzero (p := p) k
  | cons c cs ih => simp [poly, ih]

def wordRep (n : Nat) (P : Polynomial (ZMod p)) : FixedPrimeDLP.Word p :=
  polyWord P ++ List.replicate (n - P.natDegree) FixedPrimeDLP.dzero

theorem wordRep_length {n : Nat} {P : Polynomial (ZMod p)}
    (hP : P.natDegree ≤ n) : (wordRep n P).length = n + 1 := by
  unfold wordRep
  rw [List.length_append, List.length_replicate, polyWord]
  simp only [List.length_ofFn]
  omega

theorem poly_wordRep {n : Nat} {P : Polynomial (ZMod p)}
    (hP : P.natDegree ≤ n) : poly (wordRep n P) = P := by
  unfold wordRep
  rw [poly_append_zeros]
  exact poly_polyWord P

theorem coeff_productWord (u v : FixedPrimeDLP.Word p) (i : Nat) :
    FixedPrimeDLP.coeff (FixedPrimeDLP.productWord u v) i =
      if i < u.length + v.length then
        FixedPrimeDLP.mul (FixedPrimeDLP.coeff u) (FixedPrimeDLP.coeff v) i
      else FixedPrimeDLP.dzero := by
  unfold FixedPrimeDLP.productWord FixedPrimeDLP.coeff
  by_cases hi : i < u.length + v.length
  · simp [hi, List.getElem?_map, List.getElem?_range, hi]
  · simp [hi, List.getElem?_map]

theorem poly_coeff_mul_zero_past (u v : FixedPrimeDLP.Word p) (i : Nat)
    (hi : u.length + v.length ≤ i) : (poly u * poly v).coeff i = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro a ha
  have hsum := Finset.mem_antidiagonal.mp ha
  by_cases hu : u.length ≤ a.1
  · rw [show (poly u).coeff a.1 = 0 from by
      rw [poly_coeff_word, FixedPrimeDLP.coeff_past_length u a.1 hu]
      simp [FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf]]
    simp
  · have hv : v.length ≤ a.2 := by omega
    rw [show (poly v).coeff a.2 = 0 from by
      rw [poly_coeff_word, FixedPrimeDLP.coeff_past_length v a.2 hv]
      simp [FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf]]
    simp

theorem poly_productWord (u v : FixedPrimeDLP.Word p) :
    poly (FixedPrimeDLP.productWord u v) = poly u * poly v := by
  apply Polynomial.ext
  intro i
  rw [poly_coeff_word, coeff_productWord]
  by_cases hi : i < u.length + v.length
  · simp [hi, poly_mul_coeff_words]
  · simp [hi, poly_coeff_mul_zero_past u v i (by omega),
      FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf]

end FixedDLP

namespace FixedDLP

open FixedPrimeDLP Polynomial

variable {p : Nat} [NeZero p]

private theorem mem_allWords_length (m : Nat) (w : FixedPrimeDLP.Word p) :
    w ∈ FixedPrimeDLP.allWords m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp [FixedPrimeDLP.allWords]
  | succ m ih =>
      cases w with
      | nil => simp [FixedPrimeDLP.allWords]
      | cons c cs =>
          simp only [FixedPrimeDLP.allWords, List.mem_flatMap, List.mem_range,
            List.mem_map]
          constructor
          · rintro ⟨a, ha, b, hb, heq⟩
            have hhead : FixedPrimeDLP.digitOf a = c := by
              injection heq
            have htail : b = cs := by
              injection heq
            subst b
            have hlen := (ih cs).mp hb
            simp [hlen]
          · intro hlen
            refine ⟨c.val, c.isLt, cs, (ih cs).mpr ?_, ?_⟩
            · simp only [List.length_cons] at hlen
              omega
            · simp [FixedPrimeDLP.digitOf, Nat.mod_eq_of_lt c.isLt]

theorem fin_cast_zero_iff (c : Fin p) :
    (c : ZMod p) = 0 ↔ c = 0 := by
  constructor
  · intro h
    apply fin_zmod_injective
    simpa using h
  · intro h
    subst c
    simp

theorem poly_unit_word (hp : Nat.Prime p) (u : FixedPrimeDLP.Word p) :
    IsUnit (poly u) ↔ FixedPrimeDLP.IsUnit u := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  constructor
  · intro hu
    have hnz : poly u ≠ 0 := by
      intro hz
      exact hu.ne_zero hz
    have hdeg : (poly u).natDegree = 0 := by
      have := (Polynomial.isUnit_iff_degree_eq_zero.mp hu)
      rw [Polynomial.degree_eq_natDegree hnz] at this
      exact_mod_cast this
    obtain ⟨a, ha⟩ := (Polynomial.natDegree_eq_zero.mp hdeg)
    have hconst : (poly u).coeff 0 = a := by
      rw [← ha, Polynomial.coeff_C_zero]
    have hpos : ∀ i, 0 < i → (poly u).coeff i = 0 := by
      intro i hi
      cases i with
      | zero => simp at hi
      | succ i => rw [← ha, Polynomial.coeff_C_succ]
    have hc : (FixedPrimeDLP.coeff u 0 : ZMod p) ≠ 0 := by
      rw [← poly_coeff_word, hconst]
      intro hz
      have hzero : a = 0 := by
        calc
          a = (poly u).coeff 0 := hconst.symm
          _ = a := hconst
          _ = 0 := hz
      apply hnz
      calc
        poly u = Polynomial.C a := ha.symm
        _ = 0 := by simp [hzero]
    have ht : ∀ i, 0 < i → FixedPrimeDLP.coeff u i = FixedPrimeDLP.dzero := by
      intro i hi
      have hci : (FixedPrimeDLP.coeff u i : ZMod p) = 0 := by
        rw [← poly_coeff_word, hpos i hi]
      exact (fin_cast_zero_iff _).mp hci
    have hc' : FixedPrimeDLP.coeff u 0 ≠ FixedPrimeDLP.dzero := by
      intro hz
      exact hc (by
        simpa [FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf] using
          congrArg (fun x : Fin p => (x : ZMod p)) hz)
    exact ⟨hc', ht⟩
  · intro hu
    rcases hu with ⟨hc, ht⟩
    have hpoly : poly u = Polynomial.C (FixedPrimeDLP.coeff u 0 : ZMod p) := by
      apply Polynomial.ext
      intro i
      cases i with
      | zero => rw [Polynomial.coeff_C_zero, poly_coeff_word]
      | succ i =>
          rw [Polynomial.coeff_C_succ, poly_coeff_word]
          have hzero := ht (i+1) (by omega)
          rw [hzero]
          simp [FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf]
    rw [hpoly]
    apply Polynomial.isUnit_C.mpr
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact hc ((fin_cast_zero_iff (FixedPrimeDLP.coeff u 0)).mp hz)

end FixedDLP

namespace FixedDLP

open FixedPrimeDLP Polynomial

variable {p : Nat} [NeZero p]

private theorem noFactors_implies_condition {f u v : FixedPrimeDLP.Word p}
    (hnf : FixedPrimeDLP.NoFactors f)
    (hu : u.length = f.length) (hv : v.length = f.length)
    (hsame : FixedPrimeDLP.sameCoefficients f (FixedPrimeDLP.productWord u v) = true) :
    FixedPrimeDLP.wordUnit u = true ∨ FixedPrimeDLP.wordUnit v = true := by
  unfold FixedPrimeDLP.NoFactors at hnf
  have houter := (List.all_eq_true.mp hnf) u
    ((mem_allWords_length f.length u).mpr hu)
  have hinner := (List.all_eq_true.mp houter) v
    ((mem_allWords_length f.length v).mpr hv)
  simp [hsame] at hinner
  exact hinner

theorem noFactors_iff_irreducible (hp : Nat.Prime p) {n : Nat}
    {f : FixedPrimeDLP.Word p} (hn : 0 < n) (hlen : f.length = n + 1)
    (hmonic : (poly f).Monic) (hdegree : (poly f).natDegree = n) :
    FixedPrimeDLP.NoFactors f ↔ Irreducible (poly f) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hfnz : poly f ≠ 0 := hmonic.ne_zero
  have hfnotunit : ¬ IsUnit (poly f) := by
    intro hunit
    have hdeg0 := Polynomial.isUnit_iff_degree_eq_zero.mp hunit
    rw [Polynomial.degree_eq_natDegree hfnz, hdegree] at hdeg0
    have hn0 : n = 0 := by exact_mod_cast hdeg0
    omega
  constructor
  · intro hnf
    apply (irreducible_iff).2
    refine ⟨hfnotunit, ?_⟩
    intro A B hAB
    have hABnzA : A ≠ 0 := by
      intro hA0
      rw [hA0, zero_mul] at hAB
      exact hfnz hAB
    have hABnzB : B ≠ 0 := by
      intro hB0
      rw [hB0, mul_zero] at hAB
      exact hfnz hAB
    have hdegAB := congrArg Polynomial.natDegree hAB
    rw [Polynomial.natDegree_mul hABnzA hABnzB, hdegree] at hdegAB
    have hAle : A.natDegree ≤ n := by omega
    have hBle : B.natDegree ≤ n := by omega
    let u := wordRep n A
    let v := wordRep n B
    have hul : u.length = f.length := by rw [wordRep_length hAle, hlen]
    have hvl : v.length = f.length := by rw [wordRep_length hBle, hlen]
    have hpw : poly (FixedPrimeDLP.productWord u v) = poly f := by
      rw [poly_productWord, poly_wordRep hAle, poly_wordRep hBle, hAB]
    have hsame : FixedPrimeDLP.sameCoefficients f (FixedPrimeDLP.productWord u v) = true := by
      apply (FixedPrimeDLP.sameCoefficients_iff f (FixedPrimeDLP.productWord u v)).2
      intro i
      have hc := congrArg (fun P : Polynomial (ZMod p) => P.coeff i) hpw
      have hc' : (FixedPrimeDLP.coeff (FixedPrimeDLP.productWord u v) i : ZMod p) =
          (FixedPrimeDLP.coeff f i : ZMod p) := by
        calc
          (FixedPrimeDLP.coeff (FixedPrimeDLP.productWord u v) i : ZMod p) =
              (poly (FixedPrimeDLP.productWord u v)).coeff i :=
            (poly_coeff_word _ _).symm
          _ = (poly f).coeff i := hc
          _ = (FixedPrimeDLP.coeff f i : ZMod p) := poly_coeff_word f i
      exact fin_zmod_injective hc'.symm
    rcases noFactors_implies_condition hnf hul hvl hsame with hu | hv
    · left
      have huPoly := (poly_unit_word hp u).2 ((FixedPrimeDLP.wordUnit_iff u).mp hu)
      rw [poly_wordRep hAle] at huPoly
      exact huPoly
    · right
      have hvPoly := (poly_unit_word hp v).2 ((FixedPrimeDLP.wordUnit_iff v).mp hv)
      rw [poly_wordRep hBle] at hvPoly
      exact hvPoly
  · intro hirr
    unfold FixedPrimeDLP.NoFactors
    apply List.all_eq_true.mpr
    intro u hu
    apply List.all_eq_true.mpr
    intro v hv
    by_cases hs : FixedPrimeDLP.sameCoefficients f (FixedPrimeDLP.productWord u v) = true
    · have hul : u.length = f.length := (mem_allWords_length f.length u).1 hu
      have hvl : v.length = f.length := (mem_allWords_length f.length v).1 hv
      have hpoly : poly f = poly u * poly v := by
        apply Polynomial.ext
        intro i
        have hcoeff := (FixedPrimeDLP.sameCoefficients_iff f
          (FixedPrimeDLP.productWord u v)).mp hs i
        calc
          (poly f).coeff i = (FixedPrimeDLP.coeff f i : ZMod p) := poly_coeff_word f i
          _ = (FixedPrimeDLP.coeff (FixedPrimeDLP.productWord u v) i : ZMod p) :=
            congrArg (fun c : Fin p => (c : ZMod p)) hcoeff
          _ = (poly (FixedPrimeDLP.productWord u v)).coeff i :=
            (poly_coeff_word (FixedPrimeDLP.productWord u v) i).symm
          _ = (poly u * poly v).coeff i := by rw [poly_productWord]
      have hfactor := (irreducible_iff.mp hirr).2 hpoly
      rcases hfactor with hunit | hunit
      · have hw := (poly_unit_word hp u).1 hunit
        simp [FixedPrimeDLP.wordUnit_iff, hw]
      · have hw := (poly_unit_word hp v).1 hunit
        simp [FixedPrimeDLP.wordUnit_iff, hw]
    · simp [hs]

end FixedDLP

namespace FixedDLP

open FixedPrimeDLP Polynomial

variable {p : Nat} [NeZero p]

theorem poly_coeff_past_word (w : FixedPrimeDLP.Word p) {i : Nat}
    (hi : w.length ≤ i) : (poly w).coeff i = 0 := by
  rw [poly_coeff_word, FixedPrimeDLP.coeff_past_length w i hi]
  simp [FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf]

theorem poly_natDegree_le_word_length (w : FixedPrimeDLP.Word p) :
    (poly w).natDegree ≤ w.length := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact poly_coeff_past_word w (by omega)

theorem poly_monic_natDegree_of_leading_word (hp : Nat.Prime p)
    (w : FixedPrimeDLP.Word p) {n : Nat} (hn : w.length = n + 1) (hc : FixedPrimeDLP.coeff w n = FixedPrimeDLP.done) :
    (poly w).Monic ∧ (poly w).natDegree = n := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hcn : (poly w).coeff n = 1 := by
    rw [poly_coeff_word, hc]
    simpa [FixedPrimeDLP.done] using (digitOf_cast (p := p) 1)
  have hdeg : (poly w).natDegree ≤ n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    exact poly_coeff_past_word w (by omega)
  have hnotlt : ¬(poly w).natDegree < n := by
    intro hlt
    have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    rw [hcn] at hzero
    exact one_ne_zero hzero
  have hnat : (poly w).natDegree = n := by omega
  refine ⟨?_, hnat⟩
  rw [Polynomial.Monic.def, ← Polynomial.coeff_natDegree, hnat]
  exact hcn

theorem word_leading_digit_of_monic (hp : Nat.Prime p) (w : FixedPrimeDLP.Word p)
    {n : Nat} (hn : w.length = n + 1) (hm : (poly w).Monic)
    (hd : (poly w).natDegree = n) : FixedPrimeDLP.coeff w n = FixedPrimeDLP.done := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hcn : (poly w).coeff n = 1 := by
    calc
      (poly w).coeff n = (poly w).coeff (poly w).natDegree := by rw [hd]
      _ = (poly w).leadingCoeff := Polynomial.coeff_natDegree
      _ = 1 := Polynomial.Monic.def.mp hm
  apply fin_zmod_injective
  calc
    (FixedPrimeDLP.coeff w n : ZMod p) = (poly w).coeff n :=
      (poly_coeff_word w n).symm
    _ = 1 := hcn
    _ = (FixedPrimeDLP.done : ZMod p) := by
      symm
      simpa [FixedPrimeDLP.done] using (digitOf_cast (p := p) 1)

theorem poly_word_nonzero_iff (hp : Nat.Prime p) (w : FixedPrimeDLP.Word p) :
    poly w ≠ 0 ↔ ∃ c, c ∈ w ∧ c ≠ FixedPrimeDLP.dzero := by
  constructor
  · intro hP
    by_contra hn
    push_neg at hn
    apply hP
    apply Polynomial.ext
    intro i
    have hcoeff : FixedPrimeDLP.coeff w i = FixedPrimeDLP.dzero := by
      by_cases hi : i < w.length
      · have hmem := List.getElem_mem hi
        have hnot := hn w[i] hmem
        have hget : w[i]? = some w[i] := (List.getElem?_eq_some_iff).2 ⟨hi, rfl⟩
        simp [FixedPrimeDLP.coeff, hget, hnot]
      · exact FixedPrimeDLP.coeff_past_length w i (by omega)
    rw [poly_coeff_word, hcoeff]
    simp [FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf]
  · rintro ⟨c, hc, hcn⟩ hzero
    have hmem := (List.mem_iff_getElem.mp hc)
    rcases hmem with ⟨i, hi, hget⟩
    have hci : FixedPrimeDLP.coeff w i = c := by
      simp [FixedPrimeDLP.coeff, List.getElem?_eq_some_iff.mpr ⟨hi, hget⟩]
    have hcoeff := congrArg (fun P : Polynomial (ZMod p) => P.coeff i) hzero
    rw [poly_coeff_word, hci] at hcoeff
    have hc0 : (c : ZMod p) = 0 := by simpa using hcoeff
    have : c = FixedPrimeDLP.dzero := by
      apply fin_zmod_injective
      simpa [FixedPrimeDLP.dzero, FixedPrimeDLP.digitOf] using hc0
    exact hcn this

theorem valid_iff_mathValid (hp : Nat.Prime p) {n : Nat}
    (hn : 0 < n) (f g h : FixedPrimeDLP.Word p) :
    FixedPrimeDLP.Valid n f g h ↔ MathValid n f g h := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  constructor
  · rintro ⟨hn', hfLen, hfLead, hnf, hgLen, hgNonzero, hhLen, hhNonzero⟩
    have ⟨hfMonic, hfDeg⟩ := poly_monic_natDegree_of_leading_word hp f hfLen hfLead
    exact ⟨hn', hfLen, hfMonic, hfDeg,
      (noFactors_iff_irreducible hp hn hfLen hfMonic hfDeg).mp hnf,
      hgLen, (poly_word_nonzero_iff hp g).2 hgNonzero,
      hhLen, (poly_word_nonzero_iff hp h).2 hhNonzero⟩
  · rintro ⟨hn', hfLen, hfMonic, hfDeg, hirr, hgLen, hgNonzero, hhLen, hhNonzero⟩
    refine ⟨hn', hfLen, word_leading_digit_of_monic hp f hfLen hfMonic hfDeg,
      (noFactors_iff_irreducible hp hn hfLen hfMonic hfDeg).mpr hirr,
      hgLen, (poly_word_nonzero_iff hp g).1 hgNonzero,
      hhLen, (poly_word_nonzero_iff hp h).1 hhNonzero⟩

end FixedDLP

namespace FixedDLP

open FixedPrimeDLP Polynomial

variable {p : Nat} [NeZero p]

theorem poly_natDegree_lt_of_word_length (w : FixedPrimeDLP.Word p) {n : Nat}
    (hw : w.length = n) (hP : poly w ≠ 0) : (poly w).natDegree < n := by
  have hle := poly_natDegree_le_word_length w
  by_contra hlt
  have heq : (poly w).natDegree = n := by omega
  have hlead := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hcn : (poly w).coeff n ≠ 0 := by
    rw [← heq, Polynomial.coeff_natDegree]
    exact hlead
  have hlen : w.length ≤ n := by omega
  have hcz := poly_coeff_past_word w (by omega)
  exact hcn hcz

theorem no_dvd_of_natDegree_lt {R : Type*} [Field R]
    {F G : Polynomial R} (hF : F ≠ 0) (hG : G ≠ 0)
    (hdeg : G.natDegree < F.natDegree) : ¬ F ∣ G := by
  rintro ⟨Q, hQ⟩
  have hQne : Q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hQ
    exact hG hQ
  have hmul := Polynomial.natDegree_mul hF hQne
  have hdegEq : G.natDegree = F.natDegree + Q.natDegree := by
    rw [hQ, hmul]
  omega

end FixedDLP

namespace FixedDLP

open FixedPrimeDLP Polynomial

variable {p : Nat} [NeZero p]

noncomputable def adjoinRootModel (hp : Nat.Prime p) {n : Nat}
    {f g h : FixedPrimeDLP.Word p} (hv : MathValid n f g h) : FieldModel p n f g h := by
  classical
  rcases hv with ⟨hn, hfLen, hfMonic, hfDeg, hfIrr, hgLen, hgNZ, hhLen, hhNZ⟩
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let P := poly f
  have hPnz : P ≠ 0 := hfMonic.ne_zero
  letI : Fact (Irreducible P) := ⟨by simpa [P] using hfIrr⟩
  let F := AdjoinRoot P
  letI : Field F := AdjoinRoot.instField
  let pb := AdjoinRoot.powerBasis hPnz
  letI : CharP F p := ⟨by
    intro x
    let ι : ZMod p →+* F := algebraMap (ZMod p) F
    have hι : Function.Injective ι := RingHom.injective ι
    have hcast (x : Nat) : (x : F) = ι (x : ZMod p) := by simp [ι]
    constructor
    · intro hx
      have hx' : ι (x : ZMod p) = 0 := by rw [← hcast x]; exact hx
      have hxZ : (x : ZMod p) = 0 := hι (by simpa using hx')
      exact (ZMod.natCast_eq_zero_iff x p).mp hxZ
    · intro hdiv
      rcases hdiv with ⟨k, rfl⟩
      simp [hcast]⟩
  letI : Fintype (ZMod p) := ZMod.fintype p
  letI : Fintype F := Fintype.ofEquiv (Fin pb.dim →₀ ZMod p)
    ((pb.basis.repr).toEquiv.symm)
  have hdim : Module.finrank (ZMod p) F = n := by
    rw [PowerBasis.finrank, AdjoinRoot.powerBasis_dim hPnz]
    change (poly f).natDegree = n
    exact hfDeg
  have hcard : Fintype.card F = p ^ n := by
    calc
      Fintype.card F = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) F :=
        Module.card_eq_pow_finrank
      _ = p ^ n := by rw [ZMod.card, hdim]
  have hglt : (poly g).natDegree < n :=
    poly_natDegree_lt_of_word_length g hgLen hgNZ
  have hhlt : (poly h).natDegree < n :=
    poly_natDegree_lt_of_word_length h hhLen hhNZ
  have hgndvd : ¬ poly f ∣ poly g :=
    no_dvd_of_natDegree_lt hPnz hgNZ (by rw [hfDeg]; exact hglt)
  have hhndvd : ¬ poly f ∣ poly h :=
    no_dvd_of_natDegree_lt hPnz hhNZ (by rw [hfDeg]; exact hhlt)
  let gu : Fˣ := Units.mk0 (AdjoinRoot.mk P (poly g)) (by
    intro hz
    exact hgndvd ((AdjoinRoot.mk_eq_zero.mp hz)))
  let hu : Fˣ := Units.mk0 (AdjoinRoot.mk P (poly h)) (by
    intro hz
    exact hhndvd ((AdjoinRoot.mk_eq_zero.mp hz)))
  refine {
    F := F
    field := inferInstance
    finite := inferInstance
    characteristic := inferInstance
    cardinality := hcard
    quotient := RingEquiv.refl F
    gUnit := gu
    hUnit := hu
    g_rep := ?_
    h_rep := ?_
    g_period := ?_
    h_period := ?_
    power := ?_
  }
  · rfl
  · rfl
  · intro e
    constructor
    · intro hdvd
      apply Units.ext
      change (AdjoinRoot.mk P (poly g)) ^ e = 1
      have hk : AdjoinRoot.mk P (poly g ^ e - 1) = 0 :=
        (AdjoinRoot.mk_eq_zero).2 hdvd
      rw [map_sub, map_pow, map_one] at hk
      exact sub_eq_zero.mp hk
    · intro hpw
      have hk : AdjoinRoot.mk P (poly g ^ e - 1) = 0 := by
        rw [map_sub, map_pow, map_one]
        have hpw' : (AdjoinRoot.mk P (poly g)) ^ e = 1 := by
          simpa [gu] using congrArg (fun u : Fˣ => (u : F)) hpw
        exact sub_eq_zero.mpr hpw'
      exact (AdjoinRoot.mk_eq_zero).mp hk
  · intro e
    constructor
    · intro hdvd
      apply Units.ext
      change (AdjoinRoot.mk P (poly h)) ^ e = 1
      have hk : AdjoinRoot.mk P (poly h ^ e - 1) = 0 :=
        (AdjoinRoot.mk_eq_zero).2 hdvd
      rw [map_sub, map_pow, map_one] at hk
      exact sub_eq_zero.mp hk
    · intro hpw
      have hk : AdjoinRoot.mk P (poly h ^ e - 1) = 0 := by
        rw [map_sub, map_pow, map_one]
        have hpw' : (AdjoinRoot.mk P (poly h)) ^ e = 1 := by
          simpa [hu] using congrArg (fun u : Fˣ => (u : F)) hpw
        exact sub_eq_zero.mpr hpw'
      exact (AdjoinRoot.mk_eq_zero).mp hk
  · intro j
    constructor
    · intro hdvd
      apply Units.ext
      change (AdjoinRoot.mk P (poly g)) ^ j = AdjoinRoot.mk P (poly h)
      have hk : AdjoinRoot.mk P (poly g ^ j - poly h) = 0 :=
        (AdjoinRoot.mk_eq_zero).2 hdvd
      rw [map_sub, map_pow] at hk
      exact sub_eq_zero.mp hk
    · intro hpw
      have hk : AdjoinRoot.mk P (poly g ^ j - poly h) = 0 := by
        rw [map_sub, map_pow]
        have hpw' : (AdjoinRoot.mk P (poly g)) ^ j = AdjoinRoot.mk P (poly h) := by
          simpa [gu, hu] using congrArg (fun u : Fˣ => (u : F)) hpw
        exact sub_eq_zero.mpr hpw'
      exact (AdjoinRoot.mk_eq_zero).mp hk

end FixedDLP
