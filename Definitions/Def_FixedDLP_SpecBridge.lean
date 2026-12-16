import Spec.FixedPrimeDLPStatement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Tactic

/-!
The polynomial specification and the integer-tape specification have independent
semantics. The open bridge card proves their agreement. The TM0 transport at the
end of this file is proved directly, preserving every transition and the clock.
The transport is adapted from the MIT-licensed BitDLPTape.lean reference.
-/
namespace FixedDLP

open FixedPrimeDLP Polynomial Turing

variable {p : Nat} [NeZero p]

theorem isPrime_iff_natPrime (p : Nat) :
    FixedPrimeDLP.IsPrime p ↔ Nat.Prime p := Nat.prime_def.symm

theorem prime_cases {p : Nat} (hp : Nat.Prime p) :
    p = 2 ∨ (3 ≤ p ∧ Odd p) := by
  rcases hp.eq_two_or_odd with h | h
  · exact Or.inl h
  · right
    refine ⟨by have := hp.two_le; omega, ?_⟩
    exact Nat.odd_iff.mpr h

noncomputable def poly : Word p → Polynomial (ZMod p)
  | [] => 0
  | c :: cs => C (c.val : ZMod p) + X * poly cs

/-- Coefficient lengths remain part of the mathematical input format. -/
def MathValid (n : Nat) (f g h : Word p) : Prop :=
  0 < n ∧ f.length = n + 1 ∧ (poly f).Monic ∧
    (poly f).natDegree = n ∧ Irreducible (poly f) ∧
    g.length = n ∧ poly g ≠ 0 ∧ h.length = n ∧ poly h ≠ 0

structure DLPResult where
  period : Nat
  logarithm : Option Nat
  deriving DecidableEq

def encodeResult (r : DLPResult) : Word p :=
  [dzero, done, dzero, done] ++ number r.period ++
    (match r.logarithm with
    | some j => [dzero, done] ++ number j
    | none => []) ++ [dzero, dzero, dzero, dzero]

def MathAnswer (f g h out : Word p) : Prop :=
  ∃ e : Nat, 0 < e ∧ poly f ∣ poly g ^ e - 1 ∧
    (∀ u : Nat, 0 < u → poly f ∣ poly g ^ u - 1 → e ≤ u) ∧
    ((∃ j : Nat, j < e ∧ poly f ∣ poly g ^ j - poly h ∧
       (∀ u : Nat, poly f ∣ poly g ^ u - poly h → j ≤ u) ∧
       out = encodeResult ⟨e, some j⟩) ∨
     ((∀ j : Nat, ¬ poly f ∣ poly g ^ j - poly h) ∧
       ¬ poly f ∣ poly h ^ e - 1 ∧ out = encodeResult ⟨e, none⟩))

def MathCorrect (w out : Word p) : Prop :=
  (out = [dzero, dzero] ↔
    ¬ ∃ n f g h, MathValid n f g h ∧ w = f ++ g ++ h) ∧
  ∀ n f g h, MathValid n f g h → w = f ++ g ++ h → MathAnswer f g h out

/-- An exact group answer includes a checkable failure certificate. -/
def GroupCorrect {G : Type} [Group G] (g h : G) (r : DLPResult) : Prop :=
  r.period = orderOf g ∧ 0 < r.period ∧ g ^ r.period = 1 ∧
  (∀ u : Nat, 0 < u → g ^ u = 1 → r.period ≤ u) ∧
  match r.logarithm with
  | some j => j < r.period ∧ g ^ j = h ∧ ∀ u : Nat, g ^ u = h → j ≤ u
  | none => (∀ j : Nat, g ^ j ≠ h) ∧ h ^ r.period ≠ 1

/-- A quotient-field realization of one validated polynomial input. -/
structure FieldModel (p n : Nat) [NeZero p] (f g h : Word p) where
  F : Type
  [field : Field F]
  [finite : Fintype F]
  [characteristic : CharP F p]
  cardinality : Fintype.card F = p ^ n
  quotient : AdjoinRoot (poly f) ≃+* F
  gUnit : Fˣ
  hUnit : Fˣ
  g_rep : (gUnit : F) = quotient (AdjoinRoot.mk (poly f) (poly g))
  h_rep : (hUnit : F) = quotient (AdjoinRoot.mk (poly f) (poly h))
  g_period : ∀ e : Nat, poly f ∣ poly g ^ e - 1 ↔ gUnit ^ e = 1
  h_period : ∀ e : Nat, poly f ∣ poly h ^ e - 1 ↔ hUnit ^ e = 1
  power : ∀ j : Nat, poly f ∣ poly g ^ j - poly h ↔ gUnit ^ j = hUnit

attribute [instance] FieldModel.field FieldModel.finite FieldModel.characteristic

/-- The arithmetic content of the polynomial/tape bridge, with no machine premise. -/
def AlgebraicBridge (p : Nat) [NeZero p] : Prop :=
  (∀ (n : Nat) (f g h : Word p), FixedPrimeDLP.Valid n f g h ↔ MathValid n f g h) ∧
  (∀ (f g : Word p) (j : Nat) (h : Word p), FixedPrimeDLP.EqMod f g j h ↔ poly f ∣ poly g ^ j - poly h) ∧
  (∀ (n : Nat) (f g h : Word p), MathValid n f g h → Nonempty (FieldModel p n f g h))

theorem field_result_answer {n : Nat} {f g h : Word p}
    (I : FieldModel p n f g h) (r : DLPResult)
    (hr : GroupCorrect I.gUnit I.hUnit r) :
    MathAnswer f g h (encodeResult r) := by
  rcases hr with ⟨_, he, hpow, hmin, hlog⟩
  refine ⟨r.period, he, (I.g_period _).mpr hpow, ?_, ?_⟩
  · intro u hu hgu
    exact hmin u hu ((I.g_period _).mp hgu)
  · cases hval : r.logarithm with
    | some j =>
      simp only [hval] at hlog
      left
      exact ⟨j, hlog.1, (I.power _).mpr hlog.2.1,
        fun u hu => hlog.2.2 u ((I.power _).mp hu),
        by cases r; simp_all⟩
    | none =>
      simp only [hval] at hlog
      right
      exact ⟨fun j hj => hlog.1 j ((I.power _).mp hj),
        fun hh => hlog.2 ((I.h_period _).mp hh), by cases r; simp_all⟩

/-- The finite parser inspects the unique possible block lengths. -/
structure RawInput (p : Nat) where
  n : Nat
  f : Word p
  g : Word p
  h : Word p
  deriving DecidableEq

def RawInput.Valid (x : RawInput p) : Prop := FixedPrimeDLP.Valid x.n x.f x.g x.h

instance (x : RawInput p) : Decidable x.Valid := inferInstanceAs (Decidable
  (FixedPrimeDLP.Valid x.n x.f x.g x.h))

def RawInput.word (x : RawInput p) : Word p := x.f ++ x.g ++ x.h

def candidate (w : Word p) : RawInput p :=
  let n := (w.length - 1) / 3
  ⟨n, w.take (n + 1), (w.drop (n + 1)).take n, w.drop (2 * n + 1)⟩

def decode (w : Word p) : Option (RawInput p) :=
  let x := candidate w
  if x.Valid ∧ w = x.word then some x else none

theorem candidate_of_valid (x : RawInput p) (hv : x.Valid) : candidate x.word = x := by
  rcases x with ⟨n, f, g, h⟩
  rcases hv with ⟨hn, hf, _, _, hg, _, hh, _⟩
  dsimp only at hn hf hg hh
  have hlen : (((f ++ g ++ h).length - 1) / 3) = n := by
    simp only [List.length_append, hf, hg, hh]
    omega
  unfold candidate RawInput.word
  simp only [hlen]
  congr 1
  · rw [← hf, List.append_assoc, List.take_left]
  · rw [← hf, List.append_assoc, List.drop_left, ← hg, List.take_left]
  · have hfg : (f ++ g).length = 2 * n + 1 := by
      simp only [List.length_append, hf, hg]
      omega
    rw [← hfg, List.drop_left]

theorem decode_of_valid (x : RawInput p) (hv : x.Valid) : decode x.word = some x := by
  simp only [decode, candidate_of_valid x hv]
  simp [hv]

theorem decode_sound {w : Word p} {x : RawInput p} (h : decode w = some x) :
    x.Valid ∧ w = x.word := by
  unfold decode at h
  dsimp only at h
  split at h
  · rename_i hv
    cases h
    exact hv
  · contradiction

theorem decode_complete {w : Word p} (x : RawInput p) (hv : x.Valid) (hw : w = x.word) :
    decode w = some x := hw ▸ decode_of_valid x hv

theorem encodeResult_ne_rejection (r : DLPResult) :
    encodeResult (p := p) r ≠ [dzero, dzero] := by
  intro h
  have hlen := congrArg List.length h
  simp only [encodeResult, List.length_append, List.length_cons, List.length_nil] at hlen
  omega

theorem poly_done : poly (p := p) [done] = 1 := by
  simp [poly, FixedPrimeDLP.done, FixedPrimeDLP.digitOf]

theorem mathAnswer_iff_spec (B : AlgebraicBridge p) (f g h out : Word p) :
    MathAnswer f g h out ↔ FixedPrimeDLP.Answer f g h out := by
  unfold MathAnswer FixedPrimeDLP.Answer
  simp only [B.2.1, encodeResult, List.append_assoc, List.nil_append, poly_done]

theorem mathCorrect_iff_spec (B : AlgebraicBridge p) (w out : Word p) :
    MathCorrect w out ↔ FixedPrimeDLP.Correct w out := by
  unfold MathCorrect FixedPrimeDLP.Correct
  simp only [B.1, ← mathAnswer_iff_spec B]

/-- Mathlib TM0 uses head-relative tapes. Symbols 1 through p encode digits. -/
def tape {a : Nat} (w : Word p) : Tape (Fin (a + p + 1)) :=
  Tape.mk₁ (w.map fun c => FixedPrimeDLP.cellSymbol (a := a) (c.val + 1))

abbrev TM (p a s : Nat) := TM0.Machine (Fin (a + p + 1)) (Fin (s + 1))

def tmRun {a s : Nat} (M : TM p a s) (w : Word p) (j : Nat) :=
  (fun z : Option (TM0.Cfg (Fin (a + p + 1)) (Fin (s + 1))) =>
    z.bind (TM0.step M))^[j] (some ⟨0, tape w⟩)

/-- Realization specifies the exact denotation, without assuming its correctness. -/
def TMRealizes (p : Nat) [NeZero p] (solver : Word p → Word p) : Prop :=
  ∃ a s k : Nat, ∃ M : TM p a s, ∀ w : Word p,
    ∃ j ≤ (w.length + 2) ^ k, ∃ q : Fin (s + 1),
      tmRun M w j = some ⟨q, tape (solver w)⟩ ∧
      TM0.step M ⟨q, tape (solver w)⟩ = none

def table {a s : Nat} (M : TM p a s) : FixedPrimeDLP.Table p a s :=
  fun q c => (M q c).map fun (r, op) => (r, match op with
    | .move .left => .left
    | .move .right => .right
    | .write b => .write b)

def atHead {a s : Nat} (i : Int)
    (c : TM0.Cfg (Fin (a + p + 1)) (Fin (s + 1))) : FixedPrimeDLP.State (p := p) a s :=
  (c.q, i, fun j => c.Tape.nth (j - i))

omit [NeZero p] in
theorem atHead_tape {a s : Nat} (i : Int) (q : Fin (s + 1)) (w : Word p) :
    atHead (a := a) i ⟨q, tape w⟩ = (q, i, FixedPrimeDLP.cells w i) := by
  unfold atHead
  refine congrArg (fun t => (q, i, t)) ?_
  funext j
  unfold FixedPrimeDLP.cells
  cases j - i with
  | negSucc n =>
    change (ListBlank.mk ([] : List (Fin (a + p + 1)))).nth n = FixedPrimeDLP.cellSymbol 0
    rw [ListBlank.nth_mk, List.getI_eq_default _ (by simp)]
    rfl
  | ofNat n =>
    change (tape (a := a) w).nth (n : Int) =
      match w[n]? with
      | none => FixedPrimeDLP.cellSymbol 0
      | some c => FixedPrimeDLP.cellSymbol (c.val + 1)
    rw [tape, Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat, ListBlank.nth_mk,
      ← List.getD_default_eq_getI, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[n]? <;> rfl

omit [NeZero p] in
theorem step_transport {a s : Nat} (M : TM p a s)
    (c : TM0.Cfg (Fin (a + p + 1)) (Fin (s + 1))) (i : Int) :
    ∃ i', FixedPrimeDLP.step (table M) (atHead i c) =
      (TM0.step M c).map (atHead i') := by
  obtain ⟨q, T⟩ := c
  simp only [atHead, FixedPrimeDLP.step, table, sub_self, Tape.nth_zero, TM0.step]
  rcases M q T.head with _ | ⟨r, (d | b)⟩
  · exact ⟨i, rfl⟩
  · cases d with
    | left =>
      refine ⟨i - 1, congrArg (fun t => some (r, i - 1, t)) ?_⟩
      funext j
      rw [Tape.move_left_nth, show j - (i - 1) - 1 = j - i by omega]
    | right =>
      refine ⟨i + 1, congrArg (fun t => some (r, i + 1, t)) ?_⟩
      funext j
      rw [Tape.move_right_nth, show j - (i + 1) + 1 = j - i by omega]
  · refine ⟨i, congrArg (fun t => some (r, i, t)) ?_⟩
    funext j
    simp only [Tape.write_nth, sub_eq_zero]
    rfl

omit [NeZero p] in
theorem run_transport {a s : Nat} (M : TM p a s) (w : Word p) (n : Nat) :
    ∃ i, FixedPrimeDLP.run (table M) w n = (tmRun M w n).map (atHead i) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [FixedPrimeDLP.run, tmRun, Function.iterate_zero_apply,
      Option.map_some, atHead_tape]
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih
    rw [FixedPrimeDLP.run, hi]
    unfold tmRun
    rw [Function.iterate_succ_apply']
    cases (fun z : Option (TM0.Cfg (Fin (a + p + 1)) (Fin (s + 1))) =>
        z.bind (TM0.step M))^[n] (some ⟨0, tape w⟩) with
    | none => exact ⟨i, rfl⟩
    | some c => exact step_transport M c i

theorem realize_to_machine (solver : Word p → Word p)
    (hm : TMRealizes p solver) (hc : ∀ w, FixedPrimeDLP.Correct w (solver w)) :
    FixedPrimeDLP.MachinePolynomialTime p := by
  obtain ⟨a, s, k, M, hM⟩ := hm
  refine ⟨a, s, k, table M, fun w => ?_⟩
  obtain ⟨j, hj, q, hr, hh⟩ := hM w
  obtain ⟨i, hi⟩ := run_transport M w j
  rw [hr, Option.map_some, atHead_tape] at hi
  obtain ⟨_, hs⟩ := step_transport M ⟨q, tape (solver w)⟩ i
  rw [hh, Option.map_none, atHead_tape] at hs
  exact ⟨j, hj, q, i, solver w, hi, hs, hc w⟩

end FixedDLP
