import Solutions.M08_Interface
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.SemanticsMachine
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.SemanticsBits
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.TapeSimulate
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Arithmetic

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP

theorem sol_m08a_correct_unique (p : Nat) [NeZero p]
    (B : AlgebraicBridge p) (w out₁ out₂ : Word p)
    (h₁ : FixedPrimeDLP.Correct w out₁) (h₂ : FixedPrimeDLP.Correct w out₂) :
    out₁ = out₂ := by
  have a := (mathCorrect_iff_spec B w out₁).mpr h₁
  have b := (mathCorrect_iff_spec B w out₂).mpr h₂
  by_cases h : ∃ n f g h, MathValid n f g h ∧ w = f ++ g ++ h
  · obtain ⟨n, f, g, t, hv, hw⟩ := h
    obtain ⟨e, he, hd, hm, ha⟩ := a.2 n f g t hv hw
    obtain ⟨e', he', hd', hm', hb⟩ := b.2 n f g t hv hw
    obtain rfl := le_antisymm (hm e' he' hd') (hm' e he hd)
    rcases ha with ⟨j, _, hj, hjm, rfl⟩ | ⟨hn, _, rfl⟩ <;>
      rcases hb with ⟨i, _, hi, him, rfl⟩ | ⟨hn', _, rfl⟩
    · rw [le_antisymm (hjm i hi) (him j hj)]
    · exact (hn' j hj).elim
    · exact (hn i hi).elim
    · rfl
  · exact (a.1.mpr h).trans (b.1.mpr h).symm


namespace M08a
open Turing BinaryPT.SingleTape
open BinaryPT (Tree encode)
open BinaryPT.StackVM (Machine PolyBound)
noncomputable section

variable {p : Nat}

/-- Drop the common initial zero. The list terminator is a code in its own right. -/
def code : Option (Digit p) → List Bool
  | none => [false]
  | some c => true :: (Tree.num c.val).bits

def token (c : Digit p) : List Bool := false :: code (some c)

theorem word_bits (w : Word p) :
    (encode w).bits = w.flatMap token ++ [false, false] := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [BinaryPT.encode_cons, BinaryPT.encode_fin, Tree.bits, ih]
    simp only [List.flatMap_cons, token, code, List.cons_append, List.append_assoc]

theorem code_unique {c d : Option (Digit p)} {s t : List Bool}
    (h : code c ++ s = code d ++ t) : c = d ∧ s = t := by
  cases c <;> cases d <;> simp only [code, List.cons_append, List.nil_append,
    List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and] at h
  · exact ⟨rfl, h⟩
  · obtain ⟨he, ht⟩ := Tree.bits_unique h
    exact ⟨congrArg some (Fin.ext (Tree.num.inj he)), ht⟩

theorem token_length (c : Digit p) : (token c).length = 2 * (c.val.size + 2) := by
  simp only [token, code, List.length_cons, Tree.bits_length, Tree.width]
  omega

theorem token_bound (c : Digit p) : (token c).length ≤ 2 * (p + 2) := by
  have hs : c.val.size ≤ p := Nat.size_le.mpr (c.isLt.trans (Nat.lt_two_pow_self))
  rw [token_length]
  omega

theorem word_bound (w : Word p) :
    (encode w).bits.length ≤ 2 * (p + 2) * w.length + 2 ∧
    w.length ≤ (encode w).bits.length := by
  rw [word_bits]
  induction w with
  | nil => simp
  | cons c w ih =>
    have hu := token_bound c
    have hl := token_length c
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      Nat.mul_succ] at ih ⊢
    omega

/-- A finite buffer suffices both for emitting a suffix and for recognizing a prefix. -/
def Buffer (p : Nat) := {l : List Bool // l.length ≤ 2 * (p + 2)}

instance : Fintype (Buffer p) := by
  let f : Buffer p → Fin (2 * (p + 2)) → Option Bool := fun l i => l.val[i.val]?
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 2 * (p + 2)
    · exact congrFun h ⟨i, hi⟩
    · rw [List.getElem?_eq_none (x.property.trans (le_of_not_gt hi)),
        List.getElem?_eq_none (y.property.trans (le_of_not_gt hi))]
  exact Fintype.ofInjective f hf

def buf (l : List Bool) : Buffer p :=
  ⟨l.take (2 * (p + 2)), by simp⟩

theorem buf_val {l : List Bool} (h : l.length ≤ 2 * (p + 2)) :
    (buf (p := p) l).val = l := List.take_of_length_le h

def lookup (p : Nat) (l : List Bool) : Option (Option (Digit p)) := by
  classical
  exact if h : ∃ c : Option (Digit p), code c = l then some h.choose else none

theorem lookup_final (c : Option (Digit p)) : lookup p (code c) = some c := by
  have h : ∃ d : Option (Digit p), code d = code c := ⟨c, rfl⟩
  rw [lookup, dite_eq_left h]
  exact congrArg some (code_unique (congrArg (· ++ []) h.choose_spec)).1

theorem lookup_more {l : List Bool} {b : Bool} {bs : List Bool} {c : Option (Digit p)}
    (he : l ++ b :: bs = code c) : lookup p l = none := by
  unfold lookup
  apply dite_eq_right
  rintro ⟨d, rfl⟩
  have h := code_unique (he.trans (List.append_nil _).symm)
  cases h.2


theorem code_bound (c : Option (Digit p)) : (code c).length ≤ 2 * (p + 2) := by
  cases c with
  | none => simp [code]; omega
  | some c => exact (Nat.le_succ _).trans (token_bound c)

/-! The tape alphabet shares its blank with the simulated machine. -/

inductive Cell (p : Nat)
  | col (x : Column)
  | digit (c : Digit p)
  deriving Fintype

open Cell

instance : Inhabited (Cell p) := ⟨col default⟩

def bit (b : Bool) : Cell p := col (embed b)

def includeCol : PointedMap Column (Cell p) := ⟨col, rfl⟩

inductive Pre (p : Nat)
  | start
  | push (x : Cell p) (u : Buffer p)
  | carry (c : Digit p) (u : Buffer p)
  | back (u : Buffer p)
  | nextZero | lastZero | turn | rewind
  deriving Fintype

def emitBits : List Bool → Pre p
  | [] => .start
  | b :: bs => .push (bit b) (buf bs)

inductive Post (p : Nat)
  | start
  | dispatch (u : Buffer p)
  | parse (u : Buffer p)
  | fetch (u : Buffer p)
  | fill (b : Bool) (u : Buffer p)
  | next (u : Buffer p)
  | skip (u : Buffer p)
  | erase (u : Buffer p)
  | turn (u : Buffer p)
  | back (u : Buffer p)
  | advance | rewind | halt
  deriving Fintype

inductive State (p : Nat) (Q : Type)
  | pre (q : Pre p)
  | core (q : Q)
  | post (q : Post p)
  deriving Fintype

open State

variable {Q : Type} [Inhabited Q]

instance : Inhabited (State p Q) := ⟨pre .start⟩

instance [Finite Q] : Finite (State p Q) := by
  let _ := Fintype.ofFinite Q
  exact Fintype.finite (inferInstance : Fintype (State p Q))

/-- The first zero replaces a digit. Each subsequent bit pushes the remaining
digits one position to the right, then the head returns to the new bit. -/
def prepare : Pre p → Cell p → Option (State p Q × TM0.Stmt (Cell p))
  | .start, .digit c => some (pre (.back (buf (code (some c)))), .write (bit false))
  | .start, .col _ => some (pre .nextZero, .write (bit false))
  | .push x u, .digit c => some (pre (.carry c u), .write x)
  | .push x u, .col _ => some (pre (.back u), .write x)
  | .carry c u, _ => some (pre (.push (digit c) u), .move .right)
  | .back u, .digit _ => some (pre (.back u), .move .left)
  | .back u, .col _ => some (pre (emitBits u.val), .move .right)
  | .nextZero, _ => some (pre .lastZero, .move .right)
  | .lastZero, _ => some (pre .turn, .write (bit false))
  | .turn, _ => some (pre .rewind, .move .left)
  | .rewind, .col x =>
    if x.main.isSome then some (pre .rewind, .move .left)
    else some (core default, .move .right)
  | .rewind, .digit _ => none

/-- The erased first zero marks the output position. Each fetch sweep copies
the remaining bits one cell to the left and returns to this blank marker. -/
def finish : Post p → Cell p → Option (State p Q × TM0.Stmt (Cell p))
  | .start, _ => some (post (.dispatch (buf [])), .write default)
  | .dispatch u, _ =>
    match lookup p u.val with
    | none => some (post (.parse u), .move .right)
    | some (some c) => some (post .advance, .write (digit c))
    | some none => some (post .rewind, .move .left)
  | .parse u, .col x =>
    some (post (.fetch (buf (u.val ++ [x.main.getD false]))), .move .right)
  | .fetch u, .col x =>
    match x.main with
    | some b => some (post (.fill b u), .move .left)
    | none => some (post (.erase u), .move .left)
  | .fill b u, _ => some (post (.next u), .write (bit b))
  | .next u, _ => some (post (.skip u), .move .right)
  | .skip u, _ => some (post (.fetch u), .move .right)
  | .erase u, _ => some (post (.turn u), .write default)
  | .turn u, _ => some (post (.back u), .move .left)
  | .back u, .col x =>
    if x.main.isSome then some (post (.back u), .move .left)
    else some (post (.dispatch u), .write default)
  | .advance, _ => some (post .start, .move .right)
  | .rewind, .digit _ => some (post .rewind, .move .left)
  | .rewind, .col _ => some (post .halt, .move .right)
  | _, _ => none

variable (K : TM0.Machine Column Q)

/-- Execute the core verbatim until its halt, then hand its tape to the decoder. -/
def compiler : TM0.Machine (Cell p) (State p Q)
  | .pre q, x => prepare q x
  | .post q, x => finish q x
  | .core q, .col x =>
    match K q x with
    | some (q', op) => some (core q', op.map includeCol)
    | none => some (post .start, .write (col x))
  | .core _, .digit _ => none

abbrev Config (p : Nat) (Q : Type) [Inhabited Q] := TM0.Cfg (Cell p) (State p Q)

def Run (n : Nat) (c d : Config p Q) : Prop :=
  (fun z : Option (Config p Q) => z.bind (TM0.step (compiler K)))^[n] (some c) = some d

namespace Run

variable {K} {c d e : Config p Q} {i j : Nat}

theorem single (h : TM0.step (compiler K) c = some d) : Run K 1 c d := h

theorem trans (h : Run K i c d) (h' : Run K j d e) : Run K (i+j) c e := by
  unfold Run at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

end Run

theorem leftCell (x : Cell p) (L R : List (Cell p)) :
    (Tape.mk₂ (x :: L) R).move .left = Tape.mk₂ L (x :: R) :=
  Tape.move_left_mk' _ _

theorem lastBlank (L : List (Cell p)) : Tape.mk₂ L [default] = Tape.mk₂ L [] := by
  have he : ListBlank.mk [(default : Cell p)] = ListBlank.mk [] :=
    ListBlank.cons_head_tail default
  rw [Tape.mk₂, he]
  rfl

/-- Inserting one symbol. Each displaced digit costs a write and two moves. -/
theorem push_run (u : Buffer p) (x : Cell p) (L : List (Cell p)) (w : Word p) :
    Run K (3 * w.length + 1)
      ⟨pre (.push x u), Tape.mk₂ L (w.map digit)⟩
      ⟨pre (.back u), Tape.mk₂ L (x :: w.map digit)⟩ := by
  induction w generalizing x L with
  | nil => exact Run.single rfl
  | cons c w ih =>
    have h : Run K 2
        ⟨pre (.push x u), Tape.mk₂ L (digit c :: w.map digit)⟩
        ⟨pre (.push (digit c) u), Tape.mk₂ (x :: L) (w.map digit)⟩ := by
      rfl
    have ret : Run K 1
        ⟨pre (.back u), Tape.mk₂ (x :: L) (digit c :: w.map digit)⟩
        ⟨pre (.back u), Tape.mk₂ L (x :: digit c :: w.map digit)⟩ := by
      apply Run.single
      change some (TM0.Cfg.mk _ ((Tape.mk₂ (x :: L) (digit c :: w.map digit)).move .left)) = _
      rw [leftCell]
    rw [List.length_cons, List.map_cons, show 3 * (w.length + 1) + 1 =
      2 + (3 * w.length + 1) + 1 by omega]
    exact (h.trans (ih (digit c) (x :: L))).trans ret

theorem emit_run (bs : List Bool) (hb : bs.length ≤ 2 * (p + 2))
    (L : List (Cell p)) (w : Word p) :
    Run K (bs.length * (3 * w.length + 2))
      ⟨pre (emitBits bs), Tape.mk₂ L (w.map digit)⟩
      ⟨pre .start, Tape.mk₂ ((bs.map bit).reverse ++ L) (w.map digit)⟩ := by
  induction bs generalizing L with
  | nil => rw [List.length_nil, Nat.zero_mul]; rfl
  | cons b bs ih =>
    have ht : bs.length ≤ 2 * (p + 2) := by simp only [List.length_cons] at hb; omega
    have step : Run K 1
        ⟨pre (.back (buf bs)), Tape.mk₂ L (bit b :: w.map digit)⟩
        ⟨pre (emitBits bs), Tape.mk₂ (bit b :: L) (w.map digit)⟩ := by
      apply Run.single
      change some (TM0.Cfg.mk (pre (emitBits (buf (p := p) bs).val)) _) = _
      rw [buf_val ht]
      rfl
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    exact ((push_run K (buf bs) (bit b) L w).trans step).trans (ih ht _)

/-- Both stages return across their output and bounce off the first blank. -/
theorem rewind_run (q r : State p Q) (xs ys : List (Cell p))
    (hxs : ∀ x ∈ xs, compiler K q x = some (q, .move .left))
    (he : compiler K q default = some (r, .move .right)) :
    Run K (xs.length + 1) ⟨q, (Tape.mk₂ xs ys).move .left⟩
      ⟨r, Tape.mk₁ (xs.reverse ++ ys)⟩ := by
  induction xs generalizing ys with
  | nil =>
    apply Run.single
    rw [TM0.step]
    change (compiler K q default).map _ = _
    rw [he, Option.map_some]
    simp only [Tape.move_left_right, List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have step : Run K 1 ⟨q, (Tape.mk₂ (x :: xs) ys).move .left⟩
        ⟨q, (Tape.mk₂ xs (x :: ys)).move .left⟩ := by
      apply Run.single
      rw [leftCell, TM0.step]
      change (compiler K q x).map _ = _
      rw [hxs x List.mem_cons_self]
      rfl
    have rest := ih (x :: ys) (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    simpa only [List.length_cons, Nat.one_add, List.reverse_cons, List.append_assoc,
      List.singleton_append] using step.trans rest

theorem bits_cons (c : Digit p) (w : Word p) :
    (encode (c :: w)).bits = token c ++ (encode w).bits := by
  rw [word_bits, word_bits, List.flatMap_cons, List.append_assoc]

/-- At each frontier the left side contains the encoded prefix, nearest bit first. -/
theorem prepare_run (N : Nat) (w : Word p) (hw : w.length ≤ N) (L : List Bool) :
    ∃ j ≤ (encode w).bits.length * (3 * N + 3) + L.length,
      Run K j ⟨pre .start, Tape.mk₂ (L.map bit) (w.map digit)⟩
        ⟨core default, Tape.mk₁ ((L.reverse ++ (encode w).bits).map bit)⟩ := by
  induction w generalizing L with
  | nil =>
    have step : Run K 4
        ⟨pre .start, Tape.mk₂ (L.map (bit (p := p))) []⟩
        ⟨pre .rewind, (Tape.mk₂ (bit false :: L.map bit) [bit false]).move .left⟩ := by
      rfl
    have rest := rewind_run K (pre .rewind) (core default)
      (bit (p := p) false :: L.map bit) [bit false] (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
        rfl) rfl
    refine ⟨4 + ((bit (p := p) false :: L.map bit).length + 1), ?_, ?_⟩
    · rw [word_bits]
      simp only [List.length_cons, List.length_map, List.flatMap_nil, List.nil_append,
        List.length_nil, Nat.mul_add]
      omega
    · rw [word_bits, List.flatMap_nil, List.nil_append]
      simpa only [List.map_nil, List.map_cons, List.reverse_cons, List.append_assoc, List.map_reverse,
        List.map_append, List.singleton_append] using step.trans rest
  | cons c w ih =>
    have h : Run K 2
        ⟨pre .start, Tape.mk₂ (L.map bit) (digit c :: w.map digit)⟩
        ⟨pre (emitBits (code (some c))), Tape.mk₂ (bit false :: L.map bit) (w.map digit)⟩ := by
      have eh : (buf (p := p) (code (some c))).val = code (some c) :=
        buf_val (code_bound _)
      have h' : Run K 2
          ⟨pre .start, Tape.mk₂ (L.map bit) (digit c :: w.map digit)⟩
          ⟨pre (emitBits (buf (p := p) (code (some c))).val),
            Tape.mk₂ (bit false :: L.map bit) (w.map digit)⟩ := by rfl
      rwa [eh] at h'
    have step := h.trans (emit_run K _ (code_bound (some c)) _ w)
    obtain ⟨j, hj, rest⟩ := ih (by simp only [List.length_cons] at hw; omega)
      ((token c).reverse ++ L)
    rw [bits_cons, List.map_cons]
    refine ⟨2 + (code (some c)).length * (3 * w.length + 2) + j, ?_, ?_⟩
    · simp only [List.length_append, List.length_reverse, List.length_cons, token] at hw hj ⊢
      have hm := Nat.mul_le_mul_left (code (some c)).length
        (show 3 * w.length + 2 ≤ 3 * N + 2 by omega)
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at hm hj ⊢
      omega
    · simp only [List.reverse_append, List.reverse_reverse, List.append_assoc] at rest
      simp only [token, List.map_append, List.map_reverse, List.reverse_cons,
        List.append_assoc, List.singleton_append] at rest ⊢
      exact step.trans rest


/-- The head starts just beyond the bit being deleted. On return it is
immediately to the left of the shortened suffix. -/
theorem fetch_run (u : Buffer p) (L : List (Cell p)) (x : Cell p) (bs : List Bool) :
    Run K (5 * bs.length + 3)
      ⟨post (.fetch u), Tape.mk₂ (x :: L) (bs.map bit)⟩
      ⟨post (.back u), (Tape.mk₂ L (bs.map bit)).move .left⟩ := by
  induction bs generalizing x L with
  | nil =>
    have h : Run K 1 ⟨post (.fetch u), Tape.mk₂ (x :: L) []⟩
        ⟨post (.erase u), Tape.mk₂ L [x]⟩ := by
      apply Run.single
      change some (TM0.Cfg.mk _ ((Tape.mk₂ (x :: L) []).move .left)) = _
      rw [leftCell]
    have rest : Run K 2 ⟨post (.erase u), Tape.mk₂ L [x]⟩
        ⟨post (.back u), (Tape.mk₂ L [default]).move .left⟩ := by rfl
    rw [lastBlank] at rest
    exact h.trans rest
  | cons b bs ih =>
    have h : Run K 1 ⟨post (.fetch u), Tape.mk₂ (x :: L) (bit b :: bs.map bit)⟩
        ⟨post (.fill b u), Tape.mk₂ L (x :: bit b :: bs.map bit)⟩ := by
      apply Run.single
      change some (TM0.Cfg.mk _ ((Tape.mk₂ (x :: L) (bit b :: bs.map bit)).move .left)) = _
      rw [leftCell]
    have fill : Run K 3 ⟨post (.fill b u), Tape.mk₂ L (x :: bit b :: bs.map bit)⟩
        ⟨post (.fetch u), Tape.mk₂ (bit b :: bit b :: L) (bs.map bit)⟩ := by rfl
    have mid := ih (bit b :: L) (bit b)
    rw [leftCell] at mid
    have ret : Run K 1 ⟨post (.back u), Tape.mk₂ L (bit b :: bs.map bit)⟩
        ⟨post (.back u), (Tape.mk₂ L (bit b :: bs.map bit)).move .left⟩ := by rfl
    have rest := mid.trans ret
    rw [List.length_cons, List.map_cons, show 5 * (bs.length + 1) + 3 =
      1 + 3 + (5 * bs.length + 3 + 1) by omega]
    exact (h.trans fill).trans rest


/-- A proper prefix cannot be accepted. Each pass consumes exactly one bit
and copies only the unread suffix, whose length is bounded by N. -/
theorem parse_run (N : Nat) (c : Option (Digit p)) (L : List (Cell p))
    (acc bs R : List Bool) (he : acc ++ bs = code c) (hn : (bs ++ R).length ≤ N) :
    ∃ j ≤ bs.length * (5 * N + 6),
      Run K j
        ⟨post (.dispatch (buf acc)), Tape.mk₂ L (default :: (bs ++ R).map bit)⟩
        ⟨post (.dispatch (buf (code c))), Tape.mk₂ L (default :: R.map bit)⟩ := by
  induction bs generalizing acc with
  | nil =>
    rw [List.append_nil] at he
    subst acc
    exact ⟨0, Nat.zero_le _, rfl⟩
  | cons b bs ih =>
    have hb : acc.length ≤ 2 * (p + 2) := by
      have h := code_bound c
      rw [← he, List.length_append] at h
      omega
    have test : Run K 1
        ⟨post (.dispatch (buf acc)), Tape.mk₂ L (default :: bit b :: (bs ++ R).map bit)⟩
        ⟨post (.parse (buf acc)), Tape.mk₂ (default :: L) (bit b :: (bs ++ R).map bit)⟩ := by
      apply Run.single
      rw [TM0.step]
      change (finish (.dispatch (buf (p := p) acc)) default).map _ = _
      rw [finish, buf_val hb, lookup_more he]
      rfl
    have read : Run K 1
        ⟨post (.parse (buf acc)), Tape.mk₂ (default :: L) (bit b :: (bs ++ R).map bit)⟩
        ⟨post (.fetch (buf (acc ++ [b]))), Tape.mk₂ (bit b :: default :: L) ((bs ++ R).map bit)⟩ := by
      apply Run.single
      rw [TM0.step]
      change (finish (.parse (buf (p := p) acc)) (col (embed b))).map _ = _
      rw [finish, buf_val hb]
      rfl
    have fetch := fetch_run K (buf (acc ++ [b])) (default :: L) (bit b) (bs ++ R)
    rw [leftCell] at fetch
    have back : Run K 1
        ⟨post (.back (buf (acc ++ [b]))), Tape.mk₂ L (default :: (bs ++ R).map bit)⟩
        ⟨post (.dispatch (buf (acc ++ [b]))), Tape.mk₂ L (default :: (bs ++ R).map bit)⟩ := by rfl
    rw [List.cons_append, List.length_cons] at hn
    obtain ⟨j, hj, rest⟩ := ih (acc ++ [b]) (by rw [List.append_assoc]; exact he) (by omega)
    refine ⟨_, ?_, (((test.trans read).trans fetch).trans back).trans rest⟩
    rw [List.length_cons, Nat.succ_mul bs.length]
    omega

theorem read_run (N : Nat) (c : Option (Digit p)) (L : List (Cell p)) (R : List Bool)
    (hn : (code c ++ R).length ≤ N) :
    ∃ j ≤ 1 + (code c).length * (5 * N + 6),
      Run K j ⟨post .start, Tape.mk₂ L (bit false :: (code c ++ R).map bit)⟩
        ⟨post (.dispatch (buf (code c))), Tape.mk₂ L (default :: R.map bit)⟩ := by
  have first : Run K 1
      ⟨post .start, Tape.mk₂ L (bit false :: (code c ++ R).map bit)⟩
      ⟨post (.dispatch (buf [])), Tape.mk₂ L (default :: (code c ++ R).map bit)⟩ := by rfl
  obtain ⟨j, hj, h⟩ := parse_run K N c L [] (code c) R rfl hn
  exact ⟨1 + j, Nat.add_le_add_left hj _, first.trans h⟩

/-- The decoder removes the terminator, restores the origin even for the
empty word, and leaves no work symbols on either side. -/
theorem finish_run (N : Nat) (w : Word p) (hw : (encode w).bits.length ≤ N) (L : Word p) :
    ∃ j ≤ (encode w).bits.length * (5 * N + 6) + L.length,
      Run K j ⟨post .start, Tape.mk₂ (L.map digit) ((encode w).bits.map bit)⟩
        ⟨post .halt, Tape.mk₁ ((L.reverse ++ w).map digit)⟩ := by
  induction w generalizing L with
  | nil =>
    let e : Option (Digit p) := none
    change [false, false].length ≤ N at hw
    obtain ⟨j, hj, h⟩ := read_run K N e (L.map digit) [] (by
      change 1 ≤ N
      simp only [List.length_cons, List.length_nil] at hw
      omega)
    have turn : Run K 1
        ⟨post (.dispatch (buf (code e))), Tape.mk₂ (L.map digit) [default]⟩
        ⟨post .rewind, (Tape.mk₂ (L.map digit) []).move .left⟩ := by
      rw [lastBlank]
      apply Run.single
      rw [TM0.step]
      change (finish (.dispatch (buf (p := p) (code e))) default).map _ = _
      rw [finish, buf_val (code_bound e), lookup_final]
      rfl
    have rest := rewind_run K (post .rewind) (post .halt) (L.map digit) [] (by
      intro x hx
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      rfl) rfl
    refine ⟨j + 1 + ((L.map digit).length + 1), ?_, ?_⟩
    · change j ≤ 1 + 1 * (5 * N + 6) at hj
      rw [word_bits]
      simp only [List.length_map, List.flatMap_nil, List.nil_append, List.length_cons,
        List.length_nil, Nat.one_mul] at hj ⊢
      omega
    · rw [List.append_nil, List.map_reverse]
      rw [List.append_nil] at rest
      exact (h.trans turn).trans rest
  | cons c w ih =>
    rw [bits_cons] at hw ⊢
    have hn : (code (some c) ++ (encode w).bits).length ≤ N := by
      simp only [token, List.cons_append, List.length_cons] at hw
      omega
    obtain ⟨j, hj, h⟩ := read_run K N (some c) (L.map digit) _ hn
    have write : Run K 1
        ⟨post (.dispatch (buf (code (some c)))),
          Tape.mk₂ (L.map digit) (default :: (encode w).bits.map bit)⟩
        ⟨post .advance, Tape.mk₂ (L.map digit) (digit c :: (encode w).bits.map bit)⟩ := by
      apply Run.single
      rw [TM0.step]
      change (finish (.dispatch (buf (p := p) (code (some c)))) default).map _ = _
      rw [finish, buf_val (code_bound (some c)), lookup_final]
      rfl
    have move : Run K 1
        ⟨post .advance, Tape.mk₂ (L.map digit) (digit c :: (encode w).bits.map bit)⟩
        ⟨post .start, Tape.mk₂ (digit c :: L.map digit) ((encode w).bits.map bit)⟩ := by rfl
    obtain ⟨i, hi, rest⟩ := ih (by rw [List.length_append] at hw; omega) (c :: L)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at rest
    refine ⟨j + 1 + 1 + i, ?_, ((h.trans write).trans move).trans rest⟩
    rw [List.length_cons] at hi
    rw [List.length_append, token, List.length_cons, Nat.add_mul, Nat.succ_mul]
    omega



def liftCfg (p : Nat) (c : TM0.Cfg Column Q) : Config p Q :=
  ⟨core c.q, c.Tape.map includeCol⟩

theorem lift_step {c d : TM0.Cfg Column Q} (h : TM0.step K c = some d) :
    TM0.step (compiler K) (liftCfg p c) = some (liftCfg p d) := by
  obtain ⟨q, T⟩ := c
  rw [TM0.step] at h
  rw [TM0.step]
  change (compiler K (core q) (col T.head)).map _ = _
  rw [compiler]
  cases he : K q T.head with
  | none => rw [he] at h; contradiction
  | some a =>
    obtain ⟨r, op⟩ := a
    rw [he, Option.map_some] at h
    cases op <;> cases h <;> simp only [Option.map_some, TM0.Stmt.map, liftCfg,
      Tape.map_move, Tape.map_write]

theorem lift_run {i : Nat} {c d : TM0.Cfg Column Q}
    (h : (fun z : Option (TM0.Cfg Column Q) => z.bind (TM0.step K))^[i] (some c) = some d) :
    Run K i (liftCfg p c) (liftCfg p d) := by
  induction i generalizing c with
  | zero =>
    obtain rfl := Option.some.inj h
    rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    cases he : TM0.step K c with
    | none =>
      rw [he, Function.iterate_fixed (by rfl) i] at h
      contradiction
    | some a =>
      rw [he] at h
      rw [Nat.add_comm]
      exact (Run.single (lift_step K he)).trans (ih h)

theorem lift_halt {q : Q} {T : Tape Column} (h : TM0.step K ⟨q, T⟩ = none) :
    Run K 1 (liftCfg p ⟨q, T⟩) ⟨post .start, T.map includeCol⟩ := by
  have he : K q T.head = none := by
    rw [TM0.step, Option.map_eq_none_iff] at h
    exact h
  apply Run.single
  rw [TM0.step]
  change (compiler K (core q) (col T.head)).map _ = _
  rw [compiler, he, Option.map_some]
  change some (TM0.Cfg.mk _ (Tape.write (T.map (includeCol (p := p))).head (T.map includeCol))) = _
  rw [Tape.write_self]

theorem simulation {m : Machine} {i : Nat} {x y : List Bool}
    (h : m.Runs (BinaryPT.StackVM.io x []) (BinaryPT.StackVM.io y []) i) :
    ∃ j ≤ 3 * i * (x.length + i + 3) + 1,
      Run (machine m) j
        ⟨core default, Tape.mk₁ (x.map (bit (p := p)))⟩
        ⟨post .start, Tape.mk₁ (y.map bit)⟩ := by
  obtain ⟨j, hj, hr, hh⟩ := simulate_tight h
  have run := (lift_run (p := p) (machine m) hr).trans (lift_halt (machine m) hh)
  simp only [liftCfg, TM0.init, Tape.map_mk₁, List.map_map] at run
  exact ⟨j + 1, Nat.succ_le_succ hj, run⟩

/-- Every stack transition increases the largest occupied width by at most two. -/
theorem output_width {m : Machine} {c : m.State} {s : BinaryPT.StackVM.Store} {n : Nat}
    (h : m.Executes c s n) : width s ≤ width c.2 + 2 * n := by
  induction h with
  | done => exact Nat.le_add_right _ _
  | @next q t s n _ ih =>
    have hw : width (m.step (some q, t)).2 ≤ width t + 2 :=
      width_perform t (m.trans q (BinaryPT.StackVM.observe t)).2
    change width s ≤ width t + 2 * (n + 1)
    omega

open BinaryPT.StackVM (io)

theorem output_length {m : Machine} {x y : List Bool} {n : Nat}
    (h : m.Runs (io x []) (io y []) n) : y.length ≤ x.length + 2 * n := by
  have ho := output_width h
  change width (io y []) ≤ width (io x []) + 2 * n at ho
  rwa [width_io, width_io] at ho


/-- Combine the three clocks using only the original word length. -/
theorem compiled_time (m : Machine) (d : Nat) (solver : Word p → Word p)
    (hm : ∀ w : Word p, m.Runs (io (encode w).bits []) (io (encode (solver w)).bits [])
      (((encode w).width + 2) ^ d)) :
    ∃ k : Nat, ∀ w : Word p, ∃ j ≤ (w.length + 2) ^ k,
      Run (machine m) j ⟨pre .start, Tape.mk₁ (w.map digit)⟩
        ⟨post .halt, Tape.mk₁ ((solver w).map digit)⟩ := by
  let X := fun n : Nat => 2 * (p + 2) * n + 2
  let S := fun n => (X n + 2) ^ d
  let Y := fun n => X n + 2 * S n
  have px : PolyBound X := ((PolyBound.const _).mul .id).add (.const 2)
  have ps : PolyBound S := (px.add (.const 2)).pow d
  have py : PolyBound Y := px.add ((PolyBound.const 2).mul ps)
  have pa := px.mul (((PolyBound.const 3).mul .id).add (.const 3))
  have pb := (((PolyBound.const 3).mul ps).mul ((px.add ps).add (.const 3))).add (.const 1)
  have pc := py.mul (((PolyBound.const 5).mul py).add (.const 6))
  obtain ⟨k, hk⟩ := (pa.add pb).add pc
  refine ⟨k, fun w => ?_⟩
  have hx : (encode w).bits.length ≤ X w.length := (word_bound w).1
  have hs : (encode w).width ≤ X w.length := by
    rw [Tree.bits_length] at hx
    omega
  have run := (hm w).mono (show ((encode w).width + 2) ^ d ≤ S w.length from
    Nat.pow_le_pow_left (Nat.add_le_add_right hs 2) d)
  have hy : (encode (solver w)).bits.length ≤ Y w.length :=
    (output_length run).trans (Nat.add_le_add_right hx _)
  obtain ⟨a, ha, ra⟩ := prepare_run (machine m) w.length w le_rfl []
  obtain ⟨b, hb, rb⟩ := simulation (p := p) run
  obtain ⟨c, hc, rc⟩ := finish_run (machine m) (Y w.length) (solver w) hy []
  refine ⟨a + b + c, ?_, (ra.trans rb).trans rc⟩
  apply le_trans _ (hk w.length)
  exact Nat.add_le_add (Nat.add_le_add (ha.trans (Nat.mul_le_mul_right _ hx))
    (hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_right hx _) _)) _)))
    (hc.trans (Nat.mul_le_mul_right _ hy))


/-! Number the states and symbols, retaining the specified external alphabet. -/

theorem state_codes [Finite Q] :
    ∃ (s : Nat) (g : Q → Fin (s + 1)) (r : Fin (s + 1) → Q),
      g default = 0 ∧ ∀ q, r (g q) = q := by
  classical
  obtain ⟨s, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp (inferInstance : Finite Q)
  let g : Q → Fin (s + 1) := fun q => if q = default then 0 else (e q).succ
  have hg : Function.Injective g := by
    intro x y h
    unfold g at h
    split_ifs at h with hx hy hy
    · exact hx.trans hy.symm
    · exact (Fin.succ_ne_zero _ h.symm).elim
    · exact (Fin.succ_ne_zero _ h).elim
    · exact e.injective (Fin.succ_injective _ h)
  exact ⟨s, g, Function.invFun g, by simp [g], Function.leftInverse_invFun hg⟩

theorem symbol_codes (p : Nat) :
    ∃ (a : Nat) (f : PointedMap (Cell p) (Fin (a + p + 1)))
      (d : PointedMap (Fin (a + p + 1)) (Cell p)),
      Function.RightInverse f d ∧ ∀ c, f (digit c) = cellSymbol (c.val + 1) := by
  obtain ⟨a, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp (inferInstance : Finite Column)
  let f : Cell p → Fin (a + p + 1)
    | .digit c => ⟨c.val + 1, by omega⟩
    | .col x => if x = default then 0 else ⟨p + 1 + (e x).val, by omega⟩
  have h0 : f default = default := by
    change f (col default) = 0
    simp [f]
  have hf : Function.Injective f := by
    intro x y h
    have he := congrArg Fin.val h
    cases x with
    | col x =>
      cases y with
      | col y =>
        simp only [f] at he
        split_ifs at he with hx hy hy
        · rw [hx, hy]
        · simp only [Fin.val_zero] at he; omega
        · simp only [Fin.val_zero] at he; omega
        · exact congrArg col (e.injective (Fin.ext (Nat.add_left_cancel he)))
      | digit c =>
        simp only [f] at he
        split at he <;> simp only [Fin.val_zero] at he <;> omega
    | digit c =>
      cases y with
      | col x =>
        simp only [f] at he
        split at he <;> simp only [Fin.val_zero] at he <;> omega
      | digit d =>
        exact congrArg digit (Fin.ext (Nat.succ.inj he))
  have hi := Function.leftInverse_invFun hf
  have hd : Function.invFun f default = default := by
    simpa only [h0] using hi (default : Cell p)
  refine ⟨a, ⟨f, h0⟩, ⟨Function.invFun f, hd⟩, hi, fun c => ?_⟩
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (show c.val + 1 < a + p + 1 by omega)).symm

theorem transport [Finite Q] [NeZero p] (solver : Word p → Word p) (k : Nat)
    (h : ∀ w : Word p, ∃ j ≤ (w.length + 2) ^ k,
      Run K j ⟨pre .start, Tape.mk₁ (w.map digit)⟩
        ⟨post .halt, Tape.mk₁ ((solver w).map digit)⟩) : TMRealizes p solver := by
  obtain ⟨s, g, r, hg0, hg⟩ := state_codes (Q := State p Q)
  obtain ⟨a, f, d, hd, hf⟩ := symbol_codes p
  let M := compiler (p := p) K
  have map_tape (w : Word p) : (Tape.mk₁ (w.map digit)).map f = tape w := by
    simp only [Tape.map_mk₁, List.map_map, Function.comp_def, hf, tape]
  have step : Function.Semiconj (Option.map (TM0.Cfg.map f g))
      (fun z => z.bind (TM0.step M)) (fun z => z.bind (TM0.step (M.map f d g r))) := by
    intro z
    cases z with
    | none => rfl
    | some c =>
      exact M.map_step f d g r (S := Set.univ) hd (fun q _ => hg q) c (Set.mem_univ _)
  refine ⟨a, s, k, M.map f d g r, fun w => ?_⟩
  obtain ⟨j, hj, hr⟩ := h w
  refine ⟨j, hj, g (post .halt), ?_, ?_⟩
  · have t := step.iterate_right j (some (TM0.init (w.map digit)))
    change (fun z : Option (Config p Q) => z.bind (TM0.step M))^[j]
      (some (TM0.init (w.map digit))) = _ at hr
    rw [hr] at t
    simp only [Option.map_some, TM0.init, TM0.Cfg.map, hg0, map_tape] at t
    exact t.symm
  · let c : Config p Q := ⟨post .halt, Tape.mk₁ ((solver w).map digit)⟩
    have halt : TM0.step M c = none := by rfl
    have t := M.map_step f d g r (S := Set.univ) hd (fun q _ => hg q) c (Set.mem_univ _)
    rw [halt] at t
    simp only [Option.map_none, c, TM0.Cfg.map, map_tape] at t
    exact t.symm

end
end M08a

theorem sol_m08a_tmRealizes_of_binaryPT (p : Nat) [NeZero p]
    (solver : Word p → Word p)
    (hP : BinaryPT.P (fun w : Word p => BinaryPT.encode w) solver) :
    TMRealizes p solver := by
  obtain ⟨m, d, hm⟩ := hP.stackMachine BinaryPT.arithmetic
  obtain ⟨k, h⟩ := M08a.compiled_time m d solver hm
  exact M08a.transport (BinaryPT.SingleTape.machine m) solver k h

#print axioms sol_m08a_correct_unique
#print axioms sol_m08a_tmRealizes_of_binaryPT

end FixedDLP.Prove2Me
