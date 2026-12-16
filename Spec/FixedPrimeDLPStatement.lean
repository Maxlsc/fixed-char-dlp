import Init

namespace FixedPrimeDLP

/-- The elementary divisibility definition used by the specification. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

abbrev Digit (p : Nat) := Fin p
abbrev Word (p : Nat) := List (Digit p)

section
variable {p : Nat} [NeZero p]

private theorem pPos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)

def digitOf (n : Nat) : Digit p :=
  ⟨n % p, Nat.mod_lt _ pPos⟩

def dzero : Digit p := digitOf 0
def done : Digit p := digitOf 1

def coeff (f : Word p) (i : Nat) : Digit p := f[i]?.getD dzero

def addDigit (a b : Digit p) : Digit p := digitOf (a.val + b.val)
def negDigit (a : Digit p) : Digit p := digitOf (p - a.val)

def add (f g : Nat → Digit p) (i : Nat) : Digit p := addDigit (f i) (g i)
def polyAdd (f g : Word p) : Word p :=
  (List.range (Nat.max f.length g.length)).map (fun i =>
    addDigit (coeff f i) (coeff g i))
def polyNeg (f : Word p) : Word p := f.map negDigit
def polySub (f g : Word p) : Word p := polyAdd f (polyNeg g)

/-- The coefficient of a Cauchy product, with zero coefficients past the word end. -/
def mul (f g : Nat → Digit p) (i : Nat) : Digit p :=
  (List.range (i+1)).foldl
    (fun z j => addDigit z (digitOf ((f j).val * (g (i-j)).val))) dzero

def pow (g : Word p) : Nat → Nat → Digit p
  | 0 => fun i => if i = 0 then done else dzero
  | j+1 => mul (pow g j) (coeff g)

def EqMod (f g : Word p) (j : Nat) (h : Word p) : Prop :=
  ∃ t : Word p, ∀ i : Nat,
    addDigit (pow g j i) (negDigit (coeff h i)) =
      mul (coeff f) (coeff t) i

/-- A unit represented coefficientwise.  The first coefficient is nonzero and
all positive coefficients vanish.  For a prime field every such constant is
invertible. -/
def IsUnit (u : Word p) : Prop :=
  coeff u 0 ≠ dzero ∧ ∀ i : Nat, 0 < i → coeff u i = dzero

def sameCoefficients (f g : Word p) : Bool :=
  (List.range (Nat.max f.length g.length)).all fun i =>
    decide (coeff f i = coeff g i)

def allWords : Nat → List (Word p)
  | 0 => [[]]
  | n+1 =>
      (List.range p).flatMap fun c =>
        (allWords n).map (fun w => digitOf c :: w)

def wordUnit (u : Word p) : Bool :=
  (decide (coeff u 0 ≠ dzero)) &&
    (List.range u.length).all (fun i =>
      if i = 0 then true else decide (coeff u i = dzero))

def productWord (u v : Word p) : Word p :=
  (List.range (u.length + v.length)).map fun i =>
    mul (coeff u) (coeff v) i

/-- Finite factor search over the coefficient box determined by the input. -/
def NoFactors (f : Word p) : Prop :=
  ((allWords f.length).all fun u =>
    (allWords f.length).all fun v =>
      if sameCoefficients f (productWord u v) then
        wordUnit u || wordUnit v
      else true) = true

instance (f : Word p) : Decidable (NoFactors f) := by
  unfold NoFactors
  infer_instance

def Valid (n : Nat) (f g h : Word p) : Prop :=
  0 < n ∧ f.length = n+1 ∧ coeff f n = done ∧ NoFactors f ∧
    g.length = n ∧ (∃ c ∈ g, c ≠ dzero) ∧
    h.length = n ∧ (∃ c ∈ h, c ≠ dzero)

instance (n : Nat) (f g h : Word p) : Decidable (Valid n f g h) := by
  unfold Valid
  infer_instance

/-- Base-p digits with a finite self-delimiting marker. -/
def digits : Nat → Nat → Word p
  | 0, _ => []
  | fuel+1, v =>
      if v = 0 then [] else digitOf (v % p) :: digits fuel (v / p)

def number (v : Nat) : Word p :=
  ((digits v v).flatMap fun c => [done,c]) ++ [dzero,dzero]

def Answer (f g h out : Word p) : Prop :=
  ∃ e : Nat, 0 < e ∧ EqMod f g e [done] ∧
    (∀ u : Nat, 0 < u → EqMod f g u [done] → e ≤ u) ∧
    ((∃ j : Nat, j < e ∧ EqMod f g j h ∧
       (∀ u : Nat, EqMod f g u h → j ≤ u) ∧
       out = [dzero,done,dzero,done] ++ number e ++ [dzero,done] ++
             number j ++ [dzero,dzero,dzero,dzero]) ∨
     ((∀ j : Nat, ¬ EqMod f g j h) ∧ ¬ EqMod f h e [done] ∧
       out = [dzero,done,dzero,done] ++ number e ++ [dzero,dzero,dzero,dzero]))

def Correct (w out : Word p) : Prop :=
  (out = [dzero,dzero] ↔ ¬∃ n f g h, Valid n f g h ∧ w = f ++ g ++ h) ∧
  ∀ n f g h, Valid n f g h → w = f ++ g ++ h → Answer f g h out

inductive Action (a : Nat) where
  | left | right | write (symbol : Fin (a + p + 1))

abbrev Table (p a s : Nat) :=
  Fin (s+1) → Fin (a+p+1) → Option (Fin (s+1) × Action (p := p) a)

abbrev State (a s : Nat) := Fin (s+1) × Int × (Int → Fin (a+p+1))

def cellSymbol {a : Nat} (v : Nat) : Fin (a+p+1) :=
  ⟨v % (a+p+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def cells {a : Nat} (w : Word p) (head : Int) (i : Int) : Fin (a+p+1) :=
  match i - head with
  | .negSucc _ => cellSymbol 0
  | .ofNat j => match w[j]? with
                | none => cellSymbol 0
                | some c => cellSymbol (c.val + 1)

def step {a s : Nat} (M : Table p a s) (z : State (p := p) a s) :
    Option (State (p := p) a s) :=
  let (q,i,t) := z
  match M q (t i) with
  | none => none
  | some (r,.left) => some (r,i-1,t)
  | some (r,.right) => some (r,i+1,t)
  | some (r,.write b) => some (r,i,fun j => if j = i then b else t j)

def run {a s : Nat} (M : Table p a s) (w : Word p) : Nat →
    Option (State (p := p) a s)
  | 0 => some (0,0,cells w 0)
  | j+1 => (run M w j).bind (step M)

def MachinePolynomialTime (p : Nat) [NeZero p] : Prop :=
  ∃ (a s k : Nat) (M : Table p a s), ∀ w : Word p,
    ∃ j ≤ (w.length+2)^k, ∃ (q : Fin (s+1)) (i : Int) (out : Word p),
      run M w j = some (q,i,cells out i) ∧
      step M (q,i,cells out i) = none ∧ Correct w out

end

/-- Every fixed characteristic has its own machine and polynomial bound. -/
def PolynomialTime (p : Nat) : Prop :=
  ∃ hp : NeZero p, @MachinePolynomialTime p hp

def AllFixedCharacteristicsInP : Prop :=
  ∀ p : Nat, IsPrime p → PolynomialTime p

end FixedPrimeDLP

namespace FixedPrimeDLP

variable {p : Nat} [NeZero p]

theorem coeff_past_length (f : Word p) (i : Nat) (hi : f.length ≤ i) :
    coeff f i = dzero := by
  unfold coeff
  rw [List.getElem?_eq_none (by omega)]
  rfl

theorem sameCoefficients_iff (f g : Word p) :
    sameCoefficients f g = true ↔ ∀ i, coeff f i = coeff g i := by
  simp only [sameCoefficients, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i
    by_cases hi : i < max f.length g.length
    · exact h i hi
    · rw [coeff_past_length f i (by omega), coeff_past_length g i (by omega)]
  · intro h i _
    exact h i

theorem wordUnit_iff (u : Word p) : wordUnit u = true ↔ IsUnit u := by
  simp only [wordUnit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨hn, ht⟩
    refine ⟨hn, ?_⟩
    intro i hi
    by_cases hil : i < u.length
    · have := ht i hil
      simpa [show i ≠ 0 by omega] using this
    · exact coeff_past_length u i (by omega)
  · rintro ⟨hn, ht⟩
    refine ⟨hn, ?_⟩
    intro i _
    split
    · rfl
    · exact decide_eq_true (ht i (by omega))

end FixedPrimeDLP
