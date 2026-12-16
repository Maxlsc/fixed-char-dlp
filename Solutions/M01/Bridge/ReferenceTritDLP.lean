/- MIT-compatible verified specification reference. -/
import Init
set_option autoImplicit true
/-!
A zero-opaque, `Init`-only specification of ternary polynomial discrete logarithms.
Coefficients are low-first and all arithmetic is performed in `Fin 3`.
-/
namespace ReferenceTritDLP
abbrev Trit := Fin 3
abbrev Word := List Trit

def trit (n : Nat) : Trit := Fin.ofNat 3 n
def tadd (a b : Trit) : Trit := trit (a.val + b.val)
def tneg (a : Trit) : Trit := trit (3 - a.val)
def tone : Trit := trit 1
def tzero : Trit := trit 0

def coeff (f : Word) (i : Nat) : Trit := f[i]?.getD tzero

def add (f g : Nat → Trit) (i : Nat) : Trit := tadd (f i) (g i)

/-- Cauchy multiplication. The second function is allowed to be infinite with
implicit zero coefficients, exactly as in the binary reference statement. -/
def mul (f g : Nat → Trit) (i : Nat) : Trit :=
  (List.range (i+1)).foldl (fun z j => tadd z (Fin.ofNat 3 ((f j).val * (g (i-j)).val))) tzero

def polyAdd (f g : Word) : Word :=
  (List.range (Nat.max f.length g.length)).map (fun i => tadd (coeff f i) (coeff g i))
def polyNeg (f : Word) : Word := f.map tneg
def polySub (f g : Word) : Word := polyAdd f (polyNeg g)

def pow (g : Word) : Nat → Nat → Trit
  | 0 => fun i => if i = 0 then tone else tzero
  | j+1 => mul (pow g j) (coeff g)

def EqMod (f g : Word) (j : Nat) (h : Word) : Prop :=
  ∃ t : Word, ∀ i : Nat,
    tadd (pow g j i) (tneg (coeff h i)) = mul (coeff f) (coeff t) i

def isUnit (u : Word) : Prop :=
  (∀ i, coeff u i = coeff [tone] i) ∨
  (∀ i, coeff u i = coeff [trit 2] i)

def allTritWords : Nat → List Word
  | 0 => [[]]
  | n+1 => (List.range 3).flatMap fun c =>
      (allTritWords n).map fun w => trit c :: w

def sameCoefficients (f g : Word) : Bool :=
  (List.range (Nat.max f.length g.length)).all fun i =>
    decide (coeff f i = coeff g i)

def wordUnit (u : Word) : Bool :=
  sameCoefficients u [tone] || sameCoefficients u [trit 2]

def productWord (u v : Word) : Word :=
  (List.range (u.length + v.length)).map fun i => mul (coeff u) (coeff v) i

/-- No non-unit factorization. Both units of F₃ are listed explicitly. -/
def NoFactors (f : Word) : Prop :=
  ((allTritWords f.length).all fun u =>
    (allTritWords f.length).all fun v =>
      if sameCoefficients f (productWord u v) then wordUnit u || wordUnit v else true) = true

instance (f : Word) : Decidable (NoFactors f) := by
  unfold NoFactors
  infer_instance

def Valid (n : Nat) (f g h : Word) : Prop :=
  0 < n ∧ f.length = n+1 ∧ coeff f n = tone ∧ NoFactors f ∧
  g.length = n ∧ (∃ c ∈ g, c ≠ tzero) ∧
  h.length = n ∧ (∃ c ∈ h, c ≠ tzero)

instance (n : Nat) (f g h : Word) : Decidable (Valid n f g h) := by
  unfold Valid
  infer_instance

def digits : Nat → Nat → Word
  | 0, _ => []
  | fuel+1, v =>
    if v = 0 then []
    else trit (v % 3) :: digits fuel (v / 3)

def number (v : Nat) : Word :=
  ((digits v v).flatMap fun c => [tone,c]) ++ [tzero,tzero]

def Answer (f g h out : Word) : Prop :=
  ∃ e : Nat, 0 < e ∧ EqMod f g e [tone] ∧
    (∀ u : Nat, 0 < u → EqMod f g u [tone] → e ≤ u) ∧
    ((∃ j : Nat, j < e ∧ EqMod f g j h ∧
       (∀ u : Nat, EqMod f g u h → j ≤ u) ∧
       out = [tzero,tone,tzero,tone] ++ number e ++ [tzero,tone] ++
             number j ++ [tzero,tzero,tzero,tzero]) ∨
     ((∀ j : Nat, ¬ EqMod f g j h) ∧ ¬ EqMod f h e [tone] ∧
       out = [tzero,tone,tzero,tone] ++ number e ++ [tzero,tzero,tzero,tzero]))

def Correct (w out : Word) : Prop :=
  (out = [tzero,tzero] ↔ ¬∃ n f g h, Valid n f g h ∧ w = f ++ g ++ h) ∧
  ∀ n f g h, Valid n f g h → w = f ++ g ++ h → Answer f g h out

inductive Action (a : Nat) where
  | left | right | write (symbol : Fin (a+4))

abbrev Table (a s : Nat) := Fin (s+1) → Fin (a+4) → Option (Fin (s+1) × Action a)
abbrev State (a s : Nat) := Fin (s+1) × Int × (Int → Fin (a+4))

def cells {a : Nat} (w : Word) (head : Int) (i : Int) : Fin (a+4) :=
  match i - head with
  | .negSucc _ => 0
  | .ofNat j => match w[j]? with
                | none => 0
                | some c => Fin.ofNat (a+4) (c.val + 1)

def step {a s : Nat} (M : Table a s) (z : State a s) : Option (State a s) :=
  let (q,i,t) := z
  match M q (t i) with
  | none => none
  | some (r,.left) => some (r,i-1,t)
  | some (r,.right) => some (r,i+1,t)
  | some (r,.write b) => some (r,i,fun j => if j = i then b else t j)

def run {a s : Nat} (M : Table a s) (w : Word) : Nat → Option (State a s)
  | 0 => some (0,0,cells w 0)
  | j+1 => (run M w j).bind (step M)

def PolynomialTime : Prop :=
  ∃ (a s k : Nat) (M : Table a s), ∀ w : Word,
    ∃ j ≤ (w.length+2)^k, ∃ (q : Fin (s+1)) (i : Int) (out : Word),
      run M w j = some (q,i,cells out i) ∧
      step M (q,i,cells out i) = none ∧ Correct w out
end ReferenceTritDLP
