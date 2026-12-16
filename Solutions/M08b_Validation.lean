import Solutions.M08_Interface
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Rabin
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Range
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.ListMap

/-! The Rabin comparison and the dense operations are from the MIT-licensed
binary-logarithms port. Here the Frobenius step works over any prime field. -/

namespace FixedDLP.Prove2Me.M08b

open FixedPrimeDLP BinaryPT BinaryTwo BinaryCircle


noncomputable section

variable {p : ℕ}

def coeffs (w : Word p) : List (ZMod p) := w.map fun c => (c.val : ZMod p)

theorem coeffs_poly [Fact p.Prime] (w : Word p) : Synthetic.poly (coeffs w) = FixedDLP.poly w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    change Synthetic.poly ((c.val : ZMod p) :: coeffs cs) = FixedDLP.poly (c :: cs)
    rw [Synthetic.poly, FixedDLP.poly, ih]

theorem coeffs_code (w : Word p) : encode w = encode (coeffs w) := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    change encode (c :: cs) = encode ((c.val : ZMod p) :: coeffs cs)
    rw [encode_cons, encode_cons, encode_fin, encode_zmod, ZMod.val_natCast,
      Nat.mod_eq_of_lt c.isLt, ih]

variable {I : Type} {T : I → Tree}

theorem coeffsP {w : I → Word p} (hw : P T w) : P T (fun i => coeffs (w i)) :=
  hw.of_encode fun _ => coeffs_code _

section RabinTest
open Polynomial

variable {K : Type} [Field K] [DecidableEq K]

/-- A fixed exponent is unrolled at program construction time. -/
def power (v : List K) : ℕ → List K
  | 0 => [1]
  | k+1 => Dense.mul (power v k) v

omit [DecidableEq K] in
theorem power_spec (v : List K) (k : ℕ) :
    Synthetic.poly (power v k) = Synthetic.poly v ^ k := by
  induction k with
  | zero => simp [power, Synthetic.poly]
  | succ k ih => rw [power, Dense.mul_spec, ih, pow_succ]

def frob (q : ℕ) (f : List K) : ℕ → List K
  | 0 => [0,1]
  | j+1 => Dense.rem (power (frob q f j) q) f

theorem frob_spec (q : ℕ) (f : List K) (j : ℕ) :
    AdjoinRoot.mk (Synthetic.poly f) (Synthetic.poly (frob q f j)) =
      AdjoinRoot.root (Synthetic.poly f) ^ (q ^ j) := by
  induction j with
  | zero => simp [frob, Synthetic.poly]
  | succ j ih =>
    rw [frob, Dense.rem_spec, power_spec]
    have h := congrArg (AdjoinRoot.mk (Synthetic.poly f))
      (EuclideanDomain.mod_add_div (Synthetic.poly (frob q f j) ^ q) (Synthetic.poly f))
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h
    rw [h, map_pow, ih, pow_succ q, pow_mul]

/-- Adapted from BinaryCircle.Rabin.compare_iff. The quotient equality
suffices even while the irreducibility of the modulus is still unknown. -/
private theorem compare_iff [Finite K] (f v : List K) (hf : Synthetic.poly f ≠ 0) {i : ℕ}
    (hv : AdjoinRoot.mk (Synthetic.poly f) (Synthetic.poly v) =
      (AdjoinRoot.root (Synthetic.poly f)) ^ (Nat.card K ^ i)) :
    Rabin.compareX f v = true ↔ Rabin.Avoids (Synthetic.poly f) i := by
  let F := Synthetic.poly f
  let V := Synthetic.poly v - X
  let G := EuclideanDomain.gcd F V
  have hG : G ≠ 0 := fun h => hf (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  have hd : F ∣ V - (X^(Nat.card K ^ i)-X) := by
    rw [← AdjoinRoot.mk_eq_mk]
    simp only [F,V,map_sub,map_pow,AdjoinRoot.mk_X,hv]
  have he (g : K[X]) (hg : Irreducible g) (hgf : g ∣ F) :
      g ∣ V ↔ g.natDegree ∣ i := by
    rw [hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]
    have h := hgf.trans hd
    constructor
    · intro h'
      simpa using dvd_sub h' h
    · intro h'
      simpa using dvd_add h h'
  have hv' : Synthetic.poly (Dense.add v (Dense.mon 1 (-1))) = V := by
    simp [Dense.add_spec,Dense.mon_spec,V,sub_eq_add_neg]
  rw [Rabin.compareX,decide_eq_true_eq,Dense.top_spec,Dense.gcd_spec,hv']
  change G.natDegree = 0 ↔ Rabin.Avoids F i
  constructor
  · intro h g hg hgf hgi
    have hgG : g ∣ G := EuclideanDomain.dvd_gcd hgf ((he g hg hgf).mpr hgi)
    exact (not_le_of_gt hg.natDegree_pos) ((natDegree_le_of_dvd hgG hG).trans_eq h)
  · intro h
    by_contra hn
    have hu : ¬_root_.IsUnit G := fun hg => hn (natDegree_eq_zero_of_isUnit hg)
    obtain ⟨g,hg,hgG⟩ := WfDvdMonoid.exists_irreducible_factor hu hG
    have hgf := hgG.trans (EuclideanDomain.gcd_dvd_left F V)
    have hgv := hgG.trans (EuclideanDomain.gcd_dvd_right F V)
    exact h g hg hgf ((he g hg hgf).mp hgv)

def rabin (q : ℕ) (f : List K) : Bool :=
  let d := (Dense.top f).1
  decide (0 < d) && (List.range (d/2)).all fun i =>
    Rabin.compareX f (frob q f (i+1))

theorem rabin_iff [Finite K] (f : List K) :
    rabin (Nat.card K) f = true ↔ Irreducible (Synthetic.poly f) := by
  simp only [rabin, Dense.top_spec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  by_cases hd : 0 < (Synthetic.poly f).natDegree
  · have hn : Synthetic.poly f ≠ 0 := fun he => by simp [he] at hd
    rw [and_iff_right hd, ← Rabin.criterion hd]
    constructor
    · intro h i hi hi'
      cases i with
      | zero => omega
      | succ i => exact (compare_iff f _ hn (frob_spec _ f (i+1))).mp (h i hi')
    · intro h i hi
      exact (compare_iff f _ hn (frob_spec _ f (i+1))).mpr (h _ (by omega) hi)
  · exact iff_of_false (fun h => hd h.1) (fun h => hd h.natDegree_pos)

variable [Pack K] {f v : I → List K} {j : I → ℕ}

omit [DecidableEq K] in
theorem powerP (hK : PField T (fun _ => K)) (hv : P T v) (k : ℕ) :
    P T (fun i => power (v i) k) := by
  induction k with
  | zero => exact hK.one.singleton
  | succ k ih => exact hK.denseMul ih hv

theorem frobP (q : ℕ) (hK : PField T (fun _ => K)) (hf : P T f)
    (hd : ∀ i, 0 < (Synthetic.poly (f i)).natDegree) (hj : P T j) (hs : Small T j) :
    P T (fun i => frob q (f i) (j i)) := by
  refine hj.loop (A := fun _ _ => List K) hs (fun i => frob q (f i)) ?_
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
      have hu := natDegree_mod_lt (Synthetic.poly (power (frob q (f i) r) q)) hp.ne'
      omega
  · intro J Y σ h k _ _ hv
    exact (hK.pull h).denseRem (powerP (hK.pull h) hv q) (hf.pull h)

theorem rabinP (q : ℕ) (hK : PField T (fun _ => K)) (hf : P T f) :
    P T (fun i => rabin q (f i)) := by
  have hd := (hK.denseTop hf).fst
  have hs := hK.smallDenseTop hf
  apply ((P.const T 0).nlt hd).boolCases
  · intro J Y σ h ht
    have hpos (i : J) : 0 < (Synthetic.poly (f (σ i))).natDegree := by
      simpa only [Dense.top_spec] using of_decide_eq_true (ht i)
    have hb := (hs.div (fun _ => 2)).pull h
    have hr := ((hd.ndiv (P.const T 2)).pull h).range hb
    refine (hr.all (p := fun i k => Rabin.compareX (f (σ i)) (frob q (f (σ i)) (k+1))) ?_).congr
      (fun i => by simp only [rabin, ht i, Bool.true_and])
    intro L Z τ g j hj hp
    have hk := hK.pull (h.trans g)
    have ha := hf.pull (h.trans g)
    exact hk.rabinCompare ha (frobP q hk ha (fun i => hpos (τ i)) hp.succ
      ((hb.pull g).mono fun i => List.mem_range.mp (hj i)))
  · intro J Y σ _ hz
    exact (P.const Y false).congr fun i => by simp only [rabin, hz i, Bool.false_and]

end RabinTest

instance : Pack (RawInput p) := ⟨fun x => encode (x.n, (x.f, (x.g, x.h)))⟩

theorem rawP {x : I → RawInput p} (hx : P T x) :
    P T (fun i => ((x i).n, ((x i).f, ((x i).g, (x i).h)))) := hx

variable [NeZero p]

theorem validP [Fact p.Prime] (A : OddIngredients p) {x : I → RawInput p} (hx : P T x) :
    P T (fun i => decide (x i).Valid) := by
  have hK : PField T (fun _ => ZMod p) := PField.zmod (P.const T p)
  have hr := rawP hx
  have hn := hr.fst
  have hf := coeffsP hr.snd.fst
  have hg := coeffsP hr.snd.snd.fst
  have hh := coeffsP hr.snd.snd.snd
  have htop := (hK.denseTop hf).fst.eq hn
  have hmon := hK.eq (hK.denseTop hf).snd hK.one
  have hpoly := ((hr.snd.fst.length.eq hn.succ).band
    (hmon.band (htop.band (rabinP (Nat.card (ZMod p)) hK hf))))
  have hbase := (hr.snd.snd.fst.length.eq hn).band (hK.isZero (hK.denseTop hg).snd).bnot
  have htarget := (hr.snd.snd.snd.length.eq hn).band (hK.isZero (hK.denseTop hh).snd).bnot
  refine (((P.const T 0).nlt hn).band (hpoly.band (hbase.band htarget))).congr ?_
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, Dense.top_spec, rabin_iff, Polynomial.leadingCoeff_eq_zero,
    coeffs_poly]
  simp only [and_assoc]
  change FixedDLP.MathValid (x i).n (x i).f (x i).g (x i).h ↔
    FixedPrimeDLP.Valid (x i).n (x i).f (x i).g (x i).h
  exact (A.bridge.1 (x i).n (x i).f (x i).g (x i).h).symm

theorem candidateP {w : I → Word p} (hw : P T w) :
    P T (fun i => candidate (w i)) := by
  have hn := (hw.length.nsub (P.const T 1)).ndiv (P.const T 3)
  have hf := hw.take hn.succ
  have hg := (hw.drop hn.succ).take hn
  have hh := hw.drop ((P.const T 2).nmul hn).succ
  exact hn.pair (hf.pair (hg.pair hh))

theorem decodeP [Fact p.Prime] (A : OddIngredients p) :
    P (fun w : Word p => encode w) (decode (p := p)) := by
  let T := fun w : Word p => encode w
  have hw : P T (fun w => w) := P.input T
  have hx := candidateP hw
  have hr := (rawP hx).snd
  have he := hw.eq ((hr.fst.append hr.snd.fst).append hr.snd.snd)
  refine (((validP A hx).band he).bite hx.some (P.const T (none : Option (RawInput p)))).congr ?_
  intro w
  simpa [decode, RawInput.word, List.append_assoc]

end
end FixedDLP.Prove2Me.M08b
