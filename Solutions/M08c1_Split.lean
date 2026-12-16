import Solutions.M08c1_Trace
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.DecodeSynthetic

/-! Trace splitting over the prime subfield. Each level is a flat map of the
previous one. A field root follows the child indexed by its next trace value. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

namespace Split
open Polynomial
variable {L : Type} [Field L] [DecidableEq L] {p m : ℕ}

def traceMod (p : ℕ) (f : List L) (a : L) : ℕ → List L
  | 0 => []
  | n+1 => Dense.rem (Dense.add (M08b.power (traceMod p f a n) p) (Dense.mon 1 a)) f

theorem traceMod_length (p : ℕ) (f : List L) (a : L) (n : ℕ) (hf : (Synthetic.poly f).natDegree ≠ 0) :
    (traceMod p f a n).length ≤ (Synthetic.poly f).natDegree := by
  cases n with
  | zero => simp [traceMod]
  | succ n =>
    rw [traceMod]
    exact (Dense.rem_length _ _).trans (Nat.succ_le_of_lt (natDegree_mod_lt _ hf))

theorem traceMod_eval [Fact p.Prime] [CharP L p] {f : List L} {z : L}
    (hz : (Synthetic.poly f).eval z = 0) (a : L) (n : ℕ) :
    (Synthetic.poly (traceMod p f a n)).eval z = tr p n (z*a) := by
  induction n with
  | zero => simp [traceMod,Synthetic.poly,tr]
  | succ n ih =>
    rw [traceMod,Dense.rem_spec,EuclideanDomain.mod_eq_sub_mul_div,eval_sub,eval_mul,hz,
      zero_mul,sub_zero,Dense.add_spec,M08b.power_spec,Dense.mon_spec,eval_add,
      eval_pow,ih,pow_one,eval_mul,eval_C,eval_X,mul_comm a,tr_succ]

abbrev Node (L : Type) := L × List L

def factor (f g : List L) (c : L) := Dense.gcd f (Dense.add g [-c])

theorem factor_eq (f g : List L) (c : L) :
    Synthetic.poly (factor f g c) = EuclideanDomain.gcd (Synthetic.poly f) (Synthetic.poly g - C c) := by
  simp [factor,Dense.gcd_spec,Dense.add_spec,Synthetic.poly,sub_eq_add_neg]

theorem factor_ne {f : List L} (hf : Synthetic.poly f ≠ 0) (g : List L) (c : L) :
    Synthetic.poly (factor f g c) ≠ 0 := by
  rw [factor_eq]
  exact fun h => hf (EuclideanDomain.gcd_eq_zero_iff.mp h).1

def children (p m : ℕ) (v : L × L) (u : Node L) : List (Node L) :=
  if (Dense.top u.2).1 = 0 then [] else
    let g := traceMod p u.2 v.1 m
    List.ofFn fun c : Fin p => (u.1 + (c.val : L) * v.2, factor u.2 g c.val)

def advance (p m : ℕ) (us : List (Node L)) (v : L × L) := us.flatMap (children p m v)

def roots (p m : ℕ) (vs : List (L × L)) (f : List L) : List L :=
  ((vs.foldl (advance p m) [(0,f)]).map Prod.fst).filter fun z =>
    decide ((Synthetic.divide z f).1 = 0)

variable [Fact p.Prime] [CharP L p] [Fintype L] [Algebra (ZMod p) L]

theorem survives (hm : Module.finrank (ZMod p) L = m) (vs : List (L × L))
    {us : List (Node L)} {u : Node L} (hu : u ∈ us) (hf : Synthetic.poly u.2 ≠ 0)
    {z : L} (hz : (Synthetic.poly u.2).eval z = 0) :
    u.1 + decode p m vs z ∈ (vs.foldl (advance p m) us).map Prod.fst := by
  induction vs generalizing us u with
  | nil =>
    rw [List.foldl_nil,show decode p m [] z = 0 by rfl,add_zero]
    exact List.mem_map_of_mem hu
  | cons v vs ih =>
    have hd : (Dense.top u.2).1 ≠ 0 := by
      rw [Dense.top_spec]
      intro h
      have he := eq_C_of_natDegree_eq_zero h
      rw [he,eval_C] at hz
      exact hf (he.trans (by rw [hz,map_zero]))
    obtain ⟨c,hc⟩ := tr_digit hm (z*v.1)
    let g := traceMod p u.2 v.1 m
    let w : Node L := (u.1 + (c.val : L) * v.2, factor u.2 g c.val)
    have hw : w ∈ advance p m us v := by
      refine List.mem_flatMap.mpr ⟨u,hu,?_⟩
      rw [children,ite_eq_right hd]
      exact List.mem_ofFn.mpr ⟨c,rfl⟩
    have hwz : (Synthetic.poly w.2).eval z = 0 := by
      change (Synthetic.poly (factor u.2 g (c.val : L))).eval z = 0
      rw [factor_eq]
      exact eval_gcd_eq_zero hz (by rw [eval_sub,eval_C,traceMod_eval hz,hc,sub_self])
    rw [List.foldl_cons,show decode p m (v :: vs) z =
      tr p m (z * v.1) * v.2 + decode p m vs z from List.sum_cons,hc,← add_assoc]
    exact ih hw (factor_ne hf g _) hwz

theorem roots_spec (b : Module.Basis (Fin m) (ZMod p) L) (f : List L) (hf : Synthetic.poly f ≠ 0)
    (z : L) : z ∈ roots p m (pairs p b) f ↔ (Synthetic.poly f).eval z = 0 := by
  rw [roots,List.mem_filter,decide_eq_true_eq,← Synthetic.remainder]
  refine ⟨And.right,fun hz => ⟨?_,hz⟩⟩
  have h := survives (rank b) (pairs p b) (u := (0,f)) (us := [(0,f)])
    (List.mem_singleton_self _) hf hz
  simp only [decode_pairs,zero_add] at h
  exact h

end Split
end FixedDLP.Prove2Me.M08c1
