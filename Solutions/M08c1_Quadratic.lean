import Solutions.M08c1_Model
import Mathlib.FieldTheory.KummerPolynomial

/-! Computable nonsquare and the associated two-dimensional extension. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

open Polynomial

section
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

theorem ext_rank {n : ℕ} (M : Rabin.Modulus K n) :
    Module.finrank K M.Extension = n := by
  apply Nat.pow_right_injective (a := Fintype.card K) Fintype.one_lt_card
  exact (Module.card_eq_pow_finrank (K := K) (V := M.Extension)).symm.trans M.card

def nonsq (l : List K) : K :=
  (l.find? fun a => (!decide (a = 0)) && (!decide (a ^ (Fintype.card K / 2) = 1))).getD 0

theorem nonsq_spec {p : ℕ} [CharP K p] (hp : 3 ≤ p) (l : List K) (hl : ∀ z, z ∈ l) :
    nonsq l ≠ 0 ∧ ¬ ∃ z, z ^ 2 = nonsq l := by
  have hc : ringChar K ≠ 2 := by rw [ringChar.eq K p]; omega
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare hc
  have hn : a ≠ 0 := by rintro rfl; exact ha (by simp)
  have hu := mt (FiniteField.isSquare_iff hc hn).mpr ha
  have h := (choose_spec (l := l) (b := fun a =>
    (!decide (a = 0)) && (!decide (a ^ (Fintype.card K / 2) = 1))) 0
    ⟨a,hl a,by simp [hn,hu]⟩).2
  change ((!decide (nonsq l = 0)) && (!decide (nonsq l ^ (Fintype.card K / 2) = 1))) = true at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
  refine ⟨h.1,?_⟩
  rintro ⟨z,hz⟩
  exact h.2 ((FiniteField.isSquare_iff hc h.1).mp ⟨z,by rw [← sq,hz]⟩)

omit [DecidableEq K] [Fintype K] in
theorem quad_eq (a : K) : Synthetic.poly [-a,0,1] = X ^ 2 - C a := by
  simp [Synthetic.poly]
  ring

def quad (a : K) (ha : ¬ ∃ z : K, z ^ 2 = a) : Rabin.Modulus K 2 where
  cs := [-a,0,1]
  monic := by rw [quad_eq]; exact monic_X_pow_sub_C a (by decide)
  degree := by rw [quad_eq,natDegree_X_pow_sub_C]
  irreducible := by
    rw [quad_eq]
    exact irreducible_X_pow_sub_C_of_prime Nat.prime_two (fun b hb => ha ⟨b,hb⟩)
  length := rfl

theorem gen_sq (a : K) (ha : ¬ ∃ z : K, z ^ 2 = a) :
    (quad a ha).gen ^ 2 = algebraMap K (quad a ha).Extension a := by
  have h := (quad a ha).root
  rw [show Synthetic.poly (quad a ha).cs = X ^ 2 - C a from quad_eq a, map_sub,
    map_pow, aeval_X, aeval_C] at h
  exact sub_eq_zero.mp h

theorem gen_out (a : K) (ha : ¬ ∃ z : K, z ^ 2 = a) :
    ¬ ∃ z, algebraMap K (quad a ha).Extension z = (quad a ha).gen := by
  rintro ⟨z,hz⟩
  apply ha
  refine ⟨z,(algebraMap K (quad a ha).Extension).injective ?_⟩
  rw [map_pow,hz,gen_sq]

def twoCoord (M : Rabin.Modulus K 2) (z : M.Extension) : K × K := (z.coeffs 0,z.coeffs 1)

def lin (M : Rabin.Modulus K 2) (u v : K) : M.Extension :=
  algebraMap K M.Extension u + algebraMap K M.Extension v * M.gen

theorem lin_spec (M : Rabin.Modulus K 2) (z : M.Extension) :
    z = lin M (twoCoord M z).1 (twoCoord M z).2 := by
  have h := M.power_basis z
  rw [show List.ofFn z.coeffs = [z.coeffs 0,z.coeffs 1] by
    simp [List.ofFn_succ]] at h
  simp only [Synthetic.poly,mul_zero,add_zero,map_add,map_mul,aeval_C,aeval_X] at h
  rw [mul_comm M.gen] at h
  exact h.symm

def quadList (M : Rabin.Modulus K 2) (l : List K) :=
  (l.flatMap fun u => l.map (lin M u)).dedup

theorem quadList_mem (M : Rabin.Modulus K 2) (l : List K) (hl : ∀ z, z ∈ l)
    (z : M.Extension) : z ∈ quadList M l := by
  rw [quadList,List.mem_dedup,List.mem_flatMap]
  exact ⟨_,hl _,List.mem_map.mpr ⟨_,hl _,(lin_spec M z).symm⟩⟩

end

variable {I : Type} {T : I → Tree} {K : I → Type}
  [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)] [∀ i, Fintype (K i)]
  {l : ∀ i, List (K i)}

theorem nonsqP (hk : PField T K) (hq : P T (fun i => Fintype.card (K i))) (hl : P T l) :
    P T (fun i => nonsq (l i)) := by
  unfold nonsq
  apply P.getD _ hk.zero
  apply hl.find?
  intro J Y σ h z _ hz
  have k := hk.pull h
  exact (k.isZero hz).bnot.band (k.eq (k.pow hz ((hq.pull h).ndiv (P.const Y 2))) k.one).bnot

theorem quadListP [∀ i, FaithfulPack (K i)] (M : ∀ i, Rabin.Modulus (K i) 2)
    (hk : PField T K) (hL : PField T (fun i => (M i).Extension))
    (hg : P T (fun i => (M i).gen)) (hl : P T l) :
    P T (fun i => quadList (M i) (l i)) := by
  have he : PF T (fun i => ⇑(algebraMap (K i) (M i).Extension)) :=
    hk.extensionMap M (P.const T 2) (Small.const T 2)
  unfold quadList
  apply P.dedup
  apply hl.flatMap
  intro J Y σ h u _ hu
  apply (hl.pull h).map
  intro L Z τ g v _ hv
  have k := hL.pull (h.trans g)
  exact k.add ((he h hu).pull g) (k.mul (he (h.trans g) hv) (hg.pull (h.trans g)))

end FixedDLP.Prove2Me.M08c1
