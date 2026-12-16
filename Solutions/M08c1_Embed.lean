import Solutions.M08c1_Tower

/-! The first root of the input modulus defines a quotient lift. The finite-field
embedding theorem only supplies a witness that the root list is nonempty. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

open Polynomial

variable {p : ℕ} [NeZero p] [Fact p.Prime]

section
variable {L : Type} [Field L] {n m : ℕ}

def castList (L : Type) [Field L] (cs : List (ZMod p)) : List L :=
  cs.map fun c => (c.val : L)

variable [Algebra (ZMod p) L]

theorem cast_poly (cs : List (ZMod p)) :
    Synthetic.poly (castList L cs) = (Synthetic.poly cs).map (algebraMap (ZMod p) L) := by
  induction cs with
  | nil => simp [castList,Synthetic.poly]
  | cons c cs ih =>
    have h : (c.val : L) = algebraMap (ZMod p) L c := by
      rw [← map_natCast (algebraMap (ZMod p) L),ZMod.natCast_zmod_val]
    change Synthetic.poly ((c.val : L) :: castList L cs) = _
    rw [Synthetic.poly,Synthetic.poly,ih,h,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_mul,Polynomial.map_X]

theorem cast_eval (cs : List (ZMod p)) (z : L) :
    (Synthetic.poly (castList L cs)).eval z = aeval z (Synthetic.poly cs) := by
  rw [cast_poly,eval_map,aeval_def]

variable (M : Rabin.Modulus (ZMod p) n)

def liftRoot (z : L) (hz : aeval z (Synthetic.poly M.cs) = 0) : M.Extension →+* L :=
  (AdjoinRoot.lift (algebraMap (ZMod p) L) z hz).comp
    (VectorField.equivalence M.cs n).toRingEquiv.toRingHom

theorem liftRoot_eval (z : L) (hz : aeval z (Synthetic.poly M.cs) = 0) (u : M.Extension) :
    liftRoot M z hz u = (Synthetic.divide z (castList L (List.ofFn u.coeffs))).1 := by
  rw [← Synthetic.remainder,cast_eval]
  exact AdjoinRoot.lift_mk (f := Synthetic.poly M.cs) (i := algebraMap (ZMod p) L)
    (a := z) hz (VectorField.repr u)

theorem first_root [Fintype L] (hc : Fintype.card L = p ^ m) (hd : n ∣ m)
    (R : List L → List L)
    (hR : ∀ f, Synthetic.poly f ≠ 0 → ∀ z, z ∈ R f ↔ (Synthetic.poly f).eval z = 0) :
    aeval ((R (castList L M.cs)).headD 0) (Synthetic.poly M.cs) = 0 := by
  have he : Module.finrank (ZMod p) L = m := by
    apply Nat.pow_right_injective (a := p) (Fact.out : Nat.Prime p).one_lt
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := L)
    rw [ZMod.card] at h
    exact h.symm.trans hc
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := M.Extension) (L := L) (by rw [ext_rank M,he]; exact hd)
  have hne : Synthetic.poly (castList L M.cs) ≠ 0 := by
    rw [cast_poly, Ne, Polynomial.map_eq_zero]
    exact M.irreducible.ne_zero
  have hm : φ M.gen ∈ R (castList L M.cs) := by
    rw [hR _ hne,cast_eval,aeval_algHom_apply,M.root,map_zero]
  rw [← cast_eval,← hR _ hne]
  cases h : R (castList L M.cs) with
  | nil => simp [h] at hm
  | cons => exact List.mem_cons_self

end

omit [NeZero p] [Fact p.Prime] in
theorem castListP {I : Type} {T : I → Tree} {F : I → Type}
    [∀ i, Field (F i)] [∀ i, Pack (F i)] (hF : PField T F) {cs : I → List (ZMod p)}
    (hc : P T cs) : P T (fun i => castList (F i) (cs i)) := by
  apply hc.map
  intro L Y σ h c _ hu
  exact (hF.pull h).natCast (n := fun i => (c i).val) hu

variable (A : OddIngredients p) (N : ∀ x : RoughInput p, Rabin.Modulus (K x) (ambDeg x))

def gamma (x : RoughInput p) : J N x :=
  (towerRoots (baseMod x) (N x) (castList (J N x) (M08b.modulus A (raw x)).cs)).headD 0

theorem gammaP (H : Programs p) (hN : P (roughWord p) (fun x => (N x).cs)) :
    P (roughWord p) (gamma A N) := by
  have hJ := fieldJP N H hN
  have hf : P (roughWord p) (fun x => (M08b.modulus A (raw x)).cs) :=
    M08b.coeffsP (rawProgram p).snd.fst
  exact (towerRootsP N H hN (BinaryPT.Sub.self _) (castListP hJ hf)).headD hJ.zero

def embed (x : RoughInput p) : M08b.Ext A (raw x) →+* J N x := by
  letI := ZMod.algebra (J N x) p
  have hc : Fintype.card (J N x) = p ^ (baseDeg x * ambDeg x) := by
    rw [cardJ,q_eq,← pow_mul]
  have hd : x.val.n ∣ baseDeg x * ambDeg x :=
    (facts x A).n_dvd_d.trans (dvd_mul_left _ _)
  exact liftRoot (M08b.modulus A (raw x)) (gamma A N x)
    (first_root _ hc hd _ (towerRoots_spec (baseMod x) (N x)))

theorem embedP (H : Programs p) (hN : P (roughWord p) (fun x => (N x).cs)) :
    PF (roughWord p) (fun x => ⇑(embed A N x)) := by
  intro L Y σ h u hu
  have k := (fieldJP N H hN).pull h
  refine (Decode.divide k ((gammaP A N H hN).pull h) (castListP k hu.vectorCoeffs)).fst.congr ?_
  intro i
  let := ZMod.algebra (J N (σ i)) p
  unfold embed
  exact (liftRoot_eval _ _ _ _).symm

end FixedDLP.Prove2Me.M08c1
