import Solutions.M08c1_Roots
import Solutions.M08c1_Base

/-! Tensoring the two power bases supplies the prime-field coordinates of J. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

section

variable {L : Type} [Field L] [DecidableEq L] [Fintype L] {d : ℕ}
  (M : Rabin.Modulus L d)

def vecBasis : Module.Basis (Fin d) L M.Extension :=
  let b := (AdjoinRoot.powerBasis M.irreducible.ne_zero).map
    (VectorField.equivalence M.cs d).symm
  b.basis.reindex (finCongr (b.finrank.symm.trans (ext_rank M)))

theorem vecBasis_apply (i : Fin d) : vecBasis M i = M.gen ^ i.val := by
  have h : (VectorField.equivalence M.cs d).symm (AdjoinRoot.root (Synthetic.poly M.cs)) =
      M.gen := by
    apply (VectorField.equivalence M.cs d).injective
    rw [AlgEquiv.apply_symm_apply]
    exact VectorField.value_gen.symm
  unfold vecBasis
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, PowerBasis.map_gen,
    AdjoinRoot.powerBasis_gen,h]
  rfl

theorem gen_degree (i : ℕ) : M.gen ^ (Fintype.card L ^ i) = M.gen ↔ d ∣ i := by
  have he := M.irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := i)
  rw [M.degree,Nat.card_eq_fintype_card,
    minpoly.eq_of_irreducible_of_monic M.irreducible M.root M.monic,
    minpoly.dvd_iff,map_sub,map_pow,Polynomial.aeval_X,sub_eq_zero] at he
  exact he.symm

end

section
variable {p e d : ℕ} [Fact p.Prime]
  (M : Rabin.Modulus (ZMod p) e) (N : Rabin.Modulus M.Extension d)

def towerVec (i : Fin (e*d)) : N.Extension :=
  algebraMap M.Extension N.Extension (M.gen ^ (i.val / d)) * N.gen ^ (i.val % d)

def towerRoots := Split.roots p (e*d) (Split.pairs p (towerVec M N))

theorem towerRoots_spec (f : List N.Extension) (hf : Synthetic.poly f ≠ 0) (z : N.Extension) :
    z ∈ towerRoots M N f ↔ (Synthetic.poly f).eval z = 0 := by
  let : Algebra (ZMod p) N.Extension :=
    ((algebraMap M.Extension N.Extension).comp (algebraMap (ZMod p) M.Extension)).toAlgebra
  let : IsScalarTower (ZMod p) M.Extension N.Extension :=
    IsScalarTower.of_algebraMap_eq' rfl
  let b := ((vecBasis M).smulTower (vecBasis N)).reindex finProdFinEquiv
  have he : towerVec M N = ⇑b := by
    funext i
    simp only [b,Module.Basis.reindex_apply,Module.Basis.smulTower_apply,
      vecBasis_apply,Algebra.smul_def,finProdFinEquiv_symm_apply]
    rfl
  unfold towerRoots
  rw [he]
  exact Split.roots_spec b f hf z

end

variable {p : ℕ} [NeZero p] [Fact p.Prime]
  (N : ∀ x : RoughInput p, Rabin.Modulus (K x) (ambDeg x))

abbrev J (x : RoughInput p) := (N x).Extension

theorem cardJ (x : RoughInput p) :
    Fintype.card (J N x) = auxiliaryQ p x.val.n ^ ambDeg x :=
  (N x).card.trans (congrArg (· ^ ambDeg x) (cardK x))

theorem fieldJP (H : Programs p) (hN : P (roughWord p) (fun x => (N x).cs)) :
    PField (roughWord p) (J N) :=
  (fieldKP H).extensionOfCoeffs N hN (H.q.congr fun x => (cardK x).symm)

theorem towerRootsP (H : Programs p) (hN : P (roughWord p) (fun x => (N x).cs)) :
    PF (roughWord p) (fun x => towerRoots (baseMod x) (N x)) := by
  have hk := fieldKP H
  have hj := fieldJP N H hN
  have ha := (primeFieldP p).extensionGen baseMod (baseModP H) H.b H.bs
  have hb := hk.extensionGen N hN H.d H.ds
  apply Split.rootsP p hj (H.b.nmul H.d) (H.bs.mul H.ds)
  intro L Y σ h i hi
  have hu := (hk.pull h).pow (ha.pull h) (hi.finVal.ndiv (H.d.pull h))
  have hv := (hj.pull h).pow (hb.pull h) (hi.finVal.nmod (H.d.pull h))
  exact (hj.pull h).mul (hk.extensionMap N H.d H.ds h hu) hv

end FixedDLP.Prove2Me.M08c1
