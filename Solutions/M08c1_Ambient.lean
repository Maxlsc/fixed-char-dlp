import Solutions.M08c1_Embed

/-! Assemble the ambient field, allowing arbitrary trailing zero coefficients
in the supplied monic irreducible polynomial. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

section
variable {L : Type} [Field L] {d : ℕ} (cs : List L)
  (hm : (Synthetic.poly cs).Monic) (hd : (Synthetic.poly cs).natDegree = d)
  (hi : Irreducible (Synthetic.poly cs))

def normalized (hm : (Synthetic.poly cs).Monic) (hd : (Synthetic.poly cs).natDegree = d)
    (hi : Irreducible (Synthetic.poly cs)) : Rabin.Modulus L d where
  cs := List.ofFn fun j : Fin (d+1) => (Synthetic.poly cs).coeff j.val
  monic := by rw [poly_of_coeffs _ hd]; exact hm
  degree := by rw [poly_of_coeffs _ hd]; exact hd
  irreducible := by rw [poly_of_coeffs _ hd]; exact hi
  length := List.length_ofFn

theorem normalized_poly :
    Synthetic.poly (normalized cs hm hd hi).cs = Synthetic.poly cs :=
  poly_of_coeffs _ hd

end

variable {p : ℕ} [NeZero p] [Fact p.Prime]

theorem normalizedP (H : Programs p) (cs : ∀ x : RoughInput p, List (K x))
    (hc : P (roughWord p) cs)
    (hm : ∀ x, (Synthetic.poly (cs x)).Monic)
    (hd : ∀ x, (Synthetic.poly (cs x)).natDegree = ambDeg x)
    (hi : ∀ x, Irreducible (Synthetic.poly (cs x))) :
    P (roughWord p) (fun x => (normalized (cs x) (hm x) (hd x) (hi x)).cs) := by
  apply H.d.succ.ofFn H.ds.succ
  intro L Y σ h j hj
  refine ((hc.pull h).listGetD hj.finVal ((fieldKP H).zero.pull h)).congr ?_
  intro i
  simp only [Synthetic.coeff_poly,List.getD_eq_getElem?_getD]

def ambient (A : OddIngredients p) (hp3 : 3 ≤ p)
    (cs : ∀ x : RoughInput p, List (K x))
    (N : ∀ x : RoughInput p, Rabin.Modulus (K x) (ambDeg x))
    (hN : P (roughWord p) (fun x => (N x).cs))
    (he : ∀ x, Synthetic.poly (N x).cs = Synthetic.poly (cs x)) :
    AmbientFiberProg p (base A hp3) cs := by
  have H := programs A
  have hk := fieldKP H
  have hj := fieldJP N H hN
  exact {
    J := J N
    alg_J := fun x => (inferInstance : Algebra (K x) (J N x))
    findim_J := fun x => (inferInstance : FiniteDimensional (K x) (J N x))
    pfield_J := hj
    finrank_J := fun x => by
      change Module.finrank (K x) (J N x) = ambDeg x
      exact ext_rank (N x)
    card_J := cardJ N
    embed_kJ_P := hk.extensionMap N H.d H.ds
    embed_FJ := embed A N
    embed_FJ_P := embedP A N H hN
    qFrob := fun x => iterateFrobenius (J N x) p (baseDeg x)
    qFrob_apply := fun x z => by rw [iterateFrobenius_def,q_eq]
    qFrob_P := fun {_ _ _} h {_} hz => (hj.pull h).pow hz ((H.q.congr q_eq).pull h)
    sFrob := fun x => iterateFrobenius (J N x) p (auxiliaryExponent p x.val.n)
    sFrob_apply := fun _ _ => rfl
    sFrob_P := fun {_ _ _} h {_} hz => (hj.pull h).pow hz (H.s.pull h)
    alpha := fun x => (N x).gen
    alpha_P := hk.extensionGen N hN H.d H.ds
    alpha_root := fun x => by
      change Polynomial.aeval (N x).gen (Synthetic.poly (cs x)) = 0
      rw [← he x]
      exact (N x).root
    alpha_degree := fun x i => by
      rw [← cardK x]
      exact gen_degree (N x) i
    rootsJ := fun x => towerRoots (baseMod x) (N x)
    rootsJ_P := towerRootsP N H hN
    rootsJ_spec := fun x => towerRoots_spec (baseMod x) (N x) }

end FixedDLP.Prove2Me.M08c1
