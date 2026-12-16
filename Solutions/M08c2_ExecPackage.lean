import Solutions.M08c_Interface
import Solutions.M08c2_Matrix

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP BinaryPT

noncomputable section

/-- `BinaryPT.P` / `PF` / `PolyP` witnesses for a family `G : ∀ x, CurvePackage (B.model x)`
equipped with `Pack` instances on `(G x).fiber.k` and `(G x).fiber.J`. -/
structure CurveProgWitness {p : Nat} [NeZero p] {B : BaseFieldsProg p}
    (G : ∀ x : RoughInput p, CurvePackage (B.model x))
    [packK : ∀ x, Pack (G x).fiber.k]
    [packJ : ∀ x, Pack (G x).fiber.J] where
  E_P : P (roughWord p) (fun x => (G x).core.E)
  Q_P : P (roughWord p) (fun x => (G x).core.Q)
  E1_P : P (roughWord p) (fun x => (G x).core.E1)
  b_P : P (roughWord p) (fun x => (G x).core.b)
  Rstar_P : P (roughWord p) (fun x => (G x).core.Rstar)
  coset_P : PF (roughWord p) (fun x (U : (G x).core.E1.Point) => ((G x).core.coset_index U).val)
  quot_num_P : M08c2.PolyP (roughWord p) (fun x => (G x).core.quotient.numerator)
  quot_den_P : M08c2.PolyP (roughWord p) (fun x => (G x).core.quotient.denominator)
  rawSamples_list : ∀ x : RoughInput p, List (RawSamples (G x))
  rawSamples_P : P (roughWord p) rawSamples_list
  rawSamples_complete : ∀ x z, z ∈ rawSamples_list x
  rawBase_P : P (roughWord p) (fun x => (G x).rawBase)
  samples_list : ∀ x : RoughInput p, List (Samples (G x).interpolation)
  samples_P : P (roughWord p) samples_list
  samples_complete : ∀ x z, z ∈ samples_list x
  pullback_P : PF (roughWord p) (fun x => (G x).pullback)
  factor_P : M08c2.PolyP (roughWord p) (fun x => (G x).interpolation.factor)

/-- Shared interface between Sub-Leaf M08c2a (Vélu quotient, ambient fiber, and executable
`CurvePackage` + `Decode.Data`) and Sub-Leaf M08c2b (executable circle system, `cachedSolve`,
and `CofactorProgPackage`). When M08c2a constructs `(G x).fiber := AF.toFiber x`, `(G x).fiber.k`
is definitionally `FR.base.k x` and `(G x).fiber.J` is definitionally `AF.J x`, so all `k`, `k2`,
and `J` fields are populated directly from `FR.base` and `AF`. -/
structure ExecCurvePackage (p : Nat) [NeZero p] (FR : FieldsAndRootsPackage p) where
  H : M08c2.Params p
  G : ∀ x : RoughInput p, CurvePackage (FR.base.model x)
  [pack_k : ∀ x, Pack (G x).fiber.k]
  [faithful_k : ∀ x, FaithfulPack (G x).fiber.k]
  pfield_k : PField (roughWord p) (fun x => (G x).fiber.k)
  elems_k : ∀ x, List (G x).fiber.k
  elems_k_P : P (roughWord p) elems_k
  elems_k_complete : ∀ x (a : (G x).fiber.k), a ∈ elems_k x
  [pack_J : ∀ x, Pack (G x).fiber.J]
  [faithful_J : ∀ x, FaithfulPack (G x).fiber.J]
  pfield_J : PField (roughWord p) (fun x => (G x).fiber.J)
  embed_kJ_P : PF (roughWord p) (fun x (a : (G x).fiber.k) => algebraMap (G x).fiber.k (G x).fiber.J a)
  embed_FJ_P : PF (roughWord p) (fun x (u : (FR.base.model x).F) => (G x).fiber.embed u)
  k2 : RoughInput p → Type
  [field_k2 : ∀ x, Field (k2 x)]
  [finite_k2 : ∀ x, Fintype (k2 x)]
  [dec_k2 : ∀ x, DecidableEq (k2 x)]
  [alg_k2 : ∀ x, Algebra (G x).fiber.k (k2 x)]
  [pack_k2 : ∀ x, Pack (k2 x)]
  [faithful_k2 : ∀ x, FaithfulPack (k2 x)]
  pfield_k2 : PField (roughWord p) k2
  embed_k2_P : PF (roughWord p) (fun x (a : (G x).fiber.k) => algebraMap (G x).fiber.k (k2 x) a)
  frob_k2_P : PF (roughWord p) (fun x (z : k2 x) => z ^ auxiliaryQ p x.val.n)
  coords_k2 : ∀ x, k2 x → (G x).fiber.k × (G x).fiber.k
  coords_k2_P : PF (roughWord p) coords_k2
  sqrtEta : ∀ x, k2 x
  sqrtEta_P : P (roughWord p) sqrtEta
  sqrtEta_sq : ∀ x, (sqrtEta x) ^ 2 = algebraMap (G x).fiber.k (k2 x) (G x).core.eta
  sqrtEta_outside : ∀ x, ¬ ∃ a : (G x).fiber.k, algebraMap (G x).fiber.k (k2 x) a = sqrtEta x
  coords_k2_spec : ∀ x (z : k2 x),
    z = algebraMap (G x).fiber.k (k2 x) (coords_k2 x z).1 +
      algebraMap (G x).fiber.k (k2 x) (coords_k2 x z).2 * sqrtEta x
  finrank_k2 : ∀ x, Module.finrank (G x).fiber.k (k2 x) = 2
  card_k2 : ∀ x, Fintype.card (k2 x) = auxiliaryQ p x.val.n ^ 2
  elems_k2 : ∀ x, List (k2 x)
  elems_k2_P : P (roughWord p) elems_k2
  elems_k2_complete : ∀ x (z : k2 x), z ∈ elems_k2 x
  prog : CurveProgWitness G

attribute [instance] ExecCurvePackage.pack_k ExecCurvePackage.faithful_k
  ExecCurvePackage.pack_J ExecCurvePackage.faithful_J
  ExecCurvePackage.field_k2 ExecCurvePackage.finite_k2 ExecCurvePackage.dec_k2
  ExecCurvePackage.alg_k2 ExecCurvePackage.pack_k2 ExecCurvePackage.faithful_k2

def ExecCurvePackage.decodeData {p : Nat} [NeZero p] {FR : FieldsAndRootsPackage p}
    (EP : ExecCurvePackage p FR) :
    M08c2.Decode.Data (roughWord p) (fun x => (EP.G x).interpolation) EP.prog.samples_list where
  facts := EP.H.facts
  K := EP.pfield_J
  embed := fun {_ _ _} a {_} hz => EP.embed_kJ_P a (P.subtypeVal hz)
  factor := EP.prog.factor_P
  samples := EP.prog.samples_P
  complete := EP.prog.samples_complete
  d := EP.H.d
  ds := EP.H.ds
  r := EP.H.r
  s := EP.H.s
  ss := EP.H.ss

end

end FixedDLP.Prove2Me
