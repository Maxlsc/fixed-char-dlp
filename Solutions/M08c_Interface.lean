import Solutions.M08_Interface
import Solutions.M05ab_Geometric
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Field
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Dense

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

abbrev roughWord (p : Nat) [NeZero p] (x : RoughInput p) : BinaryPT.Tree :=
  BinaryPT.encode (x.val.n, (x.val.f, (x.val.g, x.val.h)))

/-- Leaf M08c1 Stage-1 output: executable `BinaryPT.P` finite fields `I.F`, `k = F_q`,
`k₂ = F_{q²}`, complete `Small` enumerations of `k` and `k₂`, and `k`-Rabin irreducibility
test on `RoughInput p`. -/
structure BaseFieldsProg (p : Nat) [NeZero p] where
  model : ∀ x : RoughInput p, FieldModel p x.val.n x.val.f x.val.g x.val.h
  [packF : ∀ x, BinaryPT.Pack (model x).F]
  [faithfulF : ∀ x, BinaryPT.FaithfulPack (model x).F]
  pfieldF : BinaryPT.PField (roughWord p) (fun x => (model x).F)
  gP : BinaryPT.P (roughWord p) (fun x => ((model x).gUnit : (model x).F))
  hP : BinaryPT.P (roughWord p) (fun x => ((model x).hUnit : (model x).F))
  k : RoughInput p → Type
  [field_k : ∀ x, Field (k x)]
  [finite_k : ∀ x, Fintype (k x)]
  [dec_k : ∀ x, DecidableEq (k x)]
  [char_k : ∀ x, CharP (k x) p]
  [pack_k : ∀ x, BinaryPT.Pack (k x)]
  [faithful_k : ∀ x, BinaryPT.FaithfulPack (k x)]
  pfield_k : BinaryPT.PField (roughWord p) k
  card_k : ∀ x, Fintype.card (k x) = auxiliaryQ p x.val.n
  elems_k : ∀ x, List (k x)
  elems_k_P : BinaryPT.P (roughWord p) elems_k
  elems_k_nodup : ∀ x, (elems_k x).Nodup
  elems_k_complete : ∀ x (a : k x), a ∈ elems_k x
  eta : ∀ x, k x
  eta_P : BinaryPT.P (roughWord p) eta
  eta_nonzero : ∀ x, eta x ≠ 0
  eta_nonsquare : ∀ x, ¬ ∃ y : k x, y ^ 2 = eta x
  k2 : RoughInput p → Type
  [field_k2 : ∀ x, Field (k2 x)]
  [finite_k2 : ∀ x, Fintype (k2 x)]
  [dec_k2 : ∀ x, DecidableEq (k2 x)]
  [alg_k2 : ∀ x, Algebra (k x) (k2 x)]
  [pack_k2 : ∀ x, BinaryPT.Pack (k2 x)]
  [faithful_k2 : ∀ x, BinaryPT.FaithfulPack (k2 x)]
  pfield_k2 : BinaryPT.PField (roughWord p) k2
  embed_k2_P : BinaryPT.PF (roughWord p) (fun x (a : k x) => algebraMap (k x) (k2 x) a)
  frob_k2_P : BinaryPT.PF (roughWord p) (fun x (z : k2 x) => z ^ auxiliaryQ p x.val.n)
  coords_k2 : ∀ x, k2 x → k x × k x
  coords_k2_P : BinaryPT.PF (roughWord p) coords_k2
  sqrtEta : ∀ x, k2 x
  sqrtEta_P : BinaryPT.P (roughWord p) sqrtEta
  sqrtEta_sq : ∀ x, (sqrtEta x) ^ 2 = algebraMap (k x) (k2 x) (eta x)
  sqrtEta_outside : ∀ x, ¬ ∃ a : k x, algebraMap (k x) (k2 x) a = sqrtEta x
  coords_k2_spec : ∀ x (z : k2 x),
    z = algebraMap (k x) (k2 x) (coords_k2 x z).1 +
      algebraMap (k x) (k2 x) (coords_k2 x z).2 * sqrtEta x
  finrank_k2 : ∀ x, Module.finrank (k x) (k2 x) = 2
  card_k2 : ∀ x, Fintype.card (k2 x) = auxiliaryQ p x.val.n ^ 2
  elems_k2 : ∀ x, List (k2 x)
  elems_k2_P : BinaryPT.P (roughWord p) elems_k2
  elems_k2_nodup : ∀ x, (elems_k2 x).Nodup
  elems_k2_complete : ∀ x (z : k2 x), z ∈ elems_k2 x
  rabin_k : ∀ x, List (k x) → Bool
  rabin_k_P : BinaryPT.PF (roughWord p) rabin_k
  rabin_k_spec : ∀ x (cs : List (k x)),
    (BinaryTwo.Synthetic.poly cs).Monic →
    0 < (BinaryTwo.Synthetic.poly cs).natDegree →
      (rabin_k x cs = true ↔ Irreducible (BinaryTwo.Synthetic.poly cs))

attribute [instance] BaseFieldsProg.packF BaseFieldsProg.faithfulF
  BaseFieldsProg.field_k BaseFieldsProg.finite_k BaseFieldsProg.dec_k
  BaseFieldsProg.char_k BaseFieldsProg.pack_k BaseFieldsProg.faithful_k
  BaseFieldsProg.field_k2 BaseFieldsProg.finite_k2 BaseFieldsProg.dec_k2
  BaseFieldsProg.alg_k2 BaseFieldsProg.pack_k2 BaseFieldsProg.faithful_k2

/-- Leaf M08c1 Stage-2 output: given any `BinaryPT.P`-computable monic irreducible
degree-`d` polynomial `csJ` over `B.k`, builds the degree-`d` extension `J`, the input
embedding `embed : (B.model x).F →+* J x`, the `Fiber` package with `(fiber x).k = B.k x`
and `(fiber x).J = J x`, and a `BinaryPT.PF` `p`-ary trace polynomial root-finder `rootsJ`
over `J`. -/
structure AmbientFiberProg (p : Nat) [NeZero p] (B : BaseFieldsProg p)
    (csJ : ∀ x : RoughInput p, List (B.k x)) where
  J : RoughInput p → Type
  [field_J : ∀ x, Field (J x)]
  [finite_J : ∀ x, Fintype (J x)]
  [dec_J : ∀ x, DecidableEq (J x)]
  [char_J : ∀ x, CharP (J x) p]
  [alg_J : ∀ x, Algebra (B.k x) (J x)]
  [findim_J : ∀ x, FiniteDimensional (B.k x) (J x)]
  [pack_J : ∀ x, BinaryPT.Pack (J x)]
  [faithful_J : ∀ x, BinaryPT.FaithfulPack (J x)]
  pfield_J : BinaryPT.PField (roughWord p) J
  finrank_J : ∀ x, Module.finrank (B.k x) (J x) = extensionDegree x.val.n
  card_J : ∀ x, Fintype.card (J x) = auxiliaryQ p x.val.n ^ extensionDegree x.val.n
  embed_kJ_P : BinaryPT.PF (roughWord p) (fun x (a : B.k x) => algebraMap (B.k x) (J x) a)
  embed_FJ : ∀ x, (B.model x).F →+* J x
  embed_FJ_P : BinaryPT.PF (roughWord p) (fun x (u : (B.model x).F) => embed_FJ x u)
  qFrob : ∀ x, J x →+* J x
  qFrob_apply : ∀ x (z : J x), qFrob x z = z ^ auxiliaryQ p x.val.n
  qFrob_P : BinaryPT.PF (roughWord p) (fun x (z : J x) => qFrob x z)
  sFrob : ∀ x, J x →+* J x
  sFrob_apply : ∀ x (z : J x), sFrob x z = z ^ auxiliaryS p x.val.n
  sFrob_P : BinaryPT.PF (roughWord p) (fun x (z : J x) => sFrob x z)
  alpha : ∀ x, J x
  alpha_P : BinaryPT.P (roughWord p) alpha
  alpha_root : ∀ x, Polynomial.aeval (alpha x) (BinaryTwo.Synthetic.poly (csJ x)) = 0
  alpha_degree : ∀ x (i : Nat),
    (alpha x) ^ (auxiliaryQ p x.val.n ^ i) = alpha x ↔ extensionDegree x.val.n ∣ i
  rootsJ : ∀ x, List (J x) → List (J x)
  rootsJ_P : BinaryPT.PF (roughWord p) rootsJ
  rootsJ_spec : ∀ x (cs : List (J x)),
    BinaryTwo.Synthetic.poly cs ≠ 0 →
      ∀ r : J x, r ∈ rootsJ x cs ↔ (BinaryTwo.Synthetic.poly cs).eval r = 0

attribute [instance] AmbientFiberProg.field_J AmbientFiberProg.finite_J
  AmbientFiberProg.dec_J AmbientFiberProg.char_J AmbientFiberProg.alg_J
  AmbientFiberProg.findim_J AmbientFiberProg.pack_J AmbientFiberProg.faithful_J

def AmbientFiberProg.toFiber {p : Nat} [NeZero p] {B : BaseFieldsProg p}
    {csJ : ∀ x : RoughInput p, List (B.k x)} (AF : AmbientFiberProg p B csJ)
    (x : RoughInput p) : Fiber p x.val.n (B.model x) where
  k := B.k x
  card_k := B.card_k x
  J := AF.J x
  degree := AF.finrank_J x
  card_J := AF.card_J x
  embed := AF.embed_FJ x
  iota := (AF.embed_FJ x).comp (B.model x).quotient.toRingHom
  iota_agrees := rfl
  qFrobenius := AF.qFrob x
  qFrobenius_apply := AF.qFrob_apply x
  sFrobenius := AF.sFrob x
  sFrobenius_apply := AF.sFrob_apply x

/-- Complete Leaf M08c1 contract: base fields + polymorphic degree-`d` ambient fiber builder. -/
structure FieldsAndRootsPackage (p : Nat) [NeZero p] where
  base : BaseFieldsProg p
  buildAmbient :
    ∀ (csJ : ∀ x : RoughInput p, List (base.k x)),
      BinaryPT.P (roughWord p) csJ →
      (∀ x, (BinaryTwo.Synthetic.poly (csJ x)).Monic) →
      (∀ x, (BinaryTwo.Synthetic.poly (csJ x)).natDegree = extensionDegree x.val.n) →
      (∀ x, Irreducible (BinaryTwo.Synthetic.poly (csJ x))) →
        Nonempty (AmbientFiberProg p base csJ)

/-- Centered circle-table specification supplied by M05 (+ M06) for any concrete quadratic
extension `(k2, sqrtEta)` and chosen `center` on `E₁(k2)` with `cb ≠ Rstar`:
there exists `T : CircleTable G` together with a `G.fiber.k`-algebra isomorphism
`e : k2 ≃ₐ[G.fiber.k] T.presentation.k2` (`e sqrtEta = T.presentation.sqrtEta`) and induced
point-group isomorphism `ePt` under which `T.presentation.plus` is `chordPencil` centered at
`center`, and any nonzero `HermitianPlane` vanishing on a 4-point section `C'` has the exact
same `rootWeight` as `T.presentation.planes`. -/
def CenteredCircleTableExists {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (G : CurvePackage I) : Prop :=
  ∀ (k2 : Type) [Field k2] [Fintype k2] [DecidableEq k2] [Algebra G.fiber.k k2]
    (sqrtEta : k2),
    sqrtEta ^ 2 = algebraMap G.fiber.k k2 G.core.eta →
    (¬ ∃ a : G.fiber.k, algebraMap G.fiber.k k2 a = sqrtEta) →
    Module.finrank G.fiber.k k2 = 2 →
    Fintype.card k2 = auxiliaryQ p n ^ 2 →
    ∀ (sigma : (G.core.E1.map (algebraMap G.fiber.k k2)).Point →+
        (G.core.E1.map (algebraMap G.fiber.k k2)).Point)
      (rational : G.core.E1.Point →+ (G.core.E1.map (algebraMap G.fiber.k k2)).Point)
      (twisted : (G.core.E1.twist G.core.eta).Point →+
        (G.core.E1.map (algebraMap G.fiber.k k2)).Point),
      (∀ U, pointX (sigma U) = (pointX U).map (fun z => z ^ auxiliaryQ p n)) →
      (∀ U, pointY (sigma U) = (pointY U).map (fun z => -(z ^ auxiliaryQ p n))) →
      (∀ U, pointX (rational U) = (pointX U).map (algebraMap G.fiber.k k2)) →
      (∀ U, pointY (rational U) = (pointY U).map (algebraMap G.fiber.k k2)) →
      (∀ U, pointX (twisted U) =
        (pointX U).map (fun z => algebraMap G.fiber.k k2 (z / G.core.eta))) →
      (∀ U, pointY (twisted U) =
        (pointY U).map (fun z => algebraMap G.fiber.k k2 z /
          (algebraMap G.fiber.k k2 G.core.eta * sqrtEta))) →
      ∀ (center : (G.core.E1.map (algebraMap G.fiber.k k2)).Point)
        (cb : G.core.E1.Point),
        center + sigma center = twisted G.core.b →
        center - sigma center = rational cb →
        cb ≠ G.core.Rstar →
        ∃ (T : CircleTable G)
          (e : k2 ≃ₐ[G.fiber.k] T.presentation.k2)
          (ePt : (G.core.E1.map (algebraMap G.fiber.k k2)).Point ≃+
            (G.core.E1.map (algebraMap G.fiber.k T.presentation.k2)).Point),
          e sqrtEta = T.presentation.sqrtEta ∧
          (∀ U, pointX (ePt U) = (pointX U).map e) ∧
          (∀ U, pointY (ePt U) = (pointY U).map e) ∧
          (∀ U, ePt (sigma U) = T.presentation.sigma (ePt U)) ∧
          (∀ V, ePt (rational V) = T.presentation.rational V) ∧
          (∀ W, ePt (twisted W) = T.presentation.twisted W) ∧
          (∀ U : (G.core.E1.map (algebraMap G.fiber.k k2)).Point,
            T.presentation.plus (ePt U) =
              (chordPencil (G.core.E1.map (algebraMap G.fiber.k k2))
                (rational (G.core.Rstar - cb)) (U - center)).map e) ∧
          (∀ (r : T0Nonzero G) (D E : Option G.fiber.k)
            (H : HermitianPlane (k := G.fiber.k) (k2 := k2)),
            H.polynomial (auxiliaryQ p n) ≠ 0 →
            (∀ U : (G.core.E1.map (algebraMap G.fiber.k k2)).Point,
              ePt U ∈ (T.presentation.divisors D).map (· - T.presentation.twisted r.val) +
                (T.presentation.divisors E).map (· + T.presentation.twisted r.val) →
              H.evalSegre (auxiliaryQ p n)
                (chordPencil (G.core.E1.map (algebraMap G.fiber.k k2))
                  (rational (G.core.Rstar - cb)) (U - center))
                (chordPencil (G.core.E1.map (algebraMap G.fiber.k k2))
                  (rational (G.core.Rstar - cb)) (U - center + rational G.core.Rstar)) = 0) →
            ∀ z : Option k2,
              H.rootWeight (auxiliaryQ p n) z =
                (T.presentation.planes r D E).rootWeight (auxiliaryQ p n) (z.map e))

end

end FixedDLP.Prove2Me
