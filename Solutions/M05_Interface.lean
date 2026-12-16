import Definitions.Def_FixedDLP_CircleAndRecovery
import Solutions.M05_Arithmetic

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP
open scoped BigOperators

noncomputable section

/-- Leaf M05a output: `QuarticCirclePresentation G` enriched with the explicit
4-dimensional `k`-rational Segre embedding and `2 × 2` bilinear plane tensor so
Leaf M05c can prove `SecantGramCertificate` directly without reconstructing pencils. -/
structure BilinearQuarticPresentation {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (G : CurvePackage I) where
  pres : QuarticCirclePresentation G
  segre : Option pres.k2 → Fin 4 → G.fiber.k
  segre_nonzero : ∀ x : Option pres.k2, ∃ l : Fin 4, segre x l ≠ 0
  planeCoeffs : T0Nonzero G → Fin 2 → Fin 2 → Fin 4 → G.fiber.k
  plane_bilinear_eval : ∀ (r : T0Nonzero G) (D E : Option G.fiber.k) (x : Option pres.k2),
    (pres.planes r D E).evalSegre (auxiliaryQ p n) x
      (x.map (fun z => z ^ auxiliaryQ p n)) =
    algebraMap G.fiber.k pres.k2
      (∑ i : Fin 2, ∑ j : Fin 2,
        p1Coordinates D i *
          (∑ l : Fin 4, planeCoeffs r i j l * segre x l) *
          p1Coordinates E j)
  boundary_rank_one_line : ∀ (t : T1 G), ∃ ell : Fin 2 → G.fiber.k,
    (∃ i : Fin 2, ell i ≠ 0) ∧
    ∀ D : Option G.fiber.k,
      (pres.divisors D = {pres.twisted t, pres.twisted (G.core.b - t)} ↔
        ∑ i : Fin 2, p1Coordinates D i * ell i = 0)
  boundary_tensor_factor : ∀ (r : T0Nonzero G) (t : T1 G),
    ∃ (c : G.fiber.k) (u v : Fin 2 → G.fiber.k),
      c ≠ 0 ∧ (∃ i, u i ≠ 0) ∧ (∃ j, v j ≠ 0) ∧
      (∀ D, pres.divisors D = {pres.twisted (t + r.val), pres.twisted (G.core.b - (t + r.val))} ↔
        ∑ i : Fin 2, p1Coordinates D i * u i = 0) ∧
      (∀ E, pres.divisors E = {pres.twisted (t - r.val), pres.twisted (G.core.b - (t - r.val))} ↔
        ∑ j : Fin 2, p1Coordinates E j * v j = 0) ∧
      (∀ i j : Fin 2,
        ∑ l : Fin 4, planeCoeffs r i j l * segre (pres.plus (pres.twisted t)) l =
          c * u i * v j)
  interior_det_nonzero : ∀ (r : T0Nonzero G) (x : Option pres.k2),
    ¬ IsBoundary pres x →
      (Matrix.of fun i j : Fin 2 =>
        ∑ l : Fin 4, planeCoeffs r i j l * segre x l).det ≠ 0
  det_proportional_on_quadric : ∀ (r r' : T0Nonzero G),
    ∃ c : G.fiber.k, c ≠ 0 ∧ ∀ x : Option pres.k2,
      (Matrix.of fun i j : Fin 2 =>
        ∑ l : Fin 4, planeCoeffs r' i j l * segre x l).det =
      c * (Matrix.of fun i j : Fin 2 =>
        ∑ l : Fin 4, planeCoeffs r i j l * segre x l).det
  curve_vanishing_principle : ∀ (phi : Fin 4 → G.fiber.k),
    (∃ t1 t2 t3 t4 t5 : T1 G,
      ([t1, t2, t3, t4, t5].Nodup) ∧
      ∀ t ∈ [t1, t2, t3, t4, t5],
        ∑ l : Fin 4, phi l * segre (pres.plus (pres.twisted t)) l = 0) →
    ∀ x : Option pres.k2, ∑ l : Fin 4, phi l * segre x l = 0
  tangent_ruling_equivalence : ∀ (r r' : T0Nonzero G),
    r'.val ≠ r.val → r'.val ≠ -r.val →
    ∀ (x y : Option pres.k2), ¬ IsBoundary pres x → ¬ IsBoundary pres y →
      ((∃ D E : Option G.fiber.k, IsTangentPair pres D E ∧
          (pres.planes r D E).evalSegre (auxiliaryQ p n) x
            (x.map (fun z => z ^ auxiliaryQ p n)) = 0 ∧
          (pres.planes r' D E).evalSegre (auxiliaryQ p n) y
            (y.map (fun z => z ^ auxiliaryQ p n)) = 0) ↔
        ∃ c : G.fiber.k, c ≠ 0 ∧
          (Matrix.of fun i j : Fin 2 =>
            ∑ l : Fin 4, planeCoeffs r' i j l * segre x l) =
          c • (Matrix.of fun i j : Fin 2 =>
            ∑ l : Fin 4, planeCoeffs r i j l * segre y l))

/-- Leaf M05b output: true logarithmic circle solution, `L`-part coordinate package,
Frobenius-compatible character, unit pivot, and power identity for `Pres`. -/
structure TrueSolutionData {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (G : CurvePackage I)
    (Pres : QuarticCirclePresentation G) where
  solution : CircleSolution Pres
  pivot : RawSamples G → ZMod (roughPart p n)
  unit_pivot : ∑ z : RawSamples G, pivot z * tableProjection solution z = 1
  coordinates : CyclicLCoordinates I.Fˣ (S0 p n) (roughPart p n)
  kappa : (ZMod (roughPart p n))ˣ
  character : G.fiber.Jˣ →* Multiplicative (ZMod (roughPart p n))
  character_surjective : Function.Surjective character
  character_power : ∀ v : G.fiber.Jˣ,
    v ^ (fiberGroupSize p n / roughPart p n) =
      (Units.map G.fiber.embed.toMonoidHom coordinates.generator) ^
        (Multiplicative.toAdd (character v)).val
  table_logarithms : ∀ z : RawSamples G,
    tableProjection solution z =
      (kappa : ZMod (roughPart p n)) * Multiplicative.toAdd (character (rawRatio G z))
  power_identity : ∀ (w : I.Fˣ) (z : Samples G.interpolation),
    (Units.map G.fiber.embed.toMonoidHom w) ^
      (S0 p n * (tableProjection solution (G.pullback z)).val) =
    (factorUnit G.interpolation G.sampleBase)⁻¹ ^
        ((fiberGroupSize p n / roughPart p n) * (scaledCoordinate coordinates kappa w).val) *
      factorUnit G.interpolation z ^
        ((fiberGroupSize p n / roughPart p n) * (scaledCoordinate coordinates kappa w).val)

end

end FixedDLP.Prove2Me
