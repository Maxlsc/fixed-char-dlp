import Solutions.M05_Interface

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

/-- Explicit degree-2 rational map `F_{P0} : E → ℙ¹` on `E : CubicModel K`
(`y² = x³ + a₂ x² + a₁ x + a₀`) associated with the complete linear system
`|[O] + [P0]|` of degree-2 divisors summing to `P0`:
- When `P0 = 0`, `F_0(U) = pointX U` (rational function `X`, pole divisor `2[O]`).
- When `P0 = (x₀, y₀)`, `F_{P0}(U)` is the slope of the line through `-P0 = (x₀, -y₀)`
  and `U` (rational function `(Y + y₀) / (X - x₀)`, pole divisor `[O] + [P0]`). -/
def chordPencil {K : Type} [Field K] [DecidableEq K]
    (E : CubicModel K) (P0 U : E.Point) : Option K :=
  match P0 with
  | .zero => pointX U
  | .some x0 y0 _ =>
    match U with
    | .zero => none
    | .some x y _ =>
      if x = x0 then
        if y = y0 then none
        else some ((3 * x0 ^ 2 + 2 * E.a2 * x0 + E.a1) / (-2 * y0))
      else
        some ((y + y0) / (x - x0))

/-- Shared algebraic interface linking Leaf M05a and Leaf M05b: a
`BilinearQuarticPresentation G` whose first pencil `plus` is explicitly given by
the degree-2 rational morphism `F_b(t - center)` on `E₁` (`Section 5.1`, equation (14)
of `fixed_char_dlp.tex`). -/
structure AlgebraicQuarticPresentation {p n : Nat} [NeZero p] {f g h : Word p}
    {I : FieldModel p n f g h} (G : CurvePackage I) where
  bp : BilinearQuarticPresentation G
  center : Gamma bp.pres
  center_trace : center + bp.pres.sigma center = bp.pres.twisted G.core.b
  cb : G.core.E1.Point
  cb_diff : center - bp.pres.sigma center = bp.pres.rational cb
  plus_eq : ∀ t : Gamma bp.pres,
    bp.pres.plus t =
      chordPencil (G.core.E1.map (algebraMap G.fiber.k bp.pres.k2))
        (bp.pres.rational (G.core.Rstar - cb)) (t - center)

end

end FixedDLP.Prove2Me
