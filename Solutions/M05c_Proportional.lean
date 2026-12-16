import Solutions.M05c_Eliminate
import Solutions.M05c_Gram
import Solutions.M05c_Reduced

namespace FixedDLP.Prove2Me.M05c
open FixedDLP
open FixedPrimeDLP (Word)
noncomputable section
open scoped Classical
set_option maxHeartbeats 5000000

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h} {G : CurvePackage I}
local notation "q" => auxiliaryQ p n
local notation "L" => roughPart p n
local notation "R" => ZMod (roughPart p n)
local notation "S" => ZMod (roughPart p n ^ 2)
local notation "K" => G.fiber.k
local notation "D₀" => Option G.fiber.k

variable (P : ParameterFacts p n) (U : PrecisionLift p n) (hL : 1 < roughPart p n)
variable (BP : BilinearQuarticPresentation G)
local notation "C" => BP.pres

include P U hL in
theorem cross_minor (v w : CircleSolution C) (r s : T0Nonzero G)
    (hrs : s.val ≠ r.val) (hneg : s.val ≠ -r.val) :
    v.scalar (r.val+r.val) * w.scalar (s.val+s.val) =
      v.scalar (s.val+s.val) * w.scalar (r.val+r.val) := by
  letI : NeZero L := ⟨P.rough_pos.ne'⟩
  let := ft C
  let M : Bool → Matrix (D₀ × D₀) (Option BP.pres.k2) S :=
    fun b => match b with | true => mat C r | false => mat C s
  let d : Bool → R := fun b => match b with
    | true => v.scalar (r.val+r.val)
    | false => v.scalar (s.val+s.val)
  let d' : Bool → R := fun b => match b with
    | true => w.scalar (r.val+r.val)
    | false => w.scalar (s.val+s.val)
  have hm : ∃ u : Sˣ, Grid.weighted (wt C) (psi C U) (psi C U) = (L:S)*u.val :=
    norm C U P
  have ho (b : Bool) (x : Option BP.pres.k2) :
      ∑ z, wt C z * M b z x * psi C U z = 0 := by
    cases b with
    | false =>
      change Grid.against (wt C) (mat C s) (psi C U) x = 0
      exact orth BP P U s x
    | true =>
      change Grid.against (wt C) (mat C r) (psi C U) x = 0
      exact orth BP P U r x
  have hg (b c : Bool) x y :
      (∑ z, wt C z * M b z x * M c z y) =
        (∑ z, wt C z * M c z x * M b z y) := by
    cases b <;> cases c
    · apply Fintype.sum_congr
      intro z
      ring
    · change Grid.entry (wt C) (mat C s) (mat C r) x y =
        Grid.entry (wt C) (mat C r) (mat C s) x y
      exact gram BP P s r (fun e => hrs e.symm)
        (fun e => hneg (by rw [e,neg_neg])) x y
    · change Grid.entry (wt C) (mat C r) (mat C s) x y =
        Grid.entry (wt C) (mat C s) (mat C r) x y
      exact gram BP P r s hrs hneg x y
    · apply Fintype.sum_congr
      intro z
      ring
  have hr (b : Bool) :
      Matrix.mulVec ((M b).map (reduce L)) v.point = d b • (reduce L ∘ psi C U) := by
    cases b with
    | false =>
      change Matrix.mulVec ((mat C s).map (reduce L)) v.point =
        v.scalar (s.val+s.val) • (reduce L ∘ psi C U)
      exact reduced BP P U v s
    | true =>
      change Matrix.mulVec ((mat C r).map (reduce L)) v.point =
        v.scalar (r.val+r.val) • (reduce L ∘ psi C U)
      exact reduced BP P U v r
  have hr' (b : Bool) :
      Matrix.mulVec ((M b).map (reduce L)) w.point = d' b • (reduce L ∘ psi C U) := by
    cases b with
    | false =>
      change Matrix.mulVec ((mat C s).map (reduce L)) w.point =
        w.scalar (s.val+s.val) • (reduce L ∘ psi C U)
      exact reduced BP P U w s
    | true =>
      change Matrix.mulVec ((mat C r).map (reduce L)) w.point =
        w.scalar (r.val+r.val) • (reduce L ∘ psi C U)
      exact reduced BP P U w r
  have hh := Generic.cross_rows (w:=wt C) (h:=psi C U) (M:=M)
    (d:=d) (d':=d') (p:=v.point) (p':=w.point)
    hL hm ho hg hr hr'
  exact hh true false

include P U hL in
theorem scalar_cross (v w : CircleSolution C) (a b : T1 G)
    (ha : a ∈ twoImage (T1 G)) (hb : b ∈ twoImage (T1 G))
    (hane : a ≠ 0) (hbne : b ≠ 0) :
    v.scalar a * w.scalar b = v.scalar b * w.scalar a := by
  obtain ⟨r,er⟩ := odd_half G.core.T0_odd a ha hane
  obtain ⟨s,es⟩ := odd_half G.core.T0_odd b hb hbne
  letI : NeZero L := ⟨P.rough_pos.ne'⟩
  by_cases hrs : s.val = r.val
  · have hab : a=b := odd_inj G.core.T0_odd ha hb (by rw [← er,← es,hrs])
    rw [hab]
  by_cases hne : s.val = -r.val
  · have hab : b = -a := odd_inj G.core.T0_odd hb ((twoImage _).neg_mem ha) (by rw [← es,← er,hne]; abel)
    rw [hab,w.even,v.even]
  have hh := cross_minor P U hL BP v w r s hrs hne
  rw [er,es] at hh
  exact hh

include P U hL in
theorem table_minor (v w : CircleSolution C) (z z' : RawSamples G) :
    tableProjection v z * tableProjection w z' =
      tableProjection v z' * tableProjection w z := by
  let a := G.core.twist_map (BP.pres.sampleLift z)
  let b := G.core.twist_map (BP.pres.sampleLift z')
  let a₀ := G.core.twist_map (BP.pres.sampleLift G.rawBase)
  have hz := BP.pres.sampleLift_image z
  have hz' := BP.pres.sampleLift_image z'
  have hbase := BP.pres.sampleLift_image G.rawBase
  have hm1 := scalar_cross P U hL BP v w a b hz.1 hz'.1 hz.2 hz'.2
  have hm2 := scalar_cross P U hL BP v w a a₀ hz.1 hbase.1 hz.2 hbase.2
  have hm3 := scalar_cross P U hL BP v w a₀ b hbase.1 hz'.1 hbase.2 hz'.2
  have hm4 := scalar_cross P U hL BP v w a₀ a₀ hbase.1 hbase.1 hbase.2 hbase.2
  have hd :
      (v.scalar a-v.scalar a₀)*(w.scalar b-w.scalar a₀) =
        (v.scalar b-v.scalar a₀)*(w.scalar a-w.scalar a₀) := by
    calc
      _ = v.scalar a*w.scalar b - v.scalar a*w.scalar a₀ -
          v.scalar a₀*w.scalar b + v.scalar a₀*w.scalar a₀ := by ring
      _ = v.scalar b*w.scalar a - v.scalar a₀*w.scalar a -
          v.scalar b*w.scalar a₀ + v.scalar a₀*w.scalar a₀ := by
        rw [hm1,hm2,hm3]
      _ = _ := by ring
  let k : R := 2 * (auxiliaryS p n : R)⁻¹
  change k * (v.scalar a-v.scalar a₀) * (k * (w.scalar b-w.scalar a₀)) =
    k * (v.scalar b-v.scalar a₀) * (k * (w.scalar a-w.scalar a₀))
  calc
    _ = k^2 * ((v.scalar a-v.scalar a₀)*(w.scalar b-w.scalar a₀)) := by ring
    _ = k^2 * ((v.scalar b-v.scalar a₀)*(w.scalar a-w.scalar a₀)) := by rw [hd]
    _ = _ := by ring

end
end FixedDLP.Prove2Me.M05c



