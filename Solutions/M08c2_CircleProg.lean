import Solutions.M08c2_Enumerate

noncomputable section
namespace FixedDLP.Prove2Me.M08c2.Circle
open FixedPrimeDLP BinaryPT M08c.Circle
set_option maxHeartbeats 1200000

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
    {G : CurvePackage I} (U : QuarticCirclePresentation G)

/-- Work with both orders of each degree-two divisor. -/
abbrev Pair := {z : Gamma U × Gamma U // ∃ D, U.divisors D = {z.1,z.2}}
def label (z : Pair U) := Classical.choose z.property
lemma label_eq (z : Pair U) : U.divisors (label U z) = {z.val.1,z.val.2} :=
  Classical.choose_spec z.property

lemma map_pair {A B : Type} (f : A → B) (x y : A) :
    ({x,y} : Multiset A).map f = {f x,f y} := rfl

lemma onto (D : Option G.fiber.k) : ∃ z : Pair U, label U z = D := by
  obtain ⟨x,y,he⟩ := Multiset.card_eq_two.mp (U.divisor_degree D)
  let z : Pair U := ⟨(x,y),D,he⟩
  have hs := U.divisor_sum D
  have hf := U.divisor_fixed D
  rw [he] at hs hf
  simp only [Multiset.sum_pair] at hs
  exact ⟨z,(U.divisor_complete _ _ hs hf).unique (label_eq U z) he⟩

abbrev Sec := T0Nonzero G × Pair U × Pair U
abbrev Rows := T1 G ⊕ Gamma U ⊕ Sec U ⊕ RawSamples G

def lookup : Rows U → Row U
  | .inl a => .inl a
  | .inr (.inl t) => .inr (.inl t)
  | .inr (.inr (.inl (r,d,e))) => .inr (.inr (.inl (r,label U d,label U e)))
  | .inr (.inr (.inr z)) => .inr (.inr (.inr z))

lemma lookup_surj : Function.Surjective (lookup U) := by
  rintro (a|t|⟨r,d,e⟩|z)
  · exact ⟨.inl a,rfl⟩
  · exact ⟨.inr (.inl t),rfl⟩
  · obtain ⟨x,rfl⟩ := onto U d
    obtain ⟨y,rfl⟩ := onto U e
    exact ⟨.inr (.inr (.inl (r,x,y))),rfl⟩
  · exact ⟨.inr (.inr (.inr z)),rfl⟩

def weight (r : Sec U) (z : Option U.k2) :=
  (U.planes r.1 (label U r.2.1) (label U r.2.2)).rootWeight (auxiliaryQ p n) z


def row (v : RawSamples G → T1 G) : Rows U → Vector U
  | .inl a => scalar U (-a) - scalar U a
  | .inr (.inl t) => point U (U.plus t) -
      (thetaRow U t + thetaRow U (U.twisted G.core.b + U.rational G.core.Rstar - t))
  | .inr (.inr (.inl s)) =>
      (∑ z, (weight U s z : ZMod (roughPart p n)) • point U z) -
      ((thetaRow U (s.2.1.val.1 - U.twisted s.1.val) +
        thetaRow U (s.2.1.val.2 - U.twisted s.1.val)) +
       (thetaRow U (s.2.2.val.1 + U.twisted s.1.val) +
        thetaRow U (s.2.2.val.2 + U.twisted s.1.val)))
  | .inr (.inr (.inr z)) => output U z -
      (2 * (auxiliaryS p n : ZMod (roughPart p n))⁻¹) •
        (scalar U (v z) - scalar U (v G.rawBase))

def Lift (v : RawSamples G → T1 G) := ∀ z,
  v z = G.core.twist_map (U.sampleLift z) ∨ v z = -G.core.twist_map (U.sampleLift z)

variable [Fintype (T1 G)]
theorem equivalent {v : RawSamples G → T1 G} (hv : Lift U v) (w : Vector U) :
    (∀ j, row U v j ⬝ᵥ w = 0) ↔ ∀ j, matrix U j ⬝ᵥ w = 0 := by
  have he (h : ∀ a, (scalar U (-a) - scalar U a) ⬝ᵥ w = 0) (j : Rows U) :
      row U v j ⬝ᵥ w = matrix U (lookup U j) ⬝ᵥ w := by
    rcases j with a|t|⟨r,d,e⟩|z
    · rfl
    · rfl
    · simp only [lookup,matrix,row,label_eq,map_pair,
        Multiset.sum_pair, weight]
    · have hx z : scalar U (v z) ⬝ᵥ w = scalar U (G.core.twist_map (U.sampleLift z)) ⬝ᵥ w := by
        rcases hv z with H|H
        · rw [H]
        rw [H]
        exact sub_eq_zero.mp ((sub_dotProduct ..).symm.trans (h _))
      simp only [lookup,matrix,row,tableRow,sub_dotProduct,smul_dotProduct,hx]
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := lookup_surj U j
    exact (he (fun a => h (.inl a)) i).symm.trans (h i)
  · intro h j
    exact (he (fun a => h (.inl a)) j).trans (h _)

variable {U}
theorem solve_spec (T : CircleTable G) [NeZero (roughPart p n)]
    {v : RawSamples G → T1 G} (hv : Lift T.presentation v)
    {rs : List (Rows T.presentation)} {fs : List (Aux T.presentation)} {os : List (RawSamples G)}
    (hr : ∀ j, j ∈ rs) (hf : ∀ c, c ∈ fs) (ho : ∀ z, z ∈ os) :
    ∃ c : (ZMod (roughPart p n))ˣ, ∀ z,
      BinaryCircle.Stream.Cached.solve (row T.presentation v) rs fs os z =
        c.val * tableProjection T.solution z := by
  classical
  let _ : Fintype (RawSamples G) := Finset.Subtype.fintype G.rawSamples
  rw [BinaryCircle.Stream.Cached.solve_eq _ _ hf ho]
  have h := equivalent _ hv
  obtain ⟨c,hc,hs⟩ := BinaryCircle.Stream.solve_correct (row T.presentation v) rs fs os
    hr hf ho (vector T.presentation T.solution)
    ((h _).mpr (target_kernel T)) (target_primitive T)
    (fun a b ha hb => matrix_compatible T a b ((h _).mp ha) ((h _).mp hb))
  exact ⟨hc.unit,fun z => by rw [IsUnit.unit_spec]; exact hs z⟩

end FixedDLP.Prove2Me.M08c2.Circle
