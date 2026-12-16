/- Adapted from BinaryCircle.WeightMoves and WeightNuPull (MIT). -/
import Solutions.M05b_Pull

noncomputable section
namespace FixedDLP.Prove2Me.M05b
open FixedPrimeDLP WeierstrassCurve WeierstrassCurve.Affine
open BinaryCircle.Weight.Divisors BinaryCircle.Weight.Divisors.Weierstrass BinaryCircle.Plane.Local
open FreeAbelianGroup
open Point (xCoord yCoord)
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
  {W V : Affine L}  [W.IsElliptic] [V.IsElliptic]


lemma tr_rep (Q : W.Point) {f : W.FunctionFieldˣ} {Z : FreeAbelianGroup W.Point}
    (h : Rep f Z) : Rep (Units.map (tr Q).toMonoidHom f) (shifted Q Z) := by
  rw [← h.divisor_eq,← tr_divisor]
  exact rep_divisor _

lemma at_shift {P Q R : W.Point} (h : P+Q=R) (hP : P ≠ 0) (hR : R ≠ 0)
    {f : W.FunctionFieldˣ} {c : Lˣ} (hf : At (ev R hR) f c) :
    At (ev P hP) (Units.map (tr Q).toMonoidHom f) c := by
  subst R
  exact tr_regular P Q hP hR f.val c.val hf

section Move
variable {τ : W.Point →+ W.Point} (στ : L ≃+* L) (hw : W.map στ.toRingHom = W)
  (hτ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (στ x) (στ y),
      τ (.some x y h) = .some _ _ h') (hi : Function.Injective τ)
include hτ hi in
theorem source {P Q : W.Point} (hQ : τ Q = Q) (hP : τ (τ (τ (τ P))) ≠ P)
    (hP' : τ P ≠ 0) (hl : τ P = P+Q) : rational.Translate hQ hP hP' (action στ hw) := by
  intro f
  let g := Units.map (tr Q).toMonoidHom (rational.fn f)
  have he : Rep (rational.fn f) (FreeAbelianGroup.map Subtype.val (rational.divisor f)) :=
    (full_iff _ _ _).mpr ⟨rational.rep f,rational.degree_zero f⟩
  have hg : Rep g (FreeAbelianGroup.map Subtype.val
      (BinaryCircle.Weight.Divisors.shift hQ (rational.divisor f))) := by
    rw [include_shift]
    exact tr_rep Q he
  have hr := (full_iff _ _ _).mp hg
  refine ⟨⟨(g,Multiplicative.ofAdd _),hr.1,hr.2,
    tr_fixed στ hw hτ hi hQ (rational.fixed f)⟩,rfl,?_⟩
  exact fun _ ht => at_shift hl.symm _ _ ht

include hτ hi in
theorem target {ν : W.Point →+ V.Point}
    (Y : ν.ker → W.Point) (hy : ∀ i, τ (τ (τ (τ (Y i)))) ≠ Y i)
    (hk : ∀ i : ν.ker, τ i.val = i.val) (ht : ∀ i : ν.ker, Y 0 + i.val = Y i) :
    Isogeny.Translates (ν := ν) στ hw Y hy := by
  intro g i
  refine ⟨_,tr_rep i.val g.represents,
    tr_fixed στ hw hτ hi (hk i) g.fixed,?_⟩
  exact at_shift (ht i) _ _ (At.at_value (g.represents.1.off_fourth (hy i) g.support))


end Move
variable {p : W.Point →+ V.Point} {l : W.Point →+ W.Point}
  {ν : V.Point →+ W.Point} [Fintype ν.ker]
  {τ : W.Point →+ W.Point} {τ' : V.Point →+ V.Point}
  {ρ : V.FunctionField →+* W.FunctionField}
  {ξ : W.FunctionField →+* W.FunctionField}
  (H : PullLaw p ρ) (G : PullLaw l ξ)
  (hp : Function.Surjective p) (hl : ∀ x, ν (p x) = l x)
  (hs : Function.Surjective ν)
include H in
lemma pull_at {P : W.Point} {A : V.Point} (h : p P = A) (hp : P ≠ 0) (ha : A ≠ 0)
    {f : V.FunctionFieldˣ} {c : Lˣ} (hf : At (ev A ha) f c) :
    At (ev P hp) (Units.map ρ.toMonoidHom f) c := by
  subst A
  exact H.regular hp ha (g := f.val) (a := c.val) hf

set_option maxHeartbeats 250000 in
include H G hp hl in
theorem evaluated_pull {P : W.Point} (hP : τ (τ (τ (τ P))) ≠ P)
    {Y : V.Point} (hy : Y ≠ 0) (hY : ν Y = P) {g : V.FunctionFieldˣ} {Z : Div τ}
    (hg : Rep g (pullDiv τ hs Z)) {f : W.FunctionFieldˣ} {c : Lˣ}
    (hf : At (ev P (ne_zero_of_away hP)) f c)
    (he : Units.map ρ.toMonoidHom g = Units.map ξ.toMonoidHom f) :
    At (ev Y hy) g c := by
  have hno : Y ∉ (pullDiv τ hs Z).support := by
    rw [notMem_support_iff,pull_coeff,hY,no_source_order hP]
  obtain ⟨u,hu⟩ := hg.1.evaluates hy
    (fun x hx h => hno ((show x = Y from h) ▸ hx)) (ev_kernel hy)
  obtain ⟨T,hT⟩ := hp Y
  have ht : T ≠ 0 := fun h => hy (hT.symm.trans ((congrArg p h).trans (map_zero _)))
  have h₁ : l T = P := by rw [← hl,hT,hY]
  have he₁ := pull_at H hT ht hy hu
  have he₂ := pull_at G h₁ ht (ne_zero_of_away hP) hf
  rw [he] at he₁
  exact (he₁.unique he₂) ▸ hu

include hl in
theorem same_divisor
    (hpord : ∀ U g, coeff U (divisor (Units.map ρ.toMonoidHom g)) = coeff (p U) (divisor g))
    (hlord : ∀ U f, coeff U (divisor (Units.map ξ.toMonoidHom f)) = coeff (l U) (divisor f))
    {Z : Div τ} {f : W.FunctionFieldˣ} {g : V.FunctionFieldˣ}
    (hf : Rep f (FreeAbelianGroup.map Subtype.val Z)) (hg : Rep g (pullDiv τ hs Z)) :
    divisor (Units.map ρ.toMonoidHom g) = divisor (Units.map ξ.toMonoidHom f) := by
  apply equal_if_degree ((rep_divisor _).2.trans (rep_divisor _).2.symm)
  intro U _
  rw [hpord,hlord,hf.divisor_eq,hg.divisor_eq,pull_coeff,hl]

variable {q : ℕ} (σ : L ≃+* L)
  (hW : W.map σ.toRingHom = W)
  (hV : V.map σ.toRingHom = V)
  (hσ : ∀ z : L, σ z = z^q)
  (hτ : ∀ x y (h : W.Nonsingular x y),
    ∃ h' : W.Nonsingular (σ x) (σ y), τ (.some x y h) = .some _ _ h')
  (hτ' : ∀ x y (h : V.Nonsingular x y),
    ∃ h' : V.Nonsingular (σ x) (σ y), τ' (.some x y h) = .some _ _ h')
  (hi : Function.Injective τ) (hi' : Function.Injective τ')
  (hc₁ : ∀ U, p (τ U) = τ' (p U))
  (hc₂ : ∀ U, l (τ U) = τ (l U))
  (hν : ∀ U, ν (τ' U) = τ (ν U)) (hk : ∀ i : ν.ker, τ' i.val = i.val)

include H G hp hl hσ hτ hτ' hi hi' hc₁ hc₂ hν hk in
theorem pullback (hq : 1 < q)
    (hpord : ∀ U g, coeff U (divisor (Units.map ρ.toMonoidHom g)) = coeff (p U) (divisor g))
    (hlord : ∀ U f, coeff U (divisor (Units.map ξ.toMonoidHom f)) = coeff (l U) (divisor f))
    {P : W.Point} (hP : τ (τ (τ (τ P))) ≠ P)
    (Y : ν.ker → V.Point) (hy : ∀ i, τ' (τ' (τ' (τ' (Y i)))) ≠ Y i)
    (hY : ν (Y 0) = P) :
    Isogeny.Pullback σ hW hV Y hy hP hs := by
  intro f
  have hr := rational.fixed_divisor σ hW hτ f
  have hd := rational.degree_zero f
  have hcl := (principal_source τ _).mp ⟨_,rational.rep f⟩
  obtain ⟨g,hg,hg'⟩ := principal_pull hs hν hk σ hV hσ hτ' hq _ hr hd hcl
  have he := same_divisor hl hs hpord hlord
    ((full_iff _ _ _).mpr ⟨rational.rep f,hd⟩) hg
  have hgfix := H.fixed σ hW hV hτ hτ' hi hi' hc₁ hg'
  have hffix := G.fixed σ hW hW hτ hτ hi hi hc₂ (rational.fixed f)
  obtain ⟨t,ht,hfix,he'⟩ := align σ hW hV H.1 hg hffix hg' hgfix he
  exact ⟨t,ht,hfix,evaluated_pull H G hp hl hs hP (ne_zero_of_away (hy 0)) hY ht
    (rational.at_raw hP f) he'⟩

