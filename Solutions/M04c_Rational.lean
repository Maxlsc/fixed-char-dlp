import Solutions.M04c_Groups
namespace FixedDLP.Prove2Me.M04c
open FixedDLP FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K]

variable [NeZero (2 : K)] {E D : CubicModel K} {r a b s d e t u v w y z l c η : K}

omit [NeZero (2:K)] [DecidableEq K] in
lemma prime_linear {x : K} {g : K[X]} (h : g.eval x ≠ 0) : IsCoprime (X-C x) g :=
  (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)

lemma Frame.split (A : Frame E r a b) (hs : ∃ u, b = u^2) :
    (ascended a b).polynomial.Separable ∧ Nat.card (Tor (ascended a b).Point) = 4 ∧
    ∃ m n : K, (ascended a b).polynomial = (X-C 0)*(X-C m)*(X-C n) := by
  obtain ⟨u,hu⟩ := hs
  let m := a+2*u
  let n := a-2*u
  have he : (ascended a b).polynomial = (X-C 0)*(X-C m)*(X-C n) := by
    simp [CubicModel.polynomial,ascended,m,n,hu,map_ofNat]
    ring
  have hmn : m*n ≠ 0 := by
    rw [show m*n = a^2-4*b by unfold m n; rw [hu]; ring]
    exact A.disc
  obtain ⟨hm,hn⟩ := mul_ne_zero_iff.mp hmn
  have hd : m ≠ n := by
    have hu' : u ≠ 0 := fun h => A.nz (by rw [hu,h]; ring)
    rw [← sub_ne_zero,show m-n = 2^2*u by unfold m n; ring]
    exact mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) hu'
  refine ⟨?_,?_,m,n,he⟩
  · rw [he]
    exact (separable_X_sub_C.mul separable_X_sub_C
      (prime_linear (by simp [hm]))).mul separable_X_sub_C
        ((prime_linear (by simp [hn])).mul_left (prime_linear (by simp [sub_ne_zero.mpr hd])))
  let W := ascended a b
  have H (x : K) : W.curve.toAffine.Nonsingular x 0 ↔ x = 0 ∨ x = m ∨ x = n := by
    have hh := A.higher.ns x 0
    rw [← A.higher.ev,add_zero,he] at hh
    simpa [eq_comm (a := (0 : K)),or_assoc,sub_eq_zero] using hh
  have h0 := (H 0).mpr (Or.inl rfl)
  have hm' := (H m).mpr (Or.inr (Or.inl rfl))
  have hn' := (H n).mpr (Or.inr (Or.inr rfl))
  change Nat.card ↥{x : W.Point | 2 • x = 0} = 4
  have heq : {x : W.Point | 2 • x = 0} =
      {0, Point.some _ _ h0, Point.some _ _ hm', Point.some _ _ hn'} := by
    ext x
    cases x with
    | zero => simp [← Point.zero_def]
    | some x y h =>
      simp only [Set.mem_ofPred_eq, two_iff W h, Set.mem_insert_iff, Set.mem_singleton_iff,
        Point.some_ne_zero, false_or, Point.some.injEq]
      constructor
      · rintro rfl
        rcases (H x).mp h with h|h|h
        · exact .inl ⟨h,rfl⟩
        · exact .inr (.inl ⟨h,rfl⟩)
        · exact .inr (.inr ⟨h,rfl⟩)
      · rintro (h|h|h) <;> exact h.2
  rw [Nat.card_coe_set_eq, heq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_pair]
  all_goals simp [Ne.symm hm,Ne.symm hn,hd, Ne.symm (Point.some_ne_zero _)]

namespace Step
variable (S : Step E D r a b s e t d)
include S

lemma coords {P : E.Point} {x : K} (hp : pointX P = some x) (hx : x-r ≠ 0) :
    pointX (S.hom P) = some (fx a b d (x-r)+s) := by
  cases P with
  | zero => contradiction
  | some z y h =>
    obtain rfl := Option.some.inj hp
    obtain ⟨u,rfl⟩ : ∃ u, z = u+r := ⟨z-r,(sub_add_cancel _ _).symm⟩
    rw [add_sub_cancel_right] at hx ⊢
    change pointX (S.act (.some _ _ h)) = _
    rw [S.act_eq h hx]; rfl

lemma twist_coords (hη : η ≠ 0) {P : (E.twist η).Point} {x : K}
    (hp : twistX E η P = some x) (hx : x-r ≠ 0) :
    twistX D η ((S.twist hη).hom P) = some (fx a b d (x-r)+s) := by
  unfold twistX at hp ⊢
  obtain ⟨z,hz,hxz⟩ := Option.map_eq_some_iff.mp hp
  have he : z = x*η := (div_eq_iff hη).mp hxz
  have hn : z-η*r ≠ 0 := by
    rw [he, mul_comm x, ← mul_sub]
    exact mul_ne_zero hη hx
  rw [(S.twist hη).coords hz hn, Option.map_some, Option.some.injEq]
  rw [he, mul_comm x, ← mul_sub]
  have := S.scale
  unfold fx
  field_simp

/-- Put the horizontal coordinate in the form P₂(X)/(X-r). -/
def rational : RationalPointMap E D 2 where
  numerator := C (1/d^2)*X^2 + C ((a-2*r)/d^2+s)*X + C ((r^2-a*r+b)/d^2-s*r)
  denominator := X-C r
  coprime := by
    apply IsCoprime.symm
    apply prime_linear
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X]
    have hh := S.scale
    convert div_ne_zero S.src.nz (pow_ne_zero 2 hh) using 1
    ring
  rational_degree := by
    rw [natDegree_quadratic (div_ne_zero one_ne_zero (pow_ne_zero _ S.scale)), natDegree_X_sub_C]
    decide
  map := S.hom
  coordinates := by
    intro U x hp hx
    simp only [eval_sub,eval_X,eval_C] at hx
    rw [S.coords hp hx, Option.some.injEq]
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_sub]
    have := S.scale
    unfold fx
    field_simp
    ring
end Step

def lead (K : Type) [Field K] := 1/(2:K)^2
def mid (r a : K) := (-2*a-2*0)/2^2+r
def lastCoeff (r a b : K) := (0^2-(-2*a)*0+(a^2-4*b))/2^2-r*0

omit [DecidableEq K] in
lemma last_ne (A : Frame E r a b) : lastCoeff r a b ≠ 0 := by
  simpa [lastCoeff] using div_ne_zero A.disc (pow_ne_zero 2 (NeZero.ne (2:K)))

lemma dual_coord (A : Frame E r a b) (hη : η ≠ 0) (P : ((ascended a b).twist η).Point)
    (x : K) (hp : twistX (ascended a b) η P = some x)
    (hx : A.down.rational.denominator.eval x ≠ 0) :
    twistX E η ((A.down.twist hη).hom P) =
    some (A.down.rational.numerator.eval x / A.down.rational.denominator.eval x) := by
  change (X-C (0:K)).eval x ≠ 0 at hx
  simp only [eval_sub,eval_X,eval_C] at hx
  rw [A.down.twist_coords hη hp hx, Option.some.injEq]
  simp only [Step.rational, eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_sub,fx]
  simp only [sub_zero] at hx ⊢
  field_simp
  ring

end
end FixedDLP.Prove2Me.M04c
