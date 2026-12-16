import Solutions.M05c_Forms

namespace FixedDLP.Prove2Me.M05c
open FixedDLP
open FixedPrimeDLP (Word)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

section
variable {k k' : Type} [Field k] [Field k'] [Algebra k k']

theorem two_zeros (a b : k') (x y : Option k') (h : x ≠ y)
    (hx : a*p1Coordinates x 0 + b*p1Coordinates x 1 = 0)
    (hy : a*p1Coordinates y 0 + b*p1Coordinates y 1 = 0) :
    ∀ z, a*p1Coordinates z 0 + b*p1Coordinates z 1 = 0 := by
  by_cases e : a ≠ 0 ∨ b ≠ 0
  · exact (h ((unique_line a b e).unique hx hy)).elim
  push Not at e
  simp [e]

theorem row_all (H : HermitianPlane (k:=k) (k2:=k')) (d : ℕ) (x y z : Option k')
    (h : y ≠ z) (hy : H.evalSegre d x y = 0) (hz : H.evalSegre d x z = 0) :
    ∀ u, H.evalSegre d x u = 0 := by
  have e u : H.evalSegre d x u =
      (algebraMap k k' H.e * p1Coordinates x 0 + H.lambda ^ d * p1Coordinates x 1) *
        p1Coordinates u 0 +
      (H.lambda * p1Coordinates x 0 + algebraMap k k' H.f * p1Coordinates x 1) *
        p1Coordinates u 1 := by simp only [HermitianPlane.evalSegre]; ring
  simp_rw [e] at hy hz ⊢
  exact two_zeros _ _ _ _ h hy hz

theorem col_all (H : HermitianPlane (k:=k) (k2:=k')) (d : ℕ) (y x z : Option k')
    (h : x ≠ z) (hx : H.evalSegre d x y = 0) (hz : H.evalSegre d z y = 0) :
    ∀ u, H.evalSegre d u y = 0 := by
  have e u : H.evalSegre d u y =
      (algebraMap k k' H.e * p1Coordinates y 0 + H.lambda * p1Coordinates y 1) *
        p1Coordinates u 0 +
      (H.lambda ^ d * p1Coordinates y 0 + algebraMap k k' H.f * p1Coordinates y 1) *
        p1Coordinates u 1 := by simp only [HermitianPlane.evalSegre]; ring
  simp_rw [e] at hx hz ⊢
  exact two_zeros _ _ _ _ h hx hz

theorem not_all (H : HermitianPlane (k:=k) (k2:=k')) (d : ℕ)
    (hne : H.polynomial d ≠ 0) (ha : ∀ u v, H.evalSegre d u v = 0) : False := by
  have a := ha none none
  have b := ha none (some 0)
  have c := ha (some 0) none
  have e := ha (some 0) (some 0)
  simp [HermitianPlane.evalSegre,p1Coordinates] at a b c e
  apply hne
  simp [HermitianPlane.polynomial,a,c,e,b]

end

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h} {G : CurvePackage I}
local notation "q" => auxiliaryQ p n
local notation "L" => roughPart p n
local notation "R" => ZMod (roughPart p n)
local notation "S" => ZMod (roughPart p n ^ 2)
local notation "K" => G.fiber.k
local notation "D₀" => Option G.fiber.k

variable (C : QuarticCirclePresentation G)
local notation "B" => C.twisted G.core.b
local notation "A" => C.rational G.core.Rstar

theorem q_inj : Function.Injective (fun x : Option C.k2 => x.map (· ^ q)) := by
  have he (x : C.k2) : (x ^ q) ^ q = x := by
    rw [← pow_mul,← sq,← C.cardinality,FiniteField.pow_card]
  apply Function.Involutive.injective
  intro x
  cases x <;> simp [he]

theorem conjugate (x : Gamma C) :
    C.minus (C.sigma x) = (C.plus x).map (· ^ q) := by
  apply q_inj C
  have he (y : C.k2) : (y ^ q) ^ q = y := by
    rw [← pow_mul,← sq,← C.cardinality,FiniteField.pow_card]
  change (C.minus _).map _ = _
  rw [← C.descent,C.involution]
  cases C.plus x <;> simp [he]

def loc (r : T0Nonzero G) (t : Trace C) := C.plus (t.val - C.twisted r.val)

theorem no_sum (r : T0Nonzero G) (t u : Trace C) :
    u.val - C.twisted r.val ≠ B + A - (t.val - C.twisted r.val) := by
  intro e
  have e' := congrArg C.sigma e
  rw [map_sub,map_sub,map_add,map_sub,C.twisted_fixed,anti,C.twisted_fixed] at e'
  have hz : (r.val+r.val)+(r.val+r.val)=0 := by
    apply C.twisted_injective
    rw [map_add,map_add,map_zero]
    calc
      _ = ((B+A-(t.val-C.twisted r.val)) + (B + -A - (C.sigma t.val-C.twisted r.val))) -
          ((u.val-C.twisted r.val)+(C.sigma u.val-C.twisted r.val)) +
          (t.val+C.sigma t.val) + (u.val+C.sigma u.val) - (B+B) := by abel
      _ = _ := by rw [← e,← e',t.property,u.property]; abel
  have h0 := (twoImage (T1 G)).zero_mem
  have h := odd_inj G.core.T0_odd ((twoImage _).add_mem r.property.1 r.property.1) h0
    (hz.trans (zero_add _).symm)
  exact r.property.2 (odd_inj G.core.T0_odd r.property.1 h0 (h.trans (zero_add _).symm))

theorem loc_inj (r : T0Nonzero G) : Function.Injective (loc C r) := by
  intro t s he
  exact Subtype.ext (sub_left_injective (((C.plus_fibers _ _).mp he).resolve_right
    (no_sum C r t s))).symm

/-- Two points of the plane section give the vertical ruling. Applying the
involution gives the horizontal ruling through the same rational point. -/
theorem special_hit (r : T0Nonzero G) (t : Trace C) (x) :
    hit C r (tv C t) (tv C (shift C t)) x ↔ x = loc C r t := by
  let H := C.planes r (tv C t) (tv C (shift C t))
  let u := t.val - C.twisted r.val
  let w := C.sigma (t.val - A) + C.twisted r.val
  have ew : w = B + A - u := by
    unfold w u
    rw [map_sub,anti]
    have ht : C.sigma t.val = B - t.val := by rw [eq_sub_iff_add_eq,add_comm,t.property]
    rw [ht]; abel
  have huv : u ≠ w := by rw [ew]; exact no_sum C r t t
  have he : C.plus u = C.plus w := (C.plus_fibers _ _).mpr (.inr ew)
  have he' : C.minus (C.sigma u) = C.minus (C.sigma w) := by rw [conjugate,conjugate,he]
  have hn : C.minus u ≠ C.minus w :=
    fun e => huv (C.quartic_embedding (Prod.ext he e))
  have hn' : C.plus (C.sigma u) ≠ C.plus (C.sigma w) :=
    fun e => huv (C.involution.injective (C.quartic_embedding (Prod.ext e he')))
  have hs (y) (hy : y = u ∨ y = w ∨ y = C.sigma u ∨ y = C.sigma w) :
      H.evalSegre q (C.plus y) (C.minus y) = 0 := by
    unfold H
    rw [C.plane_section,tv_spec,tv_spec]
    change y ∈ Multiset.map _ {t.val,C.sigma t.val} +
      Multiset.map _ {t.val-A,C.sigma (t.val-A)}
    rcases hy with rfl|rfl|rfl|rfl <;>
      simp [u,w,C.twisted_fixed,C.involution _]
  have hv := row_all H q (C.plus u) _ _ hn (hs u (.inl rfl))
    (by rw [he]; exact hs w (.inr (.inl rfl)))
  have hh := col_all H q (C.minus (C.sigma u)) _ _ hn' (hs _ (.inr (.inr (.inl rfl))))
    (by rw [he']; exact hs _ (.inr (.inr (.inr rfl))))
  rw [conjugate] at hh
  change H.evalSegre q x (x.map (· ^ q)) = 0 ↔ x = C.plus u
  constructor
  · intro hx
    by_contra hne
    have hrow := row_all H q x _ _ ((q_inj C).ne hne) hx (hh x)
    exact not_all H q (C.plane_nonzero _ _ _)
      (fun i j => col_all H q j _ _ hne (hrow j) (hv j) i)
  · rintro rfl
    exact hv _

end
end FixedDLP.Prove2Me.M05c

