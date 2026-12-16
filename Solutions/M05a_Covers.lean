import Solutions.M05a_Dual
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]
open BinarySecant.Dual Matrix

variable [DecidableEq K] {E : CubicModel K} [E.curve.IsElliptic] {P : E.Point} {a b : K}

theorem XY.pencil_lift (hp : XY P a b) (m x : K)
    (hx : x^2 + (a+E.a2-m^2)*x + (a^2+E.a2*a+E.a1+m^2*a+2*m*b) = 0) :
    ∃ U, XY U x (m*(x-a)-b) ∧ pen P U = some m := by
  have eq : E.curve.toAffine.Equation x (m*(x-a)-b) := by
    rw [equation_iff]; simp [CubicModel.curve]
    linear_combination hp.eq - (x-a)*hx
  have ht : XY (Point.mk eq) x (m*(x-a)-b) := ⟨rfl,rfl⟩
  refine ⟨_,ht,(pen_some hp ht).mpr ⟨by ring,?_⟩⟩
  linear_combination -hx

theorem pen_onto [IsAlgClosed K] (h : (2:K) ≠ 0) (hp : P ≠ 0) :
    Function.Surjective (pen P) := by
  obtain ⟨a,b,ht⟩ := xy hp
  rintro (_|m)
  · exact ⟨0,(pen_none _ _).mpr (.inl rfl)⟩
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq
    ((a+E.a2-m^2)^2 - 4*(a^2+E.a2*a+E.a1+m^2*a+2*m*b)) (by decide : 0 < 2)
  obtain ⟨U,_,he⟩ := ht.pencil_lift m ((d-(a+E.a2-m^2))/2) (by
    field_simp; linear_combination hd)
  exact ⟨U,he⟩

theorem pen_half [IsAlgClosed K] (ht : XY P a 0) :
    ∃ U : E.Point, U+U=P := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq
    (3*a^2 + 2*E.a2*a + E.a1) (by decide : 0 < 2)
  obtain ⟨m,hm⟩ := IsAlgClosed.exists_pow_nat_eq
    (3*a+E.a2+2*d) (by decide : 0 < 2)
  obtain ⟨U,hu,he⟩ := ht.pencil_lift m (a+d) (by rw [hm]; linear_combination -hd)
  have g := (pen_sub ht hu he).neg
  rw [neg_sub,hm,show 3*a+E.a2+2*d-E.a2-(a+d)-a = a+d by ring,sub_self,mul_zero,sub_zero,neg_neg] at g
  exact ⟨_,eq_sub_iff_add_eq.mp (hu.unique g)⟩

def mid (u : K) (P U : E.Point) := (pen P U).map (fun z => u*z)

theorem mid_onto [Fintype k] [Fintype K] [Algebra k K]
    (hc : Fintype.card K = Fintype.card k ^ 2) (h : (2:K) ≠ 0) (ht : XY P a 0)
    (ha : fr k K a = a) (h₂ : fr k K E.a2 = E.a2) (h₁ : fr k K E.a1 = E.a1)
    {u : K} (hu : u ≠ 0) (hu' : fr k K u = -u)
    (D : Option k) : ∃ U, mid u P U = D.map (algebraMap k K) := by
  cases D with
  | none => exact ⟨0,by rw [mid,(pen_none _ _).mpr (.inl rfl)]; rfl⟩
  | some y =>
    let m := algebraMap k K y / u
    have hm : fr k K (m^2) = m^2 := by simp only [m,map_pow,map_div₀,fr_base,hu',div_neg,neg_sq]
    obtain ⟨d,hd⟩ := square_fixed h hc ((a+E.a2-m^2)^2-4*(a^2+E.a2*a+E.a1+m^2*a))
      (by simp only [map_sub,map_add,map_mul,hm,map_pow,ha,h₂,h₁,map_ofNat])
    obtain ⟨U,_,he⟩ := ht.pencil_lift m ((d-(a+E.a2-m^2))/2) (by
      field_simp; linear_combination hd)
    exact ⟨U,by simp [mid,he,m,hu,mul_div_cancel₀]⟩

def chart (u : K) (hu : u ≠ 0) (b A c : E.Point) : Chart E.Point K where
  b := b
  A := A
  u t := pen (b+A-c-c) (t-c)
  v t := pen (b+A-c-c) (t+A-c)
  h := mid u b
  plus t w := by
    rw [pen_fiber,sub_left_inj,show t-c+(w-c) = t+w-c-c by abel,sub_left_inj,sub_left_inj]
  minus t w := by
    rw [pen_fiber,sub_left_inj,add_left_inj,show t+A-c+(w+A-c) = t+w+A+A-c-c by abel,
      sub_left_inj,sub_left_inj,add_left_inj,← eq_sub_iff_add_eq]
  middle t w := by
    rw [mid,mid,(Option.map_injective (mul_right_injective₀ hu)).eq_iff,pen_fiber]

theorem mid_frame (h : (2:K) ≠ 0) {u : K} (hu : u ≠ 0)
    {r b Z : E.Point} (hb : b ≠ 0) (hz : Z+Z = b) (hr : 4 • r ≠ 0) :
    Nonempty (Frame E (-(r+r)) (fun t => mid u b (t+Z+r)) (fun t => mid u b (t+Z-r))) := by
  have hp : -(r+r) ≠ - (-(r+r)) := by
    rw [ne_eq,neg_inj,← add_eq_zero_iff_eq_neg]
    exact fun e => hr (by rw [show (4:ℕ) • r = r+r+(r+r) by abel,e])
  obtain ⟨M⟩ := translate_frame h hp (H := -Z-r) (W := -Z+r) hb
    (by rw [← hz]; abel) (by rw [← hz]; abel)
  let R : Mat K := !![u,0;0,1]
  have nz : IsUnit R.det := by simp [R,det_fin_two,hu]
  let L := LinearMap.mulLeftRight K (R,R)
  have e (X) : L X = R * X * R := rfl
  have hi : Function.Injective L := by
    intro X Y eq
    have g := congrArg (fun Z => R⁻¹ * Z * R⁻¹) eq
    simpa only [e,← Matrix.mul_assoc,nonsing_inv_mul R nz,one_mul,Matrix.mul_assoc _ R R⁻¹,
      mul_nonsing_inv R nz,mul_one] using g
  let F := LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨⟨M.F.trans F,M.a,M.x,u*u*M.c,mul_ne_zero (mul_ne_zero hu hu) M.nz,fun X => ?_,fun t => ?_⟩⟩
  · change (L (M.F X)).det = _
    rw [e,det_mul,det_mul,M.det,show R.det = u by simp [R,det_fin_two]]; ring
  obtain ⟨a,ha,ea⟩ := M.proj t
  have hh (x y : Option K) : ∃ s : K, s ≠ 0 ∧ L (point x y) =
      s • point (x.map (u*·)) (y.map (u*·)) := by
    cases x <;> cases y
    case' none.none => refine ⟨_,mul_ne_zero hu hu,?_⟩
    case' none.some => refine ⟨_,hu,?_⟩
    case' some.none => refine ⟨_,hu,?_⟩
    case' some.some => refine ⟨_,one_ne_zero,?_⟩
    all_goals ext i j; fin_cases i <;> fin_cases j <;>
      simp [e,point,seg,vector,R,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [show t-(-Z-r) = t+Z+r by abel,show t-(-Z+r) = t+Z-r by abel] at ea
  obtain ⟨s,hs,es⟩ := hh (pen b (t+Z+r)) (pen b (t+Z-r))
  refine ⟨_,mul_ne_zero ha hs,?_⟩
  change L (M.F _) = _
  rw [ea,map_smul,es,smul_smul]; rfl

