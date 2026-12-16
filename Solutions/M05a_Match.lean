import Solutions.M05a_Rulings
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]
open BinarySecant.Dual Matrix

def PropMat (X Y : Mat K) := ∃ c : K, c ≠ 0 ∧ X = c • Y

private def quad (a b c : K) : Option K → K
  | none => a
  | some x => a*x^2 + b*x + c

private theorem quad3 {a b c : K} {i j k : Option K}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : quad a b c i = 0) (hj : quad a b c j = 0) (hk : quad a b c k = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have sl {x y : K} (hn : x ≠ y) (hx : quad a b c (some x) = 0)
      (hy : quad a b c (some y) = 0) : b = -a*(x+y) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    simp only [quad] at hx hy
    linear_combination hx-hy
  have inf {x y : K} (hn : x ≠ y) (ha : quad a b c none = 0)
      (hx : quad a b c (some x) = 0) (hy : quad a b c (some y) = 0) :
      a = 0 ∧ b = 0 ∧ c = 0 := by
    change a = 0 at ha
    have hb := sl hn hx hy
    simp [ha] at hb
    exact ⟨ha,hb,by simpa [quad,ha,hb] using hx⟩
  cases i <;> cases j <;> cases k <;> simp only [ne_eq,Option.some.injEq] at hij hik hjk
  all_goals try contradiction
  · exact inf hjk hi hj hk
  · exact inf hik hj hi hk
  · exact inf hij hk hi hj
  · have h₁ := sl hij hi hj
    have h₂ := sl hik hi hk
    have ha : a = 0 := by
      by_contra hne
      exact hjk (add_left_cancel (mul_left_cancel₀ (neg_ne_zero.mpr hne) (h₁.symm.trans h₂)))
    simp [ha] at h₁
    exact ⟨ha,h₁,by simpa [quad,ha,h₁] using hi⟩

theorem similar3 {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0) {i j k : Option K}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∃ l, bil i l X = 0 ∧ bil i l Y = 0)
    (hj : ∃ l, bil j l X = 0 ∧ bil j l Y = 0)
    (hk : ∃ l, bil k l X = 0 ∧ bil k l Y = 0) : PropMat X Y := by
  let Z := X * Y.adjugate
  have zero {x : Option K} (h : ∃ l, bil x l X = 0 ∧ bil x l Y = 0) :
      quad (Z 0 1) (Z 1 1-Z 0 0) (-Z 1 0) x = 0 := by
    obtain ⟨l,h₁,h₂⟩ := h
    cases x <;> cases l <;>
      simp [quad,Z,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,bil,p1Coordinates] at h₁ h₂ ⊢
    · linear_combination -Y 0 1*h₁ + X 0 1*h₂
    · linear_combination Y 0 0*h₁ - X 0 0*h₂
    · rename_i x
      linear_combination -(x*Y 0 1+Y 1 1)*h₁ + (x*X 0 1+X 1 1)*h₂
    · rename_i x y
      linear_combination (x*Y 0 0+Y 1 0)*h₁ - (x*X 0 0+X 1 0)*h₂
  obtain ⟨h₁,h₂,h₃⟩ := quad3 hij hik hjk (zero hi) (zero hj) (zero hk)
  have e : Z = Z 0 0 • (1 : Mat K) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h₁,sub_eq_zero.mp h₂,neg_eq_zero.mp h₃]
  have g : Y.det • X = Z 0 0 • Y := by
    calc
      _ = Z * Y := by unfold Z; rw [Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,mul_one]
      _ = _ := by conv => lhs; rw [e,Matrix.smul_mul,one_mul]
  have n : Z 0 0 ≠ 0 := by
    intro h
    rw [h,zero_smul] at g
    exact hx (by rw [(smul_eq_zero.mp g).resolve_left hy,det_zero])
  exact ⟨_,mul_ne_zero (inv_ne_zero hy) n,by rw [mul_smul,← g,inv_smul_smul₀ hy]⟩

open BinarySecant.Geo
variable {G : Type} [AddCommGroup G] {B : Pencil G (Option K)}
  {r s : G} {x y : Option K} {X Y : Mat K}

theorem match_iff (hr : B.σ r = r) (hs : B.σ s = s)
    (hr4 : 4 • r ≠ 0) (hs4 : 4 • s ≠ 0) (hd : 2 • (r-s) ≠ 0) (ha : 2 • (r+s) ≠ 0)
    (hx : B.Rational x) (hy : B.Rational y)
    {v : G → Option K} (hv : ∀ a b, v a = v b ↔ a = b ∨ a+b = B.b)
    (hnt : ∀ t, B.norm t → t+t ≠ B.b)
    (hf : ∀ t, bil (v t) (v (t-B.A)) X = 0 ↔ B.seen r x t)
    (hg : ∀ t, bil (v t) (v (t-B.A)) Y = 0 ↔ B.seen s y t)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    PropMat X Y ↔ ∃ t, B.norm t ∧ x = B.f (t-s) ∧ y = B.f (t-r) := by
  constructor
  · rintro ⟨c,hc,e⟩
    exact (Pencil.matching hr hs hr4 hs4 hd ha hx hy (fun t => by
      rw [← hf,← hg,e,map_smul,smul_eq_mul,mul_eq_zero,or_iff_right hc])).exists
  · rintro ⟨t,ht,hx',hy'⟩
    obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ :=
      Pencil.three_directions hr hs hr4 hs4 hd hx hy hv ht (hnt t ht) hx' hy'
    have aux (u : G) (hu : B.seen r x u ∧ B.seen s y u) :
        ∃ l, bil (v u) l X = 0 ∧ bil (v u) l Y = 0 :=
      ⟨_,(hf u).mpr hu.1,(hg u).mpr hu.2⟩
    exact similar3 hX hY hij hik hjk (aux i hi) (aux j hj) (aux k hk)

