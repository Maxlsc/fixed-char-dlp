import Solutions.M05c_Gram
import Solutions.M05c_Base

namespace FixedDLP.Prove2Me.M05c
open FixedDLP
open FixedPrimeDLP (Word)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

open Matrix

namespace Generic

variable {l : ℕ} [NeZero l]
local notation "R" => ZMod l
local notation "S" => ZMod (l^2)
def lift (a : R) : S := a.val

theorem red_lift (a : R) : reduce l (lift a) = a := by
  rw [lift, map_natCast]
  exact ZMod.natCast_zmod_val a

def prodSum {Y : Type} [Fintype Y] (w : Y → S) (a b : Y → S) : S :=
  ∑ y, w y * a y * b y

theorem zero_modulus : (l:S)^2 = 0 := by
  have h : (l:S)^2 = ((l^2 : ℕ):S) := (Nat.cast_pow l 2).symm
  rw [h,ZMod.natCast_self]

theorem cross_rows
    {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (w h : Y → S) (M : I → Matrix Y X S)
    (d d' : I → R) (p p' : X → R)
    (hL : 1 < l)
    (hnorm : ∃ u : Sˣ, prodSum w h h = (l:S)*u.val)
    (hortho : ∀ i x, ∑ y, w y * M i y x * h y = 0)
    (hgram : ∀ i j x y,
      (∑ z, w z * M i z x * M j z y) =
        (∑ z, w z * M j z x * M i z y))
    (hrow : ∀ i, (M i).map (reduce l) *ᵥ p = d i • ((reduce l) ∘ h))
    (hrow' : ∀ i, (M i).map (reduce l) *ᵥ p' = d' i • ((reduce l) ∘ h)) :
    ∀ i j, d i*d' j=d j*d' i := by
  classical
  letI : Fact (1 < l^2) := ⟨by nlinarith⟩
  have hLne : (l:S) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,sq]
    intro hd
    have hlt : l < l*l := by nlinarith
    exact hlt.not_ge (Nat.le_of_dvd (by omega) hd)
  let u := Classical.choose hnorm
  have hn := Classical.choose_spec hnorm
  have hnormne : (l:S)*u.val ≠ 0 := by
    intro hz
    have he := congrArg (fun z : S => z * (u⁻¹).val) hz
    have : (l:S) = 0 := by simpa [mul_assoc,mul_comm,mul_left_comm] using he
    exact hLne this
  let lp := fun x => lift (p x)
  let lq := fun x => lift (p' x)
  let ld := fun i => lift (d i)
  let le := fun i => lift (d' i)
  let A (i : I) (y : Y) := ∑ x, M i y x * lp x
  let B (i : I) (y : Y) := ∑ x, M i y x * lq x
  have redA (i y) : reduce l (A i y) = (d i) * (reduce l (h y)) := by
    have hr := congrFun (hrow i) y
    simpa [A,lp,lift,Matrix.mulVec,Matrix.mulVecLin, dotProduct, Finset.mul_sum,
      ← Finset.sum_mul, map_sum, map_mul, red_lift, smul_eq_mul] using hr
  have redB (i y) : reduce l (B i y) = (d' i) * (reduce l (h y)) := by
    have hr := congrFun (hrow' i) y
    simpa [B,lq,lift,Matrix.mulVec,Matrix.mulVecLin,dotProduct,Finset.mul_sum,
      ← Finset.sum_mul,map_sum,map_mul,red_lift,smul_eq_mul] using hr
  let E (i : I) (y : Y) : S := Classical.choose ((kernel_dvd (l:=l) (A i y - ld i*h y)).1 (by
    rw [map_sub,redA,map_mul,red_lift]
    ring))
  let F (i : I) (y : Y) : S := Classical.choose ((kernel_dvd (l:=l) (B i y - le i*h y)).1 (by
    rw [map_sub,redB,map_mul,red_lift]
    ring))
  have eE i y : A i y - ld i*h y = (l:S)*E i y :=
    (Classical.choose_spec ((kernel_dvd (l:=l) (A i y-ld i*h y)).1 (by
      rw [map_sub,redA,map_mul,red_lift]; ring)))
  have eF i y : B i y - le i*h y = (l:S)*F i y :=
    (Classical.choose_spec ((kernel_dvd (l:=l) (B i y-le i*h y)).1 (by
      rw [map_sub,redB,map_mul,red_lift]; ring)))
  have cross (i j : I) :
      prodSum w (A i) (B j) + ld i*le j*prodSum w h h = 0 := by
    have hz : prodSum w (fun y => A i y-ld i*h y) (fun y => B j y-le j*h y) = 0 := by
      unfold prodSum
      calc
        _ = ∑ y, w y * ((l:S)*E i y) * ((l:S)*F j y) := by
          apply Fintype.sum_congr
          intro y
          simp only [eE,eF]
        _ = 0 := by
          have hh : (∑ y, w y * ((l:S)*E i y) * ((l:S)*F j y)) =
              (l:S)^2 * ∑ y, w y * E i y * F j y := by
            rw [Finset.mul_sum]
            apply Fintype.sum_congr
            intro y
            ring
          rw [hh,zero_modulus,zero_mul]
    have ox : ∑ y, w y * A i y * h y = 0 := by
      unfold A
      calc
        _ = ∑ y, ∑ x, (w y * M i y x * h y) * lp x := by
          apply Fintype.sum_congr
          intro y
          rw [Finset.mul_sum,Finset.sum_mul]
          apply Fintype.sum_congr
          intro x
          ring
        _ = ∑ x, lp x * (∑ y, w y * M i y x * h y) := by
          rw [Finset.sum_comm]
          apply Fintype.sum_congr
          intro x
          rw [Finset.mul_sum]
          apply Fintype.sum_congr
          intro y
          ring
        _ = 0 := by simp [hortho]
    have oy : ∑ y, w y * h y * B j y = 0 := by
      unfold B
      calc
        _ = ∑ y, ∑ x, (w y * h y * M j y x) * lq x := by
          apply Fintype.sum_congr
          intro y
          rw [Finset.mul_sum]
          apply Fintype.sum_congr
          intro x
          ring
        _ = ∑ x, lq x * (∑ y, w y * h y * M j y x) := by
          rw [Finset.sum_comm]
          apply Fintype.sum_congr
          intro x
          rw [Finset.mul_sum]
          apply Fintype.sum_congr
          intro y
          ring
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro x
          rw [show (∑ y, w y * h y * M j y x) = 0 by
            convert hortho j x using 1
            apply Fintype.sum_congr
            intro y
            ring]
          simp
    have ox' : ∑ y, w y * A i y * -(le j*h y) = 0 := by
      calc
        _ = ∑ y, -(le j) * (w y * A i y * h y) := by
          apply Fintype.sum_congr
          intro y
          ring
        _ = -(le j) * (∑ y, w y * A i y * h y) := by rw [← Finset.mul_sum]
        _ = 0 := by rw [ox]; simp
    have oy' : ∑ y, w y * -(ld i*h y) * B j y = 0 := by
      calc
        _ = ∑ y, -ld i * (w y * h y * B j y) := by
          apply Fintype.sum_congr
          intro y
          ring
        _ = -ld i * (∑ y, w y * h y * B j y) := by rw [← Finset.mul_sum]
        _ = 0 := by rw [oy]; simp
    unfold prodSum at *
    rw [show (fun y => A i y-ld i*h y) =
      fun y => A i y + -(ld i*h y) by funext; ring,
      show (fun y => B j y-le j*h y) =
      fun y => B j y + -(le j*h y) by funext; ring] at hz
    simp only [mul_add,add_mul,Finset.sum_add_distrib] at hz
    rw [ox',oy'] at hz
    have hc : ∑ y, w y * -(ld i*h y) * -(le j*h y) =
        ld i * le j * prodSum w h h := by
      calc
        _ = ∑ y, (ld i * le j) * (w y * h y * h y) := by
          apply Fintype.sum_congr
          intro y
          ring
        _ = ld i * le j * prodSum w h h := by
          unfold prodSum
          rw [Finset.mul_sum]
    rw [hc] at hz
    simpa [add_assoc,prodSum] using hz
  intro i j
  have symm : prodSum w (A i) (B j) = prodSum w (A j) (B i) := by
    have hh x y : Grid.entry w (M i) (M j) x y = Grid.entry w (M j) (M i) x y :=
      hgram i j x y
    simpa [prodSum,A,B,Grid.weighted,Matrix.mulVec,dotProduct] using
      (Grid.mixed hh lp lq)
  have z := cross i j
  have z' := cross j i
  rw [← symm,hn] at z'
  rw [hn] at z
  have hz : ((ld i*le j-ld j*le i)*(l:S))*u.val = 0 := by
    linear_combination z-z'
  have hmul : (l:S)*(ld i*le j-ld j*le i)=0 := by
    have he := congrArg (fun z : S => z * (u⁻¹).val) hz
    simpa [mul_assoc,mul_comm,mul_left_comm] using he
  have hr := kill_L (l:=l) (ld i*le j-ld j*le i) hmul
  have : reduce l (ld i*le j-ld j*le i) = d i*d' j-d j*d' i := by
    simp [ld,le,lift,map_sub,map_mul,red_lift]
  rw [this] at hr
  exact sub_eq_zero.mp hr
end Generic

end
end FixedDLP.Prove2Me.M05c

