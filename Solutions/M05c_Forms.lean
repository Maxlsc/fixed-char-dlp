import Solutions.M05c_Geometry

namespace FixedDLP.Prove2Me.M05c
open FixedDLP
open FixedPrimeDLP (Word)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

abbrev M (k : Type) := Matrix (Fin 2) (Fin 2) k

section
variable {k : Type} [Field k]

def ev (F : M k) (i j : Option k) :=
  ∑ a, ∑ b, p1Coordinates i a * F a b * p1Coordinates j b

theorem pol (F G : M k) : polarizedDet F G =
    F 0 0 * G 1 1 + F 1 1 * G 0 0 - F 0 1 * G 1 0 - F 1 0 * G 0 1 := by
  simp only [polarizedDet, Matrix.det_fin_two,Matrix.add_apply]
  ring

theorem pol_comm (F G : M k) : polarizedDet F G = polarizedDet G F := by
  rw [pol,pol]; ring

def perp (x : Option k) : Fin 2 → k := ![p1Coordinates x 1,-p1Coordinates x 0]

def rk (x y : Option k) : M k := Matrix.of fun i j => perp x i * perp y j

theorem normal (u : Fin 2 → k) (x : Option k) (hu : ∃ i, u i ≠ 0)
    (hx : ∑ i, p1Coordinates x i * u i = 0) : ∃ c : k, c ≠ 0 ∧ ∀ i, u i = c * perp x i := by
  obtain ⟨i,hi⟩ := hu
  cases x with
  | none =>
    simp [Fin.sum_univ_two,p1Coordinates] at hx
    refine ⟨-u 1,neg_ne_zero.mpr (by fin_cases i <;> simp_all),?_⟩
    intro j; fin_cases j <;> simp [perp,p1Coordinates,hx]
  | some x =>
    simp [Fin.sum_univ_two,p1Coordinates] at hx
    have hy : u 1 = -(x*u 0) := (eq_neg_of_add_eq_zero_right hx)
    refine ⟨u 0,fun h => ?_,?_⟩
    · fin_cases i <;> simp [hy,h] at hi
    intro j; fin_cases j <;> simp [perp,p1Coordinates,hy,mul_comm]

theorem rk_ev (x y i j : Option k) (c : k) (hc : c ≠ 0) :
    ev (c • rk x y) i j = 0 ↔ i = x ∨ j = y := by
  have aux (x i : Option k) :
      p1Coordinates i 0 * perp x 0 + p1Coordinates i 1 * perp x 1 = 0 ↔ i = x := by
    cases i <;> cases x <;> simp [perp,p1Coordinates,← sub_eq_add_neg,sub_eq_zero]
  have h : ev (c • rk x y) i j = c * ((p1Coordinates i 0 * perp x 0 + p1Coordinates i 1 * perp x 1) *
      (p1Coordinates j 0 * perp y 0 + p1Coordinates j 1 * perp y 1)) := by
    simp only [ev, Fin.sum_univ_two, rk, Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [h,mul_eq_zero,or_iff_right hc,mul_eq_zero,aux,aux]

theorem pol_rk (x y : Option k) (c : k) (F : M k) :
    polarizedDet (c • rk x y) F = c * ev F x y := by
  simp [pol,ev,Fin.sum_univ_two,rk,perp]
  ring

theorem ev_rk_sym (x y i j : Option k) : ev (rk x y) i j = ev (rk y x) j i := by
  simp only [ev, Fin.sum_univ_two, rk, Matrix.of_apply]
  ring

theorem ev_scale (F : M k) (c : k) (x y : Option k) :
    ev (c • F) x y = c * ev F x y := by
  simp only [ev,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul]
  ring

theorem unique_line (a b : k) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃! x : Option k, a * p1Coordinates x 0 + b * p1Coordinates x 1 = 0 := by
  by_cases ha : a = 0
  · have hb := h.resolve_left (not_not.mpr ha)
    refine ⟨none,by simp [p1Coordinates,ha],?_⟩
    intro x; cases x <;> simp [p1Coordinates,ha,hb]
  · refine ⟨some (-b / a),by simp [p1Coordinates,mul_div_cancel₀ _ ha],?_⟩
    intro x; cases x with
    | none => simp [p1Coordinates,ha]
    | some t =>
      simp [p1Coordinates,eq_div_iff ha,mul_comm t,eq_neg_iff_add_eq_zero]

theorem graph_row (F : M k) (h : F.det ≠ 0) (x : Option k) :
    ∃! y : Option k, ev F x y = 0 := by
  let a (i : Fin 2) := p1Coordinates x 0 * F 0 i + p1Coordinates x 1 * F 1 i
  have hn : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra! he
    apply h
    rw [Matrix.det_fin_two]
    cases x <;> simp [a,p1Coordinates] at he
    · rw [he.1,he.2]; ring
    · linear_combination F 0 0 * he.2 - F 0 1 * he.1
  have e (y) : ev F x y = a 0 * p1Coordinates y 0 + a 1 * p1Coordinates y 1 := by
    simp only [a,ev,Fin.sum_univ_two]; ring
  simp_rw [e]
  exact unique_line _ _ hn

theorem graph_col (F : M k) (h : F.det ≠ 0) (y : Option k) :
    ∃! x : Option k, ev F x y = 0 := by
  have e (x) : ev F x y = ev F.transpose y x := by
    simp only [ev,Fin.sum_univ_two,Matrix.transpose_apply]; ring
  simp_rw [e]
  exact graph_row _ (by rwa [Matrix.det_transpose]) _

end

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h} {G : CurvePackage I}
local notation "q" => auxiliaryQ p n
local notation "L" => roughPart p n
local notation "R" => ZMod (roughPart p n)
local notation "S" => ZMod (roughPart p n ^ 2)
local notation "K" => G.fiber.k
local notation "D₀" => Option G.fiber.k

variable (BP : BilinearQuarticPresentation G)
local notation "C" => BP.pres

def F (r : T0Nonzero G) (x : Option BP.pres.k2) : M K :=
  Matrix.of fun i j => ∑ l, BP.planeCoeffs r i j l * BP.segre x l

theorem invF (r : T0Nonzero G) (x) (hx : ¬ IsBoundary C x) :
    (F BP r x).det ≠ 0 := BP.interior_det_nonzero r x hx

def hit (P : QuarticCirclePresentation G) (r : T0Nonzero G) (D E : D₀) (x : Option P.k2) :=
  (P.planes r D E).evalSegre q x (x.map (· ^ q)) = 0

theorem hit_iff (r : T0Nonzero G) (D E : D₀) (x) :
    hit C r D E x ↔ ev (F BP r x) D E = 0 := by
  rw [hit,BP.plane_bilinear_eval,map_eq_zero]
  rfl

theorem tensor (r : T0Nonzero G) (t : T1 G) :
    ∃ c : K, c ≠ 0 ∧ F BP r (z C t) = c • rk (v C (t+r.val)) (v C (t-r.val)) := by
  obtain ⟨c,u,w,hc,hu,hw,du,dw,h⟩ := BP.boundary_tensor_factor r t
  obtain ⟨a,ha,ea⟩ := normal u _ hu ((du _).mp (v_spec C _))
  obtain ⟨b,hb,eb⟩ := normal w _ hw ((dw _).mp (v_spec C _))
  refine ⟨c*a*b,mul_ne_zero (mul_ne_zero hc ha) hb,?_⟩
  ext i j
  change (∑ l, BP.planeCoeffs r i j l * BP.segre (BP.pres.plus (BP.pres.twisted t)) l) = _
  rw [h,ea,eb,Matrix.smul_apply,smul_eq_mul,rk,Matrix.of_apply]
  ring

theorem hit_z (r : T0Nonzero G) (D E : D₀) (t : T1 G) :
    hit C r D E (z C t) ↔ D = v C (t+r.val) ∨ E = v C (t-r.val) := by
  obtain ⟨c,hc,e⟩ := tensor BP r t
  rw [hit_iff BP,e,rk_ev _ _ _ _ c hc]

theorem pol_z (r : T0Nonzero G) (t : T1 G) (H : M K) :
    polarizedDet (F BP r (z C t)) H = 0 ↔ ev H (v C (t+r.val)) (v C (t-r.val)) = 0 := by
  obtain ⟨c,hc,e⟩ := tensor BP r t
  rw [e,pol_rk,mul_eq_zero,or_iff_right hc]

theorem det_sym (r s : T0Nonzero G) (x y) :
    (F BP r x).det * (F BP s y).det = (F BP s x).det * (F BP r y).det := by
  obtain ⟨c,_,h⟩ := BP.det_proportional_on_quadric r s
  unfold F
  rw [h,h]; ring

end
end FixedDLP.Prove2Me.M05c
