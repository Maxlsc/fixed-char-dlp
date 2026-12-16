import Solutions.M05a_Frames
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]
open BinarySecant.Dual Matrix

variable [DecidableEq K] {E : CubicModel K}

theorem linear_exp (l : Mat K →ₗ[K] K) : ∃ a b c d : K, ∀ Z,
    l Z = a * Z 0 0 + b * Z 0 1 + c * Z 1 0 + d * Z 1 1 := by
  let f (i j : Fin 2) : Mat K := Matrix.single i j 1
  refine ⟨l (f 0 0),l (f 0 1),l (f 1 0),l (f 1 1),fun Z => ?_⟩
  have e : Z = Z 0 0 • f 0 0 + Z 0 1 • f 0 1 + Z 1 0 • f 1 0 + Z 1 1 • f 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f]
  conv => lhs; rw [e]
  simp only [map_add,map_smul,smul_eq_mul]; ring

theorem five (l : Mat K →ₗ[K] K) (S : Finset E.Point) (hs : 5 ≤ S.card)
    (hz : ∀ t ∈ S, l (lift4 t) = 0) : l = 0 := by
  classical
  obtain ⟨a,b,c,d,he⟩ := linear_exp l
  let T := S.erase 0
  let R := C a * X^2 + C b * X + C d
  let f (t : E.Point) := (pointX t).getD 0
  have hf {t} (ht : t ∈ T) : ∃ y, XY t (f t) y ∧ R.eval (f t) + c*y = 0 := by
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp ht
    obtain ⟨x,y,h⟩ := xy hn
    have e : f t = x := by simp [f,h.X]
    rw [e]
    refine ⟨y,h,?_⟩
    have z := hz t hm
    obtain ⟨_,rfl⟩ := h.repr
    simp [he,lift4] at z
    simp [R]; linear_combination z
  have ht : (a = 0 ∧ 4 ≤ T.card) ∨ 5 ≤ T.card := by
    by_cases ho : 0 ∈ S
    · exact .inl ⟨by simpa [he,lift4] using hz 0 ho,by unfold T; rw [Finset.card_erase_of_mem ho]; omega⟩
    · right; simpa [T,Finset.erase_eq_of_notMem ho] using hs
  have hc : c = 0 := by
    by_contra h
    let F := R^2 - C (c^2) * E.polynomial
    have hd : E.polynomial.natDegree = 3 := by unfold CubicModel.polynomial; compute_degree!
    have hd' : (C (c^2)*E.polynomial).natDegree = 3 := by rw [natDegree_C_mul (pow_ne_zero 2 h),hd]
    have hn : F ≠ 0 := by
      intro e
      have z := congrArg natDegree (sub_eq_zero.mp e)
      rw [natDegree_pow,hd'] at z
      omega
    have hcard : F.natDegree < T.card := by
      rcases ht with ⟨ha,ht⟩|ht
      · suffices F.natDegree ≤ 3 by omega
        simp only [F,R,ha,map_zero,zero_mul,zero_add,CubicModel.polynomial]
        compute_degree!
      · suffices F.natDegree ≤ 4 by omega
        unfold F R CubicModel.polynomial; compute_degree!
    have hinj : Set.InjOn f T := by
      intro t ht u hu he
      obtain ⟨y,hy,ey⟩ := hf ht
      obtain ⟨z,hz,ez⟩ := hf hu
      rw [he] at hy ey
      have : y = z := mul_left_cancel₀ h (by linear_combination ey-ez)
      subst z; exact hy.unique hz
    have le : (T.image f).card ≤ F.roots.toFinset.card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨t,hm,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y,hy,ey⟩ := hf hm
      rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
      simp only [F,eval_sub,eval_pow,eval_mul,eval_C,eq_neg_of_add_eq_zero_left ey]
      simp [CubicModel.polynomial,← hy.eq,mul_pow]
    rw [Finset.card_image_iff.mpr hinj] at le
    exact hcard.not_ge (le.trans (F.roots.toFinset_card_le.trans (card_roots' F)))
  have hr : R = 0 := by
    by_contra h
    have le := Finset.card_le_mul_card_image (f := f) T 2 (by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      have hsub : T.filter (fun u => f u = f t) ⊆ {t,-t} := by
        intro u hu
        obtain ⟨hm,he⟩ := Finset.mem_filter.mp hu
        obtain ⟨_,hy,_⟩ := hf ht
        obtain ⟨_,hz,_⟩ := hf hm
        simpa using (X_fiber t u).mp (by rw [hy.X,hz.X,he])
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp)))
    have le' : (T.image f).card ≤ R.roots.toFinset.card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨t,hm,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y,hy,ey⟩ := hf hm
      rw [Multiset.mem_toFinset,mem_roots h,IsRoot.def]
      simpa [hc] using ey
    have := le'.trans (R.roots.toFinset_card_le.trans (card_roots' R))
    rcases ht with ⟨ha,ht⟩|ht
    · have : R.natDegree ≤ 1 := by simp only [R,ha,map_zero,zero_mul,zero_add]; compute_degree!
      omega
    · have : R.natDegree ≤ 2 := by unfold R; compute_degree!
      omega
  have ha := congrArg (fun P : K[X] => P.coeff 2) hr
  have hb := congrArg (fun P : K[X] => P.coeff 1) hr
  have hd := congrArg (fun P : K[X] => P.coeff 0) hr
  simp [R,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at ha hb hd
  ext Z; simp [he,ha,hb,hc,hd]

variable {P : E.Point} {C : Chart E.Point K} (Z : E.Point)
  (F : Frame E P (fun t => C.u (t+Z)) (fun t => C.v (t+Z)))
include F in
theorem frame_five (l : Mat K →ₗ[K] K) (S : Finset E.Point) (hs : 5 ≤ S.card)
    (hz : ∀ t ∈ S, l (C.j t) = 0) : l = 0 := by
  classical
  have hh : 5 ≤ (S.image (fun t => t-Z)).card := by
    rw [Finset.card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he)]
    exact hs
  have e : l.comp F.F.toLinearMap = 0 := five _ _ hh (fun t ht => by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨a,ha,h⟩ := F.proj (u-Z)
    change l (F.F _) = _
    rw [h,sub_add_cancel,map_smul,show l (point (C.u u) (C.v u)) = 0 from hz u hu,smul_zero])
  ext Z
  obtain ⟨Y,rfl⟩ := F.F.surjective Z
  exact LinearMap.congr_fun e Y

include F in
theorem finiteZeros : C.FiniteZeros := by
  intro l hn
  by_contra h
  obtain ⟨S,hs,he⟩ := Set.Infinite.exists_subset_card_eq h 5
  exact hn (frame_five Z F l S he.ge (fun _ ht => hs ht))

