import Solutions.M05a_Lift
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP BinarySecant.Dual Matrix
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {k K L : Type} [Field k] [Field K] [Field L] [Fintype k] [Fintype K]
  [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

/-- The four coordinates dual to the Hermitian matrix basis. -/
def parts (v : L) (Z : Mat L) : Fin 4 → L :=
  ![Z 0 0, (Z 0 1 + Z 1 0)/2, (Z 0 1 - Z 1 0)/(2*v), Z 1 1]

def form (v : L) (c : Fin 4 → k) : Mat L →ₗ[L] L where
  toFun Z := ∑ i, algebraMap k L (c i) * parts v Z i
  map_add' X Y := by simp [Fin.sum_univ_four,parts]; ring
  map_smul' a X := by simp [Fin.sum_univ_four,parts]; ring

abbrev upGrid (k L : Type) [Field k] [Fintype k] [Field L] [Algebra k L] [Algebra K L]
    (x : Option K) := grid k (x.map (algebraMap K L))

theorem grid_stable (hc : Fintype.card K = Fintype.card k ^ 2) (x : Option K) :
    ((x.map (algebraMap K L)).map (fr k L)).map (fr k L) = x.map (algebraMap K L) := by
  rw [fr_opt,fr_opt]
  cases x <;> simp only [Option.map_none,Option.map_some,fr2 hc]

theorem fixed_scalar {x : L} (hx : fr k L x = x) : ∃ a, algebraMap k L a = x :=
  (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := k) x).mp hx

variable {u : K}

theorem segre_coords (hc : Fintype.card K = Fintype.card k ^ 2) (hf : fr k K u = -u) :
    ∃ s : Option K → Fin 4 → k, (∀ x, ∃ i, s x i ≠ 0) ∧
    ∀ (c : Fin 4 → k) x, form (algebraMap K L u) c (upGrid k L x) =
      algebraMap k L (∑ i, c i * s x i) := by
  have h (x : Option K) (i : Fin 4) :
      ∃ a, algebraMap k L a = parts (algebraMap K L u) (upGrid k L x) i := by
    apply fixed_scalar
    have g₂ (a b c d : L) : ![a,b,c,d] 2 = c := rfl
    have g₃ (a b c d : L) : ![a,b,c,d] 3 = d := rfl
    cases x <;> fin_cases i <;>
      simp only [parts,upGrid,grid,point,seg,vector,Option.map_none,Option.map_some,
        cons_val_zero,cons_val_one,g₂,g₃,of_apply,Fin.reduceFinMk,
        map_mul,map_div₀,map_add,map_sub,fr_ext,fr2 hc,hf,map_neg,mul_neg,div_neg,map_ofNat,map_zero,map_one] <;> ring
  choose s hs using h
  refine ⟨s,fun x => ?_,fun c x => ?_⟩
  · cases x with
    | none =>
      refine ⟨0,fun e => ?_⟩
      have g := hs none 0
      simp [e,parts,upGrid,grid,point,seg,vector] at g
    | some z =>
      refine ⟨3,fun e => ?_⟩
      have g := hs (some z) 3
      simp [e,parts,upGrid,grid,point,seg,vector] at g
  · simp [form,hs]

/-- Evaluating at infinity, zero, one and u suffices to descend a linear form. -/
theorem descend_form (h2 : (2:L) ≠ 0) (hu : u ≠ 0) (hf : fr k K u = -u)
    (l : Mat L →ₗ[L] L) (hl : ∀ x : Option K, fr k L (l (upGrid k L x)) = l (upGrid k L x)) :
    ∃ c : Fin 4 → k, l = form (algebraMap K L u) c := by
  classical
  obtain ⟨a,b,c,d,e⟩ := linear_exp l
  let v := algebraMap K L u
  have hv : v ≠ 0 := (_root_.map_ne_zero _).mpr hu
  have fv : fr k L v = -v := by unfold v; rw [fr_ext,hf,map_neg]
  have fa := hl none
  have fd := hl (some 0)
  have fp := hl (some 1)
  have fq := hl (some u)
  simp only [upGrid,grid,point,seg,vector,e,Option.map_none,Option.map_some,of_apply,
    cons_val_zero,cons_val_one,map_zero,map_one,mul_zero,mul_one,one_mul,
    add_zero,zero_add,fr_ext,hf,map_neg,map_add,map_mul] at fa fd fp fq
  have fbc : fr k L b + fr k L c = b+c := by linear_combination fp - fa - fd
  have fuv : fr k L (v * (b-c)) = v * (b-c) := by
    rw [map_mul,fv,map_sub]
    dsimp [v]
    linear_combination fq + (algebraMap K L u)^2 * fa - fd
  obtain ⟨A,hA⟩ := fixed_scalar fa
  obtain ⟨D,hD⟩ := fixed_scalar fd
  obtain ⟨P,hP⟩ := fixed_scalar (show fr k L (b+c) = b+c by rw [map_add,fbc])
  obtain ⟨Q,hQ⟩ := fixed_scalar fuv
  refine ⟨![A,P,Q,D],?_⟩
  apply LinearMap.ext
  intro Z
  rw [e]
  simp [form,parts,Fin.sum_univ_four,hA,hD,hP,hQ]
  change _ = _ + _ * (_ / (2*v))
  field_simp
  ring

def hermitian (u : K) (c : Fin 4 → k) : HermitianPlane (k := k) (k2 := K) :=
  ⟨c 0,c 3,(algebraMap k K (c 1) + algebraMap k K (c 2) / u)/2⟩

theorem hermitian_eval (hf : fr k K u = -u) (c : Fin 4 → k) (x y : Option K) :
    algebraMap K L ((hermitian u c).evalSegre (Fintype.card k) x y) =
    form (algebraMap K L u) c (point (x.map (algebraMap K L)) (y.map (algebraMap K L))) := by
  have h : (hermitian u c).lambda ^ Fintype.card k =
      (algebraMap k K (c 1) + algebraMap k K (c 2) / (-u))/2 := by
    change fr k K (hermitian u c).lambda = _
    simp only [hermitian,map_div₀,map_add,fr_base,hf,map_ofNat]
  unfold HermitianPlane.evalSegre
  rw [h]
  cases x <;> cases y <;>
    simp [hermitian,p1Coordinates,form,Fin.sum_univ_four,parts,point,seg,vector,
      IsScalarTower.algebraMap_apply k K L,map_ofNat] <;> ring

open Polynomial in
theorem hermitian_ne (h2 : (2:K) ≠ 0) (hu : u ≠ 0) (hf : fr k K u = -u)
    {c : Fin 4 → k} (hn : form (algebraMap K L u) c ≠ 0) :
    (hermitian u c |>.polynomial (Fintype.card k)) ≠ 0 := by
  intro e
  let q := Fintype.card k
  have hq : 1 < q := Fintype.one_lt_card
  have h (n : ℕ) := congrArg (fun P : K[X] => P.coeff n) e
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (q+1)
  have eq : Fintype.card k = q := rfl
  simp only [HermitianPlane.polynomial,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,
    coeff_zero,eq] at h₀ h₁ h₂
  simp [show 0 ≠ q by omega,show 1 ≠ q by omega,show q ≠ 0 by omega,hermitian,h2] at h₀ h₁ h₂
  have h' := congrArg (fr k K) h₁
  simp only [map_add,fr_base,map_div₀,hf,map_zero,div_neg] at h'
  have hb : algebraMap k K (c 1) = 0 := by
    field_simp at h₁ h'
    apply mul_left_cancel₀ (mul_ne_zero h2 hu)
    linear_combination h₁ + h'
  have hc : algebraMap k K (c 2) = 0 := by
    field_simp at h₁ h'
    apply mul_left_cancel₀ h2
    linear_combination h₁ - h'
  have hc' : c = 0 := by
    funext i
    fin_cases i
    · exact h₂
    · exact (map_eq_zero_iff _ (algebraMap k K).injective).mp hb
    · exact (map_eq_zero_iff _ (algebraMap k K).injective).mp hc
    · exact h₀
  apply hn
  rw [hc']
  apply LinearMap.ext
  intro Z
  simp [form]

theorem descend_scale {ι : Type} (i : k →+* L) (X Y : ι → k)
    {a : L} (ha : a ≠ 0) (h : ∀ t, i (X t) = a * i (Y t)) :
    ∃ c : k, c ≠ 0 ∧ ∀ t, X t = c * Y t := by
  by_cases hY : ∀ t, Y t = 0
  · refine ⟨1,one_ne_zero,fun t => i.injective ?_⟩
    rw [h,hY,map_zero,mul_zero,one_mul,map_zero]
  push Not at hY
  obtain ⟨t,ht⟩ := hY
  have e : i (X t / Y t) = a := by
    rw [map_div₀,h,mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).mpr ht)]
  refine ⟨X t / Y t,fun h => ha (by rw [← e,h,map_zero]),fun s => i.injective ?_⟩
  rw [h,map_mul,e]

theorem prop_map (i : k →+* L) (X Y : Mat k) :
    PropMat (X.map i) (Y.map i) ↔ PropMat X Y := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨c,hc,h'⟩ := descend_scale i (fun t : Fin 2 × Fin 2 => X t.1 t.2)
      (fun t => Y t.1 t.2) ha (fun t => congrFun (congrFun h t.1) t.2)
    exact ⟨c,hc,Matrix.ext fun j l => h' (j,l)⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨i a,(_root_.map_ne_zero _).mpr ha,by ext; simp⟩

theorem line_map (i : k →+* L) (x : Option k) (j : Fin 2) :
    line (x.map i) j = i (line x j) := by
  cases x <;> fin_cases j <;> simp [line,p1Coordinates]

theorem bil_map (i : k →+* L) (x y : Option k) (Z : Mat k) :
    bil (x.map i) (y.map i) (Z.map i) = i (bil x y Z) := by
  cases x <;> cases y <;> simp [bil,Fin.sum_univ_two,p1Coordinates]

def entry (i j : Fin 2) : Mat L →ₗ[L] L where
  toFun Z := Z i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tensor (s : Option K → Fin 4 → k) (c : Fin 2 → Fin 2 → Fin 4 → k) (x : Option K) :
    Mat k := Matrix.of fun i j => ∑ l, c i j l * s x l

structure Row (k K L : Type) [Field k] [Field K] [Field L] [Fintype k]
    [Algebra k K] [Algebra K L] [Algebra k L]
    (s : Option K → Fin 4 → k) (F : Mat L ≃ₗ[L] Mat L) where
  coeff : Fin 2 → Fin 2 → Fin 4 → k
  plane : Option k → Option k → HermitianPlane (k := k) (k2 := K)
  nz : ∀ d e, (plane d e |>.polynomial (Fintype.card k)) ≠ 0
  eval : ∀ d e x y, algebraMap K L ((plane d e).evalSegre (Fintype.card k) x y) =
    bil (d.map (algebraMap k L)) (e.map (algebraMap k L))
      (F (point (x.map (algebraMap K L)) (y.map (algebraMap K L))))
  mat : ∀ x, F (upGrid k L x) = (tensor s coeff x).map (algebraMap k L)

theorem make_row (h2 : (2:K) ≠ 0) (hu : u ≠ 0) (hf : fr k K u = -u)
    {s : Option K → Fin 4 → k} (hs : ∀ (c : Fin 4 → k) x,
      form (algebraMap K L u) c (upGrid k L x) = algebraMap k L (∑ i, c i * s x i))
    (F : Mat L ≃ₗ[L] Mat L)
    (fix : ∀ x : Option K, ∀ i j, fr k L (F (upGrid k L x) i j) = F (upGrid k L x) i j) :
    Nonempty (Row k K L s F) := by
  have h₂ : (2:L) ≠ 0 := by simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap K L)).mpr h2
  have h (i j : Fin 2) := descend_form h₂ hu hf ((entry i j).comp F.toLinearMap)
    (fun x => fix x i j)
  choose c hc using h
  have m (x) : F (upGrid k L x) = (tensor s c x).map (algebraMap k L) := by
    ext i j
    exact (LinearMap.congr_fun (hc i j) _).trans (hs _ x)
  let a := algebraMap k L
  let l (d e : Option k) := (bil (d.map a) (e.map a)).comp F.toLinearMap
  have g (d e : Option k) := descend_form h₂ hu hf (l d e) (by
    intro x
    change fr k L (bil _ _ (F _)) = bil _ _ (F _)
    rw [m,bil_map]
    exact fr_base _)
  choose p hp using g
  refine ⟨⟨c,fun d e => hermitian u (p d e),fun d e => hermitian_ne (L:=L) h2 hu hf ?_,?_,m⟩⟩
  · rw [← hp]; exact bil_ne _ _ _
  · intro d e x y
    rw [hermitian_eval hf,← hp]; rfl

namespace Row
variable {s : Option K → Fin 4 → k} {F : Mat L ≃ₗ[L] Mat L} (R : Row k K L s F)

theorem grid_eval (d e : Option k) (x : Option K) :
    (R.plane d e).evalSegre (Fintype.card k) x (x.map (fr k K)) =
      algebraMap k K (bil d e (tensor s R.coeff x)) := by
  apply (algebraMap K L).injective
  rw [R.eval,← fr_opt,← IsScalarTower.algebraMap_apply k K L]
  change bil _ _ (F (upGrid k L x)) = _
  rw [R.mat,bil_map]

theorem det (x : Option K) : (F (upGrid k L x)).det =
    algebraMap k L (tensor s R.coeff x).det := by rw [R.mat]; simp [det_fin_two]

end Row
end FixedDLP.Prove2Me.M05a
