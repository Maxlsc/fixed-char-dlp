import Solutions.M05a_Coordinates
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP BinarySecant.Dual BinarySecant.Geo Matrix
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {k K L : Type} [Field k] [Field K] [Field L] [Fintype k] [Fintype K]
  [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  {A T : Type} [AddCommGroup A] [AddCommGroup T]

omit [Fintype K] in
theorem pair_inj {C : Chart A K} (ha : C.A ≠ -C.A) :
    Function.Injective (fun t => (C.u t,C.v t)) := by
  intro t w e
  have h := (C.plus t w).mp (congrArg Prod.fst e)
  have g := (C.minus t w).mp (congrArg Prod.snd e)
  by_contra ne
  rw [sub_eq_add_neg] at g
  exact ha (add_left_cancel ((h.resolve_left ne).symm.trans (g.resolve_left ne)))

structure Scene (k K L : Type) [Field k] [Field K] [Field L] [Fintype k] [Fintype K]
    [Algebra k K] [Algebra K L] [Algebra k L] (σ : A →+ A) (C : Chart A K) (B : Chart T L)
    extends Link k K L σ C B where
  size : Fintype.card K = Fintype.card k ^ 2
  sb : σ C.b = C.b
  sa : σ C.A = -C.A
  na : C.A ≠ -C.A
  nd : ∀ t, σ t = t → t+t ≠ C.b
  dv : Divisors k K σ C.b C.h

variable {σ : A →+ A} {C : Chart A K} {B : Chart T L} (S : Scene k K L σ C B)

namespace Scene
include S

theorem negA : S.τ B.A = -B.A := by rw [← S.ea,S.comm,S.sa,map_neg]
theorem fixB : S.τ B.b = B.b := by rw [← S.eb,S.comm,S.sb]
theorem neA : B.A ≠ -B.A := by rw [← S.ea,← map_neg,ne_eq,S.inj.eq_iff]; exact S.na

def pencil : Pencil T (Option L) :=
  ⟨S.τ,B.b,B.A,B.u,S.ti,S.fixB,S.negA,B.plus⟩

theorem rational (x : Option K) : S.pencil.Rational (x.map (algebraMap K L)) := by
  refine ⟨S.onto _,fun t h => ?_⟩
  change B.u t = _ at h
  change B.u (S.τ (S.τ t)) = _
  rw [S.fu,S.fv,h,grid_stable S.size]

theorem norm_lift (t : T) (ht : S.pencil.norm t) :
    ∃ w, S.ed w = t ∧ w + σ w = C.b := by
  obtain ⟨w,rfl⟩ := S.lift t (Pencil.norm_stable ht)
  refine ⟨w,rfl,S.inj ?_⟩
  rw [map_add,← S.comm,S.eb]
  exact ht

theorem no_double (t : T) (ht : S.pencil.norm t) : t+t ≠ S.pencil.b := by
  obtain ⟨w,rfl,hw⟩ := S.norm_lift t ht
  intro e
  change S.ed w + S.ed w = B.b at e
  rw [← map_add,← S.eb,S.inj.eq_iff] at e
  exact S.nd w (add_left_cancel (hw.trans e.symm)) e

theorem descent (t : A) : C.u (σ t) = (C.v t).map (fr k K) := by
  apply Option.map_injective (algebraMap K L).injective
  rw [← S.eu,← S.comm,S.fu,S.ev,fr_opt]

theorem h_descent (t : A) : C.h (σ t) = (C.h t).map (fr k K) := by
  apply Option.map_injective (algebraMap K L).injective
  rw [← S.eh,← S.comm,S.fh,S.eh,fr_opt]

theorem fixed_grid {t : A} (ht : σ t = t) : B.j (S.ed t) = upGrid k L (C.u t) := by
  have hv := S.fv (S.ed t)
  rw [S.comm,ht,S.eu] at hv
  rw [Chart.j,hv,S.eu]; rfl

theorem interior {x : Option K} (hx : ∀ t, σ t = t → C.u t ≠ x) :
    S.δ (upGrid k L x) ≠ 0 := by
  intro e
  obtain ⟨t,hu,hv⟩ := S.zero _ _ e
  have ht : S.τ t = t := by
    apply pair_inj S.neA
    exact Prod.ext (by dsimp; rw [S.fu,hv,grid_stable S.size,hu]) (by dsimp; rw [S.fv,hu,hv])
  obtain ⟨w,rfl⟩ := S.lift t (by rw [ht,ht])
  apply hx w (S.inj ((S.comm _).symm.trans ht))
  exact Option.map_injective (algebraMap K L).injective ((S.eu w).symm.trans hu)

theorem label_eq (d : Option k) (t : A) :
    S.dv.div d = {t,C.b-t} ↔ B.h (S.ed t) = d.map (algebraMap k L) := by
  have h : d.map (algebraMap k L) = (d.map (algebraMap k K)).map (algebraMap K L) := by
    cases d <;> simp [IsScalarTower.algebraMap_apply k K L]
  rw [S.dv.eq,S.eh,h,(Option.map_injective (algebraMap K L).injective).eq_iff]

theorem label {t : A} (ht : σ t = t ∨ t + σ t = C.b) :
    ∃ d : Option k, B.h (S.ed t) = d.map (algebraMap k L) := by
  have h : (C.h t).map (fr k K) = C.h t := by
    rw [← S.h_descent,eq_comm,C.middle]
    exact ht.imp_left Eq.symm
  obtain ⟨d,hd⟩ := (fix_opt _).mp h
  exact ⟨d,(S.label_eq _ _).mp ((S.dv.eq _ _).mpr hd.symm)⟩

theorem rank_line {t : A} {d : Option k} (hd : B.h (S.ed t) = d.map (algebraMap k L))
    (e : Option k) : S.dv.div e = {t,C.b-t} ↔ ∑ i, p1Coordinates e i * line d i = 0 := by
  rw [S.label_eq,hd,(Option.map_injective (algebraMap k L).injective).eq_iff,line_zero,eq_comm]

theorem vanishing {U : Type} (m : U → A) (mi : Function.Injective m) (mf : ∀ t, σ (m t) = m t)
    {s : Option K → Fin 4 → k} (c : Fin 4 → k) (l : Mat L →ₗ[L] L)
    (he : ∀ x, l (upGrid k L x) = algebraMap k L (∑ i, c i * s x i))
    (ts : List U) (hn : ts.Nodup) (hl : ts.length = 5)
    (hz : ∀ t ∈ ts, ∑ i, c i * s (C.u (m t)) i = 0) :
    ∀ x, ∑ i, c i * s x i = 0 := by
  classical
  have h : l = 0 := by
    apply S.five l (ts.map (S.ed ∘ m)).toFinset
    · rw [List.toFinset_card_of_nodup (hn.map (S.inj.comp mi)),List.length_map,hl]
    · intro w hw
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      rw [Function.comp_apply,S.fixed_grid (mf _),he,hz _ ht,map_zero]
  intro x
  apply (algebraMap k L).injective
  rw [← he,h,map_zero,LinearMap.zero_apply]
end Scene

structure PlaneRow (S : Scene k K L σ C B) (s : Option K → Fin 4 → k) (r : A) where
  fixed : σ r = r
  four : 4 • S.ed r ≠ 0
  F : Mat L ≃ₗ[L] Mat L
  display : Displays B (S.ed r) F
  row : Row k K L s F
  scale : L
  nz : scale ≠ 0
  det : ∀ x : Option K, (F (upGrid k L x)).det = scale * S.δ (upGrid k L x)

theorem plane_row (h2 : (2:K) ≠ 0) {u : K} (hu : u ≠ 0) (hf : fr k K u = -u)
    {s : Option K → Fin 4 → k} (hs : ∀ (c : Fin 4 → k) x,
      form (algebraMap K L u) c (upGrid k L x) = algebraMap k L (∑ i, c i * s x i))
    {r : A} (hr : σ r = r) (h4 : 4 • r ≠ 0) : Nonempty (PlaneRow S s r) := by
  have h : 4 • S.ed r ≠ 0 := by rw [← map_nsmul,map_ne_zero_iff _ S.inj]; exact h4
  obtain ⟨F,hd,hf',a,ha,he⟩ := S.dual _ (by rw [S.comm,hr]) h
  obtain ⟨R⟩ := make_row h2 hu hf hs F (fun x => hf' _ (grid_stable S.size x))
  exact ⟨⟨hr,h,F,hd,R,a,ha,fun _ => he _ _⟩⟩

namespace PlaneRow
variable {S} {s : Option K → Fin 4 → k} {r w : A} (R : PlaneRow S s r) (W : PlaneRow S s w)
include R

theorem stable : S.τ (S.ed r) = S.ed r := by rw [S.comm,R.fixed]

theorem section_iff (d e : Option k) (t : A) :
    (R.row.plane d e).evalSegre (Fintype.card k) (C.u t) (C.v t) = 0 ↔
      t ∈ (S.dv.div d).map (fun z => z-r) + (S.dv.div e).map (fun z => z+r) := by
  rw [← map_eq_zero_iff _ (algebraMap K L).injective,R.row.eval,← S.eu,← S.ev]
  change bil _ _ (R.F (B.j (S.ed t))) = 0 ↔ _
  rw [R.display.test,← map_add,← map_sub,← S.label_eq,← S.label_eq,S.dv.eq,S.dv.eq,
    ← S.dv.mem,← S.dv.mem,Multiset.mem_add,Multiset.mem_map,Multiset.mem_map]
  apply or_congr
  · simp [sub_eq_iff_eq_add]
  · simp [← eq_sub_iff_add_eq]

theorem factor {t : A} (ht : σ t = t) :
    ∃ (a : k) (u v : Vec k), a ≠ 0 ∧ (∃ i, u i ≠ 0) ∧ (∃ j, v j ≠ 0) ∧
      (∀ d, S.dv.div d = {t+r,C.b-(t+r)} ↔ ∑ i, p1Coordinates d i * u i = 0) ∧
      (∀ e, S.dv.div e = {t-r,C.b-(t-r)} ↔ ∑ j, p1Coordinates e j * v j = 0) ∧
      ∀ i j, tensor s R.row.coeff (C.u t) i j = a * u i * v j := by
  obtain ⟨d,hd⟩ := S.label (t:=t+r) (Or.inl (by rw [map_add,ht,R.fixed]))
  obtain ⟨e,he⟩ := S.label (t:=t-r) (Or.inl (by rw [map_sub,ht,R.fixed]))
  obtain ⟨a,ha,h⟩ := R.display (S.ed t)
  rw [S.fixed_grid ht,R.row.mat,← map_add,← map_sub,hd,he] at h
  obtain ⟨c,hc,g⟩ := descend_scale (algebraMap k L)
    (fun z : Fin 2 × Fin 2 => tensor s R.row.coeff (C.u t) z.1 z.2)
    (fun z => line d z.1 * line e z.2) ha (by
      intro z
      simpa only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,line_map,map_mul]
        using congrFun (congrFun h z.1) z.2)
  refine ⟨c,line d,line e,hc,line_nz _,line_nz _,S.rank_line hd,S.rank_line he,fun i j => ?_⟩
  rw [mul_assoc]; exact g (i,j)

theorem invertible {x : Option K} (hx : ∀ t, σ t = t → C.u t ≠ x) :
    (R.F (upGrid k L x)).det ≠ 0 := by rw [R.det]; exact mul_ne_zero R.nz (S.interior hx)

theorem det_ne {x : Option K} (hx : ∀ t, σ t = t → C.u t ≠ x) :
    (tensor s R.row.coeff x).det ≠ 0 := by
  have h := R.invertible hx
  rw [R.row.det,_root_.map_ne_zero] at h
  exact h

include W in
theorem det_scale : ∃ c : k, c ≠ 0 ∧ ∀ x,
    (tensor s W.row.coeff x).det = c * (tensor s R.row.coeff x).det := by
  apply descend_scale (algebraMap k L) _ _ (div_ne_zero W.nz R.nz)
  intro x
  rw [← W.row.det,← R.row.det,W.det,R.det,← mul_assoc,div_mul_cancel₀ _ R.nz]

theorem sees (x : Option K) (t : T) :
    bil (B.h t) (B.h (t-B.A)) (R.F (upGrid k L x)) = 0 ↔
      S.pencil.seen (S.ed r) (x.map (algebraMap K L)) t := by
  have hn : S.τ B.A ≠ B.A := S.negA ▸ Ne.symm S.neA
  have h₁ : B.A ≠ S.ed r + S.ed r := fun e => hn (by rw [e,map_add,R.stable])
  have h₂ : B.A ≠ -(S.ed r + S.ed r) := fun e => hn (by rw [e,map_neg,map_add,R.stable])
  rw [upGrid,grid,R.display.detects (mt add_eq_zero_iff_eq_neg.mp S.neA) h₁ h₂ R.four]
  apply or_congr Iff.rfl
  change _ ↔ B.u (B.b - S.τ t - S.ed r) = _
  have e : B.b - S.τ t - S.ed r = S.τ (B.b-t-S.ed r) := by
    rw [map_sub,map_sub,S.fixB,R.stable]
  rw [e,S.fu,← (Option.map_injective (fr k L).injective).eq_iff
    (a:=B.v (B.b-t-S.ed r)),grid_stable S.size]

theorem tangent_test {t : A} (ht : t + σ t = C.b) {d e : Option k}
    (hd : S.dv.div d = {t,σ t}) (he : S.dv.div e = {t-C.A,σ (t-C.A)}) (x : Option K) :
    (R.row.plane d e).evalSegre (Fintype.card k) x (x.map (fr k K)) = 0 ↔
      C.u (t-r) = x := by
  have h₁ : σ t = C.b-t := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans ht)
  have h₂ : σ (t-C.A) = C.b-(t-C.A) := by rw [map_sub,S.sa,h₁]; abel
  rw [h₁] at hd
  rw [h₂] at he
  have g := R.sees x (S.ed t)
  have hn : S.pencil.norm (S.ed t) := by
    change S.ed t + S.τ (S.ed t) = B.b
    rw [S.comm,← map_add,ht,S.eb]
  rw [Pencil.seen,Pencil.norm_iff.mp hn,or_self] at g
  change _ ↔ B.u (S.ed t - S.ed r) = _ at g
  rw [← S.ea,← map_sub,(S.label_eq _ _).mp hd,(S.label_eq _ _).mp he,
    ← map_sub,S.eu,(Option.map_injective (algebraMap K L).injective).eq_iff] at g
  rw [← map_eq_zero_iff _ (algebraMap K L).injective,R.row.eval,← fr_opt]
  exact g

include W in
theorem tangent_iff (hd : 2 • (w-r) ≠ 0) (ha : 2 • (w+r) ≠ 0)
    {x y : Option K} (hx : ∀ t, σ t = t → C.u t ≠ x) (hy : ∀ t, σ t = t → C.u t ≠ y) :
    (∃ d e : Option k, (∃ t, t + σ t = C.b ∧
        S.dv.div d = {t,σ t} ∧ S.dv.div e = {t-C.A,σ (t-C.A)}) ∧
      (R.row.plane d e).evalSegre (Fintype.card k) x (x.map (fr k K)) = 0 ∧
      (W.row.plane d e).evalSegre (Fintype.card k) y (y.map (fr k K)) = 0) ↔
    PropMat (tensor s W.row.coeff x) (tensor s R.row.coeff y) := by
  have hd' : 2 • (S.ed w - S.ed r) ≠ 0 := by
    rw [← map_sub,← map_nsmul,map_ne_zero_iff _ S.inj]; exact hd
  have ha' : 2 • (S.ed w + S.ed r) ≠ 0 := by
    rw [← map_add,← map_nsmul,map_ne_zero_iff _ S.inj]; exact ha
  rw [← prop_map (algebraMap k L),← W.row.mat,← R.row.mat,
    match_iff (B:=S.pencil) W.stable R.stable W.four R.four hd' ha'
      (S.rational x) (S.rational y) B.middle S.no_double (W.sees x) (R.sees y)
      (W.invertible hx) (R.invertible hy)]
  constructor
  · rintro ⟨d,e,⟨t,ht,h₁,h₂⟩,h₃,h₄⟩
    have gx := (R.tangent_test ht h₁ h₂ x).mp h₃
    have gy := (W.tangent_test ht h₁ h₂ y).mp h₄
    refine ⟨S.ed t,?_,?_,?_⟩
    · change S.ed t + S.τ (S.ed t) = B.b
      rw [S.comm,← map_add,ht,S.eb]
    · change _ = B.u _
      rw [← map_sub,S.eu,gx]
    · change _ = B.u _
      rw [← map_sub,S.eu,gy]
  · rintro ⟨z,hz,hx',hy'⟩
    obtain ⟨t,rfl,ht⟩ := S.norm_lift z hz
    have ht' : t-C.A + σ (t-C.A) = C.b := by rw [map_sub,S.sa,← ht]; abel
    have div (a : A) (h : a + σ a = C.b) : ∃ d, S.dv.div d = {a,σ a} := by
      obtain ⟨d,hd⟩ := S.label (.inr h)
      rw [show σ a = C.b-a from eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)]
      exact ⟨d,(S.label_eq _ _).mpr hd⟩
    obtain ⟨d,h₁⟩ := div t ht
    obtain ⟨e,h₂⟩ := div _ ht'
    refine ⟨d,e,⟨t,ht,h₁,h₂⟩,(R.tangent_test ht h₁ h₂ x).mpr ?_,
      (W.tangent_test ht h₁ h₂ y).mpr ?_⟩
    · apply Option.map_injective (algebraMap K L).injective
      rw [← S.eu,map_sub]; exact hx'.symm
    · apply Option.map_injective (algebraMap K L).injective
      rw [← S.eu,map_sub]; exact hy'.symm

end PlaneRow
end FixedDLP.Prove2Me.M05a
