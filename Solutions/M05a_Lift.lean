import Solutions.M05a_Match
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]
open BinarySecant.Dual Matrix

variable {L : Type} [Field L] [Fintype k] [Fintype K] [Algebra k K]
  [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem fr_ext (x : K) :
    fr k L (algebraMap K L x) = algebraMap K L (fr k K x) :=
  (map_pow _ x (Fintype.card k)).symm

theorem fr_opt (x : Option K) : (x.map (algebraMap K L)).map (fr k L) =
    (x.map (fr k K)).map (algebraMap K L) := by
  cases x <;> simp only [Option.map_none,Option.map_some,fr_ext]

omit [Fintype k] [Fintype K] [Algebra k K] in
theorem ell_map (E : CubicModel k) (i : k →+* K) (he : E.curve.IsElliptic) :
    (E.map i).curve.IsElliptic := by
  have e : (E.map i).curve = E.curve.map i := by
    simp [CubicModel.curve,CubicModel.map,WeierstrassCurve.map]
  rw [e,isElliptic_iff,map_Δ]
  exact ((isElliptic_iff _).mp he).map _

variable {A T : Type} [AddCommGroup A] [AddCommGroup T]

def grid (k : Type) [Field k] [Fintype k] [Algebra k K] (x : Option K) :=
  point x (x.map (fr k K))

structure Link (k K L : Type) [Field k] [Fintype k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L]
    (σ : A →+ A) (C : Chart A K) (B : Chart T L) where
  ed : A →+ T
  inj : Function.Injective ed
  τ : T →+ T
  ti : Function.Injective τ
  comm : ∀ x, τ (ed x) = ed (σ x)
  lift : ∀ x, τ (τ x) = x → ∃ y, ed y = x
  eb : ed C.b = B.b
  ea : ed C.A = B.A
  eu : ∀ t, B.u (ed t) = (C.u t).map (algebraMap K L)
  ev : ∀ t, B.v (ed t) = (C.v t).map (algebraMap K L)
  eh : ∀ t, B.h (ed t) = (C.h t).map (algebraMap K L)
  fu : ∀ t, B.u (τ t) = (B.v t).map (fr k L)
  fv : ∀ t, B.v (τ t) = (B.u t).map (fr k L)
  fh : ∀ t, B.h (τ t) = (B.h t).map (fr k L)
  onto : Function.Surjective B.u
  five : ∀ (l : Mat L →ₗ[L] L) (S : Finset T), 5 ≤ S.card →
    (∀ t ∈ S, l (B.j t) = 0) → l = 0
  δ : Mat L → L
  zero : ∀ x y, δ (point x y) = 0 → ∃ t, B.u t = x ∧ B.v t = y
  dual : ∀ r, τ r = r → 4 • r ≠ 0 →
    ∃ F : Mat L ≃ₗ[L] Mat L, Displays B r F ∧
      (∀ x : Option L, (x.map (fr k L)).map (fr k L) = x → ∀ i j,
        fr k L (F (grid k x) i j) = F (grid k x) i j) ∧
      ∃ c : L, c ≠ 0 ∧ ∀ x y, (F (point x y)).det = c * δ (point x y)

omit [Fintype k] [Fintype K] [Algebra k K] in
theorem point_proj {x y i j : Option K} {a : K} (ha : a ≠ 0)
    (e : point x y = a • point i j) : i=x ∧ j=y := by
  have g (r s : Fin 2) := congrFun (congrFun e r) s
  have h₀ := g 0 0
  have h₁ := g 0 1
  have h₂ := g 1 0
  have h₃ := g 1 1
  cases x <;> cases y <;> cases i <;> cases j <;> simp_all [point,seg,vector] <;> grind

variable [DecidableEq K] [DecidableEq L] {E : CubicModel K} {P : E.Point} {Z : E.Point}
  {C : Chart E.Point K}

omit [Fintype k] [Fintype K] [Algebra k K] in
theorem frame_zero [E.curve.IsElliptic] (F : Frame E P (fun t => C.u (t+Z)) (fun t => C.v (t+Z)))
    (x y : Option K) (h : defect (F.F.symm (point x y)) = 0) :
    ∃ t, C.u t = x ∧ C.v t = y := by
  let X := F.F.symm (point x y)
  have he : F.F X = point x y := F.F.apply_symm_apply _
  have hn : X ≠ 0 := by intro e; apply point_ne x y; rw [← he,e,map_zero]
  have g := F.det X
  rw [he,pt_det,show defect X = 0 from h,mul_zero,sub_zero] at g
  obtain ⟨t,a,ha,ea⟩ := @lift_of_zero K _ _ E _ X hn h ((mul_eq_zero.mp g.symm).resolve_left F.nz)
  obtain ⟨b,hb,eb⟩ := F.proj t
  refine ⟨t+Z,point_proj (mul_ne_zero ha hb) ?_⟩
  rw [← he,ea,map_smul,eb,smul_smul]

omit [Fintype K] in
theorem chart_fr {u : K} (hu : u ≠ 0) (b A c : E.Point)
    (σ : E.Point →+ E.Point) (φ : K →+* K) (hs : σ b = b) (ha : σ A = -A)
    (hc : c + σ c = b) (hb : -b = b) (hn : b ≠ 0) (hf : φ u = -u)
    (hp : ∀ U V, pen (-σ U) (-σ V) = (pen U V).map φ) :
    let B := chart u hu b A c
    (∀ t, B.u (σ t) = (B.v t).map φ) ∧ (∀ t, B.v (σ t) = (B.u t).map φ) ∧
    (∀ t, B.h (σ t) = (B.h t).map φ) := by
  have hx : -(σ (b+A-c-c)) = b+A-c-c := by
    rw [map_sub,map_sub,map_add,ha,hs,← hc]; abel
  refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
  · simp only [chart,← hp,hx,pen_fiber]
    simp only [map_sub,map_add,ha]
    right; rw [← hc]; abel
  · simp only [chart,← hp,hx,pen_fiber]
    simp only [map_sub]
    right; rw [← hc]; abel
  · have hh : pen b (σ t) = (pen b t).map (fun z => -φ z) := by
      have e := hp b t
      rw [hs,hb] at e
      have j := pen_neg b (-σ t) hn
      rw [hb,neg_neg,e,Option.map_map] at j
      exact j
    simp only [chart,mid,hh]
    cases pen b t <;> simp [hf]

theorem link [IsAlgClosed L] [Infinite L] (h2 : (2:K) ≠ 0)
    (he : E.curve.IsElliptic) (hc : Fintype.card K = Fintype.card k ^ 2)
    (em : E.map (fr k K) = E)
    (σ : E.Point →+ E.Point)
    (sx : ∀ t, pointX (σ t) = (pointX t).map (fr k K))
    (sy : ∀ t, pointY (σ t) = (pointY t).map (fun x => -fr k K x))
    {u : K} (hu : u ≠ 0) (fu : fr k K u = -u)
    {b A c : E.Point} {a : K} (hb : XY b a 0) (bn : -b = b) (sb : σ b = b)
    (sa : σ A = -A) (ha : A ≠ -A) (sc : c+σ c = b) (hn : b+A-c-c ≠ 0) :
    ∃ B : Chart (EC E L) L, Nonempty (Link k K L σ (chart u hu b A c) B) := by
  let i := algebraMap K L
  let W := E.map i
  let : W.curve.IsElliptic := ell_map _ _ he
  have h₂ : (2:L) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero i).mpr h2
  have ew : W.map (fr k L) = W := by
    have e : W.map (fr k L) = (E.map (fr k K)).map i := by
      simp only [W,CubicModel.map,i,fr_ext]
    rw [e,em]
  obtain ⟨d,di,dx,dy,dr⟩ := base E W i rfl
  obtain ⟨f,fi,fx,fy,_⟩ := base W W _ ew
  let τ := -f
  have tx (t) : pointX (τ t) = (pointX t).map (fr k L) := (xneg _).trans (fx t)
  have ty (t) : pointY (τ t) = (pointY t).map (fun x => -fr k L x) := by
    change pointY (-f t) = _
    rw [yneg,fy,Option.map_map]; rfl
  have comm (t) : τ (d t) = d (σ t) := by
    apply extPoint
    · rw [tx,dx,dx,sx]; exact fr_opt _
    · rw [ty,dy,dy,sy]; cases pointY t <;> simp only [Option.map_none,Option.map_some,i,fr_ext,map_neg]
  have hP : d b + d A - d c - d c ≠ 0 := by
    rw [← map_add,← map_sub,← map_sub,map_ne_zero_iff _ di]; exact hn
  have hA : d A ≠ -d A := by rw [← map_neg,ne_eq,di.eq_iff]; exact ha
  have hU : i u ≠ 0 := (_root_.map_ne_zero i).mpr hu
  have hd : XY (d b) (i a) 0 := ⟨by rw [dx,hb.X]; rfl,by rw [dy,hb.Y]; simp⟩
  have db : d b ≠ 0 := by intro e; have g := hd.X; rw [e] at g; cases g
  have hτ : τ (d A) = -d A := by rw [comm,sa,map_neg]
  obtain ⟨gu,gv,gh⟩ := chart_fr hU (d b) (d A) (d c) τ (fr k L)
    (by rw [comm,sb]) hτ (by rw [comm,← map_add,sc]) (by rw [← map_neg,bn]) db
    (by simp only [i,fr_ext,fu,map_neg])
    (by
      intro U V
      change pen (- -f U) (- -f V) = _
      rw [neg_neg,neg_neg]
      exact pen_map _ (congrArg CubicModel.a2 ew.symm) (congrArg CubicModel.a1 ew.symm) _ fx fy _ _)
  let B := chart (i u) hU (d b) (d A) (d c)
  obtain ⟨Z,hz⟩ := pen_half hd
  have onto : Function.Surjective B.u := by
    intro x
    obtain ⟨t,ht⟩ := pen_onto h₂ hP x
    exact ⟨t+d c,by simp only [B,chart,add_sub_cancel_right,ht]⟩
  haveI : Infinite W.Point := Infinite.of_surjective _ onto
  obtain ⟨M⟩ := translate_frame h₂ hA (H := d c-Z) (W := d c-Z-d A) hP
    (by rw [← hz]; abel) (by rw [← hz]; abel)
  have hm : Nonempty (Frame W (d A) (fun t => B.u (t+Z)) (fun t => B.v (t+Z))) := by
    simp only [B,chart,show ∀ t, t+Z-d c = t-(d c-Z) by intro; abel,
      show ∀ t, t+Z+d A-d c = t-(d c-Z-d A) by intro; abel]
    exact ⟨M⟩
  obtain ⟨M₀⟩ := hm
  refine ⟨B,⟨⟨d,di,τ,fun _ _ e => fi (neg_inj.mp e),comm,?_,rfl,rfl,?_,?_,?_,
    gu,gv,gh,onto,frame_five Z M₀,fun X => defect (M₀.F.symm X),frame_zero M₀,?_⟩⟩⟩
  · intro t ht
    apply (dr t).mpr
    have hpow (x : L) : fr k L (fr k L x) = fr K L x := by
      change (x ^ Fintype.card k) ^ Fintype.card k = x ^ Fintype.card K
      rw [hc,sq,pow_mul]
    constructor
    · have g := congrArg pointX ht
      rw [tx,tx] at g
      cases hxt : pointX t with
      | none => exact ⟨none,rfl⟩
      | some x =>
        rw [hxt] at g
        simp only [Option.map_some, Option.some.injEq] at g
        have hx : fr k L (fr k L x) = x := g
        have hx' : x ^ Fintype.card K = x := by
          change fr K L x = x
          rw [← hpow]
          exact hx
        obtain ⟨z,hz⟩ := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K:=K) (L:=L) x).mp hx'
        exact ⟨some z,by simpa [i] using hz⟩
    · have g := congrArg pointY ht
      rw [ty,ty] at g
      cases hyt : pointY t with
      | none => exact ⟨none,rfl⟩
      | some y =>
        rw [hyt] at g
        simp only [Option.map_some, Option.some.injEq, map_neg, neg_neg] at g
        have hy : fr k L (fr k L y) = y := g
        have hy' : y ^ Fintype.card K = y := by
          change fr K L y = y
          rw [← hpow]
          exact hy
        obtain ⟨z,hz⟩ := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K:=K) (L:=L) y).mp hy'
        exact ⟨some z,by simpa [i] using hz⟩
  · intro t
    simp only [B,chart,← map_add,← map_sub]
    exact pen_map i rfl rfl _ dx dy _ _
  · intro t
    simp only [B,chart,← map_add,← map_sub]
    exact pen_map i rfl rfl _ dx dy _ _
  · intro t
    simp only [B,chart,mid,pen_map i (E:=W) rfl rfl d dx dy,Option.map_map]
    congr 1; funext z; exact (map_mul i _ _).symm
  · intro r hr hr4
    obtain ⟨N⟩ := mid_frame h₂ hU db hz hr4
    have nn : τ (d A) ≠ d A := hτ ▸ Ne.symm hA
    have φb : Function.Bijective (fr k L) := by
      refine ⟨(fr k L).injective,fun z => ?_⟩
      exact IsAlgClosed.exists_pow_nat_eq z (Fintype.card_pos (α := k))
    exact frameDual (B:=B) (w:=r) Z M₀ N
      (fun e => nn (by rw [e,map_neg,map_add,hr]))
      (fun e => nn (by rw [e,map_neg,map_neg,map_add,hr]))
      τ (RingEquiv.ofBijective _ φb) hr gu gv gh

