import Solutions.M05a_ChordPencil
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]

variable [DecidableEq K] {E : CubicModel K}
variable {P H U W B : E.Point} {a b c d x y p₀ q m s j l : K}

theorem slope_relation (hp : XY P p₀ q) (hh : XY H a b) (hu : XY U x y)
    (hw : XY (P-H) c d) (hs : pen P H = some s) (hl : pen H U = some l)
    (hm : pen P U = some m) : (m-s)*(l+s) = x-c := by
  obtain ⟨h₁,h₂⟩ := (pen_some hp hu).mp hm
  obtain ⟨h₃,h₄⟩ := (pen_some hh hu).mp hl
  obtain ⟨h₅,h₆⟩ := (pen_some hp hh).mp hs
  have h := (pen_sub hp hh hs).neg
  rw [neg_sub] at h
  have h₇ : c = s^2-E.a2-a-p₀ := Option.some.inj (hw.X.symm.trans h.X)
  by_cases he : p₀ = a
  · subst p₀
    have hn : x ≠ a := by
      rintro rfl
      have eq := (pen_none H U).mpr (.inr (hu.unique
        (show XY H x y by rw [show y = b by linear_combination h₅ - h₁]; exact hh)))
      rw [hl] at eq; cases eq
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination (l+s)*h₁ - s*h₃ + h₄ - h₆ - l*h₅ + (x-a)*h₇
  · apply mul_right_cancel₀ (sub_ne_zero.mpr he)
    linear_combination h₂ - l*h₁ + (l-m)*h₅ + m*h₃ - h₄ + (p₀-a)*h₇


theorem slope_prod {n : K} (hP : P ≠ 0) (hB : B ≠ 0) (h : B = P-H-H)
    (hh : XY H a b) (hw : XY (P-H) c d) (hs : pen P H = some s)
    (hj : pen B (-H) = some j) (hm : pen P U = some m)
    (hn : pen B (U-H) = some n) : (m-s)*(n-j) = c-a := by
  obtain ⟨p,q,hp⟩ := xy hP
  obtain ⟨e,f,hb⟩ := xy hB
  have hz {R T : E.Point} {i} (hv : pen R T = some i) : T ≠ 0 := by
    rintro rfl; rw [(pen_none _ _).mpr (.inl rfl)] at hv; cases hv
  obtain ⟨x,y,hu⟩ := xy (hz hm)
  obtain ⟨l,hl⟩ := pen_exists hh hu (sub_ne_zero.mp (hz hn))
  let z := l^2-E.a2-x-a
  have hv := pen_sub hh hu hl
  have hl' : pen (-H) (U-H) = some (-l) := by
    apply (pen_some hh.neg hv).mpr
    obtain ⟨h₁,h₂⟩ := (pen_some hh hu).mp hl
    constructor
    · linear_combination -h₁
    · linear_combination h₂
  have e' : B- -H = P-H := by rw [h]; abel
  have r := slope_relation hp hh hu hw hs hl hm
  have t : (n-j)*(-l+j) = z-c :=
    slope_relation hb hh.neg hv (by rw [e']; exact hw : XY (B- -H) c d) hj hl' hn
  have h₁ := ((pen_some hp hu).mp hm).1
  have h₂ := ((pen_some hh hu).mp hl).1
  have h₃ := ((pen_some hp hh).mp hs).1
  have h₄ := ((pen_some hb hv).mp hn).1
  have h₅ := ((pen_some hb hh.neg).mp hj).1
  have hp' := (pen_sub hp hh hs).neg
  rw [neg_sub] at hp'
  have hb' := (pen_sub hb hh.neg hj).neg
  rw [neg_sub,e'] at hb'
  have h₆ : c = s^2-E.a2-a-p := Option.some.inj (hw.X.symm.trans hp'.X)
  have h₇ : c = j^2-E.a2-a-e := Option.some.inj (hw.X.symm.trans hb'.X)
  have h₈ : d = b+s*(c-a) := by
    rw [h₆]; exact (Option.some.inj (hw.Y.symm.trans hp'.Y)).trans (by ring)
  have h₉ : d = -b+j*(c-a) := by
    rw [h₇]; exact (Option.some.inj (hw.Y.symm.trans hb'.Y)).trans (by ring)
  by_cases he : -l+j = 0
  · by_cases he' : l+s = 0
    · have hc : x = c := sub_eq_zero.mp (by rw [← r,he',mul_zero])
      have hd : y = d := by
        rw [hc] at h₂
        linear_combination -h₂ - h₉ - (c-a)*he
      have eq := hu.unique (by rw [hc,hd]; exact hw : XY (P-H) x y)
      rw [eq,← h,(pen_none _ _).mpr (.inr rfl)] at hn
      cases hn
    apply mul_right_cancel₀ he'
    dsimp [z] at t
    linear_combination (n-j)*r - (l+j)*t - h₄ + h₅ - h₂ - (n-j)*h₇ - h₉ + h₈
  apply mul_right_cancel₀ he
  dsimp [z] at t
  linear_combination (m-s)*t + (l-s)*r - h₁ + h₃ + h₂ - (m-s)*h₆ - h₈ + h₉

abbrev Mat (K : Type) := Matrix (Fin 2) (Fin 2) K
abbrev Vec (K : Type) := Fin 2 → K
open Matrix
theorem translate (ne : P ≠ H) (hP : P ≠ 0) (hB : B ≠ 0) (h : B = P-H-H) :
    ∃ F : Mat K, F.det ≠ 0 ∧ ∀ U : E.Point, ∃ t : K, t ≠ 0 ∧
      F *ᵥ p1Coordinates (pen P U) = t • p1Coordinates (pen B (U-H)) := by
  by_cases e : H = 0
  · subst H; simp at h; subst B
    exact ⟨1,by simp,fun U => ⟨1,one_ne_zero,by simp⟩⟩
  have e' : P ≠ H := ne
  obtain ⟨a,b,hh⟩ := xy e
  obtain ⟨c,d,hw⟩ := xy (sub_ne_zero.mpr e')
  have hc : c-a ≠ 0 := by
    intro he
    have h₀ := (X_fiber H (P-H)).mp (hh.X.trans (by rw [hw.X,sub_eq_zero.mp he]))
    rcases h₀ with ha|ha
    · exact hB (by rw [h,ha,sub_self])
    · exact hP (by rw [← sub_add_cancel P H,ha,neg_add_cancel])
  obtain ⟨p,q,hp⟩ := xy hP
  obtain ⟨i,f,hb⟩ := xy hB
  obtain ⟨s,hs⟩ := pen_exists hp hh (Ne.symm e')
  obtain ⟨j,hj⟩ := pen_exists hb hh.neg (by
    intro he
    apply e'
    have : P-H = 0 := by rw [← sub_add_cancel (P-H) H,← h,← he,neg_add_cancel]
    exact sub_eq_zero.mp this)
  refine ⟨!![j,c-a-j*s;1,-s],?_,fun U => ?_⟩
  · rw [det_fin_two]; simp; intro e; exact hc (by linear_combination -e)
  cases hm : pen P U with
  | none =>
    have he : pen B (U-H) = some j := by
      rw [← hj,pen_fiber]
      rcases (pen_none _ _).mp hm with rfl|rfl
      · simp
      · right; rw [h]; abel
    exact ⟨1,one_ne_zero,by rw [he]; ext i; fin_cases i <;> simp [p1Coordinates,mulVec,dotProduct,Fin.sum_univ_two]⟩
  | some m =>
    cases hn : pen B (U-H) with
    | none =>
      have he : m = s := Option.some.inj (hm.symm.trans (((pen_fiber _ _ _).mpr (by
        rcases (pen_none _ _).mp hn with ha|ha
        · exact Or.inl (sub_eq_zero.mp ha)
        · right; rw [eq_add_of_sub_eq ha,h]; abel)).trans hs))
      subst m
      exact ⟨_,hc,by ext i; fin_cases i <;> simp [p1Coordinates,mulVec,dotProduct,Fin.sum_univ_two]⟩
    | some n =>
      have hprod := slope_prod hP hB h hh hw hs hj hm hn
      refine ⟨m-s,left_ne_zero_of_mul (hprod ▸ hc : (m-s)*(n-j) ≠ 0),?_⟩
      ext i; fin_cases i <;> simp [p1Coordinates,mulVec,dotProduct,Fin.sum_univ_two] <;>
        first | ring1 | linear_combination -hprod

theorem pen_neg (P U : E.Point) (hp : P ≠ 0) :
    pen (-P) (-U) = (pen P U).map Neg.neg := by
  obtain ⟨a,b,hp⟩ := xy hp
  cases e : pen P U with
  | none => simp only [Option.map_none,pen_none,neg_eq_zero,neg_inj]; exact (pen_none _ _).mp e
  | some m =>
    obtain ⟨x,y,hu⟩ := xy (show U ≠ 0 by rintro rfl; rw [(pen_none _ _).mpr (.inl rfl)] at e; cases e)
    obtain ⟨h₁,h₂⟩ := (pen_some hp hu).mp e
    apply (pen_some hp.neg hu.neg).mpr
    constructor
    · linear_combination -h₁
    · linear_combination h₂

theorem translate_all (hP : P ≠ 0) (hB : B ≠ 0) (h : B = P-H-H) :
    ∃ F : Mat K, F.det ≠ 0 ∧ ∀ U : E.Point, ∃ t : K, t ≠ 0 ∧
      F *ᵥ p1Coordinates (pen P U) = t • p1Coordinates (pen B (U-H)) := by
  by_cases he : P = H
  · subst H
    rw [sub_self,zero_sub] at h
    subst B
    refine ⟨!![-1,0;0,1],by simp [det_fin_two],fun U => ?_⟩
    rw [show U-P = -(P-U) by abel,pen_neg P _ hP,pen_mate]
    cases pen P U with
    | none => exact ⟨-1,by simp,by ext i; fin_cases i <;> simp [p1Coordinates,mulVec,dotProduct,Fin.sum_univ_two]⟩
    | some t => exact ⟨1,one_ne_zero,by ext i; fin_cases i <;> simp [p1Coordinates,mulVec,dotProduct,Fin.sum_univ_two]⟩
  exact translate he hP hB h

