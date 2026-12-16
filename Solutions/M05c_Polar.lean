import Solutions.M05c_Forms
import Solutions.M05c_Algebra

namespace FixedDLP.Prove2Me.M05c
open FixedDLP
open FixedPrimeDLP (Word)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h} {G : CurvePackage I}
local notation "q" => auxiliaryQ p n
local notation "L" => roughPart p n
local notation "R" => ZMod (roughPart p n)
local notation "S" => ZMod (roughPart p n ^ 2)
local notation "K" => G.fiber.k
local notation "D₀" => Option G.fiber.k

variable (BP : BilinearQuarticPresentation G)
local notation "C" => BP.pres

theorem extend (r s : T0Nonzero G) (H J : M K)
    (h : ∃ a b c d e : T1 G, [a,b,c,d,e].Nodup ∧ ∀ t ∈ [a,b,c,d,e],
      polarizedDet (F BP r (z C t)) H = polarizedDet (F BP s (z C t)) J) (x) :
    polarizedDet (F BP r x) H = polarizedDet (F BP s x) J := by
  let m (r : T0Nonzero G) (l : Fin 4) : M K := Matrix.of fun i j => BP.planeCoeffs r i j l
  let φ l := polarizedDet (m r l) H - polarizedDet (m s l) J
  have eq (u) : (∑ l, φ l * BP.segre u l) = 0 ↔
      polarizedDet (F BP r u) H = polarizedDet (F BP s u) J := by
    rw [← sub_eq_zero (a := polarizedDet (F BP r u) H)]
    apply iff_of_eq
    congr 1
    simp only [φ,pol,m,F,Matrix.of_apply,Finset.sum_mul,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Fintype.sum_congr
    intro i; ring
  obtain ⟨a,b,c,d,e,hd,hz⟩ := h
  exact (eq x).mp (BP.curve_vanishing_principle φ
    ⟨a,b,c,d,e,hd,fun t ht => (eq _).mpr (hz t ht)⟩ x)

theorem fresh (P : ParameterFacts p n) (C' : QuarticCirclePresentation G)
    (l : List (T1 G)) (hl : l.length ≤ 4) (j : T1 G → T1 G) (hj : Function.Involutive j) :
    ∃ a, a ∉ l ∧ j a ∉ l := by
  let := ft C'
  have h := (sizeT P G).2
  rw [Nat.card_eq_fintype_card] at h
  have h1 := l.toFinset_card_le
  have h2 := Finset.card_image_le (s := l.toFinset) (f := j)
  have h3 := Finset.card_union_le l.toFinset (l.toFinset.image j)
  by_contra! hn
  have hs : Finset.univ ⊆ l.toFinset ∪ l.toFinset.image j := by
    intro x _
    by_cases he : x ∈ l
    · exact Finset.mem_union_left _ (by simpa)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j x,by simpa using hn x he,hj x⟩)
  have h4 := Finset.card_le_card hs
  rw [Finset.card_univ] at h4
  omega

theorem all_extend (P : ParameterFacts p n) (r s : T0Nonzero G) (H J : M K)
    (h : ∀ t, polarizedDet (F BP r (z C t)) H = polarizedDet (F BP s (z C t)) J) (x) :
    polarizedDet (F BP r x) H = polarizedDet (F BP s x) J := by
  obtain ⟨a,ha,_⟩ := fresh P C [0] (by simp) id (fun _ => rfl)
  obtain ⟨b,hb,_⟩ := fresh P C [a,0] (by simp) id (fun _ => rfl)
  obtain ⟨c,hc,_⟩ := fresh P C [b,a,0] (by simp) id (fun _ => rfl)
  obtain ⟨d,hd,_⟩ := fresh P C [c,b,a,0] (by simp) id (fun _ => rfl)
  exact extend BP r s H J ⟨d,c,b,a,0, by simp only [List.nodup_cons,hd,hc,hb,ha,not_false_eq_true,
    List.not_mem_nil,List.nodup_nil,and_self],fun t _ => h t⟩ x

theorem five (r s : T0Nonzero G) (hne : s.val ≠ r.val) (hop : s.val ≠ -r.val) (w : T1 G) :
    [w,w+(r.val-s.val),w+ -(r.val-s.val),G.core.b-w+(r.val+s.val),
      G.core.b-w+ -(r.val+s.val)].Nodup := by
  let H := twoImage (T1 G)
  have a := H.sub_mem r.property.1 s.property.1
  have b := H.add_mem r.property.1 s.property.1
  have dis (u v : T1 G) (hu : u ∈ H) (hv : v ∈ H) : w+u ≠ G.core.b-w+v := by
    intro e
    apply G.core.b_outside_T0
    have eq : G.core.b = w+w+u-v := by
      calc
        _ = (G.core.b-w+v) + w - v := by abel
        _ = _ := by rw [← e]; abel
    rw [eq]
    exact H.sub_mem (H.add_mem (show w+w ∈ H from ⟨w,two_nsmul w⟩) hu) hv
  have odd (t : T1 G) (ht : t ∈ H) (hn : t ≠ 0) : t ≠ -t := by
    intro e
    apply hn
    apply odd_inj G.core.T0_odd ht H.zero_mem
    rw [zero_add,← sub_neg_eq_add,← e,sub_self]
  have ha := sub_ne_zero.mpr hne.symm
  have hb : r.val + s.val ≠ 0 := fun he => hop (eq_neg_of_add_eq_zero_right he)
  have dis0 (v) (hv : v ∈ H) : w ≠ G.core.b-w+v := by simpa using dis 0 v H.zero_mem hv
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
    and_true,not_false_eq_true]
  exact ⟨⟨by simpa using ha,by simpa using sub_ne_zero.mpr hne,dis0 _ b,dis0 _ (H.neg_mem b)⟩,
    ⟨fun e => odd _ a ha (add_left_cancel e),dis _ _ a b,dis _ _ a (H.neg_mem b)⟩,
    ⟨dis _ _ (H.neg_mem a) b,dis _ _ (H.neg_mem a) (H.neg_mem b)⟩,
    fun e => odd _ b hb (add_left_cancel e)⟩

theorem polar_regular (r s : T0Nonzero G) (hne : s.val ≠ r.val) (hop : s.val ≠ -r.val)
    (w : T1 G) (x) :
    polarizedDet (F BP r x) (F BP s (z C w)) =
    polarizedDet (F BP s x) (F BP r (z C w)) := by
  refine extend BP r s _ _ ⟨_,_,_,_,_,five r s hne hop w,?_⟩ x
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|ht
  · exact pol_comm _ _
  have e : v C (t+r.val) = v C (w+s.val) ∨ v C (t-r.val) = v C (w-s.val) := by
    rw [v_eq,v_eq]
    rcases ht with rfl|rfl|rfl|rfl
    · exact .inr (.inl (by abel))
    · exact .inl (.inl (by abel))
    · exact .inr (.inr (by abel))
    · exact .inl (.inr (by abel))
  have e' := (alignment (v_eq C) r.val s.val t w).mp e
  apply Eq.trans _ (Eq.symm (show polarizedDet (F BP s (z C t)) (F BP r (z C w)) = 0 from ?_))
  · rwa [pol_z,← hit_iff BP,hit_z]
  · rwa [pol_z,← hit_iff BP,hit_z]

/-- A translated pencil has a pair of distinct points outside any four given labels. -/
theorem avoid (P : ParameterFacts p n) (C' : QuarticCirclePresentation G)
    (r : T1 G) (l : List (T1 G)) (hl : l.length ≤ 4) :
    ∃ (i : D₀) (a b : T1 G), a ∉ l ∧ b ∉ l ∧ a ≠ b ∧
      ∀ t, i = v C' (t+r) ↔ a = t ∨ b = t := by
  let j (a : T1 G) := G.core.b-(a+r)-r
  obtain ⟨a,ha,hb⟩ := fresh P C' l hl j (by intro a; unfold j; abel)
  refine ⟨v C' (a+r),a,j a,ha,hb,?_,?_⟩
  · intro e
    apply no_half (a+r)
    have h : a+r = G.core.b-(a+r) := (congrArg (· + r) e).trans (sub_add_cancel _ _)
    exact eq_sub_iff_add_eq.mp h
  intro t
  rw [v_eq, add_left_inj]
  unfold j
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add',eq_comm (a:=G.core.b)]

/-- Normalize the two evaluations at one label. Their difference has four
additional zeros on the chosen two disjoint pencil fibers. -/
theorem polar_opposite (P : ParameterFacts p n) (r s : T0Nonzero G)
    (hop : s.val = -r.val) (w t : T1 G) :
    polarizedDet (F BP r (z C t)) (F BP s (z C w)) =
    polarizedDet (F BP s (z C t)) (F BP r (z C w)) := by
  obtain ⟨i,a,b,ha,hb,hab,hi⟩ := avoid P C r.val [w,t] (by simp)
  obtain ⟨j,c,d,hc,hd,hcd,hj⟩ := avoid P C (-r.val) [a,b,w,t] (by simp)
  simp at ha hb hc hd
  let f u := ev (F BP r (z C u)) i j
  let g u := ev (F BP s (z C u)) j i
  have hf (u) : f u = 0 ↔ (a=u ∨ b=u) ∨ c=u ∨ d=u := by
    unfold f
    rw [← hit_iff BP,hit_z,sub_eq_add_neg,hi,hj]
  have hg (u) : g u = 0 ↔ (c=u ∨ d=u) ∨ a=u ∨ b=u := by
    unfold g
    rw [← hit_iff BP,hit_z,hop,sub_neg_eq_add,hi,hj]
  have e : g w * f t = f w * g t := by
    have aux (x) : polarizedDet (F BP r x) (g w • rk i j) = g w * ev (F BP r x) i j := by
      rw [pol_comm,pol_rk]
    have aux' (x) : polarizedDet (F BP s x) (f w • rk j i) = f w * ev (F BP s x) j i := by
      rw [pol_comm,pol_rk]
    change g w * ev _ _ _ = f w * ev _ _ _
    rw [← aux,← aux']
    refine extend BP _ _ _ _ ⟨c,d,a,b,w,by simp_all only [List.nodup_cons,List.mem_cons,
      List.not_mem_nil,or_false,not_false_eq_true,List.nodup_nil,and_true],?_⟩ _
    intro u hu
    rw [aux,aux']
    change g w * f u = f w * g u
    simp at hu
    by_cases e : u=w
    · rw [e,mul_comm]
    rw [(hf u).mpr (by grind),(hg u).mpr (by grind),mul_zero,mul_zero]
  have hn (u) (hu : u = w ∨ u = t) : f u ≠ 0 := by
    rw [Ne,hf]
    rcases hu with rfl|rfl <;> tauto
  have hw := hn w (.inl rfl)
  have ht := hn t (.inr rfl)
  obtain ⟨k,_,ek⟩ := tensor BP r t
  obtain ⟨l,_,el⟩ := tensor BP s t
  obtain ⟨m,_,em⟩ := tensor BP r w
  obtain ⟨n',_,en⟩ := tensor BP s w
  rw [hop,sub_neg_eq_add,← sub_eq_add_neg] at el en
  unfold g f at e
  unfold f at hw ht
  rw [ek,em,el,en,ev_scale,ev_scale,ev_scale,ev_scale,ev_rk_sym _ _ j i,ev_rk_sym _ _ j i] at e
  rw [ek,ev_scale] at ht
  rw [em,ev_scale] at hw
  have h1 := right_ne_zero_of_mul ht
  have h2 := right_ne_zero_of_mul hw
  have hh : k*n' = l*m := by
    apply mul_right_cancel₀ (mul_ne_zero h1 h2)
    linear_combination e
  rw [ek,el,em,en,pol_rk,pol_rk,ev_scale,ev_scale,← mul_assoc,← mul_assoc,hh,ev_rk_sym]
  
theorem polar_sym (P : ParameterFacts p n) (r s : T0Nonzero G) (x y) :
    polarizedDet (F BP r x) (F BP s y) = polarizedDet (F BP s x) (F BP r y) := by
  by_cases he : s.val = r.val
  · rw [Subtype.ext he]
  rw [pol_comm,pol_comm (F BP s x)]
  apply all_extend BP P
  intro w
  rw [pol_comm,pol_comm (F BP r (z C w))]
  by_cases ho : s.val = -r.val
  · exact all_extend BP P _ _ _ _ (polar_opposite BP P r s ho w) x
  exact polar_regular BP r s he ho w x

theorem disc_sym (P : ParameterFacts p n) (r s : T0Nonzero G) (x y) :
    quadraticDiscriminant (F BP r x) (F BP s y) =
    quadraticDiscriminant (F BP s x) (F BP r y) := by
  rw [quadraticDiscriminant,quadraticDiscriminant,polar_sym BP P r s,
    mul_assoc,mul_assoc,det_sym BP r s]

end
end FixedDLP.Prove2Me.M05c
