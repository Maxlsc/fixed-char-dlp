import Solutions.M05c_Base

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

variable (C : QuarticCirclePresentation G)
local notation "B" => C.twisted G.core.b
local notation "A" => C.rational G.core.Rstar

abbrev ft : Fintype (T1 G) := Fintype.ofInjective _ C.twisted_injective

theorem sizeT (P : ParameterFacts p n) (G : CurvePackage I) :
    G.core.m + Nat.card (T1 G) = 2 * (q + 1) ∧ 20 < Nat.card (T1 G) := by
  have hq := big P
  have hm := G.core.count_upper
  rw [G.core.quotient_twist_count]
  omega

theorem no_half (t : T1 G) : t+t ≠ G.core.b :=
  fun e => G.core.b_outside_T0 ⟨t, (two_nsmul _).trans e⟩

theorem anti (x : G.core.E1.Point) : C.sigma (C.rational x) = -C.rational x :=
  (C.anti_fixed_image _).mpr ⟨x,rfl⟩

theorem index_tw (t : T1 G) : C.index (C.twisted t) = 0 := by
  simpa using C.index_agrees (C.twisted t) 0 (by rw [C.twisted_fixed,sub_self,map_zero])

theorem index_A : C.index A = 2 := by
  rw [C.index_agrees _ (G.core.Rstar + G.core.Rstar) (by rw [anti,sub_neg_eq_add,map_add]),
    map_add, G.core.Rstar_index, one_add_one_eq_two]

theorem A2_ne : A + A ≠ 0 := by
  intro e
  have h := congrArg G.core.coset_index (C.rational_injective
    (show C.rational (G.core.Rstar + G.core.Rstar) = C.rational 0 by rw [map_add,e,map_zero]))
  rw [map_add,G.core.Rstar_index,map_zero,one_add_one_eq_two] at h
  have d := (ZMod.natCast_eq_zero_iff 2 (extensionDegree n)).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide : 0 < 2) d
  have := extensionDegree_ge_four n
  omega

def z (t : T1 G) := C.plus (C.twisted t)

theorem z_inj : Function.Injective (z C) := by
  intro t u e
  rcases (C.plus_fibers _ _).mp e with he|he
  · exact C.twisted_injective he.symm
  have h := congrArg C.sigma he
  rw [map_sub,map_add,C.twisted_fixed,anti,C.twisted_fixed,C.twisted_fixed] at h
  have ha := add_left_cancel (sub_left_injective (he.symm.trans h))
  exact (A2_ne C (by rw [← sub_neg_eq_add, ← ha,sub_self])).elim

theorem pair_exists (t : T1 G) :
    ∃! D, C.divisors D = {C.twisted t,C.twisted (G.core.b-t)} :=
  C.divisor_complete _ _ (by rw [← map_add,add_sub_cancel]) (by simp [C.twisted_fixed])

def v (t : T1 G) : D₀ := (pair_exists C t).choose

theorem v_iff (t : T1 G) (D : D₀) :
    C.divisors D = {C.twisted t,C.twisted (G.core.b-t)} ↔ D = v C t :=
  ⟨fun e => (pair_exists C t).unique e (pair_exists C t).choose_spec.1,
    fun e => e.symm ▸ (pair_exists C t).choose_spec.1⟩

theorem v_spec (t : T1 G) :
    C.divisors (v C t) = {C.twisted t,C.twisted (G.core.b-t)} :=
  (v_iff C t _).mpr rfl

theorem v_eq (x y : T1 G) : v C x = v C y ↔ x = y ∨ x+y = G.core.b := by
  constructor
  · intro e
    have h : C.twisted x ∈ C.divisors (v C x) := by simp [v_spec]
    rw [e,v_spec] at h
    simp [-map_sub] at h
    exact h.imp (fun a => C.twisted_injective a) (fun a => eq_sub_iff_add_eq.mp (C.twisted_injective a))
  · rintro (rfl|e)
    · rfl
    rw [← v_iff, v_spec, ← e,add_sub_cancel_right,add_sub_cancel_left,Multiset.pair_comm]

abbrev Trace := {t : Gamma C // t + C.sigma t = B}

def trConj (t : Trace C) : Trace C :=
  ⟨C.sigma t.val, by rw [C.involution,add_comm,t.property]⟩

def shift : Trace C ≃ Trace C where
  toFun t := ⟨t.val-A, by rw [map_sub,anti]; apply Eq.trans _ t.property; abel⟩
  invFun t := ⟨t.val+A, by rw [map_add,anti]; apply Eq.trans _ t.property; abel⟩
  left_inv t := Subtype.ext (sub_add_cancel _ _)
  right_inv t := Subtype.ext (add_sub_cancel_right _ _)

theorem tr_ne (t : Trace C) : C.sigma t.val ≠ t.val := by
  intro h
  obtain ⟨u,hu⟩ := (C.fixed_image _).mp h
  exact no_half u (C.twisted_injective (by rw [map_add,hu]; exact (congrArg (t.val + ·) h.symm).trans t.property))

theorem trace_exists (t : Trace C) :
    ∃! D, C.divisors D = {t.val,C.sigma t.val} :=
  C.divisor_complete _ _ t.property (by simp [C.involution _]; exact Multiset.pair_comm _ _)

def tv (t : Trace C) : D₀ := (trace_exists C t).choose

theorem tv_iff (t : Trace C) (D : D₀) :
    C.divisors D = {t.val,C.sigma t.val} ↔ D = tv C t :=
  ⟨fun e => (trace_exists C t).unique e (trace_exists C t).choose_spec.1,
   fun e => e.symm ▸ (trace_exists C t).choose_spec.1⟩

theorem tv_spec (t : Trace C) : C.divisors (tv C t) = {t.val,C.sigma t.val} :=
  (tv_iff C t _).mpr rfl

theorem tv_eq (s t : Trace C) : tv C s = tv C t ↔ s = t ∨ s = trConj C t := by
  constructor
  · intro e
    have h : s.val ∈ C.divisors (tv C s) := by simp [tv_spec]
    rw [e,tv_spec] at h
    simpa [Subtype.ext_iff,trConj] using h
  · rintro (rfl|rfl)
    · rfl
    rw [← tv_iff,tv_spec]
    simp only [trConj,C.involution _,Multiset.pair_comm]

theorem v_ne_tv (x : T1 G) (t : Trace C) : v C x ≠ tv C t := by
  intro e
  have h : t.val ∈ C.divisors (tv C t) := by simp [tv_spec]
  rw [← e,v_spec] at h
  simp [-map_sub] at h
  apply tr_ne C t
  rcases h with h|h <;> rw [h,C.twisted_fixed]

theorem pencil_cases (D : D₀) : (∃ x, D = v C x) ∨ (∃ t, D = tv C t) := by
  obtain ⟨a,b,e⟩ := Multiset.card_eq_two.mp (C.divisor_degree D)
  have ht := C.divisor_sum D
  simp [e] at ht
  have aux (x y : Gamma C) (h : C.divisors D = {x,y}) (hs : x+y=B) (hf : C.sigma x=x) :
      ∃ z, D = v C z := by
    obtain ⟨z,hz⟩ := (C.fixed_image _).mp hf
    exact ⟨z, (v_iff C z D).mp (by rw [map_sub,hz,← hs,add_sub_cancel_left,h])⟩
  have h : C.sigma a ∈ C.divisors D := by
    rw [← C.divisor_fixed,e]
    simp
  rw [e] at h
  simp at h
  rcases h with e'|e'
  · exact .inl (aux a b e ht e')
  · subst b
    exact .inr ⟨⟨a,ht⟩, (tv_iff C ⟨a,ht⟩ D).mp e⟩

def pair (t : Trace C) := (tv C t,tv C (shift C t))

theorem pair_inj : Function.Injective (pair C) := by
  intro t s e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  rcases (tv_eq C _ _).mp h with h|h
  · exact h
  rcases (tv_eq C _ _).mp k with k|k
  · exact (shift C).injective k
  rw [h] at k
  have hx := congrArg Subtype.val k
  change C.sigma s.val - A = C.sigma (s.val - A) at hx
  rw [map_sub,anti,sub_neg_eq_add,sub_eq_add_neg] at hx
  exact (A2_ne C (by rw [← sub_neg_eq_add, add_left_cancel hx,sub_self])).elim

theorem tangent_iff (D E : D₀) : IsTangentPair C D E ↔ (D,E) ∈ Set.range (pair C) := by
  constructor
  · rintro ⟨t,ht,hd,he⟩
    exact ⟨⟨t,ht⟩,Prod.ext ((tv_iff C ⟨t,ht⟩ _).mp hd).symm
      ((tv_iff C (shift C ⟨t,ht⟩) _).mp he).symm⟩
  · rintro ⟨t,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨t.val,t.property,tv_spec C t,tv_spec C (shift C t)⟩

theorem regular (x y : T1 G) (D E : D₀) (e : D = v C x ∨ E = v C y) :
    ¬ IsTangentPair C D E := by
  rw [tangent_iff]
  rintro ⟨t,ht⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
  exact e.elim (v_ne_tv C _ _).symm (v_ne_tv C _ _).symm

theorem card_trace : Fintype.card (Trace C) = G.core.m := by
  obtain ⟨a,ha⟩ := C.trace_surjective G.core.b
  let f : G.core.E1.Point → Trace C :=
    fun x => ⟨a + C.rational x, by rw [map_add, anti, ← ha]; abel⟩
  have hb : Function.Bijective f := by
    constructor
    · exact fun _ _ e => C.rational_injective (add_left_cancel (congrArg Subtype.val e))
    · intro t
      have he : C.sigma (t.val - a) = -(t.val - a) := by
        rw [map_sub, show C.sigma t.val = B - t.val by rw [eq_sub_iff_add_eq,add_comm,t.property],
          show C.sigma a = B - a by rw [← ha,add_sub_cancel_left]]
        abel
      obtain ⟨x,hx⟩ := (C.anti_fixed_image _).mp he
      exact ⟨x,Subtype.ext (by change a + C.rational x = _; rw [hx,add_sub_cancel])⟩
  rw [← Nat.card_eq_fintype_card,← Nat.card_congr (Equiv.ofBijective f hb),G.core.quotient_count]

end
end FixedDLP.Prove2Me.M05c
