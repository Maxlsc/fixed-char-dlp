/- Adapted from BinaryCircle.WeightPull, WeightPullOrders and WeightNuPull (MIT). -/
import Solutions.M05b_Geometry

noncomputable section
namespace FixedDLP.Prove2Me.M05b
open FixedPrimeDLP WeierstrassCurve WeierstrassCurve.Affine
open BinaryCircle.Weight.Divisors BinaryCircle.Weight.Divisors.Weierstrass BinaryCircle.Plane.Local
open FreeAbelianGroup
open Point (xCoord yCoord)
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
  {W V : Affine L} [W.IsElliptic] [V.IsElliptic]


/-- Compatibility of a field pullback and the geometric map on a
cofinite set. -/
def PullLaw (p : W.Point →+ V.Point) (ρ : V.FunctionField →+* W.FunctionField) : Prop :=
  (∀ a, ρ (coefficient V a) = coefficient W a) ∧
    ∃ s : Set (W.Point), sᶜ.Finite ∧ ∀ P ∈ s, ∃ (h : P ≠ 0) (h' : p P ≠ 0),
      ∀ f a, Regular (ev (p P) h') f a → Regular (ev P h) (ρ f) a

namespace PullLaw

variable {p : W.Point →+ V.Point} {ρ : V.FunctionField →+* W.FunctionField} (H : PullLaw p ρ)


include H in
theorem translate_coordinate (Q : W.Point) (g : V.FunctionField) (z : V.Point → L)
    (hz : ∀ U, ∀ hU : U ≠ 0, Regular (ev U hU) g (z U)) :
    tr Q (ρ g) = ρ (tr (p Q) g) := by
  by_contra hn
  obtain ⟨s,hs,h⟩ := H.2
  have hz' := finite_regular_zeros (sub_ne_zero.mpr hn)
  have ht : {P | P+Q ∈ sᶜ}.Finite := hs.preimage (Equiv.addRight Q).injective.injOn
  obtain ⟨P,hP⟩ := ((hs.union ht).union hz').exists_notMem
  simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_ofPred_eq,not_or,not_not] at hP
  obtain ⟨h₁,h₂,h₃⟩ := h P hP.1.1
  obtain ⟨h₁',h₂',h₃'⟩ := h (P+Q) hP.1.2
  have he := tr_regular P Q h₁ h₁' _ _ (h₃' g _ (hz _ h₂'))
  have hne : p P+p Q ≠ 0 := by rwa [← map_add]
  have hf := h₃ _ _ (tr_regular (p P) (p Q) h₂ hne _ _ (hz _ hne))
  apply hP.2
  refine ⟨h₁,?_⟩
  have hh := he.sub hf
  rw [map_add,sub_self] at hh
  exact hh

include H in
theorem translate (Q : W.Point) (g : V.FunctionField) :
    tr Q (ρ g) = ρ (tr (p Q) g) := by
  have he : (tr Q).toRingEquiv.toRingHom.comp ρ = ρ.comp (tr (p Q)).toRingEquiv.toRingHom := by
    apply Generic.field_ext
    · intro a
      change tr Q (ρ (coefficient V a)) = ρ (tr (p Q) (coefficient V a))
      rw [H.1,tr_coeff,tr_coeff,H.1]
    · exact H.translate_coordinate Q _ _ (fun _ hu => rx hu)
    · exact H.translate_coordinate Q _ _ (fun _ hu => ry hu)
  exact DFunLike.congr_fun he g

include H in
theorem regular {P : W.Point} (h : P ≠ 0) (h' : p P ≠ 0)
    {g : V.FunctionField} {a : L} (he : Regular (ev (p P) h') g a) : Regular (ev P h) (ρ g) a := by
  obtain ⟨s,hs,hs'⟩ := H.2
  obtain ⟨R,hR⟩ := hs.exists_notMem
  obtain ⟨hr,hr',hrg⟩ := hs' R (by simpa using hR)
  have hn : R+(P-R) ≠ 0 := by rwa [add_sub_cancel]
  have hn' : p R+p (P-R) ≠ 0 := by rwa [← map_add,add_sub_cancel]
  have hg : Regular (ev (p R+p (P-R)) hn') g a := by
    simpa only [← map_add,add_sub_cancel] using he
  have hm := hrg _ _ (tr_regular (p R) (p (P-R)) hr' hn' _ _ hg)
  rw [← H.translate] at hm
  have ht := (tr_iff R (P-R) hr hn _ _).mpr hm
  simpa only [add_sub_cancel] using ht

variable {π : W.Point →+ W.Point} {π' : V.Point →+ V.Point}
  (σ : L ≃+* L)
  (hW : W.map σ.toRingHom = W)
  (hV : V.map σ.toRingHom = V)
  (hπ : ∀ x y (h : W.Nonsingular x y),
    ∃ h' : W.Nonsingular (σ x) (σ y), π (.some x y h) = .some _ _ h')
  (hπ' : ∀ x y (h : V.Nonsingular x y),
    ∃ h' : V.Nonsingular (σ x) (σ y), π' (.some x y h) = .some _ _ h')
  (hi : Function.Injective π) (hi' : Function.Injective π')
  (hp : ∀ U, p (π U) = π' (p U))

include H hπ hπ' hi hi' hp in
theorem fixes_coordinate (g : V.FunctionField) (z : V.Point → L)
    (hz : ∀ U, ∀ hU : U ≠ 0, Regular (ev U hU) g (z U))
    (hg : coefficientAction σ hV g = g) :
    coefficientAction σ hW (ρ g) = ρ g := by
  obtain ⟨s,hs,h⟩ := H.2
  have hinf : s.Infinite := by
    intro hfin
    exact Set.infinite_univ (by simpa using hfin.union hs)
  apply fixed_of_regular σ hW hπ hinf hi
  intro P hP
  obtain ⟨h₁,h₂,h₃⟩ := h P hP
  have h₄ : π P ≠ 0 := fun he => h₁ (hi (he.trans (map_zero _).symm))
  have h₅ : π' (p P) ≠ 0 := fun he => h₂ (hi' (he.trans (map_zero _).symm))
  have h₆ : p (π P) ≠ 0 := by rwa [hp]
  refine ⟨h₁,h₄,z (p P),h₃ _ _ (hz _ h₂),H.regular h₄ h₆ ?_⟩
  have ht := (hz _ h₂).action σ hV hπ' h₂ h₅
  rw [hg] at ht
  simpa only [hp] using ht

include H hπ hπ' hi hi' hp in
theorem coefficients (g : V.FunctionField) :
    coefficientAction σ hW (ρ g) = ρ (coefficientAction σ hV g) := by
  have he : (coefficientAction σ hW).comp ρ = ρ.comp (coefficientAction σ hV) := by
    apply Generic.field_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,H.1,act_coeff,act_coeff,H.1]
    · rw [RingHom.comp_apply,RingHom.comp_apply,Translation.act_X]
      exact H.fixes_coordinate σ hW hV hπ hπ' hi hi' hp _ _
        (fun _ hu => rx hu) (Translation.act_X σ hV)
    · rw [RingHom.comp_apply,RingHom.comp_apply,Translation.act_Y]
      exact H.fixes_coordinate σ hW hV hπ hπ' hi hi' hp _ _
        (fun _ hu => ry hu) (Translation.act_Y σ hV)
  exact DFunLike.congr_fun he g

include H hπ hπ' hi hi' hp in
theorem fixed {g : V.FunctionFieldˣ} (hg : action σ hV g = g) :
    action σ hW (Units.map ρ.toMonoidHom g) = Units.map ρ.toMonoidHom g := by
  apply Units.ext
  exact (H.coefficients σ hW hV hπ hπ' hi hi' hp g.val).trans
    (congrArg ρ (show coefficientAction σ hV g.val = g.val from congrArg Units.val hg))

include H in
theorem factors :
    ∃ e : ℤ, ∀ (U : W.Point) (g : V.FunctionFieldˣ),
      coeff U (divisor (Units.map ρ.toMonoidHom g)) = coeff (p U) (divisor g) * e := by
  obtain ⟨s,hs,ha⟩ := H.2
  obtain ⟨R,hR⟩ := hs.exists_notMem
  obtain ⟨hr,hr',hrg⟩ := ha R (by simpa using hR)
  let M := Units.map ρ.toMonoidHom
  have hle (g : Additive V.FunctionFieldˣ) :
      0 ≤ orders (p R) g → 0 ≤ (orders R).comp M.toAdditive g := by
    intro h
    obtain ⟨a,he⟩ := (regular_iff hr' g.toMul).mpr h
    exact regular_nonnegative hr (f := M g.toMul) (hrg _ _ he)
  obtain ⟨e,he⟩ := order_factor _ _ (one_order _ hr') hle
  refine ⟨e,?_⟩
  intro U g
  let T := U-R
  let h := Units.map (tr (p T)).toMonoidHom g
  have hm : M h = Units.map (tr T).toMonoidHom (M g) := by
    apply Units.ext
    exact (H.translate T g.val).symm
  have hv : coeff R (divisor (M h)) = coeff (p R) (divisor h) * e :=
    he (Additive.ofMul h)
  rw [hm,tr_divisor,shifted_coeff,show R+T = U from add_sub_cancel R U] at hv
  unfold h at hv
  rw [tr_divisor,shifted_coeff,← map_add,show R+T = U from add_sub_cancel R U] at hv
  exact hv

end PullLaw

theorem tr_fixed {π : W.Point →+ W.Point} (σ : L ≃+* L) (hW : W.map σ.toRingHom = W)
    (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
      π (.some x y h) = .some _ _ h') (hi : Function.Injective π) {Q : W.Point}
    (hQ : π Q = Q) {f : W.FunctionFieldˣ} (hf : action σ hW f = f) :
    action σ hW (Units.map (tr Q).toMonoidHom f) = Units.map (tr Q).toMonoidHom f := by
  have hs : {U : W.Point | U ≠ 0 ∧ U+Q ≠ 0}.Infinite := by
    apply ((Set.finite_singleton (-Q)).insert 0).infinite_compl.mono
    intro U h
    simpa [add_eq_zero_iff_eq_neg] using h
  have hc (g : W.FunctionField) (z : W.Point → L)
      (hz : ∀ U, ∀ hU : U ≠ 0, Regular (ev U hU) g (z U))
      (hg : coefficientAction σ hW g = g) :
      coefficientAction σ hW (tr Q g) = tr Q g := by
    apply fixed_of_regular σ hW hπ hs hi
    intro U hu
    obtain ⟨hu,hu'⟩ := hu
    have hh : π U ≠ 0 := (map_ne_zero_iff _ hi).mpr hu
    have ht : π (U+Q) ≠ 0 := (map_ne_zero_iff _ hi).mpr hu'
    refine ⟨hu,hh,z (U+Q),tr_regular U Q hu hu' _ _ (hz _ hu'),?_⟩
    have he := (hz _ hu').action σ hW hπ _ ht
    rw [hg] at he
    apply tr_regular _ _ _ (by rwa [map_add,hQ] at ht)
    simpa only [map_add,hQ] using he
  let t := (tr Q).toRingEquiv.toRingHom
  have he : (coefficientAction σ hW).comp t = t.comp (coefficientAction σ hW) := by
    apply Generic.field_ext
    · intro a
      change coefficientAction σ hW (tr Q (coefficient W a)) = tr Q (coefficientAction σ hW (coefficient W a))
      rw [tr_coeff,act_coeff,tr_coeff]
    · rw [RingHom.comp_apply,RingHom.comp_apply,Translation.act_X]
      exact hc _ _ (fun _ hu => rx hu) (Translation.act_X σ hW)
    · rw [RingHom.comp_apply,RingHom.comp_apply,Translation.act_Y]
      exact hc _ _ (fun _ hu => ry hu) (Translation.act_Y σ hW)
  apply Units.ext
  exact (DFunLike.congr_fun he f.val).trans
    (congrArg t (show coefficientAction σ hW f.val = f.val from congrArg Units.val hf))

