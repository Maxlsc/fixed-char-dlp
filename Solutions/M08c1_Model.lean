import Solutions.M08c1_Enumeration

/-! Input field and degrees used in the tower. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

open M08b

variable {p : ℕ} [NeZero p] [Fact p.Prime]

abbrev raw (x : RoughInput p) : ValidRaw p := ⟨x.val,x.property.1⟩

def changeQuotient {K : Type} [Field K] {f g : Polynomial K} (h : f = g) :
    AdjoinRoot f ≃+* AdjoinRoot g := h ▸ RingEquiv.refl _

theorem changeQuotient_mk {K : Type} [Field K] {f g : Polynomial K} (h : f = g)
    (a : Polynomial K) :
    changeQuotient h (AdjoinRoot.mk f a) = AdjoinRoot.mk g a := by
  subst g
  rfl

variable (A : OddIngredients p)

theorem mod_eq (x : RoughInput p) : poly x.val.f = Synthetic.poly (modulus A (raw x)).cs :=
  (coeffs_poly x.val.f).symm

def quotient (x : RoughInput p) : AdjoinRoot (poly x.val.f) ≃+* Ext A (raw x) :=
  (changeQuotient (mod_eq A x)).trans
    (VectorField.equivalence (modulus A (raw x)).cs x.val.n).symm.toRingEquiv

theorem rep (x : RoughInput p) (w : Word p) (hw : w.length = x.val.n) :
    VectorField.ofList (modulus A (raw x)).cs x.val.n (coeffs w) =
      quotient A x (AdjoinRoot.mk (poly x.val.f) (poly w)) := by
  let M := modulus A (raw x)
  have hd : (Synthetic.poly (coeffs w)).natDegree < x.val.n := by
    by_cases hz : Synthetic.poly (coeffs w) = 0
    · rw [hz,Polynomial.natDegree_zero]; exact M.pos
    · simpa [coeffs,hw] using VectorField.Cost.top_lt _ hz
  unfold quotient
  rw [RingEquiv.trans_apply, changeQuotient_mk]
  apply (VectorField.equivalence M.cs x.val.n).injective
  rw [show ∀ z, VectorField.equivalence M.cs x.val.n
      ((VectorField.equivalence M.cs x.val.n).symm.toRingEquiv z) = z from
      (VectorField.equivalence M.cs x.val.n).apply_symm_apply]
  change AdjoinRoot.mk _ (VectorField.repr _) = _
  rw [VectorField.repr_ofList _ hd,coeffs_poly]

omit [NeZero p] in
theorem unitPeriod {L : Type} [Field L] {f g : Polynomial (ZMod p)}
    (e : AdjoinRoot f ≃+* L) (u : Lˣ) (h : (u : L) = e (AdjoinRoot.mk f g)) (j : ℕ) :
    f ∣ g^j - 1 ↔ u^j = 1 := by
  rw [← AdjoinRoot.mk_eq_mk, ← e.injective.eq_iff, ← Units.val_inj]
  simp only [map_pow,map_one,Units.val_pow_eq_pow_val,Units.val_one,h]

def model (x : RoughInput p) : FieldModel p x.val.n x.val.f x.val.g x.val.h := by
  obtain ⟨_,_,_,_,_,hg,_,hh,_⟩ :=
    (A.bridge.1 _ _ _ _).mp x.property.1
  let u := Units.mk0 _ (baseElement_ne_zero A (raw x))
  let v := Units.mk0 _ (targetElement_ne_zero A (raw x))
  have hu : u.val = quotient A x (AdjoinRoot.mk (poly x.val.f) (poly x.val.g)) :=
    rep A x _ hg
  have hv : v.val = quotient A x (AdjoinRoot.mk (poly x.val.f) (poly x.val.h)) :=
    rep A x _ hh
  refine { F := Ext A (raw x)
           cardinality := ?_
           quotient := quotient A x
           gUnit := u
           hUnit := v
           g_rep := hu
           h_rep := hv
           g_period := unitPeriod _ _ hu
           h_period := unitPeriod _ _ hv
           power := ?_ }
  · exact (modulus A (raw x)).card.trans (by rw [ZMod.card])
  · intro j
    rw [← AdjoinRoot.mk_eq_mk, ← (quotient A x).injective.eq_iff, ← Units.val_inj]
    simp only [map_pow,Units.val_pow_eq_pow_val,hu,hv]

abbrev baseDeg (x : RoughInput p) := auxiliaryExponent p x.val.n * 2
abbrev ambDeg (x : RoughInput p) := extensionDegree x.val.n

omit [Fact p.Prime] in
theorem baseDeg_pos (x : RoughInput p) : 0 < baseDeg x := by
  unfold baseDeg auxiliaryExponent
  omega

omit [Fact p.Prime] in
theorem q_eq (x : RoughInput p) : auxiliaryQ p x.val.n = p ^ baseDeg x := by
  rw [baseDeg,pow_mul]; rfl

def baseMod (x : RoughInput p) := primeMod p (baseDeg x) (baseDeg_pos x)

omit [Fact p.Prime] in
theorem facts (x : RoughInput p) (H : OddIngredients p) : ParameterFacts p x.val.n :=
  (H.schedule _ ((H.bridge.1 _ _ _ _).mp x.property.1).1).1

structure Programs (p : ℕ) [NeZero p] : Prop where
  b : P (roughWord p) baseDeg
  bs : Small (roughWord p) baseDeg
  d : P (roughWord p) ambDeg
  ds : Small (roughWord p) ambDeg
  s : P (roughWord p) (fun x => auxiliaryS p x.val.n)
  q : P (roughWord p) (fun x => auxiliaryQ p x.val.n)
  qs : Small (roughWord p) (fun x => auxiliaryQ p x.val.n)
  size : Small (roughWord p) (fun x => p ^ baseDeg x)

theorem rawProgram (p : ℕ) [NeZero p] : P (roughWord p)
    (fun x => (x.val.n,(x.val.f,(x.val.g,x.val.h)))) := P.input _

include A in
theorem programs : Programs p := by
  have h := rawProgram p
  have hn : Small (roughWord p) (fun x => x.val.n) :=
    h.snd.fst.length_small.mono fun x => by
      have he := ((A.bridge.1 _ _ _ _).mp x.property.1).2.1
      change x.val.n ≤ x.val.f.length
      omega
  have hp := (Fact.out : Nat.Prime p)
  obtain ⟨hd,_,_,he,hs,hq,hqs,_⟩ := parameterPrograms p hp h.fst hn (fun x => facts x A)
  have ht := hqs.congr q_eq
  exact ⟨he.nmul (P.const _ 2), ht.mono fun x => (Nat.lt_pow_self hp.one_lt).le,
    hd, (Small.const _ 4).max ((Small.const _ 2).lcm hn), hs,hq,hqs,ht⟩

end FixedDLP.Prove2Me.M08c1
