import Solutions.M08c2_Poly
import Solutions.M08_CofactorCoordsProg
import Solutions.M08b_FieldProg

noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open FixedPrimeDLP Polynomial BinaryTwo BinaryPT M06
set_option maxHeartbeats 1500000

variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
    {F : Fiber p n I} {D : InterpolationInstance F}

namespace Decode
private theorem samples_large (D : InterpolationInstance F) (P : ParameterFacts p n) :
    factorDegree n * extensionDegree n * auxiliaryS p n < Fintype.card (Samples D) := by
  change _ < Fintype.card ↥(omega (auxiliaryQ p n) D.cubic)
  rw [Fintype.card_coe]
  have hs := (m06_interpolation_scale_bounds p n P).1
  have hp := D.sample_size
  rw [auxiliaryQ, pow_two] at hp ⊢
  have hmul := Nat.mul_le_mul_right (auxiliaryS p n) hs
  rw [multiplicityParameter, Nat.add_mul] at hmul
  have h : 8 * (2 * factorDegree n * extensionDegree n) * auxiliaryS p n =
      16 * (factorDegree n * extensionDegree n * auxiliaryS p n) := by ring
  rw [h] at hmul
  omega

def fit (D : InterpolationInstance F) (zs : List (Samples D)) (R : Samples D → F.J) :=
  toPoly (Fit.decode (FitLeft.sol (factorDegree n * extensionDegree n) (auxiliaryS p n)
    zs (point D) R))

lemma fit_spec (P : ParameterFacts p n) (zs : List (Samples D)) (hz : ∀ z, z ∈ zs)
    {x : ℕ} (hx : x < fiberGroupSize p n) (u : F.Jˣ) :
    ∃ v : RoundPair D (M06.table D x u), Minimal v ∧
      fit D zs (M06.table D x u) = (v.left, v.right) := by
  obtain ⟨w,_⟩ := m06_true_pair D P hx u
  let R := M06.table D x u
  let t := point D
  let c := Fit.decode (FitLeft.sol (factorDegree n * extensionDegree n)
    (auxiliaryS p n) zs t R)
  obtain ⟨hn,he⟩ := FitLeft.fits_sol zs hz t R _ _ w.left_degree w.right_degree
    ⟨w.normalization,w.equations⟩
  have hl : (toPoly c).1 ≠ 0 := by
    intro h
    exact zero_ne_one ((by rw [h,coeff_zero] : 0 = (toPoly c).1.coeff 0).trans hn)
  have hr : (toPoly c).2 ≠ 0 := by
    intro h
    apply hl
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun z => t z ^ auxiliaryS p n)
    · intro a b hab
      apply Subtype.ext
      apply (m06_sPower_bijective F).injective
      apply (algebraMap F.k F.J).injective
      rw [map_pow,map_pow]
      exact hab
    · intro z
      change (toPoly c).1.eval _ = _
      exact (he z).trans (by change R z * (toPoly c).2.eval _ = _; rw [h,eval_zero,mul_zero])
    · exact (toPoly_degree c).1.trans_lt (samples_large D P)
  refine ⟨⟨_,_,hl,hr,hn,(toPoly_degree c).1,(toPoly_degree c).2,he⟩,fun v => ?_,rfl⟩
  exact FitLeft.minimal zs t R _ _ v.left_degree v.right_degree ⟨v.normalization,v.equations⟩

lemma shift_eq (D : InterpolationInstance F) (x t : ℕ) (u : F.Jˣ) :
    M06.table D ((x+t) % fiberGroupSize p n) u =
    fun z => M06.table D x u z * D.factor.eval (point D z) ^ t := by
  funext z
  let a := D.factor.eval (point D z)
  have ha : a ≠ 0 := D.eval_nonzero z.val z.property
  have hp : a ^ fiberGroupSize p n = 1 := by
    rw [fiberGroupSize, ← F.card_J]
    exact FiniteField.pow_card_sub_one_eq_one _ ha
  change (u : F.J) * a^((x+t) % fiberGroupSize p n) = (u : F.J) * a^x * a^t
  rw [mul_assoc, ← pow_add]
  conv => rhs; rhs; rhs; rw [← Nat.mod_add_div (x+t) (fiberGroupSize p n)]
  rw [pow_add, pow_mul, hp, one_pow, mul_one]

private theorem q_iterate {p n : Nat} [NeZero p]
    {f g h : Word p} {I : FieldModel p n f g h} (F : Fiber p n I) (j : Nat) (x : F.J) :
    (F.qFrobenius ^ j) x = x ^ (auxiliaryQ p n ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    change (F.qFrobenius)^[j+1] x = _
    rw [Function.iterate_succ_apply']
    change F.qFrobenius ((F.qFrobenius ^ j) x) = _
    rw [ih, F.qFrobenius_apply, ← pow_mul, pow_succ]

variable {A : Type} {T : A → Tree} {n : A → ℕ}
    {f g h : A → Word p} {I : ∀ i, FieldModel p (n i) (f i) (g i) (h i)}
    {F : ∀ i, Fiber p (n i) (I i)} {D : ∀ i, InterpolationInstance (F i)}
    [∀ i, Pack (F i).J] [∀ i, Pack (F i).k]
    {zs : ∀ i, List (Samples (D i))} {x : A → ℕ} {u : ∀ i, (F i).Jˣ}

structure Data (T : A → Tree) (D : ∀ i, InterpolationInstance (F i))
    (zs : ∀ i, List (Samples (D i))) : Prop where
  facts : ∀ i, ParameterFacts p (n i)
  K : PField T (fun i => (F i).J)
  embed : PF T (fun i => point (D i))
  factor : PolyP T (fun i => (D i).factor)
  samples : P T zs
  complete : ∀ i z, z ∈ zs i
  d : P T (fun i => extensionDegree (n i))
  ds : Small T (fun i => extensionDegree (n i))
  r : P T (fun i => factorDegree (n i))
  s : P T (fun i => auxiliaryS p (n i))
  ss : Small T (fun i => auxiliaryS p (n i))

theorem roundP (B : Data T D zs) (hx : ∀ i, x i < fiberGroupSize p (n i))
    (hR : PF T (fun i => M06.table (D i) (x i) (u i))) :
    ∃ v : ∀ i, RoundPair (D i) (M06.table (D i) (x i) (u i)),
      (∀ i, Minimal (v i)) ∧
      PF T (fun i j => factorMultiplicity (sFactor (D i) j) (v i).left) ∧
      PF T (fun i j => factorMultiplicity (qFactor (D i) j) (v i).right) := by
  choose v hv he using fun i => fit_spec (B.facts i) (zs i) (B.complete i) (hx i) (u i)
  have hd := B.r.nmul B.d
  have hr : Small T (fun i => factorDegree (n i)) := (Small.const T 2).mono fun i => by
    rcases factorDegree_cases (n i) with h|h <;> omega
  have hds := hr.mul B.ds
  have hp : PF T (fun i => FitLeft.sol (factorDegree (n i)*extensionDegree (n i))
      (auxiliaryS p (n i)) (zs i) (point (D i)) (M06.table (D i) (x i) (u i))) := by
    apply FitLeft.solP B.K hd hds B.s B.ss B.samples <;> first | exact B.embed | exact hR
  have hn := (hd.nmul B.s).succ
  have hns := (hds.mul B.ss).succ
  have hl : PolyP T (fun i => (v i).left) := by
    let L i := (Fit.decode (FitLeft.sol (factorDegree (n i)*extensionDegree (n i))
      (auxiliaryS p (n i)) (zs i) (point (D i)) (M06.table (D i) (x i) (u i)))).1
    have hL : PF T L := by intro J Y σ a j hj; exact hp a hj.inl
    exact ⟨_,hn.ofFn hns hL,fun i => (Synthetic.poly_ofFn _).trans (congrArg Prod.fst (he i))⟩
  have hr' : PolyP T (fun i => (v i).right) := by
    let L i := (Fit.decode (FitLeft.sol (factorDegree (n i)*extensionDegree (n i))
      (auxiliaryS p (n i)) (zs i) (point (D i)) (M06.table (D i) (x i) (u i)))).2
    have hL : PF T L := by intro J Y σ a j hj; exact hp a hj.inr
    exact ⟨_,hn.ofFn hns hL,fun i => (Synthetic.poly_ofFn _).trans (congrArg Prod.snd (he i))⟩
  have hq {J : Type} {Y : J → Tree} {σ : J → A} (a : BinaryPT.Sub T Y σ)
      {j : ∀ t, Fin (extensionDegree (n (σ t)))} (hj : P Y j) :
      PolyP Y (fun t => qFactor (D (σ t)) (j t)) := by
    have hc := ((B.s.npow_const 2).pull a).npow hj.finVal
      ((B.ds.pull a).mono fun t => (j t).isLt.le)
    apply (B.factor.pull a).map (φ := fun t => (F (σ t)).qFrobenius ^ (j t).val)
    intro L X τ b z hz
    exact ((B.K.pull (a.trans b)).pow hz (hc.pull b)).congr fun _ => (q_iterate ..).symm
  refine ⟨v,hv,?_,?_⟩
  · intro J Y σ a j hj
    apply PolyP.mult _ (hl.pull a) (B.K.pull a)
    apply (hq a hj).map (φ := fun t => (F (σ t)).sFrobenius)
    intro L X τ b z hz
    exact ((B.K.pull (a.trans b)).pow hz (B.s.pull (a.trans b))).congr fun l =>
      ((F (σ (τ l))).sFrobenius_apply _).symm
  · intro J Y σ a j hj
    exact (hq a hj).mult (hr'.pull a) (B.K.pull a)

theorem recoverP (B : Data T D zs) (hm : ∀ i, MultiplicityEstimate (D i))
    (hx : ∀ i, x i < fiberGroupSize p (n i))
    (hR : PF T (fun i => M06.table (D i) (x i) (u i))) :
    P T x := by
  have hq := B.s.npow_const 2
  have hN : P T (fun i => fiberGroupSize p (n i)) :=
    (hq.npow B.d B.ds).nsub (P.const T 1)
  obtain ⟨v,_,hl,hr⟩ := roundP (u := u) B hx hR
  let t := fun i => centeredShift (v i)
  have ht : P T t := by
    unfold t centeredShift
    apply P.nmod _ hN
    apply P.congr (P.nsum (P.ofFn B.d B.ds (f := fun i j =>
      (auxiliaryS p (n i) * (((auxiliaryS p (n i)-1)/2 + auxiliaryS p (n i) -
        factorMultiplicity (sFactor (D i) j) (v i).left % auxiliaryS p (n i)) % auxiliaryS p (n i)) +
        ((auxiliaryS p (n i)-1)/2 + factorMultiplicity (qFactor (D i) j) (v i).right + 1) %
          auxiliaryS p (n i)) * auxiliaryQ p (n i)^j.val) _))
    · exact fun i => Fin.sum_ofFn _
    intro J Y σ a j hj
    have hs := B.s.pull a
    have hc := (hs.nsub (P.const Y 1)).ndiv (P.const Y 2)
    have hhi := ((hc.nadd hs).nsub ((hl a hj).nmod hs)).nmod hs
    have hlo := (hc.nadd (hr a hj)).succ.nmod hs
    exact ((hs.nmul hhi).nadd hlo).nmul ((hq.pull a).npow hj.finVal
      ((B.ds.pull a).mono fun j' => (j j').isLt.le))
  let y i := (x i + t i) % fiberGroupSize p (n i)
  have hy (i) : y i < fiberGroupSize p (n i) := Nat.mod_lt _ (fiberGroupSize_pos (B.facts i))
  have hR' : PF T (fun i => M06.table (D i) (y i) (u i)) := by
    intro J Y σ a j hj
    have k := B.K.pull a
    exact (k.mul (hR a hj) (k.pow ((B.factor.pull a).eval k (B.embed a hj))
      (ht.pull a))).congr fun l => (congrFun (shift_eq _ _ _ _) (j l)).symm
  obtain ⟨w,hw,hl',hr'⟩ := roundP (u := u) B hy hR'
  have hread : P T (fun i => readShiftedExponent (w i)) := by
    unfold readShiftedExponent
    apply P.congr (P.nsum (P.ofFn B.d B.ds (f := fun i j =>
      (auxiliaryS p (n i) * (factorMultiplicity (sFactor (D i) j) (w i).left - 1) +
      (auxiliaryS p (n i) - factorMultiplicity (qFactor (D i) j) (w i).right)) *
        auxiliaryQ p (n i)^j.val) _))
    · exact fun i => Fin.sum_ofFn _
    intro J Y σ a j hj
    have hs := B.s.pull a
    exact ((hs.nmul ((hl' a hj).nsub (P.const Y 1))).nadd (hs.nsub (hr' a hj))).nmul
      ((hq.pull a).npow hj.finVal ((B.ds.pull a).mono fun j' => (j j').isLt.le))
  refine (((hread.nadd hN).nsub ht).nmod hN).congr fun i => ?_
  have hc := first_centered (B.facts i) (hm i) (hx i) (v i)
  rw [read_minimal (B.facts i) (hm i) (hy i) hc (w i) (hw i)]
  exact undo (hx i) (Nat.mod_lt _ (fiberGroupSize_pos (B.facts i)))

#print axioms recoverP

end Decode
end FixedDLP.Prove2Me.M08c2
