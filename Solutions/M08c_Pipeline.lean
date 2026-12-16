import Solutions.M08c2b_Inputs
import Solutions.M08_CofactorCoordsProg

noncomputable section
namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP BinaryPT
set_option maxHeartbeats 2000000

namespace M08c2.Pipeline
open M08c2.Circle

section Divisors
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
    {G : CurvePackage I} (U : QuarticCirclePresentation G)

/-- The sum fixes the second point, so it suffices to test the image of the first. -/
lemma divisor_iff (a b : Gamma U) :
    (∃ D, U.divisors D = {a,b}) ↔
      a + b = U.twisted G.core.b ∧ (U.sigma a = a ∨ U.sigma a = b) := by
  constructor
  · rintro ⟨d,hd⟩
    have hs := U.divisor_sum d
    have hf := U.divisor_fixed d
    rw [hd,Multiset.sum_pair] at hs
    rw [hd, map_pair] at hf
    have hm : U.sigma a ∈ ({a,b} : Multiset _) := by rw [← hf]; simp
    exact ⟨hs,by simpa using hm⟩
  · rintro ⟨hs,ha⟩
    refine (U.divisor_complete a b hs ?_).exists
    have hf : U.sigma a + U.sigma b = a + b := by rw [← map_add,hs,U.twisted_fixed]
    rw [map_pair]
    rcases ha with ha|ha
    · rw [ha] at hf
      rw [ha,add_left_cancel hf]
    · rw [ha,add_comm a b] at hf
      rw [ha,add_left_cancel hf,Multiset.pair_comm]
end Divisors

variable {p : ℕ} [NeZero p] {FR : FieldsAndRootsPackage p} {EP : ExecCurvePackage p FR}
  {U : ∀ x, QuarticCirclePresentation (EP.G x)} [∀ x, Pack (U x).k2]

lemma listedT1 (EP : ExecCurvePackage p FR) (hp3 : 3 ≤ p) :
    Listed (roughWord p) (fun x => T1 (EP.G x)) := by
  refine points EP.pfield_k EP.elems_k_P EP.elems_k_complete
    (twist EP.pfield_k EP.prog.E1_P (etaP EP)) ?_
  intro x
  let _ := M05a.mkElliptic _ (EP.G x).core.E1_separable (M05a.two_ne hp3)
  exact M04b.twist_elliptic _ (EP.G x).core.eta_nonzero

lemma listedT0 (ht : Listed (roughWord p) (fun x => T1 (EP.G x))) :
    Listed (roughWord p) (fun x => T0Nonzero (EP.G x)) := by
  classical
  obtain ⟨l,hl,cl⟩ := ht
  have E := twist EP.pfield_k EP.prog.E1_P (etaP EP)
  refine restrictList (r := fun x r => r ∈ twoImage (T1 (EP.G x)) ∧ r ≠ 0) hl ?_
    (fun _ _ _ => cl ..)
  intro J Y σ h r _ hr
  have hd : P Y (fun j => (l (σ j)).any fun t => decide (t + t = r j)) := by
    apply (hl.pull h).any
    intro L Z τ g t _ ht
    exact (addPt (EP.pfield_k.pull (h.trans g)) (E.pull (h.trans g)) ht ht).eq (hr.pull g)
  have hz := zeroPt Y (fun j => (EP.G (σ j)).core.E1.twist (EP.G (σ j)).core.eta)
  apply (hd.band (hr.eq hz).bnot).congr
  intro j
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,cl,twoImage,two_smul]

lemma listedPairs (F : Ready EP U) (hg : Listed (roughWord p) (fun x => Gamma (U x))) :
    Listed (roughWord p) (fun x => Pair (U x)) := by
  classical
  have E := mapCurve F.embed EP.prog.E1_P
  obtain ⟨m,hm,cm⟩ := hg.prod hg
  let _ := F.K.faithful
  refine restrictList (r := fun x z => ∃ D, (U x).divisors D = {z.1,z.2}) hm ?_
    (fun _ _ _ => cm ..)
  intro J Y σ h z _ hz
  have s := F.sigma h hz.fst
  apply (((addPt (F.K.pull h) (E.pull h) hz.fst hz.snd).eq (F.twist h (EP.prog.b_P.pull h))).band
    ((s.eq hz.fst).bor (s.eq hz.snd))).congr
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact (divisor_iff _ _ _).symm

section Weights
open Polynomial
variable {k K : Type} [Field k] [Field K] [Algebra k K]
    (H : HermitianPlane (k := k) (k2 := K)) {q : ℕ}

lemma plane_zero (hq : 1 < q) :
    H.polynomial q = 0 ↔ H.e = 0 ∧ H.f = 0 ∧ H.lambda = 0 := by
  constructor
  · intro h
    have hc (n : ℕ) := congrArg (fun P : K[X] => P.coeff n) h
    have he := hc (q+1)
    have hf := hc 0
    have hl := hc 1
    simp only [HermitianPlane.polynomial,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,
      coeff_C,coeff_zero] at he hf hl
    simp [hq.ne,show q ≠ 0 by omega,show 0 ≠ q by omega] at he hf hl
    exact ⟨he,hf,hl⟩
  · rintro ⟨he,hf,hl⟩
    simp [HermitianPlane.polynomial,he,hf,hl,zero_pow (by omega : q ≠ 0)]

lemma weight_none [DecidableEq k] [DecidableEq K] (hq : 1 < q) :
    H.rootWeight q none = if H.e = 0 then (if H.lambda = 0 then q+1 else 1) else 0 := by
  rw [HermitianPlane.rootWeight]
  split_ifs with he hl
  · simp [HermitianPlane.polynomial,he,hl,zero_pow (by omega : q ≠ 0)]
  · have hd : (H.polynomial q).natDegree = q := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · simp only [HermitianPlane.polynomial,he,map_zero,zero_mul,zero_add]
        compute_degree!
        exact hq.le
      · simp only [HermitianPlane.polynomial,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
        simp [hq.ne',show q ≠ 0 by omega,hl]
    rw [hd]; omega
  · have hd : (H.polynomial q).natDegree = q+1 := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · unfold HermitianPlane.polynomial
        compute_degree!
      · simp only [HermitianPlane.polynomial,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
        simp [he,show q ≠ 0 by omega]
    rw [hd,Nat.sub_self]

/-- A factor nonzero at the evaluation point contributes no multiplicity. -/
lemma multiplicity {P B : K[X]} {w : K} {m : ℕ} (hn : P ≠ 0)
    (h : P = (X - C w)^m * B) (hb : B.eval w ≠ 0) : P.rootMultiplicity w = m := by
  rw [h,rootMultiplicity_mul (by rwa [← h]),rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero (show ¬ B.IsRoot w from hb),Nat.add_zero]

omit [NeZero p] in
/-- In characteristic p the translated polynomial has only four possible powers. -/
lemma weight_some [DecidableEq K] [Fact p.Prime] [CharP K p] {m : ℕ}
    (hpow : q = p ^ m) (hq : 1 < q) (hn : H.polynomial q ≠ 0) (w : K) :
    H.rootWeight q (some w) =
      if (H.polynomial q).eval w = 0 then
        if algebraMap k K H.e * w^q + H.lambda = 0 then
          if algebraMap k K H.e * w + H.lambda^q = 0 then q+1 else q
        else 1
      else 0 := by
  let t := X - C w
  let a := algebraMap k K H.e
  let b := a * w^q + H.lambda
  let c := a * w + H.lambda^q
  have ht : t^q = X^q - C (w^q) := by
    unfold t
    rw [hpow,map_pow,sub_pow_char_pow (p := p)]
  have expand : H.polynomial q =
      C ((H.polynomial q).eval w) + C b * t + C c * t^q + C a * t^(q+1) := by
    rw [pow_succ t,ht]
    simp only [HermitianPlane.polynomial,a,b,c,t,eval_add,eval_mul,eval_pow,eval_C,eval_X,
      map_add,map_mul,map_pow,pow_succ]
    ring
  rw [HermitianPlane.rootWeight]
  split
  next hw =>
    rw [hw,map_zero,zero_add] at expand
    by_cases hb : b = 0
    · rw [ite_eq_left hb]
      rw [hb,map_zero,zero_mul,zero_add] at expand
      by_cases hc : c = 0
      · rw [ite_eq_left hc]
        rw [hc,map_zero,zero_mul,zero_add,mul_comm] at expand
        apply multiplicity hn expand
        intro h
        rw [eval_C] at h
        exact hn (by rw [expand,h,map_zero,mul_zero])
      · rw [ite_eq_right hc]
        apply multiplicity (B := C c + C a * t) hn
        · rw [expand,pow_succ]; unfold t; ring
        · simpa [t] using hc
    · rw [ite_eq_right hb]
      apply multiplicity (B := C b + C c * t^(q-1) + C a * t^q) hn
      · have hs : t^(q-1)*t = t^q := by rw [← pow_succ,Nat.sub_add_cancel hq.le]
        rw [expand,pow_succ,pow_one]
        change _ = t * _
        linear_combination -C c * hs
      · simpa [t,zero_pow (by omega : q-1 ≠ 0),zero_pow (by omega : q ≠ 0)] using hb
  next hw => exact rootMultiplicity_eq_zero hw

end Weights

def asPlane {k K : Type} [Field k] [Field K] [Algebra k K] (a : k × k × K) :
    HermitianPlane (k := k) (k2 := K) := ⟨a.1,a.2.1,a.2.2⟩

lemma coordP {J : Type} {Y : J → Tree} {K : J → Type} [∀ j, Field (K j)]
    [∀ j, Pack (K j)] (L : PField Y K) {z : ∀ j, Option (K j)} (hz : P Y z) :
    P Y (fun j => (p1Coordinates (z j) 0,p1Coordinates (z j) 1)) :=
  ((hz.getD L.one).pair (hz.isNone.bite L.zero L.one)).congr fun j => by cases z j <;> rfl

section Programs
variable {J : Type} {Y : J → Tree} {σ : J → RoughInput p}
  {a : ∀ j, (EP.G (σ j)).fiber.k × (EP.G (σ j)).fiber.k × (U (σ j)).k2}

lemma segreP (F : Ready EP U) (h : BinaryPT.Sub (roughWord p) Y σ) (ha : P Y a)
    {t : ∀ j, Gamma (U (σ j))} (ht : P Y t) :
    P Y (fun j => (asPlane (a j)).evalSegre (auxiliaryQ p (σ j).val.n)
      ((U (σ j)).plus (t j)) ((U (σ j)).minus (t j))) := by
  have K := F.K.pull h
  have E := (mapCurve F.embed EP.prog.E1_P).pull h
  have u := coordP K (F.plus h ht)
  have v := coordP K (F.plus h (addPt K E ht (F.rat h (EP.prog.Rstar_P.pull h))))
  have e := F.embed h ha.fst
  have f := F.embed h ha.snd.fst
  have l := ha.snd.snd
  simp_rw [QuarticCirclePresentation.minus_translation]
  exact K.add (K.add (K.add (K.mul (K.mul e u.fst) v.fst) (K.mul (K.mul l u.fst) v.snd))
    (K.mul (K.mul (K.pow l (EP.H.q.pull h)) u.snd) v.fst)) (K.mul (K.mul f u.snd) v.snd)

lemma q_gt_one (EP : ExecCurvePackage p FR) (x : RoughInput p) : 1 < auxiliaryQ p x.val.n := by
  rw [← (EP.G x).fiber.card_k]
  exact Fintype.one_lt_card

lemma rootWeightP (hp : Nat.Prime p) (F : Ready EP U) (h : BinaryPT.Sub (roughWord p) Y σ)
    (ha : P Y a) (hn : ∀ j, (asPlane (a j)).polynomial (auxiliaryQ p (σ j).val.n) ≠ 0)
    {z : ∀ j, Option (U (σ j)).k2} (hz : P Y z) :
    P Y (fun j => (asPlane (a j)).rootWeight (auxiliaryQ p (σ j).val.n) (z j)) := by
  have q := EP.H.q.pull h
  have q1 := q.nadd (P.const Y 1)
  have K := F.K.pull h
  have l := ha.snd.snd
  apply hz.optionCases
  · intro L Z τ g he
    have k := EP.pfield_k.pull h
    apply (((k.eq ha.fst k.zero).ite ((K.eq l K.zero).ite q1 (P.const Y 1))
      (P.const Y 0)).pull g).congr
    intro i
    rw [he,weight_none _ (q_gt_one EP _)]
    rfl
  · intro L Z τ g w hw pw
    have B := K.pull g
    have e := (F.embed h ha.fst).pull g
    have f := (F.embed h ha.snd.fst).pull g
    have b := l.pull g
    have c := (K.pow l q).pull g
    have y := B.pow pw (q.pull g)
    have ev := B.add (B.add (B.add (B.mul e (B.pow pw (q1.pull g))) (B.mul b pw)) (B.mul c y)) f
    have d := B.add (B.mul e y) b
    have r := B.add (B.mul e pw) c
    apply ((B.eq ev B.zero).ite ((B.eq d B.zero).ite
      ((B.eq r B.zero).ite (q1.pull g) (q.pull g)) (P.const Z 1)) (P.const Z 0)).congr
    intro i
    let x := σ (τ i)
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : CharP (U x).k2 p := CharP.of_ringHom_of_ne_zero
      (algebraMap (EP.G x).fiber.k (U x).k2) p (NeZero.ne p)
    have hq : auxiliaryQ p x.val.n = p ^ (auxiliaryExponent p x.val.n * 2) := by
      rw [pow_mul]; rfl
    rw [hw,weight_some _ hq (q_gt_one EP x) (hn _)]
    simp only [HermitianPlane.polynomial,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    rfl
end Programs

/-- Search the coefficient triples using the four points of the translated divisors. -/
lemma plane (hp : Nat.Prime p) (F : Ready EP U) :
    PF₂ (roughWord p) (fun x => Circle.weight (U x)) := by
  classical
  have hk : Listed (roughWord p) (fun x => (EP.G x).fiber.k) :=
    ⟨_,EP.elems_k_P,EP.elems_k_complete⟩
  have hK : Listed (roughWord p) (fun x => (U x).k2) := F.elems
  let fits x (s : Sec (U x)) (a : (EP.G x).fiber.k × (EP.G x).fiber.k × (U x).k2) :=
    (asPlane a).polynomial (auxiliaryQ p x.val.n) ≠ 0 ∧
      ∀ t, t ∈ ((U x).divisors (label (U x) s.2.1)).map (· - (U x).twisted s.1.val) +
        ((U x).divisors (label (U x) s.2.2)).map (· + (U x).twisted s.1.val) →
          (asPlane a).evalSegre (auxiliaryQ p x.val.n) ((U x).plus t) ((U x).minus t) = 0
  have exists_plane x s : ∃ a, fits x s a := by
    let H := (U x).planes s.1 (label (U x) s.2.1) (label (U x) s.2.2)
    exact ⟨(H.e,H.f,H.lambda),(U x).plane_nonzero _ _ _,
      fun t => ((U x).plane_section _ _ _ t).mpr⟩
  have test : PF₂ (roughWord p) (fun x s a => decide (fits x s a)) := by
    intro J Y σ h s a hs ha
    have k := EP.pfield_k.pull h
    have K := F.K.pull h
    have E := (mapCurve F.embed EP.prog.E1_P).pull h
    have nz := ((k.eq ha.fst k.zero).band
      ((k.eq ha.snd.fst k.zero).band (K.eq ha.snd.snd K.zero))).bnot
    have r := F.twist h hs.fst.subtypeVal
    have d := hs.snd.fst.subtypeVal
    have e := hs.snd.snd.subtypeVal
    have van {t : ∀ j, Gamma (U (σ j))} (ht : P Y t) :=
      K.eq (segreP F h ha ht) K.zero
    apply (nz.band (((van (subPt K E d.fst r)).band (van (subPt K E d.snd r))).band
      ((van (addPt K E e.fst r)).band (van (addPt K E e.snd r))))).congr
    intro j
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
      fits,ne_eq,plane_zero _ (q_gt_one EP _),label_eq,map_pair,Multiset.mem_add]
    simp [asPlane,or_imp,forall_and]
  obtain ⟨sel,hsel,hspec⟩ := (hk.prod (hk.prod hK)).select fits test exists_plane
  intro J Y σ h s z hs hz
  apply (rootWeightP hp F h (hsel h hs) (fun j => (hspec (σ j) (s j)).1) hz).congr
  intro j
  have ha := hspec (σ j) (s j)
  exact F.unique _ _ _ _ _ ha.1 ha.2 _

end M08c2.Pipeline

open M08c2.Pipeline M08c2.Circle

theorem sol_m08c2b_pipeline_of_exec (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (A : OddIngredients p)
    (FR : FieldsAndRootsPackage p)
    (EP : ExecCurvePackage p FR)
    (hCentered : ∀ (x : RoughInput p) (G : CurvePackage (FR.base.model x)),
      CenteredCircleTableExists G) :
    Nonempty (CofactorProgPackage p) := by
  obtain ⟨T,pk,F⟩ := ready EP hp3 hCentered
  let U x := (T x).presentation
  have ht := listedT1 EP hp3
  have hK : Listed (roughWord p) (fun x => (U x).k2) := F.elems
  have hg : Listed (roughWord p) (fun x => Gamma (U x)) := by
    obtain ⟨l,hl,cl⟩ := hK
    exact M08c2.points F.K hl cl (mapCurve F.embed EP.prog.E1_P) fun x =>
      M05a.ell_map _ _ (M05a.mkElliptic _ (EP.G x).core.E1_separable (M05a.two_ne hp3))
  have hd := listedPairs F hg
  have hs : Listed (roughWord p) (fun x => Sec (U x)) := (listedT0 ht).prod (hd.prod hd)
  have ho : Listed (roughWord p) (fun x => RawSamples (EP.G x)) :=
    ⟨_,EP.prog.rawSamples_P,EP.prog.rawSamples_complete⟩
  have rows : Listed (roughWord p) (fun x => Rows (U x)) := ht.sum (hg.sum (hs.sum ho))
  have aux : Listed (roughWord p) (fun x => M08c.Circle.Aux (U x)) := ht.sum hK.option
  obtain ⟨rs,hr,cr⟩ := rows
  obtain ⟨fs,hf,cf⟩ := aux
  obtain ⟨v,hv,hl⟩ := lifts U ht
  have inputs := makeInputs F hp3 v hv hl (plane hp F)
  obtain ⟨coords,hP,hcorr⟩ := solveReadout A inputs hl hr cr hf cf
    EP.prog.rawSamples_P EP.prog.rawSamples_complete
  exact ⟨⟨coords,hP,hcorr⟩⟩

#print axioms sol_m08c2b_pipeline_of_exec

end FixedDLP.Prove2Me
