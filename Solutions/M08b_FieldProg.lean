import Solutions.M08b_Validation
import Solutions.M08b_Parameters
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.SmoothPH
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Vector

namespace FixedDLP.Prove2Me.M08b

open FixedPrimeDLP FixedDLP BinaryPT BinaryTwo BinaryCircle

variable {p : Nat} [NeZero p] [Fact p.Prime]

abbrev ValidRaw (p : Nat) [NeZero p] := {x : RawInput p // x.Valid}

variable (A : OddIngredients p)

noncomputable def modulus (x : ValidRaw p) :
    Rabin.Modulus (ZMod p) x.val.n := by
  have hv := (A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property
  rcases hv with ⟨hn, hlen, hmon, hdeg, hirr, hglen, hg0, hhLen, hh0⟩
  refine ⟨coeffs x.val.f, ?_, ?_, ?_, ?_⟩
  · rw [coeffs_poly]
    exact hmon
  · rw [coeffs_poly]
    exact hirr
  · rw [coeffs_poly]
    exact hdeg
  · simpa [coeffs] using hlen

abbrev Ext (x : ValidRaw p) := (modulus A x).Extension

noncomputable def baseElement (x : ValidRaw p) : Ext A x :=
  VectorField.ofList (modulus A x).cs x.val.n (coeffs x.val.g)

noncomputable def targetElement (x : ValidRaw p) : Ext A x :=
  VectorField.ofList (modulus A x).cs x.val.n (coeffs x.val.h)

theorem fieldP :
    PField (fun x : ValidRaw p =>
      encode (x.val.n, (x.val.f, (x.val.g, x.val.h)))) (Ext A) := by
  let X := fun x : ValidRaw p => encode (x.val.n, (x.val.f, (x.val.g, x.val.h)))
  let k := fun _ : ValidRaw p => ZMod p
  have hraw : P X (fun x => x.val) :=
    (P.input X).of_encode fun _ => rfl
  have htup : P X (fun x => (x.val.n, (x.val.f, (x.val.g, x.val.h)))) := hraw
  have hn := htup.fst
  have hf := coeffsP htup.snd.fst
  have hfield : PField X k := PField.zmod (P.const X p)
  have hmods : P X (fun x => (modulus A x).cs) := hf
  exact hfield.extensionOfCoeffs (fun x => modulus A x) hmods
    (P.const X (Fintype.card (ZMod p)))

theorem baseElementP :
    P (fun x : ValidRaw p =>
      encode (x.val.n, (x.val.f, (x.val.g, x.val.h))))
      (baseElement A) := by
  let X := fun x : ValidRaw p => encode (x.val.n, (x.val.f, (x.val.g, x.val.h)))
  let k := fun _ : ValidRaw p => ZMod p
  have hraw : P X (fun x => x.val) := (P.input X).of_encode fun _ => rfl
  have htup : P X (fun x => (x.val.n, (x.val.f, (x.val.g, x.val.h)))) := hraw
  have hn := htup.fst
  have hf := coeffsP htup.snd.fst
  have hg := coeffsP htup.snd.snd.fst
  have hfield : PField X k := PField.zmod (P.const X p)
  have hmods : P X (fun x => (modulus A x).cs) := hf
  have hk := hfield.extensionOfCoeffs (fun x => modulus A x) hmods
    (P.const X (Fintype.card (ZMod p)))
  have hns : Small X (fun x => x.val.n) :=
    hmods.length_small.mono fun x => by
      have h := (modulus A x).length
      change (coeffs x.val.f).length = x.val.n + 1 at h
      exact (show x.val.n < (coeffs x.val.f).length by rw [h]; exact Nat.lt_succ_self _).le
  exact hfield.vectorOfList (cs := fun x => (modulus A x).cs) hn hns hg |>.congr fun x => rfl

theorem targetElementP :
    P (fun x : ValidRaw p =>
      encode (x.val.n, (x.val.f, (x.val.g, x.val.h))))
      (targetElement A) := by
  let X := fun x : ValidRaw p => encode (x.val.n, (x.val.f, (x.val.g, x.val.h)))
  let k := fun _ : ValidRaw p => ZMod p
  have hraw : P X (fun x => x.val) := (P.input X).of_encode fun _ => rfl
  have htup : P X (fun x => (x.val.n, (x.val.f, (x.val.g, x.val.h)))) := hraw
  have hn := htup.fst
  have hf := coeffsP htup.snd.fst
  have hh := coeffsP htup.snd.snd.snd
  have hfield : PField X k := PField.zmod (P.const X p)
  have hmods : P X (fun x => (modulus A x).cs) := hf
  have hk := hfield.extensionOfCoeffs (fun x => modulus A x) hmods
    (P.const X (Fintype.card (ZMod p)))
  have hns : Small X (fun x => x.val.n) :=
    hmods.length_small.mono fun x => by
      have h := (modulus A x).length
      change (coeffs x.val.f).length = x.val.n + 1 at h
      exact (show x.val.n < (coeffs x.val.f).length by rw [h]; exact Nat.lt_succ_self _).le
  exact hfield.vectorOfList (cs := fun x => (modulus A x).cs) hn hns hh |>.congr fun x => rfl

theorem baseElement_ne_zero (x : ValidRaw p) : baseElement A x ≠ 0 := by
  rcases (A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property with
    ⟨hn, hflen, hmon, hdeg, hirr, hglen, hg0, hhlen, hh0⟩
  have hpoly0 : Synthetic.poly (coeffs x.val.g) ≠ 0 := by
    intro hz
    apply hg0
    rw [← coeffs_poly]
    exact hz
  have hcoefflen : (coeffs x.val.g).length = x.val.n := by
    simp [coeffs, hglen]
  have hdegG : (Synthetic.poly (coeffs x.val.g)).natDegree < x.val.n := by
    have := VectorField.Cost.top_lt (coeffs x.val.g) hpoly0
    simpa [hcoefflen] using this
  intro hz
  change VectorField.ofList (modulus A x).cs x.val.n (coeffs x.val.g) = 0 at hz
  have hr := congrArg (VectorField.repr (cs := (modulus A x).cs) (d := x.val.n)) hz
  rw [VectorField.repr_ofList _ hdegG] at hr
  have hrepr0 : VectorField.repr (0 : Ext A x) = 0 := by
    ext j
    rw [VectorField.repr_coeff]
    by_cases hj : j < x.val.n
    · simp only [hj, ↓reduceDIte]
      change (VectorField.ofFn (modulus A x).cs (fun _ => (0 : ZMod p))).coeffs
        ⟨j, hj⟩ = 0
      rw [VectorField.coeffs_ofFn]
    · simp [hj]
  rw [hrepr0] at hr
  exact hpoly0 hr

theorem targetElement_ne_zero (x : ValidRaw p) : targetElement A x ≠ 0 := by
  rcases (A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property with
    ⟨hn, hflen, hmon, hdeg, hirr, hglen, hg0, hhlen, hh0⟩
  have hpoly0 : Synthetic.poly (coeffs x.val.h) ≠ 0 := by
    intro hz
    apply hh0
    rw [← coeffs_poly]
    exact hz
  have hcoefflen : (coeffs x.val.h).length = x.val.n := by
    simp [coeffs, hhlen]
  have hdegH : (Synthetic.poly (coeffs x.val.h)).natDegree < x.val.n := by
    have := VectorField.Cost.top_lt (coeffs x.val.h) hpoly0
    simpa [hcoefflen] using this
  intro hz
  change VectorField.ofList (modulus A x).cs x.val.n (coeffs x.val.h) = 0 at hz
  have hr := congrArg (VectorField.repr (cs := (modulus A x).cs) (d := x.val.n)) hz
  rw [VectorField.repr_ofList _ hdegH] at hr
  have hrepr0 : VectorField.repr (0 : Ext A x) = 0 := by
    ext j
    rw [VectorField.repr_coeff]
    by_cases hj : j < x.val.n
    · simp only [hj, ↓reduceDIte]
      change (VectorField.ofFn (modulus A x).cs (fun _ => (0 : ZMod p))).coeffs
        ⟨j, hj⟩ = 0
      rw [VectorField.coeffs_ofFn]
    · simp [hj]
  rw [hrepr0] at hr
  exact hpoly0 hr

noncomputable def trialSplitAt (x : ValidRaw p) :
    BinaryTwo.TrialSplit.Split (2 * auxiliaryQ p x.val.n) (groupSize p x.val.n) := by
  let facts := (A.schedule x.val.n
    ((A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property).1).1
  let bits := p.size * x.val.n
  have hBpos : 0 < 2 * auxiliaryQ p x.val.n :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (Fact.out : Nat.Prime p).pos))
  have hMpos : 0 < groupSize p x.val.n := facts.size_pos
  have hbound : groupSize p x.val.n < 2 ^ bits := by
    have hp2 : p < 2 ^ p.size := Nat.lt_size_self p
    have hpow : p ^ x.val.n ≤ 2 ^ (p.size * x.val.n) := by
      calc
        p ^ x.val.n ≤ (2 ^ p.size) ^ x.val.n :=
          Nat.pow_le_pow_left hp2.le _
        _ = 2 ^ (p.size * x.val.n) := by rw [pow_mul]
    have hpos : 0 < p ^ x.val.n := Nat.pow_pos (Fact.out : Nat.Prime p).pos
    dsimp [groupSize, bits]
    omega
  exact BinaryTwo.TrialSplit.run bits (2 * auxiliaryQ p x.val.n)
    (groupSize p x.val.n) hBpos hMpos hbound

theorem smoothReportP :
    P (fun x : ValidRaw p =>
      encode (x.val.n, (x.val.f, (x.val.g, x.val.h))))
      (fun x => BinaryHermite.Report.ph
        (trialSplitAt A x).S (trialSplitAt A x).factors
        (baseElement A x ^ (trialSplitAt A x).L)
        (targetElement A x ^ (trialSplitAt A x).L)) := by
  let X := fun x : ValidRaw p => encode (x.val.n, (x.val.f, (x.val.g, x.val.h)))
  let k := fun x : ValidRaw p => Ext A x
  have hraw : P X (fun x => x.val) := (P.input X).of_encode fun _ => rfl
  have htup : P X (fun x => (x.val.n, (x.val.f, (x.val.g, x.val.h)))) := hraw
  have hn := htup.fst
  have hf := coeffsP htup.snd.fst
  have hns : Small X (fun x => x.val.n) :=
    hf.length_small.mono fun x => by
      have h := (modulus A x).length
      change (coeffs x.val.f).length = x.val.n + 1 at h
      exact (show x.val.n < (coeffs x.val.f).length by rw [h]; exact Nat.lt_succ_self _).le
  have hfacts (x : ValidRaw p) : ParameterFacts p x.val.n :=
    (A.schedule x.val.n
      ((A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property).1).1
  have hp := parameterPrograms p (Fact.out : Nat.Prime p) hn hns hfacts
  rcases hp with ⟨hext, hm, hthreshold, hexp, hS, hQ, hQs, hM, hB, hBs, hbits, hbitss⟩
  have hMbound (x : ValidRaw p) :
      groupSize p x.val.n < 2 ^ (p.size * x.val.n) := by
    have hp2 : p < 2 ^ p.size := Nat.lt_size_self p
    have hpow : p ^ x.val.n ≤ 2 ^ (p.size * x.val.n) := by
      calc
        p ^ x.val.n ≤ (2 ^ p.size) ^ x.val.n :=
          Nat.pow_le_pow_left hp2.le _
        _ = 2 ^ (p.size * x.val.n) := by rw [pow_mul]
    have hpos : 0 < p ^ x.val.n := Nat.pow_pos (Fact.out : Nat.Prime p).pos
    dsimp [groupSize]
    omega
  have hBpos (x : ValidRaw p) : 0 < 2 * auxiliaryQ p x.val.n :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (Fact.out : Nat.Prime p).pos))
  have hMpos (x : ValidRaw p) : 0 < groupSize p x.val.n := hfacts x |>.size_pos
  let z := trialSplitAt A
  have htrial := trialSplitP hbits hbitss hB hBs hM hBpos hMpos hMbound
  have hL : P X (fun x => (z x).L) := htrial.fst
  have hSval : P X (fun x => (z x).S) := by
    apply (hM.ndiv hL).congr
    intro x
    have hLp : 0 < (z x).L := Nat.pos_of_mul_pos_left (by
      rw [(z x).mul]
      exact hMpos x)
    exact Nat.div_eq_of_eq_mul_left hLp (z x).mul.symm
  have hF : P X (fun x => SmoothSplit.factors (z x).factors) := htrial.snd
  have hK : PField X k := fieldP A
  have hbg : P X (fun x => baseElement A x ^ (z x).L) :=
    hK.pow (baseElementP A) hL
  have htg : P X (fun x => targetElement A x ^ (z x).L) :=
    hK.pow (targetElementP A) hL
  have hbound (x : ValidRaw p) (r : Nat) (hr : Nat.Prime r) (hd : r ∣ (z x).S) :
      r ≤ 2 * auxiliaryQ p x.val.n := (z x).support r hr hd
  exact hK.phFactors (fun x => (z x).factors) hSval hF hBs hbound hbg htg


theorem trialDataP :
    P (fun x : ValidRaw p =>
      encode (x.val.n, (x.val.f, (x.val.g, x.val.h))))
      (fun x => ((trialSplitAt A x).L,
        SmoothSplit.factors (trialSplitAt A x).factors)) := by
  let X := fun x : ValidRaw p => encode (x.val.n, (x.val.f, (x.val.g, x.val.h)))
  have hraw : P X (fun x => x.val) := (P.input X).of_encode fun _ => rfl
  have htup : P X (fun x => (x.val.n, (x.val.f, (x.val.g, x.val.h)))) := hraw
  have hn := htup.fst
  have hf := coeffsP htup.snd.fst
  have hns : Small X (fun x => x.val.n) :=
    hf.length_small.mono fun x => by
      have h := (modulus A x).length
      change (coeffs x.val.f).length = x.val.n + 1 at h
      exact (show x.val.n < (coeffs x.val.f).length by rw [h]; exact Nat.lt_succ_self _).le
  have hfacts (x : ValidRaw p) : ParameterFacts p x.val.n :=
    (A.schedule x.val.n
      ((A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property).1).1
  rcases parameterPrograms p (Fact.out : Nat.Prime p) hn hns hfacts with
    ⟨hext, hm, hthreshold, hexp, hS, hQ, hQs, hM, hB, hBs, hbits, hbitss⟩
  have hMbound (x : ValidRaw p) :
      groupSize p x.val.n < 2 ^ (p.size * x.val.n) := by
    have hp2 : p < 2 ^ p.size := Nat.lt_size_self p
    have hpow : p ^ x.val.n ≤ 2 ^ (p.size * x.val.n) := by
      calc
        p ^ x.val.n ≤ (2 ^ p.size) ^ x.val.n :=
          Nat.pow_le_pow_left hp2.le _
        _ = 2 ^ (p.size * x.val.n) := by rw [pow_mul]
    have hpos : 0 < p ^ x.val.n := Nat.pow_pos (Fact.out : Nat.Prime p).pos
    dsimp [groupSize]
    omega
  have hBpos (x : ValidRaw p) : 0 < 2 * auxiliaryQ p x.val.n :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (Fact.out : Nat.Prime p).pos))
  have hMpos (x : ValidRaw p) : 0 < groupSize p x.val.n := hfacts x |>.size_pos
  exact trialSplitP hbits hbitss hB hBs hM hBpos hMpos hMbound

theorem trialSplitAt_matches (x : ValidRaw p) :
    (trialSplitAt A x).S = S0 p x.val.n ∧
      (trialSplitAt A x).L = roughPart p x.val.n := by
  have hfacts := (A.schedule x.val.n
    ((A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property).1).1
  exact trial_matches_parameters hfacts (trialSplitAt A x) rfl rfl

noncomputable def roughInputAtSplit (x : ValidRaw p)
    (h : (trialSplitAt A x).L ≠ 1) : RoughInput p :=
  ⟨x.val, ⟨x.property, by
    have hmatch := trialSplitAt_matches A x
    have hpos := ((A.schedule x.val.n
      ((A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property).1).1).rough_pos
    have hne : roughPart p x.val.n ≠ 1 := by
      intro heq
      apply h
      rw [hmatch.2, heq]
    omega
  ⟩⟩

noncomputable def assembledReport (C : CofactorProgPackage p) (x : ValidRaw p) :
    BinaryHermite.Report :=
  let z := trialSplitAt A x
  let r := BinaryHermite.Report.ph z.S z.factors
    (baseElement A x ^ z.L) (targetElement A x ^ z.L)
  if h : z.L = 1 then r else
    r.merge (BinaryHermite.Report.fromLogs z.L
      (C.coords (roughInputAtSplit A x h)).1
      (C.coords (roughInputAtSplit A x h)).2)

theorem assembledReportP (C : CofactorProgPackage p) :
    P (fun x : ValidRaw p =>
      encode (x.val.n, (x.val.f, (x.val.g, x.val.h))))
      (assembledReport A C) := by
  let X := fun x : ValidRaw p => encode (x.val.n, (x.val.f, (x.val.g, x.val.h)))
  let XR := fun x : RoughInput p =>
    encode (x.val.n, (x.val.f, (x.val.g, x.val.h)))
  let z := trialSplitAt A
  have hdata := trialDataP A
  have hL : P X (fun x => (z x).L) := hdata.fst
  have hreport := smoothReportP A
  have hcase : P X (fun x => decide ((z x).L = 1)) :=
    hL.eq (P.const X 1)
  apply hcase.boolCases
  · intro J Y σ h htrue
    have hs := hreport.pull h
    exact hs.congr fun j => by
      have heq : (z (σ j)).L = 1 := of_decide_eq_true (htrue j)
      simp [assembledReport, z, heq]
  · intro J Y σ h hfalse
    let rho (j : J) : RoughInput p :=
      ⟨(σ j).val, ⟨(σ j).property, by
        have hmatch := (trialSplitAt_matches A (σ j)).2
        have valid := (A.bridge.1 (σ j).val.n (σ j).val.f
          (σ j).val.g (σ j).val.h).mp (σ j).property
        have hpos := (A.schedule (σ j).val.n valid.1).1.rough_pos
        have hZne : (z (σ j)).L ≠ 1 := of_decide_eq_false (hfalse j)
        have hRne : roughPart p (σ j).val.n ≠ 1 := by
          intro heq
          apply hZne
          rw [hmatch, heq]
        omega
      ⟩⟩
    have hsub : Sub XR Y rho := by
      apply P.congr h.data
      intro j
      rfl
    have hc := C.poly_time.pull hsub
    have hs := hreport.pull h
    have hlj := hL.pull h
    have hlogs := BinaryPT.P.fromLogs hlj hc.fst hc.snd
    have hmrg := hs.reportMerge hlogs
    exact hmrg.congr fun j => by
      have hZne : (trialSplitAt A (σ j)).L ≠ 1 := by
        simpa [z] using (of_decide_eq_false (hfalse j))
      have hroughEq : roughInputAtSplit A (σ j) hZne = rho j := by
        apply Subtype.ext
        rfl
      simp only [assembledReport, z]
      rw [dif_neg hZne]
      rw [hroughEq]


def unitsValueHom {F : Type} [Field F] : Fˣ →* F where
  toFun := fun u => (u : F)
  map_one' := rfl
  map_mul' := by intro x y; rfl

theorem reportValid_units {F : Type} [Field F] [Finite F]
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hfin : IsOfFinOrder x)
    {r : BinaryHermite.Report}
    (hr : BinaryHermite.Report.Valid x y r) :
    GroupCorrect (Units.mk0 x hx) (Units.mk0 y hy) ⟨r.period, r.answer⟩ := by
  let gx := Units.mk0 x hx
  let gy := Units.mk0 y hy
  have hord : orderOf x = orderOf gx := by
    simpa [gx, unitsValueHom] using
      (orderOf_injective unitsValueHom Units.val_injective gx)
  rcases hr with ⟨horder, hcorrect, hnegative⟩
  have hperiod : r.period = orderOf gx := horder.trans hord
  refine ⟨hperiod, ?_, ?_, ?_, ?_⟩
  · rw [hperiod]
    exact orderOf_pos gx
  · rw [hperiod]
    exact pow_orderOf_eq_one gx
  · intro u hu hpow
    rw [hperiod]
    exact orderOf_le_of_pow_eq_one hu hpow
  · cases ha : r.answer with
    | none =>
      simp only [BinaryLog.Correct, ha] at hcorrect
      refine ⟨?_, ?_⟩
      · intro j hj
        apply hcorrect
        exact ⟨j, congrArg (fun z : Fˣ => (z : F)) hj⟩
      · intro hunit
        apply (hnegative ha).2
        exact congrArg (fun z : Fˣ => (z : F)) hunit
    | some j =>
      simp only [BinaryLog.Correct, ha] at hcorrect
      have hlt : j < r.period := by
        have hmod : x ^ (j % orderOf x) = y :=
          (pow_mod_orderOf x j).trans hcorrect.1
        have hmin := hcorrect.2 (j % orderOf x) hmod
        have hmodlt := Nat.mod_lt j (orderOf_pos gx)
        rw [← hord] at hmodlt
        omega
      refine ⟨hlt, ?_, ?_⟩
      · apply Units.ext
        exact hcorrect.1
      · intro u hu
        exact hcorrect.2 u (congrArg (fun z : Fˣ => (z : F)) hu)

noncomputable def adjoinRootCongr {R : Type} [CommRing R] {f g : Polynomial R}
    (h : f = g) : AdjoinRoot f ≃+* AdjoinRoot g := by
  cases h
  exact RingEquiv.refl _

theorem adjoinRootCongr_mk {R : Type} [CommRing R] {f g : Polynomial R}
    (h : f = g) (q : Polynomial R) :
    adjoinRootCongr h (AdjoinRoot.mk f q) = AdjoinRoot.mk g q := by
  cases h
  rfl

noncomputable def quotientToModel (A : OddIngredients p) (x : ValidRaw p)
    (I : FieldModel p x.val.n x.val.f x.val.g x.val.h) :
    Ext A x ≃+* I.F := by
  let M := modulus A x
  letI : Fact (Synthetic.poly M.cs).Monic := ⟨M.monic⟩
  letI : Fact (Irreducible (Synthetic.poly M.cs)) := ⟨M.irreducible⟩
  letI : Fact ((Synthetic.poly M.cs).natDegree = x.val.n) := ⟨M.degree⟩
  have hpoly : Synthetic.poly M.cs = FixedDLP.poly x.val.f := by
    change Synthetic.poly (coeffs x.val.f) = FixedDLP.poly x.val.f
    exact coeffs_poly x.val.f
  exact ((VectorField.equivalence M.cs x.val.n).toRingEquiv.trans
    (adjoinRootCongr hpoly)).trans I.quotient

theorem baseElement_maps (A : OddIngredients p) (x : ValidRaw p)
    (I : FieldModel p x.val.n x.val.f x.val.g x.val.h) :
    quotientToModel A x I (baseElement A x) = (I.gUnit : I.F) := by
  let M := modulus A x
  letI : Fact (Synthetic.poly M.cs).Monic := ⟨M.monic⟩
  letI : Fact (Irreducible (Synthetic.poly M.cs)) := ⟨M.irreducible⟩
  letI : Fact ((Synthetic.poly M.cs).natDegree = x.val.n) := ⟨M.degree⟩
  rcases (A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property with
    ⟨hn, hflen, hmon, hdegF, hirr, hglen, hg0, hhlen, hh0⟩
  have hnz : Synthetic.poly (coeffs x.val.g) ≠ 0 := by
    intro hz
    apply hg0
    rw [← coeffs_poly]
    exact hz
  have hlen : (coeffs x.val.g).length = x.val.n := by simp [coeffs, hglen]
  have hdeg : (Synthetic.poly (coeffs x.val.g)).natDegree < x.val.n := by
    have ht := VectorField.Cost.top_lt (coeffs x.val.g) hnz
    rw [hlen] at ht
    exact ht
  have hpoly : Synthetic.poly (M.cs) = FixedDLP.poly x.val.f := by
    change Synthetic.poly (coeffs x.val.f) = FixedDLP.poly x.val.f
    exact coeffs_poly x.val.f
  change I.quotient ((adjoinRootCongr hpoly)
    (VectorField.value (baseElement A x))) = _
  rw [VectorField.value, adjoinRootCongr_mk]
  unfold baseElement
  rw [VectorField.repr_ofList _ hdeg, coeffs_poly]
  exact I.g_rep.symm

theorem targetElement_maps (A : OddIngredients p) (x : ValidRaw p)
    (I : FieldModel p x.val.n x.val.f x.val.g x.val.h) :
    quotientToModel A x I (targetElement A x) = (I.hUnit : I.F) := by
  let M := modulus A x
  letI : Fact (Synthetic.poly M.cs).Monic := ⟨M.monic⟩
  letI : Fact (Irreducible (Synthetic.poly M.cs)) := ⟨M.irreducible⟩
  letI : Fact ((Synthetic.poly M.cs).natDegree = x.val.n) := ⟨M.degree⟩
  rcases (A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property with
    ⟨hn, hflen, hmon, hdegF, hirr, hglen, hg0, hhlen, hh0⟩
  have hnz : Synthetic.poly (coeffs x.val.h) ≠ 0 := by
    intro hz
    apply hh0
    rw [← coeffs_poly]
    exact hz
  have hlen : (coeffs x.val.h).length = x.val.n := by simp [coeffs, hhlen]
  have hdeg : (Synthetic.poly (coeffs x.val.h)).natDegree < x.val.n := by
    have ht := VectorField.Cost.top_lt (coeffs x.val.h) hnz
    rw [hlen] at ht
    exact ht
  have hpoly : Synthetic.poly (M.cs) = FixedDLP.poly x.val.f := by
    change Synthetic.poly (coeffs x.val.f) = FixedDLP.poly x.val.f
    exact coeffs_poly x.val.f
  change I.quotient ((adjoinRootCongr hpoly)
    (VectorField.value (targetElement A x))) = _
  rw [VectorField.value, adjoinRootCongr_mk]
  unfold targetElement
  rw [VectorField.repr_ofList _ hdeg, coeffs_poly]
  exact I.h_rep.symm

theorem smoothReport_valid_on_model (A : OddIngredients p) (x : ValidRaw p)
    (I : FieldModel p x.val.n x.val.f x.val.g x.val.h)
    (Pm : ParameterFacts p x.val.n) :
    BinaryHermite.Report.Valid
      ((I.gUnit : I.F) ^ (trialSplitAt A x).L)
      ((I.hUnit : I.F) ^ (trialSplitAt A x).L)
      (BinaryHermite.Report.ph (trialSplitAt A x).S
        (trialSplitAt A x).factors
        (baseElement A x ^ (trialSplitAt A x).L)
        (targetElement A x ^ (trialSplitAt A x).L)) := by
  let z := trialSplitAt A x
  have hmatch := trialSplitAt_matches A x
  have hprod : z.S * z.L = groupSize p x.val.n := by
    rw [hmatch.1, hmatch.2, ← Pm.factorization]
  have hcard : Nat.card I.Fˣ = groupSize p x.val.n := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, I.cardinality, groupSize]
  have hpow (w : I.Fˣ) : w ^ groupSize p x.val.n = 1 := by
    rw [← hcard, ← orderOf_dvd_iff_pow_eq_one]
    exact orderOf_dvd_natCard w
  have hsExt : BinaryHermite.Report.Valid
      (baseElement A x ^ z.L) (targetElement A x ^ z.L)
      (BinaryHermite.Report.ph z.S z.factors
        (baseElement A x ^ z.L) (targetElement A x ^ z.L)) := by
    apply BinaryHermite.Report.ph_correct z.factors
    · rw [← pow_mul, Nat.mul_comm, hprod]
      apply (quotientToModel A x I).injective
      rw [map_pow, baseElement_maps A x I, map_one]
      exact congrArg (fun q : I.Fˣ => (q : I.F)) (hpow I.gUnit)
    · rw [← pow_mul, Nat.mul_comm, hprod]
      apply (quotientToModel A x I).injective
      rw [map_pow, targetElement_maps A x I, map_one]
      exact congrArg (fun q : I.Fˣ => (q : I.F)) (hpow I.hUnit)
  have hgb : (quotientToModel A x I).symm (I.gUnit : I.F) = baseElement A x := by
    apply (quotientToModel A x I).injective
    rw [RingEquiv.apply_symm_apply, baseElement_maps A x I]
  have hhb : (quotientToModel A x I).symm (I.hUnit : I.F) = targetElement A x := by
    apply (quotientToModel A x I).injective
    rw [RingEquiv.apply_symm_apply, targetElement_maps A x I]
  have hsExt' : BinaryHermite.Report.Valid
      ((quotientToModel A x I).symm ((I.gUnit : I.F) ^ (trialSplitAt A x).L))
      ((quotientToModel A x I).symm ((I.hUnit : I.F) ^ (trialSplitAt A x).L))
      (BinaryHermite.Report.ph (trialSplitAt A x).S (trialSplitAt A x).factors
        (baseElement A x ^ (trialSplitAt A x).L)
        (targetElement A x ^ (trialSplitAt A x).L)) := by
    simpa only [map_pow, hgb, hhb] using hsExt
  exact BinaryHermite.Report.Valid.of_map
    (quotientToModel A x I).symm.toRingHom hsExt'


theorem cofactorReport_valid_on_model (A : OddIngredients p) (x : ValidRaw p)
    (I : FieldModel p x.val.n x.val.f x.val.g x.val.h)
    (CC : CyclicLCoordinates I.Fˣ (S0 p x.val.n) (roughPart p x.val.n))
    (κ : (ZMod (roughPart p x.val.n))ˣ)
    (a b : Nat)
    (ha : a = (scaledCoordinate CC κ I.gUnit).val)
    (hb : b = (scaledCoordinate CC κ I.hUnit).val) :
    BinaryHermite.Report.Valid
      ((I.gUnit : I.F) ^ S0 p x.val.n)
      ((I.hUnit : I.F) ^ S0 p x.val.n)
      (BinaryHermite.Report.fromLogs (roughPart p x.val.n) a b) := by
  let L := roughPart p x.val.n
  have hLpos : 0 < L := by
    dsimp [L]
    exact (A.schedule x.val.n
      ((A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property).1).1.rough_pos
  letI : NeZero L := ⟨hLpos.ne'⟩
  let u : (ZMod L)ˣ := κ⁻¹
  let γ : I.Fˣ := CC.generator ^ (u : ZMod L).val
  have hγunit : orderOf γ = L := by
    have hcop : Nat.Coprime (orderOf CC.generator) (u : ZMod L).val := by
      rw [CC.generator_order]
      exact (ZMod.val_coe_unit_coprime u).symm
    exact hcop.orderOf_pow.trans CC.generator_order
  have hγ : orderOf (γ : I.F) = L := by
    calc
      orderOf (γ : I.F) = orderOf γ :=
        orderOf_injective unitsValueHom Units.val_injective γ
      _ = L := hγunit
  have hproj (w : I.Fˣ) :
      γ ^ (scaledCoordinate CC κ w).val = w ^ S0 p x.val.n := by
    unfold γ u
    rw [CC.projection, ← pow_mul, pow_eq_pow_iff_modEq, CC.generator_order,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      scaledCoordinate, ← mul_assoc, Units.inv_mul, one_mul]
  have hm : 0 < L := hLpos
  exact BinaryHermite.Report.fromLogs_correct hm hγ
    (by rw [ha]; exact congrArg (fun q : I.Fˣ => (q : I.F)) (hproj I.gUnit))
    (by rw [hb]; exact congrArg (fun q : I.Fˣ => (q : I.F)) (hproj I.hUnit))

theorem assembledReport_valid (A : OddIngredients p)
    (C : CofactorProgPackage p) (x : ValidRaw p) :
    let valid := (A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property
    let I := Classical.choice
      (A.bridge.2.2 x.val.n x.val.f x.val.g x.val.h valid)
    BinaryHermite.Report.Valid (I.gUnit : I.F) (I.hUnit : I.F)
      (assembledReport A C x) := by
  classical
  let valid := (A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property
  let I := Classical.choice (A.bridge.2.2 x.val.n x.val.f x.val.g x.val.h valid)
  let Pm := (A.schedule x.val.n valid.1).1
  let z := trialSplitAt A x
  have hmatch := trialSplitAt_matches A x
  have hs := smoothReport_valid_on_model A x I Pm
  have hprod : z.S * z.L = groupSize p x.val.n := by
    rw [hmatch.1, hmatch.2, ← Pm.factorization]
  have hcard : Nat.card I.Fˣ = groupSize p x.val.n := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, I.cardinality, groupSize]
  have hpowU (w : I.Fˣ) : w ^ groupSize p x.val.n = 1 := by
    rw [← hcard, ← orderOf_dvd_iff_pow_eq_one]
    exact orderOf_dvd_natCard w
  have hpow (w : I.Fˣ) : (w : I.F) ^ groupSize p x.val.n = 1 :=
    congrArg (fun q : I.Fˣ => (q : I.F)) (hpowU w)
  have hfinit (w : I.Fˣ) : IsOfFinOrder (w : I.F) :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨groupSize p x.val.n, Pm.size_pos, hpow w⟩
  by_cases htriv : z.L = 1
  · simpa [assembledReport, z, htriv] using hs
  · have hLpos : 0 < z.L := by
      rw [hmatch.2]
      exact Pm.rough_pos
    have hbig : 1 < z.L := by omega
    let rough := roughInputAtSplit A x htriv
    cases hcoordsval : C.coords rough with
    | mk a b =>
      have hcoord : CoordinatesCorrect I (some (a,b)) := by
        rw [← hcoordsval]
        exact C.correct rough I
      cases hcoord with
      | recovered hrough CC κ ha hb =>
        have hroughValid := cofactorReport_valid_on_model A x I CC κ a b
          (by simpa [hcoordsval] using ha) (by simpa [hcoordsval] using hb)
        have hcop : Nat.Coprime z.S z.L := by
          rw [hmatch.1, hmatch.2]
          exact Pm.coprime
        have hprodpos : 0 < z.S * z.L := by rw [hprod]; exact Pm.size_pos
        have hpowz (w : I.Fˣ) : (w : I.F) ^ (z.S * z.L) = 1 := by
          rw [hprod]
          exact hpow w
        have hroughValid' := hroughValid
        rw [← hmatch.1, ← hmatch.2] at hroughValid'
        have hmerged := BinaryHermite.Report.merge_correct hcop hprodpos
          (hpowz I.gUnit) (hpowz I.hUnit) hs hroughValid' 
        simpa [assembledReport, z, rough, htriv, hcoordsval] using hmerged

end FixedDLP.Prove2Me.M08b
