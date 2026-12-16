import Solutions.M08_Interface
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.FindMinimum
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Nat
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.SmoothPrime
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.SmoothSplit
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.SmoothPH

namespace FixedDLP.Prove2Me.M08b

open BinaryPT

variable {I : Type} {X : I → Tree}

theorem natLogP {b v : I → Nat} (hb : P X b) (hbs : Small X b)
    (hv : P X v) (hvs : Small X v) (hbase : ∀ i, 1 < b i) (hvpos : ∀ i, 0 < v i) :
    P X (fun i => Nat.log (b i) (v i)) := by
  have hs := hvs.succ
  have hscan : P X (fun i =>
      let s := (Finset.range (v i + 1)).filter (fun k => v i < b i ^ (k+1))
      if h : s.Nonempty then s.min' h else 0) :=
    BinaryPT.P.minRange (n := fun i => v i+1) (d := fun _ => 0)
      (f := fun i k => v i < b i^(k+1)) hv.succ hs (P.const X 0) ?_
  · apply hscan.congr
    intro i
    let m := Nat.log (b i) (v i)
    have hm : b i ^ m ≤ v i ∧ v i < b i ^ (m+1) :=
      (Nat.log_eq_iff (Or.inr ⟨hbase i, (hvpos i).ne'⟩)).mp rfl
    have hn : ((Finset.range (v i+1)).filter (fun k => v i < b i^(k+1))).Nonempty :=
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_le_self _ _)),
        hm.2⟩⟩
    simp only [dif_pos hn]
    apply (Finset.min'_eq_iff _ _ m).mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_le_self _ _)),hm.2⟩, ?_⟩
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hlt⟩
    by_contra! hkm
    have hkm' : k+1 ≤ m := by omega
    have hpow : b i^(k+1) ≤ b i^m :=
      Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hbase i)) hkm' 
    exact (not_lt_of_ge (hpow.trans hm.1)) hlt
  · intro J Y σ h k hk hvk
    have hks : Small Y k := (hvs.pull h).mono fun j =>
      Nat.le_of_lt_succ (List.mem_range.mp (hk j))
    have hp := (hb.pull h).npow (hvk.succ) (hks.succ)
    exact (hv.pull h).nlt hp

open FixedDLP

theorem parameterPrograms (p : Nat) (hp : Nat.Prime p) {n : I → Nat}
    (hn : P X n) (hns : Small X n)
    (hfacts : ∀ i, ParameterFacts p (n i)) :
    P X (fun i => extensionDegree (n i)) ∧
    P X (fun i => multiplicityParameter (n i)) ∧
    P X (fun i => interpolationThreshold p (n i)) ∧
    P X (fun i => auxiliaryExponent p (n i)) ∧
    P X (fun i => auxiliaryS p (n i)) ∧
    P X (fun i => auxiliaryQ p (n i)) ∧
    Small X (fun i => auxiliaryQ p (n i)) ∧
    P X (fun i => groupSize p (n i)) ∧
    P X (fun i => 2 * auxiliaryQ p (n i)) ∧
    Small X (fun i => 2 * auxiliaryQ p (n i)) ∧
    P X (fun i => p.size * n i) ∧
    Small X (fun i => p.size * n i) := by
  have htwo : P X (fun _ => 2) := P.const X 2
  have hfour : P X (fun _ => 4) := P.const X 4
  have hext := (hfour.nmax (htwo.lcm hn)).congr fun i => rfl
  have hfdvd : P X (fun i => decide (4 ∣ n i)) := P.ndvd hfour hn
  have hfd := hfdvd.ite (P.const X 2) (P.const X 1)
  have hm := ((P.const X 2).nmul hfd).nmul hext
  have hmul8 := (P.const X 8).nmul hm
  have hmul40 := hmul8.nadd (P.const X 40)
  have hmul4 := (P.const X 4).nmul hm
  have hmul16 := hmul4.nadd (P.const X 16)
  have hpconst : P X (fun _ => p) := P.const X p
  have hpterm := hmul16.nmul hpconst
  have hthreshold := (hmul40.nmax hpterm).congr fun i => rfl
  have hts : Small X (fun i => interpolationThreshold p (n i)) := by
    have hfdS : Small X (fun i => factorDegree (n i)) :=
      (Small.const X 2).mono fun i => by
        unfold factorDegree
        split <;> omega
    have hextS : Small X (fun i => extensionDegree (n i)) :=
      ((Small.const X 4).max ((Small.const X 2).lcm hns)).congr fun i => rfl
    have hsmallM : Small X (fun i => multiplicityParameter (n i)) :=
      (((Small.const X 2).mul hfdS).mul hextS).congr fun i => rfl
    have hsmallLeft := ((Small.const X 8).mul hsmallM).add (Small.const X 40)
    have hsmallRight := (((Small.const X 4).mul hsmallM).add (Small.const X 16)).mul
      (Small.const X p)
    exact hsmallLeft.max hsmallRight |>.congr fun i => rfl
  have hlog := natLogP hpconst (Small.const X p) hthreshold hts
    (fun _ => hp.one_lt) (by intro i; omega)
  have hexp : P X (fun i => auxiliaryExponent p (n i)) :=
    ((hlog.nadd (P.const X 1)).nmax (P.const X 2)).congr fun i => by
      unfold auxiliaryExponent
      exact Nat.max_comm _ _
  have hlogs : Small X (fun i => Nat.log p (interpolationThreshold p (n i))) :=
    hts.mono fun i => Nat.log_le_self _ _
  have hexps : Small X (fun i => auxiliaryExponent p (n i)) :=
    (Small.const X 2).max hlogs.succ |>.congr fun i => rfl
  have hs := hpconst.npow hexp hexps |>.congr fun i => rfl
  have hsmallS : Small X (fun i => auxiliaryS p (n i)) :=
    ((Small.const X (p^2)).mul hts.succ).mono fun i => hfacts i |>.s_upper
  have hq := (hs.npow (P.const X 2) (Small.const X 2)).congr fun i => rfl
  have hqs : Small X (fun i => auxiliaryQ p (n i)) :=
    hsmallS.pow 2 |>.congr fun i => rfl
  have hmorder := (hpconst.npow hn hns).nsub (P.const X 1) |>.congr fun i => rfl
  have hB := ((P.const X 2).nmul hq)
  have hBs := (Small.const X 2).mul hqs
  have hbits := (P.const X p.size).nmul hn
  have hbitss := (Small.const X p.size).mul hns
  exact ⟨hext,hm,hthreshold,hexp,hs,hq,hqs,hmorder,hB,hBs,hbits,hbitss⟩

open BinaryTwo.TrialSplit (Split run)

theorem trialSplitP {M B bits : I → Nat} (hbits : P X bits) (hbitss : Small X bits)
    (hB : P X B) (hBs : Small X B) (hM : P X M)
    (hBpos : ∀ i, 0 < B i) (hMpos : ∀ i, 0 < M i)
    (hMbound : ∀ i, M i < 2 ^ bits i) :
    P X (fun i =>
      let z := run (bits i) (B i) (M i) (hBpos i) (hMpos i) (hMbound i)
      (z.L, SmoothSplit.factors z.factors)) :=
  SmoothSplit.runP hbits hbitss hB hBs hM hBpos hMpos hMbound

theorem trialSmoothReportP {M B bits : I → Nat} {K : I → Type}
    [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
    {x y : ∀ i, K i}
    (hK : PField X K)
    (hbits : P X bits) (hbitss : Small X bits)
    (hB : P X B) (hBs : Small X B) (hM : P X M)
    (hBpos : ∀ i, 0 < B i) (hMpos : ∀ i, 0 < M i)
    (hMbound : ∀ i, M i < 2 ^ bits i)
    (hx : P X x) (hy : P X y) :
    P X (fun i => BinaryHermite.Report.ph
      (run (bits i) (B i) (M i) (hBpos i) (hMpos i) (hMbound i)).S
      (run (bits i) (B i) (M i) (hBpos i) (hMpos i) (hMbound i)).factors
      (x i) (y i)) := by
  let z i := run (bits i) (B i) (M i) (hBpos i) (hMpos i) (hMbound i)
  have hsplit := trialSplitP hbits hbitss hB hBs hM hBpos hMpos hMbound
  have hL : P X (fun i => (z i).L) := hsplit.fst
  have hS : P X (fun i => (z i).S) := by
    apply (hM.ndiv hL).congr
    intro i
    have hLp : 0 < (z i).L := Nat.pos_of_mul_pos_left
      ((z i).mul ▸ hMpos i)
    exact Nat.div_eq_of_eq_mul_left hLp (z i).mul.symm
  have hF : P X (fun i => SmoothSplit.factors (z i).factors) := hsplit.snd
  have hprime (i : I) (r : Nat) (hr : Nat.Prime r) (hd : r ∣ (z i).S) : r ≤ B i :=
    (z i).support r hr hd
  exact hK.phFactors (fun i => (z i).factors) hS hF hBs hprime hx hy

theorem trial_matches_parameters {p n B M : Nat}
    (P : ParameterFacts p n) (z : BinaryTwo.TrialSplit.Split B M)
    (hB : B = 2 * auxiliaryQ p n) (hM : M = groupSize p n) :
    z.S = S0 p n ∧ z.L = roughPart p n := by
  have hc₁ : Nat.Coprime z.L (S0 p n) := by
    apply Nat.coprime_of_dvd
    intro r hr hrl hrs
    have hcut : B < r := z.clean r hr hrl
    have hsmall : r ≤ B := by rw [hB]; exact P.smooth r hr hrs
    exact hcut.not_ge hsmall
  have hc₂ : Nat.Coprime (roughPart p n) z.S := by
    apply Nat.coprime_of_dvd
    intro r hr hrr hrs
    have hlarge : 2 * auxiliaryQ p n < r := P.rough r hr hrr
    have hbound : r ≤ 2 * auxiliaryQ p n := by rw [← hB]; exact z.support r hr hrs
    exact hlarge.not_ge hbound
  have hLdivM : z.L ∣ M := by
    refine ⟨z.S, ?_⟩
    calc
      M = z.S * z.L := z.mul.symm
      _ = z.L * z.S := Nat.mul_comm _ _
  have hMfac : M = S0 p n * roughPart p n := hM.trans P.factorization
  have hLdivFact : z.L ∣ S0 p n * roughPart p n :=
    (congrArg (fun t : Nat => z.L ∣ t) hMfac).mp hLdivM
  have hLdiv : z.L ∣ roughPart p n := hc₁.dvd_of_dvd_mul_left hLdivFact
  have hRdivM : roughPart p n ∣ M :=
    (congrArg (fun t : Nat => roughPart p n ∣ t) hMfac).mpr
      (dvd_mul_left _ _)
  have hRprod : roughPart p n ∣ z.S * z.L :=
    (congrArg (fun t : Nat => roughPart p n ∣ t) z.mul.symm).mp hRdivM
  have hRdiv : roughPart p n ∣ z.L := hc₂.dvd_of_dvd_mul_left hRprod
  have hle : z.L ≤ roughPart p n := Nat.le_of_dvd P.rough_pos hLdiv
  have hMpos : 0 < M := hM ▸ P.size_pos
  have hprod : 0 < z.S * z.L := by rw [z.mul]; exact hMpos
  have hLpos : 0 < z.L := Nat.pos_of_mul_pos_left hprod
  have hge : roughPart p n ≤ z.L := Nat.le_of_dvd hLpos hRdiv
  have hL : z.L = roughPart p n := Nat.le_antisymm hle hge
  have hS : z.S = S0 p n := by
    apply Nat.mul_right_cancel P.rough_pos
    calc
      z.S * roughPart p n = M := by rw [← hL]; exact z.mul
      _ = S0 p n * roughPart p n := by rw [hM, P.factorization]
  exact ⟨hS,hL⟩

end FixedDLP.Prove2Me.M08b
