import Solutions.M08b_Validation
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Public
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.SmoothCRT
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Loop
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Nat
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.ListBasic
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Container

namespace FixedDLP.Prove2Me.M08b

open FixedPrimeDLP BinaryPT

variable {p : Nat} [NeZero p]

def scanStep (r : Nat) (acc : Word p) : Nat × Word p :=
  if r = 0 then (r, acc) else (r / p, acc ++ [FixedPrimeDLP.digitOf (p := p) (r % p)])

def scanState (v : Nat) : Nat → Nat × Word p
  | 0 => (v, [])
  | j+1 =>
    let s := scanState v j
    scanStep (p := p) s.1 s.2

theorem scanState_rem_le (v j : Nat) : (scanState (p := p) v j).1 ≤ v := by
  induction j with
  | zero => simp [scanState]
  | succ j ih =>
    simp only [scanState]
    unfold scanStep
    split
    · simp_all
    · have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
      have hd : (scanState (p := p) v j).1 / p ≤
          (scanState (p := p) v j).1 := Nat.div_le_self _ _
      simp_all
      omega

theorem scanState_len_le (v j : Nat) : (scanState (p := p) v j).2.length ≤ j := by
  induction j with
  | zero => simp [scanState]
  | succ j ih =>
    simp only [scanState]
    unfold scanStep
    split <;> simp_all <;> omega

private theorem size_quotient_strict (hp : 2 ≤ p) (r : Nat) (hr : 0 < r) :
    (r / p).size + 1 ≤ r.size := by
  have hs : 0 < r.size := by
    by_contra h
    have hh := Nat.lt_size_self r
    have hz : r.size = 0 := Nat.eq_zero_of_not_pos h
    rw [hz] at hh
    norm_num at hh
    omega
  have hrpow : r < 2 ^ r.size := Nat.lt_size_self r
  have hdiv : r / p < 2 ^ (r.size - 1) := by
    have hmul : 2 * (r / p) ≤ r := by
      calc
        2 * (r / p) = (r / p) * 2 := by omega
        _ ≤ (r / p) * p := Nat.mul_le_mul_left _ hp
        _ ≤ r := Nat.div_mul_le_self r p
    have hpow : 2 ^ r.size = 2 ^ (r.size - 1) * 2 := by
      calc
        2 ^ r.size = 2 ^ ((r.size - 1) + 1) := by congr 1; omega
        _ = 2 ^ (r.size - 1) * 2 := by rw [Nat.pow_succ]
    have hlt : 2 * (r / p) < 2 ^ (r.size - 1) * 2 := by omega
    omega
  have hsize : (r / p).size ≤ r.size - 1 := Nat.size_le.mpr hdiv
  omega

theorem fixedDigits_stable (hp : 2 ≤ p) : ∀ r : Nat, ∀ fuel : Nat,
    r.size ≤ fuel → FixedPrimeDLP.digits (p := p) fuel r =
      FixedPrimeDLP.digits (p := p) r r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro fuel hf
    cases r with
    | zero =>
      induction fuel with
      | zero => rfl
      | succ fuel ih => simp [FixedPrimeDLP.digits]
    | succ r =>
      have hrpos : 0 < r.succ := Nat.succ_pos _
      have hsize : 0 < r.succ.size := by
        have ht := Nat.lt_size_self r.succ
        by_contra h
        have hz : r.succ.size = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt h)
        simp [hz] at ht
      have hfpos : 0 < fuel := lt_of_lt_of_le hsize hf
      cases fuel with
      | zero => omega
      | succ fuel =>
        have hq : r.succ / p < r.succ := Nat.div_lt_self hrpos (by omega)
        have hqsize : (r.succ / p).size + 1 ≤ r.succ.size :=
          size_quotient_strict (p := p) hp r.succ hrpos
        have hsizeR : r.succ.size ≤ fuel + 1 := by simpa using hf
        have hqf : (r.succ / p).size ≤ fuel := by
          have hqsmall : (r.succ / p).size + 1 ≤ r.succ.size := hqsize
          omega
        have hqr : (r.succ / p).size ≤ r := by
          have hsizeq : (r.succ / p).size ≤ r.succ / p :=
            Nat.size_le.mpr (Nat.lt_two_pow_self)
          omega
        have h₁ := ih (r.succ / p) hq fuel hqf
        have h₂ := ih (r.succ / p) hq r hqr
        simp only [FixedPrimeDLP.digits, if_neg (by omega : r.succ ≠ 0), h₁, h₂]

def scanProgram (v : Nat) : Word p :=
  (scanState (p := p) v (v.size + 1)).2

private theorem fixedDigits_fuel_zero (r : Nat) :
    FixedPrimeDLP.digits (p := p) 0 r = [] := rfl

private theorem fixedDigits_zero (k : Nat) : FixedPrimeDLP.digits (p := p) k 0 = [] := by
  cases k with
  | zero => rfl
  | succ k => simp [FixedPrimeDLP.digits]

private theorem fixedDigits_succ (k r : Nat) (hr : r ≠ 0) :
    FixedPrimeDLP.digits (p := p) (k+1) r =
      FixedPrimeDLP.digitOf (p := p) (r % p) ::
        FixedPrimeDLP.digits (p := p) k (r / p) := by
  simp [FixedPrimeDLP.digits, hr]

theorem scanState_invariant [Fact p.Prime] (v : Nat) :
    ∀ j ≤ v.size + 1,
      (scanState (p := p) v j).2 ++
        FixedPrimeDLP.digits (p := p) (v.size + 1 - j) (scanState (p := p) v j).1 =
          FixedPrimeDLP.digits (p := p) (v.size + 1) v := by
  let n := v.size + 1
  intro j
  induction j with
  | zero =>
    intro hj
    simp [scanState, fixedDigits_zero]
  | succ j ih =>
    intro hj
    have hjlt : j < n := by omega
    have hk : n - j = (n - (j+1)) + 1 := by omega
    have hprev := ih (by omega)
    simp only [scanState]
    unfold scanStep
    split
    · rename_i hz
      change (scanState (p := p) v j).2 ++
        FixedPrimeDLP.digits (p := p) (v.size+1-(j+1))
          (scanState (p := p) v j).1 = _
      rw [hz]
      have ht := fixedDigits_zero (p := p) (v.size+1-(j+1))
      have hpv := fixedDigits_zero (p := p) (v.size+1-j)
      rw [ht]
      rw [hz, hpv] at hprev
      simpa only [List.append_nil] using hprev
    · rename_i hne
      change ((scanState (p := p) v j).2 ++
        [FixedPrimeDLP.digitOf (p := p) ((scanState (p := p) v j).1 % p)]) ++
          FixedPrimeDLP.digits (p := p) (v.size+1-(j+1))
            ((scanState (p := p) v j).1 / p) = _
      have hk' : v.size + 1 - j = (v.size + 1 - (j+1)) + 1 := by omega
      rw [hk', fixedDigits_succ (v.size+1-(j+1)) _ hne] at hprev
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using hprev

theorem scanProgram_eq [Fact p.Prime] (v : Nat) :
    scanProgram (p := p) v = FixedPrimeDLP.digits (p := p) v v := by
  have h := scanState_invariant (p := p) v (v.size+1) (by omega)
  have hstab := fixedDigits_stable (p := p) (Fact.out : Nat.Prime p).two_le
    v (v.size+1) (by omega)
  rw [show v.size + 1 - (v.size + 1) = 0 by omega,
    fixedDigits_fuel_zero (p := p) _] at h
  simp only [List.append_nil] at h
  simpa [scanProgram] using h.trans hstab


variable {I : Type} {X : I → BinaryPT.Tree}

theorem scanProgramP {v : I → Nat} (hv : P X v) :
    P X (fun i => scanProgram (p := p) (v i)) := by
  let fuel (i : I) := (v i).size + 1
  have hfuel : P X fuel := hv.size.succ
  have hfuels : Small X fuel := hv.bitSize.succ
  have hvs : Small X (fun i => (v i).size) := hv.bitSize
  let st (i : I) (j : Nat) := scanState (p := p) (v i) j
  have h0 : P X (fun i => st i 0) := hv.pair (P.const X ([] : Word p)) |>.congr fun i => by
    simp [st, scanState]
  have hwBound : ∃ k, ∀ i j, j ≤ fuel i → (encode (st i j)).width ≤ ((X i).width + 2)^k := by
    have hb1 := hfuels.mul (Small.const X (p+1))
    have hb2 := hvs.add hb1
    have hb := hb2.add (Small.const X 3)
    obtain ⟨k,hk⟩ := hb
    refine ⟨k, fun i j hj => ?_⟩
    have hr := scanState_rem_le (p := p) (v i) j
    have ha := scanState_len_le (p := p) (v i) j
    have hd (d : Digit p) : (encode d).width ≤ p := by
      simp only [encode_fin, Tree.width]
      have hsized : d.val.size ≤ d.val :=
        Nat.size_le.mpr (Nat.lt_two_pow_self)
      omega
    have hlist : (encode (st i j).2).width ≤ (st i j).2.length * (p+1)+1 :=
      width_encode_list_le _ (fun d hd' => hd d)
    have hstate := width_encode_prod (st i j)
    have hvw := width_encode_nat (st i j).1
    dsimp only [fuel] at hj
    calc
      (encode (st i j)).width
          ≤ (st i j).1.size + ((st i j).2.length * (p+1)+1) + 2 := by
              rw [hstate, hvw]
              omega
      _ ≤ (v i).size + ((v i).size+1)*(p+1)+3 := by
              have hrem : (st i j).1.size ≤ (v i).size :=
                Nat.size_le_size hr
              have hlen : (st i j).2.length ≤ (v i).size+1 := ha.trans hj
              have hmul := Nat.mul_le_mul_right (p+1) hlen
              calc
                _ ≤ (v i).size + ((st i j).2.length * (p+1) + 1) + 2 :=
                  Nat.add_le_add_right (Nat.add_le_add_right hrem _) _
                _ ≤ (v i).size + ((v i).size+1) * (p+1) + 3 := by
                  have hm' := Nat.add_le_add_right hmul 3
                  omega
      _ ≤ ((X i).width+2)^k := hk i
  have hstep : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → Nat}, (∀ t, j t < fuel (σ t)) → P Y j →
        P Y (fun t => st (σ t) (j t)) →
          P Y (fun t => st (σ t) (j t+1)) := by
    intro J Y σ hs j hj hjP stateP
    have hrem := stateP.fst
    have hacc := stateP.snd
    have hzero : P Y (fun t => decide ((st (σ t) (j t)).1 = 0)) :=
      hrem.eq (P.const Y 0)
    have hdiv := hrem.ndiv (P.const Y p)
    have hmod := hrem.nmod (P.const Y p)
    have hdigit : P Y (fun t => FixedPrimeDLP.digitOf (p := p) ((st (σ t) (j t)).1 % p)) :=
      (hmod.finMk (fun _ => Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p)))).congr
        fun _ => by simp [FixedPrimeDLP.digitOf]
    have hnew : P Y (fun t =>
        (st (σ t) (j t)).2 ++
          [FixedPrimeDLP.digitOf (p := p) ((st (σ t) (j t)).1 % p)]) :=
      hacc.append hdigit.singleton
    have hpair := (hzero.bite (P.const Y 0) hdiv).pair
      (hzero.bite hacc hnew)
    exact hpair.congr fun t => by
      dsimp [st, scanState, scanStep]
      cases hz : decide ((scanState (p := p) (v (σ t)) (j t)).1 = 0) with
      | true =>
        have hrz := of_decide_eq_true hz
        simp [scanState, scanStep, hrz]
      | false =>
        have hrz := of_decide_eq_false hz
        simp [scanState, scanStep, hrz]
  have hfinal := BinaryPT.P.loop hfuel hfuels st hwBound h0 hstep
  exact hfinal.snd.congr fun i => by
    rfl

theorem numberP [Fact p.Prime] (X : I → BinaryPT.Tree) {v : I → Nat} (hv : P X v) :
    P X (fun i => FixedPrimeDLP.number (p := p) (v i)) := by
  have hd := scanProgramP (p := p) hv
  have hm : P X (fun i =>
      (scanProgram (p := p) (v i)).flatMap fun c => [FixedPrimeDLP.done, c]) :=
    hd.flatMap (by
      intro J Y σ hs c hc hcP
      exact (P.const Y FixedPrimeDLP.done).cons hcP.singleton)
  have hz := P.const X ([FixedPrimeDLP.dzero, FixedPrimeDLP.dzero] : Word p)
  have hout := hm.append hz
  exact hout.congr fun i => by
    simp [FixedPrimeDLP.number, scanProgram_eq (p := p) (v i)]

def reportResult (r : BinaryHermite.Report) : FixedDLP.DLPResult :=
  ⟨r.period, r.answer⟩

def reportWord (r : BinaryHermite.Report) : FixedPrimeDLP.Word p :=
  FixedDLP.encodeResult (reportResult r)

theorem reportWordP [Fact p.Prime] {X : I → BinaryPT.Tree}
    {r : I → BinaryHermite.Report} (hr : BinaryPT.P X r) :
    BinaryPT.P X (fun i => reportWord (p := p) (r i)) := by
  have hp := BinaryPT.P.reportPeriod hr
  have ha := BinaryPT.P.reportAnswer hr
  have hnum := numberP (p := p) X hp
  have htail : BinaryPT.P X (fun i =>
      match (r i).answer with
      | none => ([] : FixedPrimeDLP.Word p)
      | some j => [FixedPrimeDLP.dzero, FixedPrimeDLP.done] ++
          FixedPrimeDLP.number (p := p) j) := by
    apply ha.optionCases
    · intro J Y σ hs hnone
      exact (BinaryPT.P.const Y ([] : FixedPrimeDLP.Word p)).congr fun t => by
        simp [hnone t]
    · intro J Y σ hs j hsome hj
      have hn := numberP (p := p) Y hj
      exact ((BinaryPT.P.const Y
        ([FixedPrimeDLP.dzero, FixedPrimeDLP.done] : FixedPrimeDLP.Word p)).append hn).congr
          fun t => by simp [hsome t]
  have hprefix := BinaryPT.P.const X
    ([FixedPrimeDLP.dzero, FixedPrimeDLP.done,
      FixedPrimeDLP.dzero, FixedPrimeDLP.done] : FixedPrimeDLP.Word p)
  have hmiddle := hprefix.append hnum
  have hnext := hmiddle.append htail
  have hfinal := hnext.append (BinaryPT.P.const X
    ([FixedPrimeDLP.dzero, FixedPrimeDLP.dzero,
      FixedPrimeDLP.dzero, FixedPrimeDLP.dzero] : FixedPrimeDLP.Word p))
  exact hfinal.congr fun i => by
    cases h : (r i).answer <;> simp [reportWord, reportResult,
      FixedDLP.encodeResult, h, List.append_assoc]

end FixedDLP.Prove2Me.M08b
