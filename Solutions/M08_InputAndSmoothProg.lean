import Solutions.M08_Interface
import Solutions.M08b_Validation
import Solutions.M08b_FieldProg
import Solutions.M08b_Output
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Raw

namespace FixedDLP.Prove2Me

open FixedPrimeDLP FixedDLP BinaryPT

noncomputable section

variable {p : Nat} [NeZero p] [Fact p.Prime]

abbrev ValidRaw (p : Nat) [NeZero p] := M08b.ValidRaw p

def tupleInput (x : ValidRaw p) : BinaryPT.Tree :=
  BinaryPT.encode (x.val.n, (x.val.f, (x.val.g, x.val.h)))

noncomputable def totalSolver (A : OddIngredients p) (C : CofactorProgPackage p)
    (w : Word p) : Word p :=
  match hd : FixedDLP.decode w with
  | none => [dzero, dzero]
  | some x =>
      M08b.reportWord (M08b.assembledReport A C
        ⟨x, (FixedDLP.decode_sound hd).1⟩)

theorem validReport_answer (A : OddIngredients p) (C : CofactorProgPackage p)
    (x : ValidRaw p) :
    FixedDLP.MathAnswer x.val.f x.val.g x.val.h
      (M08b.reportWord (M08b.assembledReport A C x)) := by
  classical
  let valid := (A.bridge.1 x.val.n x.val.f x.val.g x.val.h).mp x.property
  let I := Classical.choice
    (A.bridge.2.2 x.val.n x.val.f x.val.g x.val.h valid)
  let Pm := (A.schedule x.val.n valid.1).1
  have hcard : Nat.card I.Fˣ = groupSize p x.val.n := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, I.cardinality, groupSize]
  have hpowU (u : I.Fˣ) : u ^ groupSize p x.val.n = 1 := by
    rw [← hcard, ← orderOf_dvd_iff_pow_eq_one]
    exact orderOf_dvd_natCard u
  have hpow (u : I.Fˣ) : (u : I.F) ^ groupSize p x.val.n = 1 :=
    congrArg (fun v : I.Fˣ => (v : I.F)) (hpowU u)
  have hfin : IsOfFinOrder (I.gUnit : I.F) :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨groupSize p x.val.n, Pm.size_pos, hpow I.gUnit⟩
  have hr := M08b.assembledReport_valid A C x
  have hg := M08b.reportValid_units I.gUnit.ne_zero I.hUnit.ne_zero hfin hr
  have hgu : Units.mk0 (I.gUnit : I.F) I.gUnit.ne_zero = I.gUnit := Units.ext rfl
  have hhu : Units.mk0 (I.hUnit : I.F) I.hUnit.ne_zero = I.hUnit := Units.ext rfl
  have hg' : GroupCorrect I.gUnit I.hUnit
      (M08b.reportResult (M08b.assembledReport A C x)) := by
    simpa [M08b.reportResult, hgu, hhu] using hg
  have ha := FixedDLP.field_result_answer I
    (M08b.reportResult (M08b.assembledReport A C x)) hg'
  simpa [M08b.reportWord, M08b.reportResult] using ha

theorem totalSolverP (A : OddIngredients p) (C : CofactorProgPackage p) :
    BinaryPT.P (fun w : Word p => BinaryPT.encode w) (totalSolver A C) := by
  let X := fun w : Word p => BinaryPT.encode w
  have hd := M08b.decodeP A
  apply hd.optionCases
  · intro J Y σ hs hnone
    exact (BinaryPT.P.const Y ([dzero, dzero] : Word p)).congr fun j => by
      unfold totalSolver
      split
      · rfl
      · rename_i x hd
        rw [hnone j] at hd
        contradiction
  · intro J Y σ hs raw hsome hraw
    let vx : ∀ j : J, ValidRaw p :=
      fun j => ⟨raw j, (FixedDLP.decode_sound (hsome j)).1⟩
    have hvx : BinaryPT.P Y vx :=
      hraw.subtypeMk fun j => (FixedDLP.decode_sound (hsome j)).1
    have htuple := M08b.rawP hraw
    have hsub : BinaryPT.Sub tupleInput Y vx := htuple
    have hr := (M08b.assembledReportP A C).pull hsub
    have hout := M08b.reportWordP (p := p) hr
    exact hout.congr fun j => by
      have hs' := hsome j
      have hdec : FixedDLP.decode (σ j) = some (raw j) := hs'
      unfold totalSolver
      split
      · rename_i hdj
        rw [hdec] at hdj
        contradiction
      · rename_i y hdj
        have hy : y = raw j := Option.some.inj (hdj.symm.trans hdec)
        subst y
        rfl

theorem totalSolver_correct (A : OddIngredients p) (C : CofactorProgPackage p)
    (w : Word p) : FixedPrimeDLP.Correct w (totalSolver A C w) := by
  apply (FixedDLP.mathCorrect_iff_spec A.bridge w _).mp
  have complete (n : Nat) (f g h : Word p) (hv : FixedDLP.MathValid n f g h)
      (hw : w = f ++ g ++ h) :
      FixedDLP.decode w = some ⟨n, f, g, h⟩ :=
    FixedDLP.decode_complete ⟨n, f, g, h⟩
      ((A.bridge.1 n f g h).mpr hv) hw
  unfold totalSolver
  split
  · rename_i hd
    have hinvalid : ¬ ∃ n f g h, FixedDLP.MathValid n f g h ∧ w = f ++ g ++ h := by
      rintro ⟨n, f, g, h, hv, hw⟩
      have hcontra := complete n f g h hv hw
      rw [hd] at hcontra
      contradiction
    refine ⟨iff_of_true rfl hinvalid, ?_⟩
    intro n f g h hv hw
    exact (hinvalid ⟨n, f, g, h, hv, hw⟩).elim
  · rename_i x hd
    obtain ⟨hx, hw⟩ := FixedDLP.decode_sound hd
    refine ⟨iff_of_false (FixedDLP.encodeResult_ne_rejection
        (M08b.reportResult (M08b.assembledReport A C
          ⟨x, hx⟩))) (fun hn =>
          hn ⟨x.n, x.f, x.g, x.h,
            (A.bridge.1 x.n x.f x.g x.h).mp hx, hw⟩), ?_⟩
    intro n f g h hv heq
    have hsame := Option.some.inj
      (hd.symm.trans (complete n f g h hv heq))
    subst x
    exact validReport_answer A C ⟨⟨n, f, g, h⟩, hx⟩

theorem sol_m08b_total_solver_prog (p : Nat) [NeZero p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hodd : Odd p)
    (A : OddIngredients p)
    (C : CofactorProgPackage p) :
    ∃ solver : Word p → Word p,
      BinaryPT.P (fun w : Word p => BinaryPT.encode w) solver ∧
      ∀ w : Word p, FixedPrimeDLP.Correct w (solver w) := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨totalSolver A C, totalSolverP A C, ?_⟩
  exact totalSolver_correct A C

#print axioms sol_m08b_total_solver_prog

end
end FixedDLP.Prove2Me
