import Definitions.Def_FixedDLP_CircleAndRecovery

/-! The power tables, smooth digits and final CRT all refer to the same input
units. Only the existence of the field and geometric data is abstracted. -/
namespace FixedDLP

open FixedPrimeDLP

noncomputable section

section Recovery

variable {p n : Nat} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
  {G : CurvePackage I}

omit [NeZero p] in
theorem fiberGroupSize_pos (P : ParameterFacts p n) : 0 < fiberGroupSize p n := by
  have hs : 1 < auxiliaryS p n :=
    Nat.one_lt_pow (by have := auxiliaryExponent_ge_two p n; omega) P.prime.one_lt
  have hq : 1 < auxiliaryQ p n := Nat.one_lt_pow (by decide) hs
  exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by have := extensionDegree_ge_four n; omega) hq)

omit [NeZero p] in
theorem recoveryStep_pos (P : ParameterFacts p n) :
    0 < fiberGroupSize p n / roughPart p n :=
  Nat.div_pos (Nat.le_of_dvd (fiberGroupSize_pos P) P.rough_dvd_fiber) P.rough_pos

theorem powerTable_exponent_lt (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (T : CircleTable G) (w : I.Fˣ) :
    (fiberGroupSize p n / roughPart p n) * (scaledCoordinate T.coordinates T.kappa w).val <
      fiberGroupSize p n := by
  let _ : NeZero (roughPart p n) := ⟨(Nat.zero_lt_of_lt hL).ne'⟩
  exact (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (recoveryStep_pos P)).trans_eq
    (Nat.div_mul_cancel P.rough_dvd_fiber)

/-- The inverse base factor must be raised to the same exponent as every sample. -/
theorem recover_powerTable (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (T : CircleTable G) (D : TwoRoundDecoder G.interpolation) (w : I.Fˣ) :
    D.recover (powerTable T w) =
      (fiberGroupSize p n / roughPart p n) * (scaledCoordinate T.coordinates T.kappa w).val := by
  let X := (fiberGroupSize p n / roughPart p n) * (scaledCoordinate T.coordinates T.kappa w).val
  let c := (factorUnit G.interpolation G.sampleBase)⁻¹ ^ X
  refine Eq.trans (congrArg D.recover ?_) (D.correct X (powerTable_exponent_lt P hL T w) c)
  funext z
  exact congrArg (fun a : G.fiber.Jˣ => (a : G.fiber.J)) (T.power_identity w z)

def recoveredCoordinate (T : CircleTable G) (D : TwoRoundDecoder G.interpolation)
    (w : I.Fˣ) : Nat :=
  D.recover (powerTable T w) / (fiberGroupSize p n / roughPart p n)

theorem recoveredCoordinate_eq (P : ParameterFacts p n) (hL : 1 < roughPart p n)
    (T : CircleTable G) (D : TwoRoundDecoder G.interpolation) (w : I.Fˣ) :
    recoveredCoordinate T D w = (scaledCoordinate T.coordinates T.kappa w).val := by
  rw [recoveredCoordinate, recover_powerTable P hL, Nat.mul_div_cancel_left _ (recoveryStep_pos P)]

end Recovery

/-! ## Linear congruences in a cyclic group -/

/-- Solve a·j = b modulo L, retaining the order even when there is no solution. -/
def cofactorDLP (L a b : Nat) : DLPResult :=
  let d := Nat.gcd L a
  let e := L / d
  ⟨e, if d ∣ b then some (((↑(a / d) : ZMod e)⁻¹ * ↑(b / d)).val) else none⟩

section Group

variable {A : Type} [CommGroup A] [Finite A]

private theorem correct_some {g h : A} {e j : Nat} (he : e = orderOf g)
    (hj : j < e) (hpow : g ^ j = h) : GroupCorrect g h ⟨e, some j⟩ := by
  subst e
  refine ⟨rfl, orderOf_pos _, pow_orderOf_eq_one _, fun _ => orderOf_le_of_pow_eq_one,
    hj, hpow, fun u hu => ?_⟩
  have hr := pow_inj_mod.mp (hpow.trans hu.symm)
  rw [Nat.mod_eq_of_lt hj] at hr
  exact hr.le.trans (Nat.mod_le _ _)

private theorem correct_none {g h : A} {e : Nat} (he : e = orderOf g)
    (hh : h ^ e ≠ 1) : GroupCorrect g h ⟨e, none⟩ := by
  subst e
  refine ⟨rfl, orderOf_pos _, pow_orderOf_eq_one _, fun _ => orderOf_le_of_pow_eq_one,
    fun j hj => hh ?_, hh⟩
  rw [← hj, pow_right_comm, pow_orderOf_eq_one, one_pow]

theorem cofactorDLP_correct (v : A) {L : Nat} (hv : orderOf v = L) (a b : Nat) :
    GroupCorrect (v ^ a) (v ^ b) (cofactorDLP L a b) := by
  let d := Nat.gcd L a
  let e := L / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left a (hv ▸ orderOf_pos v)
  have hdL : d ∣ L := Nat.gcd_dvd_left _ _
  have he : e = orderOf (v ^ a) := by rw [orderOf_pow, hv]
  have hepos : 0 < e := he.symm ▸ orderOf_pos _
  let _ : NeZero e := ⟨hepos.ne'⟩
  unfold cofactorDLP
  dsimp only
  split
  · rename_i hab
    let j := ((↑(a / d) : ZMod e)⁻¹ * ↑(b / d)).val
    refine correct_some he (ZMod.val_lt _) ?_
    have hcop : Nat.Coprime (a / d) e := (Nat.coprime_div_gcd_div_gcd hd).symm
    have hj : (a / d) * j ≡ b / d [MOD e] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
      unfold j
      rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ hcop, one_mul]
    rw [← pow_mul, pow_eq_pow_iff_modEq, hv]
    have hm := hj.mul_left' d
    rw [← mul_assoc, Nat.mul_div_cancel' (show d ∣ a from Nat.gcd_dvd_right _ _),
      Nat.mul_div_cancel' (show d ∣ b from hab), show d * e = L from Nat.mul_div_cancel' hdL] at hm
    exact hm
  · rename_i hab
    refine correct_none he (fun hh => hab ?_)
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hv] at hh
    exact (Nat.mul_dvd_mul_iff_right hepos).mp
      (show d * e ∣ b * e by rw [show d * e = L from Nat.mul_div_cancel' hdL]; exact hh)

/-- For a finite cyclic group, the period test is sufficient for membership. -/
private theorem exists_log_of_period [IsCyclic A] (g h : A) (hh : h ^ orderOf g = 1) :
    ∃ j : Nat, g ^ j = h := by
  obtain ⟨v, hv⟩ := IsCyclic.exists_monoid_generator (α := A)
  obtain ⟨a, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hv g)
  obtain ⟨b, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hv h)
  obtain ⟨he, _, _, _, hlog⟩ := cofactorDLP_correct v rfl a b
  rw [← he] at hh
  split at hlog
  · exact ⟨_, hlog.2.1⟩
  · exact (hlog.2 hh).elim

end Group

/-! ## Pohlig–Hellman with one prime per digit (including repetitions) -/

section Smooth

variable {A : Type} [CommGroup A] [DecidableEq A]

/-- Strip a redundant factor, or retain it and pass to the corresponding power. -/
def smoothOrder : List Nat → A → Nat
  | [], _ => 1
  | ℓ :: ps, g =>
    if g ^ ps.prod = 1 then smoothOrder ps g else ℓ * smoothOrder ps (g ^ ℓ)

theorem smoothOrder_eq (ps : List Nat) (g : A) (hp : ∀ ℓ ∈ ps, Nat.Prime ℓ)
    (hg : g ^ ps.prod = 1) : smoothOrder ps g = orderOf g := by
  induction ps generalizing g with
  | nil =>
    simp only [List.prod_nil, pow_one] at hg
    simp [smoothOrder, hg]
  | cons ℓ ps ih =>
    have hℓ := hp ℓ List.mem_cons_self
    have ht : ∀ r ∈ ps, Nat.Prime r := fun r hr => hp r (List.mem_cons_of_mem _ hr)
    rw [List.prod_cons] at hg
    rw [smoothOrder]
    split
    · exact ih _ ht ‹_›
    · rename_i hn
      have hd : ℓ ∣ orderOf g := by
        by_contra h
        have hc := (hℓ.coprime_iff_not_dvd.mpr h).symm
        exact hn (orderOf_dvd_iff_pow_eq_one.mp
          (hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one hg)))
      rw [ih _ ht (by rw [← pow_mul, hg]), orderOf_pow_of_dvd hℓ.ne_zero hd,
        Nat.mul_div_cancel' hd]

/-- The digit is found in a group of order ℓ. The default makes the map total. -/
def smoothDigit (ℓ m : Nat) (g h : A) : Nat :=
  ((List.range ℓ).find? fun j => decide ((g ^ m) ^ j = h ^ m)).getD 0

/-- Subtract the known digit and use the base g^ℓ for the remaining digits. -/
def smoothDigits : List Nat → A → A → Nat
  | [], _, _ => 0
  | ℓ :: ps, g, h =>
    let j := smoothDigit ℓ ps.prod g h
    j + ℓ * smoothDigits ps (g ^ ℓ) (h / g ^ j)

private theorem smoothDigit_eq {ℓ m : Nat} (g : A) (he : orderOf g = ℓ * m) (u : Nat)
    (hℓ : 0 < ℓ) (hm : 0 < m) : smoothDigit ℓ m g (g ^ u) = u % ℓ := by
  have ho : orderOf (g ^ m) = ℓ := by
    rw [orderOf_pow_of_dvd hm.ne' (he ▸ dvd_mul_left m ℓ), he, Nat.mul_div_cancel _ hm]
  unfold smoothDigit
  cases hj : (List.range ℓ).find? (fun j => decide ((g ^ m) ^ j = (g ^ u) ^ m)) with
  | none =>
    exfalso
    apply List.find?_eq_none.mp hj (u % ℓ) (List.mem_range.mpr (Nat.mod_lt _ hℓ))
    rw [decide_eq_true_eq, pow_right_comm g u m, ← ho, pow_mod_orderOf]
  | some j =>
    have hjlt := List.mem_range.mp (List.mem_of_find?_eq_some hj)
    have heq := List.find?_some hj
    simp only [decide_eq_true_eq] at heq
    rw [pow_right_comm g u m, pow_inj_mod, ho, Nat.mod_eq_of_lt hjlt] at heq
    exact heq

theorem smoothDigits_eq [Finite A] (ps : List Nat) (g : A) (he : orderOf g = ps.prod)
    (u : Nat) (hu : u < ps.prod) : smoothDigits ps g (g ^ u) = u := by
  induction ps generalizing g u with
  | nil =>
    simp only [List.prod_nil] at hu
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hu)).symm
  | cons ℓ ps ih =>
    rw [List.prod_cons] at he hu
    have hpos : 0 < ℓ * ps.prod := he ▸ orderOf_pos g
    have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
    have hm : 0 < ps.prod := Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')
    have ho : orderOf (g ^ ℓ) = ps.prod := by
      rw [orderOf_pow_of_dvd hℓ.ne' (he ▸ dvd_mul_right ℓ ps.prod), he, Nat.mul_div_cancel_left _ hℓ]
    have hr : g ^ u / g ^ (u % ℓ) = (g ^ ℓ) ^ (u / ℓ) := by
      rw [div_eq_iff_eq_mul, ← pow_mul, ← pow_add, Nat.add_comm, Nat.mod_add_div]
    have hq : u / ℓ < ps.prod := (Nat.div_lt_iff_lt_mul hℓ).mpr (by rwa [Nat.mul_comm])
    simp only [smoothDigits, smoothDigit_eq g he u hℓ hm, hr, ih _ ho _ hq, Nat.mod_add_div]

def pohligHellman (S : Nat) (g h : A) : DLPResult :=
  let e := smoothOrder S.primeFactorsList g
  ⟨e, if h ^ e = 1 then some (smoothDigits e.primeFactorsList g h) else none⟩

theorem pohligHellman_correct [Finite A] [IsCyclic A] (S : Nat) (g h : A)
    (hS : 0 < S) (hg : g ^ S = 1) : GroupCorrect g h (pohligHellman S g h) := by
  have ho := smoothOrder_eq S.primeFactorsList g (fun _ => Nat.prime_of_mem_primeFactorsList)
    (by rwa [Nat.prod_primeFactorsList hS.ne'])
  unfold pohligHellman
  rw [ho]
  dsimp only
  split
  · rename_i hh
    obtain ⟨u, rfl⟩ := exists_log_of_period g h hh
    have hu := Nat.mod_lt u (orderOf_pos g)
    have he := Nat.prod_primeFactorsList (orderOf_pos g).ne'
    have hj : smoothDigits (orderOf g).primeFactorsList g (g ^ u) = u % orderOf g := by
      have hx := smoothDigits_eq _ g he.symm (u % orderOf g) (by rwa [he])
      rwa [pow_mod_orderOf] at hx
    rw [hj]
    exact correct_some rfl hu (pow_mod_orderOf _ _)
  · exact correct_none rfl ‹_›

end Smooth

/-! ## Assembly from the two projections -/

/-- CRT uses the orders of the projected bases, which can be proper divisors
of the two ambient component sizes. -/
def mergeResults (s r : DLPResult) (hc : Nat.Coprime s.period r.period) : DLPResult :=
  ⟨s.period * r.period, match s.logarithm, r.logarithm with
    | some i, some j => some (Nat.chineseRemainder hc i j).val
    | _, _ => none⟩

section Assembly

variable {A : Type} [CommGroup A] [Finite A] {S L : Nat}

theorem scaledProjection_correct (C : CyclicLCoordinates A S L) (κ : (ZMod L)ˣ)
    (g h : A) (hL : 0 < L) :
    GroupCorrect (g ^ S) (h ^ S)
      (cofactorDLP L (scaledCoordinate C κ g).val (scaledCoordinate C κ h).val) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let u := (κ⁻¹ : (ZMod L)ˣ)
  let v := C.generator ^ (u : ZMod L).val
  have hv : orderOf v = L := by
    have hc : Nat.Coprime (orderOf C.generator) (u : ZMod L).val := by
      rw [C.generator_order]
      exact (ZMod.val_coe_unit_coprime u).symm
    exact hc.orderOf_pow.trans C.generator_order
  have proj (w : A) : v ^ (scaledCoordinate C κ w).val = w ^ S := by
    unfold v u
    rw [C.projection, ← pow_mul, pow_eq_pow_iff_modEq,
      C.generator_order, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      scaledCoordinate, ← mul_assoc, Units.inv_mul, one_mul]
  have ht := cofactorDLP_correct v hv (scaledCoordinate C κ g).val (scaledCoordinate C κ h).val
  rwa [proj, proj] at ht

omit [Finite A] in
private theorem projections_injective (hc : Nat.Coprime S L) {x y : A}
    (hL : x ^ L = y ^ L) (hS : x ^ S = y ^ S) : x = y := by
  have h : orderOf (x / y) ∣ Nat.gcd S L := Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one (by rw [div_pow, hS, div_self']))
    (orderOf_dvd_of_pow_eq_one (by rw [div_pow, hL, div_self']))
  rw [hc.gcd_eq_one, orderOf_dvd_iff_pow_eq_one, pow_one, div_eq_one] at h
  exact h

theorem mergeResults_correct [IsCyclic A] {g h : A} {s r : DLPResult}
    (hc : Nat.Coprime S L) (hs : GroupCorrect (g ^ L) (h ^ L) s)
    (hr : GroupCorrect (g ^ S) (h ^ S) r) (he : Nat.Coprime s.period r.period) :
    GroupCorrect g h (mergeResults s r he) := by
  obtain ⟨hsord, hspos, hspow, _, hslog⟩ := hs
  obtain ⟨hrord, hrpos, hrpow, _, hrlog⟩ := hr
  have ho : s.period * r.period = orderOf g := by
    refine Nat.dvd_antisymm (he.mul_dvd_of_dvd_of_dvd
      (hsord ▸ orderOf_pow_dvd L) (hrord ▸ orderOf_pow_dvd S)) ?_
    apply orderOf_dvd_of_pow_eq_one
    apply projections_injective hc
    · rw [pow_right_comm, pow_mul, hspow, one_pow, one_pow]
    · rw [pow_right_comm, Nat.mul_comm, pow_mul, hrpow, one_pow, one_pow]
  have fail (hn : ∀ j : Nat, g ^ j ≠ h) :
      GroupCorrect g h ⟨s.period * r.period, none⟩ := by
    apply correct_none ho
    intro hh
    rw [ho] at hh
    obtain ⟨j, hj⟩ := exists_log_of_period g h hh
    exact hn j hj
  unfold mergeResults
  cases hsl : s.logarithm with
  | none =>
    rw [hsl] at hslog
    exact fail (fun j hj => hslog.1 j (by rw [pow_right_comm, hj]))
  | some i =>
    rw [hsl] at hslog
    cases hrl : r.logarithm with
    | none =>
      rw [hrl] at hrlog
      exact fail (fun j hj => hrlog.1 j (by rw [pow_right_comm, hj]))
    | some j =>
      rw [hrl] at hrlog
      refine correct_some ho (Nat.chineseRemainder_lt_mul he i j hspos.ne' hrpos.ne') ?_
      apply projections_injective hc
      · rw [pow_right_comm, ← hslog.2.1, pow_eq_pow_iff_modEq, ← hsord]
        exact (Nat.chineseRemainder he i j).property.1
      · rw [pow_right_comm, ← hrlog.2.1, pow_eq_pow_iff_modEq, ← hrord]
        exact (Nat.chineseRemainder he i j).property.2

end Assembly

section Input

variable {p n : Nat} [NeZero p] {f g h : Word p}

/-- Exact smooth answer and the divisibility needed by CRT. -/
structure SmoothPartDLP (I : FieldModel p n f g h) where
  result : DLPResult
  correct : GroupCorrect (I.gUnit ^ roughPart p n) (I.hUnit ^ roughPart p n) result
  period_dvd : result.period ∣ S0 p n

theorem SmoothPartDLP.digit_bound {I : FieldModel p n f g h} (s : SmoothPartDLP I)
    (P : ParameterFacts p n) {ℓ : Nat} (hℓ : ℓ ∈ s.result.period.primeFactorsList) :
    ℓ ≤ 2 * auxiliaryQ p n :=
  P.smooth ℓ (Nat.prime_of_mem_primeFactorsList hℓ)
    ((Nat.dvd_of_mem_primeFactorsList hℓ).trans s.period_dvd)

def solveSmooth (P : ParameterFacts p n) (I : FieldModel p n f g h) : SmoothPartDLP I := by
  classical
  have hm : Nat.card I.Fˣ = S0 p n * roughPart p n := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, I.cardinality, ← P.factorization, groupSize]
  have hg : (I.gUnit ^ roughPart p n) ^ S0 p n = 1 := by
    rw [← pow_mul, Nat.mul_comm, ← hm, ← orderOf_dvd_iff_pow_eq_one]
    exact orderOf_dvd_natCard _
  have hc := pohligHellman_correct (S0 p n) _ (I.hUnit ^ roughPart p n) P.smooth_pos hg
  exact ⟨_, hc, hc.1.symm ▸ orderOf_dvd_of_pow_eq_one hg⟩

/-- The proof names a common coordinate system and scale. The algorithm reads
only the two natural numbers. No curve is required when L = 1. -/
inductive CoordinatesCorrect (I : FieldModel p n f g h) : Option (Nat × Nat) → Prop where
  | trivial (hL : roughPart p n = 1) : CoordinatesCorrect I none
  | recovered (hL : 1 < roughPart p n)
      (C : CyclicLCoordinates I.Fˣ (S0 p n) (roughPart p n)) (κ : (ZMod (roughPart p n))ˣ)
      {a b : Nat} (ha : a = (scaledCoordinate C κ I.gUnit).val)
      (hb : b = (scaledCoordinate C κ I.hUnit).val) : CoordinatesCorrect I (some (a, b))

def assemble {I : FieldModel p n f g h} (P : ParameterFacts p n) (s : SmoothPartDLP I) :
    Option (Nat × Nat) → DLPResult
  | none => s.result
  | some (a, b) =>
    mergeResults s.result (cofactorDLP (roughPart p n) a b)
      (P.coprime.of_dvd s.period_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))

end Input

/-- Precisely the five mathematical inputs needed for the odd solver.
The assembly algorithm and its group proof are independent of these inputs. -/
structure OddIngredients (p : Nat) [NeZero p] : Prop where
  bridge : AlgebraicBridge p
  schedule : ∀ n : Nat, 0 < n → ParameterFacts p n ∧
    (1 < roughPart p n → Nonempty (PrecisionLift p n))
  curve : ∀ {n : Nat} {f g h : Word p}, 0 < n → ∀ I : FieldModel p n f g h,
    ParameterFacts p n → 1 < roughPart p n → Nonempty (CurvePackage I)
  circle : ∀ {n : Nat} {f g h : Word p}, 0 < n → ∀ I : FieldModel p n f g h,
    ParameterFacts p n → 1 < roughPart p n → PrecisionLift p n →
      ∀ G : CurvePackage I, Nonempty (CircleTable G)
  recovery : ∀ {n : Nat} {f g h : Word p}, 0 < n → ∀ I : FieldModel p n f g h,
    ParameterFacts p n → ∀ (F : Fiber p n I) (D : InterpolationInstance F),
      MultiplicityEstimate D ∧ Nonempty (TwoRoundDecoder D)

section Solver

variable {p n : Nat} [NeZero p] {f g h : Word p}

/-- Evaluate both tables with the same choices, including the same unit κ. -/
def oddCoordinates (A : OddIngredients p) (I : FieldModel p n f g h)
    (P : ParameterFacts p n) : Option (Nat × Nat) :=
  if hL : roughPart p n = 1 then none else
    let hbig := lt_of_le_of_ne P.rough_pos (Ne.symm hL)
    let U := Classical.choice ((A.schedule n P.degree_pos).2 hbig)
    let G := Classical.choice (A.curve P.degree_pos I P hbig)
    let T := Classical.choice (A.circle P.degree_pos I P hbig U G)
    let D := Classical.choice (A.recovery P.degree_pos I P G.fiber G.interpolation).2
    some (recoveredCoordinate T D I.gUnit, recoveredCoordinate T D I.hUnit)

def oddFieldSolver (A : OddIngredients p) (I : FieldModel p n f g h) (hn : 0 < n) :
    DLPResult :=
  let P := (A.schedule n hn).1
  assemble P (solveSmooth P I) (oddCoordinates A I P)

def oddValidSolver (A : OddIngredients p) (x : RawInput p) (hx : x.Valid) : DLPResult :=
  let valid := (A.bridge.1 x.n x.f x.g x.h).mp hx
  let I := Classical.choice (A.bridge.2.2 x.n x.f x.g x.h valid)
  oddFieldSolver A I valid.1

/-- A total mathematical denotation on words, including malformed inputs. -/
def oddMathSolver (p : Nat) [NeZero p] (A : OddIngredients p) (w : Word p) : Word p :=
  match hd : decode w with
  | none => [dzero, dzero]
  | some x => encodeResult (oddValidSolver A x (decode_sound hd).1)

end Solver
end
end FixedDLP
