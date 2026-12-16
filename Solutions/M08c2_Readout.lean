import Solutions.M08c2_DecodeProg

noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open FixedPrimeDLP BinaryPT M08c M08b
set_option maxHeartbeats 1500000
variable {p : ℕ} [NeZero p]

structure Params (p : ℕ) [NeZero p] : Prop where
  facts : ∀ x : RoughInput p, ParameterFacts p x.val.n
  d : P (roughWord p) (fun x => extensionDegree x.val.n)
  ds : Small (roughWord p) (fun x => extensionDegree x.val.n)
  r : P (roughWord p) (fun x => factorDegree x.val.n)
  s : P (roughWord p) (fun x => auxiliaryS p x.val.n)
  ss : Small (roughWord p) (fun x => auxiliaryS p x.val.n)
  q : P (roughWord p) (fun x => auxiliaryQ p x.val.n)
  qs : Small (roughWord p) (fun x => auxiliaryQ p x.val.n)
  N : P (roughWord p) (fun x => fiberGroupSize p x.val.n)
  L : P (roughWord p) (fun x => roughPart p x.val.n)
  S : P (roughWord p) (fun x => S0 p x.val.n)

theorem params (hp : Nat.Prime p) (A : OddIngredients p) : Params p := by
  let T := roughWord p
  have raw : P T (fun x => (x.val.n, (x.val.f, (x.val.g,x.val.h)))) := P.input T
  have hn := raw.fst
  have hns : Small T (fun x => x.val.n) := raw.snd.snd.fst.length_small.congr
    fun x => x.property.1.2.2.2.2.1
  have facts (x : RoughInput p) := (A.schedule x.val.n x.property.1.1).1
  obtain ⟨hd, _, _, _, hs, hq, hqs, hM, hB, hBs, hb, hbs⟩ :=
    parameterPrograms p hp hn hns facts
  have hd' := (Small.const T 4).max ((Small.const T 2).lcm hns)
  have hs' : Small T (fun x => auxiliaryS p x.val.n) :=
    hqs.mono fun x => Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hr : P T (fun x => factorDegree x.val.n) :=
    ((P.const T 4).ndvd hn).ite (P.const T 2) (P.const T 1)
  have hbb (x : RoughInput p) : groupSize p x.val.n < 2 ^ (p.size * x.val.n) := by
    have h := Nat.pow_le_pow_left (Nat.lt_size_self p).le x.val.n
    rw [← pow_mul] at h
    have := Nat.pow_pos (n := x.val.n) hp.pos
    unfold groupSize
    omega
  have ht := trialSplitP hb hbs hB hBs hM
    (fun _ => Nat.mul_pos (by decide) (auxiliaryQ_pos hp)) (fun x => (facts x).size_pos) hbb
  have hL : P T (fun x => roughPart p x.val.n) :=
    ht.fst.congr fun x => (trial_matches_parameters (facts x) _ rfl rfl).2
  exact ⟨facts,hd,hd',hr,hs,hs',hq,hqs,(hq.npow hd hd').nsub (P.const T 1),hL,
    (hM.ndiv hL).congr fun x => Nat.div_eq_of_eq_mul_left (facts x).rough_pos
      (facts x).factorization⟩

variable {B : BaseFieldsProg p} {G : ∀ x, CurvePackage (B.model x)}
  [∀ x, Pack (G x).fiber.k] [∀ x, Pack (G x).fiber.J]
  {zs : ∀ x, List (Samples (G x).interpolation)}
  {v : ∀ x, RawSamples (G x) → ZMod (roughPart p x.val.n)}

theorem readoutP (A : OddIngredients p) (H : Params p)
    (D : Decode.Data (roughWord p) (fun x => (G x).interpolation) zs)
    (U : ∀ x, CircleTable (G x)) (c : ∀ x : RoughInput p, (ZMod (roughPart p x.val.n))ˣ)
    (hv : ∀ x z, v x z = (c x).val * tableProjection (U x).solution z)
    (hpull : PF (roughWord p) (fun x => (G x).pullback))
    (hsolve : PF (roughWord p) v)
    (w : ∀ x, (B.model x).Fˣ)
    (hw : P (roughWord p) (fun x => (G x).fiber.embed (w x : (B.model x).F))) :
    P (roughWord p) (fun x =>
      (scaledCoordinate (U x).coordinates (c x * (U x).kappa) (w x)).val) := by
  let a x := w x ^ (c x).val.val
  let t x := fiberGroupSize p x.val.n / roughPart p x.val.n *
    (scaledCoordinate (U x).coordinates (U x).kappa (a x)).val
  let u x := (factorUnit (G x).interpolation (G x).sampleBase)⁻¹ ^ t x
  have ht x : t x < fiberGroupSize p x.val.n :=
    powerTable_exponent_lt (H.facts x) x.property.2 (U x) (a x)
  have hpow (x) : CoordinateTransport.powers (G x) (v x) (w x) =
      M06.table (G x).interpolation (t x) (u x) := by
    let P := H.facts x
    let I := B.model x
    let _ : NeZero (roughPart p x.val.n) := ⟨P.rough_pos.ne'⟩
    have he : powerTable (U x) (a x) = M06.table (G x).interpolation (t x) (u x) := by
      funext z
      exact congrArg (fun y : (G x).fiber.Jˣ => (y : (G x).fiber.J)) ((U x).power_identity (a x) z)
    rw [← he]
    have hh : (w x ^ S0 p x.val.n) ^ roughPart p x.val.n = 1 := by
      rw [← pow_mul, ← P.factorization,
        show groupSize p x.val.n = Nat.card I.Fˣ by
          rw [Nat.card_units, Nat.card_eq_fintype_card, I.cardinality]; rfl]
      exact pow_card_eq_one'
    funext z
    unfold CoordinateTransport.powers powerTable a
    rw [Units.val_pow_eq_pow_val, Units.coe_map]
    change (G x).fiber.embed _ ^ _ = (G x).fiber.embed _ ^ _
    rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
    apply congrArg (fun y : I.Fˣ => (G x).fiber.embed (y : I.F))
    rw [pow_mul, pow_mul (w x ^ _), pow_right_comm (w x) (c x).val.val,
      ← pow_mul (w x ^ S0 p x.val.n)]
    apply (pow_eq_pow_iff_modEq).mpr
    apply Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hh)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hv]
  have htP : P (roughWord p) t := by
    refine Decode.recoverP (u := u) D (fun x =>
      (A.recovery x.property.1.1 _ (H.facts x) _ (G x).interpolation).1) ht ?_
    intro J Y σ s z hz
    exact ((D.K.pull s).pow (hw.pull s)
      ((H.S.pull s).nmul (hsolve s (hpull s hz)).zval)).congr fun j => congrFun (hpow _) (z j)
  refine (htP.ndiv (H.N.ndiv H.L)).congr fun x => ?_
  let _ : NeZero (roughPart p x.val.n) := ⟨(H.facts x).rough_pos.ne'⟩
  dsimp only [t,a]
  rw [Nat.mul_div_cancel_left _ (recoveryStep_pos (H.facts x))]
  simp only [scaledCoordinate, map_pow, Units.val_mul]
  congr 1
  change (U x).kappa.val * ((c x).val.val • ((U x).coordinates.coordinate (w x)).toAdd) = _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  ring

end FixedDLP.Prove2Me.M08c2
