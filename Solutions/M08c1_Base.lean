import Solutions.M08c1_Quadratic

/-! The base package uses the input vector representation and both enumerated fields. -/
noncomputable section
namespace FixedDLP.Prove2Me.M08c1

open FixedPrimeDLP FixedDLP BinaryPT BinaryCircle BinaryTwo

variable {p : ℕ} [NeZero p] [Fact p.Prime]

abbrev K (x : RoughInput p) := (baseMod x).Extension

theorem cardK (x : RoughInput p) : Fintype.card (K x) = auxiliaryQ p x.val.n := by
  rw [(baseMod x).card,ZMod.card,q_eq]

theorem primeFieldP (p : ℕ) [NeZero p] [Fact p.Prime] :
    PField (roughWord p) (fun _ => ZMod p) := PField.zmod (P.const _ p)

theorem baseModP (H : Programs p) : P (roughWord p) (fun x => (baseMod x).cs) :=
  firstPolyP H.b H.size

theorem fieldKP (H : Programs p) : PField (roughWord p) K :=
  (primeFieldP p).extensionOfCoeffs baseMod (baseModP H) (P.const _ _)

abbrev base (A : OddIngredients p) (hp3 : 3 ≤ p) : BaseFieldsProg p := by
  let T := roughWord p
  have H := programs A
  have hk := fieldKP H
  let el := fun x : RoughInput p => fieldList (baseMod x)
  have hl : P T el := fieldListP baseMod H.b H.size
  have hc : P T (fun x => Fintype.card (K x)) := H.q.congr fun x => (cardK x).symm
  let a := fun x => nonsq (el x)
  have ha := nonsqP hk hc hl
  have hns (x : RoughInput p) := nonsq_spec hp3 (el x) (fieldList_mem (baseMod x))
  let M := fun x => quad (a x) (hns x).2
  have hM : P T (fun x => (M x).cs) := (hk.neg ha).cons (hk.zero.cons hk.one.singleton)
  have hL := hk.extensionOfCoeffs M hM hc
  have hg := hk.extensionGen M hM (P.const T 2) (Small.const T 2)
  exact {
    model := model A
    packF := fun x => inferInstanceAs (Pack (M08b.Ext A (raw x)))
    faithfulF := fun x => inferInstanceAs (FaithfulPack (M08b.Ext A (raw x)))
    pfieldF := (M08b.fieldP A).reindex raw
    gP := (M08b.baseElementP A).reindex raw
    hP := (M08b.targetElementP A).reindex raw
    k := K
    pfield_k := hk
    card_k := cardK
    elems_k := el
    elems_k_P := hl
    elems_k_nodup := fun _ => List.nodup_dedup _
    elems_k_complete := fun x => fieldList_mem (baseMod x)
    eta := a
    eta_P := ha
    eta_nonzero := fun x => (hns x).1
    eta_nonsquare := fun x => (hns x).2
    k2 := fun x => (M x).Extension
    pfield_k2 := hL
    embed_k2_P :=
    hk.extensionMap M (P.const T 2) (Small.const T 2)
    frob_k2_P := fun {_ _ _} h {_} hz => (hL.pull h).pow hz (H.q.pull h)
    coords_k2 := fun x => twoCoord (M x)
    coords_k2_P := fun {_ Y _} _ {_} hz =>
      (hz.vectorCoeff (P.const Y (0 : Fin 2))).pair (hz.vectorCoeff (P.const Y (1 : Fin 2)))
    sqrtEta := fun x => (M x).gen
    sqrtEta_P := hg
    sqrtEta_sq := fun x => gen_sq (a x) (hns x).2
    sqrtEta_outside := fun x => gen_out (a x) (hns x).2
    coords_k2_spec := fun x => lin_spec (M x)
    finrank_k2 := fun x => ext_rank (M x)
    card_k2 := fun x => (M x).card.trans (congrArg (· ^ 2) (cardK x))
    elems_k2 := fun x => quadList (M x) (el x)
    elems_k2_P := quadListP M hk hL hg hl
    elems_k2_nodup := fun _ => List.nodup_dedup _
    elems_k2_complete := fun x => quadList_mem (M x) (el x) (fieldList_mem _)
    rabin_k := fun x => M08b.rabin (auxiliaryQ p x.val.n)
    rabin_k_P := rabinProgram H.q H.qs hk
    rabin_k_spec := fun x cs _ _ => by
      rw [← cardK x,← Nat.card_eq_fintype_card]
      exact M08b.rabin_iff cs }

end FixedDLP.Prove2Me.M08c1
