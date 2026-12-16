import Solutions.M04_Interface
import PaperLib.AlgebraicGeometry.EllipticCurve.WaterhouseClassification
import PaperLib.NumberTheory.ClassFieldHecke.IsogenyVolcano
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular

namespace FixedDLP.Prove2Me.M04a

open WeierstrassCurve TauCeti.Isogeny TauCeti TauCeti.EndomorphismOrder TauCeti.IdealAction TauCeti.BurnsideMass

/-- Bounds for prime torsion suffice since multiplication by k sends the ℓk-torsion
into the ℓ-torsion, with kernel contained in the k-torsion. -/
private theorem cyclic_of_prime_bounds (G : Type) [AddCommGroup G] [Finite G]
    (bound : ∀ ℓ : ℕ, ℓ.Prime → Nat.card (AddSubgroup.torsionBy G (ℓ : ℤ)) ≤ ℓ) :
    IsAddCyclic G := by
  classical
  let := Fintype.ofFinite G
  apply isAddCyclic_of_card_nsmul_eq_zero_le
  intro n hn
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  suffices Nat.card (AddSubgroup.torsionBy G (n : ℤ)) ≤ n by
    exact le_trans (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff.symm))) this
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      have hsub : AddSubgroup.torsionBy G ((1 : ℕ) : ℤ) = ⊥ := by
        ext x
        simp
      rw [hsub]
      simp
    obtain ⟨ℓ, hl, k, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hn
    let φ := (nsmulAddMonoidHom (α := G) k).comp
      (AddSubgroup.torsionBy G ((ℓ * k : ℕ) : ℤ)).subtype
    have hker : Nat.card φ.ker ≤ Nat.card (AddSubgroup.torsionBy G (k : ℤ)) :=
      Nat.card_le_card_of_injective
        (fun x => ⟨x.1.1, AddSubgroup.torsionBy.nsmul_iff.mpr (AddMonoidHom.mem_ker.mp x.2)⟩)
        fun _ _ h => Subtype.ext (Subtype.ext congr(($h).val))
    have hr : φ.range ≤ AddSubgroup.torsionBy G (ℓ : ℤ) := by
      rintro _ ⟨x, rfl⟩
      apply AddSubgroup.torsionBy.nsmul_iff.mpr
      change ℓ • k • x.val = 0
      rw [← mul_smul]
      exact AddSubgroup.torsionBy.nsmul_iff.mp x.property
    rw [← AddSubgroup.card_ker_mul_card_range φ]
    conv_rhs => rw [Nat.mul_comm]
    exact Nat.mul_le_mul (hker.trans (ih k (lt_mul_of_one_lt_left hk hl.one_lt) hk))
      ((AddSubgroup.card_le_of_le hr).trans (bound ℓ hl))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- If Frobenius is 1 modulo ℓ in the endomorphism ring, its degree is 1 modulo ℓ.
Expand the degree of ℓ f + π using the polarization of the degree form. -/
private theorem dvd_card_sub_one (W : WeierstrassCurve K) [W.IsElliptic] {ℓ : ℕ}
    (hlK : (ℓ : K) ≠ 0)
    (full : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ) ≃+
      (ZMod ℓ × ZMod ℓ))) : (ℓ : ℤ) ∣ (Nat.card K : ℤ) - 1 := by
  obtain ⟨f, hf⟩ :=
    (hasFullNTorsion_iff_exists_nsmul_eq_one_sub_frobenius W hlK).mp full
  let π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
  let B : Hom W.toAffine W.toAffine →+ ℤ :=
    { toFun := fun g => QuadraticMap.polar
        (fun u : Hom W.toAffine W.toAffine => (u.degree : ℤ)) g π
      map_zero' := Hom.polar_degree_zero_left π
      map_add' := fun g h => Hom.polar_degree_add_left g h π }
  have h : B (ℓ • f) = (ℓ : ℤ) * B f := by rw [map_nsmul, nsmul_eq_mul]
  have he : ℓ • f + π = 1 := sub_eq_iff_eq_add.mp hf.symm |>.symm
  change ((ℓ • f + π).degree : ℤ) - (ℓ • f).degree - π.degree = _ at h
  have hd : π.degree = Nat.card K := by
    unfold π
    rw [Hom.degree_ofIsogeny, degree_frobeniusIsogeny]
  rw [he, Hom.one_def, Hom.degree_id, hd, Hom.degree_nsmul] at h
  push_cast at h
  refine ⟨-(ℓ : ℤ) * f.degree - B f, ?_⟩
  linear_combination -h

/-- A noncyclic prime-torsion subgroup would be the whole geometric torsion.
The full torsion criterion would then give a strictly smaller discriminant. -/
private theorem cyclic_at_floor {p : ℕ} (hp : p.Prime) [CharP K p]
    (W : WeierstrassCurve K) [W.IsElliptic] (ht : ¬ (p : ℤ) ∣ W.frobeniusTrace)
    (hfloor : QuadraticEnd.endDiscr W (frobenius_notMem_intCast_of_not_dvd_trace hp ht) =
      (4 * (Nat.card K : ℤ) - W.frobeniusTrace ^ 2).toNat) :
    IsAddCyclic W.toAffine.Point := by
  apply cyclic_of_prime_bounds
  intro ℓ hl
  by_cases he : ℓ = p
  · subst ℓ
    let : ExpChar K p := ExpChar.prime hp
    convert natCard_torsionBy_le p W
  have hlK : (ℓ : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun h => he ((Nat.prime_dvd_prime_iff_eq hp hl).mp h).symm
  let : Fact ℓ.Prime := ⟨hl⟩
  let T := AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ)
  have hle : Nat.card T ≤ ℓ ^ 2 := by
    have h := (mulByIntIsogenyOfNeZero W.toAffine
      (Int.natCast_ne_zero.mpr hl.ne_zero)).card_ker_le_degree
    rw [ker_mulByIntIsogeny_eq_torsionBy, Affine.baseChange_self,
      degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast] at h
    exact h
  by_contra! hbig
  have hc : Nat.card T = ℓ ^ 2 := by
    have heq : Nat.card T = ℓ ^ Module.finrank (ZMod ℓ) T := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod]
    have hdim : 2 ≤ Module.finrank (ZMod ℓ) T := by
      apply Nat.succ_le_of_lt
      apply (Nat.pow_lt_pow_iff_right hl.one_lt).mp
      rw [pow_one, ← heq]
      exact hbig
    exact le_antisymm hle (heq.symm ▸ Nat.pow_le_pow_right hl.pos hdim)
  have full : Nonempty (T ≃+ (ZMod ℓ × ZMod ℓ)) := by
    refine ⟨(LinearEquiv.ofFinrankEq (R := ZMod ℓ) _ _ ?_).toAddEquiv⟩
    apply Nat.pow_right_injective (show 1 < Nat.card (ZMod ℓ) by rw [Nat.card_zmod]; exact hl.one_lt)
    dsimp only
    rw [← Module.natCard_eq_pow_finrank, ← Module.natCard_eq_pow_finrank,
      hc, Nat.card_prod, Nat.card_zmod, sq]
  have hq := dvd_card_sub_one W hlK full
  have hm : (ℓ : ℤ) ^ 2 ∣ W.frobeniusTrace - ((Nat.card K : ℤ) + 1) := by
    have hd := T.card_addSubgroup_dvd_card
    rw [hc] at hd
    rw [frobeniusTrace_def, pointCount_eq_card_point, sub_right_comm, sub_self, zero_sub,
      dvd_neg, ← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact hd
  obtain ⟨a, ha, hd⟩ :=
    (hasFullNTorsion_iff_exists_sq_mul_endDiscr W hp hl.pos ht hq hm).mp full
  rw [hfloor] at hd
  have hpos := QuadraticEnd.frobeniusTrace_sq_lt_four_mul_card
    (frobenius_notMem_intCast_of_not_dvd_trace (W := W) hp ht)
  let D := 4 * (Nat.card K : ℤ) - W.frobeniusTrace ^ 2
  have hD : 0 < D := sub_pos.mpr hpos
  have hl2 : 1 < (ℓ : ℤ) ^ 2 := one_lt_pow₀ (by exact_mod_cast hl.one_lt) two_ne_zero
  have hlt : (D / (ℓ : ℤ) ^ 2).toNat < D.toNat :=
    (Int.toNat_lt_toNat hD).mpr ((Int.ediv_lt_iff_lt_mul (by omega : 0 < (ℓ : ℤ) ^ 2)).mpr
      (lt_mul_of_one_lt_right hD hl2))
  exact (not_lt_of_ge ((Nat.le_mul_of_pos_left D.toNat (pow_pos ha 2)).trans_eq hd)) hlt

/-- Waterhouse gives the isogeny class. Descend by the full index of the
Frobenius order to obtain a cyclic representative. -/
theorem exists_cyclic (K : Type) [Field K] [Fintype K] [DecidableEq K]
    {p : ℕ} (hp : p.Prime) [CharP K p] (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) (ht2 : t ^ 2 < 4 * (Nat.card K : ℤ)) :
    ∃ W : WeierstrassCurve K, W.IsElliptic ∧ W.frobeniusTrace = t ∧
      IsAddCyclic W.toAffine.Point := by
  obtain ⟨e, -, he⟩ := FiniteField.card K p
  have hq : Nat.card K = p ^ (e : ℕ) := by rwa [Nat.card_eq_fintype_card]
  have hgcd : Int.gcd t p = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]
    exact (hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr ht)).symm
  obtain ⟨W, hW, hw⟩ := (frobeniusTrace_waterhouse_iff p e hq t).mpr
    ⟨by rw [hq, Nat.cast_pow] at ht2; exact ht2.le, Or.inl hgcd⟩
  have hπ := frobenius_notMem_intCast_of_not_dvd_trace (W := W) hp (by rwa [hw])
  let D := QuadraticEnd.endDiscr W hπ
  obtain ⟨c, hc, heq⟩ := QuadraticEnd.exists_sq_mul_endDiscr_eq_four_card_sub_sq hπ
  rw [hw] at heq
  have hz : (c : ℤ) ^ 2 * D = 4 * (Nat.card K : ℤ) - t ^ 2 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, show c ^ 2 * D = _ from heq,
      Int.toNat_of_nonneg (by omega)]
  have hcop : c.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hpq : (p : ℤ) ∣ (Nat.card K : ℤ) := by
      rw [hq, Nat.cast_pow]
      exact dvd_pow_self _ e.ne_zero
    have hdiv : (p : ℤ) ∣ 4 * (Nat.card K : ℤ) - t ^ 2 := by
      rw [← hz]
      exact dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.mpr hd) two_ne_zero) _
    apply ht
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2)
    simpa using dvd_sub (dvd_mul_of_dvd_right hpq 4) hdiv
  have hne : (curveFiber K t D).Nonempty := by
    refine ⟨Quotient.mk (isoSetoid K) ⟨W, hW⟩, mem_curveFiber.mpr ⟨?_, ?_⟩⟩
    · rw [IsoClass.frobeniusTrace_mk]
      exact hw
    · exact isoClassEndDiscr_mk _ hπ
  obtain ⟨X, hx⟩ := IsogenyVolcano.nonempty_curveFiber_mul_sq_nat_of_nonempty hp
    (QuadraticEnd.endDiscr_pos hπ) hc hcop (dvd_of_eq hz) hne
  obtain ⟨V, rfl⟩ := Quotient.exists_rep X
  obtain ⟨hv, hD⟩ := mem_curveFiber.mp hx
  rw [IsoClass.frobeniusTrace_mk] at hv
  let _ := V.2
  have htV : ¬ (p : ℤ) ∣ V.1.frobeniusTrace := by rwa [hv]
  refine ⟨V.1, V.2, hv, cyclic_at_floor hp V.1 htV ?_⟩
  rw [isoClassEndDiscr_mk V (frobenius_notMem_intCast_of_not_dvd_trace hp htV)] at hD
  rw [hv]
  exact hD.trans heq

end FixedDLP.Prove2Me.M04a
