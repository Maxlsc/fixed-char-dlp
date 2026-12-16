import Solutions.M05a_Model
noncomputable section
namespace FixedDLP.Prove2Me.M05a
open FixedPrimeDLP FixedDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] {f g h : Word p} {I : FieldModel p n f g h}
variable {k K : Type} [Field k] [Field K]

variable [Fintype k] [Algebra k K] [Fintype K]

theorem square_fixed (h2 : (2 : K) ≠ 0) (hc : Fintype.card K = Fintype.card k ^ 2)
    (x : K) (hx : fr k K x = x) : ∃ y, y^2 = x := by
  by_cases hn : x = 0
  · exact ⟨0,by simp [hn]⟩
  have hchar : ringChar K ≠ 2 := by
    intro e
    have := ringChar.Nat.cast_ringChar (R := K)
    rw [e] at this
    exact h2 (by simpa using this)
  have hr : x ^ (Fintype.card k - 1) = 1 := by
    apply mul_right_cancel₀ hn
    rw [← pow_succ,Nat.sub_add_cancel (Fintype.card_pos),one_mul]
    exact hx
  have hq := FiniteField.odd_card_of_char_ne_two hchar
  rw [hc,sq,Nat.mul_mod] at hq
  have ho : Fintype.card k % 2 = 1 := by
    by_contra! h
    have h0 : Fintype.card k % 2 = 0 := by omega
    simp [h0] at hq
  have he : Fintype.card K / 2 = (Fintype.card k - 1) * ((Fintype.card k + 1) / 2) := by
    rw [hc]
    have hm : Fintype.card k - 1 + 1 = Fintype.card k := by omega
    have h1 : Fintype.card k + 1 = (Fintype.card k + 1) / 2 * 2 := by omega
    have h' : Fintype.card k ^ 2 = (Fintype.card k - 1) * ((Fintype.card k + 1) / 2) * 2 + 1 := by
      rw [mul_assoc,← h1]; nlinarith
    omega
  have hs := (FiniteField.isSquare_iff hchar hn).mpr (by rw [he,pow_mul,hr,one_pow])
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hs
  exact ⟨y,hy.symm⟩

namespace Quartic
variable [DecidableEq K] {Q : Quartic K}

theorem affine_exists {x t : K} (hx : x * (t^2-Q.A-x) = Q.B) : ∃ U, Q.Aff U x t := by
  have hn : x ≠ 0 := left_ne_zero_of_mul (hx ▸ Q.nz : x * (t^2-Q.A-x) ≠ 0)
  let : Q.E.curve.IsElliptic := Q.ell
  have he : Q.E.curve.toAffine.Equation x (x*t) := by
    rw [equation_iff]; simp [CubicModel.curve]
    linear_combination x * hx
  exact ⟨Point.mk he,hn,rfl,rfl⟩

theorem s_onto (hc : Fintype.card K = Fintype.card k ^ 2)
    (ha : fr k K Q.A = Q.A) (hb : fr k K Q.B = Q.B)
    (D : Option k) : ∃ U, Q.s U = D.map (algebraMap k K) := by
  cases D with
  | none => exact ⟨0,rfl⟩
  | some t =>
    let y := algebraMap k K t
    have hy : fr k K y = y := fr_base _
    obtain ⟨d,hd⟩ := square_fixed Q.two hc ((y^2-Q.A)^2-4*Q.B) (by
      rw [map_sub,map_pow,map_sub,map_pow,ha,hy,map_mul,hb,map_ofNat])
    obtain ⟨U,hu⟩ := affine_exists (Q := Q) (x := (y^2-Q.A+d)/2) (t := y) (by
      field_simp [Q.two]; linear_combination -hd)
    exact ⟨U,hu.value⟩
end Quartic

variable {A : Type} [AddCommGroup A]
structure Divisors (k K : Type) [Field k] [Field K] [Algebra k K]
    (σ : A →+ A) (b : A) (s : A → Option K) where
  div : Option k → Multiset A
  card : ∀ D, (div D).card = 2
  nodup : ∀ D, (div D).Nodup
  sum : ∀ D, (div D).sum = b
  fix : ∀ D, (div D).map σ = div D
  complete : ∀ U V, U+V = b → ({U,V} : Multiset A).map σ = {U,V} →
    ∃! D, div D = {U,V}
  mem : ∀ D U, U ∈ div D ↔ s U = D.map (algebraMap k K)
  eq : ∀ D U, div D = {U,b-U} ↔ s U = D.map (algebraMap k K)

theorem divisors (σ : A →+ A) (b : A) (s : A → Option K)
    (sb : σ b = b) (nd : ∀ U, σ U = U → U + U ≠ b)
    (fs : ∀ U V, s U = s V ↔ V = U ∨ V = b-U)
    (ss : ∀ U, s (σ U) = (s U).map (fr k K))
    (onto : ∀ D : Option k, ∃ U, s U = D.map (algebraMap k K)) :
    Nonempty (Divisors k K σ b s) := by
  choose t ht using onto
  let div := fun D => ({t D,b-t D} : Multiset A)
  have mem (D U) : U ∈ div D ↔ s U = D.map (algebraMap k K) := by
    rw [← ht,eq_comm (a := s U),fs]
    simp [div]
  have eq (D U) : div D = {U,b-U} ↔ s U = D.map (algebraMap k K) := by
    rw [← mem]
    constructor
    · intro e; rw [e]; simp
    · simp [div]
      rintro (rfl|rfl)
      · rfl
      · rw [sub_sub_cancel]; exact Multiset.pair_comm _ _
  have hfix (D) : (div D).map σ = div D := by
    have h := (eq D (σ (t D))).mpr (by
      rw [ss,ht]
      exact (fix_opt _).mpr ⟨D,rfl⟩)
    exact (show (div D).map σ = {σ (t D),b-σ (t D)} by simp [div,sb]).trans h.symm
  refine ⟨⟨div,fun D => by simp [div],?_,fun D => by simp [div],hfix,?_,mem,eq⟩⟩
  · intro D
    simp [div]
    intro e
    have hm : σ (t D) ∈ div D := hfix D ▸ Multiset.mem_map_of_mem σ (show t D ∈ div D by simp [div])
    have he : σ (t D) = t D := by simpa [div,← e] using hm
    exact nd _ he (eq_sub_iff_add_eq.mp e)
  · intro U V hsum hf
    have hv : V = b-U := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hsum)
    subst V
    have hm : σ U ∈ ({U,b-U} : Multiset A) := hf ▸ Multiset.mem_map_of_mem σ
      (show U ∈ ({U,b-U} : Multiset A) by simp)
    have hs : (s U).map (fr k K) = s U := by rw [← ss,eq_comm,fs]; simpa using hm
    obtain ⟨D,hd⟩ := (fix_opt _).mp hs
    exact ⟨D,(eq _ _).mpr hd.symm,fun D' he =>
      Option.map_injective (algebraMap k K).injective (((eq _ _).mp he).symm.trans hd.symm)⟩
