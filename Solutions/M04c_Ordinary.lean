import Solutions.M04c_Double
namespace FixedDLP.Prove2Me.M04c
open FixedDLP FixedPrimeDLP Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type} [Field K]


lemma deg3 (E : CubicModel K) : E.polynomial.natDegree = 3 := by
  simpa [CubicModel.polynomial] using natDegree_cubic (a := (1:K))
    (b := E.a2) (c := E.a1) (d := E.a0) one_ne_zero

variable {p : ℕ} [CharP K p] [Fact p.Prime]

/-- After clearing a p-th power of the denominator, exact differentials
remain exact. Here B is the linear denominator and H = A' B - A. -/
lemma mono_exact (A B H : K[X]) (hB : derivative B = 1)
    (hH : derivative A * B - A = H) (i : ℕ) (hi : i < 2*p-1)
    (hne : i ≠ p-1) :
    (A^i * B^(2*p-2-i) * H).coeff (3*p-1) = 0 := by
  have hp := (Fact.out : Nat.Prime p).pos
  have hn : ((i+1 : ℕ) : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    rintro ⟨m,hm⟩
    rcases m with _|_|m
    · simp at hm
    · simp at hm; omega
    · rw [Nat.mul_succ,Nat.mul_succ] at hm; omega
  have hneg : ((2*p-1-i : ℕ) : K) = -((i+1 : ℕ) : K) := by
    rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, show 2*p-1-i+(i+1) = 2*p by omega,
      Nat.cast_mul,CharP.cast_eq_zero K p,mul_zero]
  have he : derivative (A^(i+1)*B^(2*p-1-i)) =
      C ((i+1 : ℕ) : K) * (A^i*B^(2*p-2-i)*H) := by
    rw [derivative_mul, derivative_pow, derivative_pow, hB, ← hH, hneg,
      Nat.add_sub_cancel, show 2*p-1-i-1 = 2*p-2-i by omega, pow_succ A,
      show 2*p-1-i = (2*p-2-i)+1 by omega, pow_succ B, map_neg]
    ring
  have hh := congrArg (fun f : K[X] => f.coeff (3*p-1)) he
  simp only [coeff_derivative, coeff_C_mul, ← Nat.cast_one (R := K), ← Nat.cast_add,
    show 3*p-1+1 = 3*p by omega, Nat.cast_mul, CharP.cast_eq_zero K p, mul_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hn

omit [CharP K p] [Fact p.Prime] in
lemma clear_eval (A B H G R : K[X]) (hb : B ≠ 0) (hg : G.natDegree < 2*p-1)
    (h : let φ := algebraMap K[X] (FractionRing K[X])
         G.eval₂ (φ.comp C) (φ A / φ B) * φ B ^ (2*p-2) * φ H = φ R) :
    R = ∑ i ∈ Finset.range (G.natDegree+1),
      C (G.coeff i) * (A^i * B^(2*p-2-i) * H) := by
  let φ := algebraMap K[X] (FractionRing K[X])
  have inj := IsFractionRing.injective K[X] (FractionRing K[X])
  have hb' : φ B ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors φ inj (mem_nonZeroDivisors_of_ne_zero hb)
  apply inj
  rw [← h, eval₂_eq_sum_range, Finset.sum_mul, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ 2*p-2 := by have := Finset.mem_range.mp hi; omega
  simp only [map_mul,map_pow,RingHom.comp_apply,div_pow]
  rw [show φ B^(2*p-2) = φ B^i * φ B^(2*p-2-i) by rw [← pow_add, Nat.add_sub_of_le hle]]
  unfold φ at hb' ⊢
  field_simp

/-- Write m = (p-1)/2 and the quotient coordinate as N/B. The pullback of
the target cubic raised to m, times its coordinate differential and B^(2p),
is the source cubic raised to m times H^p. Its coefficient at 3p-1 is the
source Hasse invariant. Only the term of degree p-1 on the target can
contribute to this coefficient, by the monomial derivative identity. -/
lemma Frame.ordinary {E : CubicModel K} {r a b : K} (A : Frame E r a b)
    (hp3 : 3 ≤ p) (ho : E.Ordinary p) : (ascended a b).Ordinary p := by
  let m := (p-1)/2
  have odd := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  have hm : 2*m+1=p := by obtain ⟨k,hk⟩ := odd; unfold m; omega
  let B : K[X] := X-C r
  let N := B^2+C a*B+C b
  let H := B^2-C b
  let G := (ascended a b).polynomial ^ m
  let R := E.polynomial^m * H^p
  have hb : B ≠ 0 := X_sub_C_ne_zero _
  have hn : derivative N * B - N = H := by
    simp [N,H,B,derivative_pow,map_ofNat]
    ring
  have hg : G.natDegree < 2*p-1 := by unfold G; rw [natDegree_pow,deg3]; omega
  have hid := clear_eval (p := p) N B H G R hb hg (by
    let φ := algebraMap K[X] (FractionRing K[X])
    have hb' : φ B ≠ 0 := fun h => hb (IsFractionRing.injective K[X] _ (h.trans (map_zero φ).symm))
    have he : E.polynomial = B*N := by
      simp [B,N,CubicModel.polynomial,A.a2,A.a1,A.a0,map_ofNat]
      ring
    have eq : (ascended a b).polynomial.eval₂ (φ.comp C) (φ N/φ B) * φ B^4 =
        φ E.polynomial * φ H^2 := by
      rw [he]
      simp only [ascended, CubicModel.polynomial, eval₂_add, eval₂_mul, eval₂_pow,
        eval₂_X,eval₂_C]
      simp only [RingHom.comp_apply,map_mul,map_pow,map_sub,map_neg,map_zero,
        map_ofNat]
      field_simp
      simp only [N,H,map_add,map_sub,map_mul,map_pow]
      ring
    change G.eval₂ (φ.comp C) (φ N / φ B) * φ B ^ (2*p-2) * φ H = φ R
    unfold G R
    rw [eval₂_pow,show 2*p-2 = 4*m by omega, pow_mul, ← mul_pow, eq,
      mul_pow, ← pow_mul, mul_assoc, ← pow_succ,hm,map_mul,map_pow,map_pow])
  have htop : R.coeff (3*p-1) = (E.polynomial^m).coeff (p-1) := by
    have h1 : (E.polynomial^m).natDegree = m*3 := by rw [natDegree_pow,deg3]
    have eq : H^p = X^(2*p) - X^p * C ((2*r)^p) + C ((r^2-b)^p) := by
      rw [show H = X^2-X*C (2*r)+C (r^2-b) by simp [H,B,map_ofNat]; ring,
        add_pow_char,sub_pow_char, ← pow_mul, mul_pow, ← map_pow, ← map_pow]
    unfold R
    rw [eq, mul_add, mul_sub, ← mul_assoc, coeff_add, coeff_sub, coeff_mul_C,
      coeff_mul_C, coeff_mul_X_pow', coeff_mul_X_pow', ite_eq_left (by omega), ite_eq_left (by omega),
      coeff_eq_zero_of_natDegree_lt (show (E.polynomial^m).natDegree < 3*p-1-p by omega),
      coeff_eq_zero_of_natDegree_lt (show (E.polynomial^m).natDegree < 3*p-1 by omega),
      show 3*p-1-2*p = p-1 by omega]
    ring
  intro hz
  apply ho
  change (E.polynomial^m).coeff (p-1) = 0
  rw [← htop,hid,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [coeff_C_mul]
  by_cases hi' : i = p-1
  · subst i
    exact mul_eq_zero_of_left hz _
  rw [mono_exact (p := p) N B H (by simp [B]) hn i (by have := Finset.mem_range.mp hi; omega) hi',
    mul_zero]

end
end FixedDLP.Prove2Me.M04c
