import OMAStatements.S_oeis_a045994

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c825802778a9a581308b8c74e47c259aa139fa21/proofs/oeis-a045994.lean
namespace OMA.S_oeis_a045994

open PowerSeries



/-- The Motzkin g.f. -/
noncomputable def Ms : ℤ⟦X⟧ := PowerSeries.mk fun n => M n

/-- The g.f. A(x) = Sum a(n) x^n. -/
noncomputable def A : ℤ⟦X⟧ := PowerSeries.mk fun n => a n

lemma coeff_Ms (n : ℕ) : coeff n Ms = M n := by simp [Ms]

lemma coeff_A (n : ℕ) : coeff n A = a n := by simp [A]

lemma cv (f : ℤ⟦X⟧) (n : ℕ) :
    coeff n (Ms*f) = ∑ k ∈ Finset.range (n+1), M k * coeff (n-k) f := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i Ms * coeff j f)]
  simp only [coeff_Ms]

lemma hQM : X^2 * Ms^2 + (X-1)*Ms+1=0 := by
  rw [sub_mul,one_mul]
  ext (_|_|m)
  · simp [Ms,coeff_X_pow_mul',M]
  · simp [coeff_Ms,coeff_X_pow_mul',M]
  · rw [pow_succ X, mul_assoc, pow_one]
    simp only [map_add,map_sub,coeff_succ_X_mul,coeff_one,coeff_Ms,map_zero,
      Nat.succ_ne_zero,if_false,sq,cv]
    rw [M,Fin.sum_univ_eq_sum_range (fun k => M k*M (m-k)) (m+1)]
    ring

lemma hA : A = Ms + X*((Ms-1)*A) := by
  ext (_|n)
  · simp [Ms,A,a,M]
  · rw [map_add,coeff_succ_X_mul,sub_mul,one_mul,map_sub,cv,coeff_A,coeff_A,
      coeff_Ms,a,←Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sub _ (by omega)]
    simp [coeff_A, show M 0 = 1 by simp [M]]

/-- The quadratic equation alpha A^2 + beta A + 1 = 0. -/
lemma quad : (X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 - X) * A ^ 2 + (X ^ 2 + 2 * X - 1) * A + 1 = 0 := by
  have hRel : Ms * (1 + X * A) - A * (1 + X) = 0 := by
    have h := hA
    linear_combination -h
  linear_combination (1 + X * A) ^ 2 * hQM -
    (X ^ 2 * (Ms * (1 + X * A) + A * (1 + X)) + (X - 1) * (1 + X * A)) * hRel

lemma coeff_T (n : ℕ) : coeff n (X * d⁄dX ℤ A) = (n : ℤ) * a n := by
  rcases n with _ | n
  · simp
  · rw [mul_comm, coeff_succ_mul_X, coeff_derivative, coeff_A]
    push_cast
    ring

end OMA.S_oeis_a045994

open OMA.S_oeis_a045994 PowerSeries in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045994.main := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have d := congr(d⁄dX ℤ $quad)
  simp [Derivation.leibniz,-eq_intCast,←map_ofNat C] at d
  simp only [map_ofNat] at d
  have hne : (2*(X^4+3*X^3+2*X^2-X)*A+(X^2+2*X-1) : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have := congr(constantCoeff $h)
    simp at this
  let P : ℤ⟦X⟧ := 1-4*X-2*X^2+11*X^3+11*X^4+3*X^5
  have ode : P*(X*d⁄dX ℤ A)+(1-6*X+2*X^2+14*X^3+17*X^4+6*X^5)*A = 1-4*X+X^2 := by
    apply mul_left_cancel₀ hne
    linear_combination (norm := (unfold P; ring))
      (1-6*X+8*X^2+2*X^3-X^4)*quad + X*P*d
  have h := congr(coeff (m+5) $ode)
  simp [P,sub_mul,add_mul,mul_assoc,-eq_intCast,←map_ofNat C,
    coeff_X_pow_mul',coeff_A,coeff_T,coeff_derivative] at h ⊢
  linear_combination h
