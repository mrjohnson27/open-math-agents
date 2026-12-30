import OMAStatements.S_oeis_a288135
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a288135 PowerSeries Finset

-- Multiplication by (1+X)² takes signed second differences. The first
-- three negative coefficients pay for every possible positive tail.
theorem growth (r : ℝ) (z : weight r 0 = 1) (o : weight r 1 = 3)
    (t : weight r 2 = 4) (th : weight r 3 = 6)
    (d : ∀ n, weight r n + 1 ≤ weight r (n+1) ∧ weight r (n+1) ≤ weight r n + 2) :
    StrictMono (a r) := by
  let T : PowerSeries ℚ := 1 + X^1 + X^1 + X^2
  let b n := coeff n (denominator r * T)
  have start : b 0 = 1 ∧ b 1 = -1 ∧ b 2 = -1 ∧ b 3 = -1 ∧ b 4 ≤ 0 := by
    have h := (d 3).2
    norm_num [b, T, mul_add, -pow_one, coeff_mul_X_pow', denominator, z, o, t, th] at h ⊢
    linarith
  obtain ⟨b0,b1,b2,b3,b4⟩ := start
  have bound (m) : b m ≤ 1 := by
    rcases m with _|_|n
    · exact b0.le
    · linarith
    have eq : b (n+2) = (-1 : ℚ)^n * (weight r (n+2) - 2*weight r (n+1) + weight r n) := by
      simp [b, T, mul_add, -pow_one, coeff_mul_X_pow', denominator, pow_add]
      ring
    rcases neg_one_pow_eq_or ℚ n with s|s <;> rw [eq,s] <;> linarith [d n, d (n+1)]
  have conv (n) : ∑ j ∈ range (n+1), a r j * b (n-j) = coeff n T := by
    have e : (denominator r)⁻¹ * (denominator r * T) = T := by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [denominator, z]), one_mul]
    have h := congrArg (coeff n) e
    rwa [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have g (n : ℕ) : 0 < a r n ∧ a r n < a r (n+1) ∧
      (∑ j ∈ range n, a r j) ≤ a r (n+1) := by
    induction n using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 | 1 | 2 =>
        have h := conv 0
        have i := conv 1
        have j := conv 2
        have k := conv 3
        norm_num [sum_range_succ, b0, b1, b2, b3, T, coeff_one, coeff_X, coeff_X_pow] at h i j k ⊢
        all_goals split_ands <;> linarith
      | n+3 =>
        have p := ih n (by omega)
        have q := ih (n+2) (by omega)
        have tail : (∑ j ∈ range n, a r j * b (n+4-j)) ≤ ∑ j ∈ range n, a r j := by
          apply sum_le_sum
          intro j hj
          have := mem_range.mp hj
          exact mul_le_of_le_one_right (ih j (by omega)).1.le (bound _)
        have h := conv (n+4)
        simp [sum_range_succ, b0, b1, b2, b3, T, coeff_one, coeff_X, coeff_X_pow] at h
        rw [sum_range_succ]
        split_ands <;> linarith only [h, p, q, tail, mul_nonpos_of_nonneg_of_nonpos p.1.le b4]
  exact strictMono_nat_of_lt_succ fun n => (g n).2.1

theorem slopes (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) : StrictMono (a r) := by
  have h : ⌊r⌋ = 1 ∧ ⌊2*r⌋ = 3 ∧ ⌊3*r⌋ = 4 ∧ ⌊4*r⌋ = 6 := by
    simp only [Int.floor_eq_iff]
    split_ands <;> norm_num <;> linarith
  obtain ⟨z,o,t,u⟩ := h
  apply growth <;> try solve | norm_num [weight, z, o, t, u]
  intro n
  let x := ((n:ℝ)+1)*r
  have a1 := Int.le_floor_add x r
  have a2 := Int.le_floor_add_floor x r
  unfold weight
  rw [show (((n+1 : ℕ):ℝ)+1)*r = x+r by unfold x; push_cast; ring]
  norm_cast
  push_cast
  unfold x at *
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288135.main := by
  apply slopes
  · apply Real.le_sqrt_of_sq_le; norm_num
  · apply (Real.sqrt_lt' (by norm_num)).mpr; norm_num
