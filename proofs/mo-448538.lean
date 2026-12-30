import OMAStatements.S_mo_448538

open OMA.S_mo_448538 Polynomial

-- Complement the quadratic family in the original disproof.
-- At 0 its first Bernstein coefficient must be 1, so at 1/2 that
-- term alone gives a lower bound, independent of the remaining coefficients.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448538.main) := by
  rintro ⟨B,h⟩
  let d := (1/2:ℝ)^(B 2)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  let r := 4-d
  have hr : 0 < r := by unfold r; linarith
  let p : Polynomial ℝ := 1-C r*X*(1-X)
  have deg : p.natDegree = 2 := by
    unfold p
    compute_degree! <;> linarith
  have pos (x : ℝ) : 0 < p.eval x := by
    simp [p]
    have : r < 4 := sub_lt_self _ hd
    nlinarith [mul_nonneg hr.le (sq_nonneg (x-1/2))]
  obtain ⟨n,hn,b,hb,e⟩ := h p (fun x hx => ⟨(pos x).le,by
    simp [p]; exact mul_nonneg (mul_nonneg hr.le hx.1) (sub_nonneg.mpr hx.2)⟩)
    (fun x hx => ⟨pos x,by
      simp [p]; exact mul_pos (mul_pos hr hx.1) (sub_pos.mpr hx.2)⟩)
  rw [deg] at hn
  have z := congrArg (eval 0) e
  rw [eval_finsetSum, Fin.sum_univ_succ] at z
  simp [p] at z
  have E := congrArg (eval (1/2)) e
  rw [eval_finsetSum] at E
  have low := Finset.single_le_sum (s := Finset.univ)
    (f := fun k : Fin (n+1) => eval (1/2:ℝ) (C (b k * (n.choose k.val : ℝ)) *
      X ^ k.val * (1-X) ^ (n-k.val))) (fun k _ => by
      simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one]
      have := (hb k).1
      positivity) (Finset.mem_univ 0)
  rw [← E] at low
  norm_num [p,← z] at low
  have hdn : d ≤ (1/2:ℝ)^n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  unfold r at low
  linarith
