import OMAStatements.S_oeis_a291514

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f06a314cb0942d2b62382c4eab8e85e2e1ad24b5/proofs/oeis-a291514.lean (via LTS Wiki)
-- Reuse the divisor minimum from the cited proof. Shift coefficients
-- twice, separating the finite prefix from the linear tail.
open PowerSeries OMA.S_oeis_a291514

theorem V (n d : ℕ) (hd : 5 < d) : val n 3 5 d = -d := by
  have (h : ℕ) (_ : 0 < h) (_ : h ≤ d) : ⌈(h : ℚ) / d⌉ = 1 :=
    Int.ceil_eq_iff.2 ⟨by simp; positivity, div_le_one_of_le₀ (by norm_cast) (by positivity)⟩
  rw [val, this 3, this 5] <;> try omega
  simp [delta]
  omega

theorem A (n : ℕ) (hn : 9 ≤ n) : a n = -n := by
  unfold a uhat
  refine le_antisymm ((Finset.fold_min_le _).2 (.inr ⟨n, by simp; omega, (V n n (by omega)).le⟩))
    ((Finset.le_fold_min _).2 ⟨by omega, fun d hd => ?_⟩)
  have := Nat.divisor_le hd
  by_cases h : 5 < d
  · rw [V n d h]; omega
  · interval_cases d <;> norm_num [val, delta] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a291514.main := by
  refine ⟨fun n hn => by rw [A, A, A] <;> omega, .trans ?_ (show -X^10 + 9 • (X^2 - X^1) = _ by ring)⟩
  rw [sq, ← mul_assoc]
  ext (_|_|_|_|_|_|_|_|_|_|_|n) <;>
    simp only [map_add,map_sub,map_neg,map_nsmul,coeff_X_pow] <;> simp [mul_sub] <;>
    first | decide +kernel | simp (disch := omega) [A] <;> omega
