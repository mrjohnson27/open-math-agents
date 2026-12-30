import OMAStatements.S_oeis_a081207

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a081207.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a081207

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a081207.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 2 * D (D A) * X - C 4 * D (D A) * X ^ 2 - C 2 * D (D A) * X ^ 3 - C 4 * D (D A) * X ^ 4
        + C 2 * D (D A) * X ^ 5 - C 2 * D A - C 2 * D A * X - C 4 * D A * X ^ 2
        - C 14 * D A * X ^ 3 + C 10 * D A * X ^ 4 + C 4 * A - C 4 * A * X - C 2 * A * X ^ 2
        + C 6 * A * X ^ 3 =
      0 := by
    refine mul_left_cancel₀ (a := (1 - 3 * X - 2 * X ^ 2 + 2 * X ^ 3 + 11 * X ^ 4 + 11 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7 - 3 * X ^ 8
        + X ^ 9 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 + X)
      (A * (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (X - 2 * X ^ 2 - X ^ 3 - 2 * X ^ 4 + X ^ 5) * h2 + (-1 + 4 * X
      + 3 * X ^ 2 + 8 * X ^ 3 - 5 * X ^ 4) * h
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 2 * c
