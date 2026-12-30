import OMAStatements.S_oeis_a267589_c2

/-!
Proof for oeis-a267589-c2 (Rule 169, middle column). Known result; an earlier Lean proof is in
https://github.com/lefttosolve2/open-math-agents/issues/222783 by @sandervdneut-afk.

Idea: from row 1 on the cells beyond the light cone are ON. In row 5 the cells 0..5 are ON as well, so the whole
half-line i >= 0 is ON, except that cell 0 also needs its left neighbour: under Rule 169 a cell that is ON with an ON
right neighbour stays ON, whatever its left neighbour is. So the middle column is ON from row 5 on, and
a(n+1) = 2 a(n) + 1 for n >= 4.
-/

open PowerSeries
open OMA.S_oeis_a267589_c2

namespace OMA.P_oeis_a267589_c2

lemma far (t : ℕ) : ∀ i : ℤ, (t : ℤ) + 2 ≤ i → row (t + 1) i = true := by
  induction t with
  | zero =>
    intro i hi
    have h1 : i - 1 ≠ 0 := by omega
    have h2 : i ≠ 0 := by omega
    have h3 : i + 1 ≠ 0 := by omega
    simp only [row, h1, h2, h3, decide_false]
    decide
  | succ t ih =>
    intro i hi
    push_cast at hi
    rw [row, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    decide

lemma right (t : ℕ) : ∀ i : ℤ, 0 ≤ i → row (t + 5) i = true := by
  induction t with
  | zero =>
    intro i hi
    by_cases h : 6 ≤ i
    · exact far 4 i (by push_cast; omega)
    · have h' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases h' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  | succ t ih =>
    intro i hi
    rw [show t + 1 + 5 = (t + 5) + 1 by omega, row, ih i hi, ih (i + 1) (by omega)]
    cases row (t + 5) (i - 1) <;> decide

lemma a_step (t : ℕ) : a (t + 5) = 2 * a (t + 4) + 1 := by
  unfold a
  rw [show t + 5 + 1 = (t + 4 + 1) + 1 by omega, Finset.sum_range_succ,
    show t + 4 + 1 = t + 5 by omega, right t 0 le_rfl, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < t + 5 := Finset.mem_range.mp hk
    rw [show t + 5 - k = (t + 4 - k) + 1 by omega]
    split_ifs
    · ring
    · rfl
  · simp

lemma rec_shift (t : ℕ) : (a (t + 6) : ℤ) = 3 * a (t + 5) - 2 * a (t + 4) := by
  have h1 : (a (t + 6) : ℤ) = 2 * a (t + 5) + 1 := by exact_mod_cast a_step (t + 1)
  have h2 : (a (t + 5) : ℤ) = 2 * a (t + 4) + 1 := by exact_mod_cast a_step t
  linarith

lemma a0 : a 0 = 1 := by decide +kernel
lemma a1 : a 1 = 2 := by decide +kernel
lemma a2 : a 2 = 5 := by decide +kernel
lemma a3 : a 3 = 10 := by decide +kernel
lemma a4 : a 4 = 20 := by decide +kernel
lemma a5 : a 5 = 41 := by decide +kernel

lemma gf_expand (f : ℤ⟦X⟧) :
    f * ((1 - X) * (1 - 2 * X)) = f - C (3 : ℤ) * (f * X) + C (2 : ℤ) * (f * X ^ 2) := by
  have h1 : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
  have h2 : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2
  rw [h1, h2]; ring

theorem result :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 3 * a (n - 1) - 2 * a (n - 2)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X)) = 1 - X + X ^ 2 - X ^ 3 + X ^ 5 := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 6 := ⟨n - 6, by omega⟩
    exact rec_shift t
  · rw [gf_expand]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X, coeff_mk]
    simp only [coeff_mul_X_pow', coeff_mk]
    rcases n with _ | _ | _ | _ | _ | _ | t
    · simp [a0]
    · simp [coeff_succ_mul_X, a0, a1]
    · simp [coeff_succ_mul_X, a0, a1, a2]
    · simp [coeff_succ_mul_X, a1, a2, a3]
    · simp [coeff_succ_mul_X, a2, a3, a4]
    · simp [coeff_succ_mul_X, a3, a4, a5]
    · have h := rec_shift t
      rw [coeff_succ_mul_X, coeff_mk, if_pos (by omega), show t + 6 - 2 = t + 4 by omega]
      simp only [show t + 6 ≠ 0 by omega, show t + 6 ≠ 1 by omega, show t + 6 ≠ 2 by omega,
        show t + 6 ≠ 3 by omega, show t + 6 ≠ 5 by omega, if_false]
      linarith

end OMA.P_oeis_a267589_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267589_c2.main :=
  OMA.P_oeis_a267589_c2.result
