import OMAStatements.S_mo_47076

open OMA.S_mo_47076
open scoped Matrix.Norms.L2Operator

namespace Phase47076

abbrev M := Matrix (Fin 3) (Fin 3) ℂ

noncomputable def a : M :=
  !![0, 5 / 8, 0; 5 / 8, 0, 3 / 8; 0, 3 / 8, 0]

noncomputable def b : M :=
  !![0, -(5 / 8) * Complex.I, 0;
     (5 / 8) * Complex.I, 0, -(3 / 8) * Complex.I;
     0, (3 / 8) * Complex.I, 0]

lemma a_self : IsSelfAdjoint a := by
  change star a = a
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [a, Matrix.star_apply]

lemma b_self : IsSelfAdjoint b := by
  change star b = b
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [b, Matrix.star_apply, star_mul, mul_comm]

lemma hyperbolic :
    Real.cosh (Real.log (5 / 4)) = 41 / 40 ∧
    Real.sinh (Real.log (5 / 4)) = 9 / 40 := by
  have hp : (0 : ℝ) < 5 / 4 := by norm_num
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_log hp]
  norm_num

lemma complex_eq :
    expression a b (Real.log (5 / 4)) (-Complex.I) =
      Matrix.diagonal ![125 / 128, 125 / 128, 9 / 40] := by
  rw [expression, hyperbolic.1, hyperbolic.2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [a, b, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal,
      Matrix.star_apply, star_mul, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_div]

lemma complex_bound : ‖expression a b (Real.log (5 / 4)) (-Complex.I)‖ ≤ 1 := by
  rw [complex_eq, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  fin_cases i <;> norm_num [norm_div]

noncomputable def p : M := Matrix.diagonal ![0, 1, 0]

lemma p_bound : ‖p‖ ≤ 1 := by
  rw [p, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  fin_cases i <;> simp

lemma compress (m : M) : p * m * p = Matrix.diagonal ![0, m 1 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p, Matrix.mul_apply, Matrix.diagonal]

lemma entry_le (m : M) : ‖m 1 1‖ ≤ ‖m‖ := by
  calc
    ‖m 1 1‖ ≤ ‖(![0, m 1 1, 0] : Fin 3 → ℂ)‖ := by
      simpa using norm_le_pi_norm (![0, m 1 1, 0] : Fin 3 → ℂ) (1 : Fin 3)
    _ = ‖p * m * p‖ := by rw [compress, Matrix.l2_opNorm_diagonal]
    _ ≤ ‖m‖ := by
      calc
        ‖p * m * p‖ ≤ ‖p * m‖ * ‖p‖ := norm_mul_le _ _
        _ ≤ ‖p * m‖ * 1 := mul_le_mul_of_nonneg_left p_bound (norm_nonneg _)
        _ = ‖p * m‖ := mul_one _
        _ ≤ ‖p‖ * ‖m‖ := norm_mul_le _ _
        _ ≤ 1 * ‖m‖ := mul_le_mul_of_nonneg_right p_bound (norm_nonneg _)
        _ = ‖m‖ := one_mul _

lemma real_entry (t : ℝ) (w : ℂ) (hw : w = 1 ∨ w = -1) :
    expression a b t w 1 1 = ((Real.cosh t * (17 / 16) : ℝ) : ℂ) := by
  rcases hw with rfl | rfl <;>
    apply Complex.ext <;>
    norm_num [expression, a, b, Matrix.mul_apply, Fin.sum_univ_succ,
      star_mul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_div]

end Phase47076

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47076.main) := by
  intro h
  open Phase47076 in
  obtain ⟨t, w, hw, hbound⟩ :=
    h M a b a_self b_self
      ⟨Real.log (5 / 4), -Complex.I, by simp, complex_bound⟩
  open Phase47076 in
  have he := (entry_le (expression a b t w)).trans hbound
  open Phase47076 in
  rw [real_entry t w hw, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at he
  nlinarith [Real.one_le_cosh t]
