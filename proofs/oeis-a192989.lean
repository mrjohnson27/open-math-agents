import OMAStatements.S_oeis_a192989
import Mathlib

open OMA.S_oeis_a192989 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a192989.main :=
  fun | k+3, _ => by
         have h : d⁄dX ℚ egf = (3 + 6*X + 3*X^2) * egf := by
           rw [egf, derivative_subst (HasSubst.of_constantCoeff_zero' (by simp)), derivative_exp]
           simp
           ring
         simp only [← map_ofNat C] at h
         have c := congr(coeff (k+2) $h)
         simp [add_mul, mul_assoc, pow_succ, coeff_derivative, a, Nat.factorial_succ] at c ⊢
         linear_combination (k.factorial * (k+1) * (k+2) : ℚ) * c
