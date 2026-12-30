import OMAStatements.S_oeis_a228178
import Mathlib

open OMA.S_oeis_a228178
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a228178.main :=
  fun | T, G, hT, hG, k+4, _ => by
          have h2 : X*T^2 = T-1 := by linear_combination -hT
          let S := 1-2*X*T
          have hS : S^2 = 1-4*X := by linear_combination 4*X*h2
          have hL : (2*X^2-2*X^3)*G = 2-8*X+5*X^2 + (-2+4*X-X^2)*S := by
            linear_combination 2*X^2*hG + (4*X^2*(X*T^2+T-1)+4*X)*h2
          have a := congr(d⁄dX ℚ $hS)
          have b := congr(d⁄dX ℚ $hL)
          simp [← map_ofNat C] at a b
          simp only [map_ofNat] at a b
          have o : (4-22*X+36*X^2-23*X^3+2*X^4)*G +
              (2-14*X+29*X^2-21*X^3+4*X^4)*(X*d⁄dX ℚ G) = 6*X-4*X^2+5*X^3 := by
            apply mul_left_cancel₀ (mul_ne_zero (by simp [← map_ofNat C] : (4:ℚ⟦X⟧) ≠ 0) X_ne_zero)
            let V : ℚ⟦X⟧ := -2+4*X-X^2
            linear_combination -V*2*(1-4*X)*b + (2*(1-4*X)*(4-2*X)-4*V)*hL - V^2*(S*a-2*d⁄dX ℚ S*hS)
          have h := congr(coeff (k+5) $o)
          simp [sub_mul, add_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul', coeff_derivative, coeff_X_pow, coeff_X] at h ⊢
          linear_combination h
