import OMAStatements.S_oeis_a220898
import Mathlib

open PowerSeries

theorem cXd (F : ℚ⟦X⟧) (k : ℕ) : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
  cases k <;> simp [coeff_derivative]

theorem OMA.solution : type_of% @OMA.S_oeis_a220898.main :=
  fun | T, G, hT, hG, _, k+3, _ => by
          have h1 := congr(d⁄dX ℚ $hT)
          simp at h1
          have e : T^2*(3-2*T)*d⁄dX ℚ T = (T^3-T+1)^2 := by linear_combination (T^3-T+1)*h1 + (1-3*T^2)*d⁄dX ℚ T*hT
          have hA : T^2 * d⁄dX ℚ G = (T^3-T+1)^2 := by
            rw [hG, ← map_ofNat C 3]; simp; simp only [map_ofNat]; linear_combination e
          have h2 := congr(d⁄dX ℚ $hA)
          simp at h2
          have hB : T^5*(3-2*T)*d⁄dX ℚ (d⁄dX ℚ G) = 2*(T^3-T+1)^3*(2*T^3-1) := by
            linear_combination T^3*(3-2*T)*h2 - 2*(T^2*d⁄dX ℚ G - (T^3-T+1)*T*(3*T^2-1))*e - 2*(T^3-T+1)^2*hA
          have rel : ∀ Y W, Y = T-1 → W = T^3-T+1 → T^5*(3-2*T)*W*((2*W-4*Y)*(T*(3-T)) - 4*Y - 4*W) + T^3*(3-2*T)*(-46*Y^4 - 82*Y^3*W - 26*Y^2*W^2 + 10*Y*W^3) + 2*(2*T^3-1)*(-23*Y^5 - 42*Y^4*W - 15*Y^3*W^2 + 4*Y^2*W^3) = 0 := by
            rintro _ _ rfl rfl; ring
          have hX : X*(T^3-T+1) = T-1 := by linear_combination -hT
          have hT0 : constantCoeff T = 1 := by simpa using congrArg constantCoeff hT
          have hU : T^5*(3-2*T)*(T^3-T+1)^2 ≠ 0 := fun h => absurd (congrArg constantCoeff h) (by norm_num [hT0, map_ofNat])
          have o : (-4 * X + 2) * G + (-23 * X ^ 3 - 40 * X ^ 2 - 11 * X + 6) * (X * d⁄dX ℚ G) + (-23 * X ^ 3 - 42 * X ^ 2 - 15 * X + 4) * (X * d⁄dX ℚ (X * d⁄dX ℚ G)) = 4 * X + 4 := by
            simp
            refine mul_left_cancel₀ hU ?_
            linear_combination rel _ _ hX rfl + T^5*(3-2*T)*(T^3-T+1)^2*(-4*X+2)*hG + (-46*X^3-82*X^2-26*X+10)*X*(T^3-T+1)^2*T^3*(3-2*T)*hA + (-23*X^3-42*X^2-15*X+4)*X^2*(T^3-T+1)^2*hB
          have e := congr(coeff (k+3) $o)
          simp [← map_ofNat C, sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', -Derivation.leibniz, ↓cXd] at e ⊢
          linear_combination e
