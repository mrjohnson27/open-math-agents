import OMAStatements.S_oeis_a268600
import Mathlib

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268600.main := by
  intro T W G hT _ hW _ hG _ n hn
  -- Rationalization makes the relation linear in the two square roots.
  have b : 4*(1-4*X)*(3-4*X)*G - 2*(3-4*X)*T - 2*(1-4*X)*(2+W) = 0 := by
    linear_combination T*(2+W)*hG - (4*(4-W^2)*G - 2*(2+W))*hT + (4*(1-4*X)*G-2*T)*hW
  have dt := congrArg (derivative ℚ) hT
  have dw := congrArg (derivative ℚ) hW
  simp [Derivation.leibniz, sq, dnum] at dt dw
  have a : 2*(1-4*X)*derivative ℚ T + 4*T = 0 := by
    linear_combination T*dt - 2*derivative ℚ T*hT
  have c : 2*(1+4*X)*derivative ℚ W - 4*W = 0 := by
    linear_combination W*dw - 2*derivative ℚ W*hW
  have da := congrArg (derivative ℚ) a
  have dc := congrArg (derivative ℚ) c
  have db := congrArg (derivative ℚ) b
  have ddb := congrArg (derivative ℚ) db
  simp [Derivation.leibniz, dnum] at da dc db ddb
  have ode : (768*X^4 - 640*X^3 + 40*X - 3)*derivative ℚ (derivative ℚ G) +
      (2304*X^3 - 640*X^2 - 112*X - 16)*derivative ℚ G +
      (576*X^2 + 160*X + 68)*G = 12 + 48*X := by
    have nz : (4*(4*X-1)^2 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ nz
    linear_combination
      (4*X-1)^2*(4*X+1)*(12*X-1)*ddb - 16*(4*X-1)*(12*X^2+3*X-1)*db +
      4*(144*X^2+48*X-13)*b + (4*X-1)*(4*X-3)*(4*X+1)*(12*X-1)*da +
      2*(192*X^3+240*X^2+84*X-23)*a - (4*X-1)^3*(12*X-1)*dc -
      6*(4*X-1)^2*(4*X+1)*c
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := congrArg (coeff (m+2)) ode
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
      coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e
