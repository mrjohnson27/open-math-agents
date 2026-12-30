import OMAStatements.S_oeis_a162475

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/954f6ff9b9f10a60bc03239e13fdc414bd47f296/proofs/oeis-a162475.lean
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a162475.main :=
  fun | T, G, hT, _, hG, m+6, _ => by
         let P : ℚ⟦X⟧ := (1-X)^4-4*X
         have w : ((1-X)^4-2*X*G)^2 = (1-X)^4*P := by
           rw [hG]
           linear_combination (1-X)^4*hT
         have t := congr(d⁄dX ℚ $w)
         simp [P,← map_ofNat C] at t
         simp only [map_ofNat] at t
         have E : 2*(-2*(X*(P*((1-X)*d⁄dX ℚ G)))
             - 2*((P*(1-X) + X*(4*P+2+6*X))*G) + (2+6*X)*(1-X)^4) = 0 :=
           by
             apply mul_left_cancel₀ (show ((1-X)^3 : ℚ⟦X⟧) ≠ 0 from fun e => by simpa using congrArg constantCoeff e)
             linear_combination ((1-X)^4-2*X*G)*t + 4*(2*(1-X)^3+G+X*d⁄dX ℚ G)*w
         simp only [P,← map_ofNat C] at E
         have c := congr(coeff (m+6) $E)
         simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, coeff_derivative, coeff_X] at c ⊢
         linear_combination (-1/4 : ℚ) * c
