import OMAStatements.S_oeis_a217358

/-! `G` is the compositional inverse of `Q = G - G ^ 3 - G ^ 4`, so `G' * Q'(G) = 1` and the higher derivatives of `G`
are polynomials in `G` and `G'` divided by `Q'(G)`. The recurrence is the coefficient of `X ^ n` in a linear
differential equation for `G` with polynomial coefficients, written with the operator `F ↦ (X * F)'`, which
multiplies the `i`-th coefficient by `i + 1`. Clearing the unit `Q'(G)` and substituting `X = Q(G)` turns the
differential equation into a polynomial identity in `G`. -/

theorem elim_oeis_a217358 {R : Type} [CommRing R] (a b c e P q r s D E F : R) (h1 : D * P = 1)
    (h2 : E * P = q * D ^ 2) (h3 : F * P = r * D ^ 3 + s * D * E)
    (h4 : a * (r * P + s * q) + b * q * P ^ 2 + c * P ^ 4 + e * P ^ 5 = 0) :
    a * F + b * E + c * D + e = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a217358.main :=
  fun | G, h0, hG, m+5, _ => by
          have h1 := congr(d⁄dX ℚ $hG)
          have h2 := congr(d⁄dX ℚ $h1)
          have h3 := congr(d⁄dX ℚ $h2)
          simp [← map_ofNat C] at h1 h2 h3
          simp only [map_ofNat] at h1 h2 h3
          have h1' : d⁄dX ℚ G * (1 - 3 * G ^ 2 - 4 * G ^ 3) = 1 := by linear_combination h1
          have h2' : d⁄dX ℚ (d⁄dX ℚ G) * (1 - 3 * G ^ 2 - 4 * G ^ 3) = (6 * G + 12 * G ^ 2) * d⁄dX ℚ G ^ 2 := by
            linear_combination h2
          have h3' : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)) * (1 - 3 * G ^ 2 - 4 * G ^ 3) = (6 + 24 * G) * d⁄dX ℚ G ^ 3 + (18 * G + 36 * G ^ 2) * d⁄dX ℚ G * d⁄dX ℚ (d⁄dX ℚ G) := by
            linear_combination h3
          let A := d⁄dX ℚ (X * G)
          let B := d⁄dX ℚ (X * A)
          let K := d⁄dX ℚ (X * B)
          have key : -276 * G + 506 * A - 276 * B + 46 * K + 148 * (X * G) - 244 * (X * A) + 107 * (X * B) - 11 * (X * K) + 328 * (X * (X * G)) - 1015 * (X * (X * A)) + 1023 * (X * (X * B)) - 336 * (X * (X * K)) - 408 * (X * (X * (X * G))) + 735 * (X * (X * (X * A))) + 108 * (X * (X * (X * B))) - 347 * (X * (X * (X * K))) - 120 * (X * (X * (X * (X * G)))) + 496 * (X * (X * (X * (X * A)))) - 640 * (X * (X * (X * (X * B)))) + 256 * (X * (X * (X * (X * K)))) = -22 * X ^ 3 + 2 * X ^ 4 := by
            simp [K,B,A]
            linear_combination elim_oeis_a217358 (46 * X ^ 3 - 11 * X ^ 4 - 336 * X ^ 5 - 347 * X ^ 6 + 256 * X ^ 7) (41 * X ^ 3 - 993 * X ^ 4 - 1974 * X ^ 5 + 896 * X ^ 6) (-298 * X ^ 3 - 1370 * X ^ 4 + 368 * X ^ 5) ((88 * X ^ 3 - 8 * X ^ 4) * G - (-22 * X ^ 3 + 2 * X ^ 4)) _ _ _ _ _ _ _ h1' h2' h3'
              (by rw [← hG]; ring)
          have := congr(coeff (m+5) $key)
          simp [K,B,A, ← map_ofNat C, coeff_derivative, -Derivation.leibniz] at this
          push_cast at this ⊢
          linear_combination this
