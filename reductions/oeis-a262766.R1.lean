import OMAStatements.S_oeis_a262766

-- Reduction oeis-a262766.R1 of A262766: Number of positive integers z such that n - phi(z^2) = x^2 + y^2 for some integers x and y with x*y*z even and phi(k^2) < n for al
-- Credit: @adavidzh

namespace OMA.R_oeis_a262766_R1
open OMA.S_oeis_a262766

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a262766.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a262766_R1
