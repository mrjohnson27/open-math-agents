import OMAStatements.S_farhi_three_sums_floor_squares

-- Reduction farhi-three-sums-floor-squares.R1 of Farhi's three-sums conjecture for floor-square sequences
-- Credit: @adavidzh

namespace OMA.R_farhi_three_sums_floor_squares_R1
open OMA.S_farhi_three_sums_floor_squares

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → 3 ≤ a → ∀ N : ℕ, ∃ x y z : ℕ, N = x ^ 2 / a + y ^ 2 / a + z ^ 2 / a

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → 3 ≤ a → ∀ N : ℕ, ∃ x y z : ℕ, N = x ^ 2 / a + y ^ 2 / a + z ^ 2 / a

theorem main : H1 → H2 →
    type_of% @OMA.S_farhi_three_sums_floor_squares.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_farhi_three_sums_floor_squares_R1
