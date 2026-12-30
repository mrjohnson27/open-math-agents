import OMAStatements.S_oeis_a394418

-- Reduction oeis-a394418.R1 of A394418: a(1) = 1, a(2) = 2; for n > 2, a(n) is an unused positive number that shares a factor with a(n-1) while being as close as possible
-- Credit: @adavidzh

namespace OMA.R_oeis_a394418_R1
open OMA.S_oeis_a394418
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a394418.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a394418_R1
