import OMAStatements.S_oeis_a228561

-- Reduction oeis-a228561.R1 of A228561: Determinant of the n X n matrix with (i,j)-entry equal to 1 or 0 according as i + j and 4*(i + j)^2 + 1 are both prime or not.
-- Credit: @adavidzh

namespace OMA.R_oeis_a228561_R1
open OMA.S_oeis_a228561

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 28 < n → a n ≠ 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 28 < n → a n ≠ 0

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a228561.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a228561_R1
