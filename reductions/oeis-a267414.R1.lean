import OMAStatements.S_oeis_a267414

-- Reduction oeis-a267414.R1 of A267414: Integers k such that there exist nonnegative integers x,y,z with k! = x^3 + y^3 + z^3.
-- Credit: @adavidzh

namespace OMA.R_oeis_a267414_R1
open OMA.S_oeis_a267414

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 13 < k → IsTerm k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 13 < k → IsTerm k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a267414.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a267414_R1
