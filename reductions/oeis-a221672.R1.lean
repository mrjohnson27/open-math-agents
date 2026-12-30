import OMAStatements.S_oeis_a221672

-- Reduction oeis-a221672.R1 of A221672: Length of shortest non-constant arithmetic progression (AP) containing n squares.
-- Credit: @adavidzh

namespace OMA.R_oeis_a221672_R1
open OMA.S_oeis_a221672

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 5 ≤ n → A n = G (n - 1) + 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 5 ≤ n → A n = G (n - 1) + 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a221672.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a221672_R1
