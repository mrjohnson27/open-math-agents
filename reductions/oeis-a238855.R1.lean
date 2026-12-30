import OMAStatements.S_oeis_a238855

-- Reduction oeis-a238855.R1 of A238855: Number of all right-truncatable reversible primes in base n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a238855_R1
open OMA.S_oeis_a238855

/-- First half. -/
def H1 : Prop :=
  ∀ (b : ℕ), b % 2 = 0 → 2 ≤ b → Set.Finite {p : ℕ | IsRTRP b p}

/-- Second half. -/
def H2 : Prop :=
  ∀ (b : ℕ), b % 2 ≠ 0 → 2 ≤ b → Set.Finite {p : ℕ | IsRTRP b p}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a238855.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro b
  by_cases hc : b % 2 = 0
  · exact @h1 b hc
  · exact @h2 b hc

end OMA.R_oeis_a238855_R1
