import OMAStatements.S_oeis_a094189

-- Reduction oeis-a094189.R1 of A094189: Number of primes between n^2-n and n^2 (inclusive).
-- Credit: @adavidzh

namespace OMA.R_oeis_a094189_R1
open OMA.S_oeis_a094189

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 11 < n → 1 < oppermannCount n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 11 < n → 1 < oppermannCount n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a094189.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a094189_R1
