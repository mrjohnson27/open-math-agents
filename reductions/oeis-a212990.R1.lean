import OMAStatements.S_oeis_a212990

-- Reduction oeis-a212990.R1 of A212990: Number of iterations needed to reach 1 when computing repeatedly absolute values of differences of the sequence "2, followed by co
-- Credit: @adavidzh

namespace OMA.R_oeis_a212990_R1
open OMA.S_oeis_a212990

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n →
    (∃ i, row n i 0 = 1) ∧ ∀ i, row n i 0 = 1 → ∀ i', i ≤ i' → row n i' 0 = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n →
    (∃ i, row n i 0 = 1) ∧ ∀ i, row n i 0 = 1 → ∀ i', i ≤ i' → row n i' 0 = 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a212990.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a212990_R1
