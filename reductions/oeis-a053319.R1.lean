import OMAStatements.S_oeis_a053319

-- Reduction oeis-a053319.R1 of A053319: Distance between the smaller members of successive twin prime pairs.
-- Credit: @adavidzh

namespace OMA.R_oeis_a053319_R1
open OMA.S_oeis_a053319

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → IsTwinLower p → 11 ≤ p →
    ∃ q : ℕ, IsTwinLower q ∧ p < q ∧ ((q - p : ℕ) : ℝ) < Real.log ((p : ℝ) + 1) ^ 3

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → IsTwinLower p → 11 ≤ p →
    ∃ q : ℕ, IsTwinLower q ∧ p < q ∧ ((q - p : ℕ) : ℝ) < Real.log ((p : ℝ) + 1) ^ 3

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a053319.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a053319_R1
