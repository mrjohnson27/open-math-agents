import OMAStatements.S_oeis_a215689

-- Reduction oeis-a215689.R1 of A215689: Smallest prime whose decimal expansion consists of the concatenation of a 1-digit square, a 2-digit square, a 3-digit square, ...,
-- Credit: @adavidzh

namespace OMA.R_oeis_a215689_R1
open OMA.S_oeis_a215689

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → ∃ f : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 n, IsSquare (f k) ∧
    (Nat.digits 10 (f k)).length = k) ∧ (∑ k ∈ Finset.Icc 1 n, f k * 10 ^ (T n - T k)).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → ∃ f : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 n, IsSquare (f k) ∧
    (Nat.digits 10 (f k)).length = k) ∧ (∑ k ∈ Finset.Icc 1 n, f k * 10 ^ (T n - T k)).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a215689.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a215689_R1
