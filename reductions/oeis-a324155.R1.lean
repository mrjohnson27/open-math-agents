import OMAStatements.S_oeis_a324155

-- Reduction oeis-a324155.R1 of A324155: Greatest number N such that the number of primes (<= N) <= the number of base-n-zerofree numbers (<= N).
-- Credit: @adavidzh

namespace OMA.R_oeis_a324155_R1
open OMA.S_oeis_a324155

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → ∃ k m j : ℕ, 1 < m ∧ 0 < k ∧ k < n ∧
    j < (n ^ (m + 1) - 1) / (n - 1) - n ^ m ∧ a n = k * n ^ m + j

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → ∃ k m j : ℕ, 1 < m ∧ 0 < k ∧ k < n ∧
    j < (n ^ (m + 1) - 1) / (n - 1) - n ^ m ∧ a n = k * n ^ m + j

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a324155.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a324155_R1
