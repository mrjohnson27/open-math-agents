import OMAStatements.S_oeis_a239232_c2

-- Reduction oeis-a239232-c2.R1 of A239232: a(n) = |{0 < k <= n: p(n+k) + 1 is prime}|, where p(.) is the partition function (A000041).
-- Credit: @adavidzh

namespace OMA.R_oeis_a239232_c2_R1
open OMA.S_oeis_a239232_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 3 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (p (n + k) + 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (p (n + k) + 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a239232_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a239232_c2_R1
