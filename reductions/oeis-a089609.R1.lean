import OMAStatements.S_oeis_a089609

-- Reduction oeis-a089609.R1 of A089609: Prime number of primes between squares of consecutive primes; or, primes occurring in A050216.
-- Credit: @adavidzh

namespace OMA.R_oeis_a089609_R1
open OMA.S_oeis_a089609

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n : ℕ, N ≤ n → a n < a (n + 1)

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n : ℕ, N ≤ n → a n < a (n + 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a089609.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_oeis_a089609_R1
