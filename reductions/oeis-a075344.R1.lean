import OMAStatements.S_oeis_a075344

-- Reduction oeis-a075344.R1 of A075344: Number of primes between consecutive terms of A075343 (excluding endpoints).
-- Credit: @adavidzh

namespace OMA.R_oeis_a075344_R1
open OMA.S_oeis_a075344

/-- First half. -/
def H1 : Prop :=
  ∀ (b : ℕ → ℕ), Function.Injective b → b 0 = 1 →
      (∀ n : ℕ, IsLeast {v : ℕ | b n < v ∧ compositeCountBetween (b n) v = n + 1} (b (n + 1))) →
      ∀ n : ℕ, ∃ p : ℕ, b n < p ∧ p < b (n + 1) ∧ Nat.Prime p

/-- Second half. -/
def H2 : Prop :=
  ∀ (b : ℕ → ℕ), ¬ Function.Injective b → b 0 = 1 →
      (∀ n : ℕ, IsLeast {v : ℕ | b n < v ∧ compositeCountBetween (b n) v = n + 1} (b (n + 1))) →
      ∀ n : ℕ, ∃ p : ℕ, b n < p ∧ p < b (n + 1) ∧ Nat.Prime p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a075344.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro b
  by_cases hc : Function.Injective b
  · exact @h1 b hc
  · exact @h2 b hc

end OMA.R_oeis_a075344_R1
