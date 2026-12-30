import OMAStatements.S_oeis_a225518

-- Reduction oeis-a225518.R1 of A225518: Number of ways to express 2n+1 as p + 8*q, with p and q primes.
-- Credit: @adavidzh

namespace OMA.R_oeis_a225518_R1
open OMA.S_oeis_a225518

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 17 < m → Odd m → m ≠ 25 → m ≠ 49 →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + 8 * q

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 17 < m → Odd m → m ≠ 25 → m ≠ 49 →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + 8 * q

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a225518.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a225518_R1
