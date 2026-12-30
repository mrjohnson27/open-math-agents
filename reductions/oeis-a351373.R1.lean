import OMAStatements.S_oeis_a351373

-- Reduction oeis-a351373.R1 of A351373: a(n) is the least prime that begins a sequence of 2*n consecutive primes whose sum is 6 times a prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a351373_R1
open OMA.S_oeis_a351373

/-- First half. -/
def H1 : Prop :=
  ∀ (ℓ : ℕ), ℓ % 2 = 0 → ℓ.Prime → Odd ℓ → {n : ℕ | 1 ≤ n ∧ IsLeast {p | Starts n p} ℓ}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ), ℓ % 2 ≠ 0 → ℓ.Prime → Odd ℓ → {n : ℕ | 1 ≤ n ∧ IsLeast {p | Starts n p} ℓ}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a351373.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ℓ
  by_cases hc : ℓ % 2 = 0
  · exact @h1 ℓ hc
  · exact @h2 ℓ hc

end OMA.R_oeis_a351373_R1
