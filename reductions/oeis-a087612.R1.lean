import OMAStatements.S_oeis_a087612

-- Reduction oeis-a087612.R1 of A087612: A divisibility sequence derived from Lehmer's polynomial x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1. Square root of the terms in A059928.
-- Credit: @adavidzh

namespace OMA.R_oeis_a087612_R1
open OMA.S_oeis_a087612

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (0 < n ∧ (a n).Prime) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (0 < n ∧ (a n).Prime) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a087612.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a087612_R1
