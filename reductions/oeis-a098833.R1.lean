import OMAStatements.S_oeis_a098833

-- Reduction oeis-a098833.R1 of A098833: Numbers n such that the sum of primes dividing n (with repetition) is a Fibonacci number.
-- Credit: @adavidzh

namespace OMA.R_oeis_a098833_R1
open OMA.S_oeis_a098833

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (IsTerm n ∧ IsTerm (n + 1)) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (IsTerm n ∧ IsTerm (n + 1)) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a098833.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a098833_R1
