import OMAStatements.S_oeis_a259539

-- Reduction oeis-a259539.R1 of A259539: Numbers m with m-1, m+1 and prime(m)+2 all prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a259539_R1
open OMA.S_oeis_a259539

/-- First half. -/
def H1 : Prop :=
  { m : ℕ | ((m - 1).Prime ∧ (m + 1).Prime ∧ (prime m + 2).Prime) ∧ m % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { m : ℕ | ((m - 1).Prime ∧ (m + 1).Prime ∧ (prime m + 2).Prime) ∧ m % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a259539.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a259539_R1
