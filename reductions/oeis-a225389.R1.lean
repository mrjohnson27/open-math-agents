import OMAStatements.S_oeis_a225389

-- Reduction oeis-a225389.R1 of A225389: Prime powers (A025475) representable as (p+q)/2, where p and q are distinct prime powers, in two or more ways.
-- Credit: @adavidzh

namespace OMA.R_oeis_a225389_R1
open OMA.S_oeis_a225389

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (IsTerm n) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (IsTerm n) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a225389.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a225389_R1
