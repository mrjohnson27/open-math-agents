import OMAStatements.S_oeis_a198445

-- Reduction oeis-a198445.R1 of A198445: Values y of record minima of the positive distance d between the square of an integer y and the fifth power of a positive integer 
-- Credit: @adavidzh

namespace OMA.R_oeis_a198445_R1
open OMA.S_oeis_a198445

/-- First half. -/
def H1 : Prop :=
  ∀ (i : ℕ), i % 2 = 0 → i < 31 → ∀ x : ℕ, xs.getD i 0 ≤ x → ∀ y : ℤ, (x : ℤ) ^ 5 < y ^ 2 →
      (ds.getD i 0 : ℤ) ≤ y ^ 2 - (x : ℤ) ^ 5

/-- Second half. -/
def H2 : Prop :=
  ∀ (i : ℕ), i % 2 ≠ 0 → i < 31 → ∀ x : ℕ, xs.getD i 0 ≤ x → ∀ y : ℤ, (x : ℤ) ^ 5 < y ^ 2 →
      (ds.getD i 0 : ℤ) ≤ y ^ 2 - (x : ℤ) ^ 5

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a198445.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro i
  by_cases hc : i % 2 = 0
  · exact @h1 i hc
  · exact @h2 i hc

end OMA.R_oeis_a198445_R1
