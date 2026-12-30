import OMAStatements.S_bb6_overflow_cryptid

-- Reduction bb6-overflow-cryptid.R1 of A 6-state overflowing counter that should halt some day
-- Credit: @adavidzh

namespace OMA.R_bb6_overflow_cryptid_R1
open OMA.S_bb6_overflow_cryptid

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → run n ≠ none

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → run n ≠ none

theorem main : H1 → H2 →
    type_of% @OMA.S_bb6_overflow_cryptid.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_bb6_overflow_cryptid_R1
