import OMAStatements.S_mo_173670

-- Reduction mo-173670.R1 of Arguments for the second Hardy–Littlewood conjecture being false?
-- Credit: @adavidzh

namespace OMA.R_mo_173670_R1
open OMA.S_mo_173670

/-- First half. -/
def H1 : Prop :=
  ∀ (x y : ℕ), x % 2 = 0 → 2 < x → 2 < y → x < y →
      (Nat.primeCounting (x + y) : ℤ) - (Nat.primeCounting y : ℤ) ≤ (Nat.primeCounting x : ℤ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (x y : ℕ), x % 2 ≠ 0 → 2 < x → 2 < y → x < y →
      (Nat.primeCounting (x + y) : ℤ) - (Nat.primeCounting y : ℤ) ≤ (Nat.primeCounting x : ℤ)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_173670.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro x y
  by_cases hc : x % 2 = 0
  · exact @h1 x y hc
  · exact @h2 x y hc

end OMA.R_mo_173670_R1
