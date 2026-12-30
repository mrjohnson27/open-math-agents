import OMAStatements.S_ef_lower_bound

-- Reduction ef-lower-bound.R1 of Superpolynomial lower bounds for Extended Frege
-- Credit: @adavidzh

namespace OMA.R_ef_lower_bound_R1
open OMA.S_ef_lower_bound
open Fml

/-- First half. -/
def H1 : Prop :=
  ∀ (C c : ℕ), C % 2 = 0 → ∃ φ : Fml, Taut φ ∧
    ∀ L : List Fml, EFProof L φ → C * (φ.size + 2) ^ c < proofSize L

/-- Second half. -/
def H2 : Prop :=
  ∀ (C c : ℕ), C % 2 ≠ 0 → ∃ φ : Fml, Taut φ ∧
    ∀ L : List Fml, EFProof L φ → C * (φ.size + 2) ^ c < proofSize L

theorem main : H1 → H2 →
    type_of% @OMA.S_ef_lower_bound.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro C c
  by_cases hc : C % 2 = 0
  · exact @h1 C c hc
  · exact @h2 C c hc

end OMA.R_ef_lower_bound_R1
