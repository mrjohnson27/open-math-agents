import OMAStatements.S_mse_1022617_c2

-- Reduction mse-1022617-c2.R1 of A similar, but hopefully easier problem than Gilbreath's conjecture
-- Credit: @adavidzh

namespace OMA.R_mse_1022617_c2_R1
open OMA.S_mse_1022617_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n r : ℕ), n % 2 = 0 → 1 ≤ n → 1 ≤ r → row n r ≠ [] → (row n r).head? = some 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n r : ℕ), n % 2 ≠ 0 → 1 ≤ n → 1 ≤ r → row n r ≠ [] → (row n r).head? = some 1

theorem main : H1 → H2 →
    type_of% @OMA.S_mse_1022617_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n r
  by_cases hc : n % 2 = 0
  · exact @h1 n r hc
  · exact @h2 n r hc

end OMA.R_mse_1022617_c2_R1
