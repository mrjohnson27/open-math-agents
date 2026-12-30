import OMAStatements.S_optimal_one_planar_stack_number_four

-- Reduction optimal-one-planar-stack-number-four.R1 of The four-stack conjecture for optimal 1-planar graphs
-- Credit: @adavidzh

namespace OMA.R_optimal_one_planar_stack_number_four_R1
open OMA.S_optimal_one_planar_stack_number_four

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 2 = 0 → 8 ≤ n → G.edgeSet.ncard = 4 * n - 8 → IsOnePlanar G →
      HasStackLayout G 4

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 2 ≠ 0 → 8 ≤ n → G.edgeSet.ncard = 4 * n - 8 → IsOnePlanar G →
      HasStackLayout G 4

theorem main : H1 → H2 →
    type_of% @OMA.S_optimal_one_planar_stack_number_four.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n G
  by_cases hc : n % 2 = 0
  · exact @h1 n G hc
  · exact @h2 n G hc

end OMA.R_optimal_one_planar_stack_number_four_R1
