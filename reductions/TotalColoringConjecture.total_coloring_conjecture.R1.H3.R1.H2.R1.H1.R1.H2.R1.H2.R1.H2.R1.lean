import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → n % 2 ≠ 0 → 300 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, G.degree v = 6) → G.totalChromaticNumber ≤ 8

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → n % 2 ≠ 0 → 300 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, G.degree v = 6) → G.totalChromaticNumber ≤ 8

theorem main : H1 → H2 →
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
