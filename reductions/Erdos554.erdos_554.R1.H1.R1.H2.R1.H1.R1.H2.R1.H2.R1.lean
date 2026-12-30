import OMAReductions.R_Erdos554_erdos_554_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos554.erdos_554.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos554.erdos_554.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos554_erdos_554_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Filter SimpleGraph
open scoped Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → m % 2 ≠ 0 → 5 < m → m ≤ 10 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * multicolourGraphRamsey k (cycleGraph 7) ≤ multicolourGraphRamsey k (completeGraph (Fin 3))

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → m % 2 ≠ 0 → 5 < m → m ≤ 10 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * multicolourGraphRamsey k (cycleGraph 7) ≤ multicolourGraphRamsey k (completeGraph (Fin 3))

theorem main : H1 → H2 →
    OMA.R_Erdos554_erdos_554_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_Erdos554_erdos_554_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
