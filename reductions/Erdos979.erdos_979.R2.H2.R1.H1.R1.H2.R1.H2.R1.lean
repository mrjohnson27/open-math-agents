import OMAReductions.R_Erdos979_erdos_979_R2_H2_R1_H1_R1_H2_R1

-- Reduction Erdos979.erdos_979.R2.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos979.erdos_979.R2.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos979_erdos_979_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Filter Asymptotics

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → k ≥ 2 → k ≤ 302 → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S : Finset (Multiset ℕ), S.card = M ∧
      ∀ P ∈ S, P ∈ Erdos979.solutionSet n k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → k ≥ 2 → k ≤ 302 → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S : Finset (Multiset ℕ), S.card = M ∧
      ∀ P ∈ S, P ∈ Erdos979.solutionSet n k

theorem main : H1 → H2 →
    OMA.R_Erdos979_erdos_979_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos979_erdos_979_R2_H2_R1_H1_R1_H2_R1_H2_R1
