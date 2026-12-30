import OMAReductions.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H2_R3

-- Reduction Erdos1137.erdos_1137.R2.H2.R1.H2.R1.H2.R3.H2.R1 of step Erdos1137.erdos_1137.R2.H2.R1.H2.R1.H2.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H2_R3_H2_R1

open Filter
open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (M : ℕ), M % 2 = 0 → M % 5 ≠ 0 → Odd M → ∃ B : ℕ, ∀ n : ℕ, B ≤ primeGap n → B ≤ primeGap (n - 1) →
    ∃ j : ℕ, j ≤ n ∧ M * min (primeGap n) (primeGap (n - 1)) ≤ primeGap j

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : ℕ), M % 2 ≠ 0 → M % 5 ≠ 0 → Odd M → ∃ B : ℕ, ∀ n : ℕ, B ≤ primeGap n → B ≤ primeGap (n - 1) →
    ∃ j : ℕ, j ≤ n ∧ M * min (primeGap n) (primeGap (n - 1)) ≤ primeGap j

theorem main : H1 → H2 →
    OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M
  by_cases hc : M % 2 = 0
  · exact @h1 M hc
  · exact @h2 M hc

end OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H2_R3_H2_R1
