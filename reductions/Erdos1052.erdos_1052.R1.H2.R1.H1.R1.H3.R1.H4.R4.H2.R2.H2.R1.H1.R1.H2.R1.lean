import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R2_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R2_H2_R1_H1_R1_H2_R1

open scoped BigOperators
open Nat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (kernel_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_odd branch_none)
open OMA.OddHarmonic (missing_three)

def H1 : Prop :=
  ∀ k p q : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card →
    2000 ≤ padicValNat 2 n → 10^7894 < n →
    S.card = k → 5 ∉ S → p ∈ S → q ∈ S → p < q →
    (∀ t ∈ S, p ≤ t) → (∀ t ∈ S, t ≠ p → q ≤ t) →
    5*p < 27*k → q < 24*(k-1) → ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ A

def H2 : Prop :=
  ∀ k p q : ℕ, 300 < k → k ≤ 300 → ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card →
    2000 ≤ padicValNat 2 n → 10^7894 < n →
    S.card = k → 5 ∉ S → p ∈ S → q ∈ S → p < q →
    (∀ t ∈ S, p ≤ t) → (∀ t ∈ S, t ≠ p → q ≤ t) →
    5*p < 27*k → q < 24*(k-1) → ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 k p q hlo
  by_cases h : k ≤ 300
  · exact h1 k p q hlo h
  · exact h2 k p q (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R2_H2_R1_H1_R1_H2_R1
