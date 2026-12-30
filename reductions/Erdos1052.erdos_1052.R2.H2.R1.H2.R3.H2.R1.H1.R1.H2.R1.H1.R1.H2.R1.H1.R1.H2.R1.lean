import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q k₀ j : ℕ, 150 < q → q ≤ 300 → q ≤ 300 → q.Prime → 5 ≤ q → 2 ≤ k₀ → 1 ≤ j →
    3 * 2 ^ (k₀ - 1) ≤ 2 * q ^ j → q ^ j < 2 ^ k₀ →
    {a : ℕ | Odd a ∧ k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q = j ∧
      3 ∣ ordCompl[q] (2 ^ a + 1) ∧ 1 < ordCompl[q] (2 ^ a + 1) ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 7 ∈ S' ∧ 13 ∉ S' ∧
        (∃ r ∈ S', 223 ≤ r ∧ 7 ∣ 1+r) ∧ 3 ∈ S' ∧ 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p ∧ (p = 3 ∨ p % 3 = 1)) ∧
        (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        4 * ∏ p ∈ S'.erase 3, (1 + p) < 9 * ∏ p ∈ S'.erase 3, p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

def H2 : Prop :=
  ∀ q k₀ j : ℕ, 300 < q → q ≤ 300 → q.Prime → 5 ≤ q → 2 ≤ k₀ → 1 ≤ j →
    3 * 2 ^ (k₀ - 1) ≤ 2 * q ^ j → q ^ j < 2 ^ k₀ →
    {a : ℕ | Odd a ∧ k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q = j ∧
      3 ∣ ordCompl[q] (2 ^ a + 1) ∧ 1 < ordCompl[q] (2 ^ a + 1) ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 7 ∈ S' ∧ 13 ∉ S' ∧
        (∃ r ∈ S', 223 ≤ r ∧ 7 ∣ 1+r) ∧ 3 ∈ S' ∧ 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p ∧ (p = 3 ∨ p % 3 = 1)) ∧
        (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        4 * ∏ p ∈ S'.erase 3, (1 + p) < 9 * ∏ p ∈ S'.erase 3, p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q k₀ j hlo
  by_cases h : q ≤ 300
  · exact h1 q k₀ j hlo h
  · exact h2 q k₀ j (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
