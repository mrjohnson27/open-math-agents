import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1

/-!
Refine H2 at c = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ c q d : ℕ, 150 < c → c ≤ 300 → c ≤ 300 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors = {q} → c ≠ 9 → 25 ≤ c → ¬ 3 ∣ c → c % 3 = 1 →
    q % 3 = 2 → d.Prime → d % 6 = 5 → orderOf (4 : ZMod q) = d →
    ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → Odd a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * (1 + c)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (2 ^ a + 1) * (1 + c) * (∏ p ∈ S, (1 + p)) =
        (2 * (2 ^ a * c)) * ∏ p ∈ S, p →
      3 ∈ S → (∀ t ∈ S, t ≠ 3 → t % 3 = 1) →
      d ∈ a.primeFactors → ¬ d ^ 2 ∣ a → d < a →
      (∀ k ∈ a.primeFactors, k ≠ d → k % 6 = 1) →
      ∀ p ∈ S, p % 4 = 3 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1) →
        (1 + p).factorization 2 ≤ V

def H2 : Prop :=
  ∀ c q d : ℕ, 300 < c → c ≤ 300 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors = {q} → c ≠ 9 → 25 ≤ c → ¬ 3 ∣ c → c % 3 = 1 →
    q % 3 = 2 → d.Prime → d % 6 = 5 → orderOf (4 : ZMod q) = d →
    ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → Odd a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * (1 + c)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (2 ^ a + 1) * (1 + c) * (∏ p ∈ S, (1 + p)) =
        (2 * (2 ^ a * c)) * ∏ p ∈ S, p →
      3 ∈ S → (∀ t ∈ S, t ≠ 3 → t % 3 = 1) →
      d ∈ a.primeFactors → ¬ d ^ 2 ∣ a → d < a →
      (∀ k ∈ a.primeFactors, k ≠ d → k % 6 = 1) →
      ∀ p ∈ S, p % 4 = 3 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1) →
        (1 + p).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 c q d hlo
  by_cases h : c ≤ 300
  · exact h1 c q d hlo h
  · exact h2 c q d (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1
