import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n d b : ℕ, n ≤ 75 → 3 ≤ n → 8 ≤ d → Even d → n < d →
    (∀ e, e ∣ d → e < d → e ≤ max n 5) →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    (∀ p r : ℕ, p.Prime → 0 < r → r ≤ d → (p^r).totient ∣ d →
      (univ.filter (fun i => ¬ p ∣ a i)).card % (p^r) = (if p ∣ b then 0 else 1) ∧
      (n < p^r → ¬ p ∣ b ∧ ∃ i, ¬ p ∣ a i ∧ p^d ∣ b^d - (a i)^d ∧
        ∀ j, j ≠ i → p ∣ a j)) →
    ∑ i, (a i)^d ≠ b^d

def H2 : Prop :=
  ∀ n d b : ℕ, 75 < n → n ≤ 150 → 3 ≤ n → 8 ≤ d → Even d → n < d →
    (∀ e, e ∣ d → e < d → e ≤ max n 5) →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    (∀ p r : ℕ, p.Prime → 0 < r → r ≤ d → (p^r).totient ∣ d →
      (univ.filter (fun i => ¬ p ∣ a i)).card % (p^r) = (if p ∣ b then 0 else 1) ∧
      (n < p^r → ¬ p ∣ b ∧ ∃ i, ¬ p ∣ a i ∧ p^d ∣ b^d - (a i)^d ∧
        ∀ j, j ≠ i → p ∣ a j)) →
    ∑ i, (a i)^d ≠ b^d

theorem main : H1 → H2 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n d b hhi
  by_cases h : n ≤ 75
  · exact h1 n d b h
  · exact h2 n d b (Nat.lt_of_not_ge h) hhi

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H2_R1_H2_R1_H1_R1_H1_R1
