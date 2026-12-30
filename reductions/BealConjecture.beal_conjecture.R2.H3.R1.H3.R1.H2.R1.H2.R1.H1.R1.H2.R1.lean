import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a b s : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 0 < a → 7 ≤ b → 729 * a ^ 7 < s →
    a.Coprime b → s.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ s →
    b % 6 = 1 → s % 2 = a % 2 →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    4 * b ^ 7 ≠ s ^ 2 + 177147 * a ^ 14

def H2 : Prop :=
  ∀ a b s : ℕ, 300 < a → a ≤ 300 → 0 < a → 7 ≤ b → 729 * a ^ 7 < s →
    a.Coprime b → s.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ s →
    b % 6 = 1 → s % 2 = a % 2 →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    4 * b ^ 7 ≠ s ^ 2 + 177147 * a ^ 14

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 a b s hlo
  by_cases h : a ≤ 300
  · exact h1 a b s hlo h
  · exact h2 a b s (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
