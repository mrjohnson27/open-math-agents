import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ u v w : ℕ, 150 < u → u ≤ 300 → u ≤ 300 → 0 < u → u < v → 5 ≤ w → u % 2 = 1 → v % 2 = 1 → w % 4 = 1 →
    u.Coprime v → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    ((∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
        u ^ 2 + v ^ 2 = 2 * a ^ 5 ∧ (u ^ 2) ^ 5 + (v ^ 2) ^ 5 = 2 * a ^ 5 * b ^ 5 ∧
        w = a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 20 ∣ q - 1) ∨
     (∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ 5 ∣ b ∧
        u ^ 2 + v ^ 2 = 2 * 625 * a ^ 5 ∧
        (u ^ 2) ^ 5 + (v ^ 2) ^ 5 = 2 * 3125 * a ^ 5 * b ^ 5 ∧
        w = 5 * a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 20 ∣ q - 1)) →
    (u ^ 2) ^ 5 + (v ^ 2) ^ 5 ≠ 2 * w ^ 5

def H2 : Prop :=
  ∀ u v w : ℕ, 300 < u → u ≤ 300 → 0 < u → u < v → 5 ≤ w → u % 2 = 1 → v % 2 = 1 → w % 4 = 1 →
    u.Coprime v → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    ((∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
        u ^ 2 + v ^ 2 = 2 * a ^ 5 ∧ (u ^ 2) ^ 5 + (v ^ 2) ^ 5 = 2 * a ^ 5 * b ^ 5 ∧
        w = a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 20 ∣ q - 1) ∨
     (∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ 5 ∣ b ∧
        u ^ 2 + v ^ 2 = 2 * 625 * a ^ 5 ∧
        (u ^ 2) ^ 5 + (v ^ 2) ^ 5 = 2 * 3125 * a ^ 5 * b ^ 5 ∧
        w = 5 * a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 20 ∣ q - 1)) →
    (u ^ 2) ^ 5 + (v ^ 2) ^ 5 ≠ 2 * w ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 u v w hlo
  by_cases h : u ≤ 300
  · exact h1 u v w hlo h
  · exact h2 u v w (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
