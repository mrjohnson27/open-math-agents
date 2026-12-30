import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1_H3_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a b c : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    7 ≤ c → 2 ≤ max a b →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → c % 8 = 1) →
    (Even b → a % 8 = c % 8 ∧ a ^ 3 % 16 = c ^ 5 % 16) →
    (Even c → a % 16 = 15 ∧ 15 ≤ a ∧ 32 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ c → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = c ^ 5 % 27 ∧ (c % 9 = 1 ∨ c % 9 = 8)) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = c ^ 5 % 27) →
    (¬ 5 ∣ b → (a ^ 3 + 1) % 5 = c % 5) →
    (5 ∣ b → a ^ 3 % 5 = c % 5 ∧ 625 ∣ c ^ 5 - a ^ 3) →
    (5 ∣ c → 3125 ∣ a ^ 3 + b ^ 4) →
    a ^ 3 + b ^ 4 ≠ c ^ 5

def H2 : Prop :=
  ∀ a b c : ℕ, 300 < a → a ≤ 300 → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    7 ≤ c → 2 ≤ max a b →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → c % 8 = 1) →
    (Even b → a % 8 = c % 8 ∧ a ^ 3 % 16 = c ^ 5 % 16) →
    (Even c → a % 16 = 15 ∧ 15 ≤ a ∧ 32 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ c → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = c ^ 5 % 27 ∧ (c % 9 = 1 ∨ c % 9 = 8)) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = c ^ 5 % 27) →
    (¬ 5 ∣ b → (a ^ 3 + 1) % 5 = c % 5) →
    (5 ∣ b → a ^ 3 % 5 = c % 5 ∧ 625 ∣ c ^ 5 - a ^ 3) →
    (5 ∣ c → 3125 ∣ a ^ 3 + b ^ 4) →
    a ^ 3 + b ^ 4 ≠ c ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 a b c hlo
  by_cases h : a ≤ 300
  · exact h1 a b c hlo h
  · exact h2 a b c (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
