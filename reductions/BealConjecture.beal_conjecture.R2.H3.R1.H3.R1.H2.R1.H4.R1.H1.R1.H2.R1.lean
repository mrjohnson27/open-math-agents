import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1

/-!
Refine H2 at v = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ v a b : ℕ, 150 < v → v ≤ 300 → v ≤ 300 → 0 < v → 0 < a → 29 ≤ b →
    v.Coprime a → a.Coprime b → v.Coprime b → ¬ 7 ∣ v → ¬ 7 ∣ b →
    b % 14 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 14 = 1) →
    (v + 49 * a ^ 3) ^ 7 ≠ v ^ 7 + (7 * a * b) ^ 3

def H2 : Prop :=
  ∀ v a b : ℕ, 300 < v → v ≤ 300 → 0 < v → 0 < a → 29 ≤ b →
    v.Coprime a → a.Coprime b → v.Coprime b → ¬ 7 ∣ v → ¬ 7 ∣ b →
    b % 14 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 14 = 1) →
    (v + 49 * a ^ 3) ^ 7 ≠ v ^ 7 + (7 * a * b) ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 v a b hlo
  by_cases h : v ≤ 300
  · exact h1 v a b hlo h
  · exact h2 v a b (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
