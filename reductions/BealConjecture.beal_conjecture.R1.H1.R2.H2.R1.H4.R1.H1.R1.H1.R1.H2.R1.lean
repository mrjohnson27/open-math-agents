import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H4_R1_H1_R1_H1_R1

/-!
Refine H2 at v = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ v s t : ℕ, 150 < v → v ≤ 300 → v ≤ 300 → 0 < v → 0 < s → 121 ≤ t → Odd t → t % 10 = 1 →
    v.Coprime s → s.Coprime t → v.Coprime t → ¬ 5 ∣ v → ¬ 5 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    (v + 25 * s ^ 3) ^ 4 < 5 * t ^ 3 → 78125 * s ^ 12 < t ^ 3 → v ^ 4 < t ^ 3 →
    4 * t ^ 3 + 78125 * s ^ 12 = ((v + 25 * s ^ 3) ^ 2 + v ^ 2) ^ 2 →
    (Even s → t % 40 = 1) →
    (3 ∣ s → t % 30 = 1) →
    25 ∣ t ^ 3 - v ^ 4 →
    (v + 25 * s ^ 3) ^ 5 ≠ v ^ 5 + (5 * s * t) ^ 3

def H2 : Prop :=
  ∀ v s t : ℕ, 300 < v → v ≤ 300 → 0 < v → 0 < s → 121 ≤ t → Odd t → t % 10 = 1 →
    v.Coprime s → s.Coprime t → v.Coprime t → ¬ 5 ∣ v → ¬ 5 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    (v + 25 * s ^ 3) ^ 4 < 5 * t ^ 3 → 78125 * s ^ 12 < t ^ 3 → v ^ 4 < t ^ 3 →
    4 * t ^ 3 + 78125 * s ^ 12 = ((v + 25 * s ^ 3) ^ 2 + v ^ 2) ^ 2 →
    (Even s → t % 40 = 1) →
    (3 ∣ s → t % 30 = 1) →
    25 ∣ t ^ 3 - v ^ 4 →
    (v + 25 * s ^ 3) ^ 5 ≠ v ^ 5 + (5 * s * t) ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 v s t hlo
  by_cases h : v ≤ 300
  · exact h1 v s t hlo h
  · exact h2 v s t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
