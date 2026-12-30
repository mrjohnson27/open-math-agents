import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1

/-!
Refine H2 at v = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ v s t : ℕ, 150 < v → v ≤ 300 → v ≤ 300 → 0 < v → 0 < s → 1289 ≤ t → Odd t → t % 14 = 1 →
    v.Coprime s → s.Coprime t → v.Coprime t → ¬ 7 ∣ v → ¬ 7 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    (v + 49 * s ^ 3) ^ 6 < 7 * t ^ 3 → 7 ^ 11 * s ^ 18 < t ^ 3 → v ^ 6 < t ^ 3 →
    4 * t ^ 3 =
      ((v + 49 * s ^ 3) * v * (2 * v + 49 * s ^ 3)) ^ 2 +
      7 * (7 * s ^ 3 * (2 * (v + 49 * s ^ 3) ^ 2 + 3 * (v + 49 * s ^ 3) * v + 2 * v ^ 2)) ^ 2 →
    (Even s → t % 56 = 1) →
    (3 ∣ s → t % 42 = 1) →
    49 ∣ t ^ 3 - v ^ 6 →
    (v + 49 * s ^ 3) ^ 7 ≠ v ^ 7 + (7 * s * t) ^ 3

def H2 : Prop :=
  ∀ v s t : ℕ, 300 < v → v ≤ 300 → 0 < v → 0 < s → 1289 ≤ t → Odd t → t % 14 = 1 →
    v.Coprime s → s.Coprime t → v.Coprime t → ¬ 7 ∣ v → ¬ 7 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    (v + 49 * s ^ 3) ^ 6 < 7 * t ^ 3 → 7 ^ 11 * s ^ 18 < t ^ 3 → v ^ 6 < t ^ 3 →
    4 * t ^ 3 =
      ((v + 49 * s ^ 3) * v * (2 * v + 49 * s ^ 3)) ^ 2 +
      7 * (7 * s ^ 3 * (2 * (v + 49 * s ^ 3) ^ 2 + 3 * (v + 49 * s ^ 3) * v + 2 * v ^ 2)) ^ 2 →
    (Even s → t % 56 = 1) →
    (3 ∣ s → t % 42 = 1) →
    49 ∣ t ^ 3 - v ^ 6 →
    (v + 49 * s ^ 3) ^ 7 ≠ v ^ 7 + (7 * s * t) ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 v s t hlo
  by_cases h : v ≤ 300
  · exact h1 v s t hlo h
  · exact h2 v s t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
