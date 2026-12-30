import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ u v t : ℕ, 150 < u → u ≤ 300 → u ≤ 300 → 0 < u → 0 < v → 7 ≤ v → 27 * u ^ 4 < t →
    Odd v → ¬ 3 ∣ v → ¬ 3 ∣ t → u.Coprime v → t % 2 = u % 2 →
    (Odd u → Odd t ∧ (t % 8 = 1 ∨ t % 8 = 7)) →
    (Even u → t % 4 = 2 ∧ ((t / 2) % 8 = 1 ∨ (t / 2) % 8 = 7)) →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) → v % 6 = 1 →
    4 * v ^ 4 ≠ 243 * u ^ 8 + t ^ 2

def H2 : Prop :=
  ∀ u v t : ℕ, 300 < u → u ≤ 300 → 0 < u → 0 < v → 7 ≤ v → 27 * u ^ 4 < t →
    Odd v → ¬ 3 ∣ v → ¬ 3 ∣ t → u.Coprime v → t % 2 = u % 2 →
    (Odd u → Odd t ∧ (t % 8 = 1 ∨ t % 8 = 7)) →
    (Even u → t % 4 = 2 ∧ ((t / 2) % 8 = 1 ∨ (t / 2) % 8 = 7)) →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) → v % 6 = 1 →
    4 * v ^ 4 ≠ 243 * u ^ 8 + t ^ 2

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 u v t hlo
  by_cases h : u ≤ 300
  · exact h1 u v t hlo h
  · exact h2 u v t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
