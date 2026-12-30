import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at u = 75.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ u v t : ℕ, u ≤ 75 → 0 < u → 0 < v → Odd v → ¬ 3 ∣ v → u.Coprime v → t % 2 = u % 2 →
    ¬ ((u ^ 4 < t ∧ ¬ 3 ∣ u ∧ 4 * v ^ 4 = u ^ 8 + 3 * t ^ 2) ∨
      (27 * u ^ 4 < t ∧ ¬ 3 ∣ t ∧ 4 * v ^ 4 = 243 * u ^ 8 + t ^ 2))

def H2 : Prop :=
  ∀ u v t : ℕ, 75 < u → u ≤ 150 → 0 < u → 0 < v → Odd v → ¬ 3 ∣ v → u.Coprime v → t % 2 = u % 2 →
    ¬ ((u ^ 4 < t ∧ ¬ 3 ∣ u ∧ 4 * v ^ 4 = u ^ 8 + 3 * t ^ 2) ∨
      (27 * u ^ 4 < t ∧ ¬ 3 ∣ t ∧ 4 * v ^ 4 = 243 * u ^ 8 + t ^ 2))

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 u v t hhi
  by_cases h : u ≤ 75
  · exact h1 u v t h
  · exact h2 u v t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
