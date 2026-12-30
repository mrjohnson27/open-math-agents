import OMAReductions.R_mo_336352_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_mo_336352_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → 3 ∣ n →
    (∀ b p : ℕ, 0 < b → p.Prime → p ∣ n^2+b → ¬ (4*b-1) ∣ p+b) →
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ ¬ d.Prime ∧ d ∣ n^2+b ∧ (4*b-1) ∣ d+b

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → 3 ∣ n →
    (∀ b p : ℕ, 0 < b → p.Prime → p ∣ n^2+b → ¬ (4*b-1) ∣ p+b) →
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ ¬ d.Prime ∧ d ∣ n^2+b ∧ (4*b-1) ∣ d+b

theorem main : H1 → H2 → OMA.R_mo_336352_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_336352_R2_H1_R1_H2_R1_H2_R1
