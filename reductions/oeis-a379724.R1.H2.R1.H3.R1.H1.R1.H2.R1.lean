import OMAReductions.R_oeis_a379724_R1_H2_R1_H3_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_oeis_a379724_R1_H2_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a379724 (sigma)
open OMA.R_oeis_a379724_R1 (le_sigma sigma_two_pow)

def H1 : Prop :=
  ∀ a u v : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 0 < a → 1 < u → Odd u → Odd v →
    sigma (2 ^ a * u ^ 2) = v ^ 2 → sigma (v ^ 2) ≠ v ^ 2 + 2 ^ a * u ^ 2

def H2 : Prop :=
  ∀ a u v : ℕ, 300 < a → a ≤ 300 → 0 < a → 1 < u → Odd u → Odd v →
    sigma (2 ^ a * u ^ 2) = v ^ 2 → sigma (v ^ 2) ≠ v ^ 2 + 2 ^ a * u ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a379724_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 a u v hlo
  by_cases h : a ≤ 300
  · exact h1 a u v hlo h
  · exact h2 a u v (Nat.lt_of_not_ge h)

end OMA.R_oeis_a379724_R1_H2_R1_H3_R1_H1_R1_H2_R1
