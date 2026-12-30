import OMAReductions.R_oeis_a379724_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_oeis_a379724_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a379724 (sigma)
open OMA.R_oeis_a379724_R1 (le_sigma sigma_two_pow)

def H1 : Prop :=
  ∀ a u m : ℕ, a ≤ 75 → 0 < a → 1 < u → Odd u → 2 ≤ m → Odd m → ¬ m.Prime →
    sigma m = 2 ^ a * u ^ 2 → sigma (2 ^ a * u ^ 2) ≠ 2 ^ a * u ^ 2 + m

def H2 : Prop :=
  ∀ a u m : ℕ, 75 < a → a ≤ 150 → 0 < a → 1 < u → Odd u → 2 ≤ m → Odd m → ¬ m.Prime →
    sigma m = 2 ^ a * u ^ 2 → sigma (2 ^ a * u ^ 2) ≠ 2 ^ a * u ^ 2 + m

theorem main : H1 → H2 → OMA.R_oeis_a379724_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 a u m hhi
  by_cases h : a ≤ 75
  · exact h1 a u m h
  · exact h2 a u m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a379724_R1_H2_R1_H1_R1_H1_R1_H1_R1
