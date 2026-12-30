import OMAReductions.R_oeis_a372128_R3_H1_R1_H1_R1

/-!
Refine H2 at b = 300.
-/

namespace OMA.R_oeis_a372128_R3_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a372128

def H1 : Prop :=
  ∀ b c K : ℕ, 150 < b → b ≤ 300 → b ≤ 300 → 0 < c →
    ∃ (k s : ℕ) (E : Finset ℕ), K ≤ k ∧ 2*k ≤ 2^s ∧ c * E.card < k ∧
      ∀ u : ℕ, k ≤ u → u < 2*k → u ∉ E →
        ∃ i : ℕ, a (i+1) = 2^s+u ∧
          ∀ j : ℕ, j < 4*i+5 →
            a (j+1) / 2^b = a (2*i+3) / 2^b → a (j+1) ≤ a (2*i+3)

def H2 : Prop :=
  ∀ b c K : ℕ, 300 < b → b ≤ 300 → 0 < c →
    ∃ (k s : ℕ) (E : Finset ℕ), K ≤ k ∧ 2*k ≤ 2^s ∧ c * E.card < k ∧
      ∀ u : ℕ, k ≤ u → u < 2*k → u ∉ E →
        ∃ i : ℕ, a (i+1) = 2^s+u ∧
          ∀ j : ℕ, j < 4*i+5 →
            a (j+1) / 2^b = a (2*i+3) / 2^b → a (j+1) ≤ a (2*i+3)

theorem main : H1 → H2 → OMA.R_oeis_a372128_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 b c K hlo
  by_cases h : b ≤ 300
  · exact h1 b c K hlo h
  · exact h2 b c K (Nat.lt_of_not_ge h)

end OMA.R_oeis_a372128_R3_H1_R1_H1_R1_H2_R1
