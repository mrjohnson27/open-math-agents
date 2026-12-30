import OMAReductions.R_oeis_a353639_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_oeis_a353639_R1_H1_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction
open ArithmeticFunction
open ArithmeticFunction
open ArithmeticFunction
open ArithmeticFunction

def H1 : Prop :=
  ∀ p e s : ℕ, p ≤ 75 → p.Prime → p % 4 = 1 → 5 ≤ e → e % 4 = 1 → Odd s → ¬ p ∣ s →
    ¬ (p ^ e * s ^ 2).Perfect


open ArithmeticFunction

def H2 : Prop :=
  ∀ p e s : ℕ, 75 < p → p ≤ 150 → p.Prime → p % 4 = 1 → 5 ≤ e → e % 4 = 1 → Odd s → ¬ p ∣ s →
    ¬ (p ^ e * s ^ 2).Perfect


open ArithmeticFunction

theorem main : H1 → H2 → OMA.R_oeis_a353639_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p e s hhi
  by_cases h : p ≤ 75
  · exact h1 p e s h
  · exact h2 p e s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a353639_R1_H1_R1_H2_R1_H1_R1_H1_R1
