import OMAReductions.R_oeis_a387421_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at q = 75.
-/

namespace OMA.R_oeis_a387421_R1_H2_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ q a m : ℕ, q ≤ 75 → q.Prime → q % 4 = 1 → 5 ≤ a → a % 4 = 1 → q.Coprime m →
    Odd (q ^ a * m ^ 2) → (q ^ a * m ^ 2).Perfect →
    ∀ p ∈ m.primeFactors, ¬ q ^ 2 ∣ sigma 1 (p ^ (2 * m.factorization p))

def H2 : Prop :=
  ∀ q a m : ℕ, 75 < q → q ≤ 150 → q.Prime → q % 4 = 1 → 5 ≤ a → a % 4 = 1 → q.Coprime m →
    Odd (q ^ a * m ^ 2) → (q ^ a * m ^ 2).Perfect →
    ∀ p ∈ m.primeFactors, ¬ q ^ 2 ∣ sigma 1 (p ^ (2 * m.factorization p))

theorem main : H1 → H2 → OMA.R_oeis_a387421_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 q a m hhi
  by_cases h : q ≤ 75
  · exact h1 q a m h
  · exact h2 q a m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a387421_R1_H2_R1_H2_R1_H1_R1_H1_R1
