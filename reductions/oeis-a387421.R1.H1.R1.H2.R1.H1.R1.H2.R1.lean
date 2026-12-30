import OMAReductions.R_oeis_a387421_R1_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at q = 300.
-/

namespace OMA.R_oeis_a387421_R1_H1_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ q a m : ℕ, 150 < q → q ≤ 300 → q ≤ 300 → q.Prime → q % 4 = 1 → 5 ≤ a → a % 4 = 1 → q.Coprime m →
    Odd (q ^ a * m ^ 2) → (q ^ a * m ^ 2).Perfect →
    (m.primeFactors.filter (fun p ↦ q ∣ sigma 1 (p ^ (2 * m.factorization p)))).card ≤ 1

def H2 : Prop :=
  ∀ q a m : ℕ, 300 < q → q ≤ 300 → q.Prime → q % 4 = 1 → 5 ≤ a → a % 4 = 1 → q.Coprime m →
    Odd (q ^ a * m ^ 2) → (q ^ a * m ^ 2).Perfect →
    (m.primeFactors.filter (fun p ↦ q ∣ sigma 1 (p ^ (2 * m.factorization p)))).card ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a387421_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q a m hlo
  by_cases h : q ≤ 300
  · exact h1 q a m hlo h
  · exact h2 q a m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a387421_R1_H1_R1_H2_R1_H1_R1_H2_R1
