import OMAStatements.S_oeis_a241206_c2

-- Reduction oeis-a241206-c2.R1 of A241206: Greatest n-digit prime having at least n-1 identical digits.
-- Credit: @adavidzh

namespace OMA.R_oeis_a241206_c2_R1
open OMA.S_oeis_a241206_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ p : ℕ, IsGreatest {q : ℕ | IsCandidate n q} p ∧
    n - 1 ≤ (Nat.digits 10 p).count 9 ∧ 0 ∉ Nat.digits 10 p

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ p : ℕ, IsGreatest {q : ℕ | IsCandidate n q} p ∧
    n - 1 ≤ (Nat.digits 10 p).count 9 ∧ 0 ∉ Nat.digits 10 p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a241206_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a241206_c2_R1
