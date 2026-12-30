import OMAStatements.S_oeis_a236412

-- Reduction oeis-a236412.R1 of A236412: a(n) = |{0 < k < n: m = phi(k)/2 + phi(n-k)/8 is an integer with p(m)^2 + q(m)^2 prime}|, where phi(.) is Euler's totient, p(.) is
-- Credit: @adavidzh

namespace OMA.R_oeis_a236412_R1
open OMA.S_oeis_a236412

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 17 < n → ∃ k m : ℕ, 0 < k ∧ k < n ∧
    8 * m = 4 * Nat.totient k + Nat.totient (n - k) ∧ (pt m ^ 2 + q m ^ 2).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 17 < n → ∃ k m : ℕ, 0 < k ∧ k < n ∧
    8 * m = 4 * Nat.totient k + Nat.totient (n - k) ∧ (pt m ^ 2 + q m ^ 2).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236412.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a236412_R1
