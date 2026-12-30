import OMAStatements.S_oeis_a327295

-- Reduction oeis-a327295.R1 of A327295: Numbers k such that e(k) > 1 and k == e(k) (mod lambda(k)), where e(k) = A051903(k) is the maximal exponent in prime factorization
-- Credit: @adavidzh

namespace OMA.R_oeis_a327295_R1
open OMA.S_oeis_a327295

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 4 < m → ¬ m.Prime → ¬ m ≡ e m [MOD Nat.totient m]

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 4 < m → ¬ m.Prime → ¬ m ≡ e m [MOD Nat.totient m]

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a327295.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a327295_R1
