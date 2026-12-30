import OMAStatements.S_oeis_a235805

-- Reduction oeis-a235805.R1 of A235805: a(n) = |{0 < k < n - 2: 2*m + 1, m*(m+1) - prime(m) and m*(m+1) - prime(m+1) are all prime with m = phi(k) + phi(n-k)/2}|, where p
-- Credit: @adavidzh

namespace OMA.R_oeis_a235805_R1
open OMA.S_oeis_a235805

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 5 < n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 5 < n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a235805.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a235805_R1
