import OMAStatements.S_oeis_a224492

-- Reduction oeis-a224492.R1 of A224492: Smallest k such that k*2*p(n)^2-1=q is prime, k*2*q^2-1=r, k*2*r^2-1=s, k*2*r^2-1=t, r, s, and t are also prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a224492_R1
open OMA.S_oeis_a224492

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ k : ℕ, 0 < k ∧
    (step k (Nat.nth Nat.Prime (n - 1))).Prime ∧
    (step k (step k (Nat.nth Nat.Prime (n - 1)))).Prime ∧
    (step k (step k (step k (Nat.nth Nat.Prime (n - 1))))).Prime ∧
    (step k (step k (step k (step k (Nat.nth Nat.Prime (n - 1)))))).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ k : ℕ, 0 < k ∧
    (step k (Nat.nth Nat.Prime (n - 1))).Prime ∧
    (step k (step k (Nat.nth Nat.Prime (n - 1)))).Prime ∧
    (step k (step k (step k (Nat.nth Nat.Prime (n - 1))))).Prime ∧
    (step k (step k (step k (step k (Nat.nth Nat.Prime (n - 1)))))).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a224492.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a224492_R1
