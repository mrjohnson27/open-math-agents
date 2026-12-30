import OMAStatements.S_mo_404691

-- Reduction mo-404691.R1 of Is the number of prime factors of 3-manifolds obtained by Dehn surgery along a link with $N$ components in $S^3$ bounded from above?
-- Credit: @adavidzh

namespace OMA.R_mo_404691_R1
open OMA.S_mo_404691

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → ∃ bound : ℕ, ∀ M : ThreeManifold, Surgery N M →
    ∀ k : ℕ, PrimeCount M k → k ≤ bound

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → ∃ bound : ℕ, ∀ M : ThreeManifold, Surgery N M →
    ∀ k : ℕ, PrimeCount M k → k ≤ bound

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_404691.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_mo_404691_R1
