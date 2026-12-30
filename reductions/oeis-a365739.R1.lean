import OMAStatements.S_oeis_a365739

-- Reduction oeis-a365739.R1 of A365739: a(n)=A365339(10^n)-A365740(10^n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a365739_R1
open OMA.S_oeis_a365739

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 4 < n →
    longest (fun m => ¬ m.Prime) (10 ^ n) + 2 < longest (fun _ => True) (10 ^ n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 4 < n →
    longest (fun m => ¬ m.Prime) (10 ^ n) + 2 < longest (fun _ => True) (10 ^ n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a365739.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a365739_R1
