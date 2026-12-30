import FormalConjectures.OEIS.«114362»
import Mathlib

/-!
# Mod-4 Odd-Index Split for Irrationality of Zeta Ratio (OeisA114362.conjecture1)

Partitions odd integers `n > 1` into `n ≡ 3 (mod 4)` (`H1`, including `n = 3, 7, 11, ...`)
and `n ≡ 1 (mod 4)` (`H2`, including `n = 5, 9, 13, ...`).
-/

namespace OMA.R_OeisA114362_conjecture1_R2

open OeisA114362

/-- Odd indices `n > 1` congruent to `3 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 4 = 3 →
    Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re)

/-- Odd indices `n > 1` congruent to `1 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 4 = 1 →
    Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re)

theorem main : H1 → H2 → type_of% @OeisA114362.conjecture1 := by
  intro h1 h2 n hn hodd
  rcases hodd with ⟨m, rfl⟩
  have hmod : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3 := by omega
  rcases hmod with h1m | h3m
  · exact h2 (2 * m + 1) hn h1m
  · exact h1 (2 * m + 1) hn h3m

end OMA.R_OeisA114362_conjecture1_R2
