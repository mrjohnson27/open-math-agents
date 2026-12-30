import FormalConjectures.OEIS.«1146»
import Mathlib

/-!
# Parity Split for Divisibility `(k^4 - 1) ∣ (2^k - 1)` (OeisA1146.conjecture)

Separates integers `k > 1` satisfying `(k^4 - 1) ∣ (2^k - 1)` into even `k` (`H1`) and
odd `k` (`H2`).
-/

namespace OMA.R_OeisA1146_conjecture_R4

open OeisA1146

/-- Even `k > 1` dividing `2^k - 1` via `k^4 - 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → ((k ^ 4 - 1) : ℕ) ∣ (2 ^ k - 1 : ℕ) → k > 1 → ∃ n : ℕ, 2 ≤ n ∧ k = a n

/-- Odd `k > 1` dividing `2^k - 1` via `k^4 - 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ((k ^ 4 - 1) : ℕ) ∣ (2 ^ k - 1 : ℕ) → k > 1 → ∃ n : ℕ, 2 ≤ n ∧ k = a n

theorem main : H1 → H2 → type_of% @OeisA1146.conjecture := by
  intro h1 h2 k hdvd hk
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he hdvd hk
  · exact h2 k ho hdvd hk

end OMA.R_OeisA1146_conjecture_R4
