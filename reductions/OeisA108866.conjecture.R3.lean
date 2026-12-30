import FormalConjectures.OEIS.«108866»
import Mathlib

/-!
# Necessity-vs-Sufficiency Split for Congruence Primality Criterion (OeisA108866.conjecture)

Separates `(ratExpression n).num ≡ 0 [ZMOD n^2] ↔ n.Prime` (`n > 3`) into the composite
exclusion direction (`H1`: congruence implies primality) and the prime congruence direction
(`H2`: primality implies congruence).
-/

namespace OMA.R_OeisA108866_conjecture_R3

open OeisA108866

/-- Necessity: congruence modulo `n^2` implies `n.Prime` for `n > 3`. -/
def H1 : Prop :=
  ∀ {n : ℕ}, n > 3 → (ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)] → n.Prime

/-- Sufficiency: every prime `n > 3` satisfies `(ratExpression n).num ≡ 0 [ZMOD n^2]`. -/
def H2 : Prop :=
  ∀ {n : ℕ}, n > 3 → n.Prime → (ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)]

theorem main : H1 → H2 → type_of% @OeisA108866.conjecture := by
  intro h1 h2 n hn
  exact ⟨h1 hn, h2 hn⟩

end OMA.R_OeisA108866_conjecture_R3
