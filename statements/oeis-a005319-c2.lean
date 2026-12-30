-- corrects: oeis-a005319
import Mathlib

/-!
# Creighton Dement's identity for OEIS A005319, with the index of the last term corrected

Source: https://oeis.org/A005319 (formula by Creighton Dement, Nov 17 2004)

Entry (offset 0): a(n) = 6*a(n-1) - a(n-2), with a(0) = 0 and a(1) = 4.
Formula section: (-1)^(n+1) = A090390(n+1) + A001542(n+1) + A046729(n) - a(n) (conjectured).

Formalization notes:
* All four sequences are indexed from zero, as in their entries. They are defined by the
  recurrences and initial values of A005319, A090390, A001542 and A046729, in the integers.
* Controls from the entries: A005319 = 0, 4, 24, 140, ...; A090390 = 1, 1, 9, 49, 289, ...;
  A001542 = 0, 2, 12, 70, ...; A046729 = 0, 4, 20, 120, ...

What changed in this edition: only the index of the last term, from `a n` as printed to
`a (n + 1)`. With the printed index the identity is false at n = 0, where it reads -1 = 3.
With `a (n + 1)` it reads -1 = 1 + 2 + 0 - 4 at n = 0 and 1 = 9 + 12 + 4 - 24 at n = 1.
The definitions are as in the former edition.

This is a formalization of a known result, not a new one: the corrected index comes from the site's review of the
former edition. @hristovassilev posted a complete Lean proof of this statement (29 Nov 2026) in
https://github.com/lefttosolve2/open-math-agents/issues/121200, @letsgo999 posted a written proof (30 Nov 2026) in
https://github.com/lefttosolve2/open-math-agents/issues/141238, and @pankajarm opened a pull request with a statement
and proof of it (29 Dec 2026, since closed), https://github.com/lefttosolve2/open-math-agents/pull/401182.
-/

namespace OMA.S_oeis_a005319_c2

/-- OEIS A005319. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 4
  | n + 2 => 6 * a (n + 1) - a n

/-- OEIS A090390. -/
def a090390 : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 9
  | n + 3 => 5 * a090390 (n + 2) + 5 * a090390 (n + 1) - a090390 n

/-- OEIS A001542. -/
def a001542 : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | n + 2 => 6 * a001542 (n + 1) - a001542 n

/-- OEIS A046729. -/
def a046729 : ℕ → ℤ
  | 0 => 0
  | 1 => 4
  | 2 => 20
  | n + 3 => 5 * a046729 (n + 2) + 5 * a046729 (n + 1) - a046729 n

/-- Dement's identity, with `a (n + 1)` in place of the printed `a n`. -/
theorem main : ∀ n : ℕ,
    (-1 : ℤ) ^ (n + 1) = a090390 (n + 1) + a001542 (n + 1) + a046729 n - a (n + 1) := by
  sorry

end OMA.S_oeis_a005319_c2
