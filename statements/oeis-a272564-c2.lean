-- corrects: oeis-a272564
import Mathlib

/-!
# A272564: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by Rule 501, based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A272564 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, May 03 2016.
Formalization: @longling12 (drafted with AI assistance)

Stage zero has one ON cell at the origin. The rule updates the whole integer plane
using bit c + 2s, with s the sum of the four orthogonal neighbors and c the center.
The count uses the square [-n,n] by [-n,n] at each stage.
The sequence starts at index 0. The ordinary generating function is cross-multiplied in ℤ⟦X⟧.

What changed in this edition: only the range of the recurrence, from `5 < n` as printed to `11 < n`. In the printed
range the recurrence fails at n = 7, 8, 9 and 11; at n = 11 it gives 508, while a(11) = 504. The generating function has a
numerator of degree 11, so it gives the recurrence exactly from n = 12 on. Everything else is as in the former edition.

This is a formalization of a known result, not a new one: @chalu72 reported the corrected range (30 Nov 2026) in
https://github.com/lefttosolve2/open-math-agents/issues/148215, and @pankajarm opened a pull request with a statement and
proof of a corrected edition (29 Dec 2026, since closed), https://github.com/lefttosolve2/open-math-agents/pull/401468.
-/

namespace OMA.S_oeis_a272564_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 501 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  (((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter fun p : ℕ × ℕ =>
    state n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n)).card : ℤ)

theorem main :
    (∀ n : ℕ, 5 < n → (a n : ℚ) = ((-13) - 9 * (-1) ^ n + 4 * (2 + (-1) ^ n) * (n : ℚ) - 4 * ((-1) + (-1) ^ n) * (n : ℚ) ^ 2) / 2) ∧
    (∀ n : ℕ, 5 < n → n % 2 = 0 → a n = 6 * (n : ℤ) - 11) ∧
    (∀ n : ℕ, 5 < n → n % 2 = 1 → a n = 4 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) ∧
    (∀ n : ℕ, 11 < n → a n = 3 * a (n - 2) - 3 * a (n - 4) + a (n - 6)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X) ^ 3) =
      (1 + 8 * X + 2 * X ^ 2 + 20 * X ^ 3 + X ^ 4 + 4 * X ^ 5 - 4 * X ^ 7 - 4 * X ^ 8 + 8 * X ^ 9
       - 4 * X ^ 11 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a272564_c2
