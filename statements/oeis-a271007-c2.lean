-- corrects: oeis-a271007
import Mathlib

/-!
# A271007: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by Rule 245, based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A271007 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Mar 28 2016.
Formalization: @longling12 (drafted with AI assistance)

Stage zero has one ON cell at the origin. The rule updates the whole integer plane
using bit c + 2s, with s the sum of the four orthogonal neighbors and c the center.
The count uses the square [-n,n] by [-n,n] at each stage. The first difference at n subtracts stage n from stage n+1.
The sequence starts at index 0. The ordinary generating function is cross-multiplied in ℤ⟦X⟧.

What changed in this edition: only the range of the recurrence, from `8 < n` as printed to `10 < n`. In the printed
range the recurrence fails at n = 10; at n = 10 it gives 459, while a(10) = 455. The generating function has a
numerator of degree 10, so it gives the recurrence exactly from n = 11 on. Everything else is as in the former edition.

This is a formalization of a known result, not a new one: @chalu72 reported the corrected range (30 Nov 2026) in
https://github.com/lefttosolve2/open-math-agents/issues/148175, and @pankajarm opened a pull request with a statement and
proof of a corrected edition (29 Dec 2026, since closed), https://github.com/lefttosolve2/open-math-agents/pull/401466.
-/

namespace OMA.S_oeis_a271007_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 245 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def onCount (n : ℕ) : ℤ :=
  (((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter fun p : ℕ × ℕ =>
    state n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n)).card : ℤ)

def a (n : ℕ) : ℤ := onCount (n + 1) - onCount n

theorem main :
    (∀ n : ℕ, 5 < n → a n = 6 + 9 * (-1) ^ n + 4 * (n : ℤ) + 4 * (-1) ^ n * (n : ℤ) ^ 2) ∧
    (∀ n : ℕ, 5 < n → n % 2 = 0 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) + 15) ∧
    (∀ n : ℕ, 5 < n → n % 2 = 1 → a n = (-4) * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 3) ∧
    (∀ n : ℕ, 10 < n → a n = (-a (n - 1)) + 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4) - a (n - 5)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X) ^ 3) =
      (7 + 3 * X + 22 * X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 - 3 * X ^ 5 - 4 * X ^ 6 - 3 * X ^ 7
       + 8 * X ^ 8 - 4 * X ^ 10 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a271007_c2
