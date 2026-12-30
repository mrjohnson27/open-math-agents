-- corrects: oeis-a284482
import Mathlib

/-!
# A284482, corrected edition: x-axis of Rule 950 from the origin to the right edge

Source: https://oeis.org/A284482 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Mar 28 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Decimal representation of the x-axis, from the origin to the right edge, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 950", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "G.f.: (1 + x - x^2 + 5*x^3 - 2*x^4 + 4*x^5 - 8*x^7 + 16*x^8)
/ ((1 - x)*(1 + x)*(1 - 2*x)*(1 + x^2))." and "a(n) = 2*a(n-1) + a(n-4) - 2*a(n-5) for n>5."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 950, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, 0) of stage n are read as binary digits
with the origin most significant. The sequence starts at index 0. The generating function is
cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 5, as printed. That fails at n
= 7 (a(7) = 247, while 2*a(6) + a(3) - 2*a(2) = 255) and at n = 8, and it contradicts the
printed generating function, whose numerator has degree 8. Here the recurrence is asked for n >
8, the range that the generating function gives. The generating function clause is unchanged.
-/

namespace OMA.S_oeis_a284482_c2

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Read the central row from origin to right edge, most significant digit first. -/
def digits (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), ((state r n (i : ℤ) 0).toNat : ℤ) * 2 ^ (n-i)

def a (n : ℕ) : ℤ := digits 950 n

theorem main :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2)) =
      1 + X - X ^ 2 + 5 * X ^ 3 - 2 * X ^ 4 + 4 * X ^ 5 - 8 * X ^ 7 + 16 * X ^ 8) ∧
    (∀ n : ℕ, 8 < n → a n = 2 * a (n - 1) + a (n - 4) - 2 * a (n - 5)) := by
  sorry

end OMA.S_oeis_a284482_c2
