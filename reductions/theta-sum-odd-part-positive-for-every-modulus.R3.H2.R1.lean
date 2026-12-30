import OMAReductions.R_theta_sum_odd_part_positive_for_every_modulus_R3
import Mathlib

/-!
# The first-order inequality from 4096 on: a second finite range and the tail from 8192

Step `H2` of the reduction `theta-sum-odd-part-positive-for-every-modulus.R3` is

    M(k) ≤ 2 A(k)        for every k ≥ 4096,

where `M(k) = ∑ ⌊k / a⌋` over the odd `a < k` and `A(k)` is the sum of `S(h, k)` over the `h < k`
with `h + k` odd. This reduction cuts it at `8192`: `H1` is the inequality for `4096 ≤ k < 8192`, a
finite statement, and `H2` is the inequality for `k ≥ 8192`. It moves the threshold of the open tail
and nothing else; the tail is as hard as before.

What `H1` asks for. `A(k) = 2 N(k) - ⌊k/2⌋ (k - 1)`, where `N(k)` counts the pairs `(a, j)`, `a` odd,
`k < a < 2k`, `0 < j < k`, with `⌊a j / k⌋` odd, so the inequality at `k` is
`M(k) + 2 ⌊k/2⌋ (k - 1) ≤ 4 N(k)`. The merged proof of step `R3.H1` evaluates `N(k)` in the kernel
for all `j` at once: one natural number carries `k` lanes, lane `j` holding `a j R` with
`R = ⌊2^s / k⌋ + 1`, and one bit of each lane is the parity of `⌊a j / k⌋`. With lanes of 56 bits
and `s = 41` the same computation is valid for every `k ≤ 8192`. The range `4096 ≤ k < 8192` takes
12,580,864 steps of three operations on numbers of `56 k` bits. The work for the moduli below `K`
grows like `K^3`, and the cut at `8192` is a choice of cost.

Evidence (exact integer computations by the proposer, 22 to 25 December 2026; a program and the
table of `A(k)` for `k ≤ 100000` are in github.com/surjray/theta-sum-composite):
* `M(k) ≤ 2 A(k)` for every `2 ≤ k ≤ 299999`, with equality only at `k = 2`.
* For `4096 ≤ k < 8192` the smallest values of `A(k) / M(k)` are `0.6174` (`k = 5774`), `0.6286`
  (`6929`), `0.6340` (`8033`) and `0.6362` (`4619`); the smallest value of `2 A(k) - M(k)` is `5842`,
  at `k = 4619`. In this range `A(k) ≥ 2.9 k`.
* For `8192 ≤ k ≤ 299999` the ratio is at least `0.6173` (`k = 17324`), and for
  `10^5 ≤ k ≤ 299999` at least `0.6442` (`k = 245699`).
* The ratio is small when `k + 1` has many small odd divisors (`5774 + 1 = 3·5^2·7·11`,
  `17324 + 1 = 3^2·5^2·7·11`, `245699 + 1 = 2^2·3^3·5^2·7·13`). At seventeen moduli from `675674`
  to `3346393049` for which `k + 1` or `2k - 1` is a multiple of a long product of small odd primes
  the ratio lies between `0.678` and `0.807`.
* For large `k`: `A(k) = (k/2) log k + O(k (log k)^c)` with some `c < 1` at every modulus, by the
  proposer's note in the repository named above (Theorem 53; not formalized and not yet refereed),
  and `M(k) = (k/2) log k + O(k)`. This gives the tail for all `k` beyond a bound that the argument
  does not make explicit. The proposer knows of no explicit bound at composite moduli; for primes
  the one found in the literature is `log log p ≥ 250` (R. Renneson, hexagon:2611.01493v1).

So the tail `H2` holds in every range that has been computed and, if the theorem of the note is
right, for all large `k`; it is open in between.
-/

open Finset

namespace OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3_H2_R1

/-- Finite range: the sum of `⌊k / a⌋` over the odd `a < k` is at most twice the sum of `S(h, k)`
over the `h < k` with `h + k` odd, for `4096 ≤ k < 8192`. -/
def H1 : Prop := ∀ k : ℕ, 4096 ≤ k → k < 8192 →
    ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤
      2 * ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)),
        ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)

/-- Tail: the same inequality for every `k ≥ 8192`. -/
def H2 : Prop := ∀ k : ℕ, 8192 ≤ k →
    ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤
      2 * ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)),
        ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)

theorem main : H1 → H2 → OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 8192 with h | h
  · exact h1 k hk h
  · exact h2 k h

end OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3_H2_R1
