import OMAStatements.S_oeis_a083428

/-!
# A083428: a searched range and an open tail

The claim is that the digits of `1, 2, …, 3n+1` can always be rearranged into a
prime.  It is split at `n = 100`.

* `H1` — `1 ≤ n ≤ 100`.  This is a finite statement, settled up to certification
  by search (below).
* `H2` — `n > 100`.  This is the open tail.

**Search.**  For every `n ≤ 100` a random shuffle of the digit multiset (fixed
seed `12345`), with the first digit nonzero and the last in `{1, 3, 7, 9}`, hit a
strong probable prime to the twelve bases `2, 3, …, 37`.  For small `n`:
`n = 1` gives `4231`, `n = 2` gives `1562347`, `n = 3` gives `15198246307`.  The
search took 37 shuffles at `n = 10` (53 digits), 61 at `n = 50` (345 digits)
and 1,649 at `n = 100` (795 digits), with the worst case 4,490 at `n = 93`
and 52,225 shuffles over the whole range.  The numbers found are *probable*
primes.  A formal `H1` needs primality certificates, ECPP or Pratt-style, for one
arrangement per `n`, which is routine at this size.

**Why the tail is open even though it is "obviously" true.**  The digit sum of
`1, …, 3n+1` is always `≡ 1 (mod 3)`.  (This is why the source uses `3n+1`:
blocks of three consecutive integers contribute `0` mod 3.)  So no arrangement is
divisible by 3, and a random arrangement ending in an odd digit other than 5 is
prime with probability about `(10/4)·(3/2)/ln(10^L)` for `L` digits.  For
`L = 795` that is about `1/488`.  At `n = 100` about 40% of shuffles pass the
first-and-last-digit filter, so the model predicts about 1,220 shuffles,
against 1,649 observed.  The number of arrangements grows like `L!` divided by
digit multiplicities, so the expected number of prime arrangements is enormous.
Turning that into a proof is far beyond current methods: primes with a
*prescribed digit multiset* are a much finer set than primes with a missing
digit, and Maynard's theorem for the latter is already deep.

Source: https://oeis.org/A083428
-/

namespace OMA.R_oeis_a083428_R1

open OMA.S_oeis_a083428

/-- **The searched range.** -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ p : ℕ, Nat.Prime p ∧
    Multiset.ofList (Nat.digits 10 p) = digitsMultisetUpTo (3 * n + 1)

/-- **The open tail.** -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ p : ℕ, Nat.Prime p ∧
    Multiset.ofList (Nat.digits 10 p) = digitsMultisetUpTo (3 * n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083428.main := by
  intro h1 h2 n hn
  rcases le_or_gt n 100 with h | h
  · exact h1 n hn h
  · exact h2 n h

end OMA.R_oeis_a083428_R1
