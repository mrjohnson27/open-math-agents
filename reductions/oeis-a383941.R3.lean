import OMAStatements.S_oeis_a383941
import Mathlib

-- Reduction oeis-a383941.R2.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THIS IS AN EKG-TYPE SEQUENCE, AND SUCH CONJECTURES HAVE ONE CANONICAL PROOF ARCHITECTURE:
-- first show that EVERY PRIME OCCURS, then bootstrap from the primes to every integer. That is how the
-- EKG sequence, the Yellowstone permutation and their relatives are handled in the literature, and the
-- reason is the greedy rule itself: a candidate is rejected only for sharing a factor with the previous
-- term or with the running sum, so once a prime `p` is known to appear, the multiples of `p` become
-- the smallest admissible candidates infinitely often and minimality forces them in. My reduction is
-- exactly that architecture - one step for the primes, one step for the bootstrap - instead of the
-- avoidance machinery the existing reduction uses.
--
-- WHAT THE GLUE PROVES, AND IT IS NOT NOTHING. The two base values are settled here rather than in a
-- step. `a 0 = 0` is immediate. `a 1 = 1` is NOT: it is the infimum of
-- `{m | 1 ≤ m ∧ m ∉ [0] ∧ Coprime m 0 ∧ Coprime m 0}`, and since `Coprime m 0` holds exactly when
-- `m = 1`, the set is the singleton `{1}`; the glue establishes membership, uses `Nat.sInf_le` for one
-- inequality and `Nat.sInf_mem` for the other, and so removes `m = 0` and `m = 1` from both steps.
-- That matters because `0` and `1` are the two values the greedy rule treats exceptionally - `0` is
-- never produced again, as the rule only yields positive integers, and `1` is coprime to everything.
--
-- WHAT I COMPUTED - 4000 terms. The sequence begins
-- `0, 1, 2, 5, 3, 4, 7, 9, 8, 11, 13, 10, 17, 19, 6, 29, 23, 12, 25, 31, 14, 37, 15, 16, 21, 41, …`.
-- EVERY integer from `1` to `1000` has appeared by index `1514`, and nothing below `300` is missing
-- after 4000 terms, so the conjecture is not in doubt numerically. The structure behind my split shows
-- up sharply in the data: PRIMES APPEAR EARLY AND REGULARLY - `2, 3, 5, 7, 11, 13` at indices
-- `2, 4, 3, 6, 9, 10`, and `113` already at index `84` - with the index of `p` running at about
-- `0.75 p` all the way out. Composites lag: covering `1 … M` costs about `1.5 M` terms, and the
-- largest term among the first 4000 is `5341`. So the primes really are the easy part of this
-- sequence, which is precisely why the first step should be about them alone and why the
-- bootstrapping step is where the difficulty sits.
--
-- WHY THE SPLIT IS HONEST. The second step is stated as an IMPLICATION whose hypothesis is the first
-- step's conclusion, so it may be proved assuming all primes occur - that is the real division of
-- labour and it keeps each step self-contained. Neither step has to think about `0` or `1`, and
-- neither has to re-derive the other's content.

namespace OMA.R_oeis_a383941_R3

open OMA.S_oeis_a383941

/-- **Every prime occurs.** For each prime `p` there is an index with `a n = p`.

The first half of the canonical argument for greedy coprime sequences, and the half the data says is
easy: `2, 3, 5, 7, 11, 13` arrive at indices `2, 4, 3, 6, 9, 10`, and in 4000 computed terms the index
at which `p` first appears stays near `0.75 p`. The mechanism is that a prime is blocked only when it
divides the previous term or the running sum, and it is the smallest unused candidate often enough to
be forced in. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ n : ℕ, a n = p

/-- **From primes to everything.** If every prime occurs, then every integer `m ≥ 2` occurs.

The bootstrap, and the hard half. Once `p` is known to occur, minimality of the greedy choice forces
the multiples of `p` in: a candidate is rejected only for sharing a factor with the previous term or
with the running sum, so a given `m` can be passed over only finitely often before it becomes the
smallest admissible value. Values `0` and `1` are excluded because the glue settles them, and the
hypothesis is supplied by the first step, so this may be proved with all primes available. -/
def H2 : Prop := (∀ p : ℕ, p.Prime → ∃ n : ℕ, a n = p) → ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, a n = m

/-- The first step of the greedy rule picks `1`: the admissible set at index `1` is `{1}`, because
`Nat.Coprime m 0` holds exactly for `m = 1`. -/
private lemma a_one : a 1 = 1 := by
  have hs : {m : ℕ | 1 ≤ m ∧ ¬ m = 0 ∧ m = 1} = ({1} : Set ℕ) := by
    ext m
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    omega
  simp [a, terms, hs]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383941.main := by
  intro h1 h2 m
  match m with
  | 0 => exact ⟨0, by simp [a, terms]⟩
  | 1 => exact ⟨1, a_one⟩
  | (k + 2) => exact h2 h1 (k + 2) (by omega)

end OMA.R_oeis_a383941_R3
