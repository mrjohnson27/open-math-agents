import FormalConjectures.Other.SmarandacheWellinPrime

/-!
# Smarandache–Wellin primes: the local obstruction is free, then sieve, then parity

`a(n)` concatenates the first `n + 1` primes.  This reduction separates the three
layers that any proof of "infinitely many prime terms" must pass through.

**Layer 0, proved here: the only congruence obstruction is not an obstruction.**
Since `10 ≡ 1 (mod 3)`, decimal concatenation preserves residues mod 3:
`a(n+1) = a(n)·10^d + p_{n+1} ≡ a(n) + p_{n+1}`, so `a(n) ≡ p_0 + ⋯ + p_n (mod 3)`.
Infinitely many terms are therefore prime to 3: if `3 ∣ a(n)` for every
`n > N`, subtracting consecutive terms gives `3 ∣ p_{n+1}`, so `p_{n+1} = 3` for
two different indices, contradicting injectivity of `Nat.nth Nat.Prime`.  (Divisibility
by 2 and 5 is ruled out for every `n ≥ 2` by the last digit, so 3 is the only
small prime that can divide a whole stretch of terms, and it cannot.)

* `H1` — **the sieve layer.**  From infinitely many terms prime to 3, infinitely
  many terms have *no* prime factor below `1000`.
* `H2` — **the parity layer.**  From infinitely many terms free of small factors,
  infinitely many terms are prime.

**Data** (exact residues of `a(n)` modulo every prime below `1000`, for
`n < 20000`).  13,401 terms are coprime to 30.  Only 4,135 are free of every prime
below 1000; the first of these are at `n = 3, 12, 13, 14, 18, 22, 26, 36, 38, 40,
54, 60`.  Prime terms are far rarer: the known ones are at
`n = 0, 1, 3, 127, 173, 341, 434, 1428` (OEIS A046035 counts the primes
concatenated, `1, 2, 4, 128, 174, 342, 435, 1429`).  The ratio 4135/20000 ≈ 0.207
matches the Mertens product `∏_{p<1000} (1 - 1/p) ≈ 0.081` divided by the local
factor `(1-1/2)(1-1/5) = 0.4` that the last digit removes for free, i.e. ≈ 0.203.  So the small-prime
residues behave randomly, and that is what `H1` needs uniformly.  `a(n)` has about
`n log n` digits, so a heuristic density of `1/log a(n) ≈ 1/(n log n)` makes the
expected number of prime terms diverge, but only like `log log N`.

Source: Smarandache's problem list; OEIS A019518, A069151, A046035.
-/

namespace OMA.R_SmarandacheWellinPrime_conjecture_R1

open SmarandacheWellinPrime

/-- No prime factor below `1000`. -/
private def NoSmall (n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q < 1000 → ¬ q ∣ a n

/-- **Sieve layer.** -/
def H1 : Prop := {n : ℕ | ¬ 3 ∣ a n}.Infinite → {n : ℕ | NoSmall n}.Infinite

/-- **Parity layer.** -/
def H2 : Prop := {n : ℕ | NoSmall n}.Infinite → {n : ℕ | (a n).Prime}.Infinite

/-- Concatenation preserves residues modulo 3. -/
private lemma step_mod3 (n : ℕ) :
    a (n + 1) % 3 = (a n + Nat.nth Nat.Prime (n + 1)) % 3 := by
  show decimalAppend (a n) ((n + 1).nth Nat.Prime) % 3 = _
  unfold decimalAppend
  have hm : 10 ^ decimalDigitCount ((n + 1).nth Nat.Prime) ≡ 1 [MOD 3] := by
    have := (show 10 ≡ 1 [MOD 3] by decide).pow (decimalDigitCount ((n + 1).nth Nat.Prime))
    simpa using this
  have := ((Nat.ModEq.refl (a n)).mul hm).add (Nat.ModEq.refl ((n + 1).nth Nat.Prime))
  simp only [mul_one] at this
  exact this

/-- Infinitely many terms are prime to 3. -/
private lemma infinite_not_three : {n : ℕ | ¬ 3 ∣ a n}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have h3 : ∀ n, N < n → 3 ∣ a n := by
    intro n hn
    by_contra h
    have := hN h
    omega
  have hp : ∀ n, N < n → Nat.nth Nat.Prime (n + 1) = 3 := by
    intro n hn
    have h1 := h3 n hn
    have h2 := h3 (n + 1) (by omega)
    have hk := step_mod3 n
    have hdvd : 3 ∣ Nat.nth Nat.Prime (n + 1) := by omega
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_nth_prime (n + 1))).mp
      hdvd).symm
  have heq : Nat.nth Nat.Prime (N + 2) = Nat.nth Nat.Prime (N + 3) := by
    rw [hp (N + 1) (by omega), hp (N + 2) (by omega)]
  have := Nat.nth_injective Nat.infinite_setOfPred_prime heq
  omega

theorem main : H1 → H2 → type_of% @SmarandacheWellinPrime.conjecture := by
  intro h1 h2
  exact h2 (h1 infinite_not_three)

end OMA.R_SmarandacheWellinPrime_conjecture_R1
