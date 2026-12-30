import OMAStatements.S_oeis_a227533

/-!
# A227533: closed prime sets are elementary; the rest needs shifted primes

Write `N = 2n` and let `P` be its set of prime factors.  Call `n` **closed** when
every prime factor of `p - 1`, for every `p ∈ P`, lies in `P` again.

* `H1` — **the closed case.**  This is elementary, a formalisation target and
  not open.  Take `m = ∏_{r ∈ P} r^{x_r}`.  Then
  `φ(m) = ∏ r^{x_r - 1} · ∏_{p ∈ P} (p - 1)`, and closedness makes the second
  product `P`-smooth.  The exponent of `r` in `φ(m)` is
  `x_r - 1 + Σ_{p ∈ P} v_r(p - 1)`.  Setting it equal to `e·v_r(N)` gives
  `x_r = e·v_r(N) + 1 - Σ_p v_r(p - 1)`, which is at least `1` as soon as
  `e ≥ Σ_p v_r(p - 1) / v_r(N)` for every `r`.  So `N^e` is a totient for every
  large `e`.  For example `12^e = φ(2^{2e}·3^{e+1})`.
* `H2` — **the non-closed case.**  This is the open content.  Here some `p ∈ P`
  has `p - 1` divisible by a prime `q ∉ P`, so `p` cannot occur in `m`.  The
  exponent of `p` in `N^e` must instead come from primes `s` with `s - 1`
  `P`-smooth, the *shifted primes*, which `m` uses to the first power.  For
  `N = 14`: `7 - 1 = 6` brings in `3`, so `7` cannot occur in `m`, but
  `197 = 2²·7² + 1` is prime and `φ(394) = 196 = 14²`.  Whether enough such primes
  always exist is a question about primes in sparse multiplicative sets.

**The glue proves the step from existence to the statement.**  Each hypothesis
gives some `e > 1` with `(2n)^e` a totient, so the defining set is nonempty.
`Nat.sInf_mem` then puts `a n` in it, so `a n > 1 > 0`.

**Data** (OEIS terms `a(1..93)`).  The 45 closed `n ≤ 93` all have
`a(n) ≤ 4`, and the recipe's bound `max_r ⌈Σ_p v_r(p-1) / v_r(N)⌉` accounts
for the exceptions.  For `n = 17` (`N = 34`, `17 - 1 = 2⁴`) it forces `e = 4`,
matching `a(17) = 4`; for `n = 39` (`78`, with `13 - 1 = 2²·3`) it gives `3`,
matching `a(39) = 3`.  Every large value is non-closed: `a(43) = a(83) = 15`
(`86` and `166`, with `42 = 2·3·7` and `82 = 2·41` bringing in foreign
primes), `a(79) = 8`, `a(61) = 7`, and `a(31) = a(89) = 5`.  These are exactly
the `n` where the needed shifted primes `s = 2^i·p^j + 1` are scarce.

Source: https://oeis.org/A227533
-/

namespace OMA.R_oeis_a227533_R1

open OMA.S_oeis_a227533

/-- `2n` has a closed prime set: prime factors of `p - 1` stay inside it. -/
private def Closed (n : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 * n → q ∣ p - 1 → q ∣ 2 * n

/-- **The closed case** (elementary). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Closed n → ∃ e : ℕ, 1 < e ∧ IsTotient ((2 * n) ^ e)

/-- **The non-closed case** (open). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Closed n → ∃ e : ℕ, 1 < e ∧ IsTotient ((2 * n) ^ e)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227533.main := by
  intro h1 h2 n hn
  have hex : ∃ e : ℕ, 1 < e ∧ IsTotient ((2 * n) ^ e) := by
    by_cases hc : Closed n
    · exact h1 n hn hc
    · exact h2 n hn hc
  obtain ⟨e, he⟩ := hex
  have hmem := Nat.sInf_mem (s := {e : ℕ | 1 < e ∧ IsTotient ((2 * n) ^ e)}) ⟨e, he⟩
  show 0 < sInf {e : ℕ | 1 < e ∧ IsTotient ((2 * n) ^ e)}
  exact lt_trans Nat.zero_lt_one hmem.1

end OMA.R_oeis_a227533_R1
