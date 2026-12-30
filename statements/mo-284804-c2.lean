-- corrects: mo-284804
import Mathlib

/-!
# First hit of an interval by a progression modulo `2^w`

Source: https://mathoverflow.net/questions/284804 (asker Stonecipher). The problem text says:

"Let $n=2^w$, let $0\le c_1\le c_2\le n-1$, let $0<\delta<n$ be coprime to $n$, and let $x$ be given. Find the minimal $k$ such that
$$(x+k\delta)\bmod n\in[c_1,c_2],$$
in the case where $\delta>d$, the length of the interval $[c_1,c_2]$.

Is there a compact expression for this $k$ in terms of $x$, $\delta$ and $d$? If not, how can it be computed?

**Definitions**
- $w$ is the word length. $k$ ranges over the non-negative integers.
- Since $\gcd(\delta,n)=1$, $\delta$ generates the cyclic group $\mathbb Z/n$, so such a $k$ always exists.

**What counts as a solution**: a closed formula, or an efficient algorithm (much faster than trying $k=0,1,2,\dots$), with proof of correctness."

What is stated here. An explicit algorithm, `first`, and the theorem that it returns the least
`k ≥ 0` with `(x + k δ) mod n ∈ [c₁, c₂]` (here `l = c₁`, `u = c₂`, `n = 2^w`), for every integer
start `x` and every `δ` coprime to `n`. The condition `δ > d` of the question is not needed and
not assumed, so the asker's case is included. The algorithm takes the inverse `a` of `δ` modulo
`n` (`Nat.gcdA`, from the extended Euclidean algorithm) and reduces the question to the least
residue of `b + a i` modulo `n` over `0 ≤ i ≤ d`; `leastRem` computes that minimum by a
Euclid-type recursion that halves the modulus at each step, so it makes at most `w` recursive
calls, each a constant number of integer operations (the recursion is structural in `w`). The
answer is `k < n`. Not stated: any claim that no closed formula exists, or a bit-complexity
bound.

Earlier work. The parent statement `mo-284804` (Genbox, upstream pull requests 93359 and 93498)
states only that some `k < n` reaches a single residue; upstream review issue 160041 (jswiergo,
30 November 2026, confirmed by mrmario2202 and ivanstambuk) flags that the question asks for the
least `k` hitting an interval. In that review ivanstambuk gives the inverse formula for a single
residue, which is the case `c₁ = c₂` here. The only answer on the question page (Max Alekseyev,
answer 284968, 1 November 2017) writes the problem as an integer linear program and suggests an
ILP solver or a closest-vector computation; it gives no algorithm with a proof. Euclid-type
recursions for the minimum of a linear function modulo `m` over an index range are folklore.
What is new here is only the Lean proof.
-/

namespace OMA.S_mo_284804_c2

/-- The least residue of `b + a i` modulo `n` over `0 ≤ i ≤ d`, with recursion fuel `w`. -/
def leastRem : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ
  | 0, n, _, b, _ => b % n
  | w + 1, n, a, b, d =>
    let r := a % n
    let s := if 2 * r > n then n - r else r
    let t := if 2 * r > n then (b + r * d) % n else b % n
    let q := (t + s * d) / n
    if s = 0 ∨ q = 0 then t
    else min t (leastRem w s (-n) (t - n) (q - 1))

/-- The algorithm: the least `k ≥ 0` with `(x + k δ) mod 2^w ∈ [l, u]`. -/
def first (w δ : ℕ) (x l u : ℤ) : ℤ :=
  leastRem w ((2 ^ w : ℕ) : ℤ) (Nat.gcdA δ (2 ^ w)) ((l - x) * Nat.gcdA δ (2 ^ w)) (u - l)

/-- `k ≥ 0` and `(x + k δ) mod n` lies in `[l, u]`. -/
def Hits (n δ x l u k : ℤ) : Prop :=
  0 ≤ k ∧ l ≤ (x + k * δ) % n ∧ (x + k * δ) % n ≤ u

theorem main : ∀ (w δ : ℕ) (x l u : ℤ), 0 ≤ l → l ≤ u → u < (2 : ℤ) ^ w →
    Nat.Coprime δ (2 ^ w) →
    Hits ((2 : ℤ) ^ w) δ x l u (first w δ x l u) ∧ first w δ x l u < (2 : ℤ) ^ w ∧
      ∀ j, Hits ((2 : ℤ) ^ w) δ x l u j → first w δ x l u ≤ j := by
  sorry

end OMA.S_mo_284804_c2
