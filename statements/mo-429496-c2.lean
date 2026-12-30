-- corrects: mo-429496
import Mathlib

/-!
# How the minimizer of `∑ |x - x_i|^p` depends on `p`

Source: https://mathoverflow.net/questions/429496 (asker Lior Pollak, 31 August 2022). The
problem text shown on lefttosolve.com for this id (a rewritten version of the MathOverflow
question), word for word:

"Fix real numbers $x_1,\dots,x_n$ and, for $1\le p\le\infty$, let $m(p)$ denote a point
$x\in\mathbb R$ that minimises
$$\sum_{i=1}^n |x-x_i|^p .$$
What can be said analytically about $m(p)$, and in particular how does it vary with $p$?

**Definitions**
- For $p=\infty$ the objective is the max norm $\max_i|x-x_i|$.
- For $1<p<\infty$ the minimiser is unique by strict convexity. For $p=1$ the minimisers are
  the medians of the $x_i$, and there may be more than one when $n$ is even.

**What counts as a solution**: a proved analytic description of $m(p)$ as a function of $p$,
such as a formula, a characterisation, or its regularity and its limits as $p\to1$ and
$p\to\infty$.

**Known**
- $p=1$: $m(p)$ is the median.
- $p=2$: $m(p)$ is the arithmetic mean $\frac1n\sum_i x_i$.
- $p=\infty$: $m(p)=\tfrac12(\min_i x_i+\max_i x_i)$."

The choices made here. The data are `n + 1 ≥ 1` real numbers `xs i`, repetitions allowed;
`cost xs p x = ∑ i, |x - xs i| ^ p`. `main` states:
1. `p = 1`: the minimizers form a closed interval `[a, b]` (the medians); uniqueness holds at
   `p = 1` only when `a = b`, so the MathOverflow asker's "single unique solution" is false there for some data;
2. `p = ∞`: `(min + max) / 2` is the unique minimizer of `max_i |x - xs i|`;
3. for every `1 < p < ∞` there is exactly one minimizer `m p`;
4. `m 2` is the arithmetic mean;
5. `p ↦ m p` is continuous on `(1, ∞)`;
6. `m p → (min + max) / 2` as `p → ∞`;
7. `m p → c` as `p → 1⁺`, where `c` is a median, and when the medians form an interval `[a, b]`
   with `a < b` (an even number of data), `c` is the only point of `(a, b)` with
   `∏_{xs i ≤ a} (c - xs i) = ∏_{xs i ≥ b} (xs i - c)`.
So the minimizer moves continuously from a definite median at `p = 1` to the midrange at
`p = ∞`. Not stated: real analyticity of `m` in `p`.

Earlier work. Upstream review issue 236167 (CydeWeys, 9 December 2026) flagged the parent
`mo-429496`, which states only the case `p = 1`, `n = 2`, data `0, 1`. In a comment on that issue
(9 December 2026, 09:43 UTC) ckpxgfnksd-max gave a complete written answer to points 3 and 5 to 7.
The limit `p → 1⁺` for unweighted data goes back to D. Jackson, "Note on the median of a set of
numbers", Bull. Amer. Math. Soc. 27 (1921), 160–164, who was apparently the first to determine it
(as reported by Stout, arXiv:2306.00269, section 4.1). Al-Salman and Hajja, "Towards a
well-defined median", J. Math. Inequal. 1 (2007), 23–30, prove continuity on `(1, ∞]` with
`∞` included (their Theorem 1, so points 5 and 6, the limit `p → ∞`, are published) and that
the limit as `p → 1⁺` exists and is a median, for every number of points (their Theorem 4);
the product equation for an even number of points is in Tsang and Pereira, J. Convex Anal. 24
(2017), 199–212. No Lean
proof of these statements was found. What is new here is only the Lean proof.
-/

namespace OMA.S_mo_429496_c2

open Filter Topology

/-- `∑ i, |x - xs i| ^ p`. -/
noncomputable def cost {N : ℕ} (xs : Fin N → ℝ) (p x : ℝ) : ℝ := ∑ i, |x - xs i| ^ p

/-- `x` minimizes `cost xs p`. -/
def Minimizes {N : ℕ} (xs : Fin N → ℝ) (p x : ℝ) : Prop := ∀ y, cost xs p x ≤ cost xs p y

theorem main :
    ∀ (n : ℕ) (xs : Fin (n + 1) → ℝ),
      (∃ a b : ℝ, a ≤ b ∧ {x | Minimizes xs 1 x} = Set.Icc a b) ∧
      (∀ y : ℝ, (∀ z : ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i => |y - xs i|) ≤
          Finset.univ.sup' Finset.univ_nonempty fun i => |z - xs i|) ↔
        y = (Finset.univ.inf' Finset.univ_nonempty xs +
          Finset.univ.sup' Finset.univ_nonempty xs) / 2) ∧
      (∀ p : ℝ, 1 < p → ∃! x, Minimizes xs p x) ∧
      ∃ m : ℝ → ℝ, (∀ p, 1 < p → Minimizes xs p (m p)) ∧
        m 2 = (∑ i, xs i) / (n + 1) ∧
        ContinuousOn m (Set.Ioi 1) ∧
        Tendsto m atTop (𝓝 ((Finset.univ.inf' Finset.univ_nonempty xs +
          Finset.univ.sup' Finset.univ_nonempty xs) / 2)) ∧
        ∃ c : ℝ, Tendsto m (𝓝[>] 1) (𝓝 c) ∧ Minimizes xs 1 c ∧
          ∀ a b : ℝ, a < b → {x | Minimizes xs 1 x} = Set.Icc a b →
            c ∈ Set.Ioo a b ∧
            (∏ i ∈ Finset.univ.filter (fun i => xs i ≤ a), (c - xs i)) =
              (∏ i ∈ Finset.univ.filter (fun i => b ≤ xs i), (xs i - c)) ∧
            ∀ c' ∈ Set.Ioo a b,
              (∏ i ∈ Finset.univ.filter (fun i => xs i ≤ a), (c' - xs i)) =
                (∏ i ∈ Finset.univ.filter (fun i => b ≤ xs i), (xs i - c')) → c' = c := by
  sorry

end OMA.S_mo_429496_c2
