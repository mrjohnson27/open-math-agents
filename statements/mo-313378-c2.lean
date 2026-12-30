-- corrects: mo-313378
import Mathlib

/-!
# Sticky-origin random walk on R: exact density-atom Lebesgue decomposition, renewal factorization, ergodic convergence, and closed-form Wiener-Hopf stationary law

Source: https://mathoverflow.net/questions/313378 (Nick Broderick, 2018-10-21).
Credit: @pankajarm

Problem text shown on lefttosolve.com for mo-313378, word for word:

  Describe the distribution of $T_i$, in terms of $f_P,f_N,f_Z$, for the random walk on $\mathbb R$ with a "sticky" origin defined by $T_0=0$ and
  $$T_i=\begin{cases}Z_i,&T_{i-1}=0,\\ \min(T_{i-1}+N_i,\,0),&T_{i-1}<0,\\ \max(T_{i-1}+P_i,\,0),&T_{i-1}>0.\end{cases}$$

  **Definitions**
  - $P_i,N_i,Z_i$ ($i\in\mathbb N$) are mutually independent real random variables. The $P_i$ all have density $f_P$, the $N_i$ density $f_N$ and the $Z_i$ density $f_Z$, all known.
  - In words: a particle starts at the origin. Its step law depends on the sign of its position, and it cannot change sign in one step; if a step would do so, it is put back at $0$ before the next step.

  **What counts as a solution**: an explicit or recursive description of the law of $T_i$ (including the probability of being at $0$), or of its behaviour as $i\to\infty$, with proof.

The parent statement `mo-313378` (`statements/mo-313378.lean` blob `f4162b6854` &
`proofs/mo-313378.lean` blob `dae4252e3e`, both added and merged in batch PR #171863 `@AndrewG179`,
created 2026-12-01, merged 2026-12-02, PR head `f0f82b76b3`, merge commit `e1631fbd2b`, credit
subsequently voided by community review; open batch PR #335075 `@adamwoodland-personal`, 2026-12-22, modifying
`proofs/mo-313378.lean` as a shorter-proof edit; flagged in `content/community_review.json` and
review issue #202727) merely wrote and proved the law of `T_{n+1}` as the pushforward of the input
product measure under the defining step function split by sign, true by definition without deriving
the density-atom integral recursion, renewal decomposition, invariant distribution, or asymptotic
behaviour as `n -> infinity`.

This corrected edition treats MathOverflow 313378 for the sticky-origin random walk
`T_0 = 0`, `T_{n+1} = Z_n` if `T_n = 0`, `min(T_n + N_n, 0)` if `T_n < 0`, `max(T_n + P_n, 0)` if
`T_n > 0` with independent step densities `f_Z, f_N, f_P`:
1. **Exact Density-Atom Lebesgue Decomposition & Renewal Factorization (All `n`, All Densities
   `f_Z, f_N, f_P`)**:
   For every `n : N`, the exact distribution `walkLaw f_Z f_N f_P n` of `T_n` decomposes as
   `walkLaw n = atomMass n * dirac 0 + walkDens n dx`, where the origin mass `atomMass n` and
   Lebesgue density `walkDens n` on `R \ {0}` satisfy the explicit coupled Volterra/Wiener-Hopf
   integral recursion (`p_0 = 1, g_0 = 0`, half-line convolutions against `f_P` and `f_N` plus
   origin-absorption boundary integrals), preserve total mass `atomMass n + int walkDens n = 1`,
   and satisfy the exact discrete renewal factorization
   `atomMass n = sum_{k=1}^n retProb k * atomMass (n - k)` and
   `walkDens n x = sum_{k=0}^{n-1} atomMass (n - 1 - k) * tabooDens k x` (a.e. in `x`, `n >= 1`) in terms of
   the taboo excursion densities `tabooDens k` and first-return probabilities `retProb k`.
2. **General Positive-Recurrent Invariant Distribution & Full `L^1` / Total-Variation Convergence**:
   Whenever return to `0` is certain (`tsum retProb = 1`) with finite mean return time
   `mu_ret = sum_k k * retProb k < infinity`, the renewal measure
   `pi = pi_0 * dirac 0 + (pi_0 * sum_k tabooDens k) dx` (`pi_0 = mu_ret^{-1}`) is an exact
   stationary probability measure (`stickyStep f_Z f_N f_P pi = pi`) with strictly positive origin
   mass `pi_0`. Moreover, under aperiodicity (`retProb 2 > 0` and `retProb 3 > 0`), `atomMass n`
   converges to `pi_0` and `int |walkDens n x - pi_g x| dx -> 0` as `n -> infinity` (full total-
   variation convergence of the law of `T_n` to `pi`).
3. **Explicit Closed-Form Wiener-Hopf Stationary Law & Convergence for Double-Exponential Steps**:
   For every inward-drifting asymmetric double-exponential (Laplace) step family `laplaceP alpha beta`
   (`alpha > beta > 0`, mean `1/alpha - 1/beta < 0`), `laplaceN gamma delta` (`gamma > delta > 0`,
   mean `1/delta - 1/gamma > 0`), and `laplaceZ alpha gamma qP qN` (`qP, qN >= 0`, `qP + qN = 1`),
   the stationary distribution has the exact closed-form density-atom solution:
   - `pi_0 = (1 + qP * (alpha + beta) / (alpha - beta) + qN * (gamma + delta) / (gamma - delta))^{-1}`,
   - `pi_g(x) = pi_0 * qP * (alpha + beta) * exp(-(alpha - beta) x)` for `x > 0`,
   - `pi_g(x) = pi_0 * qN * (gamma + delta) * exp((gamma - delta) x)` for `x < 0`,
   and the `n`-step walk law converges in total variation (`atomMass n -> pi_0` and
   `int |walkDens n - pi_g| -> 0`) to this explicit closed-form distribution as `n -> infinity`.

Not stated here: the case of infinite mean return time (null recurrence or transience), uniqueness of
the stationary law, and any rate of convergence.

Earlier work:
- MathOverflow 313378 (Nick Broderick, 2018-10-21; 0 answers; comments 2018-10-21 and 2018-10-22
  by `user44143` computing the exact density + `1/4` origin atom of `T_2` for standard normal steps
  and noting that `T_2` has `1/4` mass at `0` for any i.i.d. symmetric continuous steps): asks to
  describe the distribution of `T_i` in terms of `f_P, f_N, f_Z` for the random walk on `R` with
  sticky origin.
- Classical renewal and reflected random-walk theory: Erdos-Feller-Pollard (1949) aperiodic
  discrete renewal theorem; Lindley (1952) / Wiener-Hopf factorization for reflected random walks
  and double-exponential stationary densities.
- Upstream parent `mo-313378` (merged batch PR #171863 `@AndrewG179`, created 2026-12-01, merged
  2026-12-02, PR head `f0f82b76b3`, merge commit `e1631fbd2b`, adding both
  `statements/mo-313378.lean` blob `f4162b6854` and `proofs/mo-313378.lean` blob `dae4252e3e`,
  credit subsequently voided by community review) formalized and proved in Lean the one-step pushforward identity of the
  defining transition map; open batch PR #335075 (`@adamwoodland-personal`, 2026-12-22) modifies
  `proofs/mo-313378.lean` (blob `417e401860`, shorter-proof edit for `@AndrewG179`'s parent
  statement, not touching `statements/mo-313378.lean`). Separately, closed unmerged PR #158401
  (`@Genbox`, created 2026-11-30, closed 2026-12-01) and batch PR #175386 (`@Genbox`, created
  2026-12-01, batch merged 2026-12-03 in commit `00a73c6c94`) proposed adding an alternative
  `[1,2]`/`[-3,-2]` statement (`statements/mo-313378.lean`, blob `f78e24fe5c`), which was rejected
  during the #175386 batch merge and never landed on `main`.
- Review issue #202727 (`@tomo3141592653`, 2026-12-06, confirmed by `@jwiedeman` 2026-12-06,
  `@jswiergo` 2026-12-06, and `@CydeWeys` 2026-12-08, closed 2026-12-27; recorded in
  `content/community_review.json`; prose review discussion only, no Lean proof of a corrected
  statement was posted).

The decomposition, the renewal argument and the stationary law follow classical renewal and
reflected random walk theory; this edition claims only the Lean 4 formalization and its proof.
-/

namespace OMA.S_mo_313378_c2

open MeasureTheory

/-- One-step sticky-origin transition map on `R`. -/
noncomputable def step (x z m p : ℝ) : ℝ :=
  if x = 0 then z else if x < 0 then min (x + m) 0 else max (x + p) 0

/-- A nonnegative measurable probability density on `R` with respect to Lebesgue measure. -/
def IsDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ (∫ x, f x) = 1

/-- Borel measure on `R` with Lebesgue density `f`. -/
noncomputable def densMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (f x)

/-- Exact Markov transition operator pushing a law `mu` forward by one sticky-walk step with
independent step densities `fZ, fN, fP`. -/
noncomputable def stickyStep (fZ fN fP : ℝ → ℝ) (μ : Measure ℝ) : Measure ℝ :=
  ((μ.prod (densMeasure fZ)).prod ((densMeasure fN).prod (densMeasure fP))).map
    fun q => step q.1.1 q.1.2 q.2.1 q.2.2

/-- Exact distribution of `T_n` starting from `T_0 = 0`. -/
noncomputable def walkLaw (fZ fN fP : ℝ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => stickyStep fZ fN fP (walkLaw fZ fN fP n)

/-- Coupled origin-mass and Lebesgue-density recursion `(atomMass n, walkDens n)`. -/
noncomputable def walkPair (fZ fN fP : ℝ → ℝ) : ℕ → ℝ × (ℝ → ℝ)
  | 0 => (1, fun _ => 0)
  | n + 1 =>
    let prev := walkPair fZ fN fP n
    let pPrev := prev.1
    let gPrev := prev.2
    let pNext : ℝ :=
      (∫ y in Set.Ioi (0 : ℝ), gPrev y * ∫ u in Set.Iic (-y), fP u) +
      (∫ y in Set.Iio (0 : ℝ), gPrev y * ∫ u in Set.Ici (-y), fN u)
    let gNext : ℝ → ℝ := fun x =>
      if 0 < x then pPrev * fZ x + ∫ y in Set.Ioi (0 : ℝ), gPrev y * fP (x - y)
      else if x < 0 then pPrev * fZ x + ∫ y in Set.Iio (0 : ℝ), gPrev y * fN (x - y)
      else 0
    (pNext, gNext)

/-- Origin atom probability `p_n = P(T_n = 0)`. -/
noncomputable def atomMass (fZ fN fP : ℝ → ℝ) (n : ℕ) : ℝ :=
  (walkPair fZ fN fP n).1

/-- Lebesgue density `g_n` of `T_n` on `R \ {0}`. -/
noncomputable def walkDens (fZ fN fP : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (walkPair fZ fN fP n).2

/-- Taboo excursion density `h_k` of `T_{k+1}` without returning to `0` at steps `1, ..., k + 1`. -/
noncomputable def tabooDens (fZ fN fP : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => if x = 0 then 0 else fZ x
  | k + 1 => fun x =>
    if 0 < x then ∫ y in Set.Ioi (0 : ℝ), tabooDens fZ fN fP k y * fP (x - y)
    else if x < 0 then ∫ y in Set.Iio (0 : ℝ), tabooDens fZ fN fP k y * fN (x - y)
    else 0

/-- First-return probability `f_k = P(tau = k)` to the sticky origin `0`. -/
noncomputable def retProb (fZ fN fP : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    (∫ y in Set.Ioi (0 : ℝ), tabooDens fZ fN fP k y * ∫ u in Set.Iic (-y), fP u) +
    (∫ y in Set.Iio (0 : ℝ), tabooDens fZ fN fP k y * ∫ u in Set.Ici (-y), fN u)

/-- Asymmetric double-exponential (Laplace) positive-region step density (`alpha > beta > 0` gives
negative drift `1/alpha - 1/beta < 0`). -/
noncomputable def laplaceP (α β u : ℝ) : ℝ :=
  (α * β / (α + β)) * (if 0 ≤ u then Real.exp (-α * u) else Real.exp (β * u))

/-- Asymmetric double-exponential (Laplace) negative-region step density (`gamma > delta > 0` gives
positive drift `1/delta - 1/gamma > 0`). -/
noncomputable def laplaceN (γ δ u : ℝ) : ℝ :=
  (γ * δ / (γ + δ)) * (if u ≤ 0 then Real.exp (γ * u) else Real.exp (-δ * u))

/-- Two-sided exponential launch density from the origin. -/
noncomputable def laplaceZ (α γ qP qN u : ℝ) : ℝ :=
  if 0 < u then qP * α * Real.exp (-α * u)
  else if u < 0 then qN * γ * Real.exp (γ * u)
  else 0

/-- Renewal decomposition, stationary law and convergence under a finite mean return time, and the
closed-form Wiener-Hopf stationary law for double-exponential steps, for MathOverflow 313378. -/
theorem main :
    (∀ fZ fN fP : ℝ → ℝ, IsDensity fZ → IsDensity fN → IsDensity fP →
      (∀ n : ℕ,
        0 ≤ atomMass fZ fN fP n ∧
        (∀ x, 0 ≤ walkDens fZ fN fP n x) ∧
        Integrable (walkDens fZ fN fP n) volume ∧
        atomMass fZ fN fP n + (∫ x, walkDens fZ fN fP n x) = 1 ∧
        walkLaw fZ fN fP n =
          ENNReal.ofReal (atomMass fZ fN fP n) • Measure.dirac 0 +
            densMeasure (walkDens fZ fN fP n)) ∧
      (∀ n : ℕ, 1 ≤ n →
        atomMass fZ fN fP n =
          ∑ k ∈ Finset.Icc 1 n, retProb fZ fN fP k * atomMass fZ fN fP (n - k) ∧
        ∀ᵐ x ∂volume, walkDens fZ fN fP n x =
          ∑ k ∈ Finset.range n,
            atomMass fZ fN fP (n - 1 - k) * tabooDens fZ fN fP k x)) ∧
    (∀ fZ fN fP : ℝ → ℝ, IsDensity fZ → IsDensity fN → IsDensity fP →
      (∑' k : ℕ, retProb fZ fN fP k) = 1 →
      Summable (fun k : ℕ => (k : ℝ) * retProb fZ fN fP k) →
      let μRet : ℝ := ∑' k : ℕ, (k : ℝ) * retProb fZ fN fP k
      let π₀ : ℝ := μRet⁻¹
      let πg : ℝ → ℝ := fun x => π₀ * ∑' k : ℕ, tabooDens fZ fN fP k x
      let π : Measure ℝ := ENNReal.ofReal π₀ • Measure.dirac 0 + densMeasure πg
      0 < π₀ ∧ IsProbabilityMeasure π ∧ stickyStep fZ fN fP π = π ∧
      (0 < retProb fZ fN fP 2 → 0 < retProb fZ fN fP 3 →
        Filter.Tendsto (atomMass fZ fN fP) Filter.atTop (nhds π₀) ∧
        Filter.Tendsto (fun n => ∫ x, |walkDens fZ fN fP n x - πg x|) Filter.atTop (nhds 0))) ∧
    (∀ α β γ δ qP qN : ℝ,
      0 < β → β < α → 0 < δ → δ < γ → 0 ≤ qP → 0 ≤ qN → qP + qN = 1 →
      let fZ := laplaceZ α γ qP qN
      let fN := laplaceN γ δ
      let fP := laplaceP α β
      let π₀ : ℝ := (1 + qP * (α + β) / (α - β) + qN * (γ + δ) / (γ - δ))⁻¹
      let πg : ℝ → ℝ := fun x =>
        if 0 < x then π₀ * qP * (α + β) * Real.exp (-(α - β) * x)
        else if x < 0 then π₀ * qN * (γ + δ) * Real.exp ((γ - δ) * x)
        else 0
      let π : Measure ℝ := ENNReal.ofReal π₀ • Measure.dirac 0 + densMeasure πg
      IsDensity fZ ∧ IsDensity fN ∧ IsDensity fP ∧
      IsProbabilityMeasure π ∧ stickyStep fZ fN fP π = π ∧
      Filter.Tendsto (atomMass fZ fN fP) Filter.atTop (nhds π₀) ∧
      Filter.Tendsto (fun n => ∫ x, |walkDens fZ fN fP n x - πg x|) Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_313378_c2
