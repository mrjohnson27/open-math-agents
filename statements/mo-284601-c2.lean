-- corrects: mo-284601
import Mathlib

/-!
# When is a Gaussian vector times a random scalar Gaussian and uncorrelated with it?

Source: https://mathoverflow.net/questions/284601 (asked by Ravid Ziv on 2017-10-28).
Credit: @pankajarm

## The problem text on Left to Solve, word for word

> Let $X\sim\mathcal N(0,H)$ be a multivariate Gaussian vector and let $\eta=YX$, where $Y$ is another random variable. Find conditions on $Y$ under which $\eta$ is Gaussian and at the same time uncorrelated with $X$.
>
> **Definitions**
> - $\mathcal N(0,H)$: the centred Gaussian law with covariance matrix $H$.
> - $\eta$ is uncorrelated with $X$ if $\operatorname{Cov}(\eta,X)=0$, i.e. every covariance $\operatorname{Cov}(\eta_i,X_j)$ is zero.
> - The source calls $Y$ "some other random variable" and assumes nothing else about it; in particular it does not say whether $Y$ may depend on $X$.
>
> **What counts as a solution**: an explicit condition on $Y$ (on its law and its dependence on $X$), with a proof that it gives both properties; ideally a condition that is also necessary.

## What is stated

`X` has law `N(0, H)` on `EuclideanSpace ℝ (Fin d)` (Mathlib's `multivariateGaussian 0 H`, with `H`
positive semidefinite), `Y` is a real random variable and `η = Y • X`. "`η` is Gaussian" means that
the law of `η` is a Gaussian measure (`IsGaussian`: every linear form of `η` has a real Gaussian
law, degenerate ones included). "`η` is uncorrelated with `X`" means `Cov(η i, X j) = 0` for all
`i, j`, as in the text above. A fair coin on `{c, -c}` is the law `(1/2) δ_c + (1/2) δ_(-c)`.

(a) `Y` independent of `X`, and `H ≠ 0`. Then `η` is Gaussian and uncorrelated with `X` if and only
    if `Y` is a fair coin on `{c, -c}` for some `c ≥ 0`. (If `H = 0`, then `X = 0` and every `Y` works.)

(b) `|Y| = c` almost surely for some `c > 0`, and `Y` may depend on `X` in any way. Let `p` be a
    version of the conditional probability `P(Y = c | X = x)`, that is, a measurable `p` with values
    in `[0, 1]` and `P(X ∈ A, Y = c) = ∫_A p d N(0, H)` for every measurable `A`. Then
    - `η` is Gaussian if and only if `p(-x) = p(x)` for `N(0, H)`-almost every `x`;
    - when `η` is Gaussian, its law is the law of `c X`, so no other mean or covariance can occur;
    - `η` is uncorrelated with `X` if and only if `E[(2 p(X) - 1) X i X j] = 0` for all `i, j`.
    The fair coin independent of `X` is the case `p = 1/2`. A coin that depends on `X` need not be
    fair: for `d = 1`, `H = σ²` and `a ≈ 1.53817 σ` (so that `E[X²; |X| < a] = σ²/2`), the choice
    `Y = c` when `|X| ≥ a` and `Y = -c` otherwise makes `η` Gaussian and uncorrelated with `X`, with
    `P(Y = c) ≈ 0.124`.

(c) `|Y|` need not be constant. On `ℝ × ℝ` with two independent standard normal coordinates
    `(x, z)`, put `X = x` and `Y = z / x` (Lean's `z / 0 = 0`). Then `Y X = z` almost surely, so `η`
    is standard normal and uncorrelated with `X`, while `Y` has no atoms (its law is the Cauchy law).
    This is the case `d = 1`, `H = 1` of the setting above.

## What is not stated

A condition that is both necessary and sufficient for a `Y` of any kind, neither independent of
`X` nor of constant absolute value. This edition does not give one, and that case stays open. By
(c), such a condition cannot be a condition on the law of `Y` alone.

## Earlier work

- Answers on the question page: Carlo Beenakker (answer 284607, 2017-10-28) gives `Y = Z / X`
  with `Z` a centred Gaussian independent of `X`, which is (c). Aleksandr Samarin (answer 285191,
  2017-11-03) treats independent `Y` and standard normal `X`: the conditions are `E Y = 0` and
  `E exp(-(t Y)² / 2) = exp(-t² / 2)`, and a fair coin on `{1, -1}` works.
- The parent `statements/mo-284601.lean` on upstream main states the scalar case `X ~ N(0, 1)` with
  `Y` independent of `X`; its proof `proofs/mo-284601.lean` there is by CydeWeys. Part (a) is the
  multivariate form of that result.
- max-otc's open pull request 140113 states Samarin's criterion, again for independent `Y` and
  scalar `X`.
- zxcipo753's review issue 177207 (2026-12-02) pointed out that the parent adds independence and
  gave the example `Y = Z / X`; the parent is flagged in `content/community_review.json`.
- The unfair dependent coin of (b) is a known example: Wikipedia, "Misconceptions about the normal
  distribution" (threshold about 1.54, citing Melnick and Tenenbein, The American Statistician 36
  (1982), 372-373). Cameron-Lyons gave it for this question in a comment on issue 177207
  (2026-12-19), with `Y = 1` if `|X| ≤ c`, `-1` otherwise, `c ≈ 1.53817`.
- In the same issue Alienchisel (2026-12-12) reports Lean checks of the example `Y = Z / X`, without
  the code.
- We found the criterion of (b), that `η` is Gaussian iff `p` is even, in none of these places.
-/

namespace OMA.S_mo_284601_c2

open MeasureTheory ProbabilityTheory

/-- The fair coin on `{c, -c}`: `(1/2) δ_c + (1/2) δ_(-c)`. -/
noncomputable def fairCoin (c : ℝ) : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac c + (1 / 2 : ENNReal) • Measure.dirac (-c)

/-- The probability space of (c): two independent standard normal coordinates `(x, z)`. -/
noncomputable def pairP : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The multiplier of (c): `Y = z / x`, with Lean's `z / 0 = 0`. -/
noncomputable def cauchyY (ω : ℝ × ℝ) : ℝ := ω.2 / ω.1

theorem main :
    -- (a) a multiplier independent of `X`
    (∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℝ), H.PosSemidef → H ≠ 0 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ),
        HasLaw X (multivariateGaussian 0 H) P → AEMeasurable Y P → IndepFun X Y P →
        ((IsGaussian (P.map (fun ω => Y ω • X ω)) ∧
            ∀ i j, covariance (fun ω => (Y ω • X ω) i) (fun ω => X ω j) P = 0) ↔
          ∃ c : ℝ, 0 ≤ c ∧ P.map Y = fairCoin c)) ∧
    -- (b) a multiplier with `|Y| = c`, depending on `X` in any way
    (∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℝ), H.PosSemidef →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (c : ℝ)
        (p : EuclideanSpace ℝ (Fin d) → ℝ),
        HasLaw X (multivariateGaussian 0 H) P → AEMeasurable Y P → 0 < c →
        (∀ᵐ ω ∂P, |Y ω| = c) → Measurable p → (∀ x, 0 ≤ p x ∧ p x ≤ 1) →
        (∀ A, MeasurableSet A →
          P.real (X ⁻¹' A ∩ {ω | Y ω = c}) = ∫ x in A, p x ∂(multivariateGaussian 0 H)) →
        ((IsGaussian (P.map (fun ω => Y ω • X ω)) ↔
            p =ᵐ[multivariateGaussian 0 H] fun x => p (-x)) ∧
          (IsGaussian (P.map (fun ω => Y ω • X ω)) →
            P.map (fun ω => Y ω • X ω) = P.map (fun ω => c • X ω)) ∧
          ((∀ i j, covariance (fun ω => (Y ω • X ω) i) (fun ω => X ω j) P = 0) ↔
            ∀ i j, ∫ x, (2 * p x - 1) * (x i * x j) ∂(multivariateGaussian 0 H) = 0))) ∧
    -- (c) `|Y|` need not be constant, as `Y = z / x` shows
    (HasLaw (fun ω : ℝ × ℝ => ω.1) (gaussianReal 0 1) pairP ∧
      HasLaw (fun ω => cauchyY ω * ω.1) (gaussianReal 0 1) pairP ∧
      covariance (fun ω => cauchyY ω * ω.1) (fun ω => ω.1) pairP = 0 ∧
      ∀ y : ℝ, pairP (cauchyY ⁻¹' {y}) = 0) := by
  sorry

end OMA.S_mo_284601_c2
