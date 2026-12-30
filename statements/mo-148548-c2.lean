-- corrects: mo-148548
import Mathlib

/-!
# Shifted Hadamard Convolution Operator on Holomorphic Disk Functions and Scaling Dichotomy

Source: https://mathoverflow.net/questions/148548 (asked 2013-11-11 by Andres).
Credit: @pankajarm

Problem text shown on lefttosolve.com for mo-148548, word for word:

  Let $f(z)=\lambda(a_1z+a_2z^2+\cdots)$ be holomorphic on $\{|z|<1\}$ with $\lambda>0$. For each $d\ge1$, define an operation $\star_d$ such that
  $$f(z)\star_d\overline{f(\bar z)}=\lambda^d\sum_{k=d+1}^\infty a_k\,\overline{a_{k-d}}\,z^k .$$
  Has such an operation appeared in the literature?

## Earlier work

- **MathOverflow thread (MO 148548)**: Asked 2013-11-11 by Andres, asking for a binary
  operation `star_d` (`d >= 1`) on holomorphic functions `f(z) = lambda * (a_1 z + a_2 z^2 + ...)`
  in the open unit disk `{|z| < 1}` (`lambda > 0`) such that `f(z) star_d conj(f(conj z))`
  equals `lambda^d * sum_{k=d+1}^infty a_k * conj(a_{k-d}) * z^k`, with one answer (#148601,
  2013-11-11) by Igor Khavkine giving the Hadamard-product double Cauchy integral formula
  `-(1 / (4 pi^2)) * oint oint f(u) * g(v) / (u * v - z) du dv`, applying it to
  `g(v) = v^d * conj(f(conj v))` for `d > 0`, and remarking that the `lambda^d` prefactor must
  be handled separately when `lambda != 1`.
- **Classical complex analysis background**: J. Hadamard (1899), Theoreme sur les series
  entieres, Acta Math. 22, 55-63 (Hadamard multiplication theorem and contour-integral
  convolution); E. C. Titchmarsh, The Theory of Functions (Oxford, 1939); L. Bieberbach,
  Analytische Fortsetzung (Springer, 1955).
- **Parent formalization `mo-148548` and prior PRs**: Parent `statements/mo-148548.lean` (PR
  #134749 by @marcusbuffett, created 2026-11-30, merged 2026-12-02, head `fc88d7b9a3`, merge
  `7c49eb1917`, blob `b125d2de3749`) and parent proof `proofs/mo-148548.lean` (PR #202829 by
  @DanielZagaynov, created 2026-12-06, merged 2026-12-06, head `1e2e5772c2`, merge `a387f08239`,
  blob `c21f447f6eb0`) defined no binary operator on holomorphic functions and instead invented
  a unary coefficient sequence `lagged d scale a` proving only convergence radius `>= 1` and
  analyticity on `Metric.eball 0 1`. Unmerged parent proof PRs: open #134770 (@marcusbuffett,
  2026-11-30) and #186581 (@xor2k, 2026-12-03); closed #183682 (@mjkang-estrella), #184911
  (@Oceanswave), #185575 (@tnr00071), and #201100 (@kent234535); and the file for this problem
  in batch PR #198193 (@rongou, merged 2026-12-13), which was rejected as already proved, so the
  batch was merged without it.
- **Community review**: Issue #200979 (opened 2026-12-05 by @CydeWeys, confirmed by @mradon1337 on
  2026-12-06 and @jswiergo on 2026-12-07, closed 2026-12-26; recorded in
  `content/community_review.json`) flagged `mo-148548` as mis-stated because it dropped the
  binary convolution operator `star_d` and Cauchy-integral Hadamard product entirely. The whole
  flag (reporter CydeWeys, confirmed by jswiergo and mradon1337, dated 2026-12-26), word for word:

  Community review (issue 200979): - Live MO question (https://mathoverflow.net/questions/148548) asks: 'For each d = 1, I am trying to define an operation, star_d, so that f(z) star_d conj(f(conj(z))) has the form lambda^d sum_{k=d+1}^infty a_k conj(a_{k-d}) z^k. Has anybody come across this before?' (Answer 148601 discusses the Hadamard integral). - `statements/mo-148548.lean` defines no binary operator on holomorphic functions and instead invents a unary sequence `lagged d scale a` proving only `1 = radius` and `AnalyticOnNhd` on `Metric.eball 0 1`. Statement: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-148548.lean Proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-148548.lean

- **DeepMind's PaperLib** (google-deepmind/formal-papers, commit `73c76b4ba558`):
  `PaperLib/Analysis/Prestarlike/Basic.lean` has the Hadamard product `Complex.hadamardProd`
  with `hasSum_hadamardProd` and `differentiableOn_hadamardProd`, which is the case `d = 0` of
  item 2 (the shift by `z^d` in item 1 reduces `d > 0` to it), and
  `PaperLib/Analysis/Prestarlike/HadamardFunctional.lean` has `hadamardEval_eq_integral`
  (private there), a circle-integral form of it. This edition does not import them. No Lean 4
  formalization of the shifted operator `star_d`, of its `lambda` dichotomy (items 3 and 5) or
  of the normalised operator of item 4 was found. This corrected edition claims only the Lean 4
  formalization and proofs.

## Answer to the literature question

Yes, up to the power of `lambda`: `star_d` is Hadamard's product (Hadamard 1899) of `f` with
`z^d * g`, here `g = conj(f(conj z))`, as Igor Khavkine's answer says (item 1, last identity).
For `d != 2` the power `lambda^d` cannot come from any operation unless `f` is normalised
(item 5), and with `a_1 = 1` it comes from the factor `f'(0)^(d-2)` (item 4).

## What this corrected edition formalizes

Define the explicit binary shifted Hadamard convolution operator `hadamardStarOp d f g` on
functions on the open unit disk `Metric.ball (0 : ℂ) 1` via the single Cauchy circle integral
`hadamardStarOp d f g z := (2 * pi * I)^(-1) * circleIntegral (fun w => f w * (z / w)^d * g (z / w) / w) 0 ((1 + ‖z‖) / 2)`,
together with Schwarz reflection `schwarzConj f z := star (f (star z))` and the derivative-normalized
non-bilinear variant `scaledStarOp d f g z := (deriv f 0)^((d : ℤ) - 2) * hadamardStarOp d f g z`:

1. **Contour-integral representations, radius independence, and reduction to Hadamard product**:
   For any `d : ℕ`, any `f, g` holomorphic on `Metric.ball (0 : ℂ) 1`, and any `z ∈ Metric.ball 0 1`:
   - (Radius independence) the single circle integral equals `hadamardStarOp d f g z` for every
     radius `r` with `‖z‖ < r < 1`;
   - (Igor Khavkine's double Cauchy integral from Answer #148601) for every `r₁, r₂ ∈ (0, 1)` with
     `‖z‖ < r₁ * r₂`,
     `-(4 * pi^2)^(-1) * circleIntegral (fun u => circleIntegral (fun v => f u * (v^d * g v) / (u * v - z)) 0 r₂) 0 r₁ = hadamardStarOp d f g z`;
   - (Hadamard shift identity) `hadamardStarOp d f g z = hadamardStarOp 0 f (fun w => w^d * g w) z`.
2. **Holomorphy, `ℂ`-bilinearity, and exact shifted Taylor series expansion**:
   - `hadamardStarOp d f g` is holomorphic (`DifferentiableOn ℂ`) on `Metric.ball 0 1` and
     `ℂ`-bilinear in `(f, g)`;
   - For every `f, g` holomorphic on `Metric.ball 0 1` with `g 0 = 0`, and every
     `z ∈ Metric.ball 0 1`, `hadamardStarOp d f g z` equals the convergent series
     `sum_{m=0}^infty c_{m+d+1}(f) * c_{m+1}(g) * z^{m+d+1}` where
     `c_n(h) = iteratedDeriv n h 0 / n!`;
   - When `f = lambda * f₀` (`lambda > 0`, `f₀` holomorphic on `Metric.ball 0 1`, `f₀ 0 = 0`),
     `schwarzConj f` is holomorphic on `Metric.ball 0 1` and
     `hadamardStarOp d f (schwarzConj f) z` equals
     `lambda^2 * sum_{m=0}^infty c_{m+d+1}(f₀) * conj(c_{m+1}(f₀)) * z^{m+d+1}` (so multiplying
     by `lambda^((d : ℤ) - 2)` yields the exact target series with `lambda^d`).
3. **Scaling obstruction for bilinear operators (`d != 2`)**:
   For every `d >= 1` with `d != 2`, no binary operator `op` that is positively homogeneous of
   degree `1` in each argument over `ℝ_{> 0}` on holomorphic disk functions vanishing at `0` can
   map `(lambda * f₀, schwarzConj (lambda * f₀))` to
   `lambda^d * sum_{m=0}^infty c_{m+d+1}(f₀) * conj(c_{m+1}(f₀)) * z^{m+d+1}` for all
   holomorphic `f₀` with `f₀ 0 = 0` and `deriv f₀ 0 = 1` and all `lambda > 0`.
4. **Exact recovery of `lambda^d` via the normalized binary operator `scaledStarOp` and explicit
   witness**:
   - Whenever `f₀ 0 = 0` and `deriv f₀ 0 = 1` (i.e., `a_1 = 1`, so `f'(0) = lambda`), the binary
     operator `scaledStarOp d` (taking only `(f, schwarzConj f)`, without `lambda` as a separate
     argument) produces the exact series
     `lambda^d * sum_{m=0}^infty c_{m+d+1}(f₀) * conj(c_{m+1}(f₀)) * z^{m+d+1}` for every
     `d >= 1` and `lambda > 0`;
   - Concrete verification on `f₀(w) = w + w^(d+1)` giving `lambda^2 * z^(d+1)` under
     `hadamardStarOp d` and `lambda^d * z^(d+1)` under `scaledStarOp d`.
5. **Without a normalisation no operation exists for `d != 2`**:
   For every `d >= 1` with `d != 2`, no map `op` at all (homogeneous or not) sends
   `(lambda * f₀, schwarzConj (lambda * f₀))` to
   `lambda^d * sum_{m=0}^infty c_{m+d+1}(f₀) * conj(c_{m+1}(f₀)) * z^{m+d+1}` for all
   holomorphic `f₀` with `f₀ 0 = 0` and all `lambda > 0`, because `lambda` and the `a_k` are not
   determined by `f`: `2 * (w + w^(d+1))` is `lambda = 2` with coefficients `1, 1` and also
   `lambda = 1` with coefficients `2, 2`, and the target is `2^d * z^(d+1)` for the first and
   `4 * z^(d+1)` for the second. So some normalisation is needed; items 3 and 4 use `a_1 = 1`.
   The site's text leaves `a_1` free.
-/

namespace OMA.S_mo_148548_c2

/-- Schwarz reflection `g(z) = conj(f(conj z))` on `ℂ`. -/
def schwarzConj (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  star (f (star z))

/-- The `n`-th Taylor coefficient `f^(n)(0) / n!` at the origin. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (Nat.factorial n : ℂ)

/-- Explicit binary shifted Hadamard convolution operator on holomorphic functions on the open
unit disk, defined by a single Cauchy circle integral of radius `(1 + ‖z‖) / 2`. -/
noncomputable def hadamardStarOp (d : ℕ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
    circleIntegral (fun w => f w * (z / w) ^ d * g (z / w) / w) 0 ((1 + ‖z‖) / 2)

/-- Derivative-normalized non-bilinear binary operator recovering the `lambda^d` prefactor when
`a_1 = deriv f₀ 0 = 1`. -/
noncomputable def scaledStarOp (d : ℕ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (deriv f 0) ^ ((d : ℤ) - 2) * hadamardStarOp d f g z

theorem main :
    -- (1) Contour-integral representations, radius independence, and Hadamard shift identity
    (∀ (d : ℕ) (f g : ℂ → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) →
      DifferentiableOn ℂ g (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (∀ r : ℝ, ‖z‖ < r → r < 1 →
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
            circleIntegral (fun w => f w * (z / w) ^ d * g (z / w) / w) 0 r =
          hadamardStarOp d f g z) ∧
        (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < 1 → 0 < r₂ → r₂ < 1 → ‖z‖ < r₁ * r₂ →
          (-(4 * (Real.pi : ℂ) ^ 2)⁻¹) *
            circleIntegral
              (fun u => circleIntegral (fun v => f u * (v ^ d * g v) / (u * v - z)) 0 r₂)
              0 r₁ =
          hadamardStarOp d f g z) ∧
        hadamardStarOp d f g z = hadamardStarOp 0 f (fun w => w ^ d * g w) z) ∧
    -- (2) Holomorphy, C-bilinearity, and exact shifted Taylor expansion (including lambda-scaled f)
    (∀ (d : ℕ) (f g : ℂ → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) →
      DifferentiableOn ℂ g (Metric.ball 0 1) →
      DifferentiableOn ℂ (hadamardStarOp d f g) (Metric.ball 0 1) ∧
      (∀ (f₂ : ℂ → ℂ) (α β : ℂ),
        DifferentiableOn ℂ f₂ (Metric.ball 0 1) →
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          hadamardStarOp d (fun w => α * f w + β * f₂ w) g z =
            α * hadamardStarOp d f g z + β * hadamardStarOp d f₂ g z) ∧
      (∀ (g₂ : ℂ → ℂ) (α β : ℂ),
        DifferentiableOn ℂ g₂ (Metric.ball 0 1) →
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          hadamardStarOp d f (fun w => α * g w + β * g₂ w) z =
            α * hadamardStarOp d f g z + β * hadamardStarOp d f g₂ z) ∧
      (g 0 = 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ => taylorCoeff f (m + d + 1) * taylorCoeff g (m + 1) * z ^ (m + d + 1))
          (hadamardStarOp d f g z))) ∧
    (∀ (d : ℕ) (f₀ : ℂ → ℂ) (lam : ℝ),
      DifferentiableOn ℂ f₀ (Metric.ball 0 1) → f₀ 0 = 0 → 0 < lam →
      let f : ℂ → ℂ := fun w => (lam : ℂ) * f₀ w
      DifferentiableOn ℂ (schwarzConj f) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum
          (fun m : ℕ =>
            ((lam : ℂ) ^ 2) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
              z ^ (m + d + 1))
          (hadamardStarOp d f (schwarzConj f) z) ∧
        HasSum
          (fun m : ℕ =>
            ((lam : ℂ) ^ d) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
              z ^ (m + d + 1))
          (((lam : ℂ) ^ ((d : ℤ) - 2)) * hadamardStarOp d f (schwarzConj f) z)) ∧
    -- (3) Scaling obstruction - no positively bihomogeneous binary operator gives lambda^d for d != 2
    (∀ (d : ℕ), 1 ≤ d → d ≠ 2 →
      ¬ ∃ op : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ),
        (∀ (μ : ℝ), 0 < μ → ∀ (f g : ℂ → ℂ),
          DifferentiableOn ℂ f (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
          f 0 = 0 → g 0 = 0 →
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            op (fun w => (μ : ℂ) * f w) g z = (μ : ℂ) * op f g z ∧
            op f (fun w => (μ : ℂ) * g w) z = (μ : ℂ) * op f g z) ∧
        (∀ (f₀ : ℂ → ℂ) (lam : ℝ),
          DifferentiableOn ℂ f₀ (Metric.ball 0 1) → f₀ 0 = 0 → deriv f₀ 0 = 1 → 0 < lam →
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            HasSum
              (fun m : ℕ =>
                ((lam : ℂ) ^ d) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
                  z ^ (m + d + 1))
              (op (fun w => (lam : ℂ) * f₀ w) (schwarzConj (fun w => (lam : ℂ) * f₀ w)) z))) ∧
    -- (4) Exact lambda^d recovery via scaledStarOp when deriv f₀ 0 = 1, plus explicit witness
    ((∀ (d : ℕ) (f₀ : ℂ → ℂ) (lam : ℝ),
        1 ≤ d → DifferentiableOn ℂ f₀ (Metric.ball 0 1) → f₀ 0 = 0 → deriv f₀ 0 = 1 → 0 < lam →
        let f : ℂ → ℂ := fun w => (lam : ℂ) * f₀ w
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          HasSum
            (fun m : ℕ =>
              ((lam : ℂ) ^ d) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
                z ^ (m + d + 1))
            (scaledStarOp d f (schwarzConj f) z)) ∧
      (∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
        let f : ℂ → ℂ := fun w => (lam : ℂ) * (w + w ^ (d + 1))
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          hadamardStarOp d f (schwarzConj f) z = (lam : ℂ) ^ 2 * z ^ (d + 1) ∧
          scaledStarOp d f (schwarzConj f) z = (lam : ℂ) ^ d * z ^ (d + 1))) ∧
    -- (5) Without a normalisation, no operation at all gives lambda^d for d != 2
    (∀ (d : ℕ), 1 ≤ d → d ≠ 2 →
      ¬ ∃ op : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ),
        ∀ (f₀ : ℂ → ℂ) (lam : ℝ),
          DifferentiableOn ℂ f₀ (Metric.ball 0 1) → f₀ 0 = 0 → 0 < lam →
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            HasSum
              (fun m : ℕ =>
                ((lam : ℂ) ^ d) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
                  z ^ (m + d + 1))
              (op (fun w => (lam : ℂ) * f₀ w) (schwarzConj (fun w => (lam : ℂ) * f₀ w)) z)) := by
  sorry

end OMA.S_mo_148548_c2
