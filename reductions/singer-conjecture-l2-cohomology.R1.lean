import OMAStatements.S_singer_conjecture_l2_cohomology

-- Reduction singer-conjecture-l2-cohomology.R1 of Singer conjecture on the $L^2$-cohomology of aspherical manifolds
-- Credit: @adavidzh

namespace OMA.R_singer_conjecture_l2_cohomology_R1
open OMA.S_singer_conjecture_l2_cohomology
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] (g : Metric n M) (N : Type) [TopologicalSpace N] [T2Space N] [ContractibleSpace N] [ChartedSpace (E n) N] [IsManifold (𝓡 n) ∞ N] [MeasurableSpace N] [BorelSpace N] (π : N → M) (h : Metric n N) (μ : MeasureTheory.Measure N) (k : ℕ) (w : Form n k N), n % 2 = 0 → IsCoveringMap π → IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ π →
    (∀ (y : N) (u v : TangentSpace (𝓡 n) y), h.inner y u v =
      g.inner (π y) (mfderiv (𝓡 n) (𝓡 n) π y u) (mfderiv (𝓡 n) (𝓡 n) π y v)) →
    IsVolumeMeasure h μ →
    k ≤ n → 2 * k ≠ n →
    IsSmooth w → IsHarmonic h w → ∫⁻ y, ENNReal.ofReal (pointwiseNormSq h w y) ∂μ < ⊤ →
    w = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] (g : Metric n M) (N : Type) [TopologicalSpace N] [T2Space N] [ContractibleSpace N] [ChartedSpace (E n) N] [IsManifold (𝓡 n) ∞ N] [MeasurableSpace N] [BorelSpace N] (π : N → M) (h : Metric n N) (μ : MeasureTheory.Measure N) (k : ℕ) (w : Form n k N), n % 2 ≠ 0 → IsCoveringMap π → IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ π →
    (∀ (y : N) (u v : TangentSpace (𝓡 n) y), h.inner y u v =
      g.inner (π y) (mfderiv (𝓡 n) (𝓡 n) π y u) (mfderiv (𝓡 n) (𝓡 n) π y v)) →
    IsVolumeMeasure h μ →
    k ≤ n → 2 * k ≠ n →
    IsSmooth w → IsHarmonic h w → ∫⁻ y, ENNReal.ofReal (pointwiseNormSq h w y) ∂μ < ⊤ →
    w = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_singer_conjecture_l2_cohomology.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 g N _inst10 _inst11 _inst12 _inst13 _inst14 _inst15 _inst16 π h μ k w
  by_cases hc : n % 2 = 0
  · exact @h1 n M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 g N _inst10 _inst11 _inst12 _inst13 _inst14 _inst15 _inst16 π h μ k w hc
  · exact @h2 n M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 g N _inst10 _inst11 _inst12 _inst13 _inst14 _inst15 _inst16 π h μ k w hc

end OMA.R_singer_conjecture_l2_cohomology_R1
