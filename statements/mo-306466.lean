import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A time-dependent upper obstacle need not give an H-valued square-integrable time derivative

Source: https://mathoverflow.net/questions/306466 (M.L, 20 July 2018)
Credit: @JoakimMunkhammar

Does square integrability of the H-valued time derivative follow on the one-dimensional
Dirichlet interval and unit time interval? Here H is L²(0,1), V is H¹₀(0,1), and the
elliptic operator is the negative second spatial derivative. Functions are written in
scalar coordinates (time, space). The upper obstacle is allowed to vary in time.

The first integral identity specifies the actual weak spatial Laplacian: the spatial
slope is the indefinite integral of its derivative. Local time differentiability with
a jointly continuous derivative identifies the weak time derivative on the open
cylinder. A scalar-pairing identity differentiates the state against spatial tests.
The dual-space clause also explicitly supplies a square-integrable family of continuous
linear functionals and identifies its action on zero-trace tests via gradient coordinates.
The integrability clauses include spatial slope, obstacle, Laplacian and forcing. A counterexample in this regular class answers the unrestricted question negatively.
-/

open Set MeasureTheory Filter
open scoped Topology

namespace OMA.S_mo_306466

abbrev Cell := Set.Icc (0:ℝ) 1
noncomputable abbrev Cells := Lp ℝ 2 (volume : Measure Cell)

/-- The isometric derivative-coordinate model of H¹₀(0,1).
A gradient has integral zero exactly when its primitive vanishes at both endpoints. -/
noncomputable def gradSpace : Submodule ℝ Cells :=
  (innerSL ℝ (ContinuousMap.toLp 2 volume ℝ (ContinuousMap.const Cell (1:ℝ)))).ker

/-- Coordinate form of an energy solution on the Dirichlet interval, with zero initial
trace and a locally continuous scalar time derivative. -/
def EnergySolution (u ψ f ux ut Au : ℝ → ℝ → ℝ) : Prop :=
      (∀ g ∈ [u, ψ, f, ux, ut, Au], Measurable (Function.uncurry g)) ∧
      ContinuousOn (Function.uncurry ut) (Ioo 0 1 ×ˢ Icc 0 1) ∧
      (∀ x ∈ Icc (0:ℝ) 1, u 0 x = 0) ∧
      TendstoUniformlyOn u (fun _ => 0) (𝓝[>] (0:ℝ)) (Icc 0 1) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, u t 0 = 0 ∧ u t 1 = 0) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
        HasDerivAt (u t) (ux t x) x ∧ HasDerivAt (fun s => u s x) (ut t x) t) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, IntervalIntegrable (Au t) volume 0 1 ∧
        ∀ x ∈ Icc (0:ℝ) 1, ux t x = ux t 0 - ∫ y in (0:ℝ)..x, Au t y) ∧
      (∀ g ∈ [u, ux, ψ, f, Au],
        IntegrableOn (fun tx : ℝ × ℝ => (g tx.1 tx.2)^2) (Ioo 0 1 ×ˢ Ioo 0 1)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, u t x ≤ ψ t x) ∧
      (∀ v : ℝ → ℝ → ℝ, (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
          ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), v t x ≤ ψ t x) →
        0 ≤ ∫ t in Ioo (0:ℝ) 1, ∫ x in Ioo (0:ℝ) 1,
          (ut t x + Au t x - f t x) * (v t x - u t x)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 1 →
        HasDerivAt (fun s => ∫ x in (0:ℝ)..1, u s x * v x)
          (∫ x in (0:ℝ)..1, ut t x * v x) t) ∧
      (∃ d : ℝ → (gradSpace →L[ℝ] ℝ), MemLp d 2 (volume.restrict (Ioo 0 1)) ∧
        ∀ t ∈ Ioo (0:ℝ) 1, ∀ w : gradSpace, ∀ v : ℝ → ℝ,
          AbsolutelyContinuousOnInterval v 0 1 → v 0 = 0 → v 1 = 0 →
          (∀ᵐ x : Cell, (w.1 : Cells) x = deriv v x) →
          d t w = ∫ x in (0:ℝ)..1, ut t x * v x)

theorem main :
    ∀ u ψ f ux ut Au : ℝ → ℝ → ℝ, EnergySolution u ψ f ux ut Au →
      IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1, (ut t x)^2) volume 0 1 := by
  sorry

end OMA.S_mo_306466
