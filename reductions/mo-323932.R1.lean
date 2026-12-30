import OMAStatements.S_mo_323932

-- Reduction mo-323932.R1 of An inequality for symplectic manifolds
-- Credit: @adavidzh

namespace OMA.R_mo_323932_R1
open OMA.S_mo_323932
open Set MeasureTheory AlgebraicTopology CategoryTheory
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X) (A : Atlas n X) (μ : Measure X), Darboux A ∧ IsFiniteMeasure μ ∧
      (∀ a U, MeasurableSet U → U ⊆ (A a).source → μ U = volume (A a '' U)) ∧
      ∃ (r : ℕ) (P : X → Mat r), CompatibleProjection A P ∧
        (∑ i ∈ Finset.range (2 * n + 1), (betti X i : ℝ)) < ‖∫ x, density A P x ∂μ‖

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X) (A : Atlas n X) (μ : Measure X), Darboux A ∧ IsFiniteMeasure μ ∧
      (∀ a U, MeasurableSet U → U ⊆ (A a).source → μ U = volume (A a '' U)) ∧
      ∃ (r : ℕ) (P : X → Mat r), CompatibleProjection A P ∧
        (∑ i ∈ Finset.range (2 * n + 1), (betti X i : ℝ)) < ‖∫ x, density A P x ∂μ‖

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_323932.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_323932_R1
