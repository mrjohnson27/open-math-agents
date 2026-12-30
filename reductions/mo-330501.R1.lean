import OMAStatements.S_mo_330501

-- Reduction mo-330501.R1 of Are triangulations with common refinements PL-homeomorphic?
-- Credit: @adavidzh

namespace OMA.R_mo_330501_R1
open OMA.S_mo_330501

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (V₁ V₂ : Type) (K₁ : AbstractSimplicialComplex V₁) (h₁ : Realization K₁ ≃ₜ M) (K₂ : AbstractSimplicialComplex V₂) (h₂ : Realization K₂ ≃ₜ M), (∃ (W : Type) (L : AbstractSimplicialComplex W) (hL : Realization L ≃ₜ M),
        IsSubdivision K₁ h₁ L hL ∧ IsSubdivision K₂ h₂ L hL) ∧
      ¬ PLHomeomorphic K₁ K₂

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (V₁ V₂ : Type) (K₁ : AbstractSimplicialComplex V₁) (h₁ : Realization K₁ ≃ₜ M) (K₂ : AbstractSimplicialComplex V₂) (h₂ : Realization K₂ ≃ₜ M), (∃ (W : Type) (L : AbstractSimplicialComplex W) (hL : Realization L ≃ₜ M),
        IsSubdivision K₁ h₁ L hL ∧ IsSubdivision K₂ h₂ L hL) ∧
      ¬ PLHomeomorphic K₁ K₂

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_330501.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_330501_R1
