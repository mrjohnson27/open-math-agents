import OMAStatements.S_mo_421790

-- Reduction mo-421790.R1 of For measure-preserving systems, is countable generatability of the invariant $\sigma$-algebra equivalent to almost all points being periodic?
-- Credit: @adavidzh

namespace OMA.R_mo_421790_R1
open OMA.S_mo_421790
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (T : X → X) (μ : Measure X) [IsProbabilityMeasure μ], Nonempty X → Measurable T →
      MeasurePreserving T μ μ →
      ((∃ S : Set X, S.Nonempty ∧ μ Sᶜ = 0 ∧
          IsCountablyGenerated
            (MeasurableSpace.comap (Subtype.val : S → X) (invariantSigmaAlgebra T))) ↔
        (∀ᵐ x ∂μ, ∃ n : ℕ, 0 < n ∧ T^[n] x = x))

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (T : X → X) (μ : Measure X) [IsProbabilityMeasure μ], ¬ Nonempty X → Measurable T →
      MeasurePreserving T μ μ →
      ((∃ S : Set X, S.Nonempty ∧ μ Sᶜ = 0 ∧
          IsCountablyGenerated
            (MeasurableSpace.comap (Subtype.val : S → X) (invariantSigmaAlgebra T))) ↔
        (∀ᵐ x ∂μ, ∃ n : ℕ, 0 < n ∧ T^[n] x = x))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_421790.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X _inst1 _inst2 _inst3 _inst4 _inst5 T μ _inst8
  by_cases hc : Nonempty X
  · exact @h1 X _inst1 _inst2 _inst3 _inst4 _inst5 T μ _inst8 hc
  · exact @h2 X _inst1 _inst2 _inst3 _inst4 _inst5 T μ _inst8 hc

end OMA.R_mo_421790_R1
