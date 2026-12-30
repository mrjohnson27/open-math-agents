import OMAStatements.S_mo_379423

-- Reduction mo-379423.R1 of Illuminating a just-barely irrational polygon
-- Credit: @adavidzh

namespace OMA.R_mo_379423_R1
open OMA.S_mo_379423
open Complex

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℂ), n % 2 = 0 → IsSimplePolygon v → 0 < signedArea2 v →
      {i : Fin n | ¬ RationalAngle (angle v i)}.ncard = 2 →
        ∀ x ∈ inside v, ∀ y ∈ inside v, Illuminates v x y

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℂ), n % 2 ≠ 0 → IsSimplePolygon v → 0 < signedArea2 v →
      {i : Fin n | ¬ RationalAngle (angle v i)}.ncard = 2 →
        ∀ x ∈ inside v, ∀ y ∈ inside v, Illuminates v x y

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_379423.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n v
  by_cases hc : n % 2 = 0
  · exact @h1 n v hc
  · exact @h2 n v hc

end OMA.R_mo_379423_R1
