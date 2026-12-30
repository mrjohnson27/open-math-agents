import OMAStatements.S_green_20_axis_aligned_squares_over_finite_fields

-- Reduction green-20-axis-aligned-squares-over-finite-fields.R1 of Iterated-logarithm density bounds for axis-aligned squares over finite fields
-- Credit: @adavidzh

namespace OMA.R_green_20_axis_aligned_squares_over_finite_fields_R1
open OMA.S_green_20_axis_aligned_squares_over_finite_fields

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → Odd p →
      ∃ m : ℕ, 1 ≤ m ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p)),
          C * (p : ℝ) ^ (2 * n) / Real.log^[m] ((p : ℝ) ^ (2 * n)) < (A.card : ℝ) →
            ∃ x y h : Fin n → ZMod p, h ≠ 0 ∧
              (x, y) ∈ A ∧ (x + h, y) ∈ A ∧ (x, y + h) ∈ A ∧ (x + h, y + h) ∈ A

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → Odd p →
      ∃ m : ℕ, 1 ≤ m ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p)),
          C * (p : ℝ) ^ (2 * n) / Real.log^[m] ((p : ℝ) ^ (2 * n)) < (A.card : ℝ) →
            ∃ x y h : Fin n → ZMod p, h ≠ 0 ∧
              (x, y) ∈ A ∧ (x + h, y) ∈ A ∧ (x, y + h) ∈ A ∧ (x + h, y + h) ∈ A

theorem main : H1 → H2 →
    type_of% @OMA.S_green_20_axis_aligned_squares_over_finite_fields.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_green_20_axis_aligned_squares_over_finite_fields_R1
