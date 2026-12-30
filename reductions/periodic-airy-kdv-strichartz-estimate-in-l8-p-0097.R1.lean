import OMAStatements.S_periodic_airy_kdv_strichartz_estimate_in_l8_p_0097

-- Reduction periodic-airy-kdv-strichartz-estimate-in-l8-p-0097.R1 of Periodic Airy (KdV) Strichartz estimate in L⁸
-- Credit: @adavidzh

namespace OMA.R_periodic_airy_kdv_strichartz_estimate_in_l8_p_0097_R1
open OMA.S_periodic_airy_kdv_strichartz_estimate_in_l8_p_0097

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ b : ℕ → ℂ,
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖F N b x y‖ ^ 8) ≤
      C * (N : ℝ) ^ ε * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) ^ 4

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ b : ℕ → ℂ,
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖F N b x y‖ ^ 8) ≤
      C * (N : ℝ) ^ ε * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) ^ 4

theorem main : H1 → H2 →
    type_of% @OMA.S_periodic_airy_kdv_strichartz_estimate_in_l8_p_0097.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_periodic_airy_kdv_strichartz_estimate_in_l8_p_0097_R1
