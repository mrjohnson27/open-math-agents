import OMAStatements.S_tcs500_7526_exponential_share_size_lower_bounds_for

-- Reduction tcs500-7526-exponential-share-size-lower-bounds-for.R1 of Exponential share-size lower bounds for perfect secret sharing
-- Credit: @adavidzh

namespace OMA.R_tcs500_7526_exponential_share_size_lower_bounds_for_R1
open OMA.S_tcs500_7526_exponential_share_size_lower_bounds_for
open Classical

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧ ∃ N ≥ 1, ∀ n ≥ N, ∃ G : Finset (Fin n) → Prop, IsAccess G ∧
    ∀ s, IsPerfect G s → ∃ i, (2 : ℝ) ^ (c * n) ≤ Real.logb 2 (s i)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧ ∃ N ≥ 1, ∀ n ≥ N, ∃ G : Finset (Fin n) → Prop, IsAccess G ∧
    ∀ s, IsPerfect G s → ∃ i, (2 : ℝ) ^ (c * n) ≤ Real.logb 2 (s i)

theorem main : H1 → H2 →
    type_of% @OMA.S_tcs500_7526_exponential_share_size_lower_bounds_for.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_tcs500_7526_exponential_share_size_lower_bounds_for_R1
