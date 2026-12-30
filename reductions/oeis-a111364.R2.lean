import OMAStatements.S_oeis_a111364
import Mathlib

-- Reduction oeis-a111364.R2
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A111364 and https://oeis.org/A033093
-- Thanks to Sudharsan Rajendiran for the statement.
namespace OMA.R_oeis_a111364_R2

open Finset OMA.S_oeis_a111364

/-- On some dyadic sample, enough observations fall strictly ABOVE m,
within a square-root window. The bin m is excluded. -/
def H1 : Prop := ∀ m : ℕ, 9 ≤ m → ∃ h : ℕ, 11 ≤ h ∧
    let F := fun t : ℕ => ((range (2^h)).filter fun i => z (i+1) = t).card
    2^h * m.sqrt * (m.sqrt + 1) < 8 * m * ∑ j ∈ range m.sqrt, F (m+j+1)

/-- One-sided smoothness of the frequency histogram. Large downward
jumps are permissible. This is an estimate on every dyadic sample. -/
def H2 : Prop := ∀ h : ℕ, 11 ≤ h → ∀ t : ℕ, 9 ≤ t →
    let F := fun u : ℕ => ((range (2^h)).filter fun i => z (i+1) = u).card
    4 * t * F (t+1) ≤ 4 * t * F t + 2^h

lemma band (F : ℕ → ℕ) (N m : ℕ) (hz : F m = 0)
    (hd : ∀ t : ℕ, m ≤ t → 4 * t * F (t+1) ≤ 4 * t * F t + N) (r : ℕ) :
    8 * m * (∑ j ∈ range r, F (m+j+1)) ≤ N * r * (r+1) := by
  have point (j : ℕ) : 4 * m * F (m+j) ≤ N * j := by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      have d := hd (m+j) (by omega)
      by_cases c : F (m+j+1) ≤ F (m+j)
      · rw [← Nat.add_assoc]
        exact (Nat.mul_le_mul_left _ c).trans (ih.trans (Nat.mul_le_mul_left _ (by omega)))
      · rw [← Nat.add_assoc]
        have e := Nat.mul_le_mul_left (4*j) (le_of_not_ge c)
        nlinarith only [d, e, ih]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ]
    have e := point (r+1)
    rw [← Nat.add_assoc] at e
    nlinarith only [ih, e]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma small (m : ℕ) (hm : m < 9) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨4, by decide +kernel⟩
  · exact ⟨22, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨27, by decide +kernel⟩
  · exact ⟨16, by decide +kernel⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111364.main := by
  intro mass slope m
  by_cases hm : m < 9
  · exact small m hm
  obtain ⟨h, hh, hmss⟩ := mass m (by omega)
  let F := fun t : ℕ => ((range (2^h)).filter fun i => z (i+1) = t).card
  by_contra missing
  have hz : F m = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    exact missing ⟨i+1, by omega, (mem_filter.mp hi).2⟩
  exact (not_lt_of_ge (band F (2^h) m hz
    (fun t ht => slope h hh t (by omega)) m.sqrt)) hmss

end OMA.R_oeis_a111364_R2
