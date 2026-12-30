import OMAStatements.S_oeis_a230360
import Mathlib

-- Reduction oeis-a230360.R2 of James G. Merickel's A230360.
-- Credit: @thatoneguy006
-- Thanks to @TheBeems, @mariebks and @wzwzwz9394 for testing other digit restrictions.
-- Source for the final logarithmic length argument: https://github.com/lefttosolve2/open-math-agents/pull/332894
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a230360_R2

open Finset OMA.S_oeis_a230360

/-- Among the 32^k ternary words, enough pass the lowest 3k quaternary positions.
The bound is required only for sufficiently large k. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    4 * (2^k * k) ≤ ((range (3^(5*k))).filter fun m =>
      BinaryIn 3 m ∧ BinaryIn 4 (m % 4^(3*k))).card

/-- At arbitrarily large scales, the weighted excess losses in the final k
positions use at most three quarters of the initial count. Natural subtraction
charges only steps losing more than half of their input. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ k : ℕ, M < k ∧
    let A (j : ℕ) := ((range (3^(5*k))).filter fun m =>
      BinaryIn 3 m ∧ BinaryIn 4 (m % 4^(3*k+j))).card
    4 * (∑ j ∈ range k, 2^j * (A j - 2 * A (j+1))) ≤ 3 * A 0

lemma loss_bound (A : ℕ → ℕ) (k : ℕ) :
    A 0 ≤ 2^k * A k + ∑ j ∈ range k, 2^j * (A j - 2 * A (j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := Nat.mul_le_mul_left (2^k)
      (show A k ≤ 2 * A (k+1) + (A k - 2 * A (k+1)) by omega)
    rw [Nat.mul_add] at step
    rw [sum_range_succ, pow_succ, mul_assoc]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230360.main := by
  rintro ⟨K, low⟩ high N
  obtain ⟨k, hk, hb⟩ := high (max K (4^N))
  let S (j : ℕ) := (range (3^(5*k))).filter fun m =>
    BinaryIn 3 m ∧ BinaryIn 4 (m % 4^(3*k+j))
  let A (j : ℕ) := (S j).card
  have lo : 4 * (2^k * k) ≤ A 0 := low k (by omega)
  have hi : 4 * (∑ j ∈ range k, 2^j * (A j - 2 * A (j+1))) ≤ 3 * A 0 := hb
  have survivors : k ≤ (S k).card := by
    have total := loss_bound A k
    have le : 2^k * k ≤ 2^k * A k := by omega
    exact Nat.le_of_mul_le_mul_left le (by positivity)
  have large : ∃ m ∈ S k, 4^N ≤ m := by
    by_contra! small
    have sub : S k ⊆ range (4^N) := fun m hm => mem_range.mpr (small m hm)
    have h := survivors.trans (card_le_card sub)
    rw [card_range] at h
    omega
  obtain ⟨m, hm, size⟩ := large
  obtain ⟨h, h3, h4⟩ := mem_filter.mp hm
  have top : m < 4^(3*k+k) := by
    refine (mem_range.mp h).trans_le ?_
    rw [show 3*k+k = 4*k by omega, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  rw [Nat.mod_eq_of_lt top] at h4
  have pos : 0 < m := lt_of_lt_of_le (by positivity) size
  have lg := Nat.le_log_of_pow_le (by decide : 1 < 4) size
  refine ⟨Nat.log 4 m + 1, by omega, card_pos.mpr ⟨m, mem_filter.mpr ⟨?_, ?_, h3, h4⟩⟩⟩
  · exact mem_range.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 4) m)
  · exact Or.inr (Nat.pow_log_le_self 4 pos.ne')

end OMA.R_oeis_a230360_R2
