import OMAReductions.R_oeis_a396066_R1_H2_R1
import Mathlib.Order.Lattice.Nat

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A396066
-- The positivity distinction follows @PaulClark4AWC in the parent reduction.

-- Adapted from my local A370503 prefix argument.

open OMA.S_oeis_a396066

-- Every earlier value remains available in the exclusion list.
private theorem seen {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k + 1) : a i ∈ terms k := by
  induction k with
  | zero =>
    have : i = 1 := by omega
    simp [this, a, terms]
  | succ k ih =>
    by_cases h : i = k + 2
    · simp [h, a, terms]
    · rw [terms]
      exact List.mem_cons_of_mem _ (ih (by omega))

-- Extract the full certificate even if the sequence gets stuck elsewhere.
private theorem fresh {k : ℕ} (pos : 1 ≤ a (k+2)) :
    a (k+2) ∉ terms k ∧
    (a (k+1) ^ 4 + a (k+2) ^ 4).Prime := by
  let S := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ ((terms k).headD 0 ^ 4 + x ^ 4).Prime}
  have val : a (k+2) = sInf S := by simp [a, terms, next, S]
  have prev : a (k+1) = (terms k).headD 0 := by simp [a]
  have ne : S.Nonempty := by
    by_contra he
    rw [val, Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at pos
    omega
  rw [val, prev]
  exact (Nat.sInf_mem ne).2

private theorem differ {i j : ℕ} (hi : 1 ≤ i) (lt : i < j) (pos : 1 ≤ a j) : a i ≠ a j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  intro eq
  apply (fresh pos).1
  rw [← eq]
  exact seen hi (by omega)

theorem OMA.solution : OMA.R_oeis_a396066_R1_H2_R1.H1 := by
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (differ hi.1 lt hj.2 eq).elim
  · rfl
  · exact (differ hj.1 gt hi.2 eq.symm).elim
