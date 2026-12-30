import OMAReductions.R_mo_208527_c2_R1
import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AdjoinRoot

-- Credit: @mikkolaaks0
-- Source: https://mathoverflow.net/questions/208527
-- Uses the Mathlib proof of Selmer’s irreducibility theorem.
open Polynomial

-- In degrees at least two use Selmer's irreducible trinomial.
theorem OMA.solution : OMA.R_mo_208527_c2_R1.H1 := by
  intro n hn
  by_cases one : n = 1
  · subst n
    exact ⟨ℚ, inferInstance, inferInstance, by simp⟩
  let f : ℚ[X] := X ^ n - X - 1
  have irr : Irreducible f := X_pow_sub_X_sub_one_irreducible_rat one
  let _ : Fact (Irreducible f) := ⟨irr⟩
  have deg : (X ^ n - X : ℚ[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X, natDegree_X_pow]
    omega
  have degree : f.natDegree = n := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt, deg]
    rwa [natDegree_one, deg]
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, ?_⟩
  exact (AdjoinRoot.powerBasis irr.ne_zero).finrank.trans degree

