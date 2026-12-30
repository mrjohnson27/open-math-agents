import OMAReductions.R_oeis_a265262_R1

-- Step oeis-a265262.R1.H2: hypothesis H2 of reduction oeis-a265262.R1
-- Credit: @huurou
-- H2 := ∀ (A : Set ℕ), ¬ A.Nonempty → (∀ n : ℕ, 0 < profile A n) → ∀ N : ℕ, ∃ n : ℕ, N < profile A n

theorem OMA.solution : OMA.R_oeis_a265262_R1.H2 := by
  intro A hA hprof
  have h0 := hprof 0
  rw [Set.not_nonempty_iff_eq_empty] at hA
  subst hA
  simp [OMA.S_oeis_a265262.profile] at h0
