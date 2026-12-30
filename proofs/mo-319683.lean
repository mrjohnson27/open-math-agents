import OMAStatements.S_mo_319683

open OMA.S_mo_319683

theorem OMA.solution : type_of% @OMA.S_mo_319683.main := by
  intro H _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    simpa only [add_zero] using hg 0
  · intro g
    apply Isometry.of_dist_eq
    intro x y
    simp only [dist_eq_norm, add_sub_add_left_eq_sub]
  · intro x
    rw [AddAction.orbit_eq_univ]
    exact isClosed_univ
  · exact (AddAction.pretransitive_iff_subsingleton_quotient H H).mp inferInstance
