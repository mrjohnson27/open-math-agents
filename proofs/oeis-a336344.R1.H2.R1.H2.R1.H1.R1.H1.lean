import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn1 hn2 h32 h27 _ _ _ _ _ _ _ _ _ _ h361 _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h27
  have hn : n = 294 := by omega
  subst hn
  exact absurd (by decide) h361
