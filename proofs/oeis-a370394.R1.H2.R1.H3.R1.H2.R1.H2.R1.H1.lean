import OMAReductions.R_oeis_a370394_R1_H2_R1_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a370394_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hmem
  have hn : n = 405 := by omega
  subst hn
  exact absurd hmem (by decide)
