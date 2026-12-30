import OMAReductions.R_oeis_a067126_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a067126_R1_H2_R1_H3_R1.H1 := by
  intro p h1 _ _ h2
  exfalso
  nlinarith
