import OMAReductions.R_Erdos141_erdos_141_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos141.erdos_141.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos141.erdos_141.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k h1 h2
  exact absurd h1 h2
