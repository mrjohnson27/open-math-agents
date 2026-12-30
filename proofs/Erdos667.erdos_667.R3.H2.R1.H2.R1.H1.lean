import OMAReductions.R_Erdos667_erdos_667_R3_H2_R1_H2_R1

-- Step Erdos667.erdos_667.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos667.erdos_667.R3.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos667_erdos_667_R3_H2_R1_H2_R1.H1 := by
  intro p h1 h2
  exact absurd h1 h2
