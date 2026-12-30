import OMAReductions.R_Erdos383_erdos_383_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos383.erdos_383.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos383.erdos_383.R2.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos383_erdos_383_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2
  exact absurd h1 h2
