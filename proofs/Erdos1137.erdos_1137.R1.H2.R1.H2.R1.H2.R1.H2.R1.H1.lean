import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1137.erdos_1137.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos1137.erdos_1137.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro K h1 h2 h3
  obtain ⟨m, hm⟩ := h3
  omega
