import OMAReductions.R_Erdos938_erdos_938_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos938_erdos_938_R1_H2_R1.H1 := by
  intro x y h
  exact h (Nat.sqrt x + 1) (Nat.lt_succ_sqrt' x)
