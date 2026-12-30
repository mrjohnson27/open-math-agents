import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N h1 h2
  exact absurd h1 h2
