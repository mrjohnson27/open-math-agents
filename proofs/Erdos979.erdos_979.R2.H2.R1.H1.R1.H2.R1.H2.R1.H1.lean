import OMAReductions.R_Erdos979_erdos_979_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The parity assumptions alone are incompatible. -/

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hzero hne
  exact (hne hzero).elim
