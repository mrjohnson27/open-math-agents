import OMAReductions.R_Erdos562_erdos_562_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The parity assumptions alone are incompatible. -/

theorem OMA.solution : OMA.R_Erdos562_erdos_562_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro r hzero hne
  exact (hne hzero).elim
