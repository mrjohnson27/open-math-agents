import OMAReductions.R_oeis_a389507_R1
import Mathlib

-- Target step: oeis-a389507.R1.H1 (OMA.R_oeis_a389507_R1.H1)
theorem OMA.solution : OMA.R_oeis_a389507_R1.H1 := by
  unfold OMA.R_oeis_a389507_R1.H1
  intro ε hneg hpos
  exact absurd hneg (not_lt.mpr hpos.le)
