import OMAReductions.R_g_lpn_polynomial_time_R1
import Mathlib

-- Target step: g-lpn-polynomial-time.R1.H1 (OMA.R_g_lpn_polynomial_time_R1.H1)
theorem OMA.solution : OMA.R_g_lpn_polynomial_time_R1.H1 := by
  unfold OMA.R_g_lpn_polynomial_time_R1.H1
  intro η hneg hpos _
  exact absurd (lt_trans hneg hpos) (lt_irrefl η)
