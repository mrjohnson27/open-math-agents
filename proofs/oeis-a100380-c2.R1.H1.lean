import OMAReductions.R_oeis_a100380_c2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a100380_c2_R1.H1 := by
  unfold OMA.R_oeis_a100380_c2_R1.H1
  intro q hq_even hq_prime
  rcases hq_prime.eq_two_or_odd with rfl | hodd
  · refine ⟨0, 3, by norm_num, Or.inl ?_⟩
    simp [OMA.S_oeis_a100380_c2.primePrimorial]
  · omega
