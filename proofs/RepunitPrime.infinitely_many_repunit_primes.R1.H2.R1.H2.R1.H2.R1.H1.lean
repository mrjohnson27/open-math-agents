import OMAReductions.R_RepunitPrime_infinitely_many_repunit_primes_R1_H2_R1_H2_R1_H2_R1

-- Credit: @thatoneguy006
-- This branch of @adavidzh's repeated parity split assumes both sides.
-- It gives no counting bound for any admissible m.
theorem OMA.solution : OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m he ho
  exact (ho he).elim
