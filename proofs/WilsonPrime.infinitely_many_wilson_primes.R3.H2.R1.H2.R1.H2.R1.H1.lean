import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R3_H2_R1_H2_R1_H2_R1

-- Step WilsonPrime.infinitely_many_wilson_primes.R3.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/WilsonPrime.infinitely_many_wilson_primes.R3.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro L h1 h2
  exact absurd h1 h2
