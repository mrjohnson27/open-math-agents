import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step WieferichPrime.infinite_isWieferichPrimeBase.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/WieferichPrime.infinite_isWieferichPrimeBase.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a h1 h2
  exact absurd h1 h2
