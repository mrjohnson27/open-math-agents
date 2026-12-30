import OMAReductions.R_oeis_a025064_R1_H1_R2_H1_R1_H2_R1

-- Proof oeis-a025064.R1.H1.R2.H1.R1.H2.R1.H1:
-- Vacuous: the hypotheses assert both q ≤ 600 and 924 < q.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a025064_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro q _ hle _ hgt _
  omega
