import OMAReductions.R_oeis_a092938_R1_H1_R1_H2_R1_H2_R1

-- Proof oeis-a092938.R1.H1.R1.H2.R1.H2.R1.H1:
-- Vacuous: the hypotheses assert both k ≤ 600 and 2 * 10^18 < 6 * k + 1.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a092938_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k _ hle hgt _ _
  omega
