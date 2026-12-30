import OMAReductions.R_oeis_a066426_R2_H2_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a066426_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro o _ hi _ _ _ large
  rcases large with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · have hl : 1000 ≤ 10 ^ 1263 :=
      Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 3 ≤ 1263)
    exact absurd (hl.trans (h.le.trans hi)) (by decide)
  · have hl : 1000 ≤ 10 ^ 1752 :=
      Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 3 ≤ 1752)
    exact absurd (hl.trans (h.le.trans hi)) (by decide)
