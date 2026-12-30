import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Evaluate the moment test at each block's mean degree. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a t
  let x i := t i / a i
  have h (i : Fin 3 × Fin 3) : x i * t i = a i * (x i)^2 := by
    dsimp only [x]
    by_cases hz : a i = 0
    · simp [hz]
    · field_simp
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    change 2*x i*t i-(x i)^2*a i = a i*(x i)^2
    linear_combination 2 * h i
  · apply Finset.sum_congr rfl
    intro i _
    change 3*(x i)^2*t i-2*(x i)^3*a i = a i*(x i)^3
    linear_combination 3 * x i * h i
