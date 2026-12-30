import OMAReductions.R_Erdos554_erdos_554_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos554_erdos_554_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
    repeat intro _
    exfalso
    try simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    first
    | omega
    | linarith
    | simp_all
    | norm_num at *
