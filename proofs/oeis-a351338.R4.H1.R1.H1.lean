import OMAReductions.R_oeis_a351338_R4_H1_R1

theorem OMA.solution : OMA.R_oeis_a351338_R4_H1_R1.H1 := by
  unfold OMA.R_oeis_a351338_R4_H1_R1.H1
  intro n hn hr
  interval_cases n <;> (try omega)
  · exact ⟨11, 7, 10, 2, by norm_num⟩
  · exact ⟨35, 16, 34, 8, by norm_num⟩
  · exact ⟨14, 1, 16, 11, by norm_num⟩
  · exact ⟨44, 31, 52, 44, by norm_num⟩
  · exact ⟨8, 4, 10, 8, by norm_num⟩
  · exact ⟨2, 1, 4, 2, by norm_num⟩
  · exact ⟨17, 10, 16, 5, by norm_num⟩
  · exact ⟨20, 16, 16, 5, by norm_num⟩
  · exact ⟨53, 34, 49, 20, by norm_num⟩
  · exact ⟨14, 4, 16, 11, by norm_num⟩
  · exact ⟨5, 1, 7, 5, by norm_num⟩
  · exact ⟨44, 16, 55, 44, by norm_num⟩
  · exact ⟨2, 4, 4, 2, by norm_num⟩
  · exact ⟨26, 13, 25, 5, by norm_num⟩
  · exact ⟨143, 37, 169, 125, by norm_num⟩
  · exact ⟨86, 1, 103, 77, by norm_num⟩
  · exact ⟨56, 1, 67, 50, by norm_num⟩
  · exact ⟨5, 4, 7, 5, by norm_num⟩
  · exact ⟨8, 7, 7, 2, by norm_num⟩
  · exact ⟨17, 10, 16, 2, by norm_num⟩
  · exact ⟨20, 16, 16, 2, by norm_num⟩
  · exact ⟨86, 49, 82, 32, by norm_num⟩
  · exact ⟨17, 10, 19, 14, by norm_num⟩
  · exact ⟨5, 1, 7, 2, by norm_num⟩
  · exact ⟨23, 19, 19, 11, by norm_num⟩
  · exact ⟨50, 13, 52, 26, by norm_num⟩
  · exact ⟨26, 13, 25, 2, by norm_num⟩
  · exact ⟨20, 7, 22, 14, by norm_num⟩
  · exact ⟨44, 28, 40, 8, by norm_num⟩
  · exact ⟨53, 7, 55, 26, by norm_num⟩
  · exact ⟨5, 4, 7, 2, by norm_num⟩
  · exact ⟨68, 28, 67, 20, by norm_num⟩
  · exact ⟨53, 40, 46, 23, by norm_num⟩
