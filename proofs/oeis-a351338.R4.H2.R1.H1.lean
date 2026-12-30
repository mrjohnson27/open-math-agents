import OMAReductions.R_oeis_a351338_R4_H2_R1

theorem OMA.solution : OMA.R_oeis_a351338_R4_H2_R1.H1 := by
  unfold OMA.R_oeis_a351338_R4_H2_R1.H1
  intro n hn hr
  interval_cases n <;> (try omega)
  · exact ⟨4, 2, 5, 4, by norm_num⟩
  · exact ⟨1, 2, 2, 1, by norm_num⟩
  · exact ⟨10, 8, 8, 1, by norm_num⟩
  · exact ⟨22, 14, 20, 4, by norm_num⟩
  · exact ⟨127, 41, 128, 49, by norm_num⟩
  · exact ⟨97, 77, 77, 7, by norm_num⟩
  · exact ⟨13, 8, 14, 10, by norm_num⟩
  · exact ⟨4, 2, 5, 1, by norm_num⟩
  · exact ⟨22, 2, 26, 19, by norm_num⟩
  · exact ⟨139, 50, 137, 22, by norm_num⟩
  · exact ⟨22, 14, 20, 1, by norm_num⟩
  · exact ⟨28, 17, 32, 25, by norm_num⟩
  · exact ⟨7, 2, 8, 4, by norm_num⟩
  · exact ⟨4, 5, 5, 4, by norm_num⟩
  · exact ⟨1, 2, 5, 1, by norm_num⟩
  · exact ⟨37, 17, 44, 34, by norm_num⟩
  · exact ⟨19, 2, 20, 10, by norm_num⟩
  · exact ⟨37, 20, 35, 4, by norm_num⟩
  · exact ⟨22, 14, 23, 16, by norm_num⟩
  · exact ⟨7, 2, 8, 1, by norm_num⟩
  · exact ⟨4, 5, 5, 1, by norm_num⟩
  · exact ⟨22, 5, 26, 19, by norm_num⟩
  · exact ⟨31, 14, 35, 25, by norm_num⟩
  · exact ⟨13, 2, 14, 7, by norm_num⟩
  · exact ⟨37, 20, 35, 1, by norm_num⟩
  · exact ⟨7, 5, 8, 4, by norm_num⟩
  · exact ⟨49, 32, 44, 4, by norm_num⟩
  · exact ⟨1, 5, 5, 1, by norm_num⟩
  · exact ⟨46, 32, 41, 16, by norm_num⟩
  · exact ⟨19, 5, 20, 10, by norm_num⟩
  · exact ⟨10, 2, 11, 4, by norm_num⟩
  · exact ⟨202, 137, 179, 40, by norm_num⟩
  · exact ⟨7, 5, 8, 1, by norm_num⟩
