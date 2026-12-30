import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-! Split the branch with two outside triples by length and an initial block. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

open private Case outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
open private Shape.lo Shape.hi from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop := Case (fun tail => outsideCount tail = 2 ∧ tail.length = 7)

def H2 : Prop := Case (fun tail => outsideCount tail = 2 ∧ tail.length = 8)

def H3 : Prop := Case
  (fun tail => outsideCount tail = 2 ∧ tail.length = 9 ∧ tail[1]?.getD 0 = 2054)

def H4 : Prop := Case
  (fun tail => outsideCount tail = 2 ∧ tail.length = 9 ∧ tail[1]?.getD 0 ≠ 2054)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h7 h8 ha hb tail hs hm hout
  have hlo := Shape.lo hs
  have hhi := Shape.hi hs
  simp only [List.length_append, List.length_cons, List.length_nil] at hlo hhi
  by_cases e7 : tail.length = 7
  · exact h7 tail hs hm ⟨hout, e7⟩
  by_cases e8 : tail.length = 8
  · exact h8 tail hs hm ⟨hout, e8⟩
  have e9 : tail.length = 9 := by omega
  by_cases ea : tail[1]?.getD 0 = 2054
  · exact ha tail hs hm ⟨hout, e9, ea⟩
  · exact hb tail hs hm ⟨hout, e9, ea⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
