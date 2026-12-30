import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-! Split the branch with no outside triples by its normalized prefix.
The largest second entry is split further by the fourth and fifth entries. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1

open private Case outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop := Case (fun tail =>
  outsideCount tail = 0 ∧ tail.getD 1 0 ≠ 2054)

def H2 : Prop := Case (fun tail =>
  outsideCount tail = 0 ∧ tail.getD 1 0 = 2054 ∧ tail.getD 3 0 ≠ 1060)

def H3 : Prop := Case (fun tail =>
  outsideCount tail = 0 ∧ tail.getD 1 0 = 2054 ∧ tail.getD 3 0 = 1060 ∧ 584 ≤ tail.getD 4 0)

def H4 : Prop := Case (fun tail =>
  outsideCount tail = 0 ∧ tail.getD 1 0 = 2054 ∧ tail.getD 3 0 = 1060 ∧ tail.getD 4 0 < 584)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 tail hs hm hc
  by_cases hsecond : tail.getD 1 0 = 2054
  · by_cases hfourth : tail.getD 3 0 = 1060
    · by_cases hfifth : 584 ≤ tail.getD 4 0
      · exact h3 tail hs hm ⟨hc, hsecond, hfourth, hfifth⟩
      · exact h4 tail hs hm ⟨hc, hsecond, hfourth, Nat.lt_of_not_ge hfifth⟩
    · exact h2 tail hs hm ⟨hc, hsecond, hfourth⟩
  · exact h1 tail hs hm ⟨hc, hsecond⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
