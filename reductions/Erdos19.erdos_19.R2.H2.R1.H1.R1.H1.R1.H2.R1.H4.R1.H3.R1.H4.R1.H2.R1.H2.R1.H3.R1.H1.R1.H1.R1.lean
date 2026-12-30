import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-! Split the non-2054 second-mask case by the second, third, and fourth masks of the normalized tail. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open private Case outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def AltPrefix (tail : List Nat) : Prop :=
  outsideCount tail = 0 ∧ tail.getD 1 0 ≠ 2054

def H1 : Prop := Case (fun tail =>
  AltPrefix tail ∧ tail.getD 1 0 = 1104 ∧ tail.getD 2 0 = 1060 ∧ tail.getD 3 0 = 584)

def H2 : Prop := Case (fun tail =>
  AltPrefix tail ∧ tail.getD 1 0 = 1104 ∧ tail.getD 2 0 = 1060 ∧ tail.getD 3 0 ≠ 584)

def H3 : Prop := Case (fun tail =>
  AltPrefix tail ∧ tail.getD 1 0 = 1104 ∧ tail.getD 2 0 ≠ 1060)

def H4 : Prop := Case (fun tail =>
  AltPrefix tail ∧ tail.getD 1 0 ≠ 1104)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 tail hs hm hc
  by_cases h1104 : tail.getD 1 0 = 1104
  · by_cases h1060 : tail.getD 2 0 = 1060
    · by_cases h584 : tail.getD 3 0 = 584
      · exact h1 tail hs hm ⟨hc, h1104, h1060, h584⟩
      · exact h2 tail hs hm ⟨hc, h1104, h1060, h584⟩
    · exact h3 tail hs hm ⟨hc, h1104, h1060⟩
  · exact h4 tail hs hm ⟨hc, h1104⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
