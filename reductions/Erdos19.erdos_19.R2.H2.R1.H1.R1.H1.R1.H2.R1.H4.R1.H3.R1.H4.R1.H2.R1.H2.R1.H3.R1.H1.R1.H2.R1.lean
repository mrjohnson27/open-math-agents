import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-! Split the non-1060 fourth-mask case by the fourth mask of the normalized tail. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

open private Case outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def MidPrefix (tail : List Nat) : Prop :=
  outsideCount tail = 0 ∧ tail.getD 1 0 = 2054 ∧ tail.getD 3 0 ≠ 1060

def H1 : Prop := Case (fun tail => MidPrefix tail ∧ 1060 < tail.getD 3 0)

def H2 : Prop := Case (fun tail => MidPrefix tail ∧ tail.getD 3 0 = 1057)

def H3 : Prop := Case (fun tail => MidPrefix tail ∧ tail.getD 3 0 < 1060 ∧ tail.getD 3 0 ≠ 1057)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 tail hs hm hc
  by_cases hhi : 1060 < tail.getD 3 0
  · exact h1 tail hs hm ⟨hc, hhi⟩
  · by_cases hmid : tail.getD 3 0 = 1057
    · exact h2 tail hs hm ⟨hc, hmid⟩
    · exact h3 tail hs hm ⟨hc, by have := hc.2.2; omega, hmid⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
