import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-! Split the low fifth-mask case by the sixth mask of the normalized tail. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1

open private Case outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def LowPrefix (tail : List Nat) : Prop :=
  outsideCount tail = 0 ∧ tail.getD 1 0 = 2054 ∧ tail.getD 3 0 = 1060 ∧ tail.getD 4 0 < 584

def H1 : Prop := Case (fun tail => LowPrefix tail ∧ 522 ≤ tail.getD 5 0)

def H2 : Prop := Case (fun tail => LowPrefix tail ∧ tail.getD 5 0 < 522)

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2 tail hs hm hc
  by_cases hb : 522 ≤ tail.getD 5 0
  · exact h1 tail hs hm ⟨hc, hb⟩
  · exact h2 tail hs hm ⟨hc, Nat.lt_of_not_ge hb⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
