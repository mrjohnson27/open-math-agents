import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-! Partition the one-outside-triple branch by the fourth entry of the tail. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

open private Case outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def group (tail : List Nat) : Nat :=
  let a := tail[3]?.getD 0
  if ([266, 276, 304, 324, 1060] : List Nat).contains a then 0
  else if ([290, 548, 584] : List Nat).contains a then 1
  else if ([518, 524, 545, 546, 552, 560, 577, 580, 1057] : List Nat).contains a then 2
  else 3

/-- The first group of fourth-entry masks. -/
def H1 : Prop := Case (fun tail => outsideCount tail = 1 ∧ group tail = 0)

/-- The second group of fourth-entry masks. -/
def H2 : Prop := Case (fun tail => outsideCount tail = 1 ∧ group tail = 1)

/-- The third group of fourth-entry masks. -/
def H3 : Prop := Case (fun tail => outsideCount tail = 1 ∧ group tail = 2)

/-- The remaining fourth-entry masks. -/
def H4 : Prop := Case (fun tail => outsideCount tail = 1 ∧ group tail = 3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 tail hs hm hc
  by_cases ha : group tail = 0
  · exact h1 tail hs hm ⟨hc, ha⟩
  by_cases hb : group tail = 1
  · exact h2 tail hs hm ⟨hc, hb⟩
  by_cases hd : group tail = 2
  · exact h3 tail hs hm ⟨hc, hd⟩
  have hg : group tail ≤ 3 := by
    dsimp only [group]
    split <;> try decide
    split <;> try decide
    split <;> decide
  have hlast : group tail = 3 := by omega
  exact h4 tail hs hm ⟨hc, hlast⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
