import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

/-! Split the triple branch by the number of triples disjoint from the pentad. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

open private Shape Maximal PaintCertificate from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

private def outsideCount (tail : List Nat) : Nat :=
  tail.countP (fun a => a < 128)

private def Case (P : List Nat → Prop) : Prop :=
  ∀ tail, Shape ([3968,2144] ++ tail) → Maximal ([3968,2144] ++ tail) →
    P tail → PaintCertificate (2144 :: tail)

/-- Every triple meets the pentad. -/
def H1 : Prop := Case (fun tail => outsideCount tail = 0)

/-- One triple is disjoint from the pentad. -/
def H2 : Prop := Case (fun tail => outsideCount tail = 1)

/-- Two triples are disjoint from the pentad. -/
def H3 : Prop := Case (fun tail => outsideCount tail = 2)

/-- At least three triples are disjoint from the pentad. -/
def H4 : Prop := Case (fun tail => 3 ≤ outsideCount tail)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h0 h1 h2 h3 tail hs hm
  by_cases hz : outsideCount tail = 0
  · exact h0 tail hs hm hz
  by_cases ho : outsideCount tail = 1
  · exact h1 tail hs hm ho
  by_cases ht : outsideCount tail = 2
  · exact h2 tail hs hm ht
  exact h3 tail hs hm (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
