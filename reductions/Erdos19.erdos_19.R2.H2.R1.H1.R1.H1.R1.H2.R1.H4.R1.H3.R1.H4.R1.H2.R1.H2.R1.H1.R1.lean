import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

/-! Split the pentad-meeting quad by the number of triples disjoint from the pentad. -/
namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1

open E19OnePentadCore
open private Shape Maximal PaintCertificate Shape.lo Shape.hi Shape.noQuad from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

private def outsideCount (tail : List Nat) : Nat :=
  tail.countP (fun a => a < 128)

private def Case (P : List Nat → Prop) : Prop :=
  ∀ tail, Shape ([3968,2160] ++ tail) → Maximal ([3968,2160] ++ tail) →
    P tail → PaintCertificate (2160 :: tail)

/-- Every triple meets the pentad. -/
def H1 : Prop := Case (fun tail => outsideCount tail = 0)

/-- Seven triples include one disjoint from the pentad. -/
def H2 : Prop := Case (fun tail => outsideCount tail = 1 ∧ tail.length = 7)

/-- Eight triples include one disjoint from the pentad. -/
def H3 : Prop := Case (fun tail => outsideCount tail = 1 ∧ tail.length = 8)

/-- At least two triples are disjoint from the pentad. -/
def H4 : Prop := Case (fun tail => 2 ≤ outsideCount tail)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h0 h7 h8 h2 tail hs hm
  by_cases hz : outsideCount tail = 0
  · exact h0 tail hs hm hz
  by_cases ho : outsideCount tail = 1
  · have hlo := Shape.lo hs
    have hhi := Shape.hi hs
    have hne : ([3968,2160] ++ tail).length ≠ 11 := by
      intro he
      exact Shape.noQuad hs he 2160 (by simp) (by decide)
    simp only [List.cons_append, List.nil_append, List.length_cons] at hlo hhi hne
    by_cases hlen : tail.length = 7
    · exact h7 tail hs hm ⟨ho, hlen⟩
    · exact h8 tail hs hm ⟨ho, by omega⟩
  · exact h2 tail hs hm (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
