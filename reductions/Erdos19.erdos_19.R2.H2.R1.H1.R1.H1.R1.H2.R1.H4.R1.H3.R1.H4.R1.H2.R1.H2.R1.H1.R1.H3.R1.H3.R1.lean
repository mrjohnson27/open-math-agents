import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

open private Shape Maximal PaintCertificate Shape.lo Shape.hi Shape.noQuad from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
open private outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ tail, Shape ([3968, 2160] ++ tail) → Maximal ([3968, 2160] ++ tail) →
    (outsideCount tail = 1 ∧ tail.length = 8) → tail.take 2 = [1096, 1060] ∧ 1027 ≤ tail[2]?.getD 0 → PaintCertificate (2160 :: tail)

def H2 : Prop :=
  ∀ tail, Shape ([3968, 2160] ++ tail) → Maximal ([3968, 2160] ++ tail) →
    (outsideCount tail = 1 ∧ tail.length = 8) → tail.take 2 = [1096, 1060] ∧ tail[2]?.getD 0 < 1027 → PaintCertificate (2160 :: tail)

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 tail hs hm ho hc
  by_cases hg : 1027 ≤ tail[2]?.getD 0
  · exact h1 tail hs hm ho ⟨hc, hg⟩
  · exact h2 tail hs hm ho ⟨hc, by omega⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
