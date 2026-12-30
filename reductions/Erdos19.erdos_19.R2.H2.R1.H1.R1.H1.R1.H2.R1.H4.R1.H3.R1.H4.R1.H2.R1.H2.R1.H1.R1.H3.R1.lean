import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1

open private Shape Maximal PaintCertificate Shape.lo Shape.hi Shape.noQuad from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
open private outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ tail, Shape ([3968, 2160] ++ tail) → Maximal ([3968, 2160] ++ tail) →
    (outsideCount tail = 1 ∧ tail.length = 8) → tail.take 3 = [2060, 1096, 1058] → PaintCertificate (2160 :: tail)

def H2 : Prop :=
  ∀ tail, Shape ([3968, 2160] ++ tail) → Maximal ([3968, 2160] ++ tail) →
    (outsideCount tail = 1 ∧ tail.length = 8) → tail.take 2 = [2060, 1096] ∧ tail.take 3 ≠ [2060, 1096, 1058] → PaintCertificate (2160 :: tail)

def H3 : Prop :=
  ∀ tail, Shape ([3968, 2160] ++ tail) → Maximal ([3968, 2160] ++ tail) →
    (outsideCount tail = 1 ∧ tail.length = 8) → tail.take 2 = [1096, 1060] → PaintCertificate (2160 :: tail)

def H4 : Prop :=
  ∀ tail, Shape ([3968, 2160] ++ tail) → Maximal ([3968, 2160] ++ tail) →
    (outsideCount tail = 1 ∧ tail.length = 8) → tail.take 2 ≠ [2060, 1096] ∧ tail.take 2 ≠ [1096, 1060] → PaintCertificate (2160 :: tail)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 tail hs hm ho
  by_cases ha : tail.take 2 = [2060, 1096]
  · by_cases hb : tail.take 3 = [2060, 1096, 1058]
    · exact h1 tail hs hm ho hb
    · exact h2 tail hs hm ho ⟨ha, hb⟩
  · by_cases hc : tail.take 2 = [1096, 1060]
    · exact h3 tail hs hm ho hc
    · exact h4 tail hs hm ho ⟨ha, hc⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
