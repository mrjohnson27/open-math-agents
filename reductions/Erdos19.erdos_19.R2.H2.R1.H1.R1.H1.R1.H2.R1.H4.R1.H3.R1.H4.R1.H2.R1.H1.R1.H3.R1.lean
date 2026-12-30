import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-! Split the degree-seven quad leaf by six-colorability of the large blocks. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1

open private Point Block Space large pairDegree QuadFrame QuadCore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

private abbrev Proper {S : Space} {k : ℕ} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H1 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∀ v, pairDegree M v ≤ 7) → (∃ v, pairDegree M v = 7) →
    (∃ c : large M → Fin 6, Proper c) →
    ∃ p : M → Fin 12, Proper p

def H2 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∀ v, pairDegree M v ≤ 7) → (∃ v, pairDegree M v = 7) →
    (¬ ∃ c : large M → Fin 6, Proper c) →
    ∃ p : M → Fin 12, Proper p

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 L M hL hM hd h7
  by_cases h6 : ∃ c : large M → Fin 6, Proper c
  · exact h1 L M hL hM hd h7 h6
  · exact h2 L M hL hM hd h7 h6

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
