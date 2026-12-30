import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-! Split the non-six-colorable degree-seven leaf into seven-coloring of large blocks and seven-color absorption. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1

open private Point Block Space large pairDegree QuadFrame QuadCore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

private abbrev Proper {S : Space} {k : ℕ} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H1 : Prop :=
  ∀ (L : Space), QuadFrame L → ∃ c : large L → Fin 7, Proper c

def H2 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∀ v, pairDegree M v ≤ 7) → (∃ v, pairDegree M v = 7) →
    (¬ ∃ c : large M → Fin 6, Proper c) →
    (∃ c : large L → Fin 7, Proper c) →
    ∃ p : M → Fin 12, Proper p

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 L M hL hM hd h7 hno6
  exact h2 L M hL hM hd h7 hno6 (h1 L hL)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
