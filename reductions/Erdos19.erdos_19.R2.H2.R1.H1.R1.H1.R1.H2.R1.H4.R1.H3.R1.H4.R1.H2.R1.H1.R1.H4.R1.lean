import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-! Split the degree-eight-or-nine leaf into seven-coloring of large blocks and high-degree absorption. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1

open private Point Block Space large pairDegree QuadFrame QuadCore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

private abbrev Proper {S : Space} {k : ℕ} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H1 : Prop :=
  ∀ (L : Space), QuadFrame L → ∃ c : large L → Fin 7, Proper c

def H2 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∃ x : Point, 8 ≤ pairDegree M x ∧
      ∃ b ∈ large L, x ∈ b ∧
        (∀ a ∈ large L, x ∈ a → a = b) ∧ pairDegree L x + b.card = 12) →
    (∃ c : large L → Fin 7, Proper c) →
    ∃ p : M → Fin 12, Proper p

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 L M hL hM hx
  exact h2 L M hL hM hx (h1 L hL)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
