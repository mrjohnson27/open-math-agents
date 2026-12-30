import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1

/-! Split high-degree quad core by max pair degree eight versus nine and six-colorability of large blocks. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1

open private Point Block Space large pairDegree QuadFrame QuadCore QuadCore.upper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

private abbrev Proper {S : Space} {k : ℕ} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H1 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∀ v, pairDegree M v ≤ 8) →
    (∃ c : large M → Fin 6, Proper c) →
    ∃ p : M → Fin 12, Proper p

def H2 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∀ v, pairDegree M v ≤ 8) →
    (¬ ∃ c : large M → Fin 6, Proper c) →
    (∃ c : large L → Fin 7, Proper c) →
    ∃ p : M → Fin 12, Proper p

def H3 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∃ x : Point, pairDegree M x = 9) →
    (∃ c : large M → Fin 6, Proper c) →
    (∃ c : large L → Fin 7, Proper c) →
    ∃ p : M → Fin 12, Proper p

def H4 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∃ x : Point, pairDegree M x = 9) →
    (¬ ∃ c : large M → Fin 6, Proper c) →
    (∃ c : large L → Fin 7, Proper c) →
    ∃ p : M → Fin 12, Proper p

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 L M hL hM _ h7
  by_cases h9 : ∃ x : Point, pairDegree M x = 9
  · by_cases h6 : ∃ c : large M → Fin 6, Proper c
    · exact h3 L M hL hM h9 h6 h7
    · exact h4 L M hL hM h9 h6 h7
  · have h8 : ∀ v, pairDegree M v ≤ 8 := by
      intro v
      have hu := QuadCore.upper hM v
      have hne : pairDegree M v ≠ 9 := fun h => h9 ⟨v, h⟩
      omega
    by_cases h6 : ∃ c : large M → Fin 6, Proper c
    · exact h1 L M hL hM h8 h6
    · exact h2 L M hL hM h8 h6 h7

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
