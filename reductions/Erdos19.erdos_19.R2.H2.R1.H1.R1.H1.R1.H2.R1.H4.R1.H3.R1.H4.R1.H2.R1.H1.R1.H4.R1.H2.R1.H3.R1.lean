import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-! Split the six-colorable degree-nine quad leaf by unique versus multiple degree-nine points and paired six-coloring. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

open private Point Block Space large pairDegree QuadFrame QuadCore QuadCore.upper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

private abbrev Proper {S : Space} {k : ℕ} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

private abbrev PairedSix (M : Space) : Prop :=
  ∃ c : large M → Fin 6, Proper c ∧
    ∀ i : Fin 6, ((large M).attach.filter fun A => c A = i).card ≤ 2

def H1 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∃ x : Point, pairDegree M x = 9 ∧ ∀ v : Point, v ≠ x → pairDegree M v ≤ 8) →
    PairedSix M →
    ∃ p : M → Fin 12, Proper p

def H2 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∃ x : Point, pairDegree M x = 9 ∧ ∀ v : Point, v ≠ x → pairDegree M v ≤ 8) →
    (∃ c : large M → Fin 6, Proper c) →
    ¬ PairedSix M →
    (∃ c : large L → Fin 7, Proper c) →
    ∃ p : M → Fin 12, Proper p

def H3 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c : large M → Fin 6, Proper c) →
    (∃ c : large L → Fin 7, Proper c) →
    ∃ p : M → Fin 12, Proper p

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 L M hL hM h9 h6 h7
  obtain ⟨x, hx⟩ := h9
  by_cases htwo : ∃ y : Point, y ≠ x ∧ pairDegree M y = 9
  · obtain ⟨y, hyx, hy⟩ := htwo
    exact h3 L M hL hM ⟨x, y, hyx.symm, hx, hy⟩ h6 h7
  · have huniq : ∀ v : Point, v ≠ x → pairDegree M v ≤ 8 := by
      intro v hvx
      have hu := QuadCore.upper hM v
      have hne : pairDegree M v ≠ 9 := fun h => htwo ⟨v, hvx, h⟩
      omega
    by_cases hp6 : PairedSix M
    · exact h1 L M hL hM ⟨x, hx, huniq⟩ hp6
    · exact h2 L M hL hM ⟨x, hx, huniq⟩ h6 hp6 h7

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
