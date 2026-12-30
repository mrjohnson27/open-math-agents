import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-! Reduction splitting H2 (7-clique or universal triple at 10 <= |T| <= 12) into 3 leaves:
1. H1: Fano 7-clique at |T| = 12
2. H2: Fano 7-clique at 10 <= |T| <= 11
3. H3: Universal triple at |T| = 12 -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1

open E19NineStar

/-- Unique degree-1 packing at |T| = 12, |R| <= 4 containing a 7-clique. -/
def H1 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → T.card = 12 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 4 →
  (∃ F ⊆ T, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) →
  SaturatedRecovery T

/-- Unique degree-1 packing at 10 <= |T| <= 11, |R| <= 4 containing a 7-clique. -/
def H2 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → 10 ≤ T.card → T.card ≤ 11 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 4 →
  (∃ F ⊆ T, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) →
  SaturatedRecovery T

/-- Unique degree-1 packing at |T| = 12, |R| <= 4 containing a universal triple. -/
def H3 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → T.card = 12 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 4 →
  (∃ b ∈ T, ∀ a ∈ T, (b ∩ a).Nonempty) →
  SaturatedRecovery T

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 T hT x hx huniq h10 h12 hR4 hcase
  rcases hcase with hF | ⟨h12eq, hb⟩
  · by_cases heq12 : T.card = 12
    · exact h1 T hT x hx huniq heq12 hR4 hF
    · exact h2 T hT x hx huniq h10 (by omega) hR4 hF
  · exact h3 T hT x hx huniq h12eq hR4 hb

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
