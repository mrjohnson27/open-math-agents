import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-! Reduction splitting H3 (13 <= |T| <= 14, |R| <= 4) into 4 leaves:
1. H1: |T| = 14, |R| <= 4
2. H2: |T| = 13, |R| = 4
3. H3: |T| = 13, |R| <= 3, not (|R| = 3 and r2 = 2)
4. H4: |T| = 13, |R| = 3, r2 = 2 -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1

open E19NineStar

/-- Unique degree-1 packing at |T| = 14, |R| <= 4. -/
def H1 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → T.card = 14 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 4 →
  SaturatedRecovery T

/-- Unique degree-1 packing at |T| = 13, |R| = 4. -/
def H2 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → T.card = 13 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card = 4 →
  SaturatedRecovery T

/-- Unique degree-1 packing at |T| = 13, |R| <= 3, excluding (|R| = 3, r2 = 2). -/
def H3 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → T.card = 13 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 3 →
  ¬ ((univ.filter fun y => y ≠ x ∧ d T y = 2).card = 3 ∧
    ((univ.filter fun y => y ≠ x ∧ d T y = 2).filter fun y => ∀ t ∈ T, ¬ (x ∈ t ∧ y ∈ t)).card = 2) →
  SaturatedRecovery T

/-- Unique degree-1 packing at |T| = 13, |R| = 3, r2 = 2. -/
def H4 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → T.card = 13 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card = 3 →
  ((univ.filter fun y => y ≠ x ∧ d T y = 2).filter fun y => ∀ t ∈ T, ¬ (x ∈ t ∧ y ∈ t)).card = 2 →
  SaturatedRecovery T

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 T hT x hx huniq h13 h14 hR4
  by_cases heq14 : T.card = 14
  · exact h1 T hT x hx huniq heq14 hR4
  · have heq13 : T.card = 13 := by omega
    by_cases hR4eq : (univ.filter fun y => y ≠ x ∧ d T y = 2).card = 4
    · exact h2 T hT x hx huniq heq13 hR4eq
    · have hR3le : (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 3 := by omega
      by_cases h12 : (univ.filter fun y => y ≠ x ∧ d T y = 2).card = 3 ∧
          ((univ.filter fun y => y ≠ x ∧ d T y = 2).filter fun y => ∀ t ∈ T, ¬ (x ∈ t ∧ y ∈ t)).card = 2
      · exact h4 T hT x hx huniq heq13 h12.1 h12.2
      · exact h3 T hT x hx huniq heq13 hR3le h12

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
