import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-! Reduction splitting H4.R1.H3.R1.H4.R1.H2.R1.H3 (two degree-1 vertices, |T| = 13) into 3 leaves:
1. H1: contains a 12-triple subsystem on at most 9 points (AG(2,3))
2. H2: no AG(2,3) subsystem, and |{v | d T v <= 2}| != 3
3. H3: no AG(2,3) subsystem, and |{v | d T v <= 2}| = 3 -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1

open E19NineStar

/-- Two degree-1 vertices at |T| = 13 containing an AG(2,3) 12-triple subsystem on at most 9 points. -/
def H1 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  T.card = 13 → (∃ H ⊆ T, H.card = 12 ∧ (H.biUnion id).card ≤ 9) → SaturatedRecovery T

/-- Two degree-1 vertices at |T| = 13 with no AG(2,3) subsystem and |{v | d T v <= 2}| != 3. -/
def H2 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  T.card = 13 → (¬ ∃ H ⊆ T, H.card = 12 ∧ (H.biUnion id).card ≤ 9) →
  (univ.filter fun v => d T v ≤ 2).card ≠ 3 → SaturatedRecovery T

/-- Two degree-1 vertices at |T| = 13 with no AG(2,3) subsystem and |{v | d T v <= 2}| = 3. -/
def H3 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  T.card = 13 → (¬ ∃ H ⊆ T, H.card = 12 ∧ (H.biUnion id).card ≤ 9) →
  (univ.filter fun v => d T v ≤ 2).card = 3 → SaturatedRecovery T

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 T hT x y hyx hx hy h13
  by_cases hag : ∃ H ⊆ T, H.card = 12 ∧ (H.biUnion id).card ≤ 9
  · exact h1 T hT x y hyx hx hy h13 hag
  · by_cases hL3 : (univ.filter fun v => d T v ≤ 2).card = 3
    · exact h3 T hT x y hyx hx hy h13 hag hL3
    · exact h2 T hT x y hyx hx hy h13 hag hL3

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
