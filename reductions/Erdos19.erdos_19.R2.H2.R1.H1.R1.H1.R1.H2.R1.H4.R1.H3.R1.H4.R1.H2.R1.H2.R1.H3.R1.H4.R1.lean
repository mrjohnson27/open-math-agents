import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-! Split the configurations with at least three outside triples by the
first four masks of the normalized tail. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1

open private Case outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def prefixKey (tail : List Nat) : Nat :=
  (tail.take 4).foldl (fun key mask => 4096 * key + mask) 0

/-- The first interval of prefix keys. -/
def H1 : Prop := Case (fun tail =>
  3 ≤ outsideCount tail ∧ prefixKey tail ≤ 142405280219458)

/-- The second interval of prefix keys. -/
def H2 : Prop := Case (fun tail =>
  3 ≤ outsideCount tail ∧ 142405280219458 < prefixKey tail ∧
    prefixKey tail ≤ 142405282062916)

/-- The third interval of prefix keys. -/
def H3 : Prop := Case (fun tail =>
  3 ≤ outsideCount tail ∧ 142405282062916 < prefixKey tail ∧
    prefixKey tail ≤ 142405282185800)

/-- The last interval of prefix keys. -/
def H4 : Prop := Case (fun tail =>
  3 ≤ outsideCount tail ∧ 142405282185800 < prefixKey tail)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h₁ h₂ h₃ h₄ tail hs hm hout
  by_cases hk₁ : prefixKey tail ≤ 142405280219458
  · exact h₁ tail hs hm ⟨hout, hk₁⟩
  by_cases hk₂ : prefixKey tail ≤ 142405282062916
  · exact h₂ tail hs hm ⟨hout, Nat.lt_of_not_ge hk₁, hk₂⟩
  by_cases hk₃ : prefixKey tail ≤ 142405282185800
  · exact h₃ tail hs hm ⟨hout, Nat.lt_of_not_ge hk₂, hk₃⟩
  exact h₄ tail hs hm ⟨hout, Nat.lt_of_not_ge hk₃⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
