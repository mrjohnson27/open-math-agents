import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-! Split the length-eight tails with two outside triples by their first four masks. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

open private Case outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def prefixKey (tail : List Nat) : Nat :=
  (tail.take 4).foldl (fun key mask => 4096 * key + mask) 0

def H1 : Prop := Case (fun tail =>
  (outsideCount tail = 2 ∧ tail.length = 8) ∧ prefixKey tail ≤ 142405282062913)

def H2 : Prop := Case (fun tail =>
  (outsideCount tail = 2 ∧ tail.length = 8) ∧
    142405282062913 < prefixKey tail ∧ prefixKey tail ≤ 142405282185776)

def H3 : Prop := Case (fun tail =>
  (outsideCount tail = 2 ∧ tail.length = 8) ∧
    142405282185776 < prefixKey tail ∧ prefixKey tail ≤ 142405282202184)

def H4 : Prop := Case (fun tail =>
  (outsideCount tail = 2 ∧ tail.length = 8) ∧ 142405282202184 < prefixKey tail)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h₁ h₂ h₃ h₄ tail hs hm ht
  by_cases e₁ : prefixKey tail ≤ 142405282062913
  · exact h₁ tail hs hm ⟨ht, e₁⟩
  by_cases e₂ : prefixKey tail ≤ 142405282185776
  · exact h₂ tail hs hm ⟨ht, Nat.lt_of_not_ge e₁, e₂⟩
  by_cases e₃ : prefixKey tail ≤ 142405282202184
  · exact h₃ tail hs hm ⟨ht, Nat.lt_of_not_ge e₂, e₃⟩
  exact h₄ tail hs hm ⟨ht, Nat.lt_of_not_ge e₃⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
