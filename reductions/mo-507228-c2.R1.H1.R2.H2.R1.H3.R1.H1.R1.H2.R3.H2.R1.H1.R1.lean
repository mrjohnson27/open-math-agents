import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

-- Scott Patterson with OpenAI Codex. A further partition of the given
-- support class by agreement at additional reflected positions.
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ A : Finset (Fin 18), A.card = 12 → ((0 : Fin 18) ∈ A ↔ (17 : Fin 18) ∈ A) → ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A) → ((2 : Fin 18) ∈ A ↔ (15 : Fin 18) ∈ A) → ∀ R B : ℕ,
    144000000 ≤ R → R ≤ 563000000 → 1219*R ≤ 200*B → 200*B ≤ 2181*R →
    ∃ c : Fin 18 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 149448499200) ∧
      (∑ i ∈ A, c i)=R ∧ (∑ i ∈ A, i.val*c i)=B

def H2 : Prop :=
  ∀ A : Finset (Fin 18), A.card = 12 → ((0 : Fin 18) ∈ A ↔ (17 : Fin 18) ∈ A) → ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A) → ¬ ((2 : Fin 18) ∈ A ↔ (15 : Fin 18) ∈ A) → ∀ R B : ℕ,
    144000000 ≤ R → R ≤ 563000000 → 1219*R ≤ 200*B → 200*B ≤ 2181*R →
    ∃ c : Fin 18 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 149448499200) ∧
      (∑ i ∈ A, c i)=R ∧ (∑ i ∈ A, i.val*c i)=B

theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 A ha c0 c1
  by_cases q : ((2 : Fin 18) ∈ A ↔ (15 : Fin 18) ∈ A)
  · exact h1 A ha c0 c1 q
  exact h2 A ha c0 c1 q
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1_H1_R1
