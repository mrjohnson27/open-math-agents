import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

-- Scott Patterson with OpenAI Codex. Partition the free supports by
-- agreement at reflected pairs. Reflection preserves each part.
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1

def H1 : Prop :=
  ∀ A : Finset (Fin 18), A.card = 12 → ((0 : Fin 18) ∈ A ↔ (17 : Fin 18) ∈ A) → ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A) → ∀ R B : ℕ,
    144000000 ≤ R → R ≤ 563000000 → 1219*R ≤ 200*B → 200*B ≤ 2181*R →
    ∃ c : Fin 18 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 149448499200) ∧
      (∑ i ∈ A, c i)=R ∧ (∑ i ∈ A, i.val*c i)=B

def H2 : Prop :=
  ∀ A : Finset (Fin 18), A.card = 12 → ((0 : Fin 18) ∈ A ↔ (17 : Fin 18) ∈ A) → ¬ ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A) → ∀ R B : ℕ,
    144000000 ≤ R → R ≤ 563000000 → 1219*R ≤ 200*B → 200*B ≤ 2181*R →
    ∃ c : Fin 18 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 149448499200) ∧
      (∑ i ∈ A, c i)=R ∧ (∑ i ∈ A, i.val*c i)=B

def H3 : Prop :=
  ∀ A : Finset (Fin 18), A.card = 12 → ¬ ((0 : Fin 18) ∈ A ↔ (17 : Fin 18) ∈ A) → ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A) → ∀ R B : ℕ,
    144000000 ≤ R → R ≤ 563000000 → 1219*R ≤ 200*B → 200*B ≤ 2181*R →
    ∃ c : Fin 18 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 149448499200) ∧
      (∑ i ∈ A, c i)=R ∧ (∑ i ∈ A, i.val*c i)=B

def H4 : Prop :=
  ∀ A : Finset (Fin 18), A.card = 12 → ¬ ((0 : Fin 18) ∈ A ↔ (17 : Fin 18) ∈ A) → ¬ ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A) → ∀ R B : ℕ,
    144000000 ≤ R → R ≤ 563000000 → 1219*R ≤ 200*B → 200*B ≤ 2181*R →
    ∃ c : Fin 18 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 149448499200) ∧
      (∑ i ∈ A, c i)=R ∧ (∑ i ∈ A, i.val*c i)=B

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3.H2 := by
  intro h1 h2 h3 h4 A ha
  by_cases x : ((0 : Fin 18) ∈ A ↔ (17 : Fin 18) ∈ A)
  · by_cases y : ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A)
    · exact h1 A ha x y
    exact h2 A ha x y
  by_cases y : ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A)
  · exact h3 A ha x y
  exact h4 A ha x y
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1
