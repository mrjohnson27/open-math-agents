import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R2
-- Scott Patterson with OpenAI Codex. Split by total mass.
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R2_H1_R1
def H1 : Prop :=
  ∀ D a b : ℕ, 256 ≤ a+b → a+b < 1804 → 0 < D → 2 ≤ D → D ≤ 17 → D ≤ 256 →
    128 ≤ a → a ≤ 3300 → 128 ≤ b → b ≤ 3300 → a+b ≤ 3429 →
    (a+b-260)*D ≤ 12680 → ∀ h : ℤ, -(D : ℤ) ≤ 2*h → 2*h ≤ D →
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ 2540624486400) ∧ (0 < x ∧ x ∣ 2540624486400) ∧
      (0 < v ∧ v ∣ 2540624486400) ∧ (0 < y ∧ y ∣ 2540624486400) ∧ u+x+v+y = a+b ∧
      ((D*(v+y)+x+y : ℕ) : ℤ) = ((D*b+(a+b)/2 : ℕ) : ℤ)+h

def H2 : Prop :=
  ∀ D a b : ℕ, 1804 ≤ a+b → a+b < 3430 → 0 < D → 2 ≤ D → D ≤ 17 → D ≤ 256 →
    128 ≤ a → a ≤ 3300 → 128 ≤ b → b ≤ 3300 → a+b ≤ 3429 →
    (a+b-260)*D ≤ 12680 → ∀ h : ℤ, -(D : ℤ) ≤ 2*h → 2*h ≤ D →
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ 2540624486400) ∧ (0 < x ∧ x ∣ 2540624486400) ∧
      (0 < v ∧ v ∣ 2540624486400) ∧ (0 < y ∧ y ∣ 2540624486400) ∧ u+x+v+y = a+b ∧
      ((D*(v+y)+x+y : ℕ) : ℤ) = ((D*b+(a+b)/2 : ℕ) : ℤ)+h

theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 D a b lo hi
  by_cases e1 : a+b < 1804
  · exact h1 D a b (by omega) e1
  exact h2 D a b (by omega) hi
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R2_H1_R1
