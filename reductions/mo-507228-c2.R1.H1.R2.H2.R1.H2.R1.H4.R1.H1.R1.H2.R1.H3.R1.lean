import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- The two ordinary eleven-site bands have separate covering certificates.
-- In each implication the four-site patch remains an explicit premise.
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 3113510400) ∧ (0 < x ∧ x ∣ 3113510400) ∧
        (0 < y ∧ y ∣ 3113510400) ∧ (0 < t ∧ t ∣ 3113510400) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
  ∀ (a : Fin 15 → ℕ) (R B : ℕ),
    (univ.filter (fun i => a i ≠ 0)).card ≤ 4 →
    (550000 ≤ R ∧ R ≤ 25000000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 17*R) →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

def H2 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 3113510400) ∧ (0 < x ∧ x ∣ 3113510400) ∧
        (0 < y ∧ y ∣ 3113510400) ∧ (0 < t ∧ t ∣ 3113510400) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
  ∀ (a : Fin 15 → ℕ) (R B : ℕ),
    (univ.filter (fun i => a i ≠ 0)).card ≤ 4 →
    (680000 ≤ R ∧ R ≤ 14000000 ∧ 10*R ≤ 2*B ∧ 2*B ≤ 18*R) →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro d3 d4 patch a R B paid regions
  rcases regions with h | h
  · exact d3 patch a R B paid h
  · exact d4 patch a R B paid h

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
