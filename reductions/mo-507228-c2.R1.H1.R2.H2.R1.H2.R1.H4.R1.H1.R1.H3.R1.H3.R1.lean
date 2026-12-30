import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Partition the exact free support according to whether its two
-- innermost distinct reflected positions have the same membership.
-- Both conditions are preserved by reflection.

open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

def H1 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 208 → 12 ≤ b → b ≤ 208 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 239500800) ∧ (0 < x ∧ x ∣ 239500800) ∧
        (0 < y ∧ y ∣ 239500800) ∧ (0 < t ∧ t ∣ 239500800) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
  ∀ (a : Fin 15 → ℕ) (R B : ℕ) (t : Fin 15),
    (univ.filter (fun i => a i ≠ 0)).card = 5 →
    2200001 ≤ R → R ≤ 5900000 → 12*R ≤ 2*B → 2*B ≤ 16*R →
    2 ≤ t.val → t.val ≤ 12 → a t = 0 →
    (a 8 = 0 ↔ a 6 = 0) →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      f t ∣ 239500800 ∧ (∀ i, a i ≠ 0 → f i = 0) ∧
      (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

def H2 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 208 → 12 ≤ b → b ≤ 208 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 239500800) ∧ (0 < x ∧ x ∣ 239500800) ∧
        (0 < y ∧ y ∣ 239500800) ∧ (0 < t ∧ t ∣ 239500800) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
  ∀ (a : Fin 15 → ℕ) (R B : ℕ) (t : Fin 15),
    (univ.filter (fun i => a i ≠ 0)).card = 5 →
    2200001 ≤ R → R ≤ 5900000 → 12*R ≤ 2*B → 2*B ≤ 16*R →
    2 ≤ t.val → t.val ≤ 12 → a t = 0 →
    ¬ (a 8 = 0 ↔ a 6 = 0) →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      f t ∣ 239500800 ∧ (∀ i, a i ≠ 0 → f i = 0) ∧
      (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro x y p a R B t paid lo hi l u tl tu ht
  by_cases h : (a 8 = 0 ↔ a 6 = 0)
  · exact x p a R B t paid lo hi l u tl tu ht h
  exact y p a R B t paid lo hi l u tl tu ht h

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
