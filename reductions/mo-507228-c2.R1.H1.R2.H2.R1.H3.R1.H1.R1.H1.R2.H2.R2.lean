import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

-- Scott Patterson with OpenAI Codex. One omitted site costs one unit
-- of mass and shifts the centered moment by at most sixteen.
open Finset
namespace SunDrop

theorem omission
    (fill : ∀ A : Finset (Fin 17), A.card = 11 → ∃ s ∈ A, ∀ R B : ℕ,
      50284999 ≤ R → R ≤ 50320000 → 1497*R ≤ 200*B → 200*B ≤ 1703*R →
      ∃ c : Fin 17 → ℕ, (∀ i ∈ A.erase s, 0 < c i ∧ c i ∣ 24908083200) ∧
        (∑ i ∈ A.erase s, c i) = R ∧ (∑ i ∈ A.erase s, i.val * c i) = B) :
    ∀ A : Finset (Fin 17), A.card = 11 → ∀ R B : ℕ,
      50285000 ≤ R → R ≤ 50320000 → 1498*R ≤ 200*B → 200*B ≤ 1702*R →
      ∃ c : Fin 17 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 24908083200) ∧
        (∑ i ∈ A, c i) = R ∧ (∑ i ∈ A, i.val * c i) = B := by
  intro A ha R B hL hU hlo hhi
  obtain ⟨s, hs, huse⟩ := fill A ha
  have hsite : s.val < 17 := s.isLt
  obtain ⟨c, hc, hm, hb⟩ := huse (R - 1) (B - s.val)
    (by omega) (by omega) (by omega) (by omega)
  let d : Fin 17 → ℕ := fun i => if i = s then 1 else c i
  have ds : d s = 1 := by simp [d]
  have same (i : Fin 17) (hi : i ∈ A.erase s) : d i = c i :=
    if_neg (mem_erase.mp hi).1
  refine ⟨d, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i = s
    · subst i
      rw [ds]
      exact ⟨Nat.zero_lt_one, one_dvd _⟩
    have hmem : i ∈ A.erase s := mem_erase.mpr ⟨h, hi⟩
    rw [same i hmem]
    exact hc i hmem
  · have eq : (∑ i ∈ A.erase s, d i) = ∑ i ∈ A.erase s, c i :=
      sum_congr rfl same
    rw [← add_sum_erase _ _ hs, ds, eq, hm]
    omega
  · have eq : (∑ i ∈ A.erase s, i.val * d i) = ∑ i ∈ A.erase s, i.val * c i :=
      sum_congr rfl (fun i hi => congrArg (fun x : ℕ => i.val * x) (same i hi))
    rw [← add_sum_erase _ _ hs, ds, mul_one, eq, hb]
    omega

end SunDrop

namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2_H2_R2

def H1 : Prop := ∀ D : ℤ, 2 ≤ D → D ≤ 14 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 12454041600) ∧ (0 < x ∧ x ∣ 12454041600) ∧
        (0 < y ∧ y ∣ 12454041600) ∧ (0 < t ∧ t ∣ 12454041600) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z

def H2 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 14 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 12454041600) ∧ (0 < x ∧ x ∣ 12454041600) ∧
        (0 < y ∧ y ∣ 12454041600) ∧ (0 < t ∧ t ∣ 12454041600) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
    ∀ A : Finset (Fin 17), A.card = 11 → ∃ s ∈ A, ∀ R B : ℕ,
      50284999 ≤ R → R ≤ 50320000 → 1497*R ≤ 200*B → 200*B ≤ 1703*R →
      ∃ c : Fin 17 → ℕ, (∀ i ∈ A.erase s, 0 < c i ∧ c i ∣ 24908083200) ∧
        (∑ i ∈ A.erase s, c i) = R ∧ (∑ i ∈ A.erase s, i.val * c i) = B

theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2.H2 := by
  intro hs ht
  exact SunDrop.omission (ht hs)

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2_H2_R2
