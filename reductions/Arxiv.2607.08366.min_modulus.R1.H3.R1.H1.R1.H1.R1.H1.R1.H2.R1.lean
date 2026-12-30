import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at s = 300.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset Arxiv.«2607.08366»
open OMA.R_Arxiv_2607_08366_min_modulus_R1 (isValidMod_subset)

def H1 : Prop :=
  ∀ s j M : ℕ, 150 < s → s ≤ 300 → s ≤ 300 → 2 ≤ s → 1 ≤ j → 6 ≤ s+j+1 → (s+j+1 = 6 → s = 4) → M = 2^j * (2^s - 1) →
    ∀ B : Finset (ZMod M), #B = s+j+1 →
    (∀ p : ZMod 2, 2 ≤ #(B.filter fun a => (a.val : ZMod 2) ≠ p)) →
    ∃ (K : Finset (ZMod M → ℕ)) (w : ZMod M → ℤ),
      (∀ m ∈ K, (∑ a ∈ B, m a) = #B ∧ (∃ a ∈ B, m a ≠ 1) ∧
        ∑ a ∈ B, ((m a : ℤ)-1) • a = 0) ∧
      (∀ a ∈ B, ∑ m ∈ K, ((m a : ℤ)-1) = 2*w a) ∧
      ∑ a ∈ B, w a • a ≠ #K • (↑(M/2 : ℕ) : ZMod M)

def H2 : Prop :=
  ∀ s j M : ℕ, 300 < s → s ≤ 300 → 2 ≤ s → 1 ≤ j → 6 ≤ s+j+1 → (s+j+1 = 6 → s = 4) → M = 2^j * (2^s - 1) →
    ∀ B : Finset (ZMod M), #B = s+j+1 →
    (∀ p : ZMod 2, 2 ≤ #(B.filter fun a => (a.val : ZMod 2) ≠ p)) →
    ∃ (K : Finset (ZMod M → ℕ)) (w : ZMod M → ℤ),
      (∀ m ∈ K, (∑ a ∈ B, m a) = #B ∧ (∃ a ∈ B, m a ≠ 1) ∧
        ∑ a ∈ B, ((m a : ℤ)-1) • a = 0) ∧
      (∀ a ∈ B, ∑ m ∈ K, ((m a : ℤ)-1) = 2*w a) ∧
      ∑ a ∈ B, w a • a ≠ #K • (↑(M/2 : ℕ) : ZMod M)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 s j M hlo
  by_cases h : s ≤ 300
  · exact h1 s j M hlo h
  · exact h2 s j M (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
