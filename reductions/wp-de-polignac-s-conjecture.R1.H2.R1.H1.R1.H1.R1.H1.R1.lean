import OMAReductions.R_wp_de_polignac_s_conjecture_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_wp_de_polignac_s_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k m a : ℕ, k ≤ 75 → 0 < k → 0 < m → 2 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → ¬ q ∣ a ∧ ¬ q ∣ a + 2 * k) →
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p ≡ a [MOD m] ∧ p.Prime ∧ (p + 2 * k).Prime

def H2 : Prop :=
  ∀ k m a : ℕ, 75 < k → k ≤ 150 → 0 < k → 0 < m → 2 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → ¬ q ∣ a ∧ ¬ q ∣ a + 2 * k) →
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p ≡ a [MOD m] ∧ p.Prime ∧ (p + 2 * k).Prime

theorem main : H1 → H2 → OMA.R_wp_de_polignac_s_conjecture_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k m a hhi
  by_cases h : k ≤ 75
  · exact h1 k m a h
  · exact h2 k m a (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_de_polignac_s_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1
