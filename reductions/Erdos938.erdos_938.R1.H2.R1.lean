import OMAReductions.R_Erdos938_erdos_938_R1

namespace OMA.R_Erdos938_erdos_938_R1_H2_R1

/-- An interval with no interior square ends at or before the next square. -/
def H1 : Prop :=
  ∀ x y : ℕ, (∀ n : ℕ, x < n ^ 2 → y ≤ n ^ 2) →
    y ≤ (Nat.sqrt x + 1) ^ 2

/-- Bound the initial value of short progressions containing a nonsquare.
The three representation equations impose no exclusions on intervening numbers. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ x d : ℕ, 0 < d → d ≤ 2 * Nat.sqrt x + 1 →
    (∀ i : ℕ, i ≤ 2 → ∃ u v : ℕ, u ^ 2 * v ^ 3 = x + i * d) →
    (∃ i : ℕ, i ≤ 2 ∧ ∀ n : ℕ, n ^ 2 ≠ x + i * d) →
    x ≤ M

lemma next_square : H1 := by
  intro x y h
  exact h _ (Nat.lt_succ_sqrt' x)

theorem main : H1 → H2 → OMA.R_Erdos938_erdos_938_R1.H2 := by
  intro gap short
  obtain ⟨M, bound⟩ := short
  refine ⟨M + 2 * (2 * M + 1), ?_⟩
  intro a b c hab hbc hap ha hb hc clean
  have upper : b ≤ (Nat.sqrt a + 1) ^ 2 := by
    apply gap
    intro n hn
    by_contra! h
    exact clean (n ^ 2) hn (h.trans hbc) h.ne n 1 (by simp)
  have small : b - a ≤ 2 * Nat.sqrt a + 1 := by
    have hs := Nat.sqrt_le' a
    rw [show (Nat.sqrt a + 1) ^ 2 = Nat.sqrt a ^ 2 + 2 * Nat.sqrt a + 1 by ring] at upper
    omega
  have last : a + 2 * (b - a) = c := by omega
  have first : a ≤ M := by
    apply bound a (b - a) (by omega) small
    · intro i hi
      interval_cases i
      · simpa using ha
      · simpa [Nat.add_sub_of_le hab.le] using hb
      · rw [last]
        exact hc
    · by_contra! allSquares
      obtain ⟨r, hr⟩ := allSquares 0 (by decide)
      obtain ⟨t, ht⟩ := allSquares 2 (by decide)
      simp at hr
      rw [last] at ht
      have er : r = Nat.sqrt a := by rw [← hr, Nat.sqrt_eq']
      rw [← er] at upper
      obtain ⟨s, hs⟩ := allSquares 1 (by decide)
      simp [Nat.add_sub_of_le hab.le] at hs
      have hrs : r < s := by
        by_contra! h
        have := Nat.pow_le_pow_left h 2
        omega
      have mid : (r + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hrs 2
      have lower : (r + 2) ^ 2 ≤ c := by
        have ht' : (r + 1) ^ 2 < t ^ 2 := by omega
        have hrt : r + 1 < t := by
          by_contra! h
          exact ht'.not_ge (Nat.pow_le_pow_left h 2)
        rw [← ht]
        exact Nat.pow_le_pow_left hrt 2
      nlinarith
  have := Nat.sqrt_le_self a
  omega

end OMA.R_Erdos938_erdos_938_R1_H2_R1
