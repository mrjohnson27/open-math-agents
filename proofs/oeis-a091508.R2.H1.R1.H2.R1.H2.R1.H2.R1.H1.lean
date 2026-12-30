import OMAReductions.R_oeis_a091508_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a091508.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1:
-- Every n in (600, 1200] reaches b n j = 1 within 135 steps.
-- Once b n j = 1, b n (j + 2 * t) = 1 and b n (j + 2 * t + 1) = j + 2 * t + 3,
-- forcing C = 1 and giving density with K = 2, J = j, N = 2 * L.

namespace OMA.P_oeis_a091508_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a091508 Finset

private def hit : ℕ → ℕ → ℕ → Bool
  | 0, _, x => x == 1
  | k + 1, j, x => (x == 1) || hit k (j + 1)
      (if (j + 2).gcd x = 1 then x + (j + 2) else x / (j + 2).gcd x)

private theorem hit_spec (m k j : ℕ) (h : hit k j (b m j) = true) :
    ∃ i, b m i = 1 := by
  induction k generalizing j with
  | zero => exact ⟨j, by simpa only [hit, beq_iff_eq] using h⟩
  | succ k ih =>
    simp only [hit, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with e | h
    · exact ⟨j, e⟩
    · apply ih (j + 1)
      rw [b]
      exact h

private theorem rows : ∀ i : Fin 600, hit 135 0 (601 + i.val) = true := by
  decide +kernel

private theorem reaches (n : ℕ) (lo : 600 < n) (hi : n ≤ 1200) :
    ∃ j, b n j = 1 := by
  have h := rows ⟨n - 601, by omega⟩
  dsimp only at h
  rw [show 601 + (n - 601) = n by omega] at h
  apply hit_spec n 135 0
  simpa only [b] using h

private theorem after_one {n j : ℕ} (h : b n j = 1) : b n (j + 1) = j + 3 := by
  rw [b, h, if_pos (Nat.gcd_one_right _)]
  omega

private theorem returns {n j : ℕ} (h : b n j = 1) (t : ℕ) : b n (j + 2 * t) = 1 := by
  induction t with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using h
  | succ t ih =>
    rw [show j + 2 * (t + 1) = j + 2 * t + 1 + 1 by omega, b, after_one ih]
    rw [show j + 2 * t + 1 + 2 = j + 2 * t + 3 by omega,
      if_neg (by rw [Nat.gcd_self]; omega), Nat.gcd_self, Nat.div_self (by omega)]

private theorem density {n j C : ℕ} (h : b n j = 1)
    (freq : ∀ N : ℕ, ∃ i ≥ N, b n i = C) :
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, ∃ J N : ℕ, L ≤ N ∧
      N ≤ K * ((Ico J (J + N)).filter (fun i => b n i = C)).card := by
  have one : C = 1 := by
    obtain ⟨i, hi, e⟩ := freq (j + C)
    let t := (i - j) / 2
    have parity : i = j + 2 * t ∨ i = j + 2 * t + 1 := by dsimp [t]; omega
    rcases parity with p | p
    · rw [p, returns h] at e
      exact e.symm
    · rw [p, after_one (returns h t)] at e
      omega
  subst C
  refine ⟨2, by decide, fun L => ⟨j, 2 * L, by omega, ?_⟩⟩
  apply Nat.mul_le_mul_left
  rw [← card_range L]
  apply card_le_card_of_injOn (fun a => j + 2 * a)
  · intro a ha
    have lt : a < L := mem_range.mp ha
    change j + 2 * a ∈ _
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by rw [card_range]; omega⟩, returns h a⟩
  · intro a _ c _ e
    dsimp only at e
    omega

end OMA.P_oeis_a091508_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a091508_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1
theorem OMA.solution : OMA.R_oeis_a091508_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n C lo hi _ freq
  obtain ⟨j, h⟩ := reaches n lo hi
  exact density h freq
