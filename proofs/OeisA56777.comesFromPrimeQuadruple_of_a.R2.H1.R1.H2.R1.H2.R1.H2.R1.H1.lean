import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-
For odd u with 600 < u ≤ 1200, we have u + 6 ≤ 1205 < 35 * 35 = 1225.
We compute σ(u) and σ(u + 6) via paired divisors below 35. The only odd u in this range
with σ(u + 6) = σ(u) + 4 is u = 697 = 17 * 41, where φ(703) = 648 ≠ 640 + 12 = φ(697) + 12.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def large (b d : ℕ) := if d < b then 0 else d

private def pairedSum (n b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pairedSum n b k + if n % k = 0 then k + large b (n / k) else 0

private theorem paired_spec (n b k : ℕ) :
    pairedSum n b k = ∑ d ∈ range k, if d ∣ n then d + large b (n / d) else 0 := by
  induction k with
  | zero => simp [pairedSum]
  | succ k ih =>
    rw [pairedSum, ih, sum_range_succ]
    simp only [Nat.dvd_iff_mod_eq_zero]

private theorem sigma_spec (n b : ℕ) (hn : n ≠ 0) (hb : n < b * b) :
    σ 1 n = pairedSum n b b := by
  have small : (range b).filter (· ∣ n) = n.divisors.filter (· < b) := by
    ext d
    simp [Nat.mem_divisors, hn, and_comm]
  have swap : (∑ d ∈ n.divisors.filter (· < b), large b (n / d)) =
      ∑ d ∈ n.divisors, large b d := by
    rw [← Nat.sum_div_divisors n (large b)]
    apply sum_subset (filter_subset _ _)
    intro d hd h
    have hbd : b ≤ d := le_of_not_gt fun hlt => h (mem_filter.mpr ⟨hd, hlt⟩)
    have hq : n / d < b := (Nat.div_lt_iff_lt_mul (Nat.pos_of_mem_divisors hd)).mpr
      (hb.trans_le (Nat.mul_le_mul_left b hbd))
    exact if_pos hq
  rw [paired_spec, ← sum_filter, small, sum_add_distrib, swap, sum_filter,
    ← sum_add_distrib, sigma_apply]
  apply sum_congr rfl
  intro d _
  by_cases h : d < b <;> simp [large, h]

private theorem check_range :
    ∀ i : Fin 300,
      let u := 601 + 2 * i.val
      u = 697 ∨ pairedSum (u + 6) 35 35 ≠ pairedSum u 35 35 + 4 := by
  decide +kernel

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u hlo hhi ho _ htot hs
  obtain ⟨m, rfl⟩ := ho
  let i : Fin 300 := ⟨m - 300, by omega⟩
  have hu : 601 + 2 * i.val = 2 * m + 1 := by
    dsimp [i]
    omega
  rw [sigma_spec (2 * m + 1 + 6) 35 (by omega) (by omega),
      sigma_spec (2 * m + 1) 35 (by omega) (by omega)] at hs
  have h := check_range i
  dsimp only at h
  rw [hu] at h
  rcases h with h697 | hne
  · rw [h697] at htot
    have h1 : (697 : ℕ).totient = 640 := by
      have h := Nat.totient_mul (by decide : Nat.Coprime 17 41)
      rw [Nat.totient_prime (by decide : Nat.Prime 17),
          Nat.totient_prime (by decide : Nat.Prime 41)] at h
      exact h
    have h2 : (697 + 6 : ℕ).totient = 648 := by
      have h := Nat.totient_mul (by decide : Nat.Coprime 19 37)
      rw [Nat.totient_prime (by decide : Nat.Prime 19),
          Nat.totient_prime (by decide : Nat.Prime 37)] at h
      exact h
    exact (by omega : False).elim
  · exact (hne hs).elim
