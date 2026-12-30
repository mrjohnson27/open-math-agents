import OMAReductions.R_OeisA17666_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-
For odd b with 600 < b ≤ 1200, we have b < 35 * 35 = 1225 and σ(b) < 3 * b.
We compute σ(b) via paired divisors below 35 and verify all 300 odd values in the kernel.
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
      pairedSum (601 + 2 * i.val) 35 35 < 3 * (601 + 2 * i.val) := by
  decide +kernel

theorem OMA.solution :
    OMA.R_OeisA17666_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro b k hlo hhi _ ho hk _
  obtain ⟨m, rfl⟩ := ho
  let i : Fin 300 := ⟨m - 300, by omega⟩
  have hb : 601 + 2 * i.val = 2 * m + 1 := by
    dsimp [i]
    omega
  have hlt : σ 1 (2 * m + 1) < 3 * (2 * m + 1) := by
    rw [sigma_spec (2 * m + 1) 35 (by omega) (by omega), ← hb]
    exact check_range i
  exact ne_of_lt (hlt.trans_le (Nat.mul_le_mul_right (2 * m + 1) hk))
