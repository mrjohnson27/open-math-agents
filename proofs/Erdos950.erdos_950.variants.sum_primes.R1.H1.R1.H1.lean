import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R1_H1_R1

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos950_erdos_950_variants_sum_primes_R1_H1_R1.H1
  intro kernel weight model
  have hl : Tendsto (fun x : ℕ ↦ Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply (Real.tendsto_harmonic_sub_log.div_atTop hl).congr'
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with x hx
  let g := fun i : ℕ ↦ kernel x (i + 1) * i
  have h : (∑ i ∈ range x, weight x (i + 1) * (↑(i + 1 : ℕ) : ℝ)) =
      (harmonic x : ℝ) := by
    calc
      _ = ∑ i ∈ range x, (kernel x (i + 1) + (g i - g (i + 1))) := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [weight, g, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_range_sub' g]
        have hg : g x = 0 := by simp [g, kernel]
        have hz : g 0 = 0 := by simp [g]
        rw [hg, hz, sub_zero, add_zero]
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        refine sum_congr rfl fun i hi ↦ ?_
        simp only [kernel, if_pos (Nat.succ_le_of_lt (mem_range.mp hi)), one_div]
  change ((harmonic x : ℝ) - Real.log x) / Real.log x = model x - 1
  simp only [model, ← mul_div_assoc, ← sum_div, h, sub_div, div_self hx.ne']
