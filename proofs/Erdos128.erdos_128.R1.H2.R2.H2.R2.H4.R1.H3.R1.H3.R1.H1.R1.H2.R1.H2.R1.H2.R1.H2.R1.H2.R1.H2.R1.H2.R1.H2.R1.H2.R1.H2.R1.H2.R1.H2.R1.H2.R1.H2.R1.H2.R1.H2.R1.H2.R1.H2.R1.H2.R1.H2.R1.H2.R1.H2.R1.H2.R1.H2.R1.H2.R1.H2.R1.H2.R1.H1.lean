import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the product of the upper and lower degree slacks over a color class. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ F d b K L U h
  dsimp only
  have bound (x : V) (hx : x ∈ F) : d x + b x ≤ K := (h x hx).2.1
  have point (x : V) (hx : x ∈ F) :
      d x^2 + L*K + (U-L)*b x ≤ (L+K)*d x := by
    have hL := (h x hx).1
    have hK : d x ≤ K := (Nat.le_add_right ..).trans (bound x hx)
    have hb : b x ≤ K-d x := by
      have := bound x hx
      omega
    have hprod : (U-L)*b x ≤ (d x-L)*(K-d x) := by
      by_cases hzero : b x = 0
      · simp [hzero]
      · have hU := (h x hx).2.2 (Nat.pos_of_ne_zero hzero)
        exact Nat.mul_le_mul (Nat.sub_le_sub_right hU _) hb
    have hcast := (Nat.cast_le (α := ℤ)).mpr hprod
    apply (Nat.cast_le (α := ℤ)).mp
    push_cast [Nat.cast_sub hL, Nat.cast_sub hK] at hcast ⊢
    nlinarith only [hcast]
  constructor
  · have hsum := sum_le_sum (s := F) bound
    simpa only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm F.card] using hsum
  · have hsum := sum_le_sum (s := F) point
    simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum] at hsum
    rwa [Nat.mul_comm F.card (L*K)] at hsum
