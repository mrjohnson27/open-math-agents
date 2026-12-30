import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the residual degree slack over crossing edges, then balance the opposite degrees. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V S U a d L t f
  dsimp only
  intro cap edge
  let b x := ∑ y ∈ U, a x y
  let g y := ∑ x ∈ S, a x y
  let z := ∑ x ∈ S, b x
  let J := z/U.card*(z+z%U.card)+z%U.card
  let q := ∑ x ∈ S, d x
  let M := ∑ x ∈ S, d x^2
  let C := ∑ x ∈ S, d x*b x
  change M+L*t*S.card+(f*z+J-(L+t)*z) ≤ (L+t)*q
  have slack (x : V) (hx : x ∈ S) :
      d x^2+L*t+d x*b x ≤ (L+t)*d x+L*b x := by
    have h := cap x hx
    exact_mod_cast (show (d x : ℤ)^2+(L:ℤ)*t+(d x:ℤ)*b x ≤
        ((L:ℤ)+t)*d x+(L:ℤ)*b x by
      have h₁ : (L:ℤ) ≤ d x := by exact_mod_cast h.1
      have h₂ : (d x:ℤ)+b x ≤ t := by exact_mod_cast h.2
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)])
  have charge : M+L*t*S.card+C ≤ (L+t)*q+L*z := by
    have h := sum_le_sum (s := S) slack
    simpa only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum,
      Nat.mul_comm S.card (L*t), M, C, q, z] using h
  have base : M+L*t*S.card ≤ (L+t)*q := by
    have point (x : V) (hx : x ∈ S) : d x^2+L*t ≤ (L+t)*d x := by
      have h := slack x hx
      have hmul := Nat.mul_le_mul_right (b x) (cap x hx).1
      omega
    have h := sum_le_sum (s := S) point
    simpa only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum,
      Nat.mul_comm S.card (L*t), M, q] using h
  have edges : f*z+(∑ y ∈ U, g y^2) ≤ C+t*z := by
    have point (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ U) :
        f*a x y+g y*a x y ≤ d x*a x y+t*a x y := by
      by_cases hz : a x y = 0
      · simp [hz]
      · simpa only [add_mul] using
          Nat.mul_le_mul_right (a x y) (edge x hx y hy (Nat.pos_of_ne_zero hz))
    have h := sum_le_sum (s := S) fun x hx => sum_le_sum (s := U) (point x hx)
    simp only [sum_add_distrib, ← mul_sum (a := f), ← mul_sum (a := t)] at h
    rw [sum_comm (s := S) (t := U) (f := fun x y => g y*a x y)] at h
    simpa only [← mul_sum, ← pow_two, b, g, z, C] using h
  have total : (∑ y ∈ U, g y) = z := by
    exact sum_comm
  have balanced (U : Finset V) (a : V → ℕ) (z : ℕ) (hsum : (∑ x ∈ U, a x) = z) :
      z/U.card*(z+z%U.card)+z%U.card ≤ ∑ x ∈ U, a x^2 := by
    let q := z/U.card
    let r := z%U.card
    have hsplit : z = q*U.card+r := by
      simpa only [q, r, Nat.mul_comm U.card] using (Nat.div_add_mod z U.card).symm
    have point (x : V) : (2*q+1)*a x ≤ a x^2+q*(q+1) := by
      exact_mod_cast (show (2*(q:ℤ)+1)*(a x:ℤ) ≤ (a x:ℤ)^2+(q:ℤ)*((q:ℤ)+1) by
        by_cases hle : (a x:ℤ) ≤ (q:ℤ)
        · have prod := mul_nonneg (show 0 ≤ (q:ℤ)-(a x:ℤ) by omega)
              (show 0 ≤ (q:ℤ)+1-(a x:ℤ) by omega)
          nlinarith only [prod]
        · have prod := mul_nonneg (show 0 ≤ (a x:ℤ)-(q:ℤ) by omega)
              (show 0 ≤ (a x:ℤ)-((q:ℤ)+1) by omega)
          nlinarith only [prod])
    have total := sum_le_sum (s := U) fun x _ => point x
    rw [← mul_sum, hsum, sum_add_distrib, sum_const, nsmul_eq_mul] at total
    have value : q*(z+r)+r+U.card*(q*(q+1)) = (2*q+1)*z := by
      rw [hsplit]
      ring
    exact Nat.le_of_add_le_add_right (value.trans_le total)
  have sq := balanced U g z total
  change J ≤ _ at sq
  rw [add_mul]
  omega
