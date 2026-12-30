import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Balance the degree-square sum and account for its parity. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V S d
  dsimp only
  let z := ∑ x ∈ S, d x
  let q := z/S.card
  let r := z%S.card
  let J := q*(z+r)+r
  let M := ∑ x ∈ S, d x^2
  change ∃ a, M = J+2*a
  have split : z = q*S.card+r := by
    simpa only [q, r, Nat.mul_comm S.card] using (Nat.div_add_mod z S.card).symm
  have point (x : V) : (2*q+1)*d x ≤ d x^2+q*(q+1) := by
    exact_mod_cast (show (2*(q:ℤ)+1)*(d x:ℤ) ≤ (d x:ℤ)^2+(q:ℤ)*((q:ℤ)+1) by
      by_cases h : (d x:ℤ) ≤ (q:ℤ)
      · have prod := mul_nonneg (show 0 ≤ (q:ℤ)-(d x:ℤ) by omega)
            (show 0 ≤ (q:ℤ)+1-(d x:ℤ) by omega)
        nlinarith only [prod]
      · have prod := mul_nonneg (show 0 ≤ (d x:ℤ)-(q:ℤ) by omega)
            (show 0 ≤ (d x:ℤ)-((q:ℤ)+1) by omega)
        nlinarith only [prod])
  have total := sum_le_sum (s := S) fun x _ => point x
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at total
  have value : J+S.card*(q*(q+1)) = (2*q+1)*z := by
    dsimp only [J]
    rw [split]
    ring
  have lower : J ≤ M := Nat.le_of_add_le_add_right (value.trans_le total)
  have evenProd (k : ℕ) : k*(k+1)%2 = 0 := by
    rw [Nat.mul_mod]
    have h : (k+1)%2 = 1-k%2 := by omega
    rw [h]
    have hcases : k%2 = 0 ∨ k%2 = 1 := by omega
    rcases hcases with h | h <;> simp [h]
  have squareParity (k : ℕ) : k^2%2 = k%2 := by
    rw [pow_two, Nat.mul_mod]
    have hcases : k%2 = 0 ∨ k%2 = 1 := by omega
    rcases hcases with h | h <;> simp [h]
  have sumParity (U : Finset V) : (∑ x ∈ U, d x^2)%2 = (∑ x ∈ U, d x)%2 := by
    classical
    induction U using Finset.induction_on with
    | empty => simp
    | insert x S hx ih =>
      simp only [sum_insert hx]
      rw [Nat.add_mod, Nat.add_mod (d x), squareParity, ih]
  have jParity : J%2 = z%2 := by
    have hm : (S.card*(q*(q+1)))%2 = 0 := by
      rw [Nat.mul_mod, evenProd, mul_zero, Nat.zero_mod]
    have h' := congrArg (· % 2) value
    have hz : ((2*q+1)*z)%2 = z%2 := by
      rw [Nat.mul_mod]
      have hz : (2*q+1)%2 = 1 := by omega
      rw [hz, one_mul, Nat.mod_mod]
    rw [Nat.add_mod, hm, hz] at h'
    simpa using h'
  have parity : M%2 = z%2 := sumParity S
  refine ⟨(M-J)/2, ?_⟩
  omega
