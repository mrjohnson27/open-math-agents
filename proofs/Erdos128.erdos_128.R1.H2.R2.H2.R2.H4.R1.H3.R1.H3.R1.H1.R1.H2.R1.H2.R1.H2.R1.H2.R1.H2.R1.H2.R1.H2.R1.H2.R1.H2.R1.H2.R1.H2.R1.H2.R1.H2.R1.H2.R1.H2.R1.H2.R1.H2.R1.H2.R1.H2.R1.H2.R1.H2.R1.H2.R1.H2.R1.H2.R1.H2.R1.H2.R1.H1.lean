import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the cubic degree slack by summing a square inequality over residual edges. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ A _ f K d u t
  dsimp only
  intro degreeCap cap2 cap3 edgeFloor
  let a (x y : V) : ℕ := if A x y then 1 else 0
  let F (i : Fin 4) := univ.filter (f · = i)
  let z := ∑ x ∈ F 2, ∑ y ∈ F 3, a x y
  let g (x : V) := (d x-t (f x))^2+(t (f x)-d x)^2
  let S (i : Fin 4) := ∑ x ∈ F i, (K i-d x)*g x
  let gap := u-t 2-t 3
  have squareCast (b c : ℕ) : (↑((b-c)^2+(c-b)^2) : ℤ) = ((b:ℤ)-c)^2 := by
    rcases le_total b c with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_pow (by decide : 2 ≠ 0), zero_add,
        Nat.cast_pow, Nat.cast_sub h]
      ring
    · rw [Nat.sub_eq_zero_of_le h, zero_pow (by decide : 2 ≠ 0), add_zero,
        Nat.cast_pow, Nat.cast_sub h]
  have squarePair (x y : V) (hx : x ∈ F 2) (hy : y ∈ F 3) :
      gap^2*a x y ≤ 2*(g x+g y)*a x y := by
    by_cases h : A x y
    · simp only [a, h, if_true, mul_one]
      have hx' : f x = 2 := (mem_filter.mp hx).2
      have hy' : f y = 3 := (mem_filter.mp hy).2
      have hd := edgeFloor x y h
      by_cases ht : t 2+t 3 ≤ u
      · have hsum : 0 ≤ (d x:ℤ)+d y-t 2-t 3 := by omega
        have ht2 : t 2 ≤ u := by omega
        have ht3 : t 3 ≤ u-t 2 := by omega
        have bgap : (gap:ℤ) ≤ (d x:ℤ)+d y-t 2-t 3 := by
          simp only [gap, Nat.cast_sub ht2, Nat.cast_sub ht3]
          omega
        have hs := mul_nonneg
          (show 0 ≤ (d x:ℤ)+d y-t 2-t 3-(gap:ℤ) by omega)
          (show 0 ≤ (d x:ℤ)+d y-t 2-t 3+(gap:ℤ) by omega)
        have hh := sq_nonneg (((d x:ℤ)-t 2)-((d y:ℤ)-t 3))
        have gx : (g x:ℤ) = ((d x:ℤ)-t 2)^2 := by
          simpa only [g, hx'] using squareCast (d x) (t 2)
        have gy : (g y:ℤ) = ((d y:ℤ)-t 3)^2 := by
          simpa only [g, hy'] using squareCast (d y) (t 3)
        exact_mod_cast (show (gap:ℤ)^2 ≤ 2*((g x:ℤ)+(g y:ℤ)) by
          rw [gx, gy]
          nlinarith only [hs, hh])
      · have hzero : gap = 0 := by dsimp [gap]; omega
        simp [hzero]
    · simp [a, h]
  let penalty := (gap^2+1)/2
  have pair (x y : V) (hx : x ∈ F 2) (hy : y ∈ F 3) :
      penalty*a x y ≤ (g x+g y)*a x y := by
    by_cases h : A x y
    · have hs := squarePair x y hx hy
      simp only [a, h, if_true, mul_one] at hs ⊢
      dsimp only [penalty]
      omega
    · simp [a, h]
  have pairs :
      z*penalty ≤ (∑ x ∈ F 2, (∑ y ∈ F 3, a x y)*g x) +
        (∑ y ∈ F 3, (∑ x ∈ F 2, a x y)*g y) := by
    have h := sum_le_sum (s := F 2) fun x hx =>
      sum_le_sum (s := F 3) fun y hy => pair x y hx hy
    have left : (∑ x ∈ F 2, ∑ y ∈ F 3, penalty*a x y) = z*penalty := by
      simp only [← mul_sum, z]
      exact Nat.mul_comm _ _
    have right : (∑ x ∈ F 2, ∑ y ∈ F 3, (g x+g y)*a x y) =
        (∑ x ∈ F 2, (∑ y ∈ F 3, a x y)*g x) +
          (∑ y ∈ F 3, (∑ x ∈ F 2, a x y)*g y) := by
      simp only [add_mul, sum_add_distrib]
      rw [sum_comm (s := F 2) (t := F 3) (f := fun x y => g y*a x y)]
      simp only [Nat.mul_comm (g _), ← sum_mul]
    rwa [left, right] at h
  have h2 : (∑ x ∈ F 2, (∑ y ∈ F 3, a x y)*g x) ≤ S 2 :=
    sum_le_sum fun x hx => Nat.mul_le_mul_right _ (by
      have h := cap2 x hx
      change d x + (∑ y ∈ F 3, a x y) ≤ K 2 at h
      omega)
  have h3 : (∑ y ∈ F 3, (∑ x ∈ F 2, a x y)*g y) ≤ S 3 :=
    sum_le_sum fun y hy => Nat.mul_le_mul_right _ (by
      have h := cap3 y hy
      change d y + (∑ x ∈ F 2, a x y) ≤ K 3 at h
      omega)
  have residual : z*penalty ≤ ∑ i, S i := by
    have h := pairs.trans (Nat.add_le_add h2 h3)
    rw [Fin.sum_univ_four]
    omega
  have point (i : Fin 4) (x : V) (hx : x ∈ F i) :
      d x^3 + (2*K i+t i)*t i*d x + (K i-d x)*g x =
      (K i+2*t i)*d x^2 + K i*t i^2 := by
    have hi : f x = i := (mem_filter.mp hx).2
    have hdx : d x ≤ K i := hi ▸ degreeCap x
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub hdx]
    rw [show (g x : ℤ) = ((d x:ℤ)-t i)^2 by simpa only [g, hi] using squareCast (d x) (t i)]
    ring
  have total :
      (∑ x, d x^3) + (∑ i, (2*K i+t i)*t i*(∑ x ∈ F i, d x))
        + (∑ i, S i) =
      ∑ i, ((K i+2*t i)*(∑ x ∈ F i, d x^2)+K i*t i^2*(F i).card) := by
    have split : (∑ x, d x^3) = ∑ i, ∑ x ∈ F i, d x^3 :=
      (sum_fiberwise_of_maps_to (g := f) (s := univ) (t := univ) (by simp) _).symm
    rw [split, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h := sum_congr rfl (point i)
    simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul] at h
    rw [Nat.mul_comm (F i).card (t i^2), ← Nat.mul_assoc (K i)] at h
    exact h
  exact (Nat.add_le_add_left residual _).trans_eq total
