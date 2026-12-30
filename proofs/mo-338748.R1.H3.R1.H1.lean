import OMAReductions.R_mo_338748_R1_H3_R1

-- Credit: @Aranduil
-- Source: https://mathoverflow.net/questions/338748
/-!
A lifted Jacobi sum. Let W(t) denote the multiplicative lift of a residue
modulo p to its p²-th power modulo p³. The defect d(t)=W(t−1)−W(t)+1
is divisible by p, so its cube vanishes. In the orbit of t under 1−1/t,
the three terms d(t)² W(1/t) sum to a multiple of that cube. Expanding
this vanishing sum leaves only sums of W over permuted copies of the field.
-/

namespace OMA.LiftedJacobi338748
open Finset

section Orbit

variable {F R : Type} [Field F] [CommRing R] (W : F → R)
    (hz : W 0 = 0) (ho : W 1 = 1) (hm : ∀ x y, W (x*y) = W x * W y)
    (hn : ∀ x, W (-x) = -W x)

/-- Combine the three orbit contributions without dividing in the target ring. -/
theorem cancel_three (X Y U V : R) (hu : X*U = 1) (hv : Y*V = 1)
    (hd : (Y-X+1)^3 = 0) :
    (Y-X+1)^2 * U + (-(Y-X+1)*U)^2 * (X*V) + ((Y-X+1)*V)^2 * (-Y) = 0 := by
  linear_combination U * V * hd + (Y-X+1)^2 * (U*V+V) * hu -
    (Y-X+1)^2 * (V+U) * hv

include hz ho hm hn in
theorem orbit (hD : ∀ t, (W (t-1)-W t+1)^3 = 0) (t : F) :
    let f := fun t : F => (W (t-1)-W t+1)^2 * W t⁻¹
    f t + f (1-t⁻¹) + f (1-t)⁻¹ = 0 := by
  intro f
  by_cases ht : t = 0
  · subst t
    simp [f, hz, ho]
  by_cases ht1 : t = 1
  · subst t
    simp [f, hz, ho]
  have h : t-1 ≠ 0 := sub_ne_zero.mpr ht1
  have inv₁ : W t * W t⁻¹ = 1 := by rw [← hm, mul_inv_cancel₀ ht, ho]
  have inv₂ : W (t-1) * W (t-1)⁻¹ = 1 := by rw [← hm, mul_inv_cancel₀ h, ho]
  have r : 1 - t⁻¹ = (t-1) * t⁻¹ := by rw [sub_mul, mul_inv_cancel₀ ht, one_mul]
  have s : (1-t)⁻¹ - 1 = -(t*(t-1)⁻¹) := by
    rw [show (1-t) = -(t-1) by ring, inv_neg]
    linear_combination (mul_inv_cancel₀ h)
  have left : W (1-t⁻¹-1) - W (1-t⁻¹) + 1 = -(W (t-1)-W t+1)*W t⁻¹ := by
    rw [show 1-t⁻¹-1 = -t⁻¹ by ring, hn, r, hm]
    linear_combination -inv₁
  have right : W ((1-t)⁻¹-1) - W (1-t)⁻¹ + 1 = (W (t-1)-W t+1)*W (t-1)⁻¹ := by
    rw [s, hn, hm, show 1-t = -(t-1) by ring, inv_neg, hn]
    linear_combination -inv₂
  have l : W (1-t⁻¹)⁻¹ = W t * W (t-1)⁻¹ := by
    rw [r, mul_inv, inv_inv, hm, mul_comm]
  dsimp only [f]
  rw [left, right, l, inv_inv, show 1-t = -(t-1) by ring, hn]
  exact cancel_three _ _ _ _ inv₁ inv₂ (hD t)

include hz ho hm hn in
theorem expansion [DecidableEq F] (t : F) :
    W ((t-1)^2 * t⁻¹) = (W (t-1)-W t+1)^2 * W t⁻¹ +
      2 * W (t-1) - 2 * W (1-t⁻¹) - W t + 2 - W t⁻¹ +
      (if t=0 then 2 else 0) := by
  by_cases ht : t = 0
  · subst t
    simp [hz, ho, hn]
  have inv₁ : W t * W t⁻¹ = 1 := by rw [← hm, mul_inv_cancel₀ ht, ho]
  have r : 1 - t⁻¹ = (t-1) * t⁻¹ := by rw [sub_mul, mul_inv_cancel₀ ht, one_mul]
  rw [if_neg ht, r, sq (t-1), hm, hm, hm]
  linear_combination (2 * W (t-1) - W t + 2) * inv₁

include hz ho hm hn in
theorem lifted_sum [Fintype F] (three : IsUnit (3 : R))
    (hD : ∀ t, (W (t-1)-W t+1)^3 = 0) :
    ∑ t : F, W ((t-1)^2 * t⁻¹) = 2 * (Fintype.card F : R) + 2 := by
  classical
  let f := fun t : F => (W (t-1)-W t+1)^2 * W t⁻¹
  have p1 (g : F → R) : ∑ t : F, g (1-t⁻¹) = ∑ t : F, g t :=
    ((Equiv.inv F).trans (Equiv.subLeft 1)).sum_comp g
  have p2 (g : F → R) : ∑ t : F, g (1-t)⁻¹ = ∑ t : F, g t :=
    ((Equiv.subLeft 1).trans (Equiv.inv F)).sum_comp g
  have ff : ∑ t : F, f t = 0 := by
    have h : ∑ t : F, (f t + f (1-t⁻¹) + f (1-t)⁻¹) = 0 :=
      sum_eq_zero fun t _ => orbit W hz ho hm hn hD t
    rw [sum_add_distrib, sum_add_distrib, p1, p2] at h
    apply three.mul_left_cancel
    linear_combination h
  have ws : ∑ t : F, W (t-1) = ∑ t : F, W t := (Equiv.subRight 1).sum_comp W
  have wi : ∑ t : F, W t⁻¹ = ∑ t : F, W t := Equiv.sum_comp (Equiv.inv F) W
  have wn : ∑ t : F, W t = -∑ t : F, W t := by
    calc
      _ = ∑ t : F, W (-t) := (Equiv.sum_comp (Equiv.neg F) W).symm
      _ = _ := by simp only [hn, sum_neg_distrib]
  simp_rw [expansion W hz ho hm hn]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, sum_ite_eq', mem_univ, if_true, ws, wi, p1 W]
  change ∑ t : F, f t + _ - _ - _ + _ - _ + _ = _
  rw [ff]
  linear_combination -wn

end Orbit

theorem power_sum (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    (∑ t ∈ Ico 1 p, ((t : ℤ) + OMA.S_mo_338748.inv p t - 2) ^ (p ^ 2)) ≡
      2 * (p : ℤ) + 2 [ZMOD (p : ℤ) ^ 3] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let W := fun x : ZMod p => (x.val : ZMod (p ^ 3)) ^ (p ^ 2)
  have reduce (x : ℤ) : W (x : ZMod p) = (x : ZMod (p ^ 3)) ^ (p ^ 2) := by
    have leq : (((x : ZMod p).val : ℤ)) ≡ x [ZMOD (p : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h := OMA.R_mo_338748_R1_H3_R1.lift_twice leq
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff] at h
    simpa only [Int.cast_pow, Int.cast_natCast] using h
  have hz : W 0 = 0 := by simp [W, hp.ne_zero]
  have ho : W 1 = 1 := by simpa using reduce 1
  have hm (x y : ZMod p) : W (x*y) = W x * W y := by
    simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, W, mul_pow]
      using reduce ((x.val : ℤ) * y.val)
  have hn (x : ZMod p) : W (-x) = -W x := by
    have odd : Odd (p ^ 2) := (hp.odd_of_ne_two (by omega)).pow
    simpa only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, W, odd.neg_pow]
      using reduce (-(x.val : ℤ))
  have hd (t : ZMod p) : (W (t-1)-W t+1)^3 = 0 := by
    let d := ((t-1).val : ℤ) ^ (p ^ 2) - (t.val : ℤ) ^ (p ^ 2) + 1
    have dz : (d : ZMod p) = 0 := by
      simp only [d, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_natCast,
        ZMod.natCast_zmod_val, sq p, pow_mul, ZMod.pow_card]
      ring
    have dd : (p : ℤ) ∣ d := by
      rw [← Int.modEq_zero_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
      simpa using dz
    have cube : (p : ℤ) ^ 3 ∣ d ^ 3 := pow_dvd_pow_of_dvd dd _
    rw [← Int.modEq_zero_iff_dvd, ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff] at cube
    simpa only [d, Int.cast_pow, Int.cast_add, Int.cast_sub, Int.cast_one,
      Int.cast_zero, Int.cast_natCast, W] using cube
  have three : IsUnit (3 : ZMod (p ^ 3)) := by
    have h3 := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ 3 from Nat.not_dvd_of_pos_of_lt
      (by decide) (by omega))
    simpa using (ZMod.isUnit_iff_coprime 3 (p ^ 3)).mpr (h3.symm.pow_right 3)
  have total := lifted_sum W hz ho hm hn three hd
  rw [ZMod.card] at total
  let g := fun t : ZMod p => W ((t-1)^2 * t⁻¹)
  have tr : ∑ t ∈ Ico 1 p, g (t : ZMod p) = ∑ t : ZMod p, g t := by
    rw [sum_Ico_eq_sub _ hp.pos]
    have h0 : g 0 = 0 := by simp [g, hz]
    simp only [range_one, sum_singleton, Nat.cast_zero, h0, sub_zero]
    exact sum_bij' (fun t _ => (t : ZMod p)) (fun t _ => t.val)
      (fun _ _ => mem_univ _) (fun t _ => mem_range.mpr (ZMod.val_lt t))
      (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h))
      (fun t _ => ZMod.natCast_zmod_val t) (fun _ _ => rfl)
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  refine Eq.trans ?_ (tr.trans total)
  apply sum_congr rfl
  intro t ht
  have t0 : (t : ZMod p) ≠ 0 := by
    intro h
    have h' := ZMod.val_natCast_of_lt (mem_Ico.mp ht).2
    rw [h, ZMod.val_zero] at h'
    exact (Nat.ne_of_gt (mem_Ico.mp ht).1) h'.symm
  have form : ((t : ZMod p)-1)^2 * (t : ZMod p)⁻¹ = (t : ZMod p) + (t : ZMod p)⁻¹ - 2 := by
    field_simp
    ring
  unfold g
  rw [form]
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
    OMA.S_mo_338748.inv, ZMod.natCast_zmod_val]
    using (reduce ((t : ℤ) + OMA.S_mo_338748.inv p t - 2)).symm

end OMA.LiftedJacobi338748

theorem OMA.solution : OMA.R_mo_338748_R1_H3_R1.H1 := OMA.LiftedJacobi338748.power_sum
