import OMAStatements.S_oeis_a227375
import Mathlib

/-!
# OEIS A227375: the continued fraction 1/(1 - x(1-x^6)/(1 - x^2(1-x^7)/(1 - ...))) equals Mathar's rational generating function

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Put S = 1 + x + x^2 + x^3 and Q_k = 1 - S x^k + x^2 S x^(2k). Polynomial identity: Q_(k+1) - x^k
Q_(k+2) = (1 - x^(k+4)) Q_k (compare coefficients of powers of t = x^k, using xS + 1 = S + x^4).
Rather than taking a difference of two reciprocals, clear the denominator in the
approximation error. A step multiplies that error by x^k times the new convergent.
-/

open OMA.S_oeis_a227375

namespace OMA.A227375Proof

open PowerSeries

noncomputable def S : PowerSeries ℚ := 1 + X + X ^ 2 + X ^ 3

noncomputable def Q (k : ℕ) : PowerSeries ℚ :=
  1 - S * X ^ k + X ^ 2 * S * X ^ (2 * k)

noncomputable def F (k : ℕ) : PowerSeries ℚ :=
  Q (k + 1) * ((1 - X ^ (k + 4)) * Q k)⁻¹

lemma Q_identity (k : ℕ) :
    Q (k + 1) - X ^ k * Q (k + 2) = (1 - X ^ (k + 4)) * Q k := by
  simp only [Q, S, Nat.mul_add, pow_add, pow_mul]
  ring

lemma err (d k : ℕ) (hk : 1 ≤ k) :
    (X:ℚ⟦X⟧)^(d+1) ∣ cf d k * ((1-X^(k+4))*Q k) - Q (k+1) := by
  induction d generalizing k with
  | zero =>
    rw [cf,pow_one,X_dvd_iff]
    simp [Q,show k ≠ 0 by omega]
  | succ d ih =>
    let B := 1-X^k*(1-X^(k+5))*cf d (k+1)
    have hb : B⁻¹*B = 1 := PowerSeries.inv_mul_cancel _ (by simp [B,show k ≠ 0 by omega])
    have h : (X:ℚ⟦X⟧)^(d+1+1) ∣ B⁻¹ * (X^k *
        (cf d (k+1)*((1-X^(k+5))*Q (k+1))-Q (k+2))) := by
      apply dvd_mul_of_dvd_right
      rw [pow_succ']
      nth_rw 1 [←pow_one (X:ℚ⟦X⟧)]
      exact mul_dvd_mul (pow_dvd_pow X hk) (ih _ (by omega))
    convert h using 1
    rw [cf,←Q_identity]
    unfold B at *
    linear_combination Q (k+1)*hb

lemma F_one : F 1 = conjectured := by
  have hQ1 : Q 1 = (X : PowerSeries ℚ) ^ 7 + X ^ 6 + X ^ 5 - X ^ 3 - X ^ 2 - X + 1 := by
    norm_num [Q, S]
    ring
  have hQ2 : Q 2 = ((X : PowerSeries ℚ) ^ 4 + X - 1) *
      (X ^ 5 + X ^ 4 + X ^ 3 - X - 1) := by
    norm_num [Q, S]
    ring
  have hfac : (1 - (X : PowerSeries ℚ) ^ 5) =
      -((X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) := by ring
  have hneg (a : PowerSeries ℚ) : (-a)⁻¹ = -a⁻¹ := by
    simpa using PowerSeries.smul_inv (-1 : ℚ) a
  simp only [F, show 1 + 1 = 2 by omega, show 1 + 4 = 5 by omega, hQ1, hQ2, hfac,
    neg_mul, hneg, conjectured]
  ring

end OMA.A227375Proof

open PowerSeries OMA.A227375Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a227375.main := by
  intro n d hnd
  let D : ℚ⟦X⟧ := (1-X^(1+4))*Q 1
  have hd : D*D⁻¹=1 := PowerSeries.mul_inv_cancel _ (by simp [D,Q])
  rw [← F_one,← sub_eq_zero,← map_sub]
  apply X_pow_dvd_iff.mp _ n (show n < d+2 by omega)
  convert dvd_mul_of_dvd_left (err (d+1) 1 le_rfl) D⁻¹ using 1
  unfold F
  unfold D at *
  linear_combination -(cf (d+1) 1)*hd
