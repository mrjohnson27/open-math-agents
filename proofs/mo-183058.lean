import OMAStatements.S_mo_183058
import Mathlib

/-!
# MO 183058: summability of moment ratios for a density bounded above and below

AI-assisted (Claude). Credit @timlantin.
Source: MathOverflow question 183058.

Proof: the numerator is the integral of x^(2k) (1-x)^2 w, which lies between 0 and
C * 2/((2k+1)(2k+2)(2k+3)); the denominator is at least c/(2k+2). Hence each term is
nonnegative and at most (2C/c)/(k+1)^2, and the series converges by comparison.
-/

open MeasureTheory Set

namespace OMA.P183058

lemma mom_bounds (w : ℝ → ℝ) (c C : ℝ)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ w x ∧ w x ≤ C)
    (hi : IntervalIntegrable w MeasureTheory.volume 0 1)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) :
    c * (∫ x in (0 : ℝ)..1, f x) ≤ (∫ x in (0 : ℝ)..1, f x * w x) ∧
      (∫ x in (0 : ℝ)..1, f x * w x) ≤ C * (∫ x in (0 : ℝ)..1, f x) := by
  have hfi : IntervalIntegrable f MeasureTheory.volume 0 1 := hf.intervalIntegrable _ _
  have hfw : IntervalIntegrable (fun x => f x * w x) MeasureTheory.volume 0 1 :=
    hi.continuousOn_mul hf.continuousOn
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (hfi.const_mul c) hfw
    intro x hx
    have h1 := hw x hx
    have h2 := hf0 x hx
    nlinarith
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one hfw (hfi.const_mul C)
    intro x hx
    have h1 := hw x hx
    have h2 := hf0 x hx
    nlinarith

lemma int_pow (n : ℕ) : (∫ x in (0 : ℝ)..1, x ^ n) = 1 / ((n : ℝ) + 1) := by
  rw [integral_pow]
  simp

end OMA.P183058

open OMA.P183058 OMA.S_mo_183058 in
set_option maxHeartbeats 750000 in
theorem OMA.solution : type_of% @OMA.S_mo_183058.main := by
  intro w c C hc hw hi _
  have hs : Summable (fun k : ℕ => (2 * C / c) * (1 / ((k : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using h
  refine Summable.of_norm_bounded hs fun k => ?_
  unfold moment
  have hcC : c ≤ C := le_trans (hw 0 (by simp)).1 (hw 0 (by simp)).2
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hint : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ => x ^ n * w x) MeasureTheory.volume 0 1 :=
    fun n => hi.continuousOn_mul (continuous_pow n).continuousOn
  have hpi : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ => x ^ n) MeasureTheory.volume 0 1 :=
    fun n => (continuous_pow n).intervalIntegrable _ _
  -- denominator
  have hD := (mom_bounds w c C hw hi (fun x => x ^ (2*k+1)) (continuous_pow _)
    (fun x hx => pow_nonneg hx.1 _)).1
  rw [int_pow] at hD
  push_cast at hD
  -- numerator
  have hN := mom_bounds w c C hw hi (fun x => x ^ (2*k) - 2 * x ^ (2*k+1) + x ^ (2*k+2))
    (by fun_prop)
    (fun x hx => by
      have : x ^ (2*k) - 2 * x ^ (2*k+1) + x ^ (2*k+2) = x ^ (2*k) * (1 - x) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _))
  rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint _) ((hint _).const_mul 2),
      ← intervalIntegral.integral_add ((hint _).sub ((hint _).const_mul 2)) (hint _)]
  have e2 : (∫ x in (0 : ℝ)..1, (x ^ (2*k) - 2 * x ^ (2*k+1) + x ^ (2*k+2)))
      = 2 / ((2 * (k : ℝ) + 1) * (2 * k + 2) * (2 * k + 3)) := by
    rw [intervalIntegral.integral_add ((hpi _).sub ((hpi _).const_mul 2)) (hpi _),
      intervalIntegral.integral_sub (hpi _) ((hpi _).const_mul 2),
      intervalIntegral.integral_const_mul, int_pow, int_pow, int_pow]
    push_cast
    field_simp
    ring
  rw [e2] at hN
  simp only [add_mul,sub_mul,mul_assoc] at hN
  rw [show (2:ℝ)*k+1+1 = 2*k+2 by ring] at hD
  have hp := lt_of_lt_of_le (by positivity) hD
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (le_trans (by positivity) hN.1) hp.le)]
  refine (div_le_div₀ (by positivity) hN.2 (by positivity) hD).trans ?_
  field_simp
  nlinarith
