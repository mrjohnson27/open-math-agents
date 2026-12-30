import OMAStatements.S_oeis_a234604
import Mathlib

-- Reduction oeis-a234604.R2
-- Credit: @thatoneguy006
/-!
Schoenfield's conjecture for OEIS A234604. We use @nixhound's small
coordinate observation and adapt the normalization from @para1lel's R1
(PR 256551). Both endpoints here lie below the same elementary quantity
exp(1+t) - exp(1) t². Only its distance to the integer below it matters.
-/

namespace OMA.R_oeis_a234604_R2

open Real
open OMA.S_oeis_a234604 (t F)

/-- Finite set of indices before the one-sided estimate applies. -/
def H1 : Prop := ∀ n : ℕ, 13 < n → n < 66 → ∀ l u : ℝ, 0 < l → l < u →
    exp (1 + n / u) = l → exp (1 + n / l) = u → ⌊u⌋ = ⌊F n⌋

/-- A lower bound on a single fractional part, independent of the cycle. -/
def H2 : Prop := ∀ n : ℕ, 66 ≤ n →
    let s := t n ^ 2 * exp (-(t n))
    let X := exp (1 + t n) * (1 - s)
    (⌊X⌋ : ℝ) ≤ X - 4 * exp (1 + t n) * s ^ 2

lemma quadratic_tangent {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 4 ≤ exp x := by
  calc
    _ = (x / 2 + 1) ^ 2 := by ring
    _ ≤ exp (x / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (add_one_le_exp (x / 2)) 2
    _ = exp x := by rw [pow_two, ← exp_add, add_halves]

lemma exp_small {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1 / 2) : exp x ≤ 1 + 2 * x := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 - x by linarith)
  calc
    _ ≤ exp (-x) * exp x :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-x)]) (exp_pos _).le
    _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    _ ≤ _ := by nlinarith

lemma exp_third {c : ℝ} (hc : 24 ≤ c) : 5 * c ^ 2 ≤ exp (c / 3) := by
  have he : (54 : ℝ) ≤ exp 4 := by
    calc
      _ ≤ (2.718 : ℝ) ^ 4 := by norm_num
      _ ≤ exp 1 ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4
      _ = exp 4 := by simpa using (exp_nat_mul 1 4).symm
  have h : 9 * c / 4 ≤ exp (c / 6) := by
    calc
      _ ≤ 54 * (c / 6 - 4 + 1) := by linarith
      _ ≤ exp 4 * exp (c / 6 - 4) :=
        mul_le_mul he (add_one_le_exp _) (by linarith) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  calc
    _ ≤ (9 * c / 4) ^ 2 := by nlinarith [sq_nonneg c]
    _ ≤ exp (c / 6) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    _ = _ := by rw [pow_two, ← exp_add]; congr 1; ring

lemma small_branch {c b a : ℝ} (hc : 24 ≤ c) (hba : b < a)
    (hb : b = c * exp (-a)) (ha : a = c * exp (-b)) :
    0 < b ∧ b < 1 ∧ c * b ≤ 1 / 5 := by
  have hc0 : 0 < c := by linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b < 1 := by
    have he : a = b * exp (a - b) := by
      calc
        a = c * exp (-b) := ha
        _ = c * (exp (-a) * exp (a - b)) := by
          rw [← exp_add, show -a + (a - b) = -b by ring]
        _ = _ := by rw [← mul_assoc, ← hb]
    by_contra! hge
    have hlt := mul_lt_mul_of_pos_left (add_one_lt_exp (sub_ne_zero.mpr hba.ne')) hb0
    have hm := mul_le_mul_of_nonneg_right hge (sub_nonneg.mpr hba.le)
    nlinarith only [he, hlt, hm]
  have ha3 : c / 3 ≤ a := by
    have h : (1 / 3 : ℝ) ≤ exp (-b) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (exp_pos _) <|
        (exp_le_exp.mpr hb1.le).trans exp_one_lt_three.le
    nlinarith only [ha, mul_le_mul_of_nonneg_left h hc0.le]
  refine ⟨hb0, hb1, ?_⟩
  rw [hb, ← mul_assoc, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos a)).mpr
  nlinarith only [(exp_third hc).trans (exp_le_exp.mpr ha3)]

set_option maxHeartbeats 800000 in
lemma cycle_strip {c b a s : ℝ} (hc : 24 ≤ c) (hba : b < a)
    (hb : b = c * exp (-a)) (ha : a = c * exp (-b)) (hs : s = c ^ 2 * exp (-c)) :
    s ≤ 1 / 5 ∧ 1 - s - 4 * s ^ 2 ≤ exp (-(c - a)) ∧ exp (-(c - a)) ≤ 1 - s := by
  let d := c - a
  have hc0 : 0 < c := by linarith
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  obtain ⟨hb0, hb1, hr⟩ := small_branch hc hba hb ha
  have hd0 : 0 ≤ d := by
    have h := exp_le_one_iff.mpr (neg_nonpos.mpr hb0.le)
    unfold d
    nlinarith only [ha, mul_le_mul_of_nonneg_left h hc0.le]
  have hd : d ≤ c * b := by
    unfold d
    nlinarith only [ha, mul_le_mul_of_nonneg_left (add_one_le_exp (-b)) hc0.le]
  have hrid : s * exp d = c * b := by
    rw [hs, mul_assoc, ← exp_add, show -c + d = -a by unfold d; ring, hb]
    ring
  have hsle : s ≤ c * b := by
    rw [← hrid]
    exact le_mul_of_one_le_right hs0 (one_le_exp_iff.mpr hd0)
  refine ⟨hsle.trans hr, ?_, ?_⟩
  · have hu := exp_small hd0 (by linarith)
    have hd2 : d ≤ 2 * s := by
      have h : exp d ≤ 2 := by linarith
      nlinarith only [hd, hrid, mul_le_mul_of_nonneg_left h hs0]
    have hu' : exp d ≤ 1 + 4 * s := by nlinarith only [hu, hd2]
    change 1 - s - 4 * s ^ 2 ≤ exp (-d)
    nlinarith only [hd, hrid, mul_le_mul_of_nonneg_left hu' hs0, add_one_le_exp (-d)]
  · have ha0 := hb0.trans hba
    have hprod : a * exp b = c := by
      rw [ha, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    have hl : c * b ≤ d * (1 + b) := by
      unfold d
      nlinarith only [hprod, mul_le_mul_of_nonneg_left (add_one_le_exp b) ha0.le]
    have h4 : 4 * b ≤ d := by
      nlinarith only [hl, mul_le_mul_of_nonneg_left hb1.le hd0,
        mul_le_mul_of_nonneg_right hc hb0.le, hb0]
    have he : 1 ≤ (1 - s) * exp d := by
      nlinarith only [quadratic_tangent hd0, hrid, hl,
        mul_le_mul_of_nonneg_left h4 hd0]
    change exp (-d) ≤ 1 - s
    rw [Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (exp_pos _)).mpr he

set_option maxHeartbeats 500000 in
lemma formula_strip {s : ℝ} (hs : 0 ≤ s) (hb : s ≤ 1 / 5) :
    1 - s - 4 * s ^ 2 ≤ exp (-(s * exp s)) ∧ exp (-(s * exp s)) ≤ 1 - s := by
  let v := s * exp s
  have hv : s + s ^ 2 ≤ v := by
    unfold v
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp s) hs]
  have hsv : s ≤ v := by nlinarith
  have hv0 := hs.trans hsv
  constructor
  · have he := exp_small hs (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left he hs, sq_nonneg s,
      add_one_le_exp (-(s * exp s))]
  · have hq : 1 + s + 5 * s ^ 2 / 4 ≤ exp v := by
      nlinarith only [quadratic_tangent hv0, hv, pow_le_pow_left₀ hs hsv 2]
    have hu : 1 ≤ (1 - s) * exp v := by
      calc
        _ ≤ (1 - s) * (1 + s + 5 * s ^ 2 / 4) := by
          nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg s)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (by linarith)
    change exp (-v) ≤ 1 - s
    rw [Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (exp_pos _)).mpr hu

lemma floor_strip {E s z : ℝ} (he : 0 < E)
    (h : (⌊E * (1 - s)⌋ : ℝ) ≤ E * (1 - s) - 4 * E * s ^ 2)
    (hz : 1 - s - 4 * s ^ 2 ≤ z ∧ z ≤ 1 - s) :
    ⌊E * z⌋ = ⌊E * (1 - s)⌋ := by
  apply Int.floor_eq_iff.mpr
  constructor
  · nlinarith only [h, mul_le_mul_of_nonneg_left hz.1 he.le]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz.2 he.le) (Int.lt_floor_add_one _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234604.main := by
  intro hsmall hgap n hn l u hl hlu hel heu
  by_cases hsml : n < 66
  · exact hsmall n hn hsml l u hl hlu hel heu
  have hn66 : 66 ≤ n := by omega
  let c := t n
  let s := c ^ 2 * exp (-c)
  let b := (n : ℝ) / u
  let a := (n : ℝ) / l
  have hn' : (66 : ℝ) ≤ n := by exact_mod_cast hn66
  have hc : 24 ≤ c := by
    change 24 ≤ (n : ℝ) / exp 1
    apply (le_div_iff₀ (exp_pos _)).mpr
    linarith [exp_one_lt_d9]
  have hba : b < a := div_lt_div_of_pos_left (by linarith : 0 < (n : ℝ)) hl hlu
  have hb : b = c * exp (-a) := by
    change (n : ℝ) / u = ((n : ℝ) / exp 1) * exp (-(n / l))
    rw [← heu, exp_add, Real.exp_neg, div_mul_eq_div_div, div_eq_mul_inv ((n : ℝ) / exp 1)]
  have ha : a = c * exp (-b) := by
    change (n : ℝ) / l = ((n : ℝ) / exp 1) * exp (-(n / u))
    rw [← hel, exp_add, Real.exp_neg, div_mul_eq_div_div, div_eq_mul_inv ((n : ℝ) / exp 1)]
  obtain ⟨hsb, lo, hi⟩ := cycle_strip hc hba hb ha (show s = c ^ 2 * exp (-c) by rfl)
  have hs : 0 ≤ s := by unfold s; positivity
  have hu : u = exp (1 + c) * exp (-(c - a)) := by
    rw [← exp_add, show 1 + c + -(c - a) = 1 + a by ring]
    exact heu.symm
  have hf : F n = exp (1 + c) * exp (-(s * exp s)) := by
    rw [← exp_add]
    change exp (-exp (c ^ 2 / exp c - c) * c ^ 2 + c + 1) = _
    rw [div_eq_mul_inv, ← Real.exp_neg]
    change exp (-exp (s - c) * c ^ 2 + c + 1) = _
    rw [sub_eq_add_neg s c, exp_add s (-c)]
    congr 1
    unfold s
    ring
  have h : (⌊exp (1 + c) * (1 - s)⌋ : ℝ) ≤
      exp (1 + c) * (1 - s) - 4 * exp (1 + c) * s ^ 2 := hgap n hn66
  rw [hu, hf]
  exact (floor_strip (exp_pos _) h ⟨lo, hi⟩).trans
    (floor_strip (exp_pos _) h (formula_strip hs hsb)).symm

end OMA.R_oeis_a234604_R2
