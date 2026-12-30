import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R1

namespace OMA.R_Erdos950_erdos_950_variants_sum_primes_R1_H1_R1

open Filter Finset
open scoped Topology Nat.Prime

/-- Harmonic sum divided by log x tends to one. -/
def H1 : Prop :=
  let kernel (x h : ℕ) : ℝ :=
    if h ≤ x then 1 / (h : ℝ) else 0
  let weight (x h : ℕ) : ℝ :=
    kernel x h - kernel x (h + 1)
  let model (x : ℕ) : ℝ :=
    ∑ i ∈ range x, weight x (i + 1) * ((↑(i + 1 : ℕ) : ℝ) / Real.log x)
  Tendsto (fun x : ℕ ↦ model x - 1) atTop (𝓝 0)

/-- Absolute error of cumulative pair counts, averaged over window lengths.
The absolute value is taken after summing over both primes. -/
def H2 : Prop :=
  let kernel (x h : ℕ) : ℝ :=
    if h ≤ x then 1 / (h : ℝ) else 0
  let weight (x h : ℕ) : ℝ :=
    kernel x h - kernel x (h + 1)
  let pairs (x h : ℕ) : ℝ :=
    ∑ p ∈ x.primesBelow, ∑ q ∈ p.primesBelow, if p - q ≤ h then (1 : ℝ) else 0
  Tendsto (fun x : ℕ ↦
    (∑ i ∈ range x, |weight x (i + 1) * (pairs x (i + 1) -
      (x.primesBelow.card : ℝ) * ((↑(i + 1 : ℕ) : ℝ) / Real.log x))|) /
        (π x : ℝ)) atTop (𝓝 0)

lemma below (x : ℕ) : x.primesBelow = (range x).filter Prime := by
  ext p
  simp [Nat.mem_primesBelow, Nat.prime_iff]

lemma gap (x d : ℕ) (hd : 0 < d) (hx : d ≤ x) :
    let kernel (x h : ℕ) : ℝ :=
      if h ≤ x then 1 / (h : ℝ) else 0
    let weight (x h : ℕ) : ℝ :=
      kernel x h - kernel x (h + 1)
    (∑ i ∈ range x, weight x (i + 1) * (if d ≤ i + 1 then (1 : ℝ) else 0)) =
      1 / (d : ℝ) := by
  intro kernel weight
  let g := fun i : ℕ ↦ kernel x (max d (i + 1))
  calc
    _ = ∑ i ∈ range x, (g i - g (i + 1)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : d ≤ i + 1
      · simp [g, weight, hi, max_eq_right hi, max_eq_right (show d ≤ i + 1 + 1 by omega)]
      · simp [g, hi, max_eq_left (show i + 1 ≤ d by omega),
          max_eq_left (show i + 1 + 1 ≤ d by omega)]
    _ = g 0 - g x := sum_range_sub' g x
    _ = _ := by
      unfold g
      rw [max_eq_left (show 0 + 1 ≤ d by omega), max_eq_right (show d ≤ x + 1 by omega)]
      simp [kernel, hx]

lemma expand (x : ℕ) :
    let kernel (x h : ℕ) : ℝ :=
      if h ≤ x then 1 / (h : ℝ) else 0
    let weight (x h : ℕ) : ℝ :=
      kernel x h - kernel x (h + 1)
    let pairs (x h : ℕ) : ℝ :=
      ∑ p ∈ x.primesBelow, ∑ q ∈ p.primesBelow, if p - q ≤ h then (1 : ℝ) else 0
    (∑ i ∈ range x, weight x (i + 1) * pairs x (i + 1)) =
      ∑ p ∈ x.primesBelow, Erdos950.f p := by
  intro kernel weight pairs
  simp only [pairs, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_comm]
  unfold Erdos950.f
  rw [← below p]
  refine sum_congr rfl fun q hq ↦ ?_
  have h := Nat.lt_of_mem_primesBelow hp
  have h' : q < p := Nat.lt_of_mem_primesBelow hq
  rw [gap x (p - q) (by omega) (by omega), Nat.cast_sub h'.le]

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_sum_primes_R1.H1 := by
  intro h1 h2
  let kernel (x h : ℕ) : ℝ :=
    if h ≤ x then 1 / (h : ℝ) else 0
  let weight (x h : ℕ) : ℝ :=
    kernel x h - kernel x (h + 1)
  let pairs (x h : ℕ) : ℝ :=
    ∑ p ∈ x.primesBelow, ∑ q ∈ p.primesBelow, if p - q ≤ h then (1 : ℝ) else 0
  let model (x : ℕ) : ℝ :=
    ∑ i ∈ range x, weight x (i + 1) * ((↑(i + 1 : ℕ) : ℝ) / Real.log x)
  change Tendsto (fun x : ℕ ↦ model x - 1) atTop (𝓝 0) at h1
  change Tendsto (fun x : ℕ ↦
    (∑ i ∈ range x, |weight x (i + 1) * (pairs x (i + 1) -
      (x.primesBelow.card : ℝ) * ((↑(i + 1 : ℕ) : ℝ) / Real.log x))|) /
        (π x : ℝ)) atTop (𝓝 0) at h2
  unfold OMA.R_Erdos950_erdos_950_variants_sum_primes_R1.H1
  apply squeeze_zero_norm' (a := fun x : ℕ ↦
    (∑ i ∈ range x, |weight x (i + 1) * (pairs x (i + 1) -
      (x.primesBelow.card : ℝ) * ((↑(i + 1 : ℕ) : ℝ) / Real.log x))|) /
        (π x : ℝ) + ‖model x - 1‖)
  · filter_upwards with x
    let n : ℝ := x.primesBelow.card
    let e := fun i : ℕ ↦ weight x (i + 1) * (pairs x (i + 1) -
      n * ((↑(i + 1 : ℕ) : ℝ) / Real.log x))
    have idn : (∑ p ∈ x.primesBelow, (Erdos950.f p - 1)) =
        (∑ i ∈ range x, e i) + n * (model x - 1) := by
      simp only [e, model, mul_sub, mul_left_comm (weight x _) n,
        sum_sub_distrib, mul_sum, sum_const, nsmul_eq_mul, mul_one]
      rw [expand x]
      unfold n
      ring
    rw [← below x]
    change ‖(∑ p ∈ x.primesBelow, (Erdos950.f p - 1)) / (π x : ℝ)‖ ≤ _
    rw [idn, add_div]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (π x) : (0 : ℝ) ≤ _)]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    · have hn : n ≤ (π x : ℝ) := by
        unfold n
        rw [Nat.primesBelow_card_eq_primeCounting']
        exact_mod_cast Nat.monotone_primeCounting' (Nat.le_succ x)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg (show 0 ≤ n by unfold n; positivity),
        abs_of_nonneg (Nat.cast_nonneg (π x) : (0 : ℝ) ≤ _)]
      by_cases hz : (π x : ℝ) = 0
      · simp [hz]
      apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  · simpa using h2.add h1.norm

end OMA.R_Erdos950_erdos_950_variants_sum_primes_R1_H1_R1
