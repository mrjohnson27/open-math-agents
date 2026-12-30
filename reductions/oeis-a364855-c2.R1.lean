import OMAStatements.S_oeis_a364855_c2

-- Credit: @Aranduil

/-!
For A364855 the fractional logarithms are successive ternary shifts of
log10(3). The two sufficient conditions concern the empirical law of a
shift. H1 asks that its first ternary digit become uniform. H2 asks for
asymptotic independence of that digit and the fractional tail.

Together they give a recursion for the empirical distribution function.
The error at a fixed cut contracts by 1/3 plus a term tending to zero.
Iteration gives uniform distribution at every fixed cut. We then pass
to the actual decimal digits via the exact integer leading-place quotient.
No normality assertion is assumed as a theorem.
-/

namespace OMA.R_oeis_a364855_c2_R1
open OMA.S_oeis_a364855_c2 Filter Finset
open scoped Topology

def H1 : Prop :=
  let F := fun (N : ℕ) (t : ℝ) =>
    (((range N).filter fun n => Int.fract ((3:ℝ)^n * Real.logb 10 3) < t).card : ℝ) / N
  ∀ j : Fin 4, Tendsto (fun N => F N (j.val / 3)) atTop (𝓝 ((j.val : ℝ)/3))

def H2 : Prop :=
  let F := fun (N : ℕ) (t : ℝ) =>
    (((range N).filter fun n => Int.fract ((3:ℝ)^n * Real.logb 10 3) < t).card : ℝ) / N
  ∀ j : Fin 3, ∀ t ∈ Set.Icc (0:ℝ) 1,
    Tendsto (fun N => F N ((j.val+t)/3) - F N (j.val / 3) -
      (F N (((j.val:ℝ)+1)/3) - F N (j.val / 3)) * F N t) atTop (𝓝 0)

lemma leading_iff (n d : ℕ) (hd : 0 < d) :
    initialDigit n = d ↔
      Real.logb 10 d ≤ Int.fract ((3:ℝ)^n * Real.logb 10 3) ∧
      Int.fract ((3:ℝ)^n * Real.logb 10 3) < Real.logb 10 ((d:ℝ)+1) := by
  let m : ℕ := 3 ^ (3 ^ n)
  let e := Nat.log 10 m
  have hm : 0 < m := by unfold m; positivity
  have high : m / 10^e < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [e, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) m
  have digit : initialDigit n = m / 10^e := by
    change (Nat.digits 10 m).getLast?.getD 0 = _
    rw [List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD,
      Nat.length_digits 10 m (by decide) hm.ne', Nat.add_sub_cancel,
      Nat.getD_digits _ _ (by decide), Nat.mod_eq_of_lt high]
  have logm : (3:ℝ)^n * Real.logb 10 3 = Real.logb 10 m := by
    unfold m
    push_cast
    rw [Real.logb_pow 10 3 (3^n)]
    push_cast
    rfl
  have floor : ⌊Real.logb 10 m⌋ = (e:ℤ) := by
    simpa [e, Int.log_natCast] using
      (Real.floor_logb_natCast (b := 10) (Nat.cast_nonneg (α := ℝ) m))
  have frac : Int.fract ((3:ℝ)^n * Real.logb 10 3) =
      Real.logb 10 ((m:ℝ) / 10^e) := by
    rw [logm, Int.fract, floor, Real.logb_div (by positivity) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    simp
  rw [digit, frac, Real.logb_le_logb (by norm_num) (by positivity) (by positivity),
    Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity),
    le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have he : 0 < (10:ℕ)^e := by positivity
  have test : m / 10^e = d ↔ d*10^e ≤ m ∧ m < (d+1)*10^e := by
    rw [← Nat.le_div_iff_mul_le he, ← Nat.div_lt_iff_lt_mul he]
    omega
  exact_mod_cast test

lemma cdf_limit (F : ℕ → ℝ → ℝ)
    (hb : ∀ N t, t ∈ Set.Icc (0:ℝ) 1 → F N t ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ j : Fin 3, ∀ t ∈ Set.Icc (0:ℝ) 1,
      Tendsto (fun N => F N ((j.val+t)/3) - F N t/3) atTop (𝓝 ((j.val:ℝ)/3))) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (fun N => F N t) atTop (𝓝 t) := by
  have decay (k : ℕ) : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∀ᶠ N in atTop, |F N t - t| ≤ (2/3:ℝ)^k := by
    induction k with
    | zero =>
      intro t ht
      filter_upwards with N
      obtain ⟨hl,hu⟩ := hb N t ht
      rw [pow_zero, abs_le]
      constructor <;> linarith [ht.1,ht.2]
    | succ k ih =>
      intro t ht
      have split : ∃ j : Fin 3, 3*t - j.val ∈ Set.Icc (0:ℝ) 1 := by
        by_cases a : 3*t ≤ 1
        · exact ⟨0, by norm_num; constructor <;> linarith [ht.1]⟩
        by_cases b : 3*t ≤ 2
        · exact ⟨1, by norm_num; constructor <;> linarith⟩
        exact ⟨2, by norm_num; constructor <;> linarith [ht.2]⟩
      obtain ⟨j,hj⟩ := split
      let u := 3*t - j.val
      have hu : (j.val + u)/3 = t := by unfold u; ring
      have err := Metric.tendsto_nhds.mp (hc j u hj)
        ((2/3:ℝ)^k / 3) (by positivity)
      filter_upwards [ih u hj, err] with N hn hn'
      rw [Real.dist_eq, hu, abs_lt] at hn'
      rw [abs_le] at hn
      rw [abs_le, pow_succ]
      change -(2/3:ℝ)^k ≤ F N u - u ∧ _ at hn
      constructor <;> linarith
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (by norm_num : (2/3:ℝ) < 1)
  filter_upwards [decay k t ht] with N hn
  rw [Real.dist_eq]
  exact hn.trans_lt hk

lemma combine (F : ℕ → ℝ → ℝ)
    (hb : ∀ N t, t ∈ Set.Icc (0:ℝ) 1 → F N t ∈ Set.Icc (0:ℝ) 1)
    (h1 : ∀ j : Fin 4, Tendsto (fun N => F N (j.val / 3)) atTop (𝓝 ((j.val : ℝ)/3)))
    (h2 : ∀ j : Fin 3, ∀ t ∈ Set.Icc (0:ℝ) 1,
      Tendsto (fun N => F N ((j.val+t)/3) - F N (j.val / 3) -
        (F N (((j.val:ℝ)+1)/3) - F N (j.val / 3)) * F N t) atTop (𝓝 0)) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (fun N => F N t) atTop (𝓝 t) := by
  apply cdf_limit F hb
  intro j t ht
  let a := (j.val : ℝ) / 3
  let b := ((j.val : ℝ) + 1) / 3
  have ha : Tendsto (fun N => F N a) atTop (𝓝 a) := h1 j.castSucc
  have hu : Tendsto (fun N => F N b) atTop (𝓝 b) := by
    simpa [b] using h1 j.succ
  have mass : Tendsto (fun N => F N b - F N a) atTop (𝓝 (1/3)) := by
    have e : b-a = 1/3 := by unfold a b; ring
    rw [← e]
    exact hu.sub ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp ha _ he,
    Metric.tendsto_nhds.mp mass _ he, Metric.tendsto_nhds.mp (h2 j t ht) _ he]
      with N hA hB hC
  change dist (F N ((j.val+t)/3) - F N a - (F N b - F N a) * F N t) 0 < _ at hC
  change dist (F N ((j.val+t)/3) - F N t/3) a < ε
  rw [Real.dist_eq, abs_lt] at hA hB hC ⊢
  obtain ⟨hl,hr⟩ := hb N t ht
  have low := mul_le_mul_of_nonneg_right hB.1.le hl
  have high := mul_le_mul_of_nonneg_right hB.2.le hl
  have small := mul_le_mul_of_nonneg_left hr he.le
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364855_c2.main := by
  intro h1 h2 d
  let u := fun n : ℕ => Int.fract ((3:ℝ)^n * Real.logb 10 3)
  let below := fun (N : ℕ) (t : ℝ) => (range N).filter (fun n => u n < t)
  let F := fun (N : ℕ) (t : ℝ) => ((below N t).card : ℝ) / N
  have hb (N : ℕ) (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) 1) : F N t ∈ Set.Icc (0:ℝ) 1 := by
    have le : (below N t).card ≤ N := (card_filter_le _ _).trans (card_range N).le
    unfold F
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast le) (by positivity)⟩
  have lim := combine F hb h1 h2
  have hd : (d.val:ℝ) ≤ 8 := by exact_mod_cast (show d.val ≤ 8 by omega)
  have cut (x : ℝ) (hx : 1 ≤ x) (hx' : x ≤ 10) :
      Real.logb 10 x ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨Real.logb_nonneg (by norm_num) hx, ?_⟩
    exact (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<10)
      (by linarith : 0 < x) hx').trans (Real.logb_self_eq_one (by norm_num)).le
  let a := Real.logb 10 ((d.val:ℝ)+1)
  let b := Real.logb 10 ((d.val:ℝ)+2)
  have ab : a ≤ b := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have la := lim a (cut _ (by simp) (by linarith))
  have lb := lim b (cut _ (by linarith [Nat.cast_nonneg (α := ℝ) d.val]) (by linarith))
  have mass : Real.log (((d.val:ℝ)+2) / ((d.val:ℝ)+1)) / Real.log 10 = b - a := by
    exact Real.logb_div (b := 10) (by positivity) (by positivity)
  unfold HasFrequency
  rw [mass]
  apply (lb.sub la).congr'
  filter_upwards with N
  have subset : below N a ⊆ below N b := by
    intro n hn
    obtain ⟨hr,hn⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hr,hn.trans_le ab⟩
  have counts : (range N).filter (fun n => initialDigit n = d.val+1) =
      below N b \ below N a := by
    ext n
    simp only [below, Finset.mem_sdiff, mem_filter, leading_iff n (d.val+1) (by omega)]
    have e : (d.val:ℝ)+1+1 = d.val+2 := by ring
    simp only [u, a, b, Nat.cast_add, Nat.cast_one, e]
    grind
  unfold F
  rw [counts,card_sdiff_of_subset subset,Nat.cast_sub (card_le_card subset), sub_div]
end OMA.R_oeis_a364855_c2_R1
