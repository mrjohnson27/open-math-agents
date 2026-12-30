import OMAStatements.S_arxiv_2511_03861

-- Reduction arxiv-2511.03861.R2 of Ternary Digits of Powers of Two
-- Credit: @Aranduil
import Mathlib
open Filter Finset

/-!
For §1, Conjecture C1 of Roettger and Ren, arXiv:2511.03861.

Consider the quotients of 2^(n+1) by successive powers of three. Group
their residues modulo six into {0,1}, {2,3}, {4,5}. These pairs encode the
corresponding ternary digits of 2^n because halving commutes with taking
the integer quotient. Within a pair, the parity records the incoming carry
under doubling.

Write b₀,b₁,b₂ for the even count minus the odd count in each pair.
Our two hypotheses control only b₀−2b₁+b₂ and b₂−b₀. If these contrasts are
negligible, neither a common parity bias nor a nonuniform starting word
prevents convergence. The two independent digit imbalances contract by
factors +1/2 and −1/2 up to the contrast terms and a boundary correction.
-/

namespace OMA.R_arxiv_2511_03861_R2

/-- Padding a ternary word on the left preserves its nonzero digit counts. -/
private lemma padded (d : ℕ) (hd : d ≠ 0) (k x : ℕ) (hx : x < 3^k) :
    ((Nat.digits 3 x).count d : ℝ) =
      ∑ i ∈ range k, if x / 3^i % 3 = d then (1:ℝ) else 0 := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    by_cases hz : x = 0
    · simp [hz, Ne.symm hd]
    have h : x/3 < 3^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 3)]
      exact pow_succ (3 : ℕ) k ▸ hx
    rw [Nat.digits_eq_cons_digits_div (by decide) hz, List.count_cons,
      sum_range_succ', Nat.cast_add, ih _ h]
    simp [Nat.div_div_eq_div_mul, pow_succ']

private lemma totals (x : ℕ) :
    let l := Nat.digits 3 x
    (l.count 0 : ℝ) + l.count 1 + l.count 2 = l.length := by
  suffices ∀ l : List ℕ, (∀ a ∈ l, a < 3) →
      l.count 0 + l.count 1 + l.count 2 = l.length by
    dsimp only
    exact_mod_cast this (Nat.digits 3 x) (fun _ h => Nat.digits_lt_base (by decide) h)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    have ha := h a (by simp)
    have hl := ih (fun i hi => h i (by simp [hi]))
    interval_cases a <;> simp <;> omega

/-- Convert a residue weight into digit counts before and after halving. -/
private lemma weighted (a b c d t : ℝ) (w : ℕ → ℝ)
    (hw : ∀ q : ℕ, w (q % 6) =
      t + a * (if q % 3 = 1 then 1 else 0) + b * (if q % 3 = 2 then 1 else 0) +
      c * (if q / 2 % 3 = 1 then 1 else 0) + d * (if q / 2 % 3 = 2 then 1 else 0))
    (n : ℕ) :
    let old := Nat.digits 3 (2^n)
    let new := Nat.digits 3 (2^(n+1))
    (∑ i ∈ range new.length, w (2^(n+1) / 3^i % 6)) =
      t * new.length + a * new.count 1 + b * new.count 2 +
      c * old.count 1 + d * old.count 2 := by
  dsimp only
  have hn := Nat.lt_base_pow_length_digits (b := 3) (m := 2^(n+1)) (by decide)
  have ho : 2^n < 3^(Nat.digits 3 (2^(n+1))).length :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) hn
  have halve (i : ℕ) : 2^(n+1) / 3^i / 2 = 2^n / 3^i := by
    rw [Nat.div_div_eq_div_mul, mul_comm (3^i), ← Nat.div_div_eq_div_mul,
      pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [padded 1 (by decide) _ _ hn, padded 2 (by decide) _ _ hn,
    padded 1 (by decide) _ _ ho, padded 2 (by decide) _ _ ho]
  simp only [hw, halve, sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
  ring

private lemma lengths (n : ℕ) :
    let u : ℝ := (Nat.digits 3 (2^n)).length
    let v : ℝ := (Nat.digits 3 (2^(n+1))).length
    0 < u ∧ u ≤ v ∧ v ≤ u + 1 := by
  have h₀ : 0 < (Nat.digits 3 (2^n)).length := by
    rw [Nat.length_digits _ _ (by decide) (by positivity)]
    omega
  have h₁ := Nat.le_length_digits_le 3 (2^n) (2^(n+1))
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have h₂ : (Nat.digits 3 (2^(n+1))).length ≤ (Nat.digits 3 (2^n)).length + 1 := by
    rw [Nat.digits_length_le_iff (by decide : 1 < 3), pow_succ, pow_succ]
    have := Nat.lt_base_pow_length_digits (b := 3) (m := 2^n) (by decide)
    omega
  dsimp only
  exact_mod_cast And.intro h₀ (And.intro h₁ h₂)

private lemma large_lengths :
    Tendsto (fun n : ℕ => ((Nat.digits 3 (2^n)).length : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (3^k : ℕ)] with n hn
  have hk' : k < (Nat.digits 3 (2^n)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 3)]
    exact (hn.trans (Nat.lt_two_pow_self.le))
  exact hk.le.trans (by exact_mod_cast hk'.le)

/-- The nondecreasing scale lets us absorb the initial value and a bounded
error, without needing a rate for the decay of the normalized forcing. -/
private lemma contract (L x E : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) (hm : ∀ n, L n ≤ L (n+1))
    (hE : Tendsto (fun n => E n / L (n+1)) atTop (nhds 0))
    (hr : ∀ n, 2 * |x (n+1)| ≤ |x n| + |E n| + 1) :
    Tendsto (fun n => x n / L n) atTop (nhds 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hE (ε/2) hhalf)
  have bound (n : ℕ) (hn : N ≤ n) : |x n| ≤ |x N| + 1 + ε/2 * L n := by
    induction n, hn using Nat.le_induction with
    | base => linarith [mul_pos hhalf (hp N)]
    | succ i hi ih =>
      have h := hN i hi
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hp (i+1)), div_lt_iff₀ (hp (i+1))] at h
      linarith [hr i, abs_nonneg (x N), mul_le_mul_of_nonneg_left (hm i) hhalf.le]
  filter_upwards [eventually_ge_atTop N, hL.eventually_gt_atTop ((|x N| + 1)/(ε/2))]
    with n hn hlarge
  rw [div_lt_iff₀ hhalf] at hlarge
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hp n), div_lt_iff₀ (hp n)]
  linarith [bound n hn]

private lemma first_weight (q : ℕ) :
    (if (q%6)%2 = 0 then (1 : ℝ) else -1) *
        (if (q%6)/2 = 1 then -2 else 1) =
      1 + (-2 : ℝ) * (if q % 3 = 1 then 1 else 0) +
      (-4 : ℝ) * (if q % 3 = 2 then 1 else 0) +
      1 * (if q / 2 % 3 = 1 then 1 else 0) + 2 * (if q / 2 % 3 = 2 then 1 else 0) := by
  rw [show q%3 = q%6%3 by omega, show q/2%3 = q%6/2 by omega]
  have h := Nat.mod_lt q (by decide : 0 < 6)
  generalize q % 6 = r at h ⊢
  interval_cases r <;> norm_num

private lemma second_weight (q : ℕ) :
    (if (q%6)%2 = 0 then (1 : ℝ) else -1) * (((q%6)/2 : ℕ) - (1:ℝ)) =
      -1 + (2 : ℝ) * (if q % 3 = 1 then 1 else 0) +
      (0 : ℝ) * (if q % 3 = 2 then 1 else 0) +
      1 * (if q / 2 % 3 = 1 then 1 else 0) + 0 * (if q / 2 % 3 = 2 then 1 else 0) := by
  rw [show q%3 = q%6%3 by omega, show q/2%3 = q%6/2 by omega]
  have h := Nat.mod_lt q (by decide : 0 < 6)
  generalize q % 6 = r at h ⊢
  interval_cases r <;> norm_num

private lemma abs_recurrence {u v e l k : ℝ} (hs : 2*v = u + e + (k-l))
    (hl : l ≤ k) (hk : k ≤ l+1) : 2 * |v| ≤ |u| + |e| + 1 := by
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul, hs, abs_le]
  constructor <;> linarith [le_abs_self u, le_abs_self e, neg_le_abs u, neg_le_abs e]

/-- Difference of the two outer biases from twice the central bias. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    let k := (Nat.digits 3 (2^(n+1))).length
    (∑ i ∈ range k,
      let r := 2^(n+1) / 3^i % 6
      (if r%2 = 0 then (1:ℝ) else -1) * (if r/2 = 1 then -2 else 1)) / k)
    atTop (nhds 0)

/-- Difference between the two outer biases. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    let k := (Nat.digits 3 (2^(n+1))).length
    (∑ i ∈ range k,
      let r := 2^(n+1) / 3^i % 6
      (if r%2 = 0 then (1:ℝ) else -1) * ((r/2 : ℕ) - (1:ℝ))) / k)
    atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_03861.main := by
  intro h₁ h₂
  let L : ℕ → ℝ := fun n => (Nat.digits 3 (2^n)).length
  let C : ℕ → ℕ → ℝ := fun d n => (Nat.digits 3 (2^n)).count d
  let X := fun n => C 0 n - C 2 n
  let Y := fun n => 3 * C 1 n - L n
  let w := fun r : ℕ => (if r%2 = 0 then (1:ℝ) else -1) * (if r/2 = 1 then -2 else 1)
  let v := fun r : ℕ => (if r%2 = 0 then (1:ℝ) else -1) * ((r/2 : ℕ) - (1:ℝ))
  let E := fun n : ℕ => ∑ i ∈ range (Nat.digits 3 (2^(n+1))).length, w (2^(n+1) / 3^i % 6)
  let F := fun n : ℕ => ∑ i ∈ range (Nat.digits 3 (2^(n+1))).length, v (2^(n+1) / 3^i % 6)
  have hL : Tendsto L atTop atTop := large_lengths
  have hp : ∀ n, 0 < L n := fun n => (lengths n).1
  have hm : ∀ n, L n ≤ L (n+1) := fun n => (lengths n).2.1
  have hk : ∀ n, L (n+1) ≤ L n + 1 := fun n => (lengths n).2.2
  have total (n : ℕ) : C 0 n + C 1 n + C 2 n = L n := totals (2^n)
  have hx : Tendsto (fun n => X n / L n) atTop (nhds 0) := by
    refine contract L X E hL hp hm h₁ (fun n => abs_recurrence ?_ (hm n) (hk n))
    have en : E n = 1 * L (n+1) + -2 * C 1 (n+1) + -4 * C 2 (n+1) +
        1 * C 1 n + 2 * C 2 n := weighted (-2) (-4) 1 2 1 w first_weight n
    dsimp only [X]
    linarith [total n, total (n+1)]
  have hy : Tendsto (fun n => Y n / L n) atTop (nhds 0) := by
    have hf : Tendsto (fun n => F n / L (n+1)) atTop (nhds 0) := h₂
    have he : Tendsto (fun n => 3 * F n / L (n+1)) atTop (nhds 0) := by
      simpa only [mul_zero, mul_div_assoc] using hf.const_mul (3:ℝ)
    refine contract L Y (fun n => 3 * F n) hL hp hm he ?_
    intro n
    have fn : F n = -1 * L (n+1) + 2 * C 1 (n+1) + 0 * C 2 (n+1) +
        1 * C 1 n + 0 * C 2 n := weighted 2 0 1 0 (-1) v second_weight n
    have hs : 2 * Y (n+1) = -Y n + 3 * F n + (L (n+1) - L n) := by
      dsimp only [Y]
      linarith
    simpa only [abs_neg] using abs_recurrence hs (hm n) (hk n)
  have hconst : Tendsto (fun _ : ℕ => (1:ℝ)/3) atTop (nhds (1/3)) := tendsto_const_nhds
  intro d
  change Tendsto (fun n => C d.val n / L n) atTop (nhds ((1:ℝ)/3))
  fin_cases d
  · have h := (hconst.sub (hy.div_const 6)).add (hx.div_const 2)
    simp only [zero_div, sub_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change 1/3 - Y n / L n / 6 + X n / L n / 2 = C 0 n / L n
    dsimp only [X, Y]
    field_simp [(hp n).ne']
    linarith [total n]
  · have h := hconst.add (hy.div_const 3)
    simp only [zero_div, add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change 1/3 + Y n / L n / 3 = C 1 n / L n
    dsimp only [Y]
    field_simp [(hp n).ne']
    ring
  · have h := (hconst.sub (hy.div_const 6)).sub (hx.div_const 2)
    simp only [zero_div, sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change 1/3 - Y n / L n / 6 - X n / L n / 2 = C 2 n / L n
    dsimp only [X, Y]
    field_simp [(hp n).ne']
    linarith [total n]

end OMA.R_arxiv_2511_03861_R2
