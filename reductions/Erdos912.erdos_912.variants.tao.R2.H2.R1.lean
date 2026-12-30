import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2

namespace OMA.R_Erdos912_erdos_912_variants_tao_R2_H2_R1

open Filter Finset

/-- Local prime distribution problem. For k near x times the scale, the
interval (n/(k+1), n/k] has predicted prime count 2/x². Only a one-sided
bound at the least favorable endpoint of each fixed window is needed. -/
def H1 : Prop :=
  ∀ a b c : ℝ, 0 < a → a < b → c < (b - a) * (1 - Real.exp (-2 / b ^ 2)) →
    ∀ᶠ n : ℕ in atTop, let t := ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
      c * t ≤ (((Icc 1 n).filter fun k : ℕ =>
        a * t < k ∧ (k : ℝ) ≤ b * t ∧
        ∃ p ∈ range (n+1), Nat.Prime p ∧ n < p ^ 2 ∧ n / p = k).card : ℝ)

/-- Pure quadrature problem. Truncate the integral of 1-exp(-2/x²) on
the positive axis and approximate from below. Integration by parts and
the Gaussian integral give √(2π). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (x c : ℕ → ℝ),
    StrictMono x ∧ 0 < x 0 ∧
    (∀ i ∈ range m, c i < (x (i+1) - x i) * (1 - Real.exp (-2 / x (i+1) ^ 2))) ∧
    Real.sqrt (2 * Real.pi) - ε ≤ ∑ i ∈ range m, c i

theorem main : H1 → H2 → OMA.R_Erdos912_erdos_912_variants_tao_R2.H2 := by
  intro localBound quad ε hε
  obtain ⟨m, x, c, hx, hx0, hc, hsum⟩ := quad ε hε
  let scale := fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
  let B := fun (n i : ℕ) => (Icc 1 n).filter fun k : ℕ =>
    x i * scale n < k ∧ (k : ℝ) ≤ x (i+1) * scale n ∧
    ∃ p ∈ range (n+1), Nat.Prime p ∧ n < p ^ 2 ∧ n / p = k
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ range m,
      c i * scale n ≤ ((B n i).card : ℝ) :=
    (eventually_all_finset _).mpr fun i hi =>
      localBound _ _ _ (hx0.trans_le (hx.monotone (Nat.zero_le i)))
        (hx (Nat.lt_succ_self i)) (hc i hi)
  filter_upwards [hall] with n hn
  have hs : 0 ≤ scale n := by unfold scale; positivity
  have sep (i j : ℕ) (hij : i < j) : Disjoint (B n i) (B n j) := by
    apply disjoint_left.mpr
    intro k hi hj
    exact (mem_filter.mp hj).2.1.not_ge
      ((mem_filter.mp hi).2.2.1.trans
        (mul_le_mul_of_nonneg_right (hx.monotone hij) hs))
  have hd : Set.PairwiseDisjoint (↑(range m) : Set ℕ) (B n) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact sep i j h
    · exact (sep j i h).symm
  have sub : (range m).biUnion (B n) ⊆ n.factorial.factorization.frange := by
    intro k hk
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hk
    obtain ⟨hk', _, _, p, _, hp, hsq, heq⟩ := mem_filter.mp hi
    refine Finsupp.mem_frange.mpr ⟨Nat.ne_of_gt (mem_Icc.mp hk').1, p, ?_⟩
    rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) hsq)]
    simpa [show Ico (1 : ℕ) 2 = {1} by decide] using heq
  have bound := card_le_card sub
  rw [card_biUnion hd] at bound
  refine (mul_le_mul_of_nonneg_right hsum hs).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum hn).trans ?_
  unfold Erdos912.h
  exact_mod_cast bound

end OMA.R_Erdos912_erdos_912_variants_tao_R2_H2_R1
