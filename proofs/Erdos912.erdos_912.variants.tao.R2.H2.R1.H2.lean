import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2_H2_R1

/-! Strict lower sums from shifted increments of a Gaussian antiderivative. -/

open Filter Finset MeasureTheory Real
open scoped Topology

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R2_H2_R1.H2 := by
  intro ε hε
  let g := fun u : ℝ => exp (-2 * u ^ 2)
  let G := fun v : ℝ => ∫ u in (0 : ℝ)..v, g u
  have hg : Continuous g := by unfold g; fun_prop
  have hG (v : ℝ) : HasDerivAt G (g v) v :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  let f := fun x : ℝ => 1 - exp (-2 / x ^ 2)
  let F := fun x : ℝ => x * f x - 4 * G x⁻¹
  have hF (x : ℝ) (hx : 0 < x) : HasDerivAt F (f x) x := by
    have H := hasDerivAt_id' x
    have D := (hasDerivAt_const x (-2 : ℝ)).div (H.pow 2) (pow_ne_zero 2 hx.ne')
    have E := (H.mul (D.exp.const_sub 1)).sub
      (((hG x⁻¹).comp x (H.inv hx.ne')).const_mul 4)
    convert E using 1 <;> try rfl
    unfold f g
    simp only [Pi.div_apply, Pi.pow_apply, inv_pow, ← div_eq_mul_inv]
    field_simp
    <;> ring
  have lim : Tendsto G atTop (𝓝 (√(π / 2) / 2)) := by
    rw [← integral_gaussian_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).integrableOn tendsto_id
  obtain ⟨B, hB, hbig, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((lim.eventually (lt_mem_nhds (show √(π / 2) / 2 - ε / 12 < √(π / 2) / 2 by linarith))).and
      (tendsto_inv_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))))).exists
  let d := B⁻¹ / 2
  have hd : 0 < d := by unfold d; positivity
  let x := fun i : ℕ => (i + 1 : ℝ) * d
  have hx : StrictMono x := by
    intro i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij : (i : ℝ) + 1 < (j : ℝ) + 1) hd
  have xp (i : ℕ) : 0 < x i := by unfold x; positivity
  have xt : Tendsto (fun i : ℕ => x (i+1)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ) * d)
    · intro i
      apply mul_le_mul_of_nonneg_right _ hd.le
      push_cast
      linarith
    · exact tendsto_natCast_atTop_atTop.atTop_mul_const hd
  have L := (hG 0).continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp xt)
  obtain ⟨m, hm⟩ := (L.eventually (gt_mem_nhds (show G 0 < ε / 12 by
    simp only [G, intervalIntegral.integral_same]; linarith))).exists
  refine ⟨m, x, fun i => F (x (i+1+1)) - F (x (i+1)), hx, xp 0, ?_, ?_⟩
  · intro i _
    have hi : x (i+1) < x (i+1+1) := hx (Nat.lt_succ_self (i+1))
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope F f hi
      (fun z hz => (hF z ((xp _).trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hF z ((xp _).trans hz.1))
    have hlt : f y < f (x (i+1)) := by
      apply sub_lt_sub_left
      apply exp_lt_exp.mpr
      have hp := xp (i+1)
      have hy' := hp.trans hy.1
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_lt_sq' (by linarith : -y < x (i+1)) hy.1]
    rw [eq_div_iff (sub_pos.mpr hi).ne'] at he
    dsimp only
    rw [← he, mul_comm]
    have eq : x (i+1+1) - x (i+1) = x (i+1) - x i := by unfold x; push_cast; ring
    rw [eq]
    exact mul_lt_mul_of_pos_left hlt (sub_pos.mpr (hx (Nat.lt_succ_self i)))
  · rw [show (∑ i ∈ range m, (F (x (i+1+1)) - F (x (i+1)))) =
        F (x (m+1)) - F (x (0+1)) from sum_range_sub (fun i => F (x (i+1))) m]
    have root : √(2 * π) = 4 * (√(π / 2) / 2) := by
      rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      ring
    have start : x (0+1) = B⁻¹ := by norm_num [x, d]; ring
    have hp : 0 ≤ x (m+1) * f (x (m+1)) := by
      apply mul_nonneg (xp _).le
      exact sub_nonneg.mpr (exp_le_one_iff.mpr (by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
    have hb : B⁻¹ * f B⁻¹ ≤ B⁻¹ :=
      mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le)
    change G (x (m+1))⁻¹ < ε / 12 at hm
    unfold F
    rw [root, start, inv_inv]
    linarith
