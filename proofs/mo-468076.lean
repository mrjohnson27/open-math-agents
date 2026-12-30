import OMAStatements.S_mo_468076

-- Problem: Limit of lacunar power series at $1^-$
-- Upstream: formal-conjectures statements/mo-468076.lean:0 (declaration OMA.S_mo_468076.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)

open Filter Topology

namespace OMA.P_mo_468076

/-- For `0 < x < 1` the alternating series is squeezed between its first two truncations. -/
lemma S_mem_Icc (σ : ℕ → ℕ) (hσ : StrictMono σ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ OMA.S_mo_468076.S σ x ∧ OMA.S_mo_468076.S σ x ≤ 1 := by
  have hanti : Antitone (fun n => x ^ σ n) := fun a b hab =>
    pow_le_pow_of_le_one hx0.le hx1.le (hσ.monotone hab)
  have hsum : Summable (fun n => x ^ σ n) :=
    (summable_geometric_of_lt_one hx0.le hx1).comp_injective hσ.injective
  have ht := hsum.tendsto_alternating_series_tsum
  have h1 := hanti.alternating_series_le_tendsto ht 0
  have h2 := hanti.tendsto_le_alternating_series ht 0
  simp only [mul_zero, zero_add, Finset.range_zero, Finset.sum_empty, Finset.sum_range_one,
    pow_zero, one_mul] at h1 h2
  exact ⟨h1, h2.trans (pow_le_one₀ hx0.le hx1.le)⟩

/-- Every limit value lies in `[0, 1]`. -/
lemma part_a (c : ℝ) (h : OMA.S_mo_468076.IsLimitValue c) : c ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨σ, hσ, ht⟩ := h
  apply isClosed_Icc.mem_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  exact S_mem_Icc σ hσ hx.1 hx.2

/-- The exponents `0, 3, 10, 13, 20, 23, ...`. -/
def sig (n : ℕ) : ℕ := 10 * (n / 2) + 3 * (n % 2)

lemma sig_strictMono : StrictMono sig :=
  strictMono_nat_of_lt_succ (fun n => by unfold sig; omega)

lemma part_b : OMA.S_mo_468076.IsLimitValue (3 / 10) := by
  refine ⟨sig,sig_strictMono,?_⟩
  have lim (n : ℕ) : Tendsto (fun x : ℝ => (x^n-1)/(x-1)) (𝓝[<] 1) (𝓝 (n:ℝ)) := by
    simpa [slope_fun_def_field] using
      (((hasDerivAt_id' (1:ℝ)).pow n).tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
  have h := (lim 3).div (lim 10) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x hx
  have hg := hasSum_geometric_of_lt_one (pow_nonneg hx.1.le 10) (pow_lt_one₀ hx.1.le hx.2 (by decide))
  have he : HasSum (fun k => (-1:ℝ)^(2*k) * x^sig (2*k)) (1-x^10)⁻¹ := by
    convert hg using 1
    funext k
    rw [show sig (2*k) = 10*k by unfold sig; omega,pow_mul,pow_mul,neg_one_sq,one_pow,one_mul]
  have ho : HasSum (fun k => (-1:ℝ)^(2*k+1) * x^sig (2*k+1)) (-(x^3 * (1-x^10)⁻¹)) := by
    convert! (hg.mul_left (x^3)).neg using 1
    funext k
    rw [show sig (2*k+1)=10*k+3 by unfold sig;omega,pow_succ,pow_mul,neg_one_sq,one_pow,pow_add,pow_mul]
    ring
  unfold OMA.S_mo_468076.S
  rw [(HasSum.even_add_odd (f := fun n => (-1:ℝ)^n * x^sig n) he ho).tsum_eq,
    Pi.div_apply, div_div_div_cancel_right₀ (sub_ne_zero.mpr hx.2.ne),← neg_div_neg_eq,neg_sub,neg_sub]
  ring

end OMA.P_mo_468076

theorem OMA.solution : type_of% @OMA.S_mo_468076.main :=
  ⟨OMA.P_mo_468076.part_a, OMA.P_mo_468076.part_b⟩
