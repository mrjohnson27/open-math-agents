import OMAStatements.S_mo_37363
import Mathlib

namespace OMA.P37363
open MeasureTheory

noncomputable def h (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

lemma h_pos (x : ℝ) : 0 < h x := by unfold h; positivity

lemma h_le_one (x : ℝ) : h x ≤ 1 := by
  unfold h; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]

lemma h_cont : Continuous h := by
  unfold h; exact continuous_const.div (by fun_prop) (fun x => by positivity)

noncomputable def ff (x : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 - h x else if n = 1 then h x else 0

def gg (n : ℕ) : ℝ := if n = 0 then 1 else 0

lemma h_int (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable h μ :=
  (integrable_const (1 : ℝ)).mono' h_cont.aestronglyMeasurable
    (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (h_pos x)]; exact h_le_one x))

lemma cost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    OMA.S_mo_37363.cost gg ff μ = 2 * ∫ x, h x ∂μ := by
  unfold OMA.S_mo_37363.cost
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, OMA.S_mo_37363.mixed, ff, gg]
    simp only [if_true, one_ne_zero, if_false, zero_add]
    rw [integral_sub (integrable_const 1) (h_int μ)]
    have hn : 0 ≤ ∫ x, h x ∂μ := integral_nonneg (fun x => (h_pos x).le)
    simp [abs_of_nonneg hn,two_mul]
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [OMA.S_mo_37363.mixed, ff, gg, show n ≠ 0 by omega, show n ≠ 1 by omega]

end OMA.P37363

open OMA.P37363 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37363.main) := by
  intro H
  have hg : OMA.S_mo_37363.IsProbSeq gg := by
    refine ⟨fun n => by unfold gg; split_ifs <;> norm_num, ?_⟩
    simp [gg]
  have hf : ∀ x, OMA.S_mo_37363.IsProbSeq (ff x) := by
    intro x
    refine ⟨fun n => ?_, ?_⟩
    · unfold ff; split_ifs
      · linarith [h_le_one x]
      · exact (h_pos x).le
      · exact le_rfl
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [ff, Finset.sum_range_succ]
    · intro n hn; simp only [Finset.mem_range, not_lt] at hn
      simp [ff, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hc (n) : Continuous (fun x => ff x n) := by
    unfold ff;split_ifs <;> first | exact h_cont | exact continuous_const.sub h_cont | exact continuous_const
  obtain ⟨μ, hμ, -, hmin⟩ := H gg ff hg hf hc
  have hI : 0 < ∫ x, h x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (h_pos x).le) (h_int μ)]
    have : Function.support h = Set.univ :=
      Set.eq_univ_of_forall (fun x => (h_pos x).ne')
    rw [this]; simp
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ∫ x, h x ∂μ)
  set ν : Measure ℝ := volume.restrict (Set.Icc (N:ℝ) (N + 1)) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν, Real.volume_Icc]⟩
  have key := hmin ν this (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  rw [cost_eq,cost_eq] at key
  have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hb : ∫ x, h x ∂ν ≤ ∫ _ : ℝ, 1 / (N:ℝ) ∂ν := by
    apply integral_mono_ae (h_int ν) (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact one_div_le_one_div_of_le hNpos (by nlinarith [hx.1,sq_nonneg (x-1)])
  simp only [integral_const, probReal_univ,one_smul] at hb
  rw [div_lt_iff₀ hI] at hN
  linarith [(le_div_iff₀ hNpos).mp (show (∫ x, h x ∂μ) ≤ 1/(N:ℝ) by linarith)]
