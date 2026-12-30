import OMAStatements.S_mo_450690
import Mathlib

open MeasureTheory Real Set

namespace P450690

open OMA.S_mo_450690

abbrev St := Fin (10000 + 1)

noncomputable def a : St → Fin 1 → ℝ := fun x _ => if x = 0 then 0 else 1

noncomputable def lm : ℝ := 2500

noncomputable def E (t : ℝ) : ℝ := exp (-lm * t)

noncomputable def Zt (t : ℝ) : ℝ := 1 + 10000 * E t

theorem E_pos (t : ℝ) : 0 < E t := exp_pos _

theorem Zt_pos (t : ℝ) : 0 < Zt t := by
  unfold Zt; have := E_pos t; linarith

theorem J_eq (x : St) (w : Fin 1 → ℝ) : J a x w = (if x = 0 then 0 else 1) * w 0 := by
  simp [J, a, Fin.sum_univ_one]

theorem Z_eq (w : Fin 1 → ℝ) : Z a lm w = Zt (w 0) := by
  unfold Z
  rw [Fin.sum_univ_succ]
  simp only [J_eq, if_pos rfl, ↓reduceIte, if_true, Fin.succ_ne_zero, if_false, zero_mul, mul_zero, exp_zero,
    one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Zt E
  push_cast
  ring

theorem cube_int (f : ℝ → ℝ) : ∫ w in cube 1, f (w 0) = ∫ t in Icc (0 : ℝ) 1, f t := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have hc : cube 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 := by
    ext w
    simp [cube, MeasurableEquiv.funUnique, Pi.le_def, Fin.forall_fin_one]
  rw [hc]
  exact hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding f
    (Icc 0 1)

noncomputable def H (t K : ℝ) := log K * (Zt t/K) + lm*t*(10000*E t)/K

theorem red (k : ℝ → ℝ) (hk : ∀ t, 0 < k t) :
    -(∫ w in cube 1, ∑ x, exp (-lm * J a x w)/k (w 0) * log (exp (-lm * J a x w)/k (w 0))) =
      ∫ t in Icc (0:ℝ) 1, H t (k t) := by
  rw [← cube_int (fun t => H t (k t)), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with w
  rw [Fin.sum_univ_succ]
  simp only [J_eq, ↓reduceIte, Fin.succ_ne_zero, zero_mul, mul_zero, exp_zero, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [log_div one_ne_zero (hk _).ne', log_one, log_div (exp_pos _).ne' (hk _).ne',log_exp]
  unfold H Zt E
  push_cast
  ring

-- Use one exponential envelope for the entire quenched entropy.
theorem envelope (t : ℝ) (ht : 0 ≤ t) : H t (Zt t) ≤ 400 * exp (-625*t) := by
  set r := exp (-625*t)
  have hr : 0 < r := exp_pos _
  have hr1 : r ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hr4 : E t = r^4 := by
    unfold E lm
    rw [show -2500*t = (4:ℕ)*(-625*t) by ring, exp_nat_mul]
  have hz := Zt_pos t
  have hlog : log (Zt t) ≤ 200*r := by
    have h : Zt t ≤ (1 + 100*r)^2 := by
      rw [Zt,hr4]
      nlinarith [show r^4 ≤ r^2 from pow_le_pow_of_le_one hr.le hr1 (by decide)]
    have e := log_le_log hz h
    rw [log_pow] at e
    push_cast at e
    linarith [log_le_sub_one_of_pos (show 0 < 1+100*r by positivity)]
  have htr : lm*t*r ≤ 4 := by
    have h := add_one_le_exp (625*t)
    rw [show 625*t = -(-625*t) by ring,exp_neg] at h
    unfold lm
    nlinarith [mul_le_mul_of_nonneg_right h hr.le, inv_mul_cancel₀ hr.ne']
  rw [H,div_self hz.ne',mul_one]
  refine (add_le_add hlog (show lm*t*(10000*E t)/Zt t ≤ 200*r from ?_)).trans (by linarith)
  rw [div_le_iff₀ hz,Zt,hr4]
  linarith only [mul_le_mul_of_nonneg_right htr (show 0 ≤ 10000*r^3 by positivity),
    mul_nonneg hr.le (sq_nonneg (100*r^2-1))]

theorem intZt : ∫ t in Icc (0 : ℝ) 1, Zt t = 1 + 4 * (1 - exp (-2500)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold Zt E lm
  rw [intervalIntegral.integral_add (f := fun _ => (1 : ℝ))
    (g := fun x => 10000 * exp (-2500 * x)) intervalIntegrable_const
    ((continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => exp x) (by norm_num : (-2500 : ℝ) ≠ 0),
    integral_exp]
  simp
  ring

end P450690

open P450690 OMA.S_mo_450690 in
set_option maxHeartbeats 1100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450690.main) := by
  intro h
  have hJ : ∀ x, ∀ w ∈ cube 1, 0 ≤ J a x w := by
    intro x w hw
    rw [J_eq]
    have : 0 ≤ w 0 := hw.1 0
    split_ifs <;> linarith
  have hmain := h St 1 a hJ lm (by unfold lm; norm_num)
  set K := ∫ t in Icc (0 : ℝ) 1, Zt t with hKdef
  have hK : 3 ≤ K := by
    rw [hKdef,intZt,exp_neg,inv_eq_one_div]
    have : 1 / exp 2500 ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2500])
    linarith
  have hp : 0 < K := by linarith
  have hc : Continuous Zt := by unfold Zt E; fun_prop
  have hq : Hq a lm ≤ 16/25 := by
    unfold Hq gibbs
    simp_rw [Z_eq]
    rw [red Zt Zt_pos]
    have hint : Continuous (fun t => H t (Zt t)) := by
      unfold H
      have he : Continuous E := by unfold E; fun_prop
      have hn (t : ℝ) := (Zt_pos t).ne'
      fun_prop
    refine (setIntegral_mono_on hint.integrableOn_Icc
      (show Continuous (fun t : ℝ => 400 * exp (-625*t)) by fun_prop).integrableOn_Icc
      measurableSet_Icc (fun t ht => envelope t ht.1)).trans ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => exp x) (by norm_num : (-625:ℝ) ≠ 0),integral_exp]
    simp
    linarith [exp_pos (-625)]
  have ha : 1 ≤ Ha a lm := by
    have hcub : ∫ v in cube 1, Z a lm v = K := by simp_rw [Z_eq]; exact cube_int Zt
    have h (x : St) (w : Fin 1 → ℝ) :
        gibbs a lm x w * nu a lm w = exp (-lm*J a x w)/K := by
      unfold gibbs nu
      rw [hcub,Z_eq]
      have := Zt_pos (w 0)
      field_simp
    unfold Ha
    simp_rw [h]
    rw [red (fun _ => K) (fun _ => hp)]
    have hi : Continuous (fun t => H t K) := by unfold H Zt E; fun_prop
    have hle : 1 ≤ log K := (le_log_iff_exp_le hp).mpr (by linarith [exp_one_lt_d9])
    refine le_trans (b := ∫ t in Icc (0:ℝ) 1, Zt t/K) ?_
      (setIntegral_mono_on (hc.div_const K).integrableOn_Icc hi.integrableOn_Icc measurableSet_Icc ?_)
    · rw [integral_div,← hKdef,div_self hp.ne']
    · intro t ht
      have h0 := ht.1
      have hz := Zt_pos t
      have he := E_pos t
      unfold H lm
      exact (le_mul_of_one_le_left (by positivity) hle).trans (le_add_of_nonneg_right (by positivity))
  linarith
