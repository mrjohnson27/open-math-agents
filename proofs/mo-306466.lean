import OMAStatements.S_mo_306466
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Counterexample to square-integrable time regularity for a moving upper obstacle.
Credit: @JoakimMunkhammar
-/

open Set MeasureTheory intervalIntegral Filter
open scoped Topology

namespace MovingObstacle

noncomputable section

/-- With physical time t=h^5, the support has length h. -/
def profile (h x : ℝ) : ℝ := -x * (max (h-x) 0)^2 / h

def speed (h x : ℝ) : ℝ :=
  if x < h then -(x * (1-(x/h)^2))/(5*h^4) else 0

def lap (h x : ℝ) : ℝ :=
  if x < h then -4+6*x/h else 0

theorem residual_nonpos {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    speed h x + lap h x - 2 ≤ 0 := by
  by_cases hx' : x < h
  · have hq : x/h < 1 := (div_lt_one hh).mpr hx'
    have hq' : 0 ≤ x/h := by positivity
    have hsq : 0 ≤ 1 - (x/h)^2 := by nlinarith [mul_self_le_mul_self hq' hq.le]
    have hv : 0 ≤ x*(1-(x/h)^2)/(5*h^4) := by positivity
    simp only [speed, lap, if_pos hx', neg_div]
    linarith [show 6*x/h = 6*(x/h) by ring]
  · simp [speed, lap, hx']

theorem vi_pointwise {h x v : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hv : v ≤ profile h x) :
    0 ≤ (speed h x + lap h x - 2)*(v-profile h x) :=
  mul_nonneg_of_nonpos_of_nonpos (residual_nonpos hh hx) (sub_nonpos.mpr hv)

private theorem truncate_integral {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (F : ℝ → ℝ) (hc : Continuous F) :
    (∫ x in (0:ℝ)..1, if x < h then F x else 0) = ∫ x in (0:ℝ)..h, F x := by
  let G := fun x : ℝ => if x < h then F x else 0
  have he : EqOn G F (uIoo 0 h) := by
    intro x hx
    rw [uIoo_of_lt hh] at hx
    simp [G, hx.2]
  have hz : EqOn G (fun _ => 0) (uIoo h 1) := by
    intro x hx
    rw [uIoo_of_le hh'] at hx
    simp [G, not_lt.mpr hx.1.le]
  have hi : IntervalIntegrable G volume 0 h :=
    (hc.intervalIntegrable 0 h).congr_uIoo he.symm
  have hj : IntervalIntegrable G volume h 1 :=
    (intervalIntegrable_const (c := (0:ℝ))).congr_uIoo hz.symm
  change (∫ x in (0:ℝ)..1, G x) = _
  rw [← integral_add_adjacent_intervals hi hj, integral_congr_uIoo he, integral_congr_uIoo hz]
  simp

theorem square_mass {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    (∫ x in (0:ℝ)..1, (speed h x)^2) = 8/(2625*h^5) := by
  let F : ℝ → ℝ := fun x => x^2/(25*h^8)-2*x^4/(25*h^10)+x^6/(25*h^12)
  have he : (fun x : ℝ => (speed h x)^2) = fun x => if x < h then F x else 0 := by
    funext x
    by_cases hxh : x < h
    · simp [speed, hxh, F]
      field_simp <;> ring
    · simp [speed,hxh]
  rw [he, truncate_integral hh hh' F (by dsimp [F]; fun_prop)]
  dsimp [F]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
    field_simp <;> ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem abs_mass {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    (∫ x in (0:ℝ)..1, |speed h x|) = 1/(20*h^2) := by
  let F : ℝ → ℝ := fun x => x/(5*h^4)-x^3/(5*h^6)
  have he : EqOn (fun x => |speed h x|) (fun x => if x < h then F x else 0) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    by_cases hxh : x < h
    · have hq : x/h < 1 := (div_lt_one hh).mpr hxh
      have hq' : 0 ≤ x/h := div_nonneg hx.1 hh.le
      have hsq : 0 ≤ 1 - (x/h)^2 := by nlinarith [mul_self_le_mul_self hq' hq.le]
      have hnum := mul_nonneg hx.1 hsq
      have hden : 0 ≤ 5*h^4 := by positivity
      have hv := div_nonneg hnum hden
      simp only [speed, hxh, if_true, neg_div, abs_neg, abs_of_nonneg hv]
      dsimp [F]
      field_simp <;> ring
    · simp [speed,hxh]
  rw [integral_congr he, truncate_integral hh hh' F (by dsimp [F]; fun_prop)]
  dsimp [F]
  rw [intervalIntegral.integral_sub]
  · simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow, integral_id]
    field_simp <;> ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

def width (t : ℝ) : ℝ := t ^ (1/5:ℝ)

theorem width_pow {t : ℝ} (ht : 0 < t) : width t ^ 5 = t := by
  rw [width, ← Real.rpow_mul_natCast ht.le]
  norm_num

theorem width_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt width (1/(5*width t^4)) t := by
  have hd := Real.hasDerivAt_rpow_const (p := (1/5:ℝ)) (Or.inl ht.ne')
  convert! hd using 1
  dsimp [width]
  rw [← Real.rpow_mul_natCast ht.le]
  rw [show (1/5:ℝ)-1 = -((1/5:ℝ)*(4:ℕ)) by norm_num,Real.rpow_neg ht.le]
  ring

theorem mass_separation :
    IntervalIntegrable (fun t => (∫ x in (0:ℝ)..1, |speed (width t) x|)^2) volume 0 1 ∧
    ¬IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1, (speed (width t) x)^2) volume 0 1 := by
  constructor
  · have hb := (intervalIntegrable_rpow' (a:=0) (b:=1) (r:=(-4/5:ℝ)) (by norm_num)).const_mul (1/400:ℝ)
    apply hb.congr_uIoo
    intro t ht
    rw [uIoo_of_lt zero_lt_one] at ht
    have hp : 0 < width t := Real.rpow_pos_of_pos ht.1 _
    have hl : width t ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
    change (1/400:ℝ)*t^(-4/5:ℝ) = (∫ x in (0:ℝ)..1, |speed (width t) x|)^2
    rw [abs_mass hp hl]
    simp only [width, div_pow, one_pow, mul_pow, ← pow_mul]
    rw [show (-4/5:ℝ) = -((1/5:ℝ)*(2*2:ℕ)) by norm_num, Real.rpow_neg ht.1.le,
      Real.rpow_mul_natCast ht.1.le]
    ring
  · intro hm
    have hi := hm.const_mul (2625/8:ℝ)
    have hbad : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 := by
      apply hi.congr_uIoo
      intro t ht
      rw [uIoo_of_lt zero_lt_one] at ht
      have hp : 0 < width t := Real.rpow_pos_of_pos ht.1 _
      have hl : width t ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
      change (2625/8:ℝ)*(∫ x in (0:ℝ)..1, (speed (width t) x)^2) = t⁻¹
      rw [square_mass hp hl, width_pow ht.1]
      ring
    simpa using hbad

/-- The positive part squared is C¹ at the cutoff. -/
theorem bump_deriv (z : ℝ) :
    HasDerivAt (fun r : ℝ => (max r 0)^2) (2*max z 0) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [max_eq_right hz.le, mul_zero]
    apply (hasDerivAt_const z 0).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hz] with r hr
    simp [max_eq_right hr.le]
  · suffices H : HasDerivAt (fun r : ℝ => (max r 0)^2) 0 0 by simpa using H
    rw [← hasDerivWithinAt_univ, ← @Iic_union_Ici ℝ _ 0]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem
      · intro r hr
        simp [max_eq_right (show r ≤ 0 from hr)]
      · simp
    · have hp : HasDerivAt (fun r : ℝ => r^2) 0 0 := by
        convert! ((hasDerivAt_id' (0:ℝ)).pow 2) using 1 <;> norm_num
      apply hp.hasDerivWithinAt.congr_of_mem
      · intro r hr
        simp [max_eq_left (show 0 ≤ r from hr)]
      · simp
  · rw [max_eq_left hz.le]
    have hp : HasDerivAt (fun r : ℝ => r^2) (2*z) z := by
      convert! ((hasDerivAt_id' z).pow 2) using 1 <;> ring
    apply hp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with r hr
    simp [max_eq_left hr.le]

theorem time_deriv {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun t => profile (width t) x) (speed (width t) x) t := by
  have hh : 0 < width t := Real.rpow_pos_of_pos ht _
  have hw := width_deriv ht
  have hb := (bump_deriv (width t-x)).comp t (hw.sub_const x)
  have hc := (hb.const_mul (-x)).div hw hh.ne'
  convert! hc using 1
  dsimp [speed]
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    field_simp
    ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    simp

def slope (h x : ℝ) : ℝ :=
  (-(max (h-x) 0)^2 + 2*x*max (h-x) 0)/h

theorem space_deriv (h x : ℝ) :
    HasDerivAt (profile h) (slope h x) x := by
  have hb := (bump_deriv (h-x)).comp x ((hasDerivAt_id' x).const_sub h)
  have hc := (((hasDerivAt_id' x).neg).mul hb).div_const h
  convert! hc using 1
  simp only [slope, Pi.neg_apply, Function.comp_apply]
  ring

theorem slope_deriv {h x : ℝ} (hh : 0 < h) (hx : x ≠ h) :
    HasDerivAt (slope h) (-lap h x) x := by
  rcases lt_or_gt_of_ne hx with hxh | hxh
  · have hhx := (hasDerivAt_id' x).const_sub h
    have hc := (((hhx.pow 2).neg).add (((hasDerivAt_id' x).const_mul 2).mul hhx)).div_const h
    have hd : HasDerivAt (fun r => (-(h-r)^2+2*r*(h-r))/h) (-lap h x) x := by
      convert! hc using 1
      simp only [lap, if_pos hxh]
      field_simp
      ring
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hxh] with r hr
    simp [slope,max_eq_left (sub_nonneg.mpr hr.le)]
  · simp only [lap, if_neg (not_lt.mpr hxh.le), neg_zero]
    apply (hasDerivAt_const x 0).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hxh] with r hr
    simp [slope,max_eq_right (sub_nonpos.mpr hr.le)]

theorem boundary {h : ℝ} (hh : h ≤ 1) : profile h 0 = 0 ∧ profile h 1 = 0 := by
  simp [profile, max_eq_right (sub_nonpos.mpr hh)]

theorem profile_bound {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    |profile h x| ≤ h^2 := by
  by_cases hxh : x < h
  · have hs : 0 ≤ h-x := sub_nonneg.mpr hxh.le
    have hs' : h-x ≤ h := by linarith
    have hsq := pow_le_pow_left₀ hs hs' 2
    have hp := mul_le_mul hxh.le hsq (sq_nonneg _) hh.le
    simp only [profile, max_eq_left hs, abs_div, abs_mul, abs_neg,
      abs_of_nonneg hx, abs_of_nonneg (sq_nonneg (h-x)), abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr
    linarith
  · simp [profile, max_eq_right (sub_nonpos.mpr (le_of_not_gt hxh)), sq_nonneg]

theorem slope_bound {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    |slope h x| ≤ 3*h := by
  by_cases hxh : x < h
  · have hs : 0 ≤ h-x := sub_nonneg.mpr hxh.le
    have hs' : h-x ≤ h := by linarith
    have hsq := pow_le_pow_left₀ hs hs' 2
    have hp := mul_le_mul hxh.le hs' hs hh.le
    simp only [slope, max_eq_left hs, abs_div, abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg hx hs, sq_nonneg (h-x), sq_nonneg h]
  · simp [slope, max_eq_right (sub_nonpos.mpr (le_of_not_gt hxh)), hh.le]

theorem lap_bound {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) : |lap h x| ≤ 4 := by
  by_cases hxh : x < h
  · have hr := (div_lt_one hh).mpr hxh
    have hq := div_nonneg hx hh.le
    simp only [lap, if_pos hxh, abs_le]
    constructor <;> linarith [show 6*x/h = 6*(x/h) by ring]
  · simp [lap, hxh]

end
end MovingObstacle

open Set MeasureTheory Filter
open scoped Topology
namespace MovingObstacle

theorem lap_int {h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b) :
    IntervalIntegrable (lap h) volume 0 b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
  unfold lap
  exact ((Continuous.integrableOn_Icc (f := fun x : ℝ => -4+6*x/h) (by fun_prop)).mono_set
    Ioc_subset_Icc_self).indicator (t:= Iio h) measurableSet_Iio |>.congr_fun
      (fun x _ => by by_cases hxh : x < h <;> simp [hxh,Set.indicator]) measurableSet_Ioc

theorem slope_primitive {h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b) :
    slope h b = slope h 0 - ∫ x in (0:ℝ)..b, lap h x := by
  have inside {c : ℝ} (hc : 0 ≤ c) (hch : c ≤ h) :
      (∫ x in (0:ℝ)..c, lap h x) = -4*c+3*c^2/h := by
    have eq1 : (Ioo (0:ℝ) c).EqOn (lap h) (fun x => -4+6*x/h) := by
      intro x hx
      simp [lap, lt_of_lt_of_le hx.2 hch]
    rw [intervalIntegral.integral_congr_Ioo_of_le hc eq1, intervalIntegral.integral_add]
    · simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul (6:ℝ) (fun x : ℝ => x), integral_id]
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have s0 : slope h 0 = -h := by
    simp [slope, max_eq_left hh.le]
    field_simp
  rcases le_total b h with hbh | hbh
  · rw [inside hb hbh, s0]
    simp only [slope, max_eq_left (sub_nonneg.mpr hbh)]
    field_simp
    ring
  · have eq2 : (Ioo h b).EqOn (lap h) (fun _ => 0) := by
      intro x hx
      simp [lap,not_lt.mpr hx.1.le]
    have hi : IntervalIntegrable (lap h) volume h b := by
      exact ((lap_int hh hh.le).symm.trans (lap_int hh hb))
    rw [← intervalIntegral.integral_add_adjacent_intervals (lap_int hh hh.le) hi,
      inside hh.le le_rfl, intervalIntegral.integral_congr_Ioo_of_le hbh eq2, s0]
    simp [slope, max_eq_right (sub_nonpos.mpr hbh)]
    field_simp
    ring

theorem speed_alt {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    speed h x = -x * max (h-x) 0*(h+x)/(5*h^6) := by
  by_cases hx : x < h
  · simp [speed, hx, max_eq_left (sub_nonneg.mpr hx.le)]
    field_simp
    ring
  · simp [speed, hx,max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]

theorem speed_cont :
    ContinuousOn (fun tx : ℝ × ℝ => speed (width tx.1) tx.2) (Ioo 0 1 ×ˢ Icc 0 1) := by
  intro tx htx
  have hp : 0 < width tx.1 := Real.rpow_pos_of_pos htx.1.1 _
  have H : ContinuousAt (fun p : ℝ × ℝ =>
      -p.2 * max (width p.1-p.2) 0*(width p.1+p.2)/(5*width p.1^6)) tx := by
    unfold width
    fun_prop (disch := first | positivity | exact Or.inl htx.1.1.ne' | norm_num)
  apply H.continuousWithinAt.congr
  · intro p h
    exact speed_alt (Real.rpow_pos_of_pos h.1.1 _).ne' _
  · exact speed_alt hp.ne' _

theorem square_integrable_of_bound {g : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : Measurable g)
    (h : ∀ p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, |g p| ≤ M) :
    IntegrableOn (fun p => (g p)^2) (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
  let D := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
  have hm : volume D ≠ ⊤ := by
    simp [D, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  apply (integrableOn_const (C := M^2) hm).mono' (hg.pow_const 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := D) (measurableSet_Ioo.prod measurableSet_Ioo)]
    with p hd
  simpa [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg (g p)) (h p hd) 2

theorem zero_initial :
    TendstoUniformlyOn (fun t x => profile (width t) x) (fun _ => 0) (𝓝[>] (0:ℝ)) (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have hc : ContinuousAt (fun t => width t^2) 0 := by
    unfold width
    fun_prop (disch := norm_num)
  have hz : width 0^2 = 0 := by norm_num [width,Real.zero_rpow]
  have hs : Tendsto (fun t => width t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [hz] using (hc.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  filter_upwards [hs.eventually_lt_const he, self_mem_nhdsWithin] with t ht ht'
  intro x hx
  have hw : 0 < width t := Real.rpow_pos_of_pos (show 0<t from ht') _
  simpa [Real.dist_eq] using (profile_bound hw hx.1).trans_lt ht

end MovingObstacle

open MeasureTheory Set intervalIntegral Filter
open scoped Topology


namespace MovingObstacle
noncomputable section

abbrev Cell := Set.Icc (0:ℝ) 1
abbrev Cells := Lp ℝ 2 (volume : Measure Cell)

/-- The antiderivative with zero value at the right boundary. For positive x,
    its negative derivative is the moving obstacle's time derivative. -/
def flux (h x : ℝ) : ℝ := -(max (h^2-x^2) 0)^2 / (20*h^6)

def fluxC (t : ℝ) : C(Cell, ℝ) :=
  ⟨fun x => flux (t ^ (1/5:ℝ)) x, by unfold flux; fun_prop⟩

private theorem fluxC_cont : ContinuousOn fluxC (Ioo (0:ℝ) 1) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  intro z hz
  change ContinuousWithinAt (fun z : ℝ × Cell => -max ((z.1 ^ (1/5:ℝ))^2 - (z.2:ℝ)^2) 0 ^ 2 / (20*(z.1 ^ (1/5:ℝ))^6)) _ z
  have hz0 : 0 < z.1 := hz.1.1
  have hh : 0 < z.1 ^ (1/5:ℝ) := Real.rpow_pos_of_pos hz0 _
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem fluxC_norm_bound {t : ℝ} (ht : 0 < t) : ‖fluxC t‖ ≤ (1/20:ℝ) * t^(-2/5:ℝ) := by
  set h := t^(1/5:ℝ) with hh
  have hp : 0 < h := Real.rpow_pos_of_pos ht _
  have he : t^(-2/5:ℝ) = (h^2)⁻¹ := by
    rw [show (-2/5:ℝ) = -((1/5:ℝ)*(2:ℕ)) by norm_num,Real.rpow_neg ht.le,Real.rpow_mul_natCast ht.le]
  rw [he, ContinuousMap.norm_le_of_nonempty]
  intro x
  change |-(max (h^2-(x:ℝ)^2) 0)^2 / (20*h^6)| ≤ _
  have h0 : 0 ≤ max (h^2 - (x:ℝ)^2) 0 := le_max_right ..
  have h1 : max (h^2 - (x:ℝ)^2) 0 ≤ h^2 := max_le (by nlinarith [sq_nonneg (x:ℝ)]) (sq_nonneg _)
  rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
  have hh' : 0 < 20*h^6 := by positivity
  rw [div_le_iff₀ hh']
  calc _ ≤ (h^2)^2 := by gcongr
       _ = _ := by field_simp

private theorem pow_time_mem : MemLp (fun t:ℝ => t^(-2/5:ℝ)) 2 (volume.restrict (Ioo 0 1)) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have h := (integrableOn_Ioo_rpow_iff (s := (-4/5:ℝ)) zero_lt_one).2 (by norm_num)
  apply h.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  rw [show (-4/5:ℝ) = (-2/5:ℝ)*(2:ℕ) by norm_num,Real.rpow_mul_natCast ht.1.le]

theorem fluxC_memLp : MemLp fluxC 2 (volume.restrict (Ioo 0 1)) := by
  apply (pow_time_mem.const_mul (1/20:ℝ)).mono' (fluxC_cont.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact fluxC_norm_bound ht.1

/-- Mean-zero L² functions are derivatives of zero-trace H¹ functions on the interval. -/
def gradSpace : Submodule ℝ Cells :=
  (innerSL ℝ (ContinuousMap.toLp 2 volume ℝ (ContinuousMap.const Cell (1:ℝ)))).ker

def fluxAction : C(Cell,ℝ) →L[ℝ] (gradSpace →L[ℝ] ℝ) :=
  let toL : C(Cell,ℝ) →L[ℝ] Cells := ContinuousMap.toLp 2 volume ℝ
  let toF : Cells →L[ℝ] (Cells →L[ℝ] ℝ) := innerSL ℝ
  let restrictF : (Cells →L[ℝ] ℝ) →L[ℝ] (↥gradSpace →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp (τ := RingHom.id ℝ) (ρ := RingHom.id ℝ) ℝ gradSpace.subtypeL
  restrictF.comp (toF.comp toL)

theorem fluxAction_memLp : MemLp (fun t => fluxAction (fluxC t)) 2 (volume.restrict (Ioo 0 1)) := by
  exact ContinuousLinearMap.comp_memLp' (σ := RingHom.id ℝ) (F := ↥gradSpace →L[ℝ] ℝ) fluxAction fluxC_memLp

/-- The antiderivative represents the prescribed speed in the distributional pairing. -/
theorem flux_deriv {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    HasDerivAt (flux h) (-speed h x) x := by
  have hd := ((hasDerivAt_id' x).pow 2).const_sub (h^2)
  have hb := ((bump_deriv (h^2-x^2)).comp x hd).neg.div_const (20*h^6)
  convert! hb using 1
  unfold speed
  split_ifs with hxh
  · rw [max_eq_left (by nlinarith [mul_self_lt_mul_self hx hxh])]
    field_simp; ring
  · rw [max_eq_right (by nlinarith [mul_self_le_mul_self hh.le (le_of_not_gt hxh)])]
    simp

private theorem smooth_speed_piece (h : ℝ) :
    IntervalIntegrable (fun x => -speed h x) volume 0 1 := by
  have hq : Continuous (fun x : ℝ => -(x * (1-(x/h)^2))/(5*h^4)) := by fun_prop
  have hm : MeasurableSet {x : ℝ | x < h} := measurableSet_Iio
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ((hq.intervalIntegrable 0 1).1.indicator hm).neg

theorem flux_pair_smooth {h : ℝ} (hh : 0 < h) (v v' : ℝ → ℝ)
    (hv : ∀ x, HasDerivAt v (v' x) x) (hvc : Continuous v') (hz : v 0 = 0) (ho : v 1 = 0) :
    (∫ x in (0:ℝ)..1, flux h x * v' x) = ∫ x in (0:ℝ)..1, speed h x * v x := by
  have hc : Continuous (flux h) := by unfold flux; fun_prop
  have hvC : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hi := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hc.continuousOn hvC.continuousOn
    (u' := fun x => -speed h x) (v' := v') (a := 0) (b := 1)
    (fun x hx => flux_deriv hh (by simpa using hx.1.le)) (fun x _ => hv x)
    (smooth_speed_piece h) (hvc.intervalIntegrable 0 1)
  simpa [hz,ho,neg_mul] using hi

private theorem flux_C1 (h : ℝ) : ContDiff ℝ 1 (flux h) := by
  have Hb : ContDiff ℝ 1 (fun r : ℝ => (max r 0)^2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun z => (bump_deriv z).differentiableAt, ?_⟩
    have he : deriv (fun r : ℝ => (max r 0)^2) = fun z => 2 * max z 0 := funext fun z => (bump_deriv z).deriv
    rw [he]; fun_prop
  exact ((Hb.comp (by fun_prop : ContDiff ℝ 1 (fun x : ℝ => h^2-x^2))).neg.div_const (20*h^6))

/-- The spatial duality identity holds for all absolutely continuous zero-trace tests, including H¹₀. -/
theorem flux_pair_ac {h : ℝ} (hh : 0 < h) {v : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v 0 1) (hz : v 0 = 0) (ho : v 1 = 0) :
    (∫ x in (0:ℝ)..1, flux h x * deriv v x) = ∫ x in (0:ℝ)..1, speed h x * v x := by
  have hi := (flux_C1 h).contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hv
  rw [hi, hz, ho, mul_zero, mul_zero, sub_zero, zero_sub, ← intervalIntegral.integral_neg]
  apply integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  change -(deriv (flux h) x * v x) = speed h x * v x
  rw [(flux_deriv hh hx.1).deriv]; ring

/-- Evaluation of the concrete Bochner dual element against a genuine H¹₀ function,
    represented by its weak gradient in `gradSpace`. -/
theorem fluxAction_pair {t : ℝ} (ht : 0 < t) (w : gradSpace) {v : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v 0 1) (hz : v 0 = 0) (ho : v 1 = 0)
    (hw : ∀ᵐ x : Cell, (w.1 : Cells) x = deriv v x) :
    fluxAction (fluxC t) w = ∫ x in (0:ℝ)..1, speed (width t) x * v x := by
  change inner ℝ (ContinuousMap.toLp 2 volume ℝ (fluxC t)) w.val = _
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x : Cell, flux (width t) x * deriv v x := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (fluxC t), hw] with x hx hx'
      rw [hx, hx']; change deriv v _ * flux (width t) x = _; ring
    _ = ∫ x in (0:ℝ)..1, flux (width t) x * deriv v x := by
      rw [integral_subtype measurableSet_Icc (fun x : ℝ => flux (width t) x * deriv v x),
        integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    _ = _ := flux_pair_ac (Real.rpow_pos_of_pos ht _) hv hz ho

/-- The absolutely continuous zero-boundary realization of H¹₀(0,1) embeds by its
    derivative into the closed hyperplane of mean-zero L² functions. -/
def gradientOf (v : ℝ → ℝ) (hv : AbsolutelyContinuousOnInterval v 0 1)
    (hz : v 0 = 0) (ho : v 1 = 0)
    (hd : MemLp (fun x : Cell => deriv v x) 2 volume) : gradSpace := by
  refine ⟨hd.toLp _, ?_⟩
  change inner ℝ (ContinuousMap.toLp 2 volume ℝ (ContinuousMap.const Cell (1:ℝ))) (hd.toLp _) = 0
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x : Cell, deriv v x := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (ContinuousMap.const Cell (1:ℝ)), hd.coeFn_toLp] with x hx hx'
      rw [hx,hx']; change deriv v _ * 1 = _; ring
    _ = ∫ x in (0:ℝ)..1, deriv v x := by
      rw [integral_subtype measurableSet_Icc (deriv v), integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    _ = _ := by rw [hv.integral_deriv_eq_sub, hz, ho, sub_self]

theorem fluxAction_agrees {t : ℝ} (ht : 0 < t) (v : ℝ → ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 1) (hz : v 0 = 0) (ho : v 1 = 0)
    (hd : MemLp (fun x : Cell => deriv v x) 2 volume) :
    fluxAction (fluxC t) (gradientOf v hv hz ho hd) = ∫ x in (0:ℝ)..1, speed (width t) x * v x :=
  fluxAction_pair ht _ hv hz ho hd.coeFn_toLp

end
end MovingObstacle

open MeasureTheory Set intervalIntegral Filter
open scoped Topology
namespace MovingObstacle
noncomputable section

private theorem speed_bound {h x : ℝ} (hh : 0 < h) (hx : x ∈ Icc (0:ℝ) 1) :
    |speed h x| ≤ 1/(5*h^4) := by
  by_cases hhx : x<h
  · have a : 0 ≤ x / h := div_nonneg hx.1 hh.le
    have b : x / h ≤ 1 := (div_le_one hh).mpr hhx.le
    have c : 0 ≤ 1-(x/h)^2 := by nlinarith [mul_self_le_mul_self a b]
    rw [speed,if_pos hhx,abs_div,abs_neg,abs_of_nonneg (mul_nonneg hx.1 c),abs_of_pos (by positivity)]
    gcongr
    calc (x * (1-(x/h)^2)) ≤ x*1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x/h)]) hx.1
         _ ≤ 1 := by simpa using hx.2
  · simp only [speed,if_neg hhx,abs_zero]; positivity

theorem time_deriv_pair {t : ℝ} (ht : 0 < t) (v : ℝ → ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 1) :
    HasDerivAt (fun s => ∫ x in (0:ℝ)..1, profile (width s) x * v x)
      (∫ x in (0:ℝ)..1, speed (width t) x * v x) t := by
  have hw : 0 < width (t/2) := Real.rpow_pos_of_pos (by linarith) _
  have hvc := hv.continuousOn
  have hm := hvc.mono uIoc_subset_uIcc |>.aestronglyMeasurable (μ := volume) measurableSet_uIoc
  have hs : Ioi (t/2) ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  have hc (s : ℝ) : Continuous (profile (width s)) := by unfold profile; fun_prop
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x : ℝ => profile (width s) x * v x) (F' := fun s x : ℝ => speed (width s) x * v x)
    (bound := fun x => (1/(5*(width (t/2))^4))*‖v x‖) hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact .of_forall fun s => (hc s).aestronglyMeasurable.mul hm
  · exact ((hc t).continuousOn.mul hvc).intervalIntegrable
  · have H : Measurable (speed (width t)) := by unfold speed; apply Measurable.ite measurableSet_Iio <;> fun_prop
    exact H.aestronglyMeasurable.mul hm
  · apply Filter.Eventually.of_forall
    intro x hx s hs
    rw [uIoc_of_le zero_le_one] at hx
    have hle : width (t/2) ≤ width s := Real.rpow_le_rpow (by linarith) hs.le (by norm_num)
    rw [norm_mul]
    gcongr
    exact (speed_bound (hw.trans_le hle) ⟨hx.1.le, hx.2⟩).trans (by gcongr)
  · exact (continuousOn_const.mul hvc.norm).intervalIntegrable
  · exact .of_forall fun x _ s hs => (time_deriv (by have hs1 : t / 2 < s := hs; linarith) x).mul_const (v x)

end
end MovingObstacle

open Set MeasureTheory Filter MovingObstacle
open scoped Topology

open Set MeasureTheory Filter
namespace MovingObstacle

theorem integrated_obstacle (v : ℝ → ℝ → ℝ)
    (hv : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), v t x ≤ profile (width t) x) :
    0 ≤ ∫ t in Ioo (0:ℝ) 1, ∫ x in Ioo (0:ℝ) 1,
      (speed (width t) x + lap (width t) x - 2) * (v t x - profile (width t) x) := by
  apply MeasureTheory.integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo, hv]
    with t ht htV
  apply MeasureTheory.integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo, htV]
    with x hx hxV
  exact vi_pointwise (Real.rpow_pos_of_pos ht.1 _) hx.1.le hxV
end MovingObstacle

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306466.main) := by
  intro hreg
  let U := fun t x => profile (width t) x
  let P := fun t x => slope (width t) x
  let D := fun t x => speed (width t) x
  let A := fun t x => lap (width t) x
  let F := fun _ _ : ℝ => (2 : ℝ)
  have mU : Measurable (Function.uncurry U) := by unfold U Function.uncurry profile width; fun_prop
  have mP : Measurable (Function.uncurry P) := by unfold P Function.uncurry MovingObstacle.slope width; fun_prop
  have mD : Measurable (Function.uncurry D) := by
    unfold D Function.uncurry speed width
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have mA : Measurable (Function.uncurry A) := by
    unfold A Function.uncurry lap width
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have mF : Measurable (Function.uncurry F) := measurable_const
  have htpos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < width t := Real.rpow_pos_of_pos ht.1 _
  have htle {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : width t ≤ 1 :=
    Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
  apply mass_separation.2
  apply hreg U U F P D A
  refine ⟨?_, speed_cont, ?_, zero_initial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro x hx
    simp [U,profile,width, Real.zero_rpow (by norm_num : (1/5:ℝ) ≠ 0)]
  · intro t ht
    exact boundary (htle ht)
  · intro t ht x hx
    exact ⟨space_deriv _ _, time_deriv ht.1 _⟩
  · intro t ht
    exact ⟨lap_int (htpos ht) zero_le_one, fun x hx => slope_primitive (htpos ht) hx.1⟩
  · intro g hg
    apply square_integrable_of_bound (M := 4) (by norm_num)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      have h := htpos hp.1
      have h' := htle hp.1
      have hU := profile_bound h hp.2.1.le
      have hP := slope_bound h hp.2.1.le
      have hA := lap_bound h hp.2.1.le
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      have hU4 : |profile (width p.1) p.2| ≤ 4 := hU.trans (by nlinarith [mul_self_le_mul_self h.le h'])
      have hP4 : |MovingObstacle.slope (width p.1) p.2| ≤ 4 := hP.trans (by linarith)
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact hU4
      · exact hP4
      · exact hU4
      · norm_num [F]
      · exact hA
  · intro t ht x hx
    exact le_rfl
  · intro v hv
    exact integrated_obstacle v hv
  · exact fun t ht v hv => time_deriv_pair ht.1 v hv
  · refine ⟨fun t => fluxAction (fluxC t), fluxAction_memLp, ?_⟩
    intro t ht w v hv hz ho hw
    exact fluxAction_pair ht.1 w hv hz ho hw
