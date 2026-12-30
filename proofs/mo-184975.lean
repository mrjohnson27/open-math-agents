import OMAStatements.S_mo_184975

namespace OMA.S_mo_184975.Helper
open Filter Set
open scoped Topology

lemma alg (A B c : ℝ) (hB : B ≠ 0) (hc : c ≠ 0) :
    (A / c - B / c) / (0 - B / c) = 1 - A / B := by
  rw [zero_sub, div_sub_div_same, div_neg, div_div_div_cancel_right₀ hc]
  field_simp
  ring

lemma L_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 < radiusLog r := by
  unfold radiusLog; have := Real.log_neg h0 h1; linarith

lemma L_tendsto : Tendsto radiusLog (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

lemma hL {r : ℝ} (h0 : 0 < r) : HasDerivAt radiusLog (-(r⁻¹)) r :=
  (Real.hasDerivAt_log h0.ne').neg

lemma deriv1 (η r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    HasDerivAt (radialPotential η) (radialSlope η r) r := by
  have hp := L_pos h0 h1
  by_cases h : η = 1
  · subst h
    have e : radialPotential 1 = fun x => Real.log (radiusLog x) := by
      funext x; simp [radialPotential, logPrimitive]
    rw [e]
    refine ((hL h0).log hp.ne').congr_deriv ?_
    show _ = -(radiusLog r ^ (-1:ℝ)) / r
    rw [Real.rpow_neg_one]
    field_simp
  · have e : radialPotential η = fun x => radiusLog x ^ (1-η) / (1-η) := by
      funext x; simp [radialPotential, logPrimitive, h]
    rw [e]
    have h' : (1:ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    refine (((hL h0).rpow_const (p := 1-η) (Or.inl hp.ne')).div_const (1-η)).congr_deriv ?_
    show _ = -(radiusLog r ^ (-η)) / r
    rw [show (1:ℝ)-η-1 = -η by ring]
    field_simp

lemma deriv2 (η r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    HasDerivAt (radialSlope η) (radialCurvature η r) r := by
  have hp := L_pos h0 h1
  unfold radialSlope radialDensity
  refine ((((hL h0).rpow_const (p := -η) (Or.inl hp.ne')).neg).div (hasDerivAt_id r) h0.ne').congr_deriv ?_
  show _ = radiusLog r ^ (-η) * (1 - η / radiusLog r) / r^2
  rw [Real.rpow_sub_one hp.ne']
  simp only [id, Pi.neg_apply]
  field_simp
  ring

lemma slope_neg (η r : ℝ) (h0 : 0 < r) (h1 : r < 1) : radialSlope η r < 0 := by
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos (L_pos h0 h1) _)) h0

lemma anti (η : ℝ) : StrictAntiOn (radialPotential η) (Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro x hx
    exact (deriv1 η x hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(deriv1 η x hx.1 hx.2).deriv]
    exact slope_neg η x hx.1 hx.2

lemma prim_top (η : ℝ) (h : η ≤ 1) : Tendsto (logPrimitive η) atTop atTop := by
  by_cases h1 : η = 1
  · subst h1
    have e : logPrimitive 1 = Real.log := by funext s; simp [logPrimitive]
    rw [e]; exact Real.tendsto_log_atTop
  · have e : logPrimitive η = fun s => s ^ (1-η) / (1-η) := by
      funext s; simp [logPrimitive, h1]
    rw [e]
    have hlt : 0 < 1 - η := by
      rcases lt_or_eq_of_le h with h2 | h2
      · linarith
      · exact absurd h2 h1
    exact (tendsto_rpow_atTop hlt).atTop_div_const hlt

lemma part4 (η R r : ℝ) (h : η ≤ 1) :
    Tendsto (annulusRatio η R r) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (radialPotential η) (𝓝[>] 0) atTop := (prim_top η h).comp L_tendsto
  have h2 : Tendsto (fun e => radialPotential η e - radialPotential η R) (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-radialPotential η R) h1
  exact (tendsto_const_nhds (x := radialPotential η r - radialPotential η R)).div_atTop h2

end OMA.S_mo_184975.Helper

open Filter Set
open scoped Topology
open OMA.S_mo_184975 OMA.S_mo_184975.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_184975.main := by
  refine ⟨fun η r h0 h1 => ⟨deriv1 η r h0 h1, deriv2 η r h0 h1, slope_neg η r h0 h1⟩, ?_, ?_,
    fun η R r h => part4 η R r h, ?_, ?_, ?_, ?_⟩
  · intro η r a b h0 h1
    have heq : a*radialCurvature η r/2+b*radialSlope η r/(2*r) =
        (a*transverseRatio η r-b)*radialDensity η r/(2*r^2) := by
      show a*(radialDensity η r*transverseRatio η r/r^2)/2+b*(-(radialDensity η r)/r)/(2*r) = _
      field_simp
      ring
    refine ⟨heq, fun hab => ?_⟩
    rw [heq]
    have : 0 < radialDensity η r := Real.rpow_pos_of_pos (L_pos h0 h1) _
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) this.le
  · intro η R r e he her hrR hR
    have a1 := anti η ⟨he, by linarith⟩ ⟨by linarith, by linarith⟩ her
    have a2 := anti η ⟨by linarith, by linarith⟩ ⟨by linarith, hR⟩ hrR
    unfold annulusRatio
    constructor
    · apply div_pos <;> linarith
    · rw [div_lt_one (by linarith)]; linarith
  · intro η R r hη h0 hrR hR
    have hLr := L_pos h0 (by linarith : r < 1)
    have hLR := L_pos (by linarith : 0 < R) hR
    have hLlt : radiusLog R < radiusLog r := neg_lt_neg (Real.log_lt_log h0 hrR)
    have hne : 1-η ≠ 0 := sub_ne_zero.mpr hη.ne
    have form (s : ℝ) : radialPotential η s = radiusLog s ^ (1-η) / (1-η) := by
      simp [radialPotential, logPrimitive, hη.ne']
    have h1 : Tendsto (radialPotential η) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def,funext form] using
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hη)).comp L_tendsto).div_const (1-η)
    have hRpos := Real.rpow_pos_of_pos hLR (1-η)
    have hden : 0-radialPotential η R ≠ 0 := by
      rw [zero_sub,form]; exact neg_ne_zero.mpr (div_ne_zero hRpos.ne' hne)
    refine ⟨?_,sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      ((one_lt_div hLR).mpr hLlt) (sub_neg.mpr hη)),
      sub_lt_self _ (Real.rpow_pos_of_pos (div_pos hLr hLR) _)⟩
    have h := (tendsto_const_nhds (x := radialPotential η r - radialPotential η R)).div
      (h1.sub_const (radialPotential η R)) hden
    rw [Real.div_rpow hLr.le hLR.le,←alg _ _ _ hRpos.ne' hne,←form,←form]
    exact h
  · intro η
    have := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := η)).div_atTop L_tendsto)
    rw [sub_zero] at this
    exact this
  · intro η r hη h0 hr
    have hlog : Real.log r < -2*η := by
      have := Real.log_lt_log h0 hr; rwa [Real.log_exp] at this
    have hL : 2*η < radiusLog r := by unfold radiusLog; linarith
    have hLp : 0 < radiusLog r := by linarith
    unfold transverseRatio
    constructor
    · have : η / radiusLog r < 1/2 := by
        rw [div_lt_iff₀ hLp]; linarith
      linarith
    · have : 0 < η / radiusLog r := div_pos (by linarith) hLp
      linarith
  · intro η R r p hη h0 hp hall
    have hle : p ≤ 0 := by
      apply ge_of_tendsto (part4 η R r hη)
      filter_upwards [Ioo_mem_nhdsGT h0] with e he
      exact hall e he.1 he.2
    linarith
