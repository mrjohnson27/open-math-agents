import OMAStatements.S_mo_85401
import Mathlib

-- Problem: mo-85401
-- Upstream: https://mathoverflow.net/questions/85401
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open MeasureTheory in
set_option maxHeartbeats 850000 in
theorem OMA.solution : type_of% @OMA.S_mo_85401.main := by
  intro d hd
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨{x | 0 < x i0}, EuclideanSpace.single i1 1, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (by fun_prop)
  · intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i1) h
    simp at this
  · have : {l : ℝ | l • (EuclideanSpace.single i1 1 : EuclideanSpace ℝ (Fin d)) ∈
        {x : EuclideanSpace ℝ (Fin d) | 0 < x i0}} = ∅ := by
      ext l
      simp [h01.symm]
    rw [this]
    simp
  · rintro ⟨C, hC⟩
    let c : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 2
    let f : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    set A : ℝ := ∫ x, f x ^ 2 with hA
    set B : ℝ := ∫ x, ‖fderiv ℝ f x‖ ^ 2 with hB
    have hApos : 0 < A := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := c) ?_ ?_ ?_ ?_
      · exact f.continuous.pow 2
      · exact f.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
      · intro x; positivity
      · have : f c = 1 := f.one_of_mem_closedBall (by simp [f])
        simp [this]
    set R : ℝ := |C * B| / A + 1 with hR
    have hR1 : 1 ≤ R := by
      have : 0 ≤ |C * B| / A := by positivity
      linarith
    have hRpos : 0 < R := by linarith
    have key := hC (fun x => f (R⁻¹ • x)) ?_ ?_ ?_
    · simp_rw [fderiv_comp_smul (f := ⇑f) R⁻¹,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at key
      rw [Measure.integral_comp_inv_smul volume (fun y => f y ^ 2) R, integral_const_mul,
          Measure.integral_comp_inv_smul volume (fun y => ‖fderiv ℝ f y‖ ^ 2) R] at key
      let k := |R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))|
      have hkpos : 0 < k := by unfold k; positivity
      change k * A ≤ C * ((R⁻¹)^2 * (k * B)) at key
      have h4 : A ≤ C * ((R⁻¹)^2 * B) :=
        le_of_mul_le_mul_left (by linarith only [key]) hkpos
      field_simp at h4
      have h6 : R * A = |C * B| + A := by
        rw [hR]; field_simp
      have h7 : R * A ≤ R ^ 2 * A := by
        nlinarith [mul_nonneg (mul_nonneg hRpos.le (sub_nonneg.2 hR1)) hApos.le]
      have h8 := le_abs_self (C * B)
      linarith
    · exact f.contDiff.comp (by fun_prop)
    · exact f.hasCompactSupport.comp_smul (inv_ne_zero hRpos.ne')
    · have hcl : IsClosed {x : EuclideanSpace ℝ (Fin d) | R ≤ x i0} :=
        isClosed_le continuous_const (by fun_prop)
      have hsub : Function.support (fun x : EuclideanSpace ℝ (Fin d) => f (R⁻¹ • x))
          ⊆ {x : EuclideanSpace ℝ (Fin d) | R ≤ x i0} := by
        intro x hx
        have hx' : R⁻¹ • x ∈ Function.support f := hx
        rw [f.support_eq, Metric.mem_ball, dist_eq_norm] at hx'
        have h1 := (PiLp.norm_apply_le (R⁻¹ • x - c) i0).trans_lt hx'
        change ‖(R⁻¹ • x - c) i0‖ < (1:ℝ) at h1
        simp [c,Real.norm_eq_abs,abs_lt] at h1
        have h5 : 1 < R⁻¹ * x i0 := by linarith
        simpa [← mul_assoc,hRpos.ne'] using (mul_lt_mul_of_pos_left h5 hRpos).le
      intro x hx
      have := closure_minimal hsub hcl hx
      exact lt_of_lt_of_le hRpos this
