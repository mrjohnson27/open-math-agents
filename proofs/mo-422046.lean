import OMAStatements.S_mo_422046
import Mathlib

namespace W264M422

open scoped ContDiff

theorem pd_eq (g : (Fin 3 → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Fin 3 → ℝ) :
    OMA.S_mo_422046.partialDeriv i g x = fderiv ℝ g x (Pi.single i 1) := by
  unfold OMA.S_mo_422046.partialDeriv
  have h1 : HasFDerivAt g (fderiv ℝ g x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact ((hg.differentiable (by simp)) x).hasFDerivAt
  exact (h1.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv

theorem int_fd (g : (Fin 3 → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (v : Fin 3 → ℝ) : MeasureTheory.Integrable (fun x => fderiv ℝ g x v) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact hc.fderiv_apply ℝ v

theorem int_pd_zero (g : (Fin 3 → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (i : Fin 3) : ∫ x, OMA.S_mo_422046.partialDeriv i g x = 0 := by
  simp_rw [pd_eq g hg i]
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := MeasureTheory.volume) (f := fun _ => (1 : ℝ)) (g := g) (v := Pi.single i 1)
    (by simp) (by simpa using int_fd g hg hc (Pi.single i 1))
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _)
    (fun x _ => (hg.differentiable (by simp)) x)
  simpa using this

end W264M422

open W264M422 in
open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422046.main) := by
  intro H
  let ψ : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => ψ x • (Pi.single 0 1 : Fin 3 → ℝ)
  have hFs : ContDiff ℝ ∞ F := ψ.contDiff.smul contDiff_const
  have hFV : ∀ x, x ∉ Metric.closedBall (0 : Fin 3 → ℝ) 2 → F x = 0 := by
    intro x hx
    have : ψ x = 0 := by
      apply ψ.zero_of_le_dist
      simp only [Metric.mem_closedBall, not_le] at hx
      exact hx.le
    simp [F, this]
  obtain ⟨Φ, A, hΦ, hA, hΦV, hAV, hF⟩ :=
    H _ (isCompact_closedBall _ _) F hFs hFV
  have hA' := contDiff_pi.1 hA
  have cΦ : HasCompactSupport Φ := HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) 2) hΦV
  have cA (i : Fin 3) : HasCompactSupport (fun y => A y i) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) 2)
      (fun x hx => by simp [hAV x hx])
  have hpt : ∀ x, ψ x = OMA.S_mo_422046.partialDeriv 0 Φ x +
      (OMA.S_mo_422046.partialDeriv 1 (fun y => A y 2) x -
        OMA.S_mo_422046.partialDeriv 2 (fun y => A y 1) x) := by
    intro x
    have := congrFun (hF x) 0
    simpa [F, OMA.S_mo_422046.grad, OMA.S_mo_422046.curl] using this
  have hi (g : (Fin 3 → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
      (i : Fin 3) : MeasureTheory.Integrable (OMA.S_mo_422046.partialDeriv i g) := by
    rw [funext (pd_eq g hg i)]
    exact int_fd _ hg hc _
  have i1 := hi _ (hA' 2) (cA 2) 1
  have i2 := hi _ (hA' 1) (cA 1) 2
  apply (show 0 < ∫ x, ψ x from ψ.integral_pos).ne'
  simp_rw [hpt]
  erw [MeasureTheory.integral_add (hi Φ hΦ cΦ 0) (i1.sub i2), MeasureTheory.integral_sub i1 i2,
    int_pd_zero Φ hΦ cΦ 0, int_pd_zero _ (hA' 2) (cA 2) 1,
    int_pd_zero _ (hA' 1) (cA 1) 2]
  simp
