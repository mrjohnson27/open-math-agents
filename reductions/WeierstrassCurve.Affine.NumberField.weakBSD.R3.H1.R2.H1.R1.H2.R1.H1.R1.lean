import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
# An entire continuation criterion using only finite Dirichlet sums

Sample each Dirichlet polynomial at v(k) = 2 + 1/(k+1). Predict the next
sample by interpolating the first n. The absolute product of the distances
from the next point to all previous points is exactly (n+1)⁻ⁿ. H3 bounds
the prediction error times (R(n+1))ⁿ for every R > 0, allowing the cutoff
to depend on n. No complex derivatives or values outside absolute
convergence enter these arithmetic estimates.

H1 is proved in the standalone companion
https://lefttoask.com/contribute/f8c1be8eec51e1805c5d .
The bounded nodes give a geometric majorant on each ball for the Newton
series. H2 bounds the absolute sums on a separate sequence tending to
3/2 from above. This justifies taking the limit in the finite tests, and
the analytic identity theorem then gives equality in the full half-plane.
H2 and H3 are left as arithmetic steps.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1_H1_R1
open Polynomial Lagrange Finset Filter
open scoped Topology

/-- Entire interpolation for any bounded set of distinct nodes. -/
def H1 : Prop :=
  ∀ (v y : ℕ → ℂ), Function.Injective v → ∀ B : ℝ, 0 ≤ B → (∀ i, ‖v i‖ ≤ B) →
    (∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      ‖(y n - evalRingHom (v n) (interpolate (range n) v y)) /
        evalRingHom (v n) (nodal (range n) v)‖ * R ^ n ≤ M) →
    ∃ F : ℂ → ℂ, (∀ z, AnalyticAt ℂ F z) ∧ ∀ n : ℕ, F (v n) = y n

/-- Absolute sums at a sequence of real abscissae falling to 3/2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], ∀ k : ℕ, ∃ M : ℝ, ∀ N : ℕ,
    ∑ m ∈ range N, ‖LSeries.term (fun j => (E.LFunction j : ℂ))
      (3/2 + 1/((k:ℂ)+1)) m‖ ≤ M

/-- Uniform in the interpolation order n, eventual in the finite cutoff N. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let v := fun k : ℕ => 2 + 1/((k:ℂ)+1)
    let u := fun N k : ℕ => ∑ m ∈ range N, LSeries.term (fun j => (E.LFunction j : ℂ)) (v k) m
    ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ᶠ N in atTop,
      ‖u N n - evalRingHom (v n) (interpolate (range n) v (u N))‖ *
        (R * ((n:ℝ)+1)) ^ n ≤ M

theorem abs_of_samples (a : ℕ → ℂ)
    (hb : ∀ k : ℕ, ∃ M : ℝ, ∀ N : ℕ,
      ∑ m ∈ range N, ‖LSeries.term a (3/2 + 1/((k:ℂ)+1)) m‖ ≤ M) :
    ∀ s : ℂ, 3/2 < s.re → LSeriesSummable a s := by
  intro s hs
  have ht : Tendsto (fun k : ℕ => 3/2 + 1/((k:ℂ)+1)) atTop (𝓝 (3/2 : ℂ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_add (3/2 : ℂ)
  have hr : (3/2 : ℂ).re < s.re := by norm_num; exact hs
  obtain ⟨k,hk⟩ := ((Complex.continuous_re.tendsto _ |>.comp ht).eventually
    (gt_mem_nhds hr)).exists
  obtain ⟨M,hM⟩ := hb k
  apply LSeriesSummable.of_re_le_re (s := 3/2 + 1/((k:ℂ)+1)) (le_of_lt hk)
  exact summable_norm_iff.mp (summable_of_sum_range_le (fun _ => norm_nonneg _) hM)

theorem lseries_sample_unique (a : ℕ → ℂ) (F : ℂ → ℂ)
    (hF : ∀ z, AnalyticAt ℂ F z)
    (hb : ∀ k : ℕ, ∃ M : ℝ, ∀ N : ℕ,
      ∑ m ∈ range N, ‖LSeries.term a (3/2 + 1/((k:ℂ)+1)) m‖ ≤ M)
    (he : ∀ k : ℕ, F (2 + 1/((k:ℂ)+1)) = LSeries a (2 + 1/((k:ℂ)+1))) :
    ∀ s : ℂ, 3/2 < s.re → F s = LSeries a s := by
  let U := {s : ℂ | 3/2 < s.re}
  have bound : LSeries.abscissaOfAbsConv a ≤ ((3/2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      abs_of_samples a hb y (by simpa using hy)
  have hf : AnalyticOnNhd ℂ F U := fun z _ => hF z
  have hg : AnalyticOnNhd ℂ (LSeries a) U := by
    intro z hz
    exact LSeries_analyticOnNhd a z (bound.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  have ht : Tendsto (fun k : ℕ => 2 + 1/((k:ℂ)+1)) atTop (𝓝 (2 : ℂ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_add (2 : ℂ)
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  intro s hs
  refine hf.eqOn_of_preconnected_of_mem_closure hg
    (convex_halfSpace_re_gt _).isPreconnected h2 ?_ hs
  apply mem_closure_of_tendsto ht
  filter_upwards with k
  refine ⟨he k, ?_⟩
  have hne : (k : ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  change (2 : ℂ) + 1 / ((k : ℂ)+1) ≠ 2
  simpa using one_div_ne_zero hne

lemma sample_re (k : ℕ) :
    3/2 < (2 + 1/((k:ℂ)+1)).re := by
  have he : (2 + 1/((k:ℂ)+1)) = (((2 + 1/((k:ℝ)+1)):ℝ):ℂ) := by push_cast; rfl
  rw [he, Complex.ofReal_re]
  have : 0 < 1 / ((k:ℝ)+1) := by positivity
  linarith

lemma sample_norm (k : ℕ) :
    ‖(2 + 1/((k:ℂ)+1))‖ ≤ 3 := by
  have he : (2 + 1/((k:ℂ)+1)) = (((2 + 1/((k:ℝ)+1)):ℝ):ℂ) := by push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : 1 / ((k:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
  linarith

lemma sample_injective : Function.Injective (fun k : ℕ => 2 + 1/((k:ℂ)+1)) := by
  intro i j e
  simpa only [add_right_inj, one_div, inv_inj, add_left_inj, Nat.cast_inj] using e

lemma sample_nodal_norm (n : ℕ) :
    let v := fun k : ℕ => 2 + 1/((k:ℂ)+1)
    ‖evalRingHom (v n) (nodal (range n) v)‖ = 1 / ((n:ℝ)+1)^n := by
  let v := fun k : ℕ => 2 + 1/((k:ℂ)+1)
  have he (k : ℕ) : v k = (((2 + 1/((k:ℝ)+1)):ℝ):ℂ) := by unfold v; push_cast; rfl
  let a := fun k : ℕ => (k:ℝ)+1
  have hdiff (j : ℕ) (hj : j ∈ range n) :
      ‖v n - v j‖ = a (n - 1 - j) / (a n * a j) := by
    have hj' := mem_range.mp hj
    rw [he, he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
    · unfold a
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      field_simp
      ring
    · have hnj : (j:ℝ) ≤ n := by exact_mod_cast hj'.le
      exact sub_nonpos.mpr (add_le_add_right (one_div_le_one_div_of_le (by positivity)
        (by linarith : (j:ℝ)+1 ≤ n+1)) 2)
  change ‖evalRingHom (v n) (nodal (range n) v)‖ = _
  rw [coe_evalRingHom, eval_nodal, norm_prod, prod_congr rfl hdiff,
    prod_div_distrib, prod_mul_distrib, prod_const, card_range, prod_range_reflect a]
  have hne : (∏ j ∈ range n, a j) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun j _ => (show 0 < a j by unfold a; positivity).ne')
  change _ = 1 / a n ^ n
  field_simp

lemma interp_limit (v y : ℕ → ℂ) (u : ℕ → ℕ → ℂ)
    (hy : ∀ i, Tendsto (fun N => u N i) atTop (𝓝 (y i))) (n : ℕ) :
    Tendsto (fun N => evalRingHom (v n) (interpolate (range n) v (u N))) atTop
      (𝓝 (evalRingHom (v n) (interpolate (range n) v y))) := by
  simp only [interpolate_apply, coe_evalRingHom, eval_finsetSum, eval_mul, eval_C]
  exact tendsto_finsetSum _ (fun i _ => (hy i).mul_const _)

lemma finite_test_limit (a : ℕ → ℂ)
    (hs : ∀ s : ℂ, 3/2 < s.re → LSeriesSummable a s)
    (R M : ℝ)
    (ht : let v := fun k : ℕ => 2 + 1/((k:ℂ)+1)
          let u := fun N k : ℕ => ∑ m ∈ range N, LSeries.term a (v k) m
          ∀ n : ℕ, ∀ᶠ N in atTop,
            ‖u N n - evalRingHom (v n) (interpolate (range n) v (u N))‖ *
              (R * ((n:ℝ)+1)) ^ n ≤ M) :
    let v := fun k : ℕ => 2 + 1/((k:ℂ)+1)
    let y := fun k => LSeries a (v k)
    ∀ n : ℕ, ‖(y n - evalRingHom (v n) (interpolate (range n) v y)) /
      evalRingHom (v n) (nodal (range n) v)‖ * R ^ n ≤ M := by
  let v := fun k : ℕ => 2 + 1/((k:ℂ)+1)
  let y := fun k => LSeries a (v k)
  let u := fun N k : ℕ => ∑ m ∈ range N, LSeries.term a (v k) m
  have hy (i) : Tendsto (fun N => u N i) atTop (𝓝 (y i)) := by
    have hm : Summable (LSeries.term a (v i)) := hs _ (sample_re i)
    exact hm.hasSum.tendsto_sum_nat
  dsimp only
  intro n
  have h := le_of_tendsto
    (((hy n).sub (interp_limit v y u hy n)).norm.mul_const ((R * ((n:ℝ)+1)) ^ n)) (ht n)
  rw [norm_div, sample_nodal_norm, one_div (((n:ℝ)+1)^n), div_inv_eq_mul, mul_right_comm, mul_assoc]
  rw [mul_pow] at h
  exact h

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1.H1 := by
  intro hi hb ht K _ _ _ E _
  let a := fun j => (E.LFunction j : ℂ)
  let v := fun k : ℕ => 2 + 1/((k:ℂ)+1)
  let y := fun k => LSeries a (v k)
  have hs := abs_of_samples a (hb K E)
  obtain ⟨F,hF,he⟩ := hi v y sample_injective 3 (by norm_num) sample_norm
    (by
      intro R hR
      obtain ⟨M,hM,h⟩ := ht K E R hR
      exact ⟨M,hM,finite_test_limit a hs R M h⟩)
  exact ⟨F,hF,lseries_sample_unique a F hF (hb K E) he⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1_H1_R1
