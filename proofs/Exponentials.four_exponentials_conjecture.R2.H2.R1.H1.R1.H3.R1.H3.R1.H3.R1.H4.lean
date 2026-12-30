import OMAReductions.R_Exponentials_four_exponentials_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Shared.TaylorSeries ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Filter PowerSeries Metric
open scoped Topology
def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial
variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}
lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..
@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp
@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]
lemma iteratedDeriv_eq_factorial_mul_coeff_taylorSeries (n : ℕ) (f) (x) :
    iteratedDeriv n f x = n.factorial * coeff n (taylorSeries x f) := by
  rw [coeff_taylorSeries]
  field_simp [Nat.factorial_ne_zero]
lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]
@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]
@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)
@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp
@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x
lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]
lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f := by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..
@[simp] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f
lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]
lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]
@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]
lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]
lemma taylorSeries_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]
lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative ℂ (taylorSeries x f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  field_simp
lemma taylorSeries_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹ := by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf, ← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h
lemma taylorSeries_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹ := by
  rw [div_eq_mul_inv, taylorSeries_mul hf (hg.inv hn), taylorSeries_inv hg hn]
lemma taylorSeries_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s, f i) = ∏ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2), ih h.2]
lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]
@[simp] lemma taylorSeries_fun_neg (x : ℂ) (f : ℂ → ℂ) :
    taylorSeries x (fun z => -f z) = -taylorSeries x f :=
  taylorSeries_neg x f
lemma taylorSeries_fun_add {x : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g :=
  taylorSeries_add hf hg
lemma taylorSeries_fun_sub {x : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g :=
  taylorSeries_sub hf hg
lemma taylorSeries_fun_mul {x : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g :=
  taylorSeries_mul hf hg
lemma taylorSeries_fun_pow {x : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (fun z => f z ^ n) = taylorSeries x f ^ n :=
  taylorSeries_pow hf n
lemma taylorSeries_fun_inv {x : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x (fun z => (f z)⁻¹) = (taylorSeries x f)⁻¹ :=
  taylorSeries_inv hf hn
lemma taylorSeries_fun_div {x : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (fun z => f z / g z) = taylorSeries x f * (taylorSeries x g)⁻¹ :=
  taylorSeries_div hf hg hn
lemma taylorSeries_fun_prod {ι : Type*} {x : ℂ}
    {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, taylorSeries x (f i) := by
  convert taylorSeries_prod h using 2
  funext z; simp
lemma taylorSeries_fun_sum {ι : Type*} {x : ℂ}
    {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  convert taylorSeries_sum h using 2
  funext z; simp
def analyticAtSubalgebra (x : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const
@[simp] lemma mem_analyticAtSubalgebra : f ∈ analyticAtSubalgebra x ↔ AnalyticAt ℂ f x := .rfl
def taylorSeriesHom (x : ℂ) : analyticAtSubalgebra x →ₐ[ℂ] PowerSeries ℂ where
  toFun f := taylorSeries x f
  map_one' := taylorSeries_one x
  map_zero' := taylorSeries_zero x
  map_mul' f g := taylorSeries_mul f.2 g.2
  map_add' f g := taylorSeries_add f.2 g.2
  commutes' r := taylorSeries_const x r
lemma taylorSeriesHom_apply (x f) : taylorSeriesHom x f = taylorSeries x f := rfl
lemma natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hf : AnalyticAt ℂ f x) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f x ↔ ∀ i < n, coeff i (taylorSeries x f) = 0 := by
  simp [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf, coeff_taylorSeries,
    div_eq_zero_iff, Nat.factorial_ne_zero]
lemma order_taylorSeries (hf : AnalyticAt ℂ f x) :
    (taylorSeries x f).order = analyticOrderAt f x := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries hf]
  exact ⟨fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h), nat_le_order _ _⟩
lemma taylorSeries_eq_zero_iff (hf : AnalyticAt ℂ f x) :
    taylorSeries x f = 0 ↔ f =ᶠ[𝓝 x] 0 := by
  rw [← order_eq_top, order_taylorSeries hf, analyticOrderAt_eq_top]
  rfl
lemma taylorSeries_eq_iff (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x f = taylorSeries x g ↔ f =ᶠ[𝓝 x] g := by
  rw [← sub_eq_zero, ← taylorSeries_sub hf hg, taylorSeries_eq_zero_iff (hf.sub hg)]
  simp [EventuallyEq, sub_eq_zero]
variable {r C₀ : ℝ}
lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC
lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz
open scoped NNReal ENNReal
variable {a : ℕ → ℂ}
lemma hasFPowerSeriesOnBall_of_hasSum {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ z ∈ ball x (r : ℝ), HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) x r := by
  constructor
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    apply FormalMultilinearSeries.le_radius_of_summable
    have hs' : x + s ∈ ball x (r : ℝ) := by simpa [mem_ball, dist_eq_norm] using hs
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h _ hs').summable.norm
  · positivity
  · intro y hy
    have hy' : x + y ∈ ball x (r : ℝ) := by
      simpa [eball_coe, mem_ball, dist_eq_norm] using hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_sub_cancel_left]
      using h _ hy'
lemma analyticOnNhd_ball_of_hasSum
    (h : ∀ z ∈ ball x r, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticOnNhd ℂ f (ball x r) := by
  intro z hz
  have hr := pos_of_mem_ball hz
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr h).analyticOnNhd z (by rwa [eball_coe])
lemma eventually_hasSum_taylorSeries (hf : AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  obtain ⟨r, hr, ha⟩ := nhds_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds _ hr) fun z hz =>
    hasSum_taylorSeries (AnalyticOnNhd.differentiableOn ha) hz
lemma hasFPowerSeriesAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) x := by
  obtain ⟨r, hr, h⟩ := nhds_basis_ball.eventually_iff.mp h
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr (fun _ hz => h hz)).hasFPowerSeriesAt
lemma hasFPowerSeriesAt_taylorSeries (hf : AnalyticAt ℂ f x) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff n (taylorSeries x f))) x :=
  hasFPowerSeriesAt_of_eventually_hasSum (eventually_hasSum_taylorSeries hf)
lemma coeff_taylorSeries_of_hasFPowerSeriesAt {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p x) (n : ℕ) :
    coeff n (taylorSeries x f) = p.coeff n := by
  rw [h.eq_formalMultilinearSeries (hasFPowerSeriesAt_taylorSeries h.analyticAt),
    FormalMultilinearSeries.coeff_ofScalars]
lemma analyticAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticAt ℂ f x := (hasFPowerSeriesAt_of_eventually_hasSum h).analyticAt
lemma coeff_taylorSeries_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) (n : ℕ) :
    coeff n (taylorSeries x f) = a n := by
  rw [coeff_taylorSeries_of_hasFPowerSeriesAt (hasFPowerSeriesAt_of_eventually_hasSum h),
    FormalMultilinearSeries.coeff_ofScalars]
lemma eventually_hasSum_iff {p : PowerSeries ℂ} :
    (∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n p * (z - x) ^ n) (f z)) ↔
      AnalyticAt ℂ f x ∧ taylorSeries x f = p := by
  constructor
  · exact fun h => ⟨analyticAt_of_eventually_hasSum h,
      PowerSeries.ext (coeff_taylorSeries_of_eventually_hasSum h)⟩
  · rintro ⟨hf, rfl⟩
    exact eventually_hasSum_taylorSeries hf
lemma taylorSeries_comp_const_add (x c f) :
    taylorSeries x (fun z => f (c + z)) = taylorSeries (c + x) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_const_add]
lemma taylorSeries_comp_add_const (x c f) :
    taylorSeries x (fun z => f (z + c)) = taylorSeries (x + c) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_add_const]
lemma taylorSeries_zero_polynomial (p : Polynomial ℂ) :
    taylorSeries 0 (fun z => p.eval z) = p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [taylorSeries_fun_add (AnalyticOnNhd.eval_polynomial p 0 trivial)
      (AnalyticOnNhd.eval_polynomial q 0 trivial), ip, iq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow (f := fun z => z) analyticAt_id]
    simp
lemma taylorSeries_polynomial (x) (p : Polynomial ℂ) :
    taylorSeries x (fun z => p.eval z) = Polynomial.taylor x p := by
  rw [← taylorSeries_zero_polynomial]
  simp_rw [Polynomial.taylor_eval]
  simpa using (taylorSeries_comp_add_const 0 x (fun z => p.eval z)).symm
private lemma split_center (hf : AnalyticAt ℂ f x) :
    ∃ h, AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] (fun z => f x + (z - x) * h z) := by
  have ha : AnalyticAt ℂ (fun z => f z - f x) x := hf.sub analyticAt_const
  have ho : (1 : ℕ) ≤ analyticOrderAt (fun z => f z - f x) x := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    simp
  obtain ⟨h, hh, eq⟩ := (natCast_le_analyticOrderAt ha).mp ho
  refine ⟨h, hh, ?_⟩
  simpa [EventuallyEq, sub_eq_iff_eq_add'] using eq
lemma taylorSeries_comp (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f ∘ g) =
      (taylorSeries (g x) f).subst (taylorSeries x g - C (g x)) := by
  let b := taylorSeries x g - C (g x)
  have b0 : constantCoeff b = 0 := by simp [b]
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero b0
  change taylorSeries x (f ∘ g) = (taylorSeries (g x) f).subst b
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨h, hh, he⟩ := split_center hf
    have e1 : taylorSeries (g x) f =
        C (f (g x)) + X * taylorSeries (g x) h := by
      have ha : AnalyticAt ℂ (fun z => z - g x) (g x) := analyticAt_id.sub analyticAt_const
      rw [taylorSeries_congr he, taylorSeries_fun_add analyticAt_const (ha.fun_mul hh),
        taylorSeries_const, taylorSeries_fun_mul ha hh, taylorSeries_fun_sub_center]
    have e2 : taylorSeries x (f ∘ g) =
        C (f (g x)) + b * taylorSeries x (h ∘ g) := by
      have ha : AnalyticAt ℂ (fun z => g z - g x) x := hg.sub analyticAt_const
      rw [taylorSeries_congr (he.comp_tendsto hg.continuousAt)]
      change taylorSeries x (fun z => _ + _ * (h ∘ g) z) = _
      rw [taylorSeries_fun_add analyticAt_const (ha.fun_mul (hh.comp hg)),
        taylorSeries_const, taylorSeries_fun_mul ha (hh.comp hg),
        taylorSeries_fun_sub hg analyticAt_const, taylorSeries_const]
    have e3 : ((taylorSeries (g x) f).subst b : PowerSeries ℂ) =
        C (f (g x)) + b * ((taylorSeries (g x) h).subst b : PowerSeries ℂ) := by
      rw [e1, subst_add hb, subst_mul hb, subst_C, subst_X hb]
      rfl
    rw [e2, e3, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    have : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : i = 0
    · simp [hi, b0]
    · rw [ih j (by omega) hh]
lemma taylorSeries_comp_zero (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g x)
    (h : g x = 0) :
    taylorSeries x (f ∘ g) = (taylorSeries 0 f).subst (taylorSeries x g) := by
  rw [taylorSeries_comp (h.symm ▸ hf) hg, h, map_zero, sub_zero]
variable {R : Type*} [CommSemiring R] [Algebra R ℂ]
lemma taylorSeries_aeval_polynomial (hf : AnalyticAt ℂ f x) (p : Polynomial R) :
    taylorSeries x (fun z => Polynomial.aeval (f z) p) =
      Polynomial.aeval (taylorSeries x f) p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (hf.aeval_polynomial p) (hf.aeval_polynomial q), ip, iq]
  | monomial n c =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow hf, PowerSeries.algebraMap_apply]
lemma taylorSeries_aeval_mvPolynomial {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) x) (p : MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q), ip, iq]
  | mul_X p i ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i), ih]
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm ===
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one
scoped instance {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R) := .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul, MvPolynomial.norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le := norm_smul_le
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [mem_support_iff, coeff_rename_mapDomain f hf, ← mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}
section Graded
variable [CommSemiring R]
lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))
lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb
lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n
lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _
lemma totalDegree_affMat_le [Fintype σ] {k : ℕ}
    {M : Matrix τ σ (MvPolynomial υ R)} {b : τ → MvPolynomial υ R}
    (hM : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k)
    (m : Mon τ d) (n : Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f := affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)
end Graded
section Seminorm
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}
lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n
lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)
open scoped NNReal
lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl
lemma sum_le_l1 (v : F) (r : σ → ℝ≥0) [Fintype I]
    {idx : I → σ →₀ ℕ} (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) ≤ l1 v r p := by
  classical
  let s := Finset.univ.image idx
  rw [l1_apply_of_support_subset v r (show p.support ⊆ s ∪ p.support from Finset.subset_union_right)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => mul_nonneg (apply_nonneg ..) (radiusWeight_nonneg ..)))
  rw [Finset.sum_image hi.injOn]
lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩
lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))
lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)
lemma sum_seminorm_subMat_le [Fintype J] (h1 : v 1 ≤ 1)
    {f : τ → MvPolynomial σ R}
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} (hf : ∀ i, l1 v r (f i) ≤ s i)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, v (subMat out inp f i j) * radiusWeight r (inp j) ≤ radiusWeight s (out i) :=
  (sum_le_l1 v r hi (monoEval (out i) f)).trans
    (seminorm_monoEval_le (by simpa) hf (out i))
lemma sum_seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j) * r j) + v (b i) ≤ s i) (m : Mon τ d) :
    ∑ n, v (affMat d M b m n) * radiusWeight r n.val ≤ radiusWeight s m.val :=
  sum_seminorm_subMat_le h1 (f := affine M b)
    (by simpa only [l1_affine] using h) Mon.val Mon.val_injective m
lemma seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j)) + v (b i) ≤ B) (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (coeff_le_l1 v n.val (monoEval m.val (affine M b))).trans <|
    (seminorm_monoEval_le_pow (by simpa) (zero_le_one.trans hB)
      (fun i => by simpa [l1_affine] using h i) _).trans
      (pow_le_pow_right₀ hB m.le)
end Seminorm
section Norm
variable [SeminormedCommRing R]
lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]
lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp
lemma sum_norm_coeff_le [Fintype I] {idx : I → σ →₀ ℕ}
    (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, ‖coeff (idx i) p‖ ≤ ‖p‖ := by
  rw [norm_eq_l1]
  simpa using sum_le_l1 (SeminormedRing.toRingSeminorm R) 1 hi p
lemma sum_norm_coeffVec_le [Finite σ] (d : ℕ) (p : MvPolynomial σ R) :
    ∑ m, ‖coeffVec d p m‖ ≤ ‖p‖ :=
  sum_norm_coeff_le Mon.val_injective p
lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]
lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]
lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
lemma norm_affine_linear_le [Fintype σ] {M : Matrix τ σ R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (i : τ) :
    ‖affine M 0 i‖ ≤ Fintype.card σ * B := by
  rw [norm_affine]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
variable [NormOneClass R]
lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m
lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)
lemma norm_subMat_le (hB : 0 ≤ B)
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (i : I) (j : J) :
    ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (norm_coeff_le ..).trans (norm_monoEval_le hB hf _)
lemma sum_norm_subMat_le (hB : 0 ≤ B) [Fintype J]
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (sum_norm_coeff_le hi _).trans (norm_monoEval_le hB hf _)
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m
lemma sum_norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m
lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m
lemma sum_norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  sum_norm_affMat_le_of_affine
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hB)
    (norm_affine_linear_le hM) m
lemma norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)
lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)
lemma norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_linear_le hB hM m)
end Norm
end OAI.NumberTheory.Transcendence.PolyAction
namespace MvPolynomial
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ R S : Type*} {d : ℕ} {B E : ℝ}
section Seminorm
variable [CommRing R] [CommRing S] {F G : Type*}
variable [FunLike F R ℝ] [RingSeminormClass F R ℝ] [FunLike G S ℝ] [RingSeminormClass G S ℝ]
variable {v : F} {w : G} {φ : R →+* S} {x y : σ → S}
lemma eval₂Hom_sub_le_l1 {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ r i) (hy : ∀ i, w (y i) ≤ r i)
    (hxy : ∀ i, w (x i - y i) ≤ r i * E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v r p * d * E := by
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [l1_apply, Finset.sum_mul, Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun m hm => ?_)
  have hd : (m.degree : ℝ) ≤ d := by exact_mod_cast (degree_le_totalDegree hm).trans hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r m))) hE)
  clear hd hm hp
  change w (eval₂Hom φ x (monomial m (p.coeff m)) - eval₂Hom φ y
    (monomial m (p.coeff m))) ≤ v (p.coeff m) * radiusWeight r m * m.degree * E
  generalize p.coeff m = a
  induction m using Finsupp.induction_single_one with
  | zero =>
    change w (eval₂Hom φ x (C a) - eval₂Hom φ y (C a)) ≤ _
    simp
  | step m i ih =>
    have hh : w (eval₂Hom φ y (monomial m a)) ≤ v a * radiusWeight r m := by
      simpa using eval₂Hom_le_l1 hφ hy (monomial m a)
    rw [monomial_add_single, pow_one, map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      ← sub_add_sub_cancel _ (eval₂Hom φ y (monomial m a) * x i), ← sub_mul, ← mul_sub]
    refine (map_add_le_add w ..).trans ?_
    refine (add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul ih (hx i) (apply_nonneg ..)
        ((apply_nonneg ..).trans ih)))
      ((map_mul_le_mul ..).trans (mul_le_mul hh (hxy i) (apply_nonneg ..)
        ((apply_nonneg ..).trans hh)))).trans ?_
    apply le_of_eq
    simp only [radiusWeight_add, radiusWeight_single, pow_one, map_add, Finsupp.degree_single,
      Nat.cast_add, Nat.cast_one]
    ring
lemma eval₂Hom_sub_le_pow
    (hφ : ∀ a, w (φ a) ≤ v a) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ B) (hy : ∀ i, w (y i) ≤ B)
    (hxy : ∀ i, w (x i - y i) ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v 1 p * (d * B ^ (d - 1)) * E := by
  have hpos : 0 < B := by positivity
  let b : ℝ≥0 := ⟨B, hpos.le⟩
  have he : 0 ≤ E / B := by positivity
  calc
    _ ≤ l1 v (fun _ => b) p * d * (E / B) :=
      eval₂Hom_sub_le_l1 (r := fun _ => b) hφ he hx hy
        (fun i => (hxy i).trans_eq (mul_div_cancel₀ E hpos.ne').symm) hp
    _ ≤ (l1 v 1 p * B ^ d) * d * (E / B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((l1_const_le v (r := b) hB p).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hp) (apply_nonneg ..)))
        (Nat.cast_nonneg _)) he
    _ = _ := by
      cases d with
      | zero => simp
      | succ d =>
        rw [Nat.succ_sub_one, pow_succ]
        linear_combination (l1 v 1 p * B ^ d * (d.succ : ℝ)) * mul_div_cancel₀ E hpos.ne'
end Seminorm
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_eval₂Hom_sub_le_pow {φ : R →+* S} {x y : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval₂Hom φ x p - eval₂Hom φ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  eval₂Hom_sub_le_pow (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) hφ hB hE hx hy hxy hp
lemma norm_eval_sub_le_pow {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval x p - eval y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hE hx hy hxy hp
lemma norm_bind₁_sub_le_pow {x y : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖bind₁ x p - bind₁ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := C) (by simp) hB hE hx hy hxy hp
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ I J : Type*} {R : Type*} {d : ℕ} {B E : ℝ}
lemma affine_sub [CommRing R] [Fintype σ]
    (M N : Matrix τ σ R) (b c : τ → R) (i : τ) :
    affine M b i - affine N c i = affine (M - N) (b - c) i := by
  simp [affine, sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm]
variable [SeminormedCommRing R] [NormOneClass R]
lemma norm_monoEval_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {m : σ →₀ ℕ} (hm : m.degree ≤ d) :
    ‖monoEval m x - monoEval m y‖ ≤ d * B ^ (d - 1) * E := by
  have hp : (monomial m (1 : R)).totalDegree ≤ d :=
    (totalDegree_monomial_le ..).trans hm
  simpa [monoEval, eval_monomial] using norm_eval_sub_le_pow hB hE hx hy hxy hp
lemma norm_evalVec_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    (m : Mon σ d) :
    ‖evalVec d x m - evalVec d y m‖ ≤ d * B ^ (d - 1) * E :=
  norm_monoEval_sub_le hB hE hx hy hxy m.le
lemma sum_norm_subMat_sub_le [Fintype J] {f g : τ → MvPolynomial σ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hfg : ∀ i, ‖f i - g i‖ ≤ E)
    {out : I → τ →₀ ℕ} {inp : J → σ →₀ ℕ} (hi : Function.Injective inp)
    {i : I} (ho : (out i).degree ≤ d) :
    ∑ j, ‖subMat out inp f i j - subMat out inp g i j‖ ≤ d * B ^ (d - 1) * E := by
  simp only [subMat_apply, ← coeff_sub]
  exact (sum_norm_coeff_le hi _).trans (norm_monoEval_sub_le hB hE hf hg hfg ho)
variable [Fintype σ] {M N : Matrix τ σ R} {b c : τ → R}
lemma sum_norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E := by
  apply sum_norm_subMat_sub_le hB hE _ _ _ Mon.val_injective m.le
  · simpa only [norm_affine]
  · simpa only [norm_affine]
  · simpa only [affine_sub, norm_affine]
lemma norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E :=
  le_trans (Finset.single_le_sum (f := fun n => ‖affMat d M b m n - affMat d N c m n‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_sub_le_of_sum hB hE hM hN h m)
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open PolyAction MvPolynomial
open scoped MvPolynomialNorm
variable {ι : Type*} [Fintype ι] {d : ℕ}
lemma totalDegree_symPoly_le (m n : Mon ι d) :
    (symPoly ι d m n).totalDegree ≤ d := by
  unfold symPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symPoly_le (m n : Mon ι d) :
    ‖symPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
lemma totalDegree_symInvPoly_le (m n : Mon ι d) :
    (symInvPoly ι d m n).totalDegree ≤ d := by
  unfold symInvPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symInvPoly_le (m n : Mon ι d) :
    ‖symInvPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symInvPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
variable {R : Type*} [SeminormedCommRing R] [NormOneClass R]
variable [DecidableEq ι] {g : AGL ι R} {B : ℝ}
lemma norm_sym_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.lin i j)) (fun i => h (.offset i)) m n
lemma norm_sym_inv_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g⁻¹).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.linInv i j)) (fun i => h (.offsetInv i)) m n
end OAI.NumberTheory.Transcendence.AGL
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.KroneckerRank ===
section
section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.JetMat ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open scoped Kronecker
variable {α β γ R S : Type*}
section jetMat
open PowerSeries
variable [Semiring R]
def jetMat (n : ℕ) (f : Matrix α β R⟦X⟧) : Matrix (α × Fin n) (β × Fin n) R :=
  Matrix.of (fun i j => coeff i.2 (f i.1 j.1 * X ^ (j.2 : ℕ)))
variable (n : ℕ) (f : Matrix α β R⟦X⟧)
theorem jetMat_apply (i j) : jetMat n f i j =
    if (j.2 : ℕ) ≤ i.2 then coeff ((i.2 : ℕ) - j.2) (f i.1 j.1) else 0 :=
  coeff_mul_X_pow' ..
theorem jetMat_apply' (i j) :
    jetMat n f i j = coeff i.2 (f i.1 j.1 * X ^ (j.2 : ℕ)) := rfl
@[simp] theorem jetMat_zero : jetMat n (0 : Matrix α β R⟦X⟧) = 0 := by
  ext
  simp [jetMat]
theorem jetMat_add (g) : jetMat n (f + g) = jetMat n f + jetMat n g := by
  ext
  simp [jetMat, add_mul]
theorem jetMat_map [Semiring S] (φ : R →+* S) :
    jetMat n (f.map (PowerSeries.map φ)) = (jetMat n f).map φ := by
  ext
  simp [jetMat_apply, apply_ite φ]
theorem jetMat_C (g : Matrix α β R) :
    jetMat n (g.map PowerSeries.C) = g ⊗ₖ 1 := by
  ext
  simp [jetMat, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Matrix.one_apply,
    Fin.ext_iff]
@[simp] theorem jetMat_one [DecidableEq α] :
    jetMat n (1 : Matrix α α R⟦X⟧) = 1 := by
  simpa [Matrix.one_kronecker_one] using jetMat_C n (1 : Matrix α α R)
theorem coeff_mul_jet (i : Fin n) (p q : R⟦X⟧) :
    coeff i (p * q) =
      ∑ j : Fin n, coeff i (p * X ^ (j : ℕ)) * coeff j q := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => coeff i (p * X ^ j) * coeff j q)]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono i.isLt) ?_ ?_
  · intro j hj
    have hij : ¬ j ≤ i.val := by simpa using (Finset.mem_sdiff.mp hj).2
    rw [coeff_mul_X_pow', if_neg hij, zero_mul]
  · intro j hj
    rw [coeff_mul_X_pow', if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rfl
theorem jetMat_mul [Fintype β] (g : Matrix β γ R⟦X⟧) :
    jetMat n (f * g) = jetMat n f * jetMat n g := by
  ext
  simp only [jetMat_apply', Matrix.mul_apply, Finset.sum_mul, map_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_mul_jet n]
def jetCols (n : ℕ) (f : Matrix α β R⟦X⟧) : Matrix (α × Fin n) β R :=
  Matrix.of (fun i j => coeff i.2 (f i.1 j))
@[simp] theorem jetCols_apply (i j) :
    jetCols n f i j = coeff i.2 (f i.1 j) := rfl
theorem jetCols_mul [Fintype β] (g : Matrix β γ R⟦X⟧) :
    jetCols n (f * g) = jetMat n f * jetCols n g := by
  ext
  simp only [jetCols_apply, jetMat_apply', Matrix.mul_apply, map_sum,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => coeff_mul_jet ..
theorem jetMat_submatrix {ι κ : Type*} (a : ι → α) (b : κ → β) :
    jetMat n (f.submatrix a b) =
      (jetMat n f).submatrix (Prod.map a id) (Prod.map b id) := rfl
theorem jetMat_eq_of_coeff_eq (g)
    (h : ∀ i j, ∀ k < n, coeff k (f i j) = coeff k (g i j)) :
    jetMat n f = jetMat n g := by
  ext i j
  rw [jetMat_apply, jetMat_apply, h _ _ _ (lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)]
theorem jetMat_submatrix_of_le {m : ℕ} (h : n ≤ m) :
    (jetMat m f).submatrix (Prod.map id (Fin.castLE h)) (Prod.map id (Fin.castLE h)) =
      jetMat n f := rfl
end jetMat
section translateMat
variable [CommSemiring R]
open Polynomial
def translateMat (m n : ℕ) (a : R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of (fun i j => (taylor a (X ^ (j : ℕ))).coeff i)
variable (m n : ℕ) (a : R)
theorem translateMat_apply (i j) :
    translateMat m n a i j = j.val.choose i.val * a ^ (j.val - i.val) := by
  rw [translateMat, Matrix.of_apply, taylor_coeff, ← monomial_one_right_eq_X_pow,
    hasseDeriv_monomial, eval_monomial, mul_one]
theorem translateMat_zero_apply (i j) :
    translateMat m n (0 : R) i j = if i.val = j.val then 1 else 0 := by
  simp [translateMat, coeff_X_pow]
@[simp] theorem translateMat_zero : translateMat m m (0 : R) = 1 := by
  ext
  simp [translateMat_zero_apply, Matrix.one_apply, Fin.ext_iff]
theorem translateMat_map [CommSemiring S] (φ : R →+* S) :
    translateMat m n (φ a) = (translateMat m n a).map φ := by
  ext
  simp [translateMat_apply]
theorem coeff_taylor_eq_sum_translateMat (p : R[X]) (hp : p.natDegree < n) (i : Fin m) :
    (taylor a p).coeff i = ∑ j, translateMat m n a i j * p.coeff j.val := by
  have H := p.as_sum_range_C_mul_X_pow' hp
  rw [← Fin.sum_univ_eq_sum_range] at H
  conv_lhs => rw [H, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_mul, taylor_C, coeff_C_mul, mul_comm]
  rfl
theorem translateMat_mul {ℓ m n : ℕ} (h : n ≤ m) (a b : R) :
    translateMat ℓ m a * translateMat m n b = translateMat ℓ n (a + b) := by
  ext i j
  symm
  rw [Matrix.mul_apply]
  rw [translateMat, Matrix.of_apply, ← taylor_taylor]
  rw [coeff_taylor_eq_sum_translateMat ℓ m]
  · rfl
  · rw [natDegree_taylor]
    exact (natDegree_X_pow_le j.val).trans_lt (j.isLt.trans_le h)
theorem translateMat_zero_mul {ℓ m n : ℕ} (h : ℓ ≤ m) (a : R) :
    translateMat ℓ m (0 : R) * translateMat m n a = translateMat ℓ n a := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h i)]
  · rw [translateMat_zero_apply, if_pos (by rfl), one_mul]
    rfl
  · intro k _ hk
    rw [translateMat_zero_apply, if_neg (fun h => hk (Fin.ext h.symm)), zero_mul]
  · simp
end translateMat
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Taylor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix PowerSeries Metric Filter
open scoped Topology
open Real (exp log)
variable {R a : ℝ}
theorem taylor_error_one (hR : 2 ≤ R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 R)) (hb : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ exp a) (N : ℕ) :
    ‖f 1 - f 0 - ∑ k : Fin N, coeff (k.val + 1) (taylorSeries 0 f)‖ ≤
      exp (a - N * log R) := by
  have hR0 : 0 < R := by linarith
  have h : (1 : ℂ) ∈ ball 0 R := by simp; linarith
  have hs := hasSum_taylorSeries hf.differentiableOn h
  simp only [sub_zero, one_pow, mul_one] at hs
  have ht := (hasSum_nat_add_iff' (N + 1)).mpr hs
  rw [Finset.sum_range_succ', coeff_zero_eq_constantCoeff, constantCoeff_taylorSeries,
      ← Fin.sum_univ_eq_sum_range, add_comm _ (f 0), ← sub_sub] at ht
  have hg : HasSum (fun n => exp a / R^N / 2 * (1 / 2)^n) (exp (a - N * log R)) := by
    convert! (hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left
      (exp a / R^N / 2) using 1
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hR0]
    ring
  refine ht.norm_le_of_bounded hg fun n =>
    (norm_coeff_taylorSeries_le hR0 hf hb _).trans ?_
  rw [pow_add, pow_succ, mul_comm (R^n), ← div_div, ← div_div, one_div, inv_pow,
      ← div_eq_mul_inv]
  gcongr
variable {m n q : Type*} [Fintype n] [Fintype q]
theorem lowRank_taylor {K : Type*} [Field K] [CharZero K]
    {F : Matrix m n K⟦X⟧}
    (G : Matrix m q K⟦X⟧) (H : Matrix q n K⟦X⟧)
    (h : ∀ i j, PowerSeries.derivative K (F i j) = (G * H) i j) (N : ℕ) :
    LowRank (Fintype.card q * (N : ℝ))
      (Matrix.of (fun i j => ∑ k : Fin N, coeff (k.val + 1) (F i j))) := by
  let A : Matrix m (q × Fin N) K := Matrix.of fun i l =>
    ∑ k : Fin N, coeff k.val (G i l.1 * X ^ l.2.val) / (k.val + 1 : K)
  let B : Matrix (q × Fin N) n K := Matrix.of fun l j => coeff l.2.val (H l.1 j)
  suffices A * B = Matrix.of (fun i j => ∑ k : Fin N, coeff (k.val + 1) (F i j)) by
    rw [← this]
    simpa using LowRank.mul A B
  ext i j
  simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rewrite [div_eq_iff (by exact_mod_cast Nat.succ_ne_zero k.val), ← coeff_derivative, h,
      Matrix.mul_apply, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (coeff_mul_jet N k (G i a) (H a j)).symm
theorem near_of_deriv {F : ℂ → Matrix m n ℂ}
    (hR : 2 ≤ R) (hf : ∀ i j, DiffContOnCl ℂ (fun z => F z i j) (ball 0 R))
    (hb : ∀ z ∈ sphere 0 R, MatSmall a (F z))
    {G : ℂ → Matrix m q ℂ} {H : ℂ → Matrix q n ℂ}
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) 0)
    (hH : ∀ i j, AnalyticAt ℂ (fun z => H z i j) 0)
    (hd : ∀ i j, deriv (fun z => F z i j) =ᶠ[𝓝 0] fun z => (G z * H z) i j) (N : ℕ) :
    Near (Fintype.card q * (N : ℝ)) (a - N * log R) (F 1) (F 0) := by
  refine ⟨_, lowRank_taylor
    (F := Matrix.of fun i j => taylorSeries 0 (fun z => F z i j))
    (Matrix.of fun i j => taylorSeries 0 (fun z => G z i j))
    (Matrix.of fun i j => taylorSeries 0 (fun z => H z i j)) ?_ N,
    fun i j => taylor_error_one hR (hf i j) (fun z hz => hb z hz i j) N⟩
  intro i j
  rw [Matrix.of_apply, ← taylorSeries_deriv, taylorSeries_congr (hd i j)]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [taylorSeries_fun_sum (f := fun k z => G z i k * H z k j)
    (fun k _ => (hG i k).mul (hH k j))]
  exact Finset.sum_congr rfl fun k _ => taylorSeries_fun_mul (hG i k) (hH k j)
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel
open Matrix MatrixApprox
open Real (exp log)
def pascal (P : ℕ) : Matrix (Fin P) (Fin P) ℤ :=
  Matrix.of fun i j => (P + i.val + j.val).choose j.val
def tailTr (P : ℕ) (a : ℤ) : Matrix (Fin P) (Fin P) ℤ :=
  (translateMat (P + P) (P + P) a).submatrix (Fin.natAdd P) (Fin.natAdd P)
def pascalInv (P : ℕ) : Matrix (Fin P) (Fin P) ℤ :=
  tailTr P (-1) * (translateMat P P (-1))ᵀ
theorem tail_mul (P : ℕ) : tailTr P (-1) * tailTr P 1 = 1 := by
  have hh : translateMat (P + P) (P + P) (-1 : ℤ) * translateMat _ (P + P) 1 = 1 := by
    rw [translateMat_mul le_rfl, neg_add_cancel, translateMat_zero]
  ext i j
  have h := congrFun (congrFun hh (Fin.natAdd P i)) (Fin.natAdd P j)
  rw [Matrix.mul_apply, Fin.sum_univ_add, Finset.sum_eq_zero, zero_add] at h
  · simpa [Matrix.mul_apply, tailTr, Matrix.one_apply, Fin.ext_iff] using h
  · intro k _
    rw [translateMat_apply, Nat.choose_eq_zero_of_lt]
    · simp
    · simp; omega
theorem pascal_factor (P : ℕ) :
    pascal P = (translateMat P P 1)ᵀ * tailTr P 1 := by
  ext i j
  simp only [pascal, of_apply, Matrix.mul_apply, transpose_apply, tailTr, submatrix_apply,
    translateMat_apply, one_pow, mul_one, Fin.val_natAdd]
  norm_cast
  rw [add_comm P, add_assoc, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * (P + j.val).choose (P + k))]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono j.isLt) ?_ ?_
  · intro k hk
    have : j.val < k := by simpa [Nat.succ_le_iff] using (Finset.mem_sdiff.mp hk).2
    rw [Nat.choose_eq_zero_of_lt (by omega : P + j.val<P + k), mul_zero]
  · intro k hk
    have := Finset.mem_range.mp hk
    rw [← Nat.choose_symm (by omega : P + k ≤ P + j.val), Nat.add_sub_add_left]
theorem pascalInv_mul (P : ℕ) : pascalInv P * pascal P = 1 := by
  rw [pascal_factor, pascalInv, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (tailTr P 1),
      ← transpose_mul, translateMat_mul le_rfl, add_neg_cancel, translateMat_zero,
      transpose_one, Matrix.one_mul, tail_mul]
theorem choose_le_exp (n k : ℕ) : (n.choose k : ℝ) ≤ exp n := by
  calc
    _ ≤ (2 : ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n k
    _ ≤ exp 1 ^ n := by
      gcongr
      exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)
    _ = exp n := by rw [← Real.exp_nat_mul, mul_one]
theorem pascalInv_small (P : ℕ) :
    MatSmall (4 * P) ((pascalInv P).map (Int.castRingHom ℂ)) := by
  have h (n : ℕ) : MatSmall n ((translateMat n n (-1)).map (Int.castRingHom ℂ)) := by
    intro i j
    simp [translateMat_apply, norm_pow]
    exact (choose_le_exp ..).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr j.isLt.le))
  have hp : MatSmall ((P + P : ℕ) : ℝ) ((tailTr P (-1)).map (Int.castRingHom ℂ)) :=
    (h (P + P)).submatrix (Fin.natAdd P) (Fin.natAdd P)
  rw [pascalInv, Matrix.map_mul, transpose_map]
  refine (hp.mul (h P).transpose).mono ?_
  rw [Fintype.card_fin, Nat.cast_add]
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) P)]
variable {F : Type*} [Field F]
def trunc (n : ℕ) (z : F) : F :=
  ∑ k ∈ Finset.range (n + 1), z ^ k / k.factorial
def entry (i j : ℕ) (d : ℤ) (w : F) : F :=
  (i + j).choose j * (d : F)⁻¹ ^ (i + j + 1) * trunc (i + j) (-d * w)
theorem trunc_zero (n : ℕ) : trunc n (0 : F) = 1 := by
  simp [trunc, Finset.sum_range_succ']
theorem trunc_succ (n : ℕ) (z : F) :
    trunc (n + 1) z = trunc n z + z^(n + 1) / (n + 1).factorial :=
  Finset.sum_range_succ _ _
theorem norm_trunc (n : ℕ) (z : ℂ) : ‖trunc n z‖ ≤ exp ‖z‖ := by
  apply (norm_sum_le _ _).trans
  simp only [norm_div, norm_pow, Complex.norm_natCast]
  exact Real.sum_le_exp_of_nonneg (norm_nonneg _) _
private theorem trunc_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (trunc n) (trunc n z - z^n / n.factorial) z := by
  induction n with
  | zero => unfold trunc; simpa using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    rw [trunc_succ, add_sub_cancel_right]
    rw [show trunc (n + 1) = (fun x : ℂ => trunc n x + x^(n + 1) / (n + 1).factorial)
          from funext (trunc_succ n)]
    convert! ih.add ((hasDerivAt_pow (n + 1) z).div_const ((n + 1).factorial : ℂ)) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    field_simp
    ring
private theorem entry_deriv (i j : ℕ) {d : ℤ} (hd : d ≠ 0) (z : ℂ) :
    HasDerivAt (fun w => Complex.exp (d * w) * entry i j d w)
      (Complex.exp (d * z) * ((-z)^i / i.factorial) * ((-z)^j / j.factorial)) z := by
  unfold entry
  have h (b : ℂ) : HasDerivAt (fun w => b * w) b z := by
    simpa using (hasDerivAt_id' z).const_mul b
  convert! (h d).cexp.mul (((trunc_deriv (i + j) _).comp z (h (-d))).const_mul
    ((i + j).choose j * (d : ℂ)⁻¹ ^ (i + j + 1))) using 1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [Function.comp_apply, ← Nat.choose_symm_add, Nat.cast_add_choose]
  rw [inv_pow, pow_succ]
  field_simp [Nat.factorial_ne_zero]
  ring
theorem norm_entry (i j : ℕ) {d : ℤ} {a : ℝ} (hd : exp a ≤ |(d : ℝ)|) (w : ℂ) :
    ‖entry i j d w‖ ≤
      exp (i + j + (i + j + 1) * (-a) + ‖(d:ℂ) * w‖) := by
  apply norm_mul_le_exp
  · apply norm_mul_le_exp
    · rw [Complex.norm_natCast, ← Nat.cast_add i j]
      exact choose_le_exp ..
    · rw [norm_pow, norm_inv, Complex.norm_intCast, ← Nat.cast_add i j,
          ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_neg]
      gcongr
  · exact (norm_trunc ..).trans_eq (by rw [neg_mul, norm_neg])
variable {K : Type*} (u : K → ℕ)
def shift (k l : K) : ℤ := u k + 1 - (u l : ℤ)
theorem shift_self (k : K) : shift u k k = 1 := by unfold shift; ring
def Far : Prop := ∀ k l, k ≠ l → exp 20 ≤ |(shift u k l : ℝ)|
variable {u} in
theorem Far.abs (h : Far u) (k l : K) : exp 0 ≤ |(shift u k l : ℝ)| := by
  by_cases hk : k = l
  · simp [hk, shift_self]
  exact (Real.exp_le_exp.mpr (by norm_num : (0:ℝ) ≤ 20)).trans (h k l hk)
variable {u} in
theorem Far.ne (h : Far u) (k l : K) : shift u k l ≠ 0 := by
  intro he
  have := h.abs k l
  norm_num [he] at this
variable (P : ℕ)
abbrev Jet (K : Type*) (P : ℕ) := Fin P × K
def base (w : F) : Matrix (Jet K P) (Jet K P) F :=
  Matrix.of fun i j => entry (P + i.1.val) j.1.val (shift u i.2 j.2) w
def raw (w : F) : Matrix (Jet K P) (Jet K P) F :=
  Matrix.of fun i j => ∑ t, (pascalInv P i.1 t : F) * base u P w (t, i.2) j
def twist (w : ℂ) (A : Matrix (Jet K P) (Jet K P) ℂ) :
    Matrix (Jet K P) (Jet K P) ℂ :=
  Matrix.of fun i j => Complex.exp (shift u i.2 j.2 * w) * A i j
theorem twist_zero (A : Matrix (Jet K P) (Jet K P) ℂ) : twist u P 0 A = A := by
  ext; simp [twist]
theorem raw_map {L : Type*} [Field L] (σ : F →+* L) (w : F) :
    (raw u P w).map σ = raw u P (σ w) := by
  ext; simp [raw, base, entry, trunc]
section
variable [Fintype K] [DecidableEq K]
variable (K F) in
def normMat : Matrix (Jet K P) (Jet K P) F :=
  Matrix.blockDiagonal fun _ => (pascalInv P).map (Int.castRingHom F)
omit [Fintype K] in
theorem normMat_small : MatSmall (4 * P) (normMat ℂ K P) := by
  intro i j
  rw [normMat, Matrix.blockDiagonal_apply]
  split
  · exact pascalInv_small P _ _
  · simpa using (Real.exp_pos (4 * P)).le
theorem twist_raw (w : ℂ) :
    twist u P w (raw u P w) = normMat ℂ K P * twist u P w (base u P w) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Fintype.sum_eq_single i.2]
  · simp only [normMat, blockDiagonal_apply, twist, of_apply, raw, ↓reduceIte,
      Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · intro l hl
    simp [normMat, blockDiagonal_apply, Ne.symm hl]
end
theorem raw_match (k : K) (i j : Fin P) :
    raw u P (0 : F) (i, k) (j, k) = if i = j then 1 else 0 := by
  have h := congrArg (fun M => (M i j : ℤ)) (pascalInv_mul P)
  apply_fun (Int.cast : ℤ → F) at h
  simpa [raw, base, shift_self, entry, trunc_zero, pascal, Matrix.one_apply,
    Matrix.mul_apply, apply_ite Int.cast] using h
theorem norm_base {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (i j : Jet K P)
    (hd : exp a ≤ |(shift u i.2 j.2 : ℝ)|) :
    ‖base u P w i j‖ ≤ exp ((3 - a) * P + ‖shift u i.2 j.2 * w‖) := by
  apply (norm_entry (P + i.1.val) j.1.val hd w).trans
  apply Real.exp_le_exp.mpr
  push_cast
  have hi : (i.1.val : ℝ) ≤ P := Nat.cast_le.mpr i.1.isLt.le
  have hj : (j.1.val : ℝ) ≤ P := Nat.cast_le.mpr j.1.isLt.le
  nlinarith [Nat.cast_nonneg (α := ℝ) i.1.val, Nat.cast_nonneg (α := ℝ) j.1.val]
theorem norm_raw {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (i j : Jet K P)
    (hd : exp a ≤ |(shift u i.2 j.2 : ℝ)|) :
    ‖raw u P w i j‖ ≤ exp ((8 - a) * P + ‖shift u i.2 j.2 * w‖) := by
  apply (norm_sum_le_exp (fun t => norm_mul_le_exp
    (b := (3 - a) * P + ‖shift u i.2 j.2 * w‖) (pascalInv_small P i.1 t)
    (norm_base u P ha w (t, i.2) j hd))).trans
  rw [Fintype.card_fin]
  apply Real.exp_le_exp.mpr
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) P)]
variable {u} in
theorem pure_small [DecidableEq K] (h : Far u) :
    MatSmall (-(P : ℝ)) (raw u P (0 : ℂ) - 1) := by
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.sub_apply, Matrix.one_apply]
  by_cases hk : k = l
  · subst l
    simpa [raw_match] using (Real.exp_pos (-(P : ℝ))).le
  · rw [if_neg (by simp [hk]), sub_zero]
    apply (norm_raw u P (by norm_num : (0 : ℝ) ≤ 20) 0 (i, k) (j, l) (h k l hk)).trans
    rw [mul_zero, norm_zero, add_zero]
    exact Real.exp_le_exp.mpr (by linarith)
private def path (w z : ℂ) : Matrix (Jet K P) (Jet K P) ℂ :=
  twist u P (w * z) (base u P (w * z))
variable {u} in
private theorem path_deriv (h : Far u) (w : ℂ) (i j : Jet K P) (z : ℂ) :
    HasDerivAt (fun z => path u P w z i j)
      (Complex.exp (shift u i.2 j.2 * (w * z)) *
       ((-(w * z))^(P + i.1.val) / (P + i.1.val).factorial) *
       ((-(w * z))^j.1.val / j.1.val.factorial) * w) z :=
  (entry_deriv _ _ (h.ne _ _) (w * z)).comp z
    (show HasDerivAt (fun z => w * z) w z by simpa using (hasDerivAt_id' z).const_mul w)
variable {P u} [Fintype K]
private theorem near_path (h : Far u) (hp : 2 ≤ P) {w : ℂ} {c : ℝ}
    (hc : ∀ k l, ‖shift u k l * w‖ ≤ c) (N : ℕ) :
    Near N ((3 + 2 * c) * P - N * log P) (path u P w 1) (path u P w 0) := by
  let G (z : ℂ) : Matrix (Jet K P) Unit ℂ := Matrix.of fun i _ =>
    Complex.exp ((u i.2 + 1 : ℂ) * (w * z)) *
      ((-(w * z))^(P + i.1.val) / (P + i.1.val).factorial)
  let H (z : ℂ) : Matrix Unit (Jet K P) ℂ := Matrix.of fun _ j =>
    Complex.exp (-(u j.2 : ℂ) * (w * z)) *
      ((-(w * z))^j.1.val / j.1.val.factorial) * w
  nth_rw 1 [show (N : ℝ) = (Fintype.card Unit : ℝ) * N from by simp]
  refine near_of_deriv (G := G) (H := H) (by exact_mod_cast hp) ?_ ?_ ?_ ?_ ?_ N
  · intro i j
    exact Differentiable.diffContOnCl (fun z => (path_deriv P h w i j z).differentiableAt)
  · intro z hz i j
    have hz' : ‖z‖ = P := by simpa using hz
    apply (norm_mul_le_exp (Complex.norm_exp_le_exp_norm _)
      (norm_base u P le_rfl (w * z) i j (h.abs ..))).trans
    rw [← mul_assoc, norm_mul, hz']
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hc i.2 j.2) (Nat.cast_nonneg (α := ℝ) P)]
  · intro i j; dsimp [G]; fun_prop
  · intro i j; dsimp [H]; fun_prop
  · intro i j
    apply Filter.Eventually.of_forall
    intro z
    beta_reduce
    rw [(path_deriv P h w i j z).deriv, Matrix.mul_apply, Fintype.sum_unique]
    simp only [G, H, of_apply, shift]
    push_cast
    rw [sub_eq_add_neg, add_mul (_+1), Complex.exp_add]
    ring
theorem analytic_bounds (h : Far u) (w : ℂ) :
    ∃ C : ℝ, ∀ P : ℕ, 2 ≤ P →
      MatSmall (C * P) (raw u P w) ∧ ∀ N : ℕ,
      Near N (C * P - N * log P) (twist u P w (raw u P w)) (raw u P 0) := by
  classical
  obtain ⟨c, hc⟩ := (Set.finite_range
    (fun x : K × K => ‖shift u x.1 x.2 * w‖)).bddAbove
  have hc' k l : ‖shift u k l * w‖ ≤ |c| :=
    (hc (Set.mem_range_self (k, l))).trans (le_abs_self _)
  refine ⟨8 + 2*|c| + Fintype.card K, fun P hp => ?_⟩
  constructor
  · intro i j
    apply (norm_raw u P le_rfl w i j (h.abs ..)).trans
    apply Real.exp_le_exp.mpr
    have : (2:ℝ) ≤ P := by exact_mod_cast hp
    nlinarith [hc' i.2 j.2, abs_nonneg c, Nat.cast_nonneg (α := ℝ) (Fintype.card K)]
  · intro N
    have hn := near_path h hp hc' N
    rw [path, path, mul_zero, mul_one] at hn
    rw [← twist_zero u P (raw u P 0), twist_raw, twist_raw]
    refine (hn.mul_left (normMat_small P)).mono le_rfl ?_
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith [Real.log_le_self (show 0 ≤ (P:ℝ) * Fintype.card K by positivity)]
end OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Height ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Real (exp log)
open Matrix Arith Emb
open scoped Kronecker
variable {K X Y m n p q ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
def MatHeight (a : ℝ) (A : X → Matrix m n K) : Prop :=
  ∃ f : Emb K → ℝ, Budget f a ∧ ∀ v x i j, v.abv (A x i j) ≤ exp (f v)
def SmallHeight (a : ℝ) (A : Matrix m n K) : Prop :=
  MatHeight a (fun _ : Unit => A)
variable {a b : ℝ}
theorem MatHeight.affineHeight_le {A : X → Matrix m n K} (h : MatHeight a A) :
    affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v z.1 z.2.1 z.2.2)
theorem SmallHeight.affineHeight_le {A : Matrix m n K} (h : SmallHeight a A) :
    affineHeight (fun z : m × n => A z.1 z.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v () z.1 z.2)
theorem matHeight_iff [Finite X] [Finite m] [Finite n] {A : X → Matrix m n K} :
    MatHeight a A ↔ affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a := by
  refine ⟨MatHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v x i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff
    (Set.finite_range (fun z : X × m × n => A z.1 z.2.1 z.2.2)) (x, i, j)
theorem smallHeight_iff [Finite m] [Finite n] {A : Matrix m n K} :
    SmallHeight a A ↔ affineHeight (fun z : m × n => A z.1 z.2) ≤ a := by
  refine ⟨SmallHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v _ i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff (Set.finite_range (fun z : m × n => A z.1 z.2)) (i, j)
namespace MatHeight
variable {A B : X → Matrix m n K}
theorem mono (h : MatHeight a A) (hab : a ≤ b) : MatHeight b A :=
  let ⟨_, hf, h⟩ := h
  ⟨_, hf.mono hab, h⟩
theorem nonneg (h : MatHeight a A) : 0 ≤ a :=
  let ⟨_, hf, _⟩ := h
  hf.cost_nonneg
theorem restrict {B : Y → Matrix p q K} (h : MatHeight a A)
    (h' : ∀ y i j, B y i j ≠ 0 → ∃ x k l, B y i j = A x k l) :
    MatHeight a B := by
  obtain ⟨_, hf, h⟩ := h
  refine ⟨_, hf, fun v y i j => ?_⟩
  by_cases hz : B y i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨x, k, l, he⟩ := h' y i j hz
    rw [he]
    exact h v x k l
theorem precomp (h : MatHeight a A) (f : Y → X) : MatHeight a (fun y => A (f y)) :=
  h.restrict (fun y i j _ => ⟨f y, i, j, rfl⟩)
theorem eval (h : MatHeight a A) (x : X) : SmallHeight a (A x) :=
  h.precomp (fun _ => x)
theorem transpose (h : MatHeight a A) : MatHeight a (fun x => (A x)ᵀ) :=
  h.restrict (fun x i j _ => ⟨x, j, i, rfl⟩)
theorem submatrix (h : MatHeight a A) (f : p → m) (g : q → n) :
    MatHeight a (fun x => (A x).submatrix f g) :=
  h.restrict (fun x i j _ => ⟨x, f i, g j, rfl⟩)
theorem reindex (h : MatHeight a A) (f : m ≃ p) (g : n ≃ q) :
    MatHeight a (fun x => reindex f g (A x)) := h.submatrix _ _
theorem zero : MatHeight 0 (fun _ : X => (0 : Matrix m n K)) :=
  ⟨_, Budget.zero, by simp⟩
theorem one [DecidableEq m] : MatHeight 0 (fun _ : X => (1 : Matrix m m K)) := by
  refine ⟨_, Budget.zero, fun v _ i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem neg (h : MatHeight a A) : MatHeight a (fun x => -A x) := by
  obtain ⟨_, hf, h⟩ := h
  exact ⟨_, hf, fun v x i j => by simpa using h v x i j⟩
theorem mul [Fintype n] {B : X → Matrix n p K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log (Fintype.card n)) (fun x => A x * B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add (hf.add hg), fun v x i j => ?_⟩
  exact v.abv_sum_le (fun k _ => v.abv_mul_le (h v x i k) (h' v x k j))
theorem add (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x + B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_nonneg (by norm_num))).add (hf.add hg),
    fun v x i j => v.abv_add_le ?_ ?_⟩
  · exact (h v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.nonneg v)))
  · exact (h' v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.nonneg v)))
theorem sub (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x - B x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem kronecker {B : X → Matrix p q K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b) (fun x => (A x) ⊗ₖ (B x)) :=
  let ⟨_, hf, h⟩ := h
  let ⟨_, hg, h'⟩ := h'
  ⟨_, hf.add hg, fun v x i j =>
    v.abv_mul_le (h v x i.1 j.1) (h' v x i.2 j.2)⟩
section
variable {X' m' n' : ι → Type*} {s : Finset ι}
  {F : ∀ k, X' k → Matrix (m' k) (n' k) K}
  {b : ι → ℝ}
theorem pool (h : ∀ k ∈ s, MatHeight (b k) (F k)) :
    ∃ f : Emb K → ℝ, Budget f (∑ k ∈ s, b k) ∧
      ∀ v k, k ∈ s → ∀ x i j, v.abv (F k x i j) ≤ exp (f v) := by
  choose! f hf h using h
  refine ⟨_, Budget.sum hf, fun v k hk x i j =>
    (h k hk v x i j).trans (Real.exp_le_exp.mpr ?_)⟩
  exact Finset.single_le_sum (f := fun l => f l v) (fun l hl => (hf l hl).nonneg v) hk
theorem collect [Fintype ι] (h : ∀ k, MatHeight (b k) (F k))
    (h' : ∀ x i j, A x i j ≠ 0 → ∃ k y l r, A x i j = F k y l r) :
    MatHeight (∑ k, b k) A := by
  obtain ⟨_, hf, h⟩ := pool (s := Finset.univ) (fun k _ => h k)
  refine ⟨_, hf, fun v x i j => ?_⟩
  by_cases hz : A x i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  obtain ⟨k, y, l, r, he⟩ := h' x i j hz
  rw [he]
  exact h v k (Finset.mem_univ _) y l r
theorem finset_sum {F : ι → X → Matrix m n K}
    (h : ∀ k ∈ s, MatHeight (b k) (F k)) :
    MatHeight ((∑ k ∈ s, b k) + log s.card) (fun x => ∑ k ∈ s, F k x) := by
  obtain ⟨_, hf, h⟩ := pool h
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add hf, fun v x i j => ?_⟩
  simp only [Matrix.sum_apply]
  exact v.abv_sum_le (fun k hk => h v k hk x i j)
variable [Fintype ι]
theorem blockDiagonal [DecidableEq ι] {F : ι → X → Matrix m n K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => blockDiagonal (fun k => F k x)) := by
  apply collect h
  simp only [blockDiagonal_apply]
  intro x i j
  split_ifs
  · exact fun _ => ⟨i.2, x, i.1, j.1, rfl⟩
  · simp
theorem blockDiagonal' [DecidableEq ι] {F : ∀ k, X → Matrix (m' k) (n' k) K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => blockDiagonal' (fun k => F k x)) := by
  apply collect h
  rintro x ⟨k, i⟩ ⟨l, j⟩
  by_cases he : k = l
  · subst l
    rw [blockDiagonal'_apply_eq]
    exact fun _ => ⟨k, x, i, j, rfl⟩
  · rw [blockDiagonal'_apply_ne _ _ _ he]
    simp
theorem piKronecker {F : ∀ k, X → Matrix (m' k) (n' k) K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => piKronecker (fun k => F k x)) := by
  choose f hf h using h
  exact ⟨_, Budget.sum (fun k _ => hf k), fun v x i j =>
    v.abv_prod_le (fun k _ => h k v x (i k) (j k))⟩
end
theorem list_prod [Fintype m] [DecidableEq m] {l : List ι}
    {F : ι → X → Matrix m m K} (h : ∀ i ∈ l, MatHeight a (F i)) :
    MatHeight (l.length * (a + log (Fintype.card m)))
      (fun x => (l.map (fun i => F i x)).prod) := by
  induction l with
  | nil => simp [MatHeight.one]
  | cons i l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
end MatHeight
namespace SmallHeight
variable {A B : Matrix m n K}
theorem const (h : SmallHeight a A) : MatHeight a (fun _ : X => A) :=
  MatHeight.precomp h (fun _ => ())
theorem mono (h : SmallHeight a A) (hab : a ≤ b) : SmallHeight b A :=
  MatHeight.mono h hab
theorem nonneg (h : SmallHeight a A) : 0 ≤ a := MatHeight.nonneg h
theorem restrict {B : Matrix p q K} (h : SmallHeight a A)
    (h' : ∀ i j, B i j ≠ 0 → ∃ k l, B i j = A k l) : SmallHeight a B :=
  MatHeight.restrict h (fun _ i j hz => ⟨(), h' i j hz⟩)
theorem transpose (h : SmallHeight a A) : SmallHeight a Aᵀ :=
  MatHeight.transpose h
theorem submatrix (h : SmallHeight a A) (f : p → m) (g : q → n) :
    SmallHeight a (A.submatrix f g) := MatHeight.submatrix h f g
theorem reindex (h : SmallHeight a A) (f : m ≃ p) (g : n ≃ q) :
    SmallHeight a (reindex f g A) := h.submatrix _ _
theorem zero : SmallHeight 0 (0 : Matrix m n K) := MatHeight.zero
theorem one [DecidableEq m] : SmallHeight 0 (1 : Matrix m m K) := MatHeight.one
theorem neg (h : SmallHeight a A) : SmallHeight a (-A) := MatHeight.neg h
theorem mul [Fintype n] {B : Matrix n p K}
    (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log (Fintype.card n)) (A * B) :=
  MatHeight.mul h h'
theorem add (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log 2) (A + B) := MatHeight.add h h'
theorem sub (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log 2) (A - B) := MatHeight.sub h h'
theorem kronecker {B : Matrix p q K} (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b) (A ⊗ₖ B) := MatHeight.kronecker h h'
theorem finset_sum {s : Finset ι} {F : ι → Matrix m n K} {b : ι → ℝ}
    (h : ∀ k ∈ s, SmallHeight (b k) (F k)) :
    SmallHeight ((∑ k ∈ s, b k) + log s.card) (∑ k ∈ s, F k) :=
  MatHeight.finset_sum h
theorem list_prod [Fintype m] [DecidableEq m] {l : List ι}
    {F : ι → Matrix m m K} (h : ∀ i ∈ l, SmallHeight a (F i)) :
    SmallHeight (l.length * (a + log (Fintype.card m))) (l.map F).prod :=
  MatHeight.list_prod h
variable [Fintype ι] {b : ι → ℝ} {m' n' : ι → Type*}
theorem blockDiagonal [DecidableEq ι] {F : ι → Matrix m n K}
    (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (blockDiagonal F) :=
  MatHeight.blockDiagonal h
variable {F : ∀ k, Matrix (m' k) (n' k) K}
theorem blockDiagonal' [DecidableEq ι] (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (blockDiagonal' F) :=
  MatHeight.blockDiagonal' h
theorem piKronecker (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (piKronecker F) :=
  MatHeight.piKronecker h
end SmallHeight
variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
  {M : ℕ → Type} [∀ i, Fintype (M i)] [DecidableEq (M 0)] {c : ℕ → ℝ} {k : ℕ}
theorem MatHeight.msteps {A : ∀ i, X → Matrix (M (i + 1)) (M i) L}
    (h : ∀ i < k, MatHeight (c i) (A i)) :
    MatHeight (∑ i ∈ Finset.range k, (c i + log (Fintype.card (M i))))
      (fun x => msteps (fun i => A i x) k) := by
  induction k with
  | zero => simp [msteps_zero, MatHeight.one]
  | succ k ih =>
    simp only [msteps_succ, Finset.sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (c k), add_assoc]
theorem SmallHeight.msteps {A : ∀ i, Matrix (M (i + 1)) (M i) L}
    (h : ∀ i < k, SmallHeight (c i) (A i)) :
    SmallHeight (∑ i ∈ Finset.range k, (c i + log (Fintype.card (M i)))) (msteps A k) :=
  MatHeight.msteps h
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.KernelHeight ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Arith Emb
open Real (exp log)
variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
theorem Arith.Emb.Budget.exists_factorial (D : ℕ) :
    ∃ f : Emb F → ℝ, Budget f (D * log D) ∧
      ∀ v : Emb F, ∀ k ≤ D, v.abv (k.factorial : F)⁻¹ ≤ exp (f v) := by
  have ha : 0 ≤ D * log D := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  have hb (v : Emb F) (n : ℕ) (hn : n ≤ D.factorial) :
      v.abv n ≤ exp (v.arch (D * log D)) := by
    rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hn.trans (Nat.factorial_le_pow D))
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D) (Real.le_exp_log _) _)
  refine ⟨_, (Budget.arch ha).sub_log (fun v => hb v D.factorial le_rfl), ?_⟩
  intro v k hk
  obtain ⟨n,hn⟩ := Nat.factorial_dvd_factorial hk
  have hle : n ≤ D.factorial := Nat.le_of_dvd D.factorial_pos (by rw [hn]; simp)
  have hd : (D.factorial : F) ≠ 0 := by exact_mod_cast D.factorial_ne_zero
  rw [show (k.factorial : F)⁻¹ = n / (D.factorial : F) by
    field_simp [Nat.factorial_ne_zero]
    rw [hn,Nat.cast_mul]]
  exact v.abv_div_le (hb v n hle) _
namespace Exponential.Instructions.Kernel
open MatrixApprox
variable {K W : Type*} [Finite K] [Finite W]
theorem height_bound (u : K → ℕ) (w : W → F) :
    ∃ C : ℝ, ∀ P : ℕ, 2 ≤ P →
      MatHeight (C * P + 3 * P * log P) (fun x => raw u P (w x)) := by
  let z (x : K × K) := (shift u x.1 x.2 : F)⁻¹
  let y (x : W × K × K) := -(shift u x.2.1 x.2.2 : F) * w x.1
  refine ⟨11 + 3 * (affineHeight z + affineHeight y + log 3), fun P hP => ?_⟩
  let D := 3 * P
  obtain ⟨f, hf, hfac⟩ := Budget.exists_factorial (F := F) D
  have hb := (Budget.logsAff (Set.finite_range z)).const_mul (Nat.cast_nonneg D)
  have ht := (Budget.logsAff (Set.finite_range y)).const_mul (Nat.cast_nonneg D)
  have hd := Budget.arch (K := F) (Nat.cast_nonneg D)
  have hg := (hd.add hb).add (hd.add (ht.add hf))
  refine ⟨_, ((Budget.arch (Nat.cast_nonneg P)).add
    ((Budget.arch (by positivity : 0 ≤ 4*(P : ℝ))).add hg)).mono ?_, ?_⟩
  · have : 0 < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    rw [show (D : ℝ) = 3*P from by simp [D], Real.log_mul (by norm_num) this.ne']
    exact le_of_eq (by ring)
  have he (r : ℝ) : r ≤ exp r := by linarith [Real.add_one_le_exp r]
  intro v x i j
  simp only [raw, base, entry, trunc, Matrix.of_apply]
  apply v.abv_sum_le_of_card
  · rw [Finset.card_univ,Fintype.card_fin]
    exact he _
  intro t _
  apply v.abv_mul_le
  · apply v.abv_intCast_le
    rw [← Complex.norm_intCast]
    exact pascalInv_small P i.1 t
  have hle : P + t.val + j.1.val + 1 ≤ D := by unfold D; omega
  apply v.abv_mul_le
  · apply v.abv_mul_le
    · rw [← Int.cast_natCast]
      apply v.abv_intCast_le
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      exact (choose_le_exp ..).trans (Real.exp_le_exp.mpr (by exact_mod_cast (Nat.le_of_succ_le hle)))
    · exact (v.abv_pow_le (v.abv_le_exp_logsAff (Set.finite_range z) (i.2,j.2)) _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
          (v.logsAff_nonneg (Set.finite_range z))))
  · apply v.abv_sum_le_of_card
    · rw [Finset.card_range]
      exact (Nat.cast_le.mpr hle).trans (he _)
    intro k hk
    have hk' := (Finset.mem_range.mp hk).le.trans hle
    rw [div_eq_mul_inv]
    exact v.abv_mul_le
      ((v.abv_pow_le (v.abv_le_exp_logsAff (Set.finite_range y) (x,i.2,j.2)) _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk')
          (v.logsAff_nonneg (Set.finite_range y)))))
      (hfac v k hk')
end Exponential.Instructions.Kernel
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Scales ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe MatrixApprox
open Real (exp log)
def delta (B : Board) : ℝ := ((B.b : ℝ)^500)⁻¹
def cap (B : Board) : ℝ := (B.s : ℝ)^2
def rate (B : Board) : ℝ := (B.s : ℝ)^3000000
def bandwidth (B : Board) : ℝ := (B.b : ℝ)^3000
def fee (D : ℝ) : ℝ := D ^ (0.0001 : ℝ)
def prec (D : ℝ) : ℝ := D ^ (0.99 : ℝ)
def share (B : Board) (D : ℝ) : ℝ := prec D / (2 * cap B)
def tiny (B : Board) (D : ℝ) : ℝ := D / (B.b : ℝ)^600
def anchor (B : Board) (k : B.Slot) : ℕ := k.val * B.stride
structure Large (B : Board) : Prop extends B.Valid where
  s_large : (10000 : ℝ) ≤ B.s
structure Ready (B : Board) (β : qbar) (w : ℕ) (D : ℝ) (P : ℕ) : Prop extends Large B where
  D_one : 1 ≤ D
  P_two : 2 ≤ P
  prec_P : 2 * prec D ≤ P
  prec_lower : 2 * D ^ (0.9 : ℝ) ≤ prec D
  fee_lower : D ^ (0.00001 : ℝ) + log P + log B.L + 5 ≤ fee D
  fee_share : fee D ≤ delta B * share B D
  fee_tiny : fee D ≤ tiny B D
  flat_bound (k) (n : ℕ) : n ≤ B.ib →
    ‖(β : ℂ)‖ * ((anchor B k + n : ℕ) : ℝ) * w ≤ tiny B D
  kernel_height : MatHeight (10 * D)
    (fun a : Fin (w+1) => Kernel.raw (anchor B) P (β * a.val))
  kernel_approx {a : ℕ} : a ≤ w →
    let z := (β : ℂ) * a
    let κ := Kernel.raw (anchor B) P z
    MatSmall D κ ∧
    Near (10 * rate B * P) (-(4 * rate B * D))
      (Kernel.twist (anchor B) P z κ) (Kernel.raw (anchor B) P 0)
variable {B : Board}
theorem bs_one : (1 : ℝ) ≤ B.s := by exact_mod_cast (NeZero.one_le : 1 ≤ B.s)
theorem bb_one : (1 : ℝ) ≤ B.b := by exact_mod_cast (NeZero.one_le : 1 ≤ B.b)
theorem bs_pos : 0 < (B.s : ℝ) := one_pos.trans_le bs_one
theorem bb_pos : 0 < (B.b : ℝ) := one_pos.trans_le bb_one
theorem rate_one : 1 ≤ rate B := one_le_pow₀ bs_one
theorem rate_pos : 0 < rate B := lt_of_lt_of_le one_pos rate_one
theorem cap_one : 1 ≤ cap B := one_le_pow₀ bs_one
theorem cap_pos : 0 < cap B := lt_of_lt_of_le one_pos cap_one
theorem delta_pos : 0 < delta B := inv_pos.mpr (pow_pos bb_pos _)
theorem bandwidth_pos : 0 < bandwidth B := pow_pos bb_pos _
theorem delta_le : delta B ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ bb_one)
namespace Large
variable (h : Large B)
include h
theorem L_b : (B.L : ℝ) ≤ B.b := by
  exact_mod_cast h.L_eq.le.trans h.b_low
theorem rate_sq : rate B ^ 2 ≤ B.L := by
  rw [rate, ← pow_mul, h.L_eq, Nat.cast_pow]
  exact pow_le_pow_right₀ bs_one (by decide)
theorem rate_b : rate B ≤ B.b :=
  (le_self_pow₀ rate_one (by decide : 2 ≠ 0)).trans (h.rate_sq.trans h.L_b)
theorem s_b : (B.s : ℝ) ≤ B.b :=
  (le_self_pow₀ bs_one (by decide : 3000000 ≠ 0)).trans h.rate_b
theorem b_large : (10000 : ℝ) ≤ B.b := h.s_large.trans h.s_b
theorem far : Kernel.Far (anchor B) := by
  have he : exp 20 ≤ (3 : ℝ)^20 := by
    rw [← mul_one (20 : ℝ), ← Nat.cast_ofNat, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hb : exp 20 + 1 ≤ B.stride :=
    (add_le_add_left he 1).trans (by
      exact_mod_cast (show 3^20 + 1 ≤ 10^1000 by calc 3^20 + 1 ≤ 10^20 := by norm_num
        _ ≤ 10^1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans h.stride_low)
  have step (k l : B.Slot) (hk : k < l) :
      (anchor B k : ℝ) + B.stride ≤ anchor B l := by
    unfold anchor
    exact_mod_cast (Nat.succ_mul k.val B.stride).symm.le.trans
      (Nat.mul_le_mul_right B.stride (Fin.mk_lt_mk.mp hk))
  intro k l hkl
  unfold Kernel.shift
  push_cast
  rcases lt_or_gt_of_ne hkl with hk | hk
  · exact le_trans (by linarith [step _ _ hk]) (neg_le_abs _)
  · exact le_trans (by linarith [step _ _ hk]) (le_abs_self _)
end Large
open Filter
private def jetOrder (D : ℝ) : ℕ := ⌈D / log D⌉₊
private theorem log_small {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∀ᶠ D : ℝ in atTop, c * log D ≤ D ^ r := by
  filter_upwards [eventually_ge_atTop 0,
    ((isLittleO_log_rpow_atTop hr).const_mul_left c).eventuallyLE] with D hD h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hD r), Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h
private theorem pow_small {r s : ℝ} (h : r < s) (c : ℝ) :
    ∀ᶠ D : ℝ in atTop, c * D ^ r ≤ D ^ s := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop c)]
      with D hD h
  rw [Real.rpow_sub hD] at h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hD r)).mp h
private theorem jetOrder_bound (c : ℝ) :
    ∀ᶠ D : ℝ in atTop,
      let P := jetOrder D
      2 ≤ P ∧ 2 * prec D ≤ P ∧ (P : ℝ) ≤ D ∧ c * P ≤ D ∧
        D ≤ 2 * P * log P ∧ P * log P ≤ 2 * D := by
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*c)),
    log_small (show (0:ℝ) < 1 - 0.99 by norm_num) 2]
    with D hD hL hc hlog
  have dp : 0 < D := one_pos.trans_le hD
  have lp : 0 < log D := by linarith
  let P := jetOrder D
  have h1 : 1 ≤ prec D := Real.one_le_rpow hD (by norm_num)
  have h2 : D ≤ P * log D := (div_le_iff₀ lp).mp (Nat.le_ceil _)
  have hp : 2 * prec D ≤ P := by
    rw [Real.rpow_sub dp, Real.rpow_one, ← prec, le_div_iff₀ (by linarith)] at hlog
    exact le_of_mul_le_mul_right (by linarith) lp
  have hP : (2:ℝ) ≤ P := by linarith
  have pp : 0 < (P:ℝ) := by linarith
  have hu : P * log D ≤ 2 * D := by
    have : (P:ℝ) - 1 ≤ D / log D :=
      sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg dp.le lp.le)).le
    rw [le_div_iff₀ lp] at this
    linarith [Real.log_le_self dp.le]
  have hPD : (P:ℝ) ≤ D := by linarith [mul_le_mul_of_nonneg_left hL pp.le]
  refine ⟨by exact_mod_cast hP, hp, hPD, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hc pp.le]
  · have hh : prec D ≤ P := by linarith
    have hl := Real.log_le_log (by linarith) hh
    rw [prec, Real.log_rpow dp] at hl
    have : log D ≤ 2 * log P := by linarith
    linarith [mul_le_mul_of_nonneg_left this pp.le]
  · exact (mul_le_mul_of_nonneg_left (Real.log_le_log pp hPD) pp.le).trans hu
private theorem approx_ev (h : Large B) (z : ℂ) :
    ∀ᶠ D : ℝ in atTop,
      let P := jetOrder D
      let κ := Kernel.raw (anchor B) P z
      MatSmall D κ ∧
      Near (10 * rate B * P) (-(4 * rate B * D))
        (Kernel.twist (anchor B) P z κ) (Kernel.raw (anchor B) P 0) := by
  obtain ⟨c, hc⟩ := Kernel.analytic_bounds h.far z
  filter_upwards [eventually_ge_atTop 0, jetOrder_bound c] with D hD hP
  obtain ⟨hp, _, _, hcp, hl, -⟩ := hP
  let N : ℕ := 10 * B.s^3000000 * jetOrder D
  have he : (N : ℝ) = 10 * rate B * jetOrder D := by simp [N, rate]
  refine ⟨(hc _ hp).1.mono hcp, ((hc _ hp).2 N).mono he.le ?_⟩
  rw [he]
  linarith [mul_le_mul_of_nonneg_right (rate_one (B := B)) hD,
    mul_le_mul_of_nonneg_left hl (rate_pos (B := B)).le]
private theorem fee_ev (B : Board) :
    ∀ᶠ D : ℝ in atTop,
      D ^ (0.00001 : ℝ) + log D + log B.L + 5 ≤ fee D ∧
      fee D ≤ delta B * share B D ∧
      fee D ≤ tiny B D := by
  filter_upwards [
    pow_small (show (0.00001 : ℝ) < 0.0001 by norm_num) 3,
    log_small (show 0 < (0.0001 : ℝ) by norm_num) 3,
    (tendsto_rpow_atTop (show 0 < (0.0001 : ℝ) by norm_num)).eventually
      (eventually_ge_atTop (3 * (log B.L + 5))),
    pow_small (show (0.0001 : ℝ) < 0.99 by norm_num) (2 * cap B / delta B),
    pow_small (show (0.0001 : ℝ) < 1 by norm_num) ((B.b : ℝ)^600)]
    with D h1 h2 h3 h4 h5
  unfold fee share prec tiny
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num) cap_pos)]
    rw [div_mul_eq_mul_div, div_le_iff₀ delta_pos] at h4
    linarith
  · rw [le_div_iff₀ (pow_pos bb_pos _), mul_comm]
    rwa [Real.rpow_one] at h5
theorem Large.ready (h : Large B) (β : qbar) (w : ℕ) :
    ∀ᶠ D in atTop, ∃ P, Ready B β w D P := by
  obtain ⟨c, hc⟩ := Kernel.height_bound (anchor B) (fun a : Fin (w+1) => β * a.val)
  have hf : ∀ᶠ D in atTop, ∀ k n, n ≤ B.ib →
      ‖(β : ℂ)‖ * ((anchor B k + n : ℕ) : ℝ) * w ≤ tiny B D :=
    eventually_all.mpr fun k =>
      (eventually_all_finite (Set.finite_Iic B.ib)).mpr fun n _ =>
        (tendsto_id.atTop_div_const (pow_pos bb_pos 600)).eventually (eventually_ge_atTop _)
  have ha := eventually_all.mpr fun a : Fin (w+1) => approx_ev h ((β : ℂ) * a.val)
  filter_upwards [eventually_ge_atTop 1, jetOrder_bound c,
    pow_small (show (0.9 : ℝ) < 0.99 by norm_num) 2, fee_ev B, hf, ha]
    with D hD hj he hfee hflat happ
  obtain ⟨hp, hP, hPD, hcp, _, hu⟩ := hj
  refine ⟨jetOrder D, h, hD, hp, hP, he, ?_, hfee.2.1, hfee.2.2, hflat,
    (hc _ hp).mono ?_, fun {a} ha => happ ⟨a, Nat.lt_succ_of_le ha⟩⟩
  · have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hPD
    linarith only [hl, hfee.1]
  · linarith
namespace Large
variable (h : Large B)
include h
theorem log_slot : logCard B.Slot ≤ B.b := by
  rw [logCard, Nat.card_fin]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans h.L_b
theorem delta_col : delta B * B.c = 1 := by
  rw [delta, h.c_eq, Nat.cast_pow, inv_mul_cancel₀ (pow_pos bb_pos _).ne']
theorem port_col :
    logCard B.Slot + (B.b : ℝ)^2000 ≤ delta B * bandwidth B := by
  have h₁ := h.log_slot.trans (le_self_pow₀ bb_one (by decide : 2000 ≠ 0))
  calc
    _ ≤ (B.b : ℝ) ^ 2000 * B.b := by nlinarith [h.b_large, pow_pos (bb_pos (B := B)) 2000]
    _ ≤ (B.b : ℝ) ^ 2500 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ bb_one (by decide)
    _ = _ := by
      rw [delta, bandwidth, eq_inv_mul_iff_mul_eq₀ (pow_pos bb_pos _).ne', ← pow_add]
theorem rank_col : rate B / (B.b : ℝ)^600 ≤ delta B := by
  rw [delta, ← one_div, div_le_div_iff₀ (pow_pos bb_pos _) (pow_pos bb_pos _), one_mul]
  calc
    _ ≤ (B.b : ℝ) * B.b^500 :=
      mul_le_mul_of_nonneg_right h.rate_b (pow_pos bb_pos _).le
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ bb_one (by decide)
theorem Nlower : 2 * (B.b : ℝ)^10599 ≤ B.N := by
  have hN := h.N_low
  rw [h.c_eq, h.r_eq] at hN
  push_cast at hN
  rwa [mul_assoc 2, ← pow_add, mul_assoc 2, ← pow_add] at hN
theorem port_last :
    cap B * bandwidth B ≤ √B.N / (B.s : ℝ)^30 := by
  rw [le_div_iff₀ (pow_pos bs_pos _)]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ ((B.b : ℝ)^2 * B.b^3000 * B.b^30)^2 := by
      unfold cap bandwidth
      gcongr <;> exact_mod_cast h.s_b
    _ ≤ (B.b : ℝ)^10599 := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ bb_one (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h.Nlower
theorem memory_last :
    logCard B.Slot + B.r * (B.b : ℝ)^200 ≤ B.N / (B.s : ℝ)^30 := by
  rw [h.r_eq, le_div_iff₀ (pow_pos bs_pos _)]
  push_cast
  rw [mul_assoc 2, ← pow_add]
  calc
    _ ≤ (B.b : ℝ)^10201 * B.b^30 := by
      gcongr
      · have hb := h.log_slot.trans (le_self_pow₀ bb_one (by decide : 10200 ≠ 0))
        rw [show 10000 + 200 = 10200 by rfl]
        linarith [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ B.b by linarith [h.b_large])
          (pow_pos (bb_pos (B := B)) 10200).le]
      · exact_mod_cast h.s_b
    _ ≤ (B.b : ℝ)^10599 := by rw [← pow_add]; exact pow_le_pow_right₀ bb_one (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h.Nlower
theorem margin : cap B + 20 + (B.s : ℝ)^2000000 ≤ rate B := by
  have h₁ := le_self_pow₀ (bs_one (B := B)) (by decide : 2000000 ≠ 0)
  have h₂ : cap B ≤ (B.s : ℝ)^2000000 := pow_le_pow_right₀ bs_one (by decide)
  have h₃ := mul_le_mul_of_nonneg_left h.s_large (pow_pos (bs_pos (B := B)) 2000000).le
  apply le_trans _ (show (B.s : ℝ)^2000001 ≤ rate B from pow_le_pow_right₀ bs_one (by decide))
  linarith [h.s_large]
theorem cap_extra : cap B + 20 ≤ (B.s : ℝ)^200 := by
  have h₁ := mul_le_mul_of_nonneg_left h.s_large (cap_pos (B := B)).le
  apply le_trans _ (show (B.s : ℝ)^3 ≤ (B.s : ℝ)^200 from pow_le_pow_right₀ bs_one (by decide))
  rw [pow_succ, ← cap]
  linarith [cap_one (B := B)]
end Large
namespace Ready
variable {β : qbar} {w P : ℕ} {D : ℝ} (h : Ready B β w D P)
include h
theorem Dpos : 0 < D := one_pos.trans_le h.D_one
theorem rate_mul : D ≤ rate B * D := le_mul_of_one_le_left h.Dpos.le rate_one
theorem tiny_pos : 0 < tiny B D := div_pos h.Dpos (pow_pos bb_pos _)
theorem tiny_D : tiny B D ≤ D := div_le_self h.Dpos.le (one_le_pow₀ bb_one)
theorem fee_D : fee D ≤ D := h.fee_tiny.trans h.tiny_D
theorem fee_one : 1 ≤ fee D := Real.one_le_rpow h.D_one (by norm_num)
theorem prec_one : 1 ≤ prec D := Real.one_le_rpow h.D_one (by norm_num)
theorem prec_D : prec D ≤ D := by
  nth_rw 2 [← Real.rpow_one D]
  exact Real.rpow_le_rpow_of_exponent_le h.D_one (by norm_num)
theorem share_pos : 0 < share B D :=
  div_pos (one_pos.trans_le h.prec_one) (mul_pos (by norm_num) cap_pos)
theorem share_ge : fee D ≤ share B D :=
  h.fee_share.trans (mul_le_of_le_one_left h.share_pos.le delta_le)
theorem room :
    (B.b + 1000) * tiny B D ≤ delta B * D := by
  calc
    _ ≤ (B.b : ℝ)^100 * tiny B D := by
      refine mul_le_mul_of_nonneg_right ?_ h.tiny_pos.le
      exact le_trans (by nlinarith [h.b_large])
        (pow_le_pow_right₀ bb_one (by decide : 2 ≤ 100))
    _ = _ := by
      rw [tiny, delta, show 600 = 100 + 500 by rfl, pow_add,
          mul_comm (_ ^ 100) (_ ^ 500), ← div_div, mul_div_cancel₀ _ (pow_pos bb_pos _).ne',
          inv_mul_eq_div]
theorem room' : 1000 * tiny B D ≤ delta B * D :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bb_pos.le) h.tiny_pos.le).trans h.room
theorem tiny_D' : 1000 * tiny B D ≤ D :=
  h.room'.trans (mul_le_of_le_one_left h.Dpos.le delta_le)
end Ready
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Ported ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid.Ported
open scoped Classical
variable {X Y I M Z K R : Type} {slot : M → K} {read : K → I → R} {b b' : ℝ}
  {f g : X → Matrix (I × M × Z) (I × M × Z) ℂ}
theorem mono (h : Ported slot read b g) (hb : b ≤ b') :
    Ported slot read b' g := by
  obtain ⟨P, inst, ne, hb', rest⟩ := h
  exact ⟨P, inst, ne, hb'.trans hb, rest⟩
theorem precomp (h : Ported slot read b g) (a : Y → X) :
    Ported slot read b (fun y => g (a y)) := by
  obtain ⟨P, inst, ne, hb, U, V, h⟩ := h
  exact ⟨P, inst, ne, hb, fun p y => U p (a y), V, fun y => h (a y)⟩
theorem relax [Nonempty I] {K' R' : Type} {slot' : M → K'} {read' : K' → I → R'}
    (h : Ported slot read b g)
    (hs : ∀ m' m, slot m' = slot m → slot' m' = slot' m)
    (hr : ∀ m i' i, read' (slot' m) i' = read' (slot' m) i →
      read (slot m) i' = read (slot m) i) :
    Ported slot' read' b g := by
  obtain ⟨P, inst, ne, hb, U, V, h⟩ := h
  refine ⟨P, inst, ne, hb, fun p x r => Matrix.of fun m' m =>
    if slot m' = slot m then
      U p x (read (slot m) (Function.invFun (read' (slot' m)) r)) m' m
    else 0, V, ?_⟩
  intro x i' m' z' i m z
  rw [h]
  by_cases h₁ : i' = i
  · by_cases h₂ : slot m' = slot m
    · simp only [h₁, h₂, hs m' m h₂, and_self, ↓reduceIte, Matrix.of_apply]
      rw [hr m _ i (Function.invFun_eq ⟨i, rfl⟩)]
    · simp [h₂]
  · simp [h₁]
theorem one [DecidableEq I] [DecidableEq M] [DecidableEq Z] :
    Ported slot read 0
      (fun _ : X => (1 : Matrix (I × M × Z) (I × M × Z) ℂ)) := by
  refine ⟨Unit, inferInstance, inferInstance, logCard_unit.le,
    fun _ _ _ => 1, fun _ => 1, ?_⟩
  intros
  simp [Matrix.one_apply]
  grind
section mul
variable [Fintype I] [Fintype M] [Fintype Z]
theorem mul (hf : Ported slot read b f) (hg : Ported slot read b' g) :
    Ported slot read (b + b') (fun x => f x * g x) := by
  obtain ⟨P, instP, neP, hP, A, C, hf⟩ := hf
  obtain ⟨Q, instQ, neQ, hQ, B, D, hg⟩ := hg
  refine ⟨P × Q, inferInstance, inferInstance,
    (logCard_prod P Q).le.trans (add_le_add hP hQ),
    fun p x r => Matrix.of fun m' m =>
      ∑ n, if slot n = slot m then A p.1 x r m' n * B p.2 x r n m else 0,
    fun p => C p.1 * D p.2, ?_⟩
  intro x i' m' z' i m z
  beta_reduce
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i]
  swap
  · intro j hj
    rw [Fintype.sum_prod_type]
    simp [hg, hj]
  rw [Fintype.sum_prod_type]
  split_ifs with h
  swap
  · apply Finset.sum_eq_zero
    intro n _
    apply Finset.sum_eq_zero
    intro t _
    rw [hf, hg]
    split_ifs <;> grind
  rcases h with ⟨rfl, hm⟩
  simp only [Matrix.of_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Matrix.mul_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hf, hg, Fintype.sum_prod_type]
  by_cases hn : slot n = slot m
  · simp only [hm, hn, and_self, ↓reduceIte]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  · simp [hn]
theorem list_prod [DecidableEq I] [DecidableEq M] [DecidableEq Z]
    {ι : Type*} {g : ι → X → Matrix (I × M × Z) (I × M × Z) ℂ}
    {b : ι → ℝ} {l : List ι}
    (hg : ∀ i ∈ l, Ported slot read (b i) (g i)) :
    Ported slot read (l.map b).sum
      (fun x => (l.map (fun i => g i x)).prod) := by
  induction l with
  | nil => simpa using (one (slot := slot) (read := read) (X := X) (Z := Z))
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul (hg i (by simp)) (ih fun j hj => hg j (by simp [hj]))
end mul
theorem mux {J : Type} [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq J]
    {g : K → X → Matrix (I × M × Z) (I × M × Z) ℂ}
    {g' : X → Matrix (I × (K × M) × J × Z) (I × (K × M) × J × Z) ℂ}
    (hg : ∀ k, Ported (fun _ => ()) (fun _ => read k) b (g k))
    (h : ∀ x i' k' m' j' z' i k m j z,
      g' x (i', (k', m'), j', z') (i, (k, m), j, z) =
        if k' = k ∧ j' = j then g k x (i', m', z') (i, m, z) else 0) :
    Ported Prod.fst read (logCard K + b) g' := by
  choose P inst ne hb U V hu using hg
  have : Nonempty (Sigma P) := by
    let k : K := Classical.arbitrary _
    exact ⟨⟨k, Classical.choice (ne k)⟩⟩
  refine ⟨Sigma P, inferInstance, inferInstance, ?_,
    fun p x r => Matrix.of fun m' m =>
      if p.1 = m.1 then U p.1 p.2 x r m'.2 m.2 else 0,
    fun p => Matrix.of fun z' z =>
      if z'.1 = z.1 then V p.1 p.2 z'.2 z.2 else 0, ?_⟩
  · rw [logCard_le_iff_le_exp, Nat.card_sigma, Nat.cast_sum, Real.exp_add, exp_logCard,
        @Nat.card_eq_fintype_card K, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k _ => logCard_le_iff_le_exp.mp (hb k)
  · rintro x i' ⟨k', m'⟩ ⟨j', z'⟩ i ⟨k, m⟩ ⟨j, z⟩
    rw [h, hu, Fintype.sum_sigma, Fintype.sum_eq_single k]
    · by_cases hk : k' = k
      · by_cases hj : j' = j
        · simp [hk, hj]
        · simp [hj]
      · simp [hk]
    · intro a ha
      simp [ha]
theorem shift {read : I → R} [Fintype K] [Nonempty K] [DecidableEq I] [DecidableEq M]
    {g : X → Matrix (I × (K × M) × Z) (I × (K × M) × Z) ℂ}
    (v : Matrix (K × Z) (K × Z) ℂ)
    (h : ∀ x i' k' m' z' i k m z,
      g x (i', (k', m'), z') (i, (k, m), z) =
        if i' = i ∧ m' = m then v (k', z') (k, z) else 0) :
    Ported (fun _ => ()) (fun _ => read) (2 * logCard K) g := by
  refine ⟨K × K, inferInstance, inferInstance, by rw [logCard_prod, two_mul],
    fun p _ _ => Matrix.of fun m' m =>
      if p = (m'.1, m.1) ∧ m'.2 = m.2 then 1 else 0,
    fun p => Matrix.of fun z' z => v (p.1, z') (p.2, z), ?_⟩
  rintro x i' ⟨k', m'⟩ z' i ⟨k, m⟩ z
  rw [h, Fintype.sum_eq_single (k', k)]
  · by_cases hm : m' = m <;> simp [hm]
  · intro p hp
    simp [hp]
end OAI.NumberTheory.Transcendence.Exponential.Braid.Ported
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Gates ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe MatrixApprox
open Real (exp log)
open Braid
structure Model (B : Board) where
  β : qbar
  w : ℕ
  D : ℝ
  P : ℕ
  h : Ready B β w D P
  C : Columns B
  valid : C.Valid β w D
  pad : B.Pad
  κ : (ZMod B.n)ˣ
  basis : C.Basis
  uniform : B.Reference pad
  basis_small : basis.Small (tiny B D)
  col_ref : ∀ i k c x, Near C.rankBudget (-prec D)
    (C.express β basis i k ((C.raw i k c x).map (fun a => (a : ℂ))))
    (C.ideal pad κ i k c x)
namespace Model
variable {B : Board} (M : Model B)
abbrev J := Kernel.Jet B.Slot M.P
abbrev State := M.C.S × M.J
abbrev Mark := M.C.Labels × M.J
instance nz_P : NeZero M.P := ⟨ne_of_gt (lt_of_lt_of_le (by decide) M.h.P_two)⟩
abbrev Aux := B.Slot × M.C.Aux
abbrev Spine := Fin M.P × M.C.Spine
abbrev PortMark := B.Sig × M.Aux × M.Spine
set_option synthInstance.maxSize 512 in
instance _inst_dec_mark : DecidableEq M.Mark := inferInstance
set_option synthInstance.maxSize 512 in
instance _inst_fin_mark : Fintype M.Mark := inferInstance
set_option synthInstance.maxSize 512 in
instance _inst_dec_pmark : DecidableEq M.PortMark := inferInstance
set_option synthInstance.maxSize 512 in
instance _inst_fin_pmark : Fintype M.PortMark := inferInstance
set_option synthInstance.maxSize 512 in
instance _inst_dec_state : DecidableEq M.State := inferInstance
set_option synthInstance.maxSize 512 in
instance _inst_fin_state : Fintype M.State := inferInstance
def shuffle : M.Mark ≃ M.PortMark where
  toFun
    | ((s,a,z),j,k) => (s,(k,a),j,z)
  invFun
    | (s,(k,a),j,z) => ((s,a,z),j,k)
  left_inv _ := rfl
  right_inv _ := rfl
def relabel (A : Matrix M.Mark M.Mark ℂ) : Matrix M.PortMark M.PortMark ℂ :=
  Matrix.reindex M.shuffle M.shuffle A
theorem relabel_mul (A C : Matrix M.Mark M.Mark ℂ) :
    M.relabel (A * C) = M.relabel A * M.relabel C := by
  exact MatrixApprox.reindex_mul M.shuffle M.shuffle M.shuffle A C
theorem relabel_one : M.relabel 1 = 1 := MatrixApprox.reindex_one _
abbrev Register (B : Board) := (i : B.Island) → B.Reads i
def visible (m : M.Mark) : Register B :=
  fun i => B.reads M.pad i m.2.2 m.1.1
def gauge (G : M.C.Basis) (n : ℕ) : Coord M.Mark M.State ℂ :=
  Coord.blockDiagonal (fun j : M.J => M.C.gauge M.β G (anchor B j.2 + n))
def refEmb : qbar →+* ℂ := qbar.val.toRingHom
def transform (e : qbar →+* ℂ) (G : M.C.Basis) (m n : ℕ)
    (A : Matrix M.State M.State qbar) : Matrix M.Mark M.Mark ℂ :=
  (M.gauge G n).change (M.gauge G m) (A.map e)
theorem transform_mul (e : qbar →+* ℂ) (G : M.C.Basis) (m n p : ℕ)
    (A C : Matrix M.State M.State qbar) :
    M.transform e G m p (A * C) = M.transform e G n p A * M.transform e G m n C := by
  unfold transform
  rw [Matrix.map_mul]
  exact Coord.change_mul ..
theorem transform_one (e : qbar →+* ℂ) (G : M.C.Basis) (m : ℕ) :
    M.transform e G m m 1 = 1 := by
  rw [transform, Matrix.map_one, Coord.change_one] <;> simp
structure Save where
  emb : qbar →+* ℂ
  basis : M.C.Basis
  pad : B.Pad
  fix : emb M.β = M.β
  small : basis.Small (tiny B M.D)
  raw_small : ∀ i k c x,
    MatSmall (tiny B M.D) ((M.C.raw i k c x).map emb)
  col : ∀ i k c, ∃ clean : B.Arg i → Matrix M.C.Labels M.C.Labels ℂ,
    Ported (fun _ => ()) (fun _ => B.reads pad i k) ((B.b : ℝ)^2000) clean ∧
    ∀ x, Near M.C.rankBudget (-((B.b : ℝ)^1000 * M.D))
      (M.C.express M.β basis i k ((M.C.raw i k c x).map emb))
      (clean x)
inductive Mode
  | front | back
variable {X : Type}
def allBack (pad : B.Pad) (z : B.Sig) (i : Fin B.ib) (k : B.Slot) :=
  B.reads pad (some i) k z
def Ports (pad : B.Pad) (mode : Mode) (b : ℝ)
    (clean : X → Matrix M.Mark M.Mark ℂ) : Prop :=
  match mode with
  | .front => Ported Prod.fst (B.reads pad none) b (fun x => M.relabel (clean x))
  | .back => Ported (fun _ => ()) (fun _ => allBack pad) b (fun x => M.relabel (clean x))
def rank : ℝ := Fintype.card M.State / rate B
def mCost (c : ℝ) : ℝ := c * M.D - fee M.D
def refCost (c : ℝ) : ℝ := c * share B M.D - fee M.D
def diag (f : Register B → ℂ) : Matrix M.Mark M.Mark ℂ :=
  Matrix.diagonal (fun m => f (M.visible m))
def Runs (mode : Mode) (m n : ℕ) (f : X → Register B → ℂ) (c : ℝ) : Prop :=
  (∀ x, MatSmall (M.refCost c) (M.diag (f x))) ∧
  ∃ A : X → Matrix M.State M.State qbar,
    MatHeight (M.mCost c) A ∧
    (∀ x, Near (c * M.rank) (M.refCost c - prec M.D)
      (M.transform refEmb M.basis m n (A x)) (M.diag (f x))) ∧
    ∀ s : M.Save,
      (∀ x, MatSmall (M.mCost c) (M.transform s.emb s.basis m n (A x))) ∧
      ∃ clean : X → Matrix M.Mark M.Mark ℂ,
        M.Ports s.pad mode (c * bandwidth B) clean ∧
        ∀ x, Near (c * M.rank) (M.mCost c - rate B * M.D)
          (M.transform s.emb s.basis m n (A x)) (clean x)
theorem rank_pos : 0 < M.rank :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos) rate_pos
theorem refCost_mono : Monotone M.refCost := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h M.h.share_pos.le) _
theorem mCost_mono : Monotone M.mCost := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h M.h.Dpos.le) _
theorem ref_delta : 0 ≤ M.refCost (delta B) :=
  sub_nonneg.mpr M.h.fee_share
theorem m_delta : 100 * tiny B M.D ≤ M.mCost (delta B) := by
  unfold mCost
  linarith [M.h.fee_tiny, M.h.room', M.h.tiny_pos]
theorem m_delta_nonneg : 0 ≤ M.mCost (delta B) :=
  (mul_nonneg (by norm_num) M.h.tiny_pos.le).trans M.m_delta
theorem log_state :
    log (Fintype.card M.State) + 5 ≤ fee M.D := by
  rw [← Nat.card_eq_fintype_card, ← logCard, logCard_prod, logCard_prod]
  have hs := M.valid.size
  unfold logCard at *
  rw [Nat.card_fin, Nat.card_fin]
  linarith [M.h.fee_lower]
theorem log_mark : log (Fintype.card M.Mark) + 5 ≤ fee M.D := by
  rw [(M.gauge M.basis 0).card]
  exact M.log_state
theorem log_S : log (Fintype.card M.C.S) ≤ fee M.D := by
  have he : (Fintype.card M.C.S : ℝ) ≤ Fintype.card M.State := by
    rw [Fintype.card_prod]
    exact_mod_cast Nat.le_mul_of_pos_right _ Fintype.card_pos
  exact (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) he).trans
    (by linarith [M.log_state])
theorem diag_mul (f g : Register B → ℂ) :
    M.diag (f * g) = M.diag f * M.diag g :=
  (Matrix.diagonal_mul_diagonal _ _).symm
theorem diag_one : M.diag 1 = 1 := Matrix.diagonal_one
variable {M} {mode : Mode}
namespace Ports
variable {pad : B.Pad} {a b : ℝ}
  {A C : X → Matrix M.Mark M.Mark ℂ}
theorem mono (h : M.Ports pad mode a A) (he : a ≤ b) : M.Ports pad mode b A := by
  cases mode <;> simp only [Model.Ports] at * <;> exact Ported.mono h he
theorem mul (h : M.Ports pad mode a A) (h' : M.Ports pad mode b C) :
    M.Ports pad mode (a + b) (fun x => A x * C x) := by
  cases mode <;> simp only [Model.Ports, relabel_mul] <;> exact Ported.mul h h'
set_option synthInstance.maxSize 512 in
theorem one : M.Ports pad mode 0 (fun _ : X => 1) := by
  cases mode <;> simp only [Model.Ports, relabel_one] <;> exact Ported.one
end Ports
namespace Runs
variable {m n p : ℕ} {a b : ℝ} {f g : X → Register B → ℂ}
theorem mono (h : M.Runs mode m n f a) (he : a ≤ b) : M.Runs mode m n f b := by
  have hr := mul_le_mul_of_nonneg_right he M.rank_pos.le
  have hs := M.mCost_mono he
  have ht := M.refCost_mono he
  obtain ⟨hd,A,ha,href,hsv⟩ := h
  refine ⟨fun x => (hd x).mono ht, A, ha.mono hs,
    fun x => (href x).mono hr (sub_le_sub_right ht _), fun s => ?_⟩
  obtain ⟨hc,C,hp,h⟩ := hsv s
  exact ⟨fun x => (hc x).mono hs, C,
    hp.mono (mul_le_mul_of_nonneg_right he bandwidth_pos.le),
    fun x => (h x).mono hr (sub_le_sub_right hs _)⟩
theorem mul (h : M.Runs mode n p f a) (h' : M.Runs mode m n g b) :
    M.Runs mode m p (f * g) (a + b) := by
  obtain ⟨hd,A,ha,hr,hs⟩ := h
  obtain ⟨hd',C,ha',hr',hs'⟩ := h'
  refine ⟨fun x => ?_, fun x => A x * C x, (ha.mul ha').mono ?_, fun x => ?_, fun s => ?_⟩
  · rw [Pi.mul_apply, diag_mul]
    exact ((hd x).mul (hd' x)).mono (by unfold refCost; linarith only [M.log_mark])
  · unfold mCost
    linarith only [M.log_state]
  · beta_reduce
    rw [add_mul, M.transform_mul _ _ _ n, Pi.mul_apply, diag_mul]
    refine ((hr x).symm.mul_precision (hr' x).symm (hd x) (hd' x)
      (zero_le_one.trans M.h.prec_one)).symm.mono le_rfl ?_
    unfold refCost
    linarith only [M.log_mark]
  · obtain ⟨hc,U,hp,h⟩ := hs s
    obtain ⟨hc',V,hp',h'⟩ := hs' s
    simp only [add_mul, M.transform_mul _ _ _ n]
    refine ⟨fun x => ((hc x).mul (hc' x)).mono ?_, _, hp.mul hp',
      fun x => ((h x).mul_precision (h' x) (hc x) (hc' x)
        (mul_nonneg rate_pos.le M.h.Dpos.le)).mono le_rfl ?_⟩
    all_goals unfold mCost; linarith only [M.log_mark]
theorem one : M.Runs mode m m (1 : X → Register B → ℂ) (delta B) := by
  have hr := mul_nonneg (delta_pos (B := B)).le M.rank_pos.le
  refine ⟨fun x => ?_, fun _ => 1, MatHeight.one.mono M.m_delta_nonneg,
    fun x => ?_, fun s => ?_⟩
  · rw [Pi.one_apply, diag_one]
    exact MatSmall.one.mono M.ref_delta
  · simp only [transform_one, Pi.one_apply, diag_one]
    exact (Near.refl ..).mono hr le_rfl
  · simp only [transform_one]
    exact ⟨fun _ => MatSmall.one.mono M.m_delta_nonneg,
      _, Ports.one.mono (mul_nonneg delta_pos.le bandwidth_pos.le),
      fun _ => (Near.refl ..).mono hr le_rfl⟩
theorem prod {ι : Type} {f : ι → X → Register B → ℂ}
    (h : ∀ i, M.Runs mode m m (f i) a) (t : Finset ι) :
    M.Runs mode m m (∏ i ∈ t, f i) (t.card * a + delta B) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
        zero_add] using (one (X := X) (M := M) (mode := mode) (m := m))
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm _ a, add_assoc]
    exact (h i).mul ih
theorem chain {f : Fin n → X → Register B → ℂ}
    (h : ∀ i, M.Runs mode i.val (i.val + 1) (f i) a) :
    M.Runs mode 0 n (∏ i, f i) (n * a + delta B) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul, zero_add]
    exact one
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, mul_comm, Nat.cast_succ, add_mul, one_mul,
        add_comm _ a, add_assoc]
    exact (h (Fin.last n)).mul (ih fun i => h i.castSucc)
end Runs
variable (M)
theorem flat_small (k : B.Slot) {n : ℕ} (hn : n ≤ B.ib) :
    (flat M.β M.C.wt (anchor B k + n)).Small (tiny B M.D) := by
  let x := anchor B k + n
  let f (i : M.C.S) := (Complex.exp (M.β : ℂ) ^ x) ^ (M.C.wt i)
  have he (i : M.C.S) :
      ‖f i‖ = exp ((M.β : ℂ).re * x * M.C.wt i) := by
    rw [mul_comm _ (M.C.wt i : ℝ), mul_comm _ (x : ℝ), Real.exp_nat_mul, Real.exp_nat_mul]
    simp [f, Complex.norm_exp]
  have h (i : M.C.S) : |(M.β : ℂ).re * x * M.C.wt i| ≤ tiny B M.D := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ x by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ M.C.wt i by positivity)]
    refine le_trans ?_ (M.h.flat_bound k n hn)
    gcongr
    · exact Complex.abs_re_le_norm _
    · exact M.valid.wt_le i
  constructor
  · exact MatSmall.diagonal (f := f) fun i => by
      rw [he]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h i))
  · exact MatSmall.diagonal (f := fun i => (f i)⁻¹) fun i => by
      rw [norm_inv, he, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (h i))
theorem gauge_small {G : M.C.Basis} (h : G.Small (tiny B M.D)) {n : ℕ} (hn : n ≤ B.ib) :
    (M.gauge G n).Small (3 * tiny B M.D) :=
  Coord.blockDiagonal_small fun j => (h.comp (M.flat_small j.2 hn)).mono
    (by linarith [M.log_S, M.h.fee_tiny])
theorem transform_small {s : M.Save} {m n : ℕ} (hm : m ≤ B.ib) (hn : n ≤ B.ib)
    {A : Matrix M.State M.State qbar} {a : ℝ} (h : MatSmall a (A.map s.emb)) :
    MatSmall (a + 8 * tiny B M.D) (M.transform s.emb s.basis m n A) :=
  (h.change (M.gauge_small s.small hn) (M.gauge_small s.small hm)).mono
    (by linarith [M.log_state, M.h.fee_tiny])
def depth (i : B.Island) : ℕ := i.elim 0 (fun j => j.val + 1)
def route (i : B.Island) : Mode := i.elim .front (fun _ => .back)
theorem depth_le (i : B.Island) : depth i ≤ B.ib := by
  cases i with
  | none => exact Nat.zero_le _
  | some j => exact j.isLt
theorem ports_route {i : B.Island} {pad : B.Pad} {a : ℝ}
    {clean : X → Matrix M.Mark M.Mark ℂ}
    (h : Ported Prod.fst (B.reads pad i) a (fun x => M.relabel (clean x))) :
    M.Ports pad (route i) a clean := by
  cases i with
  | none => exact h
  | some j =>
    exact h.relax (slot' := fun _ => ()) (read' := fun _ => allBack pad)
      (fun _ _ _ => rfl) (fun _ _ _ he => congrFun (congrFun he j) _)
section Column
variable (i : B.Island) (c : B.Col)
def readCol (y : B.Arg i) : Matrix M.State M.State qbar :=
  Matrix.blockDiagonal (fun j : M.J => M.C.raw i j.2 c y)
theorem readCol_height : MatHeight (M.mCost (delta B)) (M.readCol i c) := by
  have h k : MatHeight (tiny B M.D) (M.C.raw i k c) :=
    matHeight_iff.mpr (M.valid.height ..)
  refine (MatHeight.collect h ?_).mono ?_
  swap
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mCost]
    linarith only [M.h.room, M.h.fee_tiny, M.h.tiny_pos,
      mul_le_mul_of_nonneg_right M.h.L_b M.h.tiny_pos.le]
  · intro y u v
    rw [readCol, Matrix.blockDiagonal_apply]
    split
    · exact fun _ => ⟨_, _, _, _, rfl⟩
    · simp
theorem readCol_map (y : B.Arg i) (e : qbar →+* ℂ) :
    (M.readCol i c y).map e =
      Matrix.blockDiagonal (fun j : M.J => (M.C.raw i j.2 c y).map e) := by
  ext
  simp only [readCol, Matrix.map_apply, Matrix.blockDiagonal_apply]
  split <;> simp
theorem col_rank :
    ∑ _ : M.J, M.C.rankBudget ≤ delta B * M.rank := by
  rw [rank, Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Columns.rankBudget, ← mul_div_assoc (delta B), le_div_iff₀ rate_pos]
  have e := mul_le_mul_of_nonneg_right M.h.rank_col
    (show (0:ℝ) ≤ Fintype.card M.C.S * Fintype.card M.J by positivity)
  convert e using 1
  ring
theorem readCol_near {y : B.Arg i} {e : qbar →+* ℂ} {G : M.C.Basis} {a : ℝ}
    {clean : B.Slot → Matrix M.C.Labels M.C.Labels ℂ}
    (h : ∀ k, Near M.C.rankBudget a
      (M.C.express M.β G i k ((M.C.raw i k c y).map e))
      (clean k)) :
    Near (delta B * M.rank) a
      (M.transform e G (depth i) (depth i) (M.readCol i c y))
      (Matrix.blockDiagonal fun j : M.J => clean j.2) := by
  rw [transform, readCol_map, gauge, Coord.blockDiagonal_change]
  exact (Near.blockDiagonal (fun j : M.J => h j.2)).mono M.col_rank le_rfl
theorem runCol (arg : X → B.Arg i) :
    M.Runs (route i) (depth i) (depth i)
      (fun x r => colPhase M.κ i c (arg x) (r i)) (delta B) := by
  refine ⟨fun x => MatSmall.diagonal (fun m => ?_), _,
    (M.readCol_height i c).precomp arg, fun x => ?_, fun s => ?_⟩
  · simpa [colPhase, AddChar.norm_apply] using Real.one_le_exp M.ref_delta
  · have H := M.readCol_near i c (e := refEmb) (fun k => M.col_ref i k c (arg x))
    unfold Columns.ideal at H
    rw [Matrix.blockDiagonal_diagonal] at H
    exact H.mono le_rfl (by linarith only [M.ref_delta])
  · choose clean hPort hNear using fun k => s.col i k c
    refine ⟨fun x => ?_,
      fun x => Matrix.blockDiagonal fun j => clean j.2 (arg x),
      M.ports_route ?_, fun x => ?_⟩
    · have ht : MatSmall (tiny B M.D) ((M.readCol i c (arg x)).map s.emb) := by
        rw [readCol_map]
        exact MatSmall.blockDiagonal (fun _ => s.raw_small _ _ _ _)
      exact (M.transform_small (depth_le i) (depth_le i) ht).mono
        (by linarith [M.m_delta, M.h.tiny_pos])
    · refine (Ported.mux (fun k => (hPort k).precomp arg) ?_).mono M.h.port_col
      intro x a' k' m' j' z' a k m j z
      change Matrix.blockDiagonal (fun j : M.J => clean j.2 (arg x))
        ((a',m',z'),j',k') ((a,m,z),j,k) = _
      by_cases hk : k' = k <;>
        simp [Matrix.blockDiagonal_apply, hk]
    · refine (M.readCol_near i c (fun k => hNear k (arg x))).mono le_rfl ?_
      have h : rate B ≤ (B.b : ℝ)^1000 := M.h.rate_b.trans (le_self_pow₀ bb_one (by decide))
      linarith only [mul_le_mul_of_nonneg_right h M.h.Dpos.le, M.m_delta_nonneg]
end Column
end Model
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Stitch ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe MatrixApprox
open Real (exp log)
open Braid
open scoped Kronecker
namespace Model
variable {B : Board} (M : Model B)
section multiplex
variable {S J K : Type} [DecidableEq S] [Zero K]
def mux (f : S → Matrix J J K) : Matrix (S × J) (S × J) K :=
  Matrix.reindex (Equiv.prodComm J S) (Equiv.prodComm J S) (Matrix.blockDiagonal f)
theorem mux_apply (f : S → Matrix J J K) (i j : S × J) :
    mux f i j = if i.1 = j.1 then f i.1 i.2 j.2 else 0 :=
  Matrix.blockDiagonal_apply f i.swap j.swap
end multiplex
def step : Matrix M.State M.State qbar :=
  mux (fun i => Kernel.raw (anchor B) M.P (M.β * M.C.wt i))
def jump : Matrix M.Mark M.Mark ℂ :=
  (1 : Matrix M.C.Labels M.C.Labels ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)
theorem step_height : SmallHeight (10 * M.D) M.step := by
  change MatHeight _ _
  refine M.h.kernel_height.restrict ?_
  intro _ i j
  rw [step, mux_apply]
  split
  · exact fun _ => ⟨⟨_, Nat.lt_succ_of_le (M.valid.wt_le i.1)⟩, _, _, rfl⟩
  · simp
def freq (i : M.C.S) : ℂ := (M.β : ℂ) * M.C.wt i
def radial (n : ℕ) : Coord M.State M.State ℂ :=
  Coord.diagonal (fun i => Complex.exp ((anchor B i.2.2 + n) * M.freq i.1))
    (fun _ => Complex.exp_ne_zero _)
def level (G : M.C.Basis) : Coord M.Mark M.State ℂ :=
  G.kronecker (Coord.refl ℂ M.J)
theorem gauge_factor (G : M.C.Basis) (n : ℕ) :
    M.gauge G n = (M.level G).comp (M.radial n) := by
  have he (j : M.J) : flat (M.β : ℂ) M.C.wt (anchor B j.2 + n) =
      Coord.diagonal (fun i => Complex.exp ((anchor B j.2 + n) * M.freq i))
      (fun _ => Complex.exp_ne_zero _) := by
    apply Coord.ext
    dsimp [flat, Coord.diagonal]
    congr 1
    funext i
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Nat.cast_add, freq]
    congr 1
    ring
  unfold gauge Columns.gauge level radial
  simp_rw [he]
  rw [Coord.kronecker_refl, Coord.blockDiagonal_comp, Coord.blockDiagonal_diagonal]
variable {e : qbar →+* ℂ}
theorem step_map (he : e M.β = M.β) :
    M.step.map e = mux (fun i => Kernel.raw (anchor B) M.P (M.freq i)) := by
  ext i j
  rw [Matrix.map_apply, step, mux_apply, mux_apply]
  split
  · rw [← Matrix.map_apply (f := e), Kernel.raw_map, map_mul, map_natCast, he, freq]
  · exact map_zero e
theorem step_small (he : e M.β = M.β) : MatSmall M.D (M.step.map e) := by
  rw [M.step_map he]
  exact (MatSmall.blockDiagonal
    (fun i => (M.h.kernel_approx (M.valid.wt_le i)).1)).reindex _ _
def twisted (i : M.C.S) : Matrix M.J M.J ℂ :=
  Kernel.twist (anchor B) M.P (M.freq i)
    (Kernel.raw (anchor B) M.P (M.freq i))
theorem radial_step (n : ℕ) (he : e M.β = M.β) :
    (M.radial (n+1)).change (M.radial n) (M.step.map e) = mux M.twisted := by
  rw [M.step_map he]
  ext ⟨i,j⟩ ⟨i',j'⟩
  unfold radial
  rw [Coord.diagonal_change_apply, mux_apply, mux_apply]
  dsimp only
  split
  next h =>
    subst i'
    rw [mul_right_comm, ← Complex.exp_neg, ← Complex.exp_add, twisted,
        Kernel.twist, Matrix.of_apply, Kernel.shift]
    push_cast
    congr 2
    ring
  · simp
theorem step_rank :
    ∑ _ : M.C.S, (10 * rate B * M.P) ≤ 10 * M.rank := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rank,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_mul, ← mul_div_assoc 10, le_div_iff₀ rate_pos]
  convert mul_le_mul_of_nonneg_left M.h.rate_sq
    (show 0 ≤ (Fintype.card M.C.S : ℝ) * 10 * M.P by positivity) using 1 <;> ring
theorem twisted_near :
    Near (10 * M.rank) (-(4 * rate B * M.D)) (mux M.twisted)
      ((1 : Matrix M.C.S M.C.S ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)) := by
  have he : ((1 : Matrix M.C.S M.C.S ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)) =
      mux (fun _ => Kernel.raw (anchor B) M.P 0) := by
    ext i j
    simp [mux_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [he]
  have h (i : M.C.S) :
      Near (10 * rate B * M.P) (-(4 * rate B * M.D))
        (M.twisted i) (Kernel.raw (anchor B) M.P 0) :=
    (M.h.kernel_approx (M.valid.wt_le i)).2
  exact ((Near.blockDiagonal h).reindex _ _).mono M.step_rank le_rfl
theorem step_near (n : ℕ) (he : e M.β = M.β) {G : M.C.Basis} (hG : G.Small (tiny B M.D)) :
    Near (100 * M.rank) (-(2 * rate B * M.D))
      (M.transform e G n (n+1) M.step) M.jump := by
  have hL : (M.level G).Small (tiny B M.D) := by
    rw [level, Coord.kronecker_refl]
    exact Coord.blockDiagonal_small fun _ => hG
  have h := M.twisted_near.change hL hL
  rw [level, Coord.kronecker_change, Coord.change_one, Coord.refl_change] at h
  rw [transform, M.gauge_factor, M.gauge_factor, Coord.comp_change, M.radial_step _ he]
  exact h.mono (by linarith [M.rank_pos]) (by
    linarith only [M.log_state, M.h.fee_tiny, M.h.tiny_D', M.h.rate_mul, M.h.D_one])
theorem jump_near : Near 0 (-(M.P : ℝ)) M.jump 1 := by
  apply MatSmall.near
  intro i j
  rw [Matrix.sub_apply, jump, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
  have h := Kernel.pure_small M.P M.h.far i.2 j.2
  rw [Matrix.sub_apply, Matrix.one_apply] at h
  by_cases hij : i.1 = j.1
  · simpa [Prod.ext_iff, hij] using h
  · simp [Prod.ext_iff, hij, (Real.exp_pos _).le]
theorem step_reference (n : ℕ) :
    Near (100 * M.rank) (-prec M.D)
      (M.transform refEmb M.basis n (n+1) M.step) 1 := by
  have h := (M.step_near n (e := refEmb) rfl M.basis_small).trans M.jump_near
  rw [add_zero] at h
  refine h.mono le_rfl ?_
  rw [← le_sub_iff_add_le]
  apply max_le
  · linarith only [M.h.rate_mul, M.h.prec_D, M.h.D_one]
  · linarith only [M.h.prec_P, M.h.prec_one]
variable {X : Type}
theorem jump_ports (pad : B.Pad) :
    M.Ports pad .back (100 * bandwidth B) (fun _ : X => M.jump) := by
  let v : Matrix (B.Slot × M.Spine) (B.Slot × M.Spine) ℂ :=
    Matrix.of fun i j => if i.2.2 = j.2.2 then
      Kernel.raw (anchor B) M.P 0 (i.2.1,i.1) (j.2.1,j.1) else 0
  simp only [Ports]
  refine (Ported.shift v ?_).mono ?_
  · rintro _ s' k' a' ⟨j',z'⟩ s k a ⟨j,z⟩
    change M.jump ((s',a',z'),j',k') ((s,a,z),j,k) = _
    rw [jump, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hz : z' = z <;> simp [hz,v]
  · have hb : (B.b : ℝ) ≤ bandwidth B := le_self_pow₀ bb_one (by decide)
    linarith [M.h.log_slot, M.h.b_large]
theorem runStep {n : ℕ} (hn : n < B.ib) :
    M.Runs .back n (n+1) (1 : X → Register B → ℂ) 100 := by
  have href : 0 ≤ M.refCost 100 := M.ref_delta.trans (M.refCost_mono
    (delta_le.trans (by norm_num)))
  have hmacro : 10 * M.D ≤ M.mCost 100 := by
    unfold mCost
    linarith [M.h.fee_D, M.h.D_one]
  refine ⟨fun _ => ?_, fun _ => M.step, M.step_height.const.mono hmacro,
    fun _ => ?_, fun s => ?_⟩
  · rw [Pi.one_apply, M.diag_one]
    exact MatSmall.one.mono href
  · rw [Pi.one_apply, M.diag_one]
    exact (M.step_reference n).mono le_rfl (by linarith)
  · refine ⟨fun _ => (M.transform_small hn.le hn (M.step_small s.fix)).mono ?_,
      _, M.jump_ports _, fun _ => (M.step_near n s.fix s.small).mono le_rfl ?_⟩
    · linarith [M.h.tiny_D, M.h.D_one]
    · linarith [M.h.rate_mul, M.h.D_one]
def rootPhase {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) (x : ZMod n) : ℂ :=
  ZMod.stdAddChar (κ.val * x)
theorem rootPhase_norm {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) (x : ZMod n) :
    ‖rootPhase κ x‖ = 1 := AddChar.norm_apply _ _
def query (i : B.Island) (x : B.Cell × B.I i → Fin B.U) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (r i j.1 j.2) ^ (x j).val
theorem query_eq (i : B.Island) (x : B.Cell × B.I i → Fin B.U) (r : Register B) :
    M.query i x r = ∏ c, colPhase M.κ i c (Function.curry x) (r i) := by
  rw [query, Fintype.prod_prod_type, Fintype.prod_prod_type, Finset.prod_comm]
  have h {T : Type} (s : Finset T) (f : T → ZMod B.n) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    classical
    induction s using Finset.induction_on <;> simp_all [AddChar.map_add_eq_mul]
  simp only [colPhase, Finset.mul_sum, Function.curry, rootPhase, h,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_left_comm]
theorem rootPhase_inj {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) : Function.Injective (rootPhase κ) :=
  fun _ _ h => κ.isUnit.mul_right_inj.mp (ZMod.injective_stdAddChar h)
theorem runQuery (i : B.Island) (f : X → B.Cell × B.I i → Fin B.U) :
    M.Runs (route i) (depth i) (depth i) (fun x => M.query i (f x)) 2 := by
  let arg x := Function.curry (f x)
  let inst c x (r : Register B) := colPhase M.κ i c (arg x) (r i)
  have e : (fun x => M.query i (f x)) = ∏ c, inst c := by
    funext x r
    simp [Finset.prod_apply, query_eq, inst, arg]
  rw [e]
  refine (Runs.prod (fun c => M.runCol i c arg) Finset.univ).mono ?_
  rw [Finset.card_univ, Fintype.card_fin, mul_comm, M.h.delta_col]
  linarith [delta_le (B := B)]
def valsA (r : Register B) (j : B.Ia) := r none j.1 j.2
def valsB (r : Register B) (j : B.Ib) := r (some j.1) j.2.1 j.2.2
def phaseA (x : B.RailA) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (valsA r j) ^ (x j).val
def phaseB (x : B.RailB) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (valsB r j) ^ (x j).val
theorem runA : M.Runs .front 0 0 M.phaseA (cap B) :=
  (M.runQuery none (fun x => x)).mono (by unfold cap; nlinarith [M.h.s_large])
theorem runB : M.Runs .back 0 B.ib M.phaseB (cap B) := by
  let arg (i : Fin B.ib) (x : B.RailB) := fun j => x ⟨i,j⟩
  let inst i x := M.query (some i) (arg i x)
  have e : M.phaseB = ∏ i, inst i := by
    funext x r
    rw [phaseB, Fintype.prod_sigma, Finset.prod_apply, Finset.prod_apply]
    rfl
  have h (i : Fin B.ib) : M.Runs .back i.val (i.val+1) (inst i) (2+100) := by
    rw [← mul_one (inst i)]
    exact Runs.mul (M.runQuery (some i) (arg i)) (M.runStep i.isLt)
  rw [e]
  apply (Runs.chain h).mono
  have hib : (B.ib : ℝ) ≤ B.s := by exact_mod_cast M.h.ib_le
  unfold cap
  nlinarith [M.h.s_large, delta_le (B := B)]
end Model
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Obstruction ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe Braid Readout MatrixApprox
namespace Model
variable {B : Board} (M : Model B)
abbrev Raw := Matrix M.State M.State qbar
abbrev Gate := Matrix M.Mark M.Mark ℂ
theorem rank_le :
    cap B * M.rank ≤ (B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State := by
  rw [rank, ← mul_div_assoc, Nat.card_eq_fintype_card, zpow_neg,
      zpow_ofNat, inv_mul_eq_div, div_le_div_iff₀ rate_pos (pow_pos bs_pos _),
      mul_comm (cap B), mul_assoc, cap, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bs_one (by decide)) (Nat.cast_nonneg _)
theorem refCost_le :
    M.refCost (cap B) - prec M.D ≤ -(M.D ^ (0.9 : ℝ)) := by
  rw [refCost, share, ← div_div, mul_div_cancel₀ _ cap_pos.ne']
  linarith [M.h.prec_lower, M.h.fee_one]
theorem mCost_le :
    M.mCost (cap B) ≤ (B.s : ℝ)^100 * M.D :=
  sub_le_self _ (zero_le_one.trans M.h.fee_one) |>.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bs_one (by decide)) M.h.Dpos.le)
def glue (a : B.Ia → ZMod B.n) (b : B.Ib → ZMod B.n) : Register B
  | none, c, i => a (c,i)
  | some j, c, i => b ⟨j,c,i⟩
theorem glue_vals (r : Register B) : glue (valsA r) (valsB r) = r := by
  funext i
  cases i <;> rfl
def group {t : ℕ} (e : B.Slot → B.Sig ≃ Register B × Fin t) :
    M.Mark ≃ Slots B (M.C.Aux × M.C.Spine × M.J × Fin t) where
  toFun
    | ((s,a,z),j) =>
      let r := e j.2 s
      (valsA r.1, valsB r.1, a, z, j, r.2)
  invFun
    | (x,y,a,z,j,u) => (((e j.2).symm (glue x y, u), a, z), j)
  left_inv := by
    rintro ⟨⟨s,a,z⟩, j⟩
    simp [glue_vals]
  right_inv := by
    rintro ⟨x,y,a,z,j,u⟩
    simp
    exact ⟨rfl,rfl⟩
def rename {T : Type} [Fintype T] (e : M.Mark ≃ T) (G : M.C.Basis) (n : ℕ) :
    Coord T M.State ℂ := (Coord.perm ℂ e).comp (M.gauge G n)
def refNear (n : ℕ) (A : M.Raw) (f : Register B → ℂ) : Prop :=
  Near (cap B * M.rank) (M.refCost (cap B) - prec M.D)
    (M.transform refEmb M.basis 0 n A) (M.diag f)
theorem ref_rename {T : Type} [Fintype T] [DecidableEq T] (e : M.Mark ≃ T)
    {n : ℕ} {A : M.Raw} {f : Register B → ℂ} (h : M.refNear n A f)
    {d : T → ℂ} (hd : ∀ m, f (M.visible m) = d (e m)) :
    Near ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State) (-(M.D ^ (0.9 : ℝ)))
      ((M.rename e M.basis n).change (M.rename e M.basis 0) (A.map refEmb))
      (Matrix.diagonal d) := by
  have he : Matrix.reindex e e (M.diag f) = Matrix.diagonal d := by
    ext
    simp [diag, Matrix.diagonal_apply, hd]
  rw [← he, rename, rename, Coord.comp_change, Coord.perm_change]
  exact (Near.reindex h e e).mono M.rank_le M.refCost_le
set_option synthInstance.maxSize 512 in
theorem reference {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : ∀ x, M.refNear 0 (A x) (M.phaseA x))
    (hc : ∀ y, M.refNear B.ib (C y) (M.phaseB y)) :
    Reference B (rootPhase M.κ) M.D
      (fun x => (A x).map refEmb) (fun y => (C y).map refEmb) := by
  obtain ⟨t, _, he⟩ := M.uniform
  choose e he using he
  have hr (m : M.Mark) : M.visible m = (e m.2.2 m.1.1).1 :=
    funext fun i => (he _ _ i).symm
  let g := M.rename (M.group e) M.basis
  refine ⟨_, inferInstance, inferInstance, g 0, g 0, g B.ib,
    fun x => M.ref_rename _ (ha x) ?_, fun y => M.ref_rename _ (hc y) ?_⟩
  all_goals intro m; rw [hr]; rfl
def saving (s : M.Save) {X : Type} (mode : Mode) (n : ℕ)
    (A : X → M.Raw) : Prop :=
  (∀ x, MatSmall (M.mCost (cap B)) (M.transform s.emb s.basis 0 n (A x))) ∧
  ∃ clean : X → M.Gate,
    M.Ports s.pad mode (cap B * bandwidth B) clean ∧
    ∀ x, Near (cap B * M.rank) (M.mCost (cap B) - rate B * M.D)
      (M.transform s.emb s.basis 0 n (A x)) (clean x)
theorem untransform_small (s : M.Save) {n : ℕ} (hn : n ≤ B.ib)
    {A : M.Raw}
    (h : MatSmall (M.mCost (cap B)) (M.transform s.emb s.basis 0 n A)) :
    MatSmall ((B.s : ℝ)^200 * M.D) (A.map s.emb) := by
  have h' := h.change (M.gauge_small s.small hn).symm
    (M.gauge_small s.small (Nat.zero_le _)).symm
  rw [transform, Coord.symm_change_change] at h'
  refine h'.mono ?_
  unfold mCost
  linarith only [M.log_mark, M.h.tiny_D, M.h.fee_D, M.h.D_one,
    mul_le_mul_of_nonneg_right M.h.cap_extra M.h.Dpos.le]
def renamed (s : M.Save) := M.rename M.shuffle s.basis
theorem untransform_near (s : M.Save) {n : ℕ} (hn : n ≤ B.ib)
    {A : M.Raw} {C : M.Gate}
    (h : Near (cap B * M.rank) (M.mCost (cap B) - rate B * M.D)
      (M.transform s.emb s.basis 0 n A) C) :
    Near ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State)
      (-((B.s : ℝ)^2000000 * M.D))
      (A.map s.emb)
      ((M.renamed s n).inv * M.relabel C * (M.renamed s 0).mat) := by
  have h' := h.change (M.gauge_small s.small hn).symm
    (M.gauge_small s.small (Nat.zero_le _)).symm
  rw [transform, Coord.symm_change_change] at h'
  have eq : (M.gauge s.basis n).symm.change (M.gauge s.basis 0).symm C =
      (M.renamed s n).symm.change (M.renamed s 0).symm (M.relabel C) := by
    rw [← Coord.change_eq_iff]
    unfold renamed rename
    rw [Coord.comp_change, Coord.change_symm_change, Coord.perm_change]
    rfl
  rw [eq] at h'
  refine h'.mono M.rank_le ?_
  unfold mCost
  linarith only [M.log_mark, M.h.tiny_D, M.h.fee_D, M.h.D_one,
    mul_le_mul_of_nonneg_right M.h.margin M.h.Dpos.le]
theorem save (s : M.Save) (hs : B.Masked s.pad)
    {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : M.saving s .front 0 A)
    (hc : M.saving s .back B.ib C) :
    Readout.Save B M.D
      (fun x => (A x).map s.emb) (fun y => (C y).map s.emb) := by
  obtain ⟨mask, hv, hf, hb⟩ := hs
  obtain ⟨ha, a, pa, ra⟩ := ha
  obtain ⟨hc, c, pc, rc⟩ := hc
  have hz := Nat.zero_le B.ib
  refine ⟨fun x => M.untransform_small s hz (ha x),
    fun y => M.untransform_small s le_rfl (hc y),
    B.Sig, M.Aux, M.Spine, B.Slot, inferInstance, inferInstance, inferInstance,
    Prod.fst, mask, M.h.logCard_sig, ?_, hv,
    fun x => M.relabel (a x), fun y => M.relabel (c y),
    M.renamed s 0, M.renamed s 0, M.renamed s B.ib, ?_, ?_,
    fun x => M.untransform_near s hz (ra x),
    fun y => M.untransform_near s le_rfl (rc y)⟩
  · rw [logCard_prod]
    exact (add_le_add le_rfl M.valid.aux_size).trans M.h.memory_last
  · simp only [Ports] at pa
    exact (pa.mono M.h.port_last).relax (fun _ _ h => h)
      (fun _ _ _ h => hf _ _ _ h)
  · simp only [Ports] at pc
    exact (pc.mono M.h.port_last).relax (fun _ _ h => h)
      (fun _ _ _ h => funext fun i => funext fun k => hb i k _ _ h)
theorem save_often {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : ∀ s, M.saving s .front 0 A) (hc : ∀ s, M.saving s .back B.ib C) :
    Arith.Often (1 / B.s) (fun σ => Readout.Save B M.D
      (fun x => (A x).map (fun z => (σ z : ℂ))) (fun y => (C y).map (fun z => (σ z : ℂ)))) := by
  refine M.valid.saving.mono le_rfl ?_
  rintro σ ⟨hfix, hraw, pad, G, hp, hg, hcol⟩
  let s : M.Save :=
    ⟨refEmb.comp σ.toRingEquiv.toRingHom, G, pad,
      congrArg (fun z : qbar => (z : ℂ)) hfix, hg, hraw, hcol⟩
  exact M.save s hp (ha s) (hc s)
theorem size : logCard M.State ≤ M.D ^ (0.0001 : ℝ) := by
  rw [logCard, Nat.card_eq_fintype_card, ← fee]
  linarith [M.log_state]
end Model
open Filter Model
theorem NoColumn.assemblyStep (stop : Readout.NoApprox) : NoColumn := by
  unfold Readout.NoApprox at stop
  unfold NoColumn
  filter_upwards [stop, eventually_ge_atTop 10000] with s hs hsize
  rintro B rfl hB β w
  have large : Large B := ⟨hB, by exact_mod_cast hsize⟩
  have hu := eventually_all.mpr (fun κ : (ZMod B.n)ˣ =>
    hs B rfl hB _ (rootPhase_inj κ) (rootPhase_norm κ))
  filter_upwards [hu, large.ready β w] with D hd hr
  intro C hv
  obtain ⟨P,hp⟩ := hr
  obtain ⟨pad,κ,G,h1,h2,h3⟩ := hv.reference
  let M : Model B := ⟨β,w,D,P,hp,C,hv,pad,κ,G,h1,h2,h3⟩
  obtain ⟨_,a,ha,ra,sa⟩ := M.runA
  obtain ⟨_,b,hb,rb,sb⟩ := M.runB
  have : NeZero P := M.nz_P
  exact hd M.κ M.State M.size a b
    (ha.mono M.mCost_le).affineHeight_le
    (hb.mono M.mCost_le).affineHeight_le
    (M.reference ra rb)
    (M.save_often sa sb)
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ModCyc ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Complex
open scoped Real
def tateChar (n : ℕ) : AddChar (ZMod n) qbar :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    { toFun := fun a => ⟨ZMod.stdAddChar a, by
        change IsIntegral ℚ _
        apply IsIntegral.of_pow (NeZero.pos n)
        rw [← AddChar.map_nsmul_eq_pow]
        simp [isIntegral_one]⟩
      map_zero_eq_one' := Subtype.ext ZMod.stdAddChar.map_zero_eq_one
      map_add_eq_mul' := fun a b => Subtype.ext (ZMod.stdAddChar.map_add_eq_mul a b) }
def tateRoot (n : ℕ) : qbar := tateChar n 1
@[simp] theorem tateChar_one (n : ℕ) : tateChar n 1 = tateRoot n := rfl
theorem coe_tateChar {n : ℕ} [NeZero n] (a : ZMod n) :
    (tateChar n a : ℂ) = ZMod.stdAddChar a := by
  rw [tateChar, dif_neg (NeZero.ne n)]
  rfl
theorem coe_tateChar_intCast (n : ℕ) (a : ℤ) :
    (tateChar n (a : ZMod n) : ℂ) = exp (2 * π * I * a / n) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [coe_tateChar, ZMod.stdAddChar_coe]
theorem coe_tateRoot (n : ℕ) :
    (tateRoot n : ℂ) = exp (2 * π * I / n) := by
  simpa using coe_tateChar_intCast n 1
theorem isPrimitiveRoot_tateRoot (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (tateRoot n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ qbar.val.injective
  change IsPrimitiveRoot (tateRoot n : ℂ) n
  rw [coe_tateRoot]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne _)
theorem injective_tateChar (n : ℕ) [NeZero n] : Function.Injective (tateChar n) := by
  intro x y h
  apply ZMod.injective_stdAddChar
  rw [← coe_tateChar, ← coe_tateChar, h]
theorem tateChar_natCast (n a : ℕ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_nsmul_eq_pow a 1
theorem tateChar_intCast (n : ℕ) (a : ℤ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_zsmul_eq_zpow a 1
@[simp] theorem tateChar_ne_zero {n : ℕ} (a : ZMod n) : tateChar n a ≠ 0 := by
  intro h
  simpa [h] using (tateChar n).map_add_eq_mul a (-a)
@[simp] theorem tateRoot_ne_zero (n : ℕ) : tateRoot n ≠ 0 := tateChar_ne_zero _
@[simp] theorem tateChar_pow {n : ℕ} (a : ZMod n) : tateChar n a ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp
@[simp] theorem tateRoot_pow (n : ℕ) : tateRoot n ^ n = 1 := tateChar_pow _
theorem exists_tateChar {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    ∃ a : ZMod n, tateChar n a = z := by
  obtain ⟨i, _, rfl⟩ := (isPrimitiveRoot_tateRoot n).eq_pow_of_pow_eq_one hz
  exact ⟨_, tateChar_natCast n i⟩
theorem tateRoot_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) :
    tateRoot n ^ (n / m) = tateRoot m := by
  apply Subtype.ext
  change (tateRoot n : ℂ) ^ (n / m) = _
  rw [coe_tateRoot, coe_tateRoot, ← Complex.exp_nat_mul, Nat.cast_div h]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  congr 1
  field_simp
  exact_mod_cast (ne_zero_of_dvd_ne_zero (NeZero.ne n) h)
theorem tateChar_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    tateChar n a ^ (n / m) = tateChar m (a.cast : ZMod m) := by
  rw [← ZMod.natCast_zmod_val a, ZMod.cast_natCast h,
    tateChar_natCast, pow_right_comm, tateRoot_pow_div h, tateChar_natCast]
def modCyc (n : ℕ) : GQ →* (ZMod n)ˣ :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    (modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity).comp
      (MulSemiringAction.toRingAut GQ qbar)
theorem modCyc_apply (n : ℕ) [NeZero n] (σ : GQ) :
    modCyc n σ =
      modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity
        σ.toRingEquiv := by
  rw [modCyc, dif_neg (NeZero.ne n)]
  rfl
theorem modCyc_spec (σ : GQ) {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    σ z = z ^ (modCyc n σ).val.val := by
  rw [modCyc_apply]
  exact modularCyclotomicCharacter.spec qbar
    (isPrimitiveRoot_tateRoot n).card_rootsOfUnity σ.toRingEquiv
    (rootsOfUnity.mkOfPowEq z hz).property
theorem gal_tateChar (σ : GQ) {n : ℕ} (a : ZMod n) :
    σ (tateChar n a) = tateChar n ((modCyc n σ).val * a) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [modCyc_spec _ (tateChar_pow _), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
theorem gal_tateRoot (σ : GQ) (n : ℕ) :
    σ (tateRoot n) = tateChar n (modCyc n σ).val := by
  simpa using gal_tateChar σ (1 : ZMod n)
theorem cast_modCyc {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GQ) :
    ((modCyc n σ).val.cast : ZMod m) = (modCyc m σ).val := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  apply injective_tateChar
  rw [← tateChar_pow_div h, ← gal_tateRoot, ← gal_tateRoot, ← map_pow, tateRoot_pow_div h]
theorem isLocallyConstant_modCyc (n : ℕ) : IsLocallyConstant (modCyc n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n
    simp [modCyc]
  have : NeZero n := ⟨h⟩
  filter_upwards [eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (tateRoot n)) σ] with τ hτ
  exact Units.ext (injective_tateChar _ (by rwa [← gal_tateRoot, ← gal_tateRoot]))
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse ===
section
section
noncomputable section
variable {σ : Type*}
namespace Finsupp
theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose
variable (n k : σ →₀ ℕ)
theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _
theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)
@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]
theorem choose_single (i : σ) (m : ℕ) : n.choose (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp
variable {n k}
theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi
@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)
theorem choose_symm (h : k ≤ n) : n.choose (n - k) = n.choose k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)
theorem choose_symm_add : (n + k).choose n = (n + k).choose k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]
theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]
variable (n k)
theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]
theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]
end Finsupp
namespace MvPolynomial
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i
@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..
@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap
@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl
@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff
theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, hasse ij.1 p * hasse ij.2 q := by
  rw [← coeff_hasseSeries, map_mul, coeff_mul_apply]
  rfl
theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]
theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]
theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]
theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]
theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [if_neg hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]
@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]
@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]
theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply
theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]
theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]
theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext; simp [coeff_hasse, coeff_map_apply]
theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]
section Support
variable {k n p}
theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)
theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩
theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)
variable (k p)
theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))
theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)
end Support
section Taylor
theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p
theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]
theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b
theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b
theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b
theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl
end Taylor
section Translate
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i
variable (a b : σ → R)
@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..
@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..
@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp
theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]
theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl
theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl
theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b
theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]
theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]
@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]
theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]
theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..
theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]
theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)
end Translate
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Triangular ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
variable {σ τ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
section shift
variable [DecidableEq σ]
lemma bind₁_affine_shift (b : σ → R) : bind₁ (affine 1 b) = translate b := by
  ext i
  simp [affine, Matrix.one_apply, add_comm]
lemma coeff_monoEval_affine_shift (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) = (m.choose n : R) * monoEval (m - n) b := by
  rw [← bind₁_monomial_one, bind₁_affine_shift, coeff_translate, hasse_monomial,
    mul_one, eval_monomial]
  rfl
lemma coeff_monoEval_affine_shift_prod (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) =
      ∏ i, (((m i).choose (n i) : R) * b i ^ (m i - n i)) := by
  rw [coeff_monoEval_affine_shift, monoEval_prod, Finsupp.choose_fintype, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  simp [Finsupp.tsub_apply]
lemma affMat_shift_apply (b : σ → R) (m n : Mon σ d) :
    affMat d 1 b m n = (m.val.choose n.val : R) * monoEval (m.val - n.val) b :=
  coeff_monoEval_affine_shift ..
@[simp] lemma affMat_shift_diag (b : σ → R) (m : Mon σ d) :
    affMat d 1 b m m = 1 := by
  simp [affMat_shift_apply]
lemma affMat_shift_eq_zero (b : σ → R) {m n : Mon σ d} (h : ¬ n.val ≤ m.val) :
    affMat d 1 b m n = 0 := by
  rw [affMat_shift_apply, Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero, zero_mul]
lemma affMat_shift_of_degree_le (b : σ → R) {m n : Mon σ d}
    (h : m.val.degree ≤ n.val.degree) :
    affMat d 1 b m n = if m = n then 1 else 0 := by
  split_ifs with hmn
  · subst n; rw [affMat_shift_diag]
  apply affMat_shift_eq_zero
  intro hn
  obtain ⟨z, hz⟩ := exists_add_of_le hn
  rw [hz, map_add] at h
  have hz0 := (Finsupp.degree_eq_zero_iff z).mp (show z.degree = 0 by omega)
  rw [hz0, add_zero] at hz
  exact hmn (Mon.ext hz)
end shift
variable [Fintype τ]
lemma affMat_of_degree_le (M : Matrix τ σ R) (b : τ → R) {m : Mon τ d} {n : Mon σ d}
    (h : m.val.degree ≤ n.val.degree) :
    affMat d M b m n = affMat d M 0 m n := by
  classical
  have hmul := affMat_mul d 1 b M 0
  rw [Matrix.one_mul, Matrix.mulVec_zero, zero_add] at hmul
  rw [← hmul, Matrix.mul_apply, Finset.sum_eq_single m]
  · rw [affMat_shift_diag, one_mul]
  · intro k _ hkm
    by_cases hk : affMat d M 0 k n = 0
    · rw [hk, mul_zero]
    rw [affMat_shift_of_degree_le b (h.trans (degree_le_of_affMat hk)), if_neg (Ne.symm hkm),
      zero_mul]
  simp
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring ===
section
section
noncomputable section
namespace MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]
def coeffsSubring (σ : Type*) (s : Subring R) : Subring (MvPolynomial σ R) where
  carrier := {p | ∀ d, coeff d p ∈ s}
  zero_mem' d := by simp
  add_mem' hp hq d := by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d := by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d := by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d := by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _)
variable {σ τ : Type*} {s : Subring R} {t : Subring S} {p : MvPolynomial σ R}
lemma mem_coeffsSubring : p ∈ coeffsSubring σ s ↔ ∀ d, coeff d p ∈ s := Iff.rfl
@[simp]
lemma monomial_mem_coeffsSubring {d : σ →₀ ℕ} {a : R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s := by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]
@[simp]
lemma C_mem_coeffsSubring {a : R} : C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d := 0)
@[simp]
lemma X_mem_coeffsSubring (i : σ) : X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem
lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs : Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M := s.toAddSubgroup.toIntSubmodule)
lemma range_map_eq_coeffsSubring (φ : R →+* S) : (map (σ := σ) φ).range = coeffsSubring σ φ.range := by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset
lemma range_map_subtype (s : Subring R) :
    (map (σ := σ) s.subtype).range = coeffsSubring σ s := by
  rw [range_map_eq_coeffsSubring, Subring.range_subtype]
lemma coeffsSubring_bot :
    coeffsSubring σ (⊥ : Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm
lemma map_mem_coeffsSubring {φ : R →+* S} (hp : p ∈ coeffsSubring σ s)
    (hφ : ∀ a ∈ s, φ a ∈ t) : map φ p ∈ coeffsSubring σ t := by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)
lemma eval₂Hom_mem_of_coeffsSubring {φ : R →+* S} {x : σ → S}
    (hp : p ∈ coeffsSubring σ s) (hφ : ∀ a ∈ s, φ a ∈ t) (hx : ∀ i, x i ∈ t) :
    eval₂Hom φ x p ∈ t := by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx
lemma bind₁_mem_coeffsSubring {x : σ → MvPolynomial τ R}
    (hp : p ∈ coeffsSubring σ s) (hx : ∀ i, x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ := C) hp (fun _ => C_mem_coeffsSubring.mpr) hx
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum ===
section
section
noncomputable section
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ : Type*}
namespace Finsupp
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..
@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)
end Finsupp
namespace MvPolynomial
variable {R S : Type*}
section
variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)
lemma coeff_sumAlgEquiv_symm :
    coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) = coeff b (coeff a q) := by
  rw [← coeff_coeff_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)
lemma sumAlgEquiv_monomial_sumElim (x : R) :
    sumAlgEquiv R σ τ (monomial (a.sumElim b) x) = monomial a (monomial b x) := by
  classical
  ext i j
  change coeff j (coeff i (sumAlgEquiv R σ τ (monomial (a.sumElim b) x))) =
    coeff j (coeff i (monomial a (monomial b x)))
  rw [coeff_coeff_sumAlgEquiv, coeff_monomial_apply, coeff_monomial_apply]
  have : a.sumElim b = i.sumElim j ↔ a = i ∧ b = j :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans
      (iff_of_eq (Prod.mk.injEq a b i j))
  simp only [this]
  by_cases h : a = i <;> simp [h]
lemma sumAlgEquiv_symm_monomial_monomial (x : R) :
    (sumAlgEquiv R σ τ).symm (monomial a (monomial b x)) = monomial (a.sumElim b) x := by
  rw [← sumAlgEquiv_monomial_sumElim, AlgEquiv.symm_apply_apply]
lemma sumAlgEquiv_map (f : R →+* S) :
    sumAlgEquiv S σ τ (map f p) = map (map f) (sumAlgEquiv R σ τ p) := by
  ext i j
  change coeff j (coeff i (sumAlgEquiv S σ τ (map f p))) =
    coeff j (coeff i (map (map f) (sumAlgEquiv R σ τ p)))
  rw [coeff_coeff_sumAlgEquiv, coeff_map_apply, coeff_map_apply, coeff_map_apply, coeff_coeff_sumAlgEquiv]
lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp
lemma mem_support_sumAlgEquiv :
    a ∈ (sumAlgEquiv R σ τ p).support ↔ ∃ b, a.sumElim b ∈ p.support := by
  simp only [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
  simp [Ne, MvPolynomial.ext_iff]
lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]
lemma mem_support_sumAlgEquiv_symm :
    a.sumElim b ∈ ((sumAlgEquiv R σ τ).symm q).support ↔ b ∈ (coeff a q).support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) ≠ 0 ↔ coeff b (coeff a q) ≠ 0
  rw [coeff_sumAlgEquiv_symm]
lemma totalDegree_sumAlgEquiv_le :
    (sumAlgEquiv R σ τ p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree_le_iff]
  intro a ha
  obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  exact (Nat.le_add_right ..).trans h
lemma totalDegree_coeff_sumAlgEquiv_le_sub :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree - a.degree := by
  rw [totalDegree_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  omega
lemma totalDegree_coeff_sumAlgEquiv_le :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree :=
  (totalDegree_coeff_sumAlgEquiv_le_sub ..).trans (Nat.sub_le ..)
lemma totalDegree_sumAlgEquiv_symm_le {d : ℕ}
    (h : ∀ a ∈ q.support, (coeff a q).totalDegree ≤ d) :
    ((sumAlgEquiv R σ τ).symm q).totalDegree ≤ q.totalDegree + d := by
  rw [totalDegree_le_iff]
  intro e
  induction e using Finsupp.induction_sumElim with
  | sumElim a b =>
    rw [mem_support_sumAlgEquiv_symm, Finsupp.degree_sumElim]
    intro hb
    have ha : a ∈ q.support := by
      apply mem_support_iff.mpr
      intro hz
      simp [hz] at hb
    exact Nat.add_le_add (degree_le_totalDegree ha) ((degree_le_totalDegree hb).trans (h _ ha))
lemma degreeOf_sumAlgEquiv (i : σ) :
    degreeOf i (sumAlgEquiv R σ τ p) = degreeOf (.inl i) p := by
  refine le_antisymm (degreeOf_le_iff.mpr ?_) (degreeOf_le_iff.mpr ?_)
  · intro a ha
    obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
    exact (degreeOf_le_iff (n := .inl i)).mp le_rfl _ hb
  · intro e
    induction e using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hb
      exact degreeOf_le_iff.mp le_rfl _ ((mem_support_sumAlgEquiv ..).mpr ⟨b, hb⟩)
lemma degreeOf_coeff_sumAlgEquiv_le (j : τ) :
    degreeOf j (coeff a (sumAlgEquiv R σ τ p)) ≤ degreeOf (.inr j) p := by
  rw [degreeOf_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  exact (degreeOf_le_iff (n := .inr j)).mp le_rfl _ hb
lemma sumAlgEquiv_rename_inl (p : MvPolynomial σ R) :
    sumAlgEquiv R σ τ (rename Sum.inl p) = map C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ..) p
lemma sumAlgEquiv_rename_inr (p : MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p
lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]
end
section Subring
variable [CommRing R] (s : Subring R)
lemma sumAlgEquiv_mem_coeffsSubring (p : MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ p ∈ coeffsSubring σ (coeffsSubring τ s) ↔ p ∈ coeffsSubring _ s := by
  simp only [mem_coeffsSubring, coeff_coeff_sumAlgEquiv]
  exact ⟨fun h d => Finsupp.induction_sumElim (motive := fun d => coeff d p ∈ s) d h, fun h _ _ => h _⟩
lemma sumAlgEquiv_symm_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    (sumAlgEquiv R σ τ).symm q ∈ coeffsSubring _ s ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  rw [← sumAlgEquiv_mem_coeffsSubring, AlgEquiv.apply_symm_apply]
lemma commAlgEquiv_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    commAlgEquiv R σ τ q ∈ coeffsSubring τ (coeffsSubring σ s) ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  simp only [mem_coeffsSubring, coeff_coeff_commAlgEquiv]
  exact forall_comm
end Subring
lemma sum_support_split [CommSemiring R] {M : Type*} [AddCommMonoid M]
    (p : MvPolynomial (σ ⊕ τ) R) (f : (σ ⊕ τ →₀ ℕ) → M) :
    ∑ d ∈ p.support, f d =
      ∑ a ∈ (sumAlgEquiv R σ τ p).support,
        ∑ b ∈ (coeff a (sumAlgEquiv R σ τ p)).support, f (a.sumElim b) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1.sumElim x.2)
  · intro x hx
    exact (mem_support_coeff_sumAlgEquiv ..).mp (Finset.mem_sigma.mp hx).2
  · rintro ⟨a, b⟩ _ ⟨i, j⟩ _ h
    have : (a, b) = (i, j) := Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h
    cases this; rfl
  · intro d
    induction d using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hd
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (mem_support_sumAlgEquiv ..).mpr ⟨b, hd⟩
      · exact (mem_support_coeff_sumAlgEquiv ..).mpr hd
  · intro; intros; rfl
section
lemma radiusWeight_sumElim (r : σ → ℝ≥0) (s : τ → ℝ≥0)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    radiusWeight (Sum.elim r s) (a.sumElim b) = radiusWeight r a * radiusWeight s b := by
  unfold radiusWeight
  rw [Finsupp.prod_sumElim]
  rfl
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0) (s : τ → ℝ≥0)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma l1_sumAlgEquiv :
    l1 (l1 v s) r (sumAlgEquiv R σ τ p) = l1 v (Sum.elim r s) p := by
  simp only [l1_apply, Finset.sum_mul]
  rw [sum_support_split p]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_coeff_sumAlgEquiv, radiusWeight_sumElim, mul_assoc, mul_comm (radiusWeight s b)]
lemma l1_sumAlgEquiv_symm :
    l1 v (Sum.elim r s) ((sumAlgEquiv R σ τ).symm q) = l1 (l1 v s) r q := by
  rw [← l1_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma l1_commAlgEquiv :
    l1 (l1 v r) s (commAlgEquiv R σ τ q) = l1 (l1 v s) r q := by
  obtain ⟨p, rfl⟩ := (sumAlgEquiv R σ τ).surjective q
  have : Sum.elim s r ∘ Sum.swap = Sum.elim r s := by ext (_ | _) <;> rfl
  have hi : Function.Injective (Sum.swap : σ ⊕ τ → _) := (Equiv.sumComm σ τ).injective
  rw [commAlgEquiv_sumAlgEquiv, l1_sumAlgEquiv, l1_sumAlgEquiv,
    l1_rename _ _ hi, this]
end
variable [SeminormedCommRing R]
@[simp]
lemma norm_sumAlgEquiv (p : MvPolynomial (σ ⊕ τ) R) :
    ‖sumAlgEquiv R σ τ p‖ = ‖p‖ := by
  have h := l1_sumAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 p
  have : Sum.elim (1 : σ → ℝ≥0) (1 : τ → ℝ≥0) = 1 := by ext (_ | _) <;> rfl
  rw [this] at h
  exact h
@[simp]
lemma norm_sumAlgEquiv_symm (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖(sumAlgEquiv R σ τ).symm q‖ = ‖q‖ := by
  rw [← norm_sumAlgEquiv, AlgEquiv.apply_symm_apply]
@[simp]
lemma norm_commAlgEquiv (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖commAlgEquiv R σ τ q‖ = ‖q‖ :=
  l1_commAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 q
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Completion ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open PolyAction MvPolynomial Matrix
structure Book where
  σ : Type
  τ : Type
  [finY : Fintype σ]
  [finZ : Fintype τ]
  [decY : DecidableEq σ]
  [decZ : DecidableEq τ]
  d : ℕ
  m : ℕ
  [pos : NeZero m]
namespace Book
noncomputable instance _inst_25ef_finY_1 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Book) → Fintype.{0} self.σ := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Book.finY
noncomputable instance _inst_25ef_finZ_2 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Book) → Fintype.{0} self.τ := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Book.finZ
noncomputable instance _inst_25ef_decY_3 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Book) → DecidableEq.{1} self.σ := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Book.decY
noncomputable instance _inst_25ef_decZ_4 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Book) → DecidableEq.{1} self.τ := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Book.decZ
noncomputable instance _inst_25ef_pos_5 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Book), NeZero.{0} self.m := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Book.pos
variable (b : Book)
abbrev Lower := Mon b.σ b.d
abbrev Pages := b.τ → Fin b.m
abbrev Leaf := b.Lower × b.Pages
def powers (p : b.Leaf) : b.σ ⊕ b.τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim p.1.val fun i => (p.2 i).val)
def wt (z : b.Pages) := ∑ i, (z i).val
@[simp] lemma powers_inl (p : b.Leaf) (i) : b.powers p (.inl i) = p.1.val i := rfl
@[simp] lemma powers_inr (p : b.Leaf) (i) : b.powers p (.inr i) = (p.2 i).val := rfl
lemma powers_injective : Function.Injective b.powers := by
  intro p q h
  refine Prod.ext (Mon.ext (Finsupp.ext fun i => ?_)) (funext fun i => Fin.ext ?_)
  · rw [← powers_inl, ← powers_inl, h]
  · rw [← powers_inr, ← powers_inr, h]
lemma degree_powers (p : b.Leaf) :
    (b.powers p).degree = p.1.val.degree + b.wt p.2 := by
  simp [Finsupp.degree_eq_sum, wt, Fintype.sum_sum_type]
lemma powers_surj (a : b.σ ⊕ b.τ →₀ ℕ) (ha : a.degree ≤ b.d)
    (hm : ∀ i, a (.inr i) < b.m) : a ∈ Set.range b.powers := by
  let a' : b.σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a (.inl i)
  have hae : a'.degree ≤ b.d := by
    rw [Finsupp.degree_eq_sum]
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type] at ha
    exact le_trans (Nat.le_add_right ..) ha
  exact ⟨(⟨a', hae⟩, fun i => ⟨_, hm i⟩), Finsupp.ext fun i => by cases i <;> rfl⟩
abbrev Good (p : b.Leaf) := (b.powers p).degree ≤ b.d
def weight (p : b.Leaf) := if b.Good p then b.wt p.2 else 0
section Operations
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (A : Matrix b.σ b.σ R) (ℓ : Matrix b.τ b.σ R)
  (t : R) (u : b.σ → R) (v : b.τ → R)
def lin : Matrix (b.σ ⊕ b.τ) (b.σ ⊕ b.τ) R :=
  fromBlocks A 0 ℓ (t • 1)
def raw : Matrix b.Leaf b.Leaf R :=
  subMat b.powers b.powers (affine (b.lin A ℓ t) (Sum.elim u v))
def act : Matrix b.Leaf b.Leaf R :=
  .of fun p q => if b.Good p then b.raw A ℓ t u v p q else (1 : Matrix _ _ R) p q
lemma support {p : b.Leaf} (hp : b.Good p) :
    ∀ n ∈ (monoEval (b.powers p) (affine (b.lin A ℓ t) (Sum.elim u v))).support,
      n.degree ≤ b.d ∧ n ∈ Set.range b.powers := by
  intro n hn
  let r (a c : b.σ ⊕ b.τ →₀ ℕ) :=
    c.degree ≤ a.degree ∧ ∀ i, c (.inr i) ≤ a (.inr i)
  have h : r (b.powers p) n := by
    refine mem_support_monoEval_affine_rel r (by simp [r]) ?_ ?_ (by simp [r]) hn
    · rintro a a' c c' ⟨ha, hc⟩ ⟨ha', hc'⟩
      exact ⟨by simpa using add_le_add ha ha', fun i => add_le_add (hc i) (hc' i)⟩
    · refine fun i j hij => ⟨by simp, ?_⟩
      cases j with
      | inl => simp [Finsupp.single_apply]
      | inr j =>
        have : i = Sum.inr j := by
          cases i <;> contrapose! hij <;> simp_all [lin, one_apply]
        simp [this]
  have hd := h.1.trans hp
  exact ⟨hd, b.powers_surj _ hd fun i =>
    (h.2 i).trans_lt (by rw [powers_inr]; exact (p.2 i).isLt)⟩
lemma act_good {p : b.Leaf} (hp : b.Good p) (q) :
    b.act A ℓ t u v p q = b.raw A ℓ t u v p q := if_pos hp
lemma act_bad {p : b.Leaf} (hp : ¬ b.Good p) (q) :
    b.act A ℓ t u v p q = (1 : Matrix _ _ R) p q := if_neg hp
section Comp
variable (A' : Matrix b.σ b.σ R) (ℓ' : Matrix b.τ b.σ R)
  (t' : R) (u' : b.σ → R) (v' : b.τ → R)
lemma lin_mul :
    b.lin A ℓ t * b.lin A' ℓ' t' =
    b.lin (A * A') (ℓ * A' + t • ℓ') (t * t') := by
  simp [lin, fromBlocks_multiply, smul_smul]
  rw [mul_comm t]
lemma lin_comp :
    b.lin A ℓ t *ᵥ Sum.elim u' v' + Sum.elim u v =
    Sum.elim (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) := by
  funext i
  cases i <;> simp [lin, fromBlocks_mulVec, Function.comp_def, smul_mulVec]
lemma raw_mul {p : b.Leaf} (hp : b.Good p) (q) :
    (b.raw A ℓ t u v * b.raw A' ℓ' t' u' v') p q =
    b.raw (A * A') (ℓ * A' + t • ℓ') (t * t')
      (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) p q := by
  unfold raw
  rw [subMat_mul_apply_of_support b.powers_injective
    (fun n hn => (b.support _ _ _ _ _ hp n hn).2)]
  simp_rw [bind₁_affine_affine, lin_mul, lin_comp]
lemma act_mul :
    b.act A ℓ t u v * b.act A' ℓ' t' u' v' =
    b.act (A * A') (ℓ * A' + t • ℓ') (t * t')
      (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) := by
  ext p q
  by_cases hp : b.Good p
  · rw [act_good _ _ _ _ _ _ hp, ← raw_mul _ _ _ _ _ _ _ _ _ _ _ hp, mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_good _ _ _ _ _ _ hp]
    by_cases hk : b.raw A ℓ t u v p k = 0
    · simp [hk]
    rw [act_good _ _ _ _ _ _ (show b.Good k from
      (b.support A ℓ t u v hp _ (mem_support_iff.mpr hk)).1)]
  · rw [mul_apply]
    simp [b.act_bad _ _ _ _ _ hp, one_apply]
end Comp
lemma lin_one : b.lin (1 : Matrix _ _ R) 0 1 = 1 := by
  simp [lin]
lemma act_one : b.act (1 : Matrix _ _ R) 0 1 0 0 = 1 := by
  have he : Sum.elim (0 : b.σ → R) (0 : b.τ → R) = 0 := funext fun i => by cases i <;> rfl
  ext p q
  simp [act, raw, he, lin_one, subMat_X _ b.powers_injective]
lemma map_lin (φ : R →+* S) :
    (b.lin A ℓ t).map φ = b.lin (A.map φ) (ℓ.map φ) (φ t) := by
  ext i j
  cases i <;> cases j <;> simp [lin, one_apply]
  split_ifs <;> simp
lemma map_raw (φ : R →+* S) :
    (b.raw A ℓ t u v).map φ =
    b.raw (A.map φ) (ℓ.map φ) (φ t) (φ ∘ u) (φ ∘ v) := by
  have he : φ ∘ Sum.elim u v = Sum.elim (φ ∘ u) (φ ∘ v) :=
    funext fun i => by cases i <;> rfl
  simp_rw [raw, map_subMat, map_affine, map_lin, he]
lemma map_act (φ : R →+* S) :
    (b.act A ℓ t u v).map φ =
    b.act (A.map φ) (ℓ.map φ) (φ t) (φ ∘ u) (φ ∘ v) := by
  ext p q
  simp only [act, Matrix.map_apply, of_apply]
  split_ifs
  · exact congrFun (congrFun (b.map_raw A ℓ t u v φ) p) q
  · simp [one_apply]
def H := b.act A 0 1 0 0
def X := b.act 1 ℓ 1 0 0
def Y := b.act 1 0 1 u 0
def Z := b.act 1 0 1 0 v
def scale := b.act 1 0 t 0 0
@[simp] lemma H_one : b.H (1 : Matrix b.σ b.σ R) = 1 :=
  b.act_one
lemma H_mul (A' : Matrix b.σ b.σ R) :
    b.H A * b.H A' = b.H (A * A') := by
  simp [H, act_mul]
lemma map_H (φ : R →+* S) :
    (b.H A).map φ = b.H (A.map φ) := by
  simp [H, map_act, Function.comp_def]
  rfl
@[simp] lemma X_zero : b.X (0 : Matrix b.τ b.σ R) = 1 :=
  b.act_one
lemma X_mul (ℓ' : Matrix b.τ b.σ R) :
    b.X ℓ * b.X ℓ' = b.X (ℓ + ℓ') := by
  simp [X, act_mul]
lemma map_X (φ : R →+* S) :
    (b.X ℓ).map φ = b.X (ℓ.map φ) := by
  simp [X, map_act, Function.comp_def]
  rfl
@[simp] lemma Y_zero : b.Y (0 : b.σ → R) = 1 :=
  b.act_one
lemma Y_mul (u' : b.σ → R) :
    b.Y u * b.Y u' = b.Y (u + u') := by
  simp [Y, act_mul, add_comm]
lemma map_Y (φ : R →+* S) :
    (b.Y u).map φ = b.Y (φ ∘ u) := by
  simp [Y, map_act, Function.comp_def]
  rfl
@[simp] lemma Z_zero : b.Z (0 : b.τ → R) = 1 :=
  b.act_one
lemma Z_mul (v' : b.τ → R) :
    b.Z v * b.Z v' = b.Z (v + v') := by
  simp [Z, act_mul, add_comm]
lemma map_Z (φ : R →+* S) :
    (b.Z v).map φ = b.Z (φ ∘ v) := by
  simp [Z, map_act, Function.comp_def]
  rfl
@[simp] lemma scale_one : b.scale (1 : R) = 1 :=
  b.act_one
lemma scale_mul (t' : R) :
    b.scale t * b.scale t' = b.scale (t * t') := by
  simp [scale, act_mul]
lemma map_scale (φ : R →+* S) :
    (b.scale t).map φ = b.scale (φ t) := by
  simp [scale, map_act, Function.comp_def]
  rfl
lemma X_H : b.X ℓ * b.H A = b.H A * b.X (ℓ * A) := by
  simp [X, H, act_mul]
lemma H_Y : b.H A * b.Y u = b.Y (A *ᵥ u) * b.H A := by
  simp [Y, H, act_mul]
lemma X_Y :
    b.X ℓ * b.Y u = b.Y u * b.X ℓ * b.Z (ℓ *ᵥ u) := by
  simp [X, Y, Z, act_mul]
lemma Z_X : b.Z v * b.X ℓ = b.X ℓ * b.Z v := by
  simp [Z, X, act_mul]
lemma Z_Y : b.Z v * b.Y u = b.Y u * b.Z v := by
  simp [Z, Y, act_mul]
lemma Z_H : b.Z v * b.H A = b.H A * b.Z v := by
  simp [Z, H, act_mul]
lemma scale_X : b.scale t * b.X ℓ = b.X (t • ℓ) * b.scale t := by
  simp [scale, X, act_mul]
lemma scale_Y : b.scale t * b.Y u = b.Y u * b.scale t := by
  simp [scale, Y, act_mul]
lemma scale_H : b.scale t * b.H A = b.H A * b.scale t := by
  simp [scale, H, act_mul]
lemma scale_Z : b.scale t * b.Z v = b.Z (t • v) * b.scale t := by
  simp [scale, Z, act_mul]
lemma scale_eq : b.scale t = diagonal fun p => t ^ b.weight p := by
  ext p q
  rw [scale, diagonal_apply]
  by_cases hp : b.Good p
  · have hl : b.lin 1 0 t = diagonal (Sum.elim (fun _ => 1) fun _ => t) := by
      ext i j
      cases i <;> cases j <;> simp [lin, diagonal_apply, one_apply]
    rw [b.act_good _ _ _ _ _ hp, raw, subMat_apply, hl,
        show Sum.elim (0 : b.σ → R) (0 : b.τ → R) = 0 by ext i; cases i <;> rfl,
        monoEval_affine_diagonal, coeff_monomial_apply, weight, if_pos hp]
    simp [b.powers_injective.eq_iff, monoEval_prod, Fintype.prod_sum_type,
      Finset.prod_pow_eq_pow_sum, wt]
  · rw [b.act_bad _ _ _ _ _ hp, weight, if_neg hp, pow_zero, one_apply]
lemma Z_good {p : b.Leaf} (hp : b.Good p) (q : b.Leaf) :
    b.Z v p q = (1 : Matrix _ _ R) p.1 q.1 *
      ∏ i, (((p.2 i).val.choose (q.2 i).val : R) *
        v i ^ ((p.2 i).val - (q.2 i).val)) := by
  have h :=
    coeff_monoEval_affine_shift_prod (0 : b.σ → R) p.1.val q.1.val
  change affMat b.d 1 0 p.1 q.1 = _ at h
  rw [affMat_one] at h
  rw [Z, b.act_good _ _ _ _ _ hp, raw, subMat_apply, lin_one,
    coeff_monoEval_affine_shift_prod, Fintype.prod_sum_type, h]
  rfl
end Operations
section Complexity
lemma totalDegree_H_le {R I : Type*} [CommSemiring R] {r : ℕ}
    {A : Matrix b.σ b.σ (MvPolynomial I R)} (hA : ∀ i j, (A i j).totalDegree ≤ r) (p q) :
    (b.H A p q).totalDegree ≤ b.d * r := by
  unfold H
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp, raw]
    refine (totalDegree_subMat_le _ _ (d := r) (fun i => ?_) _ _).trans
      (Nat.mul_le_mul_right _ hp)
    refine coeff_affine_prop (fun p => totalDegree p ≤ r) (by simp) (fun j => ?_)
      (by cases i <;> simp)
    cases i <;> cases j <;> simp [lin, hA, one_apply]
    split_ifs <;> simp
  · rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split_ifs <;> simp
lemma norm_H_le {R : Type*} [SeminormedCommRing R] [NormOneClass R] {r : ℝ} (hr : 1 ≤ r)
    {A : Matrix b.σ b.σ R} (hA : ∀ i j, ‖A i j‖ ≤ r) (p q) :
    ‖b.H A p q‖ ≤ ((Fintype.card (b.σ ⊕ b.τ) + 1 : ℝ) * r) ^ b.d := by
  have hr0 := zero_le_one.trans hr
  have hbase : 1 ≤ ((Fintype.card (b.σ ⊕ b.τ) + 1 : ℝ) * r) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hr
  unfold H
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp, raw]
    refine (norm_subMat_le (zero_le_one.trans hbase)
      (norm_affine_le (fun i j => ?_) (fun i => by cases i <;> simp [hr0])) _ _ _ _).trans
      (pow_le_pow_right₀ hbase hp)
    cases i <;> cases j <;> simp [lin, one_apply, hA, hr0]
    split_ifs <;> simp [hr, hr0]
  · refine le_trans ?_ (one_le_pow₀ hbase)
    rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split_ifs <;> simp
end Complexity
section Waste
open Fintype
lemma wt_le (z : b.Pages) : b.wt z ≤ card b.τ * b.m :=
  (Finset.sum_le_sum (fun i _ => (z i).isLt.le)).trans (by simp)
private lemma shell (d k z : ℕ) (hz : z ≤ d) :
    ((d+k).choose k - (d-z+k).choose k) * d ≤
      z * k * (d+k).choose k := by
  cases k with
  | zero => simp
  | succ k =>
    have h : (d+k.succ).choose k.succ ≤
        (d-z+k.succ).choose k.succ + z * (d+k).choose k := by
      induction z with
      | zero => simp
      | succ z ih =>
        specialize ih (by omega)
        apply ih.trans
        rw [show d-z+k.succ = (d-z.succ+k.succ).succ by omega,
          Nat.choose_succ_succ, Nat.succ_mul]
        have := Nat.choose_le_choose k (show d-z.succ+k.succ ≤ d+k by omega)
        simp only [Nat.succ_eq_add_one] at *
        omega
    calc
      _ ≤ (z * (d+k).choose k) * (d+k).succ :=
        Nat.mul_le_mul (Nat.sub_le_iff_le_add'.mpr h) (by omega)
      _ = z * ((d+k).succ * (d+k).choose k) := by ac_rfl
      _ = _ := by
        rw [Nat.succ_eq_add_one, Nat.add_one_mul_choose_eq]
        rw [add_assoc]
        ac_rfl
private lemma lower_count (z : ℕ) (hz : z ≤ b.d) :
    (card b.Lower - card (Mon b.σ (b.d-z))) * b.d ≤
      z * card b.σ * card b.Lower := by
  unfold Lower
  rw [Mon.card, Mon.card]
  exact shell _ _ z hz
lemma bad_count (hz : card b.τ * b.m ≤ b.d) :
    card {p // ¬ b.Good p} * b.d ≤
      (card b.τ * b.m * card b.σ) * card b.Leaf := by
  let z := card b.τ * b.m
  let g (m : Mon b.σ (b.d-z)) : b.Lower := ⟨m.val, m.le.trans (Nat.sub_le ..)⟩
  let f (p : Mon b.σ (b.d-z) × b.Pages) : {p // b.Good p} := ⟨(g p.1, p.2), by
    rw [Good, degree_powers]
    exact (Nat.add_le_add p.1.le (b.wt_le p.2)).trans (Nat.sub_add_cancel hz).le⟩
  have hg : Function.Injective g := fun _ _ e => Mon.ext (congrArg (@Mon.val b.σ b.d) e)
  have hf : Function.Injective f := fun _ _ e =>
    Prod.ext (hg (congrArg (·.val.1) e)) (congrArg (·.val.2) e)
  have h := card_le_of_injective f hf
  rw [card_subtype_compl, card_prod]
  rw [card_prod] at h
  apply (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h (card b.Lower * card b.Pages))).trans
  rw [← Nat.sub_mul, mul_right_comm, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (b.lower_count z hz)
def waste : ℝ := card {p // ¬ b.Good p} / (card b.Leaf : ℝ)
lemma waste_nonneg : 0 ≤ b.waste := by unfold waste; positivity
lemma waste_le (hd : 0 < b.d) (hz : card b.τ * b.m ≤ b.d) :
    b.waste ≤ (card b.τ * b.m * card b.σ : ℝ) / b.d := by
  unfold waste
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr card_pos) (by positivity)]
  exact_mod_cast b.bad_count hz
end Waste
private def pagesPow (z : b.Pages) : b.τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (z i).val
lemma H_good {R : Type*} [CommSemiring R] (A : Matrix b.σ b.σ R) {p : b.Leaf}
    (hp : b.Good p) (q) :
    b.H A p q = affMat b.d A 0 p.1 q.1 * (1 : Matrix _ _ R) p.2 q.2 := by
  rw [H, b.act_good _ _ _ _ _ hp, raw, subMat_apply]
  let f := affine (b.lin A 0 1) (Sum.elim 0 0)
  let e := sumAlgEquiv R b.σ b.τ
  have hl (i) : e (f (.inl i)) = MvPolynomial.map C (affine A 0 i) := by
    simp [f, affine, lin, Fintype.sum_sum_type, e]
  have hr (i) : e (f (.inr i)) = C (MvPolynomial.X i) := by
    simp [f, affine, lin, Fintype.sum_sum_type, e, one_apply]
  change coeff (b.powers q) (monoEval (b.powers p) f) = _
  have h :
      e (monoEval (b.powers p) f) = MvPolynomial.map C (monoEval p.1.val (affine A 0)) *
        C (monoEval (b.pagesPow p.2) MvPolynomial.X) := by
    simp only [monoEval_prod, map_mul, map_prod, map_pow, Fintype.prod_sum_type,
      powers_inl, powers_inr, hl, hr]
    rfl
  have hi : Function.Injective b.pagesPow := by
    intro z z' hz
    have hz' := Finsupp.equivFunOnFinite.symm.injective hz
    exact funext fun i => Fin.ext (congrFun hz' i)
  dsimp only [e] at h
  have he : b.powers q = q.1.val.sumElim (b.pagesPow q.2) := by
    ext i
    cases i <;> rfl
  erw [he, ← coeff_coeff_sumAlgEquiv, h, mul_comm, coeff_C_mul_apply, coeff_map_apply,
    mul_comm, coeff_C_mul_apply,
    monoEval_X, coeff_monomial_apply, affMat_apply, one_apply]
  simp [hi.eq_iff]
end Book
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Function
variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}
def piKVec [CommMonoid R] (v : ∀ i, μ i → R) (x : ∀ i, μ i) : R :=
  ∏ i, v i (x i)
section
variable [CommMonoid R]
theorem piKVec_apply (v : ∀ i, μ i → R) (x : ∀ i, μ i) :
    piKVec v x = ∏ i, v i (x i) := rfl
theorem piKVec_mul (v w : ∀ i, μ i → R) :
    piKVec (fun i => v i * w i) = piKVec v * piKVec w := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_row (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).row x = piKVec (fun i => (A i).row (x i)) := rfl
theorem piKronecker_col (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).col x = piKVec (fun i => (A i).col (x i)) := rfl
theorem piKronecker_transpose (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᵀ) = (piKronecker A)ᵀ := rfl
theorem piKronecker_vecMulVec (v : ∀ i, μ i → R) (w : ∀ i, ν i → R) :
    piKronecker (fun i => vecMulVec (v i) (w i)) = vecMulVec (piKVec v) (piKVec w) := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul (c : ι → R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c i • v i) = (∏ i, c i) • piKVec v := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul_const (c : R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v := by
  rw [piKVec_smul, Finset.prod_const, Finset.card_univ]
theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]
theorem piKVec_star [StarMul R] (v : ∀ i, μ i → R) :
    piKVec (fun i => star (v i)) = star (piKVec v) := by
  funext
  exact (star_prod _ _).symm
theorem piKronecker_conjTranspose [StarMul R] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᴴ) = (piKronecker A)ᴴ := by
  ext
  exact (star_prod _ _).symm
theorem piKVec_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (v : ∀ i, μ i → R) (f : F) :
    piKVec (fun i => f ∘ v i) = f ∘ piKVec v := by
  funext
  exact (map_prod f _ _).symm
theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm
theorem piKVec_comp (v : ∀ i, μ i → R) (f : ∀ i, ν i → μ i) :
    piKVec (fun i => v i ∘ f i) = (piKVec v) ∘ (fun x i => f i (x i)) := rfl
theorem piKronecker_submatrix {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (f : ∀ i, μ' i → μ i) (g : ∀ i, ν' i → ν i) :
    piKronecker (fun i => (A i).submatrix (f i) (g i)) =
      (piKronecker A).submatrix (fun x i => f i (x i)) (fun x i => g i (x i)) := rfl
theorem piKronecker_reindex {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ∀ i, μ i ≃ μ' i) (e' : ∀ i, ν i ≃ ν' i) :
    piKronecker (fun i => reindex (e i) (e' i) (A i)) =
      reindex (Equiv.piCongrRight e) (Equiv.piCongrRight e') (piKronecker A) := rfl
theorem piKVec_equiv {ι' : Type*} [Fintype ι'] (v : ∀ i, μ i → R) (e : ι' ≃ ι) :
    piKVec (fun i => v (e i)) = (piKVec v) ∘ e.piCongrLeft μ := by
  funext x
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => v i (x i))
theorem piKronecker_equiv {ι' : Type*} [Fintype ι'] (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ι' ≃ ι) :
    piKronecker (fun i => A (e i)) =
      (piKronecker A).submatrix (e.piCongrLeft μ) (e.piCongrLeft ν) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  obtain ⟨y, rfl⟩ := (e.piCongrLeft ν).symm.surjective y
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => A i (x i) (y i))
theorem piKVec_unique [Unique ι] (v : ∀ i, μ i → R) :
    piKVec v = v default ∘ Equiv.piUnique μ := by
  funext
  exact Fintype.prod_unique _
theorem piKronecker_unique [Unique ι] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A = (A default).submatrix (Equiv.piUnique μ) (Equiv.piUnique ν) := by
  ext
  exact Fintype.prod_unique _
theorem piKVec_sum_type {ι' : Type*} [Fintype ι'] {μ : ι ⊕ ι' → Type*}
    (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i => v (.inl i)) (fun i => x (.inl i)) *
      piKVec (fun i => v (.inr i)) (fun i => x (.inr i)) :=
  Fintype.prod_sum_type _
theorem piKronecker_sum_type {ι' : Type*} [Fintype ι'] {μ ν : ι ⊕ ι' → Type*}
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i => A (.inl i)))
        (piKronecker (fun i => A (.inr i)))).submatrix
          (Equiv.sumPiEquivProdPi μ) (Equiv.sumPiEquivProdPi ν) := by
  ext
  exact Fintype.prod_sum_type _
theorem piKVec_subtype (p : ι → Prop) [DecidablePred p] (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i : {i // p i} => v i) (fun i => x i) *
      piKVec (fun i : {i // ¬ p i} => v i) (fun i => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype p _).symm
theorem piKronecker_subtype (p : ι → Prop) [DecidablePred p]
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i : {i // p i} => A i))
        (piKronecker (fun i : {i // ¬ p i} => A i))).submatrix
          (Equiv.piEquivPiSubtypeProd p μ) (Equiv.piEquivPiSubtypeProd p ν) := by
  ext
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm
variable [DecidableEq ι]
theorem piKVec_split (v : ∀ i, μ i → R) (i) (x) :
    piKVec v x = v i (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKronecker_split (A : ∀ i, Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKVec_update (v : ∀ i, μ i → R) (i w) (x) :
    piKVec (update v i w) x = w (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) := by
  rw [piKVec_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update v i w j) = (fun j : {j // j ≠ i} => v j) from
      funext fun j => update_of_ne j.prop ..]
theorem piKronecker_update (A : ∀ i, Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]
end
section
variable [CommMonoidWithZero R]
theorem piKVec_eq_zero (v : ∀ i, μ i → R) {i} (h : v i = 0) : piKVec v = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h (x i))
theorem piKronecker_eq_zero (A : ∀ i, Matrix (μ i) (ν i) R) {i} (h : A i = 0) :
    piKronecker A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)
theorem piKVec_single [∀ i, DecidableEq (μ i)] (x : ∀ i, μ i) (c : ι → R) :
    piKVec (μ := μ) (fun i => Pi.single (x i) (c i)) = Pi.single x (∏ i, c i) := by
  funext
  simp only [piKVec_apply, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]
@[simp] theorem piKVec_one : piKVec (fun _ => 1 : ∀ i, μ i → R) = 1 := by
  funext
  exact Finset.prod_const_one
theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]
@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]
end
section
variable [CommSemiring R]
def piKVecMulti : MultilinearMap R (fun i => μ i → R) ((∀ i, μ i) → R) where
  toFun := piKVec
  map_update_add' _ _ _ _ := by
    funext
    simp only [Pi.add_apply, piKVec_update, add_mul]
  map_update_smul' _ _ _ _ := by
    funext
    simp only [Pi.smul_apply, piKVec_update, smul_mul_assoc]
theorem piKVecMulti_apply (v : ∀ i, μ i → R) : piKVecMulti v = piKVec v := rfl
def piKroneckerMulti : MultilinearMap R (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i, μ i) (∀ i, ν i) R) where
  toFun := piKronecker
  map_update_add' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _
theorem piKroneckerMulti_apply (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A := rfl
variable [DecidableEq ι]
theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]
theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v
theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))
theorem piKronecker_mul [∀ i, Fintype (ν i)] (A : ∀ i, Matrix (μ i) (ν i) R)
    (B : ∀ i, Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm
variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
def piKroneckerHom : (∀ i, Matrix (μ i) (μ i) R) →*
    Matrix (∀ i, μ i) (∀ i, μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul
theorem piKroneckerHom_apply (A : ∀ i, Matrix (μ i) (μ i) R) :
    piKroneckerHom A = piKronecker A := rfl
theorem piKronecker_pow (A : ∀ i, Matrix (μ i) (μ i) R) (n : ℕ) :
    piKronecker (fun i => A i ^ n) = piKronecker A ^ n :=
  map_pow piKroneckerHom A n
theorem isUnit_piKronecker {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom
end
theorem piKronecker_inv [CommRing R] [DecidableEq ι] [∀ i, Fintype (μ i)]
    [∀ i, DecidableEq (μ i)] {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    piKronecker (fun i => (A i)⁻¹) = (piKronecker A)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← piKronecker_mul, ← piKronecker_one]
  congr 1
  funext i
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA i))
section Tensor
open Module PiTensorProduct
variable [CommSemiring R]
variable {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]
theorem piKVec_repr (b : ∀ i, Basis (μ i) R (M i)) (x : ∀ i, M i) :
    piKVec (fun i => ⇑((b i).repr (x i))) =
      (Basis.piTensorProduct b).repr (PiTensorProduct.tprod R x) := by
  funext
  exact (Basis.piTensorProduct_repr_tprod_apply b x _).symm
theorem piKronecker_toMatrix [DecidableEq ι] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    [∀ i, Finite (ν i)] (b : ∀ i, Basis (μ i) R (M i)) (c : ∀ i, Basis (ν i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    piKronecker (fun i => LinearMap.toMatrix (b i) (c i) (f i)) =
      LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct c)
        (PiTensorProduct.map f) := by
  ext
  simp only [piKronecker_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
variable [∀ i, Finite (μ i)]
def piKVecEquiv :
    (PiTensorProduct R (fun i => μ i → R)) ≃ₗ[R] ((∀ i, μ i) → R) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun R (μ i))).equivFun
theorem piKVecEquiv_tprod (v : ∀ i, μ i → R) :
    piKVecEquiv (PiTensorProduct.tprod R v) = piKVec v := by
  rw [piKVecEquiv, Basis.equivFun_apply]
  funext
  simp only [Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, piKVec_apply]
theorem piKVecEquiv_symm_piKVec (v : ∀ i, μ i → R) :
    piKVecEquiv.symm (piKVec v) = PiTensorProduct.tprod R v := by
  rw [← piKVecEquiv_tprod, LinearEquiv.symm_apply_apply]
variable {E : Type*} [AddCommMonoid E] [Module R E]
def piKVecLift : MultilinearMap R (fun i => μ i → R) E ≃ₗ[R] (((∀ i, μ i) → R) →ₗ[R] E) :=
  PiTensorProduct.lift.trans (piKVecEquiv.arrowCongr (LinearEquiv.refl _ _))
theorem piKVecLift_piKVec (f : MultilinearMap R (fun i => μ i → R) E) (v : ∀ i, μ i → R) :
    piKVecLift f (piKVec v) = f v := by
  change PiTensorProduct.lift f (piKVecEquiv.symm _) = _
  rw [piKVecEquiv_symm_piKVec, PiTensorProduct.lift.tprod]
theorem piKVecLift_symm_apply (f : ((∀ i, μ i) → R) →ₗ[R] E) (v : ∀ i, μ i → R) :
    piKVecLift.symm f v = f (piKVec v) := by
  rw [← piKVecLift_piKVec, LinearEquiv.apply_symm_apply]
theorem piKVec_ext {f g : ((∀ i, μ i) → R) →ₗ[R] E}
    (h : ∀ v, f (piKVec v) = g (piKVec v)) : f = g := by
  apply piKVecLift.symm.injective
  exact MultilinearMap.ext fun v => by rw [piKVecLift_symm_apply, piKVecLift_symm_apply, h]
theorem piKVec_basisFun (x : ∀ i, μ i) :
    piKVec (fun i => Pi.basisFun R _ (x i)) = Pi.basisFun R _ x := by
  classical
  simp [Pi.basisFun_apply, piKVec_single]
theorem span_piKVec :
    Submodule.span R (Set.range (piKVec (μ := μ) (R := R))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun R _).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, piKVec_basisFun x⟩)
theorem piKVec_induction {motive : ((∀ i, μ i) → R) → Prop} (x : (∀ i, μ i) → R)
    (pure : ∀ v, motive (piKVec v))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x)) :
    motive x :=
  Submodule.span_induction (p := fun x _ => motive x)
    (by rintro _ ⟨v, rfl⟩; exact pure v)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (show x ∈ Submodule.span R (Set.range piKVec) by rw [span_piKVec]; trivial)
end Tensor
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Tensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K : Type*}
section binary
variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}
theorem map_kronecker {L : Type*} [Mul K] [Mul L]
    {F : Type*} [FunLike F K L] [MulHomClass F K L]
    (A : Matrix m n K) (B : Matrix p q K) (σ : F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _
theorem sub_kronecker [Ring K] (A A' : Matrix m n K) (B : Matrix p q K) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B :=
  Matrix.ext fun _ _ => sub_mul ..
theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
namespace LowRank
variable [Field K]
theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg
theorem kronecker_sub_kronecker (h : LowRank r (A - A')) (h' : LowRank s (B - B')) :
    LowRank (r * Fintype.card q + Fintype.card n * s) (A ⊗ₖ B - A' ⊗ₖ B') := by
  simpa only [sub_kronecker, kronecker_sub, sub_add_sub_cancel] using
    (h.kronecker (width B)).add ((width A').kronecker h')
end LowRank
namespace Near
variable [NormedField K]
theorem kronecker_right_of_rank (h : Near r e A A') (hB : MatSmall b B) (kB : LowRank s B) :
    Near (r * s) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, hX.kronecker kB, by simpa only [sub_kronecker] using g.kronecker hB⟩
theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩
theorem kronecker_right (h : Near r e A A') (hB : MatSmall b B) :
    Near (r * Fintype.card q) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) :=
  h.kronecker_right_of_rank hB (LowRank.width B)
theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)
theorem kronecker_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (a + f) + 1) (A ⊗ₖ B) (A' ⊗ₖ B') :=
  (h.kronecker_right hB).trans (h'.kronecker_left hA)
theorem kronecker (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (max (a + f) (e + f)) + 2) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.kronecker_sub_kronecker rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.kronecker hB).add (hCs.kronecker hD)
  rw [sub_kronecker, kronecker_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (by simpa only [add_zero] using error_arithmetic a b e f 0)
theorem kronecker_rel {c : ℝ}
    (h : Near (r * Fintype.card n) (a - c) A A')
    (h' : Near (s * Fintype.card q) (b - c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near ((r + s) * Fintype.card (n × q)) (a + b + 2 - c) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  refine (h.kronecker h' hA hB).mono ?_ ?_
  · rw [Fintype.card_prod, Nat.cast_mul]; exact le_of_eq (by ring)
  · rw [max_eq_left (show a - c + (b - c) ≤ a + (b - c) by linarith),
        max_eq_left (show a + (b - c) ≤ a - c + b by linarith)]
    linarith
end Near
end binary
section pi
variable {ι : Type*} [Fintype ι] {m n : ι → Type*}
variable {A B : ∀ i, Matrix (m i) (n i) K} {r a : ι → ℝ}
theorem telescoping {M : ι → Type*} {N : Type*}
    [Semiring K] [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    [∀ i, Module K (M i)] [Module K N]
    (f : MultilinearMap K M N) (A B : ∀ i, M i) :
    ∃ D : ι → ∀ i, M i,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      f A - f B = ∑ i, f (D i) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have := f.map_sub_map_piecewise A B Finset.univ
  rw [Finset.piecewise_univ] at this
  refine ⟨_, ?_, ?_, this⟩
  · intro i; simp
  · intro i j hij; split <;> simp [Ne.symm hij]
theorem piKronecker_telescoping [CommRing K]
    (A B : ∀ i, Matrix (m i) (n i) K) :
    ∃ D : ι → ∀ i, Matrix (m i) (n i) K,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      piKronecker A - piKronecker B = ∑ i, piKronecker (D i) :=
  telescoping piKroneckerMulti A B
section rank
variable [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem rank_piKronecker (A : ∀ i, Matrix (m i) (n i) K) :
    (piKronecker A).rank = ∏ i, (A i).rank := by
  calc
    _ = Fintype.card (∀ i, Fin (A i).rank) := ?_
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (A i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (A i))
    refine (le_rank_iff_op _).mpr ⟨piKronecker L, piKronecker R, ?_⟩
    rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext e)
theorem LowRank.piKronecker (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∏ i, r i) (piKronecker A) := by
  rw [LowRank, rank_piKronecker, Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
open Finset
theorem piKronecker_lowRank_diff (h : ∀ i, LowRank (r i) (A i - B i))
    (hA : ∀ i, LowRank (a i) (A i)) (hB : ∀ i, LowRank (a i) (B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, a j)
      (piKronecker A - piKronecker B) := by
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply LowRank.sum
  intro i
  rw [LowRank, rank_piKronecker, Nat.cast_prod, ← mul_prod_erase _ _ (mem_univ i), hd]
  refine mul_le_mul (h i) ?_ (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (h i).nonneg
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_)
  rcases hd' i j (mem_erase.mp hj).1 with he | he
  · rw [he]; exact hA j
  · rw [he]; exact hB j
theorem piKronecker_lowRank_width (h : ∀ i, LowRank (r i) (A i - B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (piKronecker A - piKronecker B) :=
  piKronecker_lowRank_diff h (fun _ => .width _) (fun _ => .width _)
end rank
open Finset
theorem pi_rank_cost_relative [DecidableEq ι] [∀ i, Fintype (n i)] (r : ι → ℝ) :
    (∑ i, r i * Fintype.card (n i) * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ)) =
      (∑ i, r i) * Fintype.card (∀ i, n i) := by
  rw [sum_mul, Fintype.card_pi, Nat.cast_prod]
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc, mul_prod_erase _ (fun j => (Fintype.card (n j) : ℝ)) hi]
theorem piKronecker_lowRank_rel
    [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (h : ∀ i, LowRank (r i * Fintype.card (n i)) (A i - B i)) :
    LowRank ((∑ i, r i) * Fintype.card (∀ i, n i)) (piKronecker A - piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact piKronecker_lowRank_width h
section small
variable [NormedField K]
theorem MatSmall.piKronecker (h : ∀ i, MatSmall (a i) (A i)) :
    MatSmall (∑ i, a i) (piKronecker A) := by
  intro x y
  rw [piKronecker_apply, norm_prod, Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i _ _)
variable {c : ℝ}
theorem piKronecker_small_diff (h : ∀ i, MatSmall (a i - c) (A i - B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hB : ∀ i, MatSmall (a i) (B i)) :
    MatSmall ((∑ i, a i) - c + log (Fintype.card ι))
      (piKronecker A - piKronecker B) := by
  classical
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply MatSmall.sum
  intro i
  have he : (∑ j, a j) - c = ∑ j, (a j - if j = i then c else 0) := by simp
  rw [he]
  apply MatSmall.piKronecker
  intro j
  by_cases hij : j = i
  · subst j; rw [hd, if_pos rfl]; exact h i
  · rw [if_neg hij, sub_zero]
    rcases hd' i j hij with he | he
    · rw [he]; exact hA j
    · rw [he]; exact hB j
variable [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem Near.piKronecker (h : ∀ i, Near (r i) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  choose C hC kC using (fun i => (h i).corrected)
  refine of_corrected ?_ (piKronecker_lowRank_width kC)
  have e (i) : MatSmall (a i + 1) (C i) := by
    simpa [max_eq_left (sub_le_self (a i) hc)] using (hA i).sub (hC i)
  refine (piKronecker_small_diff (c := c) ?_ ?_ e).mono ?_
  · intro i; exact (hC i).mono (by linarith)
  · intro i; exact (hA i).mono (by linarith)
  · simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : log (Fintype.card ι) ≤ (Fintype.card ι : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    linarith
theorem piKronecker_near_rel (h : ∀ i, Near (r i * Fintype.card (n i)) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near ((∑ i, r i) * Fintype.card (∀ i, n i))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact Near.piKronecker h hA hc
theorem piKronecker_near {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : ∀ i, Near (r i) (-(p + Fintype.card ι * (u + 2))) (A i) (B i))
    (hA : ∀ i, MatSmall u (A i)) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (-p) (piKronecker A) (piKronecker B) := by
  refine (Near.piKronecker (c := p + Fintype.card ι * (u + 2))
    (fun i => (h i).mono le_rfl ?_) hA (by positivity)).mono le_rfl ?_
  · linarith
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
end small
namespace Coord
variable [DecidableEq ι] {p q : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [∀ i, Fintype (p i)] [∀ i, Fintype (q i)]
section
variable [CommSemiring K]
def piKronecker (G : ∀ i, Coord (m i) (n i) K) :
    Coord (∀ i, m i) (∀ i, n i) K := by
  classical
  refine of (MatrixApprox.piKronecker fun i => (G i).mat)
    (MatrixApprox.piKronecker fun i => (G i).inv) ?_ ?_
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker_mat.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Fintype.{_su1} ι] {m : ι → Type _su2} {n : ι → Type _su3} [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : (i : ι) → Fintype.{_su2} (m i)] [inst_3 : (i : ι) → Fintype.{_su3} (n i)] [inst_4 : CommSemiring.{_su0} K] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (m i) (n i) K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su1 _su2, max _su1 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker.{_su0, _su1, _su2, _su3} G)) (OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker.{_su0, _su1, _su2, _su3} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su0} (G i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker_inv.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Fintype.{_su1} ι] {m : ι → Type _su2} {n : ι → Type _su3} [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : (i : ι) → Fintype.{_su2} (m i)] [inst_3 : (i : ι) → Fintype.{_su3} (n i)] [inst_4 : CommSemiring.{_su0} K] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (m i) (n i) K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su1 _su2, max _su1 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker.{_su0, _su1, _su2, _su3} G)) (OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker.{_su0, _su1, _su3, _su2} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su0} (G i)) := by intros; rfl
theorem piKronecker_change (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (p i) (q i) K) (A : ∀ i, Matrix (n i) (q i) K) :
    (piKronecker G).change (piKronecker H) (MatrixApprox.piKronecker A) =
      MatrixApprox.piKronecker (fun i => (G i).change (H i) (A i)) := by
  rw [change, piKronecker_mat, piKronecker_inv, ← piKronecker_mul, ← piKronecker_mul]; rfl
theorem piKronecker_comp (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (n i) (p i) K) :
    piKronecker (fun i => (G i).comp (H i)) = (piKronecker G).comp (piKronecker H) :=
  ext (piKronecker_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
theorem piKronecker_small [NormedField K]
    {G : ∀ i, Coord (m i) (n i) K} (h : ∀ i, (G i).Small (a i)) :
    (piKronecker G).Small (∑ i, a i) :=
  ⟨MatSmall.piKronecker (fun i => (h i).1), MatSmall.piKronecker (fun i => (h i).2)⟩
end Coord
end pi
variable [NormedField K] [IsUltrametricDist K]
  {m n p ι : Type*} {A B : Matrix m n K} {a b : ℝ}
namespace MatSmall
theorem add_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem sub_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A - B) := by rw [sub_eq_add_neg]; exact h.add_ultra h'.neg
theorem finset_sum_ultra {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall a (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k hk => h k hk i j)
theorem sum_ultra [Fintype ι] {A : ι → Matrix m n K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (∑ i, A i) :=
  finset_sum_ultra (fun i _ => h i)
theorem mul_ultra [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A * B) := by
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k _ => norm_mul_le_exp (h i k) (h' k j))
theorem list_prod_ultra [Fintype n] [DecidableEq n] {l : List ι} {A : ι → Matrix n n K}
    (h : ∀ i ∈ l, MatSmall a (A i)) :
    MatSmall (l.length * a) (l.map A).prod := by
  induction l with
  | nil => simp [one]
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_ultra (ih (fun j hj => h j (by simp [hj])))
theorem msteps_ultra {F : Type} [NormedField F] [IsUltrametricDist F]
    {μ : ℕ → Type} [∀ i, Fintype (μ i)] [DecidableEq (μ 0)]
    {A : ∀ i, Matrix (μ (i + 1)) (μ i) F} {a : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ Finset.range k, a i) (MatrixApprox.msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, one]
  | succ k ih =>
    rw [msteps_succ, Finset.sum_range_succ, add_comm _ (a k)]
    exact (h k (by omega)).mul_ultra (ih fun i hi => h i (by omega))
end MatSmall
namespace Near
variable [Fintype n] {r s : ℝ} {C : Matrix m n K}
theorem trans_ultra (h : Near r a A B) (h' : Near s a B C) : Near (r + s) a A C := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  exact ⟨_, hX.add hY, by
    rw [show A - C - (X + Y) = (A - B - X) + (B - C - Y) by abel]; exact e.add_ultra f⟩
theorem sum_ultra [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) a (∑ i, A i) (∑ i, B i) := by
  unfold Near at h
  choose X hX e using h
  exact ⟨_, LowRank.sum hX, by simpa only [Finset.sum_sub_distrib] using MatSmall.sum_ultra e⟩
theorem mul_left_ultra [Fintype m] {L : Matrix p m K}
    (h : Near r a A B) (hL : MatSmall b L) :
    Near r (b + a) (L * A) (L * B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left L, by simpa only [Matrix.mul_sub] using hL.mul_ultra e⟩
theorem mul_right_ultra [Fintype p] {R : Matrix n p K}
    (h : Near r a A B) (hR : MatSmall b R) :
    Near r (a + b) (A * R) (B * R) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right R, by simpa only [Matrix.sub_mul] using e.mul_ultra hR⟩
theorem mul_ultra [Fintype p] {C D : Matrix n p K} {c : ℝ}
    (h : Near r (a - c) A B) (h' : Near s (b - c) C D)
    (hA : MatSmall a A) (hC : MatSmall b C) (hc : 0 ≤ c) :
    Near (r + s) (a + b - c) (A * C) (B * D) := by
  obtain ⟨X, e, hX⟩ := h.corrected
  obtain ⟨Y, f, hY⟩ := h'.corrected
  refine of_corrected ?_ (hX.mul_sub_mul hY)
  have hx : MatSmall a X := by simpa using hA.sub_ultra (e.mono (sub_le_self a hc))
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    ((e.mul_ultra hC).mono (show a - c + b ≤ a + b - c by linarith)).add_ultra
      ((hx.mul_ultra f).mono (by linarith))
end Near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.RankErr ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Fintype
open scoped Kronecker
variable {m n p q K ι : Type*} [Fintype n]
def RankErr [Field K] (e : ℝ) (A B : Matrix m n K) : Prop :=
  LowRank (e * card n) (A - B)
namespace RankErr
section
variable [Field K] {e f : ℝ} {A B B' : Matrix m n K}
theorem low (h : RankErr e A B) : LowRank (e * card n) (A - B) := h
theorem mono (h : RankErr e A B) (hle : e ≤ f) : RankErr f A B :=
  h.low.mono (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
theorem trans (h : RankErr e A B) (h' : RankErr f B B') : RankErr (e + f) A B' := by
  rw [RankErr, add_mul]
  simpa only [sub_add_sub_cancel] using h.low.add h'.low
theorem symm (h : RankErr e A B) : RankErr e B A := by
  rw [RankErr, ← neg_sub]
  exact h.low.neg
theorem refl (A : Matrix m n K) : RankErr 0 A A := by
  rw [RankErr, sub_self, zero_mul]
  exact LowRank.zero
theorem one (A B : Matrix m n K) : RankErr 1 A B := by
  rw [RankErr, one_mul]
  exact LowRank.width _
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = B i j)
    (hle : card {j // P j} ≤ e * (card n : ℝ)) : RankErr e A B :=
  (LowRank.of_cols P fun i j hj => sub_eq_zero.mpr (h i j hj)).mono hle
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = B i j)
    (hle : card {i // P i} ≤ e * (card n : ℝ)) : RankErr e A B :=
  (LowRank.of_rows P fun i j hi => sub_eq_zero.mpr (h i j hi)).mono hle
theorem mul_left [Fintype m] (h : RankErr e A B) (C : Matrix p m K) :
    RankErr e (C * A) (C * B) := by
  rw [RankErr, ← Matrix.mul_sub]
  exact h.low.mul_left C
theorem mul_right_of_card [Fintype p] (h : RankErr e A B) (C : Matrix n p K)
    (hc : card p = card n) :
    RankErr e (A * C) (B * C) := by
  rw [RankErr, ← Matrix.sub_mul, hc]
  exact h.low.mul_right C
theorem mul_right (h : RankErr e A B) (C : Matrix n n K) :
    RankErr e (A * C) (B * C) := h.mul_right_of_card C rfl
theorem mul (h : RankErr e A B) {C D : Matrix n n K} (h' : RankErr f C D) :
    RankErr (e + f) (A * C) (B * D) :=
  (h.mul_right C).trans (h'.mul_left B)
theorem smul (h : RankErr e A B) (c : K) : RankErr e (c • A) (c • B) := by
  rw [RankErr, ← smul_sub]
  exact h.low.smul c
theorem list_prod [DecidableEq n] {l : List ι} {r : ι → ℝ} {A B : ι → Matrix n n K}
    (h : ∀ i ∈ l, RankErr (r i) (A i) (B i)) :
    RankErr (l.map r).sum (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => exact RankErr.refl 1
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (h i (by simp)).mul (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
theorem reindex [Fintype q] (h : RankErr e A B) (u : m ≃ p) (v : n ≃ q) :
    RankErr e (Matrix.reindex u v A) (Matrix.reindex u v B) := by
  rw [RankErr, ← card_congr v]
  exact h.low.reindex u v
theorem change [Fintype m] [Fintype p] [Fintype q] (h : RankErr e A B)
    (G : Coord p m K) (H : Coord q n K) :
    RankErr e (G.change H A) (G.change H B) := by
  rw [RankErr, H.card, ← Coord.change_sub]
  exact h.low.change _ _
theorem change_iff [Fintype m] [Fintype p] [Fintype q] (G : Coord p m K) (H : Coord q n K) :
    RankErr e (G.change H A) (G.change H B) ↔ RankErr e A B :=
  ⟨fun h => by simpa using h.change G.symm H.symm, fun h => h.change G H⟩
section
variable [Fintype m] [Fintype p] [Fintype q] {C D : Matrix p q K}
theorem kronecker (h : RankErr e A B) (h' : RankErr f C D) :
    RankErr (e + f) (A ⊗ₖ C) (B ⊗ₖ D) := by
  rw [RankErr, card_prod, Nat.cast_mul,
    show (e+f) * ((card n : ℝ) * card q) =
      e * card n * card q + card n * (f * card q) from by ring]
  exact h.low.kronecker_sub_kronecker h'.low
theorem kronecker_left (h : RankErr e A B) (C : Matrix p q K) :
    RankErr e (C ⊗ₖ A) (C ⊗ₖ B) := by simpa using (refl C).kronecker h
theorem kronecker_right (h : RankErr e A B) (C : Matrix p q K) :
    RankErr e (A ⊗ₖ C) (B ⊗ₖ C) := by simpa using h.kronecker (refl C)
end
theorem piKronecker [Fintype ι] [DecidableEq ι] {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {A B : ∀ i, Matrix (μ i) (ν i) K} {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) :
    RankErr (∑ i, r i) (piKronecker A) (piKronecker B) :=
  piKronecker_lowRank_rel h
theorem blockDiagonal_avg [Fintype m] [Fintype ι] [DecidableEq ι]
    {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) (hle : ∑ i, r i ≤ e * card ι) :
    RankErr e (blockDiagonal A) (blockDiagonal B) := by
  rw [RankErr, card_prod, Nat.cast_mul, ← Matrix.blockDiagonal_sub]
  apply (LowRank.blockDiagonal (fun i => (h i).low)).mono
  rw [← Finset.sum_mul, mul_comm (card n : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
theorem blockDiagonal [Fintype m] [Fintype ι] [DecidableEq ι]
    {A B : ι → Matrix m n K} (h : ∀ i, RankErr e (A i) (B i)) :
    RankErr e (blockDiagonal A) (blockDiagonal B) :=
  blockDiagonal_avg h (by simp [mul_comm])
end
theorem near [NormedField K] {e : ℝ} {A B : Matrix m n K} (h : RankErr e A B) (a : ℝ) :
    Near (e * card n) a A B :=
  h.low.near a
end RankErr
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Route ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker
variable {m n p q ι κ τ R S : Type*}
def blockAt (A : Matrix (m × κ) (n × ι) R) (j : κ) (i : ι) : Matrix m n R :=
  A.submatrix (fun x => (x, j)) fun y => (y, i)
@[simp] theorem blockAt_apply (A : Matrix (m × κ) (n × ι) R) (j i x y) :
    blockAt A j i x y = A (x,j) (y,i) := rfl
theorem block_ext {A B : Matrix (m × κ) (n × ι) R}
    (h : ∀ j i, blockAt A j i = blockAt B j i) : A = B := by
  ext ⟨x, j⟩ ⟨y, i⟩
  exact congrFun (congrFun (h j i) x) y
theorem blockAt_mul [Fintype n] [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix (m × κ) (n × ι) R) (B : Matrix (n × ι) (p × τ) R) (j l) :
    blockAt (A * B) j l = ∑ i, blockAt A j i * blockAt B i l := by
  ext x y
  simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]
section Def
variable [Zero R] [DecidableEq κ] (f : ι → κ) (A : ι → Matrix m n R)
def route : Matrix (m × κ) (n × ι) R :=
  .of fun a b => if a.2 = f b.2 then A b.2 a.1 b.1 else 0
theorem route_apply (a b) :
    route f A a b = if a.2 = f b.2 then A b.2 a.1 b.1 else 0 := rfl
theorem blockAt_route (j i) :
    blockAt (route f A) j i = if j = f i then A i else 0 := by
  ext
  rw [blockAt_apply, route_apply]
  split_ifs <;> rfl
theorem route_id (B : κ → Matrix m n R) : route id B = blockDiagonal B := by
  ext ⟨x,j⟩ ⟨y,i⟩
  simp [route_apply, blockDiagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl
theorem blockAt_blockDiagonal (B : κ → Matrix m n R) (j i) :
    blockAt (blockDiagonal B) j i = if j = i then B i else 0 := by
  rw [← route_id]
  exact blockAt_route ..
theorem route_one [One R] [DecidableEq m] :
    route id (fun _ : κ => (1 : Matrix m m R)) = 1 := by
  rw [route_id]
  exact blockDiagonal_one
theorem map_route [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S] (φ : F) :
    (route f A).map φ = route f (fun i => (A i).map φ) := by
  ext
  simp [route_apply, apply_ite ⇑φ]
end Def
section Mul
variable [NonUnitalNonAssocSemiring R] [Fintype κ] [Fintype m] [DecidableEq κ]
variable (f : ι → κ) (A : ι → Matrix m n R)
theorem blockAt_mul_route (B : Matrix (p × τ) (m × κ) R) (l i) :
    blockAt (B * route f A) l i = blockAt B l (f i) * A i := by
  rw [blockAt_mul, Finset.sum_eq_single (f i)]
  · rw [blockAt_route, if_pos rfl]
  · intro j _ hj
    rw [blockAt_route, if_neg hj, Matrix.mul_zero]
  · simp
theorem route_mul [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R) :
    route g B * route f A = route (g ∘ f) (fun i => B (f i) * A i) := by
  refine block_ext fun l i => ?_
  rw [blockAt_mul_route, blockAt_route, blockAt_route, Function.comp_apply]
  split_ifs
  · rfl
  · exact Matrix.zero_mul _
theorem blockAt_mul_blockDiagonal (B : Matrix (p × τ) (m × κ) R) (A : κ → Matrix m n R) (l j) :
    blockAt (B * blockDiagonal A) l j = blockAt B l j * A j := by
  rw [← route_id]
  exact blockAt_mul_route ..
theorem blockAt_blockDiagonal_mul (A : κ → Matrix p m R) (B : Matrix (m × κ) (n × ι) R) (j i) :
    blockAt (blockDiagonal A * B) j i = A j * blockAt B j i := by
  rw [blockAt_mul, Finset.sum_eq_single j]
  · rw [blockAt_blockDiagonal, if_pos rfl]
  · intro k _ hk
    rw [blockAt_blockDiagonal, if_neg (Ne.symm hk), Matrix.zero_mul]
  · simp
theorem blockDiagonal_mul_route (B : κ → Matrix p m R) :
    blockDiagonal B * route f A = route f (fun i => B (f i) * A i) := by
  rw [← route_id, route_mul, Function.id_comp]
theorem route_mul_blockDiagonal [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R)
    (A : κ → Matrix m n R) :
    route g B * blockDiagonal A = route g (fun j => B j * A j) := by
  rw [← route_id, route_mul, Function.comp_id]
  rfl
end Mul
section BlockCoord
variable [Semiring R] [DecidableEq κ] [DecidableEq ι]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype κ] [Fintype ι]
  (G : κ → Coord p m R) (H : ι → Coord q n R)
theorem blockAt_blockDiagonal_change (A : Matrix (m × κ) (n × ι) R) (j i) :
    blockAt ((Coord.blockDiagonal G).change (Coord.blockDiagonal H) A) j i =
      (G j).change (H i) (blockAt A j i) := by
  rw [Coord.change, Coord.blockDiagonal_mat, Coord.blockDiagonal_inv]
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul]
  rfl
theorem blockDiagonal_change_route (f : ι → κ) (A : ι → Matrix m n R) :
    (Coord.blockDiagonal G).change (Coord.blockDiagonal H) (route f A) =
      route f (fun i => (G (f i)).change (H i) (A i)) := by
  rw [Coord.change, Coord.blockDiagonal_mat, Coord.blockDiagonal_inv,
    blockDiagonal_mul_route, route_mul_blockDiagonal]
  rfl
theorem blockDiagonal_symm :
    (Coord.blockDiagonal G).symm = Coord.blockDiagonal (fun j => (G j).symm) := rfl
end BlockCoord
section Error
variable [Field R] [Fintype m] [Fintype n] [Fintype ι] [DecidableEq κ]
    {A B : ι → Matrix m n R} {e : ℝ}
theorem RankErr.route_avg (f : ι → κ) {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) (hle : ∑ i, r i ≤ e * Fintype.card ι) :
    RankErr e (route f A) (route f B) := by
  classical
  have hm := (RankErr.blockDiagonal_avg h hle).mul_left
    (route f (fun _ => (1 : Matrix m m R)))
  simpa only [route_mul_blockDiagonal, Matrix.one_mul] using hm
theorem RankErr.route (f : ι → κ) (h : ∀ i, RankErr e (A i) (B i)) :
    RankErr e (route f A) (route f B) :=
  RankErr.route_avg f h (by simp [mul_comm])
theorem route_good (f : ι → κ) {d : ℝ}
    (good : ι → Prop) [DecidablePred good]
    (hle : Fintype.card {i // ¬ good i} ≤ d * (Fintype.card ι : ℝ))
    (he : 0 ≤ e) (h : ∀ i, good i → RankErr e (A i) (B i)) :
    RankErr (d + e) (route f A) (route f B) := by
  refine RankErr.route_avg f (r := fun i => (if ¬ good i then (1 : ℝ) else 0) + e) ?_ ?_
  · intro i
    by_cases hi : good i
    · simpa [hi] using h i hi
    · rw [if_pos hi]
      exact (RankErr.one _ _).mono (le_add_of_nonneg_right he)
  · rw [Finset.sum_add_distrib, ← Finset.sum_filter, add_mul]
    apply add_le_add _ (by simp [mul_comm])
    simpa [Fintype.card_subtype] using hle
end Error
theorem MatSmall.route [NormedAddCommGroup R] [DecidableEq κ]
    {a : ℝ} {A : ι → Matrix m n R}
    (h : ∀ i, MatSmall a (A i)) (f : ι → κ) :
    MatSmall a (route f A) := by
  intro x y
  rw [route_apply]
  split_ifs
  · exact h _ _ _
  · simpa using Real.exp_nonneg a
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Weyl ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Matrix MatrixApprox
open scoped Kronecker
structure Layout where
  n : ℕ
  [pos : NeZero n]
  V : Type
  T : Type
  Row : Type
  Col : Type
  Pad : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finT : Fintype T]
  [decT : DecidableEq T]
  [finRow : Fintype Row]
  [decRow : DecidableEq Row]
  [finCol : Fintype Col]
  [decCol : DecidableEq Col]
  [finPad : Fintype Pad]
  [decPad : DecidableEq Pad]
  [nePad : Nonempty Pad]
  d : ℕ
  m : ℕ
  [mpos : NeZero m]
namespace Layout
noncomputable instance _inst_6ce7_pos_1 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout), NeZero.{0} self.n := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.pos
noncomputable instance _inst_6ce7_finV_2 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finV
noncomputable instance _inst_6ce7_decV_3 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decV
noncomputable instance _inst_6ce7_finT_4 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.T := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finT
noncomputable instance _inst_6ce7_decT_5 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.T := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decT
noncomputable instance _inst_6ce7_finRow_6 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.Row := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finRow
noncomputable instance _inst_6ce7_decRow_7 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.Row := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decRow
noncomputable instance _inst_6ce7_finCol_8 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.Col := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finCol
noncomputable instance _inst_6ce7_decCol_9 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.Col := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decCol
noncomputable instance _inst_6ce7_finPad_10 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.Pad := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finPad
noncomputable instance _inst_6ce7_decPad_11 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.Pad := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decPad
noncomputable instance _inst_6ce7_nePad_12 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout), Nonempty.{1} self.Pad := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.nePad
noncomputable instance _inst_6ce7_mpos_13 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout), NeZero.{0} self.m := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.mpos
variable (L : Layout)
abbrev Cell := L.Col × L.Row
abbrev Axis := L.Col × L.V
abbrev Lens := L.Row × L.T
abbrev Zn := ZMod L.n
abbrev XDir (R : Type*) := Matrix L.Lens L.V R
abbrev YDir (R : Type*) := Matrix L.V L.Col R
abbrev ZDir (R : Type*) := Matrix L.Lens L.Col R
abbrev Shear (R : Type*) := Matrix L.Row L.V R
abbrev XY := L.XDir L.Zn × L.YDir L.Zn
abbrev book : Book := { σ := L.Axis, τ := L.Cell, d := L.d, m := L.m }
abbrev Leaf := L.book.Leaf
abbrev PadAll := L.Cell → L.Pad
abbrev Reg := L.Leaf × L.PadAll
abbrev Shell (H : Type) := L.XY × H
abbrev State (H : Type) := L.Reg × L.Shell H
set_option synthInstance.maxSize 1024 in
instance _inst_dec_state (H : Type) [DecidableEq H] : DecidableEq (L.State H) := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_fin_state (H : Type) [Fintype H] : Fintype (L.State H) := inferInstance
abbrev PadRule (R : Type*) := (L.T → L.Zn) → Matrix L.Pad L.Pad R
variable {H : Type} {R S : Type*}
def cell (z : L.ZDir R) (c : L.Cell) : L.T → R :=
  fun i => z (c.2, i) c.1
def padAll [CommMonoid R] (p : L.PadRule R) (z : L.ZDir L.Zn) :
    Matrix L.PadAll L.PadAll R :=
  piKronecker fun c => p (L.cell z c)
structure PadRep [Semiring R] (p : L.PadRule R) : Prop where
  zero : p 0 = 1
  add (x y) : p (x + y) = p x * p y
section Blocks
variable [CommSemiring R] [CommSemiring S]
def hBlock (a : Matrix L.V L.V R) : Matrix L.Reg L.Reg R :=
  L.book.H (1 ⊗ₖ a) ⊗ₖ 1
def xBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (r : L.Shear R) :
    Matrix L.Reg L.Reg R :=
  L.book.X (1 ⊗ₖ r) ⊗ₖ L.padAll p z
def yBlock (v : L.YDir R) : Matrix L.Reg L.Reg R :=
  L.book.Y v.vec ⊗ₖ 1
def zBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (w : Matrix L.Row L.Col R) :
    Matrix L.Reg L.Reg R :=
  L.book.Z w.vec ⊗ₖ L.padAll p z
lemma padAll_zero {p : L.PadRule R} (hp : L.PadRep p) :
    L.padAll p 0 = 1 := by
  change piKronecker (fun _ : L.Cell => p 0) = _
  rw [hp.zero, piKronecker_one]
lemma padAll_add {p : L.PadRule R} (hp : L.PadRep p) (z z' : L.ZDir L.Zn) :
    L.padAll p (z + z') = L.padAll p z * L.padAll p z' := by
  change piKronecker (fun i => p (L.cell z i + L.cell z' i)) = _
  simp_rw [hp.add]
  rw [piKronecker_mul]
  rfl
lemma map_padAll (p : L.PadRule R) (z) (φ : R →+* S) :
    (L.padAll p z).map φ = L.padAll (fun a => (p a).map φ) z :=
  (piKronecker_map _ φ).symm
variable (a a' : Matrix L.V L.V R) (v v' : L.YDir R)
variable (p : L.PadRule R) (z z' : L.ZDir L.Zn)
variable (r r' : L.Shear R) (w w' : Matrix L.Row L.Col R)
lemma map_hBlock (φ : R →+* S) :
    (L.hBlock a).map φ = L.hBlock (a.map φ) := by
  simp [hBlock, map_kronecker, Book.map_H]
lemma map_xBlock (φ : R →+* S) :
    (L.xBlock p z r).map φ = L.xBlock (fun a => (p a).map φ) z (r.map φ) := by
  simp [xBlock, map_kronecker, Book.map_X, map_padAll]
lemma map_yBlock (φ : R →+* S) :
    (L.yBlock v).map φ = L.yBlock (v.map φ) := by
  simp [yBlock, map_kronecker, Book.map_Y, vec_map]
@[simp] lemma hBlock_one :
    L.hBlock (1 : Matrix _ _ R) = 1 := by simp [hBlock]
lemma hBlock_mul :
    L.hBlock a * L.hBlock a' = L.hBlock (a * a') := by
  simp [hBlock, ← mul_kronecker_mul, Book.H_mul]
@[simp] lemma yBlock_zero :
    L.yBlock (0 : L.YDir R) = 1 := by simp [yBlock]
lemma yBlock_mul :
    L.yBlock v * L.yBlock v' = L.yBlock (v + v') := by
  simp [yBlock, ← mul_kronecker_mul, Book.Y_mul]
lemma xBlock_hBlock :
    L.xBlock p z r * L.hBlock a = L.hBlock a * L.xBlock p z (r * a) := by
  simp [xBlock, hBlock, ← mul_kronecker_mul, Book.X_H]
lemma hBlock_yBlock :
    L.hBlock a * L.yBlock v = L.yBlock (a * v) * L.hBlock a := by
  simp [hBlock, yBlock, ← mul_kronecker_mul, Book.H_Y, ← vec_mul_eq_mulVec]
variable {p} (hp : L.PadRep p)
include hp
lemma xBlock_zero : L.xBlock p 0 0 = 1 := by
  simp [xBlock, L.padAll_zero hp]
lemma zBlock_zero : L.zBlock p 0 0 = 1 := by
  simp [zBlock, L.padAll_zero hp]
lemma xBlock_mul :
    L.xBlock p z r * L.xBlock p z' r' = L.xBlock p (z + z') (r + r') := by
  simp [xBlock, ← mul_kronecker_mul, Book.X_mul, L.padAll_add hp, kronecker_add]
lemma zBlock_mul :
    L.zBlock p z w * L.zBlock p z' w' = L.zBlock p (z + z') (w + w') := by
  simp [zBlock, ← mul_kronecker_mul, Book.Z_mul, L.padAll_add hp]
lemma xBlock_yBlock :
    L.xBlock p (z + z') r * L.yBlock v =
      L.yBlock v * L.xBlock p z r * L.zBlock p z' (r * v) := by
  simp [xBlock, yBlock, zBlock, ← mul_kronecker_mul, Book.X_Y, L.padAll_add hp,
    ← vec_mul_eq_mulVec]
lemma zBlock_xBlock :
    L.zBlock p z w * L.xBlock p z' r = L.xBlock p z' r * L.zBlock p z w := by
  simp [zBlock, xBlock, ← mul_kronecker_mul, Book.Z_X, ← L.padAll_add hp, add_comm]
end Blocks
def advX (dx : H → L.XDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1 + dx s.2, s.1.2), s.2)
  invFun s := ((s.1.1 - dx s.2, s.1.2), s.2)
  left_inv s := by simp
  right_inv s := by simp
def advY (dy : H → L.YDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1, s.1.2 + dy s.2), s.2)
  invFun s := ((s.1.1, s.1.2 - dy s.2), s.2)
  left_inv s := by simp
  right_inv s := by simp
def advH (σ : Equiv.Perm H) : Equiv.Perm (L.Shell H) :=
  Equiv.prodCongr (.refl L.XY) σ
@[simp] lemma advX_apply (dx : H → L.XDir L.Zn) (s) :
    L.advX dx s = ((s.1.1 + dx s.2, s.1.2), s.2) := rfl
@[simp] lemma advY_apply (dy : H → L.YDir L.Zn) (s) :
    L.advY dy s = ((s.1.1, s.1.2 + dy s.2), s.2) := rfl
@[simp] lemma advH_apply (σ : Equiv.Perm H) (s) :
    L.advH σ s = (s.1, σ s.2) := rfl
section
variable [DecidableEq H] [CommSemiring R] [CommSemiring S]
variable (p : L.PadRule R) (dx : H → L.XDir L.Zn) (dy : H → L.YDir L.Zn)
  (r : L.Shear R) (v : L.YDir R)
def rawX : Matrix (L.State H) (L.State H) R :=
  route (L.advX dx) fun s => L.xBlock p (dx s.2 * s.1.2) r
def rawY : Matrix (L.State H) (L.State H) R :=
  route (L.advY dy) fun _ => L.yBlock v
lemma map_rawX (φ : R →+* S) :
    (L.rawX p dx r).map φ = L.rawX (fun a => (p a).map φ) dx (r.map φ) := by
  simp [rawX, map_route, map_xBlock]
lemma map_rawY (φ : R →+* S) :
    (L.rawY dy v).map φ = L.rawY dy (v.map φ) := by
  simp [rawY, map_route, map_yBlock]
end
section Inflate
def inflateEquiv (H : Type) : ((H × L.Leaf) × (L.XY × L.PadAll)) ≃ L.State H where
  toFun := fun ((h, k), (xy, j)) => ((k, j), (xy, h))
  invFun := fun ((k, j), (xy, h)) => ((h, k), (xy, j))
  left_inv _ := rfl
  right_inv _ := rfl
def inflate [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R) :
    Matrix (L.State H) (L.State H) R :=
  reindex (L.inflateEquiv H) (L.inflateEquiv H) (a ⊗ₖ 1)
variable [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R)
lemma inflate_apply (t s : L.State H) :
    L.inflate a t s =
      if t.2.1 = s.2.1 ∧ t.1.2 = s.1.2 then
        a (t.2.2, t.1.1) (s.2.2, s.1.1) else 0 := by
  change a (t.2.2,t.1.1) (s.2.2,s.1.1) * (1 : Matrix _ _ R) (t.2.1, t.1.2) (s.2.1, s.1.2) = _
  simp [one_apply]
lemma map_inflate [Semiring S] (φ : R →+* S) :
    (L.inflate a).map φ = L.inflate (a.map φ) := by
  rw [inflate, map_reindex, map_kronecker]
  simp [inflate]
end Inflate
open Fintype in
lemma near_inflate [NormedField R] [Fintype H]
    {a b : Matrix (H × L.Leaf) (H × L.Leaf) R} {r e : ℝ}
    (h : Near (r * card (H × L.Leaf)) e a b) :
    Near (r * card (L.State H)) e (L.inflate a) (L.inflate b) := by
  rw [inflate, inflate, ← card_congr (L.inflateEquiv H), card_prod, Nat.cast_mul, ← mul_assoc]
  rw [← add_zero e]
  exact (h.kronecker_right MatSmall.one).reindex _ _
lemma small_inflate [NormedField R]
    {a : Matrix (H × L.Leaf) (H × L.Leaf) R} {u : ℝ}
    (h : MatSmall u a) :
    MatSmall u (L.inflate a) := by
  rw [inflate, ← add_zero u]
  exact (h.kronecker MatSmall.one).reindex _ _
section Sense
variable {α : Type}
def sense [Zero R] (ℓ : L.T → R) : Matrix L.Row L.Lens R :=
  .of fun i j => if i = j.1 then ℓ j.2 else 0
lemma sense_mul [Semiring R] (ℓ : L.T → R) (a : Matrix L.Lens α R) (i j) :
    (L.sense ℓ * a) i j = ℓ ⬝ᵥ fun t => a (i,t) j := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp [sense, dotProduct]
def repeatRows [CommSemiring R] (r : GL L.T R) : GL L.Lens R where
  val := 1 ⊗ₖ r.val
  inv := 1 ⊗ₖ r⁻¹.val
  val_inv := by simp [← mul_kronecker_mul]
  inv_val := by simp [← mul_kronecker_mul]
lemma cell_repeatRows [CommSemiring R] (r : GL L.T R) (z : L.ZDir R) (c : L.Cell) :
    L.cell ((L.repeatRows r).val * z) c = r.val *ᵥ L.cell z c := by
  ext i
  change ((((1 : Matrix L.Row L.Row R) ⊗ₖ r.val) * z) (c.2,i) c.1) = _
  simp [mul_apply, Fintype.sum_prod_type, one_apply, mulVec, dotProduct, cell]
end Sense
structure System where
  C : GL L.V ℂ
  ℓ : L.T → ℂ
  twist : GL L.T L.Zn
  p : L.PadRule ℂ
  padRep : L.PadRep p
namespace System
variable {L} (S : System L)
def turn := L.repeatRows S.twist
variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)
def lin : Matrix L.V L.V ℂ := S.C.val * (Matrix.map a.val (Int.castRingHom ℂ)) * S.C⁻¹.val
def shear : L.Shear ℂ := L.sense S.ℓ * (Matrix.map x (Int.castRingHom ℂ)) * S.C⁻¹.val
def liftY := S.C.val * (Matrix.map y (Int.castRingHom ℂ))
def liftZ := L.sense S.ℓ * (Matrix.map z (Int.castRingHom ℂ))
def dx (x : L.XDir ℤ) (f : GL L.V L.Zn) : L.XDir L.Zn :=
  S.turn.val * (Matrix.map x (Int.castRingHom L.Zn)) * f.val
def HB := L.hBlock (S.lin a)
def XB (u : L.YDir L.Zn) :=
  L.xBlock S.p (S.turn.val * (Matrix.map x (Int.castRingHom L.Zn)) * u) (S.shear x)
def YB := L.yBlock (S.liftY y)
def ZB := L.zBlock S.p (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))) (S.liftZ z)
lemma lin_one : S.lin 1 = 1 := by simp [lin]
lemma lin_mul : S.lin (a * b) = S.lin a * S.lin b := by
  simp [lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
lemma shear_mul : S.shear (x * a.val) = S.shear x * S.lin a := by
  simp [shear, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
lemma liftY_mul : S.liftY (a.val * y) = S.lin a * S.liftY y := by
  simp [liftY, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
lemma liftZ_mul : S.liftZ (x * y) = S.shear x * S.liftY y := by
  simp [liftZ, shear, liftY, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
@[simp] lemma HB_one : S.HB 1 = 1 := by simp [HB, lin_one]
lemma HB_mul : S.HB a * S.HB b = S.HB (a * b) := by
  rw [HB, HB, HB, hBlock_mul, lin_mul]
@[simp] lemma YB_zero : S.YB 0 = 1 := by simp [YB, liftY]
lemma YB_mul : S.YB y * S.YB y' = S.YB (y + y') := by
  simp [YB, liftY, yBlock_mul, Matrix.map_add, Matrix.mul_add]
@[simp] lemma ZB_zero : S.ZB 0 = 1 := by simp [ZB, liftZ, L.zBlock_zero S.padRep]
lemma ZB_mul : S.ZB z * S.ZB z' = S.ZB (z + z') := by
  simp [ZB, liftZ, zBlock_mul, Matrix.map_add, Matrix.mul_add, S.padRep]
variable (u : L.YDir L.Zn)
@[simp] lemma XB_zero : S.XB 0 u = 1 := by simp [XB, shear, L.xBlock_zero S.padRep]
lemma XB_mul : S.XB x u * S.XB x' u = S.XB (x + x') u := by
  simp [XB, shear, Matrix.map_add, Matrix.mul_add, Matrix.add_mul, xBlock_mul, S.padRep]
lemma XB_YB :
    S.XB x (u + (Matrix.map y (Int.castRingHom L.Zn))) * S.YB y =
      S.YB y * S.XB x u * S.ZB (x * y) := by
  unfold XB YB ZB
  rw [Matrix.mul_add, Matrix.map_mul, liftZ_mul]
  rw [← Matrix.mul_assoc S.turn.val _ ((Matrix.map y (Int.castRingHom L.Zn)))]
  apply xBlock_yBlock
  exact S.padRep
lemma ZB_XB : S.ZB z * S.XB x u = S.XB x u * S.ZB z := by
  apply zBlock_xBlock
  exact S.padRep
lemma XB_HB :
    S.XB x ((Matrix.map a.val (Int.castRingHom L.Zn)) * u) * S.HB a = S.HB a * S.XB (x * a.val) u := by
  unfold XB HB
  rw [xBlock_hBlock, Matrix.map_mul, shear_mul]
  simp only [Matrix.mul_assoc]
lemma HB_YB :
    S.HB a * S.YB y = S.YB (a.val * y) * S.HB a := by
  unfold HB YB
  rw [hBlock_yBlock, liftY_mul]
end System
def dy (f : GL L.V L.Zn) (y : L.YDir ℤ) :=
  f⁻¹.val * (Matrix.map y (Int.castRingHom L.Zn))
def permY (F : H → GL L.V L.Zn) (y : L.YDir ℤ) :=
  L.advY fun h => L.dy (F h) y
namespace System
variable {L} (S : System L) (F : H → GL L.V L.Zn)
variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)
def permX :=
  L.advX fun h => S.dx x (F h)
variable [DecidableEq H]
def X : Matrix (L.State H) (L.State H) ℂ :=
  L.rawX S.p (fun h => S.dx x (F h)) (S.shear x)
def Y : Matrix (L.State H) (L.State H) ℂ :=
  L.rawY (fun h => L.dy (F h) y) (S.liftY y)
def Z (H : Type) [DecidableEq H] (z : L.ZDir ℤ) : Matrix (L.State H) (L.State H) ℂ :=
  blockDiagonal fun _ => S.ZB z
def refH (g : Equiv.Perm H) : Matrix (L.State H) (L.State H) ℂ :=
  route (L.advH g) fun _ => S.HB a
lemma X_eq :
    S.X F x = route (S.permX F x) fun s =>
      S.XB x ((F s.2).val * s.1.2) := by
  simp only [X, rawX, permX, XB, dx, Matrix.mul_assoc]
lemma Y_eq :
    S.Y F y = route (L.permY F y) fun _ => S.YB y := rfl
@[simp] lemma X_zero : S.X F 0 = 1 := by
  have h : (S.permX F 0 : L.Shell H → _) = id := funext fun s => by simp [permX, dx]
  simp only [X_eq, h, XB_zero, route_one]
@[simp] lemma Y_zero : S.Y F 0 = 1 := by
  have h : (L.permY F 0 : L.Shell H → _) = id := funext fun s => by simp [permY, dy]
  simp only [Y_eq, h, YB_zero, route_one]
@[simp] lemma Z_zero : S.Z H 0 = 1 := by
  unfold Z; simp only [ZB_zero]
  exact blockDiagonal_one
@[simp] lemma refH_one : S.refH 1 (1 : Equiv.Perm H) = 1 := by
  unfold refH
  simp only [HB_one]
  exact route_one
variable [Fintype H]
lemma Z_mul : S.Z H z * S.Z H z' = S.Z H (z + z') := by
  rw [Z, Z, ← blockDiagonal_mul, Z]
  exact congrArg blockDiagonal (funext fun _ => S.ZB_mul z z')
lemma refH_mul (g g' : Equiv.Perm H) :
    S.refH a g * S.refH b g' = S.refH (a * b) (g * g') := by
  simp only [refH, route_mul, HB_mul]
  rfl
lemma X_mul : S.X F x * S.X F x' = S.X F (x + x') := by
  rw [X_eq, X_eq, route_mul, X_eq]
  have e : S.permX F x ∘ S.permX F x' = S.permX F (x + x') := by
    funext s
    simp [permX, dx, Matrix.map_add, Matrix.add_mul, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]
  exact congrArg _ (funext fun _ => S.XB_mul ..)
lemma Y_mul : S.Y F y * S.Y F y' = S.Y F (y + y') := by
  rw [Y_eq, Y_eq, route_mul, Y_eq, YB_mul]
  have e : L.permY F y ∘ L.permY F y' = L.permY F (y + y') := by
    funext s
    simp [permY, dy, Matrix.map_add, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]
lemma X_Y :
    S.X F x * S.Y F y = S.Y F y * S.X F x * S.Z H (x * y) := by
  rw [X_eq, Y_eq, route_mul, route_mul, Z, route_mul_blockDiagonal,
    show S.permX F x ∘ L.permY F y = L.permY F y ∘ S.permX F x from rfl]
  refine congrArg _ (funext fun s => ?_)
  change S.XB x ((F s.2).val * (s.1.2 + ((F s.2)⁻¹.val * (Matrix.map y (Int.castRingHom L.Zn))))) * _ = _
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, XB_YB]
lemma commutator :
    S.X F (-x) * S.Y F (-y) * (S.X F x * S.Y F y) = S.Z H (x * y) := by
  rw [S.X_Y F x y, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (S.Y F (-y)), Y_mul, neg_add_cancel, Y_zero, Matrix.mul_one,
    X_mul, neg_add_cancel, X_zero, Matrix.one_mul]
lemma refH_Y (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = (Matrix.map a.val (Int.castRingHom L.Zn)) * (F i).val) :
    S.refH a g * S.Y F y = S.Y F (a.val * y) * S.refH a g := by
  rw [Y_eq, Y_eq, refH, route_mul, route_mul, HB_YB]
  suffices L.advH g ∘ L.permY F y = L.permY F (a.val * y) ∘ L.advH g by rw [this]
  funext s
  suffices L.dy (F s.2) y = L.dy (F (g s.2)) (a.val * y) by
    simp only [Function.comp_apply, permY, advY_apply, advH_apply, this]
  rw [dy, dy, Matrix.map_mul]
  have e : (Matrix.map a.val (Int.castRingHom L.Zn)) = (F (g s.2)).val * (F s.2)⁻¹.val := by
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (F (g s.2))⁻¹.val, Units.inv_mul, Matrix.one_mul]
lemma refH_Y_inv (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = (Matrix.map a.val (Int.castRingHom L.Zn)) * (F i).val) :
    S.refH a g * S.Y F y * S.refH a⁻¹ g⁻¹ = S.Y F (a.val * y) := by
  rw [S.refH_Y F a y g h, Matrix.mul_assoc, refH_mul,
    mul_inv_cancel, mul_inv_cancel, refH_one, Matrix.mul_one]
end System
namespace System
variable {L} (S : System L)
variable (c : Matrix H H ℂ) (a : H → H → GL L.V ℤ)
def bare : Matrix (H × L.Leaf) (H × L.Leaf) ℂ :=
  .of fun j i => c j.1 i.1 * L.book.H (1 ⊗ₖ S.lin (a j.1 i.1)) j.2 i.2
def wire := L.inflate (S.bare c a)
lemma blockAt_wire (t s : L.Shell H) :
    blockAt (S.wire c a) t s =
      if t.1 = s.1 then c t.2 s.2 • S.HB (a t.2 s.2) else 0 := by
  ext ⟨j,u⟩ ⟨i,v⟩
  rw [blockAt_apply, wire, inflate_apply]
  by_cases he : t.1 = s.1
  · rw [if_pos he]
    simp [bare, HB, hBlock, he, one_apply]
  · rw [if_neg he]
    simp [he]
lemma refH_wire [DecidableEq H] (g : Equiv.Perm H) (a : GL L.V ℤ) :
    S.refH a g = S.wire (basisMap ℂ g) (fun _ _ => a) := by
  refine block_ext ?_
  rintro ⟨xy',h'⟩ ⟨xy,h⟩
  rw [refH, blockAt_route, blockAt_wire]
  simp [basisMap_apply, ite_smul, ite_and]
end System
end Layout
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open Finset Matrix Polynomial
open MatrixApprox
variable {ι R K : Type*} {n : ℕ}
section Vander
variable [CommSemiring R] (z : ι → R)
def vander (n : ℕ) (z : ι → R) : Matrix ι (Fin n) R :=
  .of fun i j => z i ^ (j : ℕ)
theorem vander_apply (i : ι) (j : Fin n) : vander n z i j = z i ^ (j : ℕ) := rfl
theorem vander_mulVec_coeff {p : R[X]} (hp : p.natDegree < n) :
    vander n z *ᵥ (fun j => p.coeff j) = fun i => p.eval (z i) := by
  ext i
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
  simp only [mulVec, dotProduct, vander_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _
end Vander
theorem vander_eq_rectVandermonde [CommRing R] (n : ℕ) (z : ι → R) :
    vander n z = rectVandermonde z 1 n := by
  ext; simp [vander_apply, rectVandermonde_apply]
theorem vander_eq_vandermonde [CommRing R] (z : Fin n → R) :
    vander n z = vandermonde z := rfl
section Interp
variable [Field K] [Fintype ι] {z : ι → K}
open Classical in
def lagrange (n : ℕ) (z : ι → K) : Matrix (Fin n) ι K :=
  .of fun j i => (Lagrange.basis univ z i).coeff j
theorem lagrange_apply [DecidableEq ι] (j : Fin n) (i : ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j := by
  unfold lagrange
  rw [of_apply]
  congr!
theorem vander_mul_lagrange_of_le [DecidableEq ι] (hc : Fintype.card ι ≤ n)
    (hz : Function.Injective z) :
    vander n z * lagrange n z = 1 := by
  ext i j
  simp only [Matrix.mul_apply, lagrange_apply, Matrix.one_apply]
  have hd : (Lagrange.basis univ z j).natDegree < n := by
    rw [Lagrange.natDegree_basis hz.injOn (mem_univ j), card_univ]
    exact (Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨j⟩).ne').trans_le hc
  refine (congrFun (vander_mulVec_coeff z hd) i).trans ?_
  split
  · subst j
    exact Lagrange.eval_basis_self hz.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm ‹_›) (mem_univ i)
theorem lagrange_mulVec [DecidableEq ι] (r : ι → K) :
    lagrange n z *ᵥ r = fun j : Fin n => (Lagrange.interpolate univ z r).coeff j := by
  ext j
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    mulVec, dotProduct, lagrange_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _
theorem lagrange_mulVec_eval (hz : Function.Injective z)
    {p : K[X]} (hp : p.degree < Fintype.card ι) :
    lagrange n z *ᵥ (fun i => p.eval (z i)) = fun j : Fin n => p.coeff j := by
  classical
  simp only [lagrange_mulVec, ← Lagrange.eq_interpolate hz.injOn (by rwa [card_univ])]
theorem lagrange_mul_vander_of_le [DecidableEq (Fin n)] (hc : n ≤ Fintype.card ι)
    (hz : Function.Injective z) :
    lagrange n z * vander n z = 1 := by
  ext i j
  have hd : (X ^ (j : ℕ) : K[X]).degree < Fintype.card ι := by
    rw [degree_X_pow]
    exact_mod_cast j.isLt.trans_le hc
  simpa only [mulVec, dotProduct, eval_X_pow, coeff_X_pow, Matrix.mul_apply, vander_apply,
    Matrix.one_apply, Fin.val_inj] using congrFun (lagrange_mulVec_eval (n := n) hz hd) i
def vanderCoord (hc : Fintype.card ι = n) (hz : Function.Injective z) :
    Coord ι (Fin n) K where
  mat := vander n z
  inv := lagrange n z
  mat_inv := vander_mul_lagrange_of_le hc.le hz
  inv_mat := lagrange_mul_vander_of_le hc.ge hz
end Interp
theorem vandermonde_inv_eq_lagrange [Field K] {z : Fin n → K}
    (hz : Function.Injective z) : (vandermonde z)⁻¹ = lagrange n z :=
  inv_eq_right_inv (vander_mul_lagrange_of_le (Fintype.card_fin n).le hz)
section Abv
variable [Field K] {v : AbsoluteValue K ℝ} {c : ℝ}
  (hsub : ∀ x y, v (x - y) ≤ c * max (v x) (v y))
include hsub
private theorem c_nonneg : 0 ≤ c := by
  have : 1 ≤ c := by simpa using hsub 1 0
  exact zero_le_one.trans this
private theorem bound_divisor_mul (x y : K) {p : K[X]} {M : ℝ}
    (hp : ∀ k, v (p.coeff k) ≤ M) (k : ℕ) :
    v ((Lagrange.basisDivisor x y * p).coeff k)
      ≤ ((v (x - y))⁻¹ * c * max 1 (v y)) * M := by
  rw [Lagrange.basisDivisor, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul,
    map_mul, map_inv₀, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (v.nonneg _))
  refine (hsub _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (c_nonneg hsub)
  have hM := (v.nonneg _).trans (hp k)
  rw [max_mul_of_nonneg _ _ hM, one_mul, map_mul]
  refine max_le_max ?_ (mul_le_mul_of_nonneg_left (hp k) (v.nonneg _))
  cases k with
  | zero => simpa using hM
  | succ k => rw [coeff_X_mul]; exact hp k
theorem abv_basis_coeff [DecidableEq ι] (s : Finset ι) (z : ι → K) (i : ι) (k : ℕ) :
    v ((Lagrange.basis s z i).coeff k) ≤
      ∏ p ∈ s.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  unfold Lagrange.basis
  induction s.erase i using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact bound_divisor_mul hsub _ _ ih _
theorem abv_lagrange [Fintype ι] [DecidableEq ι] (z : ι → K) (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤
      ∏ p ∈ univ.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  rw [lagrange_apply]
  exact abv_basis_coeff hsub _ _ _ _
open Real (exp)
theorem abv_lagrange_le_exp [Fintype ι] {z : ι → K} {C h b : ℝ}
    (hc : c ≤ exp C)
    (hh : 0 ≤ h) (hv : ∀ i, v (z i) ≤ exp h)
    (hs : ∀ i i', i ≠ i' → exp (-b) ≤ v (z i - z i'))
    (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤ exp ((Fintype.card ι - 1 : ℝ) * (C + h + b)) := by
  classical
  refine (abv_lagrange hsub z j i).trans ?_
  have hcard : (Fintype.card ι - 1 : ℝ) = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [hcard, Real.exp_nat_mul, ← prod_const]
  have c0 := c_nonneg hsub
  apply prod_le_prod
  · exact fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (v.nonneg _)) c0) (by positivity)
  intro p hpi
  have hb : (v (z i - z p))⁻¹ ≤ exp b := by
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (hs i p (mem_erase.mp hpi).1.symm)
  rw [add_comm _ b, ← add_assoc, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hb hc c0 (by positivity))
    (max_le (Real.one_le_exp hh) (hv p)) (by positivity) (by positivity)
end Abv
open Real (exp)
section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}
theorem small_vander (hh : 0 ≤ h) (hv : ∀ i, ‖z i‖ ≤ exp h) :
    MatSmall (n * h) (vander n z) := by
  intro i j
  rw [vander_apply, norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hv i) _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hh) j.isLt.le)
structure Tame (h : ℝ) (z : ι → K) : Prop where
  nonneg : 0 ≤ h
  norm_le (i : ι) : ‖z i‖ ≤ exp h
  sep (i i' : ι) : i ≠ i' → exp (-h) ≤ ‖z i - z i'‖
theorem Tame.injective (hz : Tame h z) : Function.Injective z := by
  intro i i' he
  by_contra hne
  have := (Real.exp_pos _).trans_le (hz.sep _ _ hne)
  simp [he] at this
theorem Tame.mono (hz : Tame h z) {h' : ℝ} (le : h ≤ h') : Tame h' z where
  nonneg := hz.nonneg.trans le
  norm_le i := (hz.norm_le i).trans (Real.exp_le_exp.mpr le)
  sep i j hij := (Real.exp_le_exp.mpr (neg_le_neg le)).trans (hz.sep i j hij)
theorem Tame.small_vander (hz : Tame h z) :
    MatSmall (n * h) (vander n z) :=
  Grid.small_vander hz.nonneg hz.norm_le
variable [Fintype ι]
theorem Tame.small_lagrange (hz : Tame h z) :
    MatSmall (Fintype.card ι * (2 * h + 1)) (lagrange n z) := by
  have hsub : ∀ x y : K, ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hc : 2 ≤ exp 1 := (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1)
  intro j i
  refine (abv_lagrange_le_exp (v := NormedField.toAbsoluteValue K) hsub hc hz.nonneg
    hz.norm_le hz.sep j i).trans (Real.exp_le_exp.mpr ?_)
  linarith [hz.nonneg]
theorem Tame.small_coord (hz : Tame h z) (hc : Fintype.card ι = n) :
    (vanderCoord hc hz.injective).Small (n * (2 * h + 1)) := by
  subst n
  refine ⟨fun i j => (hz.small_vander i j).trans (Real.exp_le_exp.mpr ?_), hz.small_lagrange⟩
  exact mul_le_mul_of_nonneg_left (by linarith [hz.nonneg]) (by positivity)
theorem small_vandermonde_inv {z : Fin n → K} (hz : Tame h z) :
    MatSmall (n * (2 * h + 1)) (vandermonde z)⁻¹ := by
  rw [vandermonde_inv_eq_lagrange hz.injective]
  exact (hz.small_coord (Fintype.card_fin n)).2
end Norm
end OAI.NumberTheory.Transcendence.Grid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Disk ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open Matrix MatrixApprox
open scoped Kronecker
variable {m : ℕ}
def shift {R : Type*} [CommSemiring R] (m : ℕ) (z : R) :=
  (translateMat m m z)ᵀ
theorem shift_apply {R : Type*} [CommSemiring R] (z : R) (i j : Fin m) :
    shift m z i j = i.val.choose j.val * z ^ (i.val - j.val) :=
  translateMat_apply ..
theorem shift_pow {R : Type*} [CommSemiring R] (z x : R) (i : Fin m) :
    ∑ j, shift m z i j * x ^ j.val = (x + z) ^ i.val := by
  have h := congrFun (congrFun (translateMat_mul (ℓ := m) (show m ≤ m from le_rfl) x z)
    (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin m)) i
  simp only [mul_apply, translateMat_apply, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero] at h
  simpa [shift_apply, mul_comm] using h
structure Disk (m : ℕ) (Pad Label : Type*) [DecidableEq Pad] [Fintype Label] where
  tag : Label → Pad
  val : Label → ℂ
  card (i : Pad) : Fintype.card {x // tag x = i} = m
  separates {x y} : tag x = tag y → val x = val y → x = y
namespace Disk
variable {Pad Label : Type*} [DecidableEq Pad] [Fintype Label] (D : Disk m Pad Label)
abbrev Fiber (i : Pad) := {x // D.tag x = i}
abbrev node (i : Pad) : D.Fiber i → ℂ := D.val ∘ Subtype.val
theorem injective (i : Pad) : Function.Injective (D.node i) :=
  fun x y e => Subtype.ext (D.separates (x.property.trans y.property.symm) e)
def fiberCoord (i : Pad) : Coord (Fin m) (D.Fiber i) ℂ :=
  (vanderCoord (D.card i) (D.injective i)).transpose
variable [Fintype Pad]
def coord : Coord (Fin m × Pad) Label ℂ :=
  (Coord.blockDiagonal' D.fiberCoord).reindex
    ((Equiv.sigmaEquivProd Pad _).trans (.prodComm ..))
    (Equiv.sigmaFiberEquiv D.tag)
theorem coord_apply (u : Fin m × Pad) (x : Label) :
    D.coord.mat u x = if u.2 = D.tag x then D.val x ^ u.1.val else 0 := by
  rcases u with ⟨j,i⟩
  change blockDiagonal' (fun i => (D.fiberCoord i).mat) ⟨i,j⟩ ⟨D.tag x, ⟨x, rfl⟩⟩ =
    if i = D.tag x then _ else _
  split_ifs with h
  · subst i
    rw [blockDiagonal'_apply_eq]; rfl
  · rw [blockDiagonal'_apply, dif_neg h]
theorem small {h : ℝ} (ht : ∀ i, Tame h (D.node i)) :
    D.coord.Small (m * (2 * h + 1)) := by
  apply Coord.Small.reindex
  exact Coord.blockDiagonal'_small fun i => ((ht i).small_coord (D.card i)).transpose
theorem action_col (z : ℂ) (A : Matrix Pad Pad ℂ) (x : Label) (u : Fin m × Pad) :
    ((shift m z ⊗ₖ A) * D.coord.mat) u x =
      (D.val x + z) ^ u.1.val * A u.2 (D.tag x) := by
  rw [mul_apply, Fintype.sum_prod_type, ← shift_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [coord_apply]
  ring
theorem rankErr_weight [DecidableEq Label] (z : ℂ)
    (σ : Pad → Pad) (w : Pad → ℂ) (move : Label → Label)
    (good : Label → Prop) [DecidablePred good]
    (htag : ∀ x, good x → D.tag (move x) = σ (D.tag x))
    (hval : ∀ x, good x → D.val (move x) = D.val x + z)
    {ε : ℝ} (hle : Fintype.card {x // ¬ good x} ≤ ε * (Fintype.card Label : ℝ)) :
    RankErr ε (D.coord.symm.change D.coord.symm
        (shift m z ⊗ₖ (basisMap ℂ σ * diagonal w)))
      (basisMap ℂ move * diagonal (w ∘ D.tag)) := by
  have h : RankErr ε ((shift m z ⊗ₖ (basisMap ℂ σ * diagonal w)) * D.coord.mat)
      (D.coord.mat * (basisMap ℂ move * diagonal (w ∘ D.tag))) := by
    refine RankErr.of_cols (fun x => ¬ good x) (fun u x hx => ?_) hle
    have hg := not_not.mp hx
    rw [D.action_col, ← Matrix.mul_assoc, mul_basisMap,
      mul_diagonal, mul_diagonal, basisMap_apply, submatrix_apply, id_eq, D.coord_apply,
      htag x hg, hval x hg]
    split_ifs <;> simp
  have h' := h.mul_left D.coord.inv
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc D.coord.inv D.coord.mat, Coord.inv_mat,
    Matrix.one_mul] at h'
  exact h'
theorem rankErr (z : ℂ)
    (σ : Pad → Pad) (move : Label → Label)
    (good : Label → Prop) [DecidablePred good]
    (htag : ∀ x, good x → D.tag (move x) = σ (D.tag x))
    (hval : ∀ x, good x → D.val (move x) = D.val x + z)
    {ε : ℝ} (hle : Fintype.card {x // ¬ good x} ≤ ε * (Fintype.card Label : ℝ)) :
    RankErr ε (D.coord.symm.change D.coord.symm (shift m z ⊗ₖ basisMap ℂ σ))
      (basisMap ℂ move) := by
  classical
  have h := D.rankErr_weight z σ (fun _ => 1) move good htag hval hle
  simp only [Function.comp_def, diagonal_one, Matrix.mul_one] at h
  exact h
end Disk
end OAI.NumberTheory.Transcendence.Grid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Grid ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Matrix MatrixApprox Fintype
open scoped Kronecker
lemma Book.rank_waste (b : Book)
    {A B : Matrix b.Leaf b.Leaf ℂ}
    (h : ∀ i j, b.Good i → A i j = B i j) :
    RankErr b.waste A B := by
  refine RankErr.of_rows (fun i => ¬ b.Good i) (by simpa only [not_not] using h) ?_
  rw [Book.waste, div_mul_cancel₀ _ (by positivity)]
lemma Book.rank_Z (b : Book) (w : b.τ → ℂ) :
    RankErr b.waste (b.Z w)
      (1 ⊗ₖ piKronecker (fun i => Grid.shift b.m (w i))) := by
  refine b.rank_waste (fun i j hi => ?_)
  simp [b.Z_good _ hi, piKronecker_apply, Grid.shift_apply]
namespace Layout
variable (L : Layout)
abbrev Line := Fin L.m × L.Pad
abbrev Model (D : Type) := L.book.Lower × (L.Cell → D)
def joinReg : L.Model L.Line ≃ L.Reg where
  toFun := fun (a,x) => ((a,fun c => (x c).1),fun c => (x c).2)
  invFun := fun ((a,n),p) => (a,fun c => (n c,p c))
  left_inv _ := rfl
  right_inv _ := rfl
variable {D : Type}
def onCells (a : L.Cell → Matrix D D ℂ) : Matrix (L.Model D) (L.Model D) ℂ :=
  1 ⊗ₖ piKronecker a
lemma onCells_apply (a : L.Cell → Matrix D D ℂ) (i j) :
    L.onCells a i j = if i.1 = j.1 then ∏ c, a c (i.2 c) (j.2 c) else 0 := by
  simp [onCells, one_apply, piKronecker_apply]
lemma onCells_diagonal [DecidableEq D] (w : L.Cell → D → ℂ) :
    L.onCells (fun c => diagonal (w c)) = diagonal (fun i => ∏ c, w c (i.2 c)) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [onCells_apply, diagonal_apply, Finset.prod_ite_zero, ← funext_iff, ite_and]
variable [Fintype D] (g : Coord L.Line D ℂ)
def modelGrid : Coord (L.Model L.Line) (L.Model D) ℂ :=
  (Coord.refl ℂ _).kronecker (Coord.piKronecker fun _ => g)
def grid : Coord L.Reg (L.Model D) ℂ :=
  (L.modelGrid g).reindex L.joinReg (.refl _)
lemma grid_small {e : ℝ} (h : g.Small e) :
    (L.grid g).Small (card L.Cell * e) := by
  have hp := Coord.piKronecker_small (fun _ : L.Cell => h)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  rw [grid, modelGrid, ← zero_add (_ * _)]
  exact (Coord.refl_small.kronecker hp).reindex _ _
lemma grid_symm :
    (L.grid g).symm =
      ((Coord.refl ℂ _).kronecker
        (Coord.piKronecker fun _ : L.Cell => g.symm)).reindex (.refl _) L.joinReg := rfl
lemma grid_decode (a : L.Cell → Matrix L.Line L.Line ℂ) :
    (L.grid g).symm.change (L.grid g).symm (reindex L.joinReg L.joinReg (L.onCells a)) =
      L.onCells fun c => g.symm.change g.symm (a c) := by
  rw [grid_symm, Coord.reindex_change, reindex_refl_refl, onCells, Coord.kronecker_change,
    Coord.refl_change, Coord.piKronecker_change, onCells]
namespace System
variable {L} (S : L.System)
def step (v : L.T → ℤ) : Matrix L.Line L.Line ℂ :=
  Grid.shift L.m (S.ℓ ⬝ᵥ fun i => v i) ⊗ₖ S.p (S.twist.val *ᵥ fun i => v i)
variable (z : L.ZDir ℤ)
lemma step_cell (c : L.Cell) :
    S.step (L.cell z c) =
      Grid.shift L.m ((S.liftZ z).vec c) ⊗ₖ
        S.p (L.cell (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))) c) := by
  rw [step, turn, cell_repeatRows]
  have h : (S.liftZ z).vec c = S.ℓ ⬝ᵥ fun i => (L.cell z c i : ℤ) :=
    L.sense_mul _ _ _ _
  rw [h]
  rfl
lemma ZB_rank :
    RankErr L.book.waste (S.ZB z)
      (reindex L.joinReg L.joinReg (L.onCells fun c => S.step (L.cell z c))) := by
  rw [ZB, zBlock]
  have hr := (L.book.rank_Z (S.liftZ z).vec).kronecker_right
    (L.padAll S.p (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))))
  refine (congrArg (RankErr _ _) ?_).mp hr
  ext ⟨⟨a,n⟩,p⟩ ⟨⟨b,m⟩,q⟩
  simp [padAll, piKronecker_apply, onCells, joinReg, step_cell,
    Finset.prod_mul_distrib, mul_assoc]
lemma decode_ZB (e : ℝ) {w : L.Cell → Matrix D D ℂ}
    (h : ∀ c, RankErr e (g.symm.change g.symm (S.step (L.cell z c))) (w c)) :
    RankErr (L.book.waste + card L.Cell * e)
      ((L.grid g).symm.change (L.grid g).symm (S.ZB z)) (L.onCells w) := by
  refine ((S.ZB_rank z).change _ _).trans ?_
  rw [grid_decode]
  have hp := RankErr.piKronecker h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  exact hp.kronecker_left _
end System
def refBasis (H : Type) [DecidableEq H] [Fintype H] :
    Coord (L.State H) (L.Model D × L.Shell H) ℂ :=
  Coord.blockDiagonal fun _ => L.grid g
variable (H : Type) [DecidableEq H] [Fintype H]
lemma refBasis_small {e : ℝ} (h : g.Small e) :
    (L.refBasis g H).Small (card L.Cell * e) :=
  Coord.blockDiagonal_small fun _ => L.grid_small g h
namespace System
variable {L}
lemma decode_Z (S : L.System) (z : L.ZDir ℤ) (e : ℝ)
    {w : L.Cell → Matrix D D ℂ}
    (h : ∀ c, RankErr e (g.symm.change g.symm (S.step (L.cell z c))) (w c)) :
    RankErr (L.book.waste + card L.Cell * e)
      ((L.refBasis g H).symm.change (L.refBasis g H).symm (S.Z H z))
      (blockDiagonal fun _ => L.onCells w) := by
  rw [refBasis, blockDiagonal_symm, Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => S.decode_ZB g z e h
end System
end Layout
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Carry ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Carry
open Fintype
variable {X ι : Type*} {n : ℕ}
def low (q : ℕ) (a : ZMod n) : ℤ := (a.val : ℤ) % q
theorem low_nonneg {q : ℕ} (hq : 0 < q) (a : ZMod n) : 0 ≤ low q a :=
  Int.emod_nonneg _ (by omega)
theorem low_lt {q : ℕ} (hq : 0 < q) (a : ZMod n) : low q a < q :=
  Int.emod_lt_of_pos _ (by omega)
variable [NeZero n]
theorem low_self (a : ZMod n) : low n a = a.val :=
  Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.val_lt)
private def score (q : ℕ) (a : ZMod n) : ℤ :=
  2 * a.val + low q a
private theorem gap {m d : ℤ} (hd : -m < d) (hv : m ∣ d) : d = 0 ∨ m ≤ d := by
  rcases lt_trichotomy d 0 with h | h | h
  · have := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hv)
    omega
  · exact .inl h
  · exact .inr (Int.le_of_dvd h hv)
private theorem score_bound {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (a b : ZMod n) {d : ℤ} (hd : 0 ≤ d) (he : a + d = b) :
    (if low q a + d = low q b then (0 : ℤ) else q) ≤
      3 * d + score q a - score q b := by
  unfold score
  have dv : (n : ℤ) ∣ (a.val : ℤ) + d - b.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [he]
  have hb := b.val_lt
  have hb' := low_lt hq b
  have ha := low_nonneg hq a
  rcases gap (by omega) dv with h|h
  · have dv' : (q : ℤ) ∣ low q a + d - low q b := by
      rw [show low q a + d - low q b =
        (b.val - low q b) - (a.val - low q a) by omega]
      exact dvd_sub Int.dvd_self_sub_emod Int.dvd_self_sub_emod
    rcases gap (by omega) dv' with g|g <;> split_ifs <;> omega
  · split_ifs <;> omega
private def bias (q : ℕ) (a : ZMod n) (d : ℤ) :=
  if 0 ≤ d then score q a else -(score q a)
private theorem bias_bound {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (a b : ZMod n) (d : ℤ) (he : a + d = b) :
    (if low q a + d = low q b then (0 : ℤ) else q) ≤
      3 * |d| + bias q a d - bias q b d := by
  by_cases hd : 0 ≤ d
  · simpa [bias, hd, abs_of_nonneg hd] using score_bound hq hqn a b hd he
  · rw [abs_of_neg (not_le.mp hd), bias, bias, if_neg hd, if_neg hd]
    have := score_bound hq hqn b a (d := -d) (by omega) (by rw [← he]; simp)
    split_ifs at * <;> omega
variable [Fintype X]
theorem one (π : Equiv.Perm X) (a : X → ZMod n) (d : X → ℤ)
    (hπ : ∀ x, a (π x) = a x + d x) (hδ : ∀ x, d (π x) = d x)
    {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    {r : ℝ} (hd : ∀ x, 3 * |(d x : ℝ)| ≤ r * q) :
    (card {x // low q (a x) + d x ≠ low q (a (π x))} : ℝ) ≤ r * card X := by
  let b x : ℝ := bias q (a x) (d x)
  have h x : ((if low q (a x) + d x ≠ low q (a (π x)) then 1 else 0) : ℝ) * q ≤
      r * q + b x - b (π x) := by
    refine le_trans ?_ (sub_le_sub_right (add_le_add_left (hd x) (b x)) (b (π x)))
    simp only [b, hδ, ne_eq, ite_not, ite_mul, zero_mul, one_mul]
    exact_mod_cast bias_bound hq hqn (a x) _ _ (hπ x).symm
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Equiv.sum_comp π b,
    Finset.sum_add_distrib, add_sub_cancel_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_left_comm (card X : ℝ), ← mul_assoc] at hs
  rw [← Finset.sum_filter] at hs
  simpa [card_subtype] using
    le_of_mul_le_mul_right hs (by positivity)
theorem many [Fintype ι] (π : Equiv.Perm X) (a : X → ι → ZMod n) (d : X → ι → ℤ)
    (hπ : ∀ x i, a (π x) i = a x i + d x i) (hδ : ∀ x, d (π x) = d x)
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) (hqn : ∀ i, q i ≤ n)
    {r : ℝ} (hd : ∀ x i, 3 * |(d x i : ℝ)| ≤ r * q i)
    {P : X → Prop} [DecidablePred P]
    (hP : ∀ x, (∀ i, low (q i) (a (π x) i) = low (q i) (a x i) + d x i) → P x) :
    (card {x // ¬ P x} : ℝ) ≤ card ι * r * card X := by
  let Bad i := {x // low (q i) (a x i) + d x i ≠ low (q i) (a (π x) i)}
  have hb i : (card (Bad i) : ℝ) ≤ r * card X :=
    one π _ _ (fun x => hπ x i) (fun x => congrFun (hδ x) i)
      (hq i) (hqn i) (fun x => hd x i)
  have hs (x : {x // ¬ P x}) : ∃ y : Σ i, Bad i, y.2.val = x.val := by
    have ht := mt (hP x) x.property
    push Not at ht
    obtain ⟨i, hi⟩ := ht
    exact ⟨⟨i, x, Ne.symm hi⟩, rfl⟩
  choose f hf using hs
  have hf' : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hf, ← hf, he]
  refine (Nat.cast_le.mpr (card_le_of_injective f hf')).trans ?_
  rw [Fintype.card_sigma, Nat.cast_sum]
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
theorem many_full [Fintype ι] (π : Equiv.Perm X) (a : X → ι → ZMod n) (d : X → ι → ℤ)
    (hπ : ∀ x i, a (π x) i = a x i + d x i) (hδ : ∀ x, d (π x) = d x)
    {r : ℝ} (hd : ∀ x i, 3 * |(d x i : ℝ)| ≤ r * n)
    {P : X → Prop} [DecidablePred P]
    (hP : ∀ x, (∀ i, ((a (π x) i).val : ℤ) = (a x i).val + d x i) → P x) :
    (card {x // ¬ P x} : ℝ) ≤ card ι * r * card X :=
  many π a d hπ hδ (fun _ => n) (fun _ => NeZero.pos _) (fun _ => le_rfl) hd
    (by simpa only [low_self])
end OAI.NumberTheory.Transcendence.Carry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Tile ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Layout
open Matrix MatrixApprox Fintype
structure Chart (L : Layout) (H : Type) where
  tile : H → GL L.V ℤ
  F : H → GL L.V L.Zn
  q : L.V → ℕ
  positive : ∀ i, 0 < q i
  upper : ∀ i, q i ≤ L.n
namespace Chart
variable {L : Layout} {H : Type} (C : L.Chart H) (S : L.System)
def center (h : H) :=
  GeneralLinearGroup.map (Int.castRingHom L.Zn) (C.tile h)⁻¹ * C.F h
lemma center_val (h) :
    (C.center h).val = (Matrix.map (C.tile h)⁻¹.val (Int.castRingHom L.Zn)) * (C.F h).val := rfl
lemma center_inv_val (h) :
    (C.center h)⁻¹.val = (C.F h)⁻¹.val * (Matrix.map (C.tile h).val (Int.castRingHom L.Zn)) := by
  rw [center, _root_.mul_inv_rev, map_inv, inv_inv]
  rfl
variable (s : L.Shell H)
def yLoc : L.YDir L.Zn := (C.center s.2).val * s.1.2
def lo : L.YDir ℤ :=
  .of fun i j => Carry.low (C.q i) (C.yLoc s i j)
def hi : L.YDir L.Zn := C.yLoc s - (Matrix.map (C.lo s) (Int.castRingHom L.Zn))
def xLoc : L.XDir L.Zn := S.turn⁻¹.val * s.1.1 * (C.center s.2)⁻¹.val
def repX : L.XDir ℤ := (C.xLoc S s).map fun z => (z.val : ℤ)
lemma lo_lt (i j) : (C.lo s i j).natAbs < C.q i := by
  have := Carry.low_lt (C.positive i) (C.yLoc s i j)
  have := Carry.low_nonneg (C.positive i) (C.yLoc s i j)
  rw [lo, of_apply]
  omega
lemma hi_add_lo :
    C.hi s + (Matrix.map (C.lo s) (Int.castRingHom L.Zn)) = C.yLoc s := sub_add_cancel ..
def here : Coord L.Reg L.Reg ℂ :=
  .ofRightInv
    (S.HB (C.tile s.2) * (S.YB (C.lo s) * S.XB (C.repX S s) (C.hi s)))
    (S.XB (-C.repX S s) (C.hi s) * (S.YB (-C.lo s) * S.HB (C.tile s.2)⁻¹)) (by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (S.XB _ _), System.XB_mul,
        add_neg_cancel, System.XB_zero, Matrix.one_mul,
        ← Matrix.mul_assoc (S.YB _), System.YB_mul, add_neg_cancel, System.YB_zero,
        Matrix.one_mul, System.HB_mul, mul_inv_cancel, System.HB_one])
lemma here_mat :
    (C.here S s).mat =
      S.HB (C.tile s.2) * (S.YB (C.lo s) * S.XB (C.repX S s) (C.hi s)) := rfl
lemma here_inv :
    (C.here S s).inv =
      S.XB (-C.repX S s) (C.hi s) * (S.YB (-C.lo s) * S.HB (C.tile s.2)⁻¹) := rfl
def edge (j i : H) := C.tile j * (C.tile i)⁻¹
private lemma undo {t : L.Shell H} {a b}
    (e : a * (C.here S s).mat = (C.here S t).mat * b) :
    (C.here S t).symm.change (C.here S s).symm a = b := by
  symm
  rw [← Coord.change_eq_iff, Coord.change_eq_iff_comm]
  exact e.symm
lemma here_edge (t : L.Shell H) (hs : t.1 = s.1) (hc : C.center t.2 = C.center s.2) :
    (C.here S t).symm.change (C.here S s).symm (S.HB (C.edge t.2 s.2)) = 1 := by
  apply undo
  rw [here_mat, here_mat, ← Matrix.mul_assoc, System.HB_mul, edge,
    inv_mul_cancel_right, Matrix.mul_one]
  simp only [hi, lo, yLoc, repX, xLoc, hs, hc]
variable (y : L.YDir ℤ)
def yStep (h : H) := (C.tile h)⁻¹.val * y
lemma yLoc_permY :
    C.yLoc (L.permY C.F y s) = C.yLoc s + (Matrix.map (C.yStep y s.2) (Int.castRingHom L.Zn)) := by
  simp [yLoc, permY, dy, yStep, center_val, Matrix.mul_add, Matrix.map_mul,
    Matrix.mul_assoc, -Int.coe_castRingHom]
abbrev GoodY (y : L.YDir ℤ) (s : L.Shell H) :=
  C.lo (L.permY C.F y s) = C.lo s + C.yStep y s.2
lemma badY_count [Fintype H] {r : ℝ}
    (hr : ∀ h i j, 3 * |(C.yStep y h i j : ℝ)| ≤ r * C.q i) :
    (card {s // ¬ C.GoodY y s} : ℝ) ≤ card L.Axis * r * card (L.Shell H) := by
  refine Carry.many (L.permY C.F y) (fun s => (C.yLoc s).vec) (fun s => (C.yStep y s.2).vec)
    ?_ (fun _ => rfl) (fun i => C.q i.2) (fun _ => C.positive _) (fun _ => C.upper _)
    (fun _ _ => hr ..) ?_
  · intro s i
    rw [yLoc_permY]
    rfl
  · intro s hs
    exact Matrix.ext fun i j => hs (j,i)
lemma here_Y (hs : C.GoodY y s) :
    (C.here S (L.permY C.F y s)).symm.change (C.here S s).symm (S.YB y) = 1 := by
  have hhi : C.hi (L.permY C.F y s) = C.hi s := by
    rw [hi, yLoc_permY, hs, Matrix.map_add, add_sub_add_right_eq_sub, hi]
    exact _root_.map_add _
  have e : S.YB y * S.HB (C.tile s.2) = S.HB (C.tile s.2) * S.YB (C.yStep y s.2) := by
    rw [System.HB_YB, yStep, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  apply undo
  rw [here_mat, here_mat, hhi, hs, Matrix.mul_one, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
    ← Matrix.mul_assoc (S.YB _), System.YB_mul, add_comm]
  rfl
variable (x : L.XDir ℤ)
def xStep (h : H) := x * (C.tile h).val
lemma xLoc_permX :
    C.xLoc S (S.permX C.F x s) = C.xLoc S s + (Matrix.map (C.xStep x s.2) (Int.castRingHom L.Zn)) := by
  simp only [xLoc, center_inv_val]
  simp [System.permX, System.dx, xStep, Matrix.mul_add, Matrix.add_mul,
    Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
abbrev GoodX (x : L.XDir ℤ) (s : L.Shell H) :=
  C.repX S (S.permX C.F x s) = C.repX S s + C.xStep x s.2
lemma badX_count [Fintype H] {r : ℝ}
    (hr : ∀ h i j, 3 * |(C.xStep x h i j : ℝ)| ≤ r * L.n) :
    (card {s // ¬ C.GoodX S x s} : ℝ) ≤ card (L.V × L.Lens) * r * card (L.Shell H) := by
  refine Carry.many_full (S.permX C.F x) (fun s => (C.xLoc S s).vec)
    (fun s => (C.xStep x s.2).vec) ?_ (fun _ => rfl) (fun _ _ => hr ..) ?_
  · intro s i
    rw [xLoc_permX]
    rfl
  · intro s hs
    exact Matrix.ext fun i j => hs (j,i)
def kick (x : L.XDir ℤ) (s : L.Shell H) := C.xStep x s.2 * C.lo s
lemma here_X (hs : C.GoodX S x s) :
    (C.here S (S.permX C.F x s)).symm.change (C.here S s).symm
      (S.XB x ((C.F s.2).val * s.1.2)) = S.ZB (C.kick x s) := by
  have e : (C.F s.2).val * s.1.2 =
      (Matrix.map (C.tile s.2).val (Int.castRingHom L.Zn)) * (C.hi s + (Matrix.map (C.lo s) (Int.castRingHom L.Zn))) := by
    rw [hi_add_lo, yLoc, center_val, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.map_mul, Units.mul_inv]
    simp
  apply undo
  rw [here_mat, here_mat, hs, e, ← Matrix.mul_assoc, System.XB_HB, Matrix.mul_assoc,
    ← Matrix.mul_assoc (S.XB _ _), System.XB_YB]
  simp only [Matrix.mul_assoc]
  rw [System.ZB_XB, ← Matrix.mul_assoc (S.XB _ _), System.XB_mul, add_comm]
  rw [← Matrix.mul_assoc x]
  rfl
variable [Fintype H] [DecidableEq H]
variable {M : Type} [Fintype M] [DecidableEq M] (g : Coord L.Reg M ℂ)
def basis : Coord (L.State H) (M × L.Shell H) ℂ :=
  Coord.blockDiagonal fun t => (C.here S t).comp g
lemma decode_Y {r : ℝ} (hr : ∀ h i j, 3 * |(C.yStep y h i j : ℝ)| ≤ r * C.q i) :
    RankErr (card L.Axis * r)
      ((C.basis S g).symm.change (C.basis S g).symm (S.Y C.F y))
      (route (L.permY C.F y) (fun _ => 1)) := by
  rw [basis, blockDiagonal_symm, System.Y_eq, blockDiagonal_change_route, ← add_zero (_ * r)]
  refine route_good _ _ (C.badY_count y hr) le_rfl (fun t ht => ?_)
  rw [Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change,
    C.here_Y S t y ht, Coord.change_one]
  exact RankErr.refl _
omit [DecidableEq M] in
lemma decode_X {r e : ℝ} (hr : ∀ h i j, 3 * |(C.xStep x h i j : ℝ)| ≤ r * L.n)
    (he : 0 ≤ e) {w : L.Shell H → Matrix M M ℂ}
    (hw : ∀ s, RankErr e (g.symm.change g.symm (S.ZB (C.kick x s))) (w s)) :
    RankErr (card (L.V × L.Lens) * r + e)
      ((C.basis S g).symm.change (C.basis S g).symm (S.X C.F x))
      (route (S.permX C.F x) w) := by
  rw [basis, blockDiagonal_symm, System.X_eq, blockDiagonal_change_route]
  refine route_good _ _ (C.badX_count S x hr) he (fun t ht => ?_)
  rw [Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change, C.here_X S t x ht]
  exact hw t
lemma decode_wire (c : Matrix H H ℂ)
    (hc : ∀ j i, c j i ≠ 0 → C.center j = C.center i) :
    (C.basis S g).symm.change (C.basis S g).symm (S.wire c C.edge) =
      (.of fun (b,t) (a,s) => if t.1 = s.1 ∧ b = a then c t.2 s.2 else 0) := by
  refine block_ext fun t s => ?_
  rw [basis, blockDiagonal_symm, blockAt_blockDiagonal_change, System.blockAt_wire]
  by_cases he : t.1 = s.1
  · rw [if_pos he]
    by_cases h : c t.2 s.2 = 0
    · rw [h, zero_smul, Coord.change_zero]
      ext
      simp [h]
    · rw [Coord.change_smul, Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change,
        C.here_edge S s t he (hc _ _ h), Coord.change_one]
      ext
      simp [he, one_apply]
  · rw [if_neg he, Coord.change_zero]
    ext
    simp [he]
end Chart
end OAI.NumberTheory.Transcendence.Exponential.Lift.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Config ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Layout
open Matrix
structure Config where
  B : Board
  valid : B.Valid
  large : Real.exp 1000 ≤ B.b
  s : Seed B
  κ : (ZMod B.n)ˣ
  activates : s.Activates κ
  pad : B.Pad
  refPad : B.Reference pad
  saves : s.Saves pad
  A : ℕ
  Aeq : A = B.b ^ 5000
  A2 : 2 ≤ A
  cost : ℕ
  cost_le : cost ≤ B.b
  deck : Deck s.F s.ι B.n
  works : deck.Works s.V False 1 cost A
  degree : ℕ
  degree_eq : degree = B.n ^ Fintype.card B.W * B.b ^ 50000
namespace Config
variable (P : Config)
lemma Apos : 0 < P.A := Nat.zero_lt_of_lt P.A2
def pages : ℕ := P.B.n ^ Fintype.card P.B.W
instance : NeZero P.pages := ⟨pow_ne_zero _ (NeZero.ne _)⟩
abbrev V := Mon P.s.ι P.s.d
abbrev Key := (i : P.B.Island) × P.B.Slot × P.B.I i
abbrev T := P.Key × P.V
abbrev Pad := P.B.M → ZMod P.B.n
abbrev L : Layout where
  n := P.B.n
  V := P.V
  T := P.T
  Row := P.B.Row
  Col := P.B.Col
  Pad := P.Pad
  d := P.degree
  m := P.pages
abbrev Zn := ZMod P.B.n
abbrev H := P.deck.H
abbrev Spine (m : ℕ) := P.H × Fin m
abbrev Aux := P.L.book.Lower × P.L.XY
abbrev State (m : ℕ) := P.L.State (P.Spine m)
abbrev Shell (m : ℕ) := P.L.Shell (P.Spine m)
abbrev Model := P.L.Model P.B.Label
abbrev Labels (m : ℕ) := P.B.Sig × P.Aux × P.Spine m
def relabel (m : ℕ) : P.Model × P.Shell m ≃ P.Labels m where
  toFun := fun ((j,s),(xy,h)) => (s ∘ Prod.swap,(j,xy),h)
  invFun := fun (s,(j,xy),h) => ((j,s ∘ Prod.swap),(xy,h))
  left_inv _ := rfl
  right_inv _ := rfl
def wt {m} (t : P.State m) := P.L.book.weight t.1.1
def wtMax := Fintype.card P.L.Cell * P.pages
lemma wt_le {m} (t : P.State m) : P.wt t ≤ P.wtMax := by
  rw [wt, Book.weight]
  split_ifs
  · exact P.L.book.wt_le _
  · exact Nat.zero_le _
def dust := ((P.B.b : ℝ) ^ 30000)⁻¹
def rate := (P.A : ℝ)⁻¹
lemma dust_pos : 0 < P.dust := by
  have := NeZero.pos P.B.b
  unfold dust; positivity
lemma rate_pos : 0 < P.rate := by
  have := P.Apos
  unfold rate; positivity
def window := min P.B.n ⌈Real.exp ((P.B.b : ℝ) ^ 20)⌉₊
section Carrier
abbrev Gal := GK P.s.F
def C : GL P.V ℂ :=
  AGL.sym P.s.d (AGL.linear P.s.V.P)
lemma C_val : P.C.val = affMat P.s.d P.s.V.P.val 0 := rfl
def gale : P.Gal →* GL P.V P.Zn :=
  (AGL.sym P.s.d).comp (AGL.linear.comp (P.s.V.galMod P.B.n))
lemma gale_inv_val (σ : P.Gal) :
    (P.gale σ)⁻¹.val = affMat P.s.d (P.s.V.galMod P.B.n σ)⁻¹.val 0 := by
  unfold gale
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_inv]
  rfl
def e : P.V → ℤ := evalVec P.s.d 0
def w : P.V → ℤ := evalVec P.s.d P.s.x
lemma w_mod :
    (Int.castRingHom P.Zn) ∘ P.w = evalVec P.s.d (fun i => (P.s.x i : P.Zn)) :=
  funext fun _ => map_evalVec (Int.castRingHom P.Zn) _ _
lemma linear_e {R : Type*} [CommRing R] (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val *ᵥ (Int.castRingHom R ∘ P.e) = Int.castRingHom R ∘ P.e := by
  have h : (Int.castRingHom R ∘ P.e) = evalVec P.s.d 0 := by
    ext j
    rw [Function.comp_apply, e, map_evalVec]
    simp; rfl
  rw [h, AGL.sym_mulVec_evalVec]
  simp [AGL.act]
def signed {α : Type*} [Neg α] (b : Bool) (x : α) :=
  if b then -x else x
@[simp] lemma signed_false {α : Type*} [Neg α] (x : α) : signed false x = x := rfl
@[simp] lemma signed_true {α : Type*} [Neg α] (x : α) : signed true x = -x := rfl
def pulse (b : Bool) : Cube P.s.ι P.A :=
  ⟨signed b P.s.x, fun i => by
    have ha : P.B.b ≤ P.A :=
      (show ∀ x k : ℕ, k ≠ 0 → P.A = x ^ k → x ≤ P.A from
        fun x k hk h => (Nat.le_self_pow hk x).trans h.ge) _ 5000 (by decide) P.Aeq
    cases b <;> simpa using (P.s.x_le i).trans ha⟩
def move (b : Bool) : GL P.V ℤ :=
  AGL.sym P.s.d (AGL.shift (P.pulse b).1)
lemma move_true : P.move true = (P.move false)⁻¹ := by
  simp [move, pulse, AGL.shift_neg]
lemma move_e : (P.move false).val *ᵥ P.e = P.w := by
  simp [move, pulse, e, AGL.sym_mulVec_evalVec, AGL.act, w]
def jump (m : ℕ) (b : Bool) : Equiv.Perm (P.Spine m) :=
  Equiv.prodCongr (P.deck.move (P.pulse b).1) (.refl _)
lemma jump_true (m : ℕ) : P.jump m true = (P.jump m false)⁻¹ := by
  have hz : P.deck.move 0 = 1 :=
    mul_left_cancel (by rw [← P.works.move_add 0 0, add_zero, mul_one])
  have hn : P.deck.move (-P.s.x) = (P.deck.move P.s.x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← P.works.move_add, neg_add_cancel, hz])
  simp only [jump, pulse, signed_true, signed_false, hn]
  rfl
def frame (h : P.H) := AGL.sym P.s.d (P.deck.frame h)
def tile (h : P.H) := AGL.sym P.s.d (P.deck.tile P.A h)
lemma frame_gal (σ : P.Gal) (h : P.H) :
    P.frame (P.deck.gal σ h) = P.gale σ * P.frame h := by
  rw [frame, P.works.frame_gal, _root_.map_mul]
  rfl
lemma frame_move (b : Bool) (h : P.H) :
    P.frame (P.deck.move (P.pulse b).1 h) =
      GeneralLinearGroup.map (Int.castRingHom P.Zn) (P.move b) * P.frame h := by
  rw [frame, P.works.frame_move, _root_.map_mul, move, AGL.map_sym, AGL.map_shift]
  rfl
def baseChart : P.L.Chart P.H where
  tile := P.tile
  F := P.frame
  q := fun _ => P.window
  positive := fun _ => lt_min (NeZero.pos _) (by positivity)
  upper := fun _ => min_le_left ..
def chart (m : ℕ) (σ : P.Gal) : P.L.Chart (P.Spine m) where
  tile j := P.tile (P.deck.gal σ j.1)
  F j := P.frame (P.deck.gal σ j.1)
  q := P.baseChart.q
  positive := P.baseChart.positive
  upper := P.baseChart.upper
def F (m : ℕ) (σ : P.Gal) := (P.chart m σ).F
variable (σ : P.Gal) {m : ℕ} (j : P.Spine m)
lemma F_eq :
    P.F m σ j = P.gale σ * P.frame j.1 := P.frame_gal ..
lemma F_one :
    P.F m 1 j = P.frame j.1 := by simp [F_eq]
lemma F_jump (b : Bool) :
    (P.F m 1 (P.jump m b j)).val = (Matrix.map (P.move b).val (Int.castRingHom P.Zn)) * (P.F m 1 j).val := by
  rw [F_one, F_one]
  change (P.frame (P.deck.move _ j.1)).val = _
  rw [frame_move]
  rfl
lemma chart_center :
    (P.chart m σ).center j =
      AGL.sym P.s.d (P.deck.center P.A (P.deck.gal σ j.1)) := by
  simp only [chart, Chart.center, tile, frame, Deck.center, _root_.map_mul, map_inv, AGL.map_sym]
end Carrier
end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Signals ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
variable {R : Type*} [CommRing R]
variable (i : P.B.Island) (k : P.B.Slot)
def key (j : P.B.I i) : P.Key := ⟨i,k,j⟩
def atKey (R : Type*) [Zero R] [One R] (p : P.Key) : Matrix P.T P.V R :=
  .of fun t v => if t = (p,v) then 1 else 0
def select (u : P.B.I i → ℤ) : Matrix P.T P.V ℤ :=
  ∑ j, u j • P.atKey ℤ (P.key i k j)
def x (u : P.B.Row → P.B.I i → ℤ) : P.L.XDir ℤ :=
  .of fun (a,t) v => P.select i k (u a) t v
lemma cell_x (u) (y : P.L.YDir ℤ) (c) :
    P.L.cell (P.x i k u * y) c = P.select i k (u c.2) *ᵥ y.col c.1 := rfl
lemma vecMul_atKey (l : P.T → R) (p) :
    l ᵥ* P.atKey R p = fun v => l (p,v) := by
  ext v
  simp [vecMul, dotProduct, atKey]
lemma cast_select (u) :
    (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      ∑ j, (u j : R) • P.atKey R (P.key i k j) := by
  ext t v
  simp only [select, Matrix.sum_apply, map_apply, Matrix.smul_apply]
  simp [atKey]
lemma vecMul_select (l : P.T → R) (u) :
    l ᵥ* (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      ∑ j, (u j : R) • fun v => l (P.key i k j,v) := by
  rw [cast_select, vecMul_sum]
  simp_rw [vecMul_smul, vecMul_atKey]
lemma sense_x (l : P.T → R) (u) (a : P.B.Row) :
    (P.L.sense l * (Matrix.map (P.x i k u) (Int.castRingHom R))).row a =
      ∑ j, (u a j : R) • fun v => l (P.key i k j,v) := by
  rw [← vecMul_select]
  exact funext fun v => P.L.sense_mul _ _ a v
lemma x_neg (u) : P.x i k (-u) = -P.x i k u := by
  ext ⟨a,t⟩ v
  simp [x, select]
lemma copies_atKey (A : GL P.V R) (p) :
    (Groups.glCopies P.Key A).val * P.atKey R p = P.atKey R p * A.val := by
  ext ⟨q,v⟩ w
  simp [mul_apply, atKey, Groups.glCopies_val_apply]
  by_cases h : q = p <;> simp [h]
lemma copies_select (A : GL P.V R) (u) :
    (Groups.glCopies P.Key A).val * (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      (Matrix.map (P.select i k u) (Int.castRingHom R)) * A.val := by
  rw [cast_select, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, copies_atKey]
lemma copies_x (A : GL P.V R) (u) :
    (P.L.repeatRows (Groups.glCopies P.Key A)).val * (Matrix.map (P.x i k u) (Int.castRingHom R)) =
      (Matrix.map (P.x i k u) (Int.castRingHom R)) * A.val := by
  ext ⟨a,t⟩ v
  change _ = ((Matrix.map (P.select i k (u a)) (Int.castRingHom R)) * A.val) t v
  rw [← copies_select]
  simp only [repeatRows]
  rw [mul_apply, Fintype.sum_prod_type]
  simp [one_apply]
  rfl
def arg (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.I i → ℤ :=
  ∑ j, u j • (P.s.M i j *ᵥ v)
lemma cast_arg (u v) :
    (Int.castRingHom R ∘ (P.arg i u v)) =
      ∑ j, (u j : R) • ((Matrix.map (P.s.M i j) (Int.castRingHom R)) *ᵥ (Int.castRingHom R ∘ v)) := by
  ext a
  simp [arg, mulVec, dotProduct, Finset.sum_apply]
lemma cast_mulVec {a b : Type*} [Fintype a] (A : Matrix b a ℤ) (v : a → ℤ) :
    (Int.castRingHom R ∘ (A *ᵥ v)) = (Matrix.map A (Int.castRingHom R)) *ᵥ (Int.castRingHom R ∘ v) :=
  funext ((Int.castRingHom R).map_mulVec A v)
lemma detect (u v) (l : P.T → R) (r : P.B.I i → R)
    (h : ∀ j, (fun w => l (P.key i k j,w)) = r ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom R))) :
    l ⬝ᵥ (Int.castRingHom R ∘ (P.select i k u *ᵥ v)) = r ⬝ᵥ (Int.castRingHom R ∘ (P.arg i u v)) := by
  rw [cast_mulVec, dotProduct_mulVec, vecMul_select, sum_dotProduct,
    cast_arg, dotProduct_sum]
  simp_rw [h, smul_dotProduct, dotProduct_smul, dotProduct_mulVec]
lemma arg_w_mod (u) :
    (Int.castRingHom P.Zn ∘ (P.arg i u P.w)) = P.κ.val • (Int.castRingHom P.Zn ∘ u) := by
  rw [cast_arg, w_mod]
  simp_rw [P.activates i]
  ext j
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]
lemma arg_zero (u) :
    P.arg i u 0 = 0 := by simp [arg]
def offset (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.W → ℤ :=
  P.B.T i k *ᵥ P.arg i u v
def link (E : P.B.W → R) : P.T → R
  | (⟨i,k,j⟩,v) =>
    (E ᵥ* (Matrix.map (P.B.T i k) (Int.castRingHom R)) ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom R))) v
lemma link_select (u v) (E : P.B.W → R) :
    P.link E ⬝ᵥ (Int.castRingHom R ∘ (P.select i k u *ᵥ v)) =
      E ⬝ᵥ (Int.castRingHom R ∘ (P.offset i k u v)) := by
  rw [offset, cast_mulVec (P.B.T i k), dotProduct_mulVec E]
  apply detect
  exact fun _ => rfl
def padLink (t : P.Pad) : P.T → P.Zn
  | (⟨i,_,j⟩,v) => (P.pad i t ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom P.Zn))) v
def twist (σ : P.Gal) := Groups.glCopies P.Key (P.gale σ)⁻¹
def padC (a : P.Znˣ) : P.L.PadRule ℂ :=
  fun z => diagonal (fun t => ZMod.stdAddChar (a.val * (P.padLink t ⬝ᵥ z)))
def cyc (σ : P.Gal) := modCyc P.B.n σ.val
def padQ : P.L.PadRule qbar :=
  fun z => diagonal (fun t => tateChar P.B.n (P.padLink t ⬝ᵥ z))
lemma padC_rep (a) : P.L.PadRep (P.padC a) where
  zero := by simp [padC]
  add := by
    intros
    rw [padC, padC, padC, diagonal_mul_diagonal]
    simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]
def emb (σ : P.Gal) : qbar →+* ℂ :=
  qbar.val.toRingHom.comp σ.val.toAlgHom.toRingHom
lemma map_padQ (σ : P.Gal) (z) :
    (P.padQ z).map (P.emb σ) = P.padC (P.cyc σ) z := by
  ext s t
  by_cases h : s = t
  · rw [padQ, map_apply, padC, h, diagonal_apply_eq, diagonal_apply_eq]
    change (σ.val _ : ℂ) = _
    rw [gal_tateChar, coe_tateChar]
    rfl
  · simp [padQ, padC, h]
structure Mode where
  σ : P.Gal
  fixed : σ.val ∈ GK P.s.K
  pad : P.B.Pad
  τ : P.Znˣ
  rel : ∀ i t, P.s.Rel σ τ i (P.pad i t) (pad i t)
def home : P.Mode where
  σ := 1
  fixed := (GK _).one_mem
  pad := P.pad
  τ := 1
  rel := by simp [Seed.Rel]
def freq (m : P.Mode) := P.cyc m.σ * m.τ
lemma freq_home : P.freq P.home = 1 := by simp [freq, cyc, home]
lemma pad_select (u v) (m : P.Mode) (t) :
    P.padLink t ⬝ᵥ
      ((P.twist m.σ).val *ᵥ (Int.castRingHom P.Zn ∘ (P.select i k u *ᵥ v))) =
        m.τ.val * (m.pad i t ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.arg i u v))) := by
  rw [dotProduct_mulVec, ← smul_eq_mul, ← smul_dotProduct]
  refine P.detect i k u v _ _ (fun j => ?_)
  rw [smul_vecMul, ← m.rel i t j]
  have he :
      (P.padLink t ᵥ* (P.twist m.σ).val) ᵥ* P.atKey P.Zn (P.key i k j) =
      (P.pad i t ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom P.Zn))) ᵥ* (P.gale m.σ)⁻¹.val := by
    rw [twist, vecMul_vecMul, copies_atKey, ← vecMul_vecMul, vecMul_atKey]
    rfl
  rwa [vecMul_atKey, gale_inv_val] at he
variable (E : P.B.W → ℂ) (σ : P.Gal)
def sys : P.L.System where
  C := P.C
  ℓ := P.link E
  twist := P.twist σ
  p := P.padC (P.cyc σ)
  padRep := P.padC_rep _
lemma sys_dx (u) {m : ℕ} (j : P.Spine m) :
    (P.sys E σ).dx (P.x i k u) (P.F m σ j) =
      (Matrix.map (P.x i k u) (Int.castRingHom P.Zn)) * (P.frame j.1).val := by
  simp only [System.dx, System.turn, sys, twist, F_eq, Units.val_mul]
  rw [copies_x, Matrix.mul_assoc]
  simp
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.DFT ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Fintype
variable (G : Type*) [Fintype G] [AddCommGroup G]
def dft : Coord (AddChar G ℂ) G ℂ where
  mat := .of fun ξ x => ξ x
  inv := .of fun x ξ => ξ (-x) / card G
  mat_inv := by
    intro
    ext ξ η
    simp only [mul_apply, of_apply, one_apply, ← mul_div_assoc, ← Finset.sum_div,
      ← AddChar.sub_apply]
    rw [AddChar.sum_eq_ite]
    simp [sub_eq_zero, ite_div, card_ne_zero]
  inv_mat := by
    intro
    ext x y
    simp only [mul_apply, of_apply, one_apply, div_mul_eq_mul_div, ← Finset.sum_div,
      ← AddChar.map_add_eq_mul]
    rw [AddChar.sum_apply_eq_ite]
    simp [neg_add_eq_zero, ite_div, card_ne_zero]
theorem dft_mat_apply (ξ x) : (dft G).mat ξ x = ξ x := rfl
theorem dft_inv_apply (x : G) (ξ : AddChar G ℂ) :
    (dft G).inv x ξ = ξ (-x) / card G := rfl
theorem dft_small : (dft G).Small 0 :=
  ⟨fun ξ x => by simp [dft_mat_apply],
   fun x ξ => by
      rw [dft_inv_apply, norm_div, AddChar.norm_apply, Complex.norm_natCast, Real.exp_zero]
      exact one_div_le_one_div_of_le zero_lt_one
        (by exact_mod_cast (card_pos (α := G))) |>.trans (by simp)⟩
variable {G}
theorem dft_change_add [DecidableEq (AddChar G ℂ)] (u : G) :
    (dft G).change (dft G) (basisMap ℂ (· + u)) = diagonal (fun ξ => ξ u) := by
  rw [Coord.change_eq_iff_comm, mul_basisMap]
  ext ξ x
  simp [dft_mat_apply, AddChar.map_add_eq_mul, mul_comm]
theorem dft_change_diagonal [DecidableEq G] (χ : AddChar G ℂ) :
    (dft G).change (dft G) (diagonal (fun x => χ x)) = basisMap ℂ (· - χ) := by
  rw [Coord.change_eq_iff_comm]
  let e := Equiv.addRight χ
  have he : (· - χ) = (e.symm : AddChar G ℂ → _) := funext fun _ => sub_eq_add_neg _ _
  rw [he, basisMap_mul]
  ext ξ x
  simp [dft_mat_apply, e, AddChar.add_apply]
variable {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq (AddChar G ℂ)]
theorem dft_change_idle_weight [DecidableEq G] (u : G) (w : I → ℂ) :
    let F := (dft G).kronecker (.refl ℂ I)
    F.change F
        (basisMap ℂ (fun x : G × I => (x.1 + u, x.2)) * diagonal (fun x => w x.2)) =
      diagonal (fun x => x.1 u * w x.2) := by
  dsimp only
  rw [Coord.change_eq_iff_comm, ← Matrix.mul_assoc, mul_basisMap]
  ext ⟨ξ,i⟩ ⟨x,j⟩
  simp [dft_mat_apply, AddChar.map_add_eq_mul, one_apply]
  split_ifs with h
  · subst j; ring
  · ring
theorem dft_change_idle (u : G) :
    let F := (dft G).kronecker (.refl ℂ I)
    F.change F (basisMap ℂ (fun x : G × I => (x.1 + u, x.2))) =
      diagonal (fun x => x.1 u) := by
  classical
  simpa using dft_change_idle_weight u (fun _ : I => 1)
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Sense ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
open Fintype
abbrev Nodes := P.B.W → P.Zn
def char (a : P.Znˣ) (x : P.Nodes) : AddChar P.Nodes ℂ where
  toFun y := ZMod.stdAddChar (a.val * (x ⬝ᵥ y))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]
lemma char_injective (a : P.Znˣ) : Function.Injective (P.char a) := by
  intro x y h
  ext i
  have hx : P.char a x (Pi.single i 1) = P.char a y (Pi.single i 1) := h ▸ rfl
  change ZMod.stdAddChar _ = ZMod.stdAddChar _ at hx
  simpa using a.mul_right_inj.mp (ZMod.injective_stdAddChar hx)
def charEquiv (a : P.Znˣ) : P.Nodes ≃ AddChar P.Nodes ℂ :=
  .ofBijective _ ((bijective_iff_injective_and_card _).mpr
    ⟨P.char_injective a, (dft P.Nodes).card.symm⟩)
def fourier (a : P.Znˣ) : Coord P.B.Label P.B.Label ℂ :=
  ((dft P.Nodes).kronecker (.refl ℂ P.Pad)).reindex
    (.prodCongr (P.charEquiv a).symm (.refl _)) (.refl _)
lemma fourier_small (a : P.Znˣ) : (P.fourier a).Small 0 := by
  apply Coord.Small.reindex
  simpa using (dft_small P.Nodes).kronecker (Coord.refl_small (m := P.Pad))
def shiftLabel (u : P.Nodes) : Equiv.Perm P.B.Label :=
  .prodCongr (Equiv.addRight u) (.refl _)
lemma fourier_change (a : P.Znˣ) (u : P.Nodes) (w : P.Pad → ℂ) :
    (P.fourier a).change (P.fourier a)
        (basisMap ℂ (P.shiftLabel u) * diagonal (fun x => w x.2)) =
      diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ u)) * w x.2) := by
  classical
  rw [fourier, ← reindex_refl_refl (_ * _), Coord.reindex_change]
  rw [show (P.shiftLabel u : P.B.Label → _) = fun x => (x.1 + u,x.2) from rfl]
  rw [dft_change_idle_weight]
  ext x y
  simp only [reindex_apply, submatrix_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rfl
def node (E : P.B.W → ℂ) (x : P.Nodes) : ℂ := E ⬝ᵥ fun i => (x i).val
abbrev Sep (E : P.B.W → ℂ) := Function.Injective (P.node E)
variable {E : P.B.W → ℂ} (hE : P.Sep E)
def disk (hE : P.Sep E) : Grid.Disk P.pages P.Pad P.B.Label where
  tag := Prod.snd
  val x := P.node E x.1
  card t := by
    let e : {x : P.B.Label // x.2 = t} ≃ P.Nodes :=
      ⟨fun x => x.1.1, fun x => ⟨(x,t),rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
    rw [card_congr e, card_fun, ZMod.card, pages]
  separates h e := Prod.ext (hE e) h
def wave (hE : P.Sep E) (a : P.Znˣ) : Coord P.L.Line P.B.Label ℂ :=
  (P.disk hE).coord.comp (P.fourier a).symm
lemma wave_small {h : ℝ} (ht : Grid.Tame h (P.node E)) (a : P.Znˣ) :
    (P.wave hE a).Small (P.pages * (2 * h + 1) + Real.log (card P.B.Label)) := by
  rw [wave, ← add_zero (_ * _)]
  refine ((P.disk hE).small (fun t => ?_)).comp (P.fourier_small a).symm
  refine ⟨ht.nonneg, fun x => ht.norm_le _, fun x y hxy => ht.sep _ _ (fun he => hxy ?_)⟩
  exact Subtype.ext (Prod.ext he (x.2.trans y.2.symm))
abbrev Short (o : P.B.W → ℤ) :=
  ∀ i, 3 * |(o i : ℝ)| ≤ P.dust * P.B.n
lemma wave_decode (a : P.Znˣ) (o : P.B.W → ℤ) (ho : P.Short o) (w : P.Pad → ℂ) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE a).symm.change (P.wave hE a).symm
        (Grid.shift P.pages (E ⬝ᵥ (Int.castRingHom ℂ ∘ o)) ⊗ₖ diagonal w))
      (diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ (Int.castRingHom P.Zn ∘ o))) * w x.2)) := by
  classical
  rw [← P.fourier_change, wave, Coord.comp_symm_eq, Coord.comp_change, Coord.symm_symm]
  apply RankErr.change
  let move := P.shiftLabel ((Int.castRingHom P.Zn ∘ o))
  let good (x : P.B.Label) :=
    P.node E (move x).1 = P.node E x.1 + E ⬝ᵥ (Int.castRingHom ℂ ∘ o)
  rw [← Matrix.one_mul (diagonal w), ← basisMap_id]
  refine (P.disk hE).rankErr_weight _ id w move good (fun _ _ => rfl) (fun _ h => h) ?_
  refine Carry.many_full move Prod.fst (fun _ => o) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => ho) (fun x hx => ?_)
  unfold good
  rw [node, node, ← dotProduct_add]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.add_apply, Function.comp_apply, Int.coe_castRingHom]
  exact_mod_cast hx i
variable (m : P.Mode) (i : P.B.Island) (k : P.B.Slot)
def echo (u : P.B.I i → ℤ) (v : P.V → ℤ) (r : P.B.I i → P.Zn) :=
  ZMod.stdAddChar ((P.freq m).val * (r ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.arg i u v))))
lemma sense_cell (u v) (h : P.Short (P.offset i k u v)) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE (P.freq m)).symm.change (P.wave hE (P.freq m)).symm
        ((P.sys E m.σ).step (P.select i k u *ᵥ v)))
      (diagonal (fun x => P.echo m i u v (P.B.probe m.pad i k x))) := by
  let w (t : P.Pad) := P.echo m i u v (m.pad i t)
  have padshift :
      P.padC (P.cyc m.σ)
        ((P.twist m.σ).val *ᵥ (Int.castRingHom P.Zn ∘ (P.select i k u *ᵥ v))) = diagonal w := by
    rw [padC]
    simp_rw [P.pad_select i k u v m, ← mul_assoc]
    rfl
  have eq (x : P.B.Label) :
      P.echo m i u v (P.B.probe m.pad i k x) =
        ZMod.stdAddChar ((P.freq m).val * (x.1 ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.offset i k u v)))) * w x.2 := by
    rw [echo, Board.probe, add_dotProduct, mul_add, AddChar.map_add_eq_mul,
      offset, cast_mulVec, dotProduct_mulVec]
    rfl
  have hs :
      (P.sys E m.σ).step (P.select i k u *ᵥ v) =
        Grid.shift P.pages (E ⬝ᵥ (Int.castRingHom ℂ ∘ (P.offset i k u v))) ⊗ₖ diagonal w := by
    rw [← padshift, ← link_select]
    rfl
  rw [hs]
  simp_rw [eq]
  exact P.wave_decode hE _ _ h w
def fee := P.L.book.waste + card P.L.Cell * (card P.B.W * P.dust)
lemma fee_nonneg : 0 ≤ P.fee := by
  have := P.L.book.waste_nonneg
  have := P.dust_pos
  unfold fee; positivity
abbrev Hits (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :=
  ∀ a c, P.Short (P.offset i k (u a) (y.col c))
def response (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) (r : P.B.Reads i) :=
  ∏ c : P.L.Cell, P.echo m i (u c.2) (y.col c.1) (r c.swap)
set_option synthInstance.maxSize 1024 in
def diagResponse (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :
    Matrix P.Model P.Model ℂ :=
  diagonal fun z => P.response m i u y (P.B.reads m.pad i k (z.2 ∘ Prod.swap))
def sonde (hE : P.Sep E) (m : P.Mode) :=
  P.L.grid (P.wave hE (P.freq m))
lemma sense (u y) (h : P.Hits i k u y) :
    RankErr P.fee
      ((P.sonde hE m).symm.change (P.sonde hE m).symm ((P.sys E m.σ).ZB (P.x i k u * y)))
      (P.diagResponse m i k u y) := by
  have hc (c : P.L.Cell) := P.sense_cell hE m i k (u c.2) (y.col c.1) (h _ _)
  have hh := (P.sys E m.σ).decode_ZB _ (P.x i k u * y) _ hc
  rw [onCells_diagonal] at hh
  exact hh
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Letters ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
set_option synthInstance.maxSize 1024 in
instance _inst_fin_labels (m : ℕ) : Fintype (P.Labels m) := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_dec_labels (m : ℕ) : DecidableEq (P.Labels m) := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_fin_state (m : ℕ) : Fintype (P.State m) := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_dec_state (m : ℕ) : DecidableEq (P.State m) := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_fin_shell (m : ℕ) : Fintype (P.Shell m) := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_dec_shell (m : ℕ) : DecidableEq (P.Shell m) := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_fin_model : Fintype P.Model := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_dec_model : DecidableEq P.Model := inferInstance
structure Addr where
  i : P.B.Island
  k : P.B.Slot
  c : P.B.Col
instance : Finite P.Addr :=
  Finite.of_injective (fun d => (d.i, d.k, d.c)) (by rintro ⟨⟩ ⟨⟩; simp)
abbrev Addr.Arg {P : Config} (d : P.Addr) := P.B.Arg d.i
variable (m : ℕ) (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)
def pos := P.B.pos d.i d.k
def coeff : P.B.Row → P.B.I d.i → ℤ :=
  signed b (fun r j => (a (r,d.c) j).val)
def dirX := P.x d.i d.k (P.coeff d a b)
def insertY {R : Type*} [Zero R] (v : P.V → R) : P.L.YDir R :=
  .of fun j c => if c = d.c then v j else 0
def dirY := signed b (P.insertY d P.e)
def aim := P.insertY d P.w
lemma coeff_lt (r j) : (P.coeff d a b r j).natAbs < P.B.U := by
  cases b <;> simp [coeff]
lemma dirX_true : P.dirX d a true = -P.dirX d a false := P.x_neg _ _ _
lemma dirY_true : P.dirY d true = -P.dirY d false := rfl
section
variable {R : Type*} [CommRing R]
lemma cast_insertY (v) :
    (Matrix.map (P.insertY d v) (Int.castRingHom R)) = P.insertY d ((Int.castRingHom R ∘ v)) := by
  ext
  simp [insertY]
lemma mul_insertY (A : Matrix P.V P.V R) (v) :
    A * P.insertY d v = P.insertY d (A *ᵥ v) := by
  ext j c
  by_cases h : c = d.c
  · simp [mul_apply, insertY, h, mulVec, dotProduct]
  · simp [mul_apply, insertY, h]
lemma linear_dirY (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val * (Matrix.map (P.dirY d b) (Int.castRingHom R)) =
      (Matrix.map (P.dirY d b) (Int.castRingHom R)) := by
  cases b
  · rw [dirY, signed_false, cast_insertY, mul_insertY, linear_e]
  · rw [dirY, signed_true, Matrix.map_neg, Matrix.mul_neg, cast_insertY,
      mul_insertY, linear_e]
    simp
end
lemma move_dirY :
    (P.move false).val * P.dirY d b = signed b (P.aim d) := by
  cases b <;> simp [dirY, aim] <;> rw [mul_insertY, move_e]
lemma response_aim (r : P.B.Reads d.i) :
    P.response P.home d.i (P.coeff d a false) (P.aim d) r =
      Instructions.colPhase P.κ d.i d.c a r := by
  rw [response, Fintype.prod_prod_type, Fintype.prod_eq_single d.c]
  swap
  · intro c hc
    have hz : (P.aim d).col c = 0 := by ext; simp [aim, insertY, hc]
    simp [echo, hz, arg_zero, Function.comp_def]
  have hw : (P.aim d).col d.c = P.w := by ext; simp [aim, insertY]
  simp only [echo, hw, arg_w_mod, freq_home, Units.val_one, one_mul]
  have map_sum (s : Finset P.B.Row) (f : P.B.Row → P.Zn) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on <;> simp [*, AddChar.map_add_eq_mul]
  rw [Instructions.colPhase, Finset.mul_sum, map_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  rw [dotProduct_smul]
  simp [dotProduct, coeff, mul_comm]
inductive Letter
  | X : Bool → Letter
  | Y : Bool → Letter
  | H : Bool → Letter
instance : Finite Letter :=
  Finite.of_surjective (Sum.elim Letter.X (Sum.elim Letter.Y Letter.H)) (by
    rintro (_|_|_)
    · exact ⟨.inl _, rfl⟩
    · exact ⟨.inr (.inl _), rfl⟩
    · exact ⟨.inr (.inr _), rfl⟩)
def word : List Letter :=
  [.X true, .H false, .Y true, .H true,
   .X false, .H false, .Y false, .H true]
lemma word_length : word.length = 8 := rfl
def play {M : Type*} [Monoid M] (g : Letter → M) := (word.map g).prod
lemma play_eq {M : Type*} [Monoid M] (g : Letter → M) :
    play g = g (.X true) * (g (.H false) * g (.Y true) * g (.H true)) *
      (g (.X false) * (g (.H false) * g (.Y false) * g (.H true))) := by
  simp [play, word, mul_assoc]
lemma play_count (r : ℝ) : (word.map (fun _ => r)).sum = 8 * r := by
  rw [List.map_const', word_length, List.sum_replicate]; simp
abbrev GateMat (m : ℕ) (R : Type*) := Matrix (P.State m) (P.State m) R
abbrev ModelMat (m : ℕ) := Matrix (P.Labels m) (P.Labels m) ℂ
abbrev Decoder (m : ℕ) := Coord (P.Labels m) (P.State m) ℂ
def cmd (motion : Bool → P.GateMat m ℂ) : Letter → P.GateMat m ℂ
  | .X b => (P.sys E σ).X (P.F m σ) (P.dirX d a b)
  | .Y b => (P.sys E σ).Y (P.F m σ) (P.dirY d b)
  | .H b => motion b
def refMotion := (P.sys E 1).refH (P.move b) (P.jump m b)
lemma excited :
    P.refMotion m E false * (P.sys E 1).Y (P.F m 1) (P.dirY d b) * P.refMotion m E true =
      (P.sys E 1).Y (P.F m 1) (signed b (P.aim d)) := by
  rw [refMotion, refMotion, move_true, jump_true,
    System.refH_Y_inv _ _ _ _ _ (fun j => P.F_jump j false), move_dirY]
lemma ref_exact :
    play (P.cmd m E 1 d a (P.refMotion m E)) =
      (P.sys E 1).Z (P.Spine m) (P.dirX d a false * P.aim d) := by
  rw [play_eq]
  simp only [cmd]
  rw [excited, excited, signed_true, signed_false, dirX_true, System.commutator]
abbrev parade := reindex (P.relabel m) (P.relabel m) (α := ℂ)
abbrev decoder
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) : P.Decoder m :=
  g.symm.reindex (P.relabel m) (.refl _)
lemma decode
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) (A : P.GateMat m ℂ) :
    (P.decoder m g).change (P.decoder m g) A = P.parade m (g.symm.change g.symm A) :=
  g.symm.reindex_change g.symm (P.relabel m) (.refl _) (P.relabel m) (.refl _) A
def refPlan : P.ModelMat m :=
  diagonal fun z => Instructions.colPhase P.κ d.i d.c a (P.B.reads P.pad d.i d.k z.1)
lemma refPlan_eq :
    P.refPlan m d a =
      P.parade m (blockDiagonal fun _ =>
        P.diagResponse P.home d.i d.k (P.coeff d a false) (P.aim d)) := by
  ext x y
  obtain ⟨⟨u,s⟩, rfl⟩ := (P.relabel m).surjective x
  obtain ⟨⟨v,t⟩, rfl⟩ := (P.relabel m).surjective y
  simp only [refPlan, diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, parade,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, blockDiagonal_apply, diagResponse,
    response_aim]
  simp only [and_comm (a := u = v), ite_and]
  rfl
variable {E}
def refDecoder (hE : P.Sep E) : P.Decoder m :=
  P.decoder m (Coord.blockDiagonal fun _ => P.sonde hE P.home)
lemma ref_decodes (hE : P.Sep E) (h : P.Hits d.i d.k (P.coeff d a false) (P.aim d)) :
    RankErr P.fee
      ((P.refDecoder m hE).change (P.refDecoder m hE)
        (play (P.cmd m E 1 d a (P.refMotion m E))))
      (P.refPlan m d a) := by
  rw [ref_exact, refDecoder, decode, refPlan_eq]
  apply RankErr.reindex
  rw [blockDiagonal_symm, System.Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => P.sense hE P.home _ _ _ _ h
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Save ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
set_option synthInstance.maxSize 1024 in
instance _inst_dec_aux : DecidableEq P.Aux := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_fin_aux : Fintype P.Aux := inferInstance
open Fintype
def localY (h : P.H) (xy : P.L.XY) := (P.tile h).val * P.baseChart.lo (xy,h)
structure Tight : Prop where
  hits (d : P.Addr) (a : d.Arg) :
    P.Hits d.i d.k (P.coeff d a false) (P.aim d)
  kick (d : P.Addr) (a : d.Arg) (b : Bool) (h : P.H) (xy : P.L.XY) :
    P.Hits d.i d.k (P.coeff d a b) (P.localY h xy)
  x (d : P.Addr) (a : d.Arg) (b : Bool) (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n
  y (d : P.Addr) (b : Bool) (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window
  xFee : card (P.V × P.L.Lens) * P.dust + P.fee ≤ P.rate
  yFee : card P.L.Axis * P.dust ≤ P.rate
  fee : P.fee ≤ P.rate
abbrev Wire (m : ℕ) := Bool → Matrix (P.Spine m) (P.Spine m) ℂ
variable (m : ℕ) (E : P.B.W → ℂ) (M : P.Mode)
variable (w : P.Wire m) (d : P.Addr)
def saveMotion (b : Bool) := (P.sys E M.σ).wire (w b) (P.chart m M.σ).edge
def Respects :=
  ∀ b j i, w b j i ≠ 0 → (P.chart m M.σ).center j = (P.chart m M.σ).center i
def saveDecoder {E} (hE : P.Sep E) : P.Decoder m :=
  P.decoder m ((P.chart m M.σ).basis (P.sys E M.σ) (P.sonde hE M))
def head (j : P.Spine m) : P.H :=
  P.deck.gal M.σ j.1
abbrev Ported (cost : ℝ) (f : d.Arg → P.ModelMat m) :=
  Braid.Ported (fun _ => ()) (fun _ => P.B.reads M.pad d.i d.k) cost f
section Slide
def slide (go : P.H → P.L.XY → P.L.XY)
    (phase : P.H → P.L.XY → P.B.Reads d.i → ℂ) : P.ModelMat m :=
  P.parade m (route
    (fun s => (go (P.head m M s.2) s.1, s.2))
    (fun s => diagonal (fun z => phase (P.head m M s.2) s.1
      (P.B.reads M.pad d.i d.k (z.2 ∘ Prod.swap)))))
lemma sig_swap_injective :
    Function.Injective (fun i : P.B.Sig => i ∘ Prod.swap) :=
  fun _ _ h => funext fun c => congrFun h c.swap
lemma port_slide (go : d.Arg → P.H → P.L.XY → P.L.XY)
    (phase : d.Arg → P.H → P.L.XY → P.B.Reads d.i → ℂ) :
    P.Ported m M d (logCard P.H)
      (fun a => P.slide m M d (go a) (phase a)) := by
  refine ⟨P.H, inferInstance, inferInstance, le_rfl,
    (fun h a r => .of fun u' u =>
      if u' = (u.1, go a h u.2) then phase a h u.2 r else 0),
    (fun h => .of fun j' j => if h = P.head m M j ∧ j' = j then 1 else 0), ?_⟩
  rintro a i' ⟨z',x'⟩ j' i ⟨z,x⟩ j
  rw [Fintype.sum_eq_single (P.head m M j)]
  swap
  · intro h hn; simp [hn]
  simp only [of_apply, slide, parade, reindex_apply, submatrix_apply, relabel, Equiv.coe_fn_symm_mk,
    route_apply, diagonal_apply, Prod.mk.injEq, P.sig_swap_injective.eq_iff, and_true,
    true_and, mul_ite, mul_one, mul_zero]
  by_cases h : i' = i
  · subst i'
    simp only [and_true, ↓reduceIte, ← ite_and]
    exact if_congr (and_assoc.trans (and_comm.trans and_assoc)) rfl rfl
  · simp [h]
def serve (v : Matrix (P.Spine m) (P.Spine m) ℂ) : P.ModelMat m :=
  P.parade m (.of fun (z',s') (z,s) =>
    if s'.1 = s.1 ∧ z' = z then v s'.2 s.2 else 0)
lemma port_serve (v : Matrix (P.Spine m) (P.Spine m) ℂ) :
    P.Ported m M d (logCard P.H) (fun _ => P.serve m v) := by
  refine ⟨Unit, inferInstance, inferInstance, ?_, fun _ _ _ => 1, fun _ => v, ?_⟩
  · rw [logCard_unit]; exact logCard_nonneg _
  rintro a i' ⟨z',x'⟩ j' i ⟨z,x⟩ j
  simp only [serve, parade, reindex_apply, submatrix_apply, relabel, Equiv.coe_fn_symm_mk,
    of_apply, Prod.mk.injEq, P.sig_swap_injective.eq_iff, and_true, one_apply,
    Fintype.sum_unique, ite_mul, one_mul, zero_mul, ← ite_and]
  exact if_congr ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩, fun h => ⟨h.2.2,h.2.1,h.1⟩⟩ rfl rfl
end Slide
variable (a : d.Arg)
def plan : Letter → P.ModelMat m
  | .X b => P.slide m M d
      (fun h xy => (xy.1 + (P.sys E M.σ).dx (P.dirX d a b) (P.frame h), xy.2))
      (fun h xy => P.response M d.i (P.coeff d a b) (P.localY h xy))
  | .Y b => P.slide m M d
      (fun h xy => (xy.1, xy.2 + P.L.dy (P.frame h) (P.dirY d b)))
      (fun _ _ _ => 1)
  | .H b => P.serve m (w b)
lemma port_plan (l) :
    P.Ported m M d (logCard P.H) (fun a => P.plan m E M w d a l) := by
  cases l <;> simp only [plan]
  case X => exact P.port_slide ..
  case Y => exact P.port_slide ..
  case H => exact P.port_serve ..
lemma port_play :
    P.Ported m M d (8 * logCard P.H) (fun a => play (P.plan m E M w d a)) := by
  rw [← play_count]
  exact Braid.Ported.list_prod (g := fun l a => P.plan m E M w d a l)
    (fun l _ => P.port_plan ..)
variable {E}
lemma save_decode (hE : P.Sep E) (hw : P.Respects m M w)
    (ht : P.Tight) (l) :
    RankErr P.rate
      ((P.saveDecoder m M hE).change (P.saveDecoder m M hE)
        (P.cmd m E M.σ d a (P.saveMotion m E M w) l))
      (P.plan m E M w d a l) := by
  rw [saveDecoder, decode]
  cases l
  case H b =>
    rw [cmd, saveMotion, Chart.decode_wire _ _ _ _ (hw b), plan, serve]
    exact (RankErr.refl _).mono P.rate_pos.le
  case Y b =>
    rw [cmd, plan, slide]
    simp only [diagonal_one]
    apply RankErr.reindex
    exact ((P.chart m M.σ).decode_Y (P.sys E M.σ) (P.dirY d b) (P.sonde hE M)
      (fun _ _ _ => ht.y d b _ _ _)).mono ht.yFee
  case X b =>
    rw [cmd, plan, slide]
    apply RankErr.reindex
    apply RankErr.mono _ ht.xFee
    let act (s : P.Shell m) :=
      P.diagResponse M d.i d.k (P.coeff d a b) (P.localY (P.head m M s.2) s.1)
    refine (P.chart m M.σ).decode_X (P.sys E M.σ) (P.dirX d a b) (P.sonde hE M)
      (fun _ _ _ => ht.x d a b _ _ _) P.fee_nonneg (w := act) (fun s => ?_)
    rw [Chart.kick, Chart.xStep, Matrix.mul_assoc]
    exact P.sense hE M _ _ _ _ (ht.kick d a b (P.head m M s.2) s.1)
lemma save_decodes (hE : P.Sep E) (hw : P.Respects m M w)
    (ht : P.Tight) :
    RankErr (8 * P.rate)
      ((P.saveDecoder m M hE).change (P.saveDecoder m M hE)
        (play (P.cmd m E M.σ d a (P.saveMotion m E M w))))
      (play (P.plan m E M w d a)) := by
  rw [← play_count, play, play, Coord.change_list_prod]
  exact RankErr.list_prod fun _ _ => P.save_decode m M w d a hE hw ht _
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Drive ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
def rep : AGL P.s.ι ℂ →* Matrix P.L.Leaf P.L.Leaf ℂ where
  toFun g := P.L.book.H (1 ⊗ₖ (AGL.sym P.s.d g).val)
  map_one' := by simp
  map_mul' := by
    intro g h
    rw [_root_.map_mul, Units.val_mul, Book.H_mul, ← mul_kronecker_mul, Matrix.one_mul]
def repCost := P.B.n ^ (P.B.b ^ 5)
abbrev Instrument (m : ℕ) := Gate P.s.V P.deck P.rep 1 P.cost P.A P.repCost m
lemma rep_dR (E) (σ) (g : AGL P.s.ι ℤ) :
    P.rep (P.s.V.dR g) =
      P.L.book.H (1 ⊗ₖ (P.sys E σ).lin (AGL.sym P.s.d g)) := by
  have he : P.s.V.dR g =
      AGL.linear P.s.V.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear P.s.V.P)⁻¹ := rfl
  change P.L.book.H (1 ⊗ₖ (AGL.sym P.s.d (P.s.V.dR g)).val) = _
  rw [he, _root_.map_mul, _root_.map_mul, map_inv, ← AGL.map_sym]
  rfl
open Fintype
abbrev Band (m : ℕ) := P.deck.State m P.L.Leaf
def std (m : ℕ) (b : Bool) : Matrix (P.Band m) (P.Band m) ℂ :=
  P.deck.ideal P.s.V P.rep m (P.pulse b).1
def shiftBand (m : ℕ) (σ : P.Gal) : Equiv.Perm (P.Band m) :=
  .prodCongr (.prodCongr (P.deck.gal σ) (.refl _)) (.refl _)
variable {m : ℕ} (g : P.Instrument m) (E : P.B.W → ℂ) (b : Bool)
def mech : P.GateMat m qbar := P.L.inflate (g.mat (P.pulse b))
lemma mat_gal (σ : P.Gal) :
    (g.mat (P.pulse b)).map (P.emb σ) =
      reindex (P.shiftBand m σ).symm (P.shiftBand m σ).symm
        ((g.mat (P.pulse b)).map qbar.val) := by
  ext ⟨⟨h',i'⟩,j'⟩ ⟨⟨h,i⟩,j⟩
  exact congrArg (qbar.val) (g.invariant _ σ h' i' j' h i j)
lemma mat_ref :
    MatSmall (-(m : ℝ))
      ((g.mat (P.pulse b)).map qbar.val - P.std m b) := by
  simpa only [std, Nat.cast_one, one_mul] using g.ref (P.pulse b)
lemma mech_small (σ : P.Gal) {t : ℝ} (h : MatSmall t (P.std m b)) :
    MatSmall (max (-(m : ℝ)) t + 1) ((P.mech g b).map (P.emb σ)) := by
  rw [mech, map_inflate, mat_gal]
  have hm := (P.mat_ref g b).add h
  rw [sub_add_cancel] at hm
  exact P.L.small_inflate (hm.reindex _ _)
def rel (m : ℕ) : ℝ := P.rate * card (P.State m)
lemma rel_nonneg : 0 ≤ P.rel m := mul_nonneg P.rate_pos.le (by positivity)
lemma std_eq :
    P.std m b = (P.sys E 1).bare (basisMap ℂ (P.jump m b)) (fun _ _ => P.move b) := by
  ext ⟨⟨h',i'⟩,j'⟩ ⟨⟨h,i⟩,j⟩
  simp only [std, Deck.ideal, System.bare, of_apply, basisMap_apply]
  rw [P.rep_dR E 1, move]
  simp [jump]
lemma ref_wire :
    P.refMotion m E b =
      (P.sys E 1).wire (basisMap ℂ (P.jump m b)) (fun _ _ => P.move b) :=
  System.refH_wire ..
lemma near_ref :
    Near (P.rel m) (-(m : ℝ)) ((P.mech g b).map (P.emb 1)) (P.refMotion m E b) := by
  rw [mech, map_inflate, ref_wire, System.wire, ← std_eq]
  apply near_inflate
  exact (P.mat_ref g b).near.mono (mul_nonneg P.rate_pos.le (by positivity)) le_rfl
variable (M : P.Mode)
private lemma locate (A : Matrix (P.Band m) (P.Band m) ℂ)
    (hA : P.deck.Localizes P.s.V P.rep P.A A) :
    ∃ c : Matrix (P.Spine m) (P.Spine m) ℂ,
      (∀ j i, c j i ≠ 0 →
        (P.chart m M.σ).center j = (P.chart m M.σ).center i) ∧
      reindex (P.shiftBand m M.σ).symm (P.shiftBand m M.σ).symm A =
        (P.sys E M.σ).bare c (P.chart m M.σ).edge := by
  choose c hc hc' using (fun j i : P.Spine m =>
    hA (P.deck.gal M.σ j.1) j.2 (P.deck.gal M.σ i.1) i.2)
  refine ⟨.of c, fun j i hn => ?_, ?_⟩
  · rw [chart_center, chart_center, hc j i hn]
  · ext ⟨j',k'⟩ ⟨j,k⟩
    refine (hc' j' j k' k).trans ?_
    rw [P.rep_dR E M.σ, _root_.map_mul, map_inv]
    rfl
lemma near_save :
    ∃ w : P.Wire m, P.Respects m M w ∧
      ∀ b, Near (P.rel m) (-(P.A * (m : ℝ)))
        ((P.mech g b).map (P.emb M.σ)) (P.saveMotion m E M w b) := by
  choose A loc near using (fun b => g.loc (P.pulse b) P.A2 le_rfl (P.pulse b).2)
  choose c hc he using (fun b => P.locate E M _ (loc b))
  refine ⟨c, hc, fun b => ?_⟩
  rw [mech, map_inflate, mat_gal, saveMotion, System.wire, ← he]
  apply near_inflate
  rw [rate, mul_comm, ← div_eq_mul_inv]
  exact (near b).reindex _ _
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Raw ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
section Flat
variable (d : P.Addr)
def signal := Complex.exp P.s.β ^ P.pos d
def grad (m : ℕ) : Coord (P.State m) (P.State m) ℂ :=
  Instructions.flat P.s.β P.wt (P.pos d)
def level : Matrix P.L.Reg P.L.Reg ℂ := P.L.book.scale (P.signal d) ⊗ₖ 1
variable {m : ℕ}
lemma grad_mat :
    (P.grad d m).mat = blockDiagonal fun _ => P.level d := by
  ext ⟨⟨u,t⟩,s⟩ ⟨⟨v,t'⟩,s'⟩
  simp only [grad, Instructions.flat, level, Book.scale_eq, signal, diagonal_apply, wt,
    blockDiagonal_apply, kroneckerMap_apply, one_apply, Prod.mk.injEq]
  by_cases h : s = s'
  · by_cases he : t = t' <;> simp [h, he]
  · simp [h]
lemma level_hBlock (A) :
    P.level d * P.L.hBlock A = P.L.hBlock A * P.level d := by
  rw [level, hBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_H]
lemma level_yBlock (v) :
    P.level d * P.L.yBlock v = P.L.yBlock v * P.level d := by
  rw [level, yBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_Y]
lemma level_xBlock (p z r) :
    P.level d * P.L.xBlock p z r = P.L.xBlock p z (P.signal d • r) * P.level d := by
  rw [level, xBlock, xBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_X,
    kronecker_smul, Matrix.one_mul, Matrix.mul_one]
lemma grad_wire (S : P.L.System) (c a) :
    (P.grad d m).change (P.grad d m) (S.wire c a) = S.wire c a := by
  rw [Coord.change_eq_iff_comm, grad_mat]
  refine block_ext fun t s => ?_
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul, System.blockAt_wire]
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul, System.HB, level_hBlock]
  · rw [Matrix.zero_mul, Matrix.mul_zero]
lemma grad_Y (S : P.L.System) (F y) :
    (P.grad d m).change (P.grad d m) (S.Y F y) = S.Y F y := by
  rw [Coord.change_eq_iff_comm, grad_mat, System.Y_eq, route_mul_blockDiagonal,
    blockDiagonal_mul_route, System.YB, level_yBlock]
lemma grad_X (p dx r) :
    (P.grad d m).change (P.grad d m) (P.L.rawX p dx r) =
      P.L.rawX p dx (P.signal d • r) := by
  rw [Coord.change_eq_iff_comm, grad_mat, rawX, rawX, route_mul_blockDiagonal,
    blockDiagonal_mul_route]
  simp_rw [level_xBlock]
end Flat
section Readout
variable {R S : Type*} [CommRing R] [CommRing S]
def readX (u : P.T → R) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear R :=
  P.L.sense u * (Matrix.map (P.dirX d a b) (Int.castRingHom R))
lemma map_readX (u d a b) (φ : R →+* S) :
    (P.readX u d a b).map φ = P.readX (φ ∘ u) d a b := by
  have es : (P.L.sense u).map φ = P.L.sense (φ ∘ u) := by
    ext; simp [Layout.sense, apply_ite φ]
  have ex : ((Matrix.map (P.dirX d a b) (Int.castRingHom R))).map φ = (Matrix.map (P.dirX d a b) (Int.castRingHom S)) := by ext; simp
  rw [readX, Matrix.map_mul, es, ex, readX]
def target (E : P.B.W → ℂ) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear ℂ :=
  P.readX (P.link E) d a b * P.C⁻¹.val
end Readout
variable (m : ℕ)
def incrX (d : P.Addr) (a : d.Arg) (b : Bool) (j : P.Spine m) :=
  (Matrix.map (P.dirX d a b) (Int.castRingHom P.Zn)) * (P.frame j.1).val
def incrY (d : P.Addr) (b : Bool) (j : P.Spine m) :=
  P.L.dy (P.frame j.1) (P.dirY d b)
def mechY (d : P.Addr) (b : Bool) : P.GateMat m qbar :=
  P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom qbar)))
variable (u : P.T → qbar)
def mechX (d : P.Addr) (a : d.Arg) (b : Bool) : P.GateMat m qbar :=
  P.L.rawX P.padQ (P.incrX m d a b) (P.readX u d a b)
def letter {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) : Letter → P.GateMat m qbar
  | .X b => P.mechX m u d a b
  | .Y b => P.mechY m d b
  | .H b => P.mech g b
def raw {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) :=
  play (P.letter u g d a)
variable (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)
lemma exact_X :
    (P.sys E σ).X (P.F m σ) (P.dirX d a b) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.target E d a b) := by
  rw [System.X]
  simp_rw [dirX, sys_dx]
  rfl
lemma exact_Y :
    (P.sys E σ).Y (P.F m σ) (P.dirY d b) =
      P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))) := by
  have h (j : P.Spine m) : P.L.dy (P.F m σ j) (P.dirY d b) = P.incrY m d b j := by
    rw [F_eq, incrY, dy, dy, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [← map_inv, gale, MonoidHom.comp_apply, MonoidHom.comp_apply, linear_dirY]
  rw [System.Y, System.liftY, sys]
  dsimp only
  rw [C, linear_dirY]
  simp_rw [h]
lemma map_mechY :
    (P.mechY m d b).map (P.emb σ) = (P.sys E σ).Y (P.F m σ) (P.dirY d b) := by
  have h : ((Matrix.map (P.dirY d b) (Int.castRingHom qbar))).map (P.emb σ) = (Matrix.map (P.dirY d b) (Int.castRingHom ℂ)) := by ext; simp
  rw [exact_Y, mechY, map_rawY, h]
abbrev taps := P.emb 1 ∘ u
lemma map_mechX (h : P.emb σ ∘ u = P.taps u) :
    (P.mechX m u d a b).map (P.emb σ) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.readX (P.taps u) d a b) := by
  rw [mechX, map_rawX, map_readX, h]
  rw [funext (P.map_padQ σ)]
lemma play_map {m} (g : P.Instrument m) :
    (P.raw u g d a).map (P.emb σ) =
      play (fun l => (P.letter u g d a l).map (P.emb σ)) := by
  rw [raw, play_eq, play_eq]
  simp only [Matrix.map_mul]
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Build ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
open Fintype Instructions
def price (m : ℕ) : ℝ := (P.B.b : ℝ)^1200 * m
def allowance (m : ℕ) : ℝ := P.price m / (P.B.b : ℝ)^600
def token (m : ℕ) : ℝ := m / 1000
structure Timed (m : ℕ) : Prop where
  tight : P.Tight
  aux : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ)^200
  ports : 8 * logCard P.H ≤ (P.B.b : ℝ)^2000
  rate : 16 * P.rate ≤ ((P.B.b : ℝ)^600)⁻¹
  length : 1000 ≤ (m : ℝ)
  dim : Real.log (card (P.State m)) ≤ token m
  size : logCard (P.State m) ≤ P.price m ^ (0.00001 : ℝ)
  spend : (m : ℝ) ≤ P.allowance m
  refCost : P.price m ^ (0.99 : ℝ) ≤ m / 2
  saveCost : (P.B.b : ℝ)^1000 * P.price m ≤ P.A * (m : ℝ) / 2
  grad (d) : (P.grad d m).Small (token m)
  std (b) : MatSmall (token m) (P.std m b)
  y (d b) :
    MatSmall (token m) (P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))))
structure Tuned (m : ℕ) (u : P.T → qbar) (E : P.B.W → ℂ) : Prop where
  sep : P.Sep E
  ref : (P.refDecoder m sep).Small (token m)
  save (M) : (P.saveDecoder m M sep).Small (token m)
  x (M : P.Mode) (d a b) :
    MatSmall (token m) ((P.mechX m u d a b).map (P.emb M.σ))
  error (M : P.Mode) (d a b) :
    MatSmall (-(P.A * (m : ℝ)))
      ((P.grad d m).change (P.grad d m) ((P.mechX m u d a b).map (P.emb M.σ)) -
        (P.sys E M.σ).X (P.F m M.σ) (P.dirX d a b))
variable {m : ℕ}
def Affordable (u : P.T → qbar) (g : P.Instrument m) : Prop :=
  ∀ d, affineHeight (fun x : d.Arg × P.State m × P.State m => P.raw u g d x.1 x.2.1 x.2.2)
    ≤ P.allowance m
variable {P} {u : P.T → qbar} {E : P.B.W → ℂ}
  (T : P.Timed m) (U : P.Tuned m u E)
include T in
lemma Timed.token_one : 1 ≤ token m := by unfold token; linarith [T.length]
include T in
lemma Timed.token_le : token m ≤ P.allowance m := by
  refine le_trans ?_ T.spend
  unfold token; linarith [T.length]
variable (g : P.Instrument m) (M : P.Mode) (d : P.Addr) (a : d.Arg)
include T U
lemma small_letter (l) :
    MatSmall (2 * token m) ((P.letter u g d a l).map (P.emb M.σ)) := by
  have le : token m ≤ 2 * token m := by linarith [T.token_one]
  cases l
  case X => rw [letter]; exact (U.x M _ _ _).mono le
  case Y =>
    rw [letter, P.map_mechY m E, exact_Y]
    exact (T.y _ _).mono le
  case H b =>
    rw [letter]
    refine (P.mech_small g b M.σ (T.std b)).mono ?_
    rw [max_eq_right (by linarith [T.token_one, T.length])]
    linarith [T.token_one]
lemma small_raw :
    MatSmall (P.allowance m) ((P.raw u g d a).map (P.emb M.σ)) := by
  rw [play_map, play]
  refine (MatSmall.list_prod (fun l _ => small_letter T U g M d a l)).mono ?_
  rw [word_length]
  have := T.dim
  unfold token at *
  linarith only [this, T.length, T.spend]
lemma simulate
    (motion : Bool → P.GateMat m ℂ) (v : ℝ)
    (vlo : (m : ℝ) ≤ v) (vhi : v ≤ P.A * (m : ℝ))
    (comm : ∀ b, (P.grad d m).change (P.grad d m) (motion b) = motion b)
    (hH : ∀ b, Near (P.rel m) (-v) ((P.mech g b).map (P.emb M.σ)) (motion b))
    (G : P.Decoder m) (hG : G.Small (token m))
    (w : P.ModelMat m)
    (hw : RankErr (8 * P.rate) (G.change G (play (P.cmd m E M.σ d a motion))) w) :
    Near (card (P.State m) / (P.B.b : ℝ)^600) (-(v / 2))
      ((G.comp (P.grad d m)).change (G.comp (P.grad d m))
        ((P.raw u g d a).map (P.emb M.σ))) w := by
  let f l := (P.grad d m).change (P.grad d m) ((P.letter u g d a l).map (P.emb M.σ))
  have hf (l) : MatSmall (6 * token m) (f l) :=
    ((small_letter T U g M d a l).change (T.grad d) (T.grad d)).mono (by linarith only [T.dim])
  have hn (l) : Near (P.rel m) (6 * token m - v) (f l) (P.cmd m E M.σ d a motion l) := by
    unfold f
    cases l
    case X b =>
      rw [letter, cmd]
      exact (U.error M d a b).near.mono P.rel_nonneg (by linarith only [vhi, T.token_one])
    case Y b =>
      rw [letter, cmd, P.map_mechY m E, grad_Y]
      exact (Near.refl _ _).mono P.rel_nonneg le_rfl
    case H b =>
      rw [letter, cmd, ← comm]
      exact ((hH b).change (T.grad d) (T.grad d)).mono le_rfl (by linarith only [T.dim, T.token_one])
  have hv : 0 ≤ v := (Nat.cast_nonneg _).trans vlo
  rw [Coord.comp_change, play_map, play, Coord.change_list_prod]
  refine (((Near.list_prod hv (fun l _ => hn l) (fun l _ => hf l)).change hG hG).trans_lowRank
    hw.low).mono ?_ ?_
  · rw [G.card, rel, word_length]
    push_cast
    calc
      _ = card (P.State m) * (16 * P.rate) := by ring
      _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left T.rate (by positivity)
  · rw [word_length]
    have := T.dim
    unfold token at *
    linarith only [this, T.length, vlo]
omit T U
lemma A_mul_ge (P : Config) (m : ℕ) : (m : ℝ) ≤ P.A * (m : ℝ) :=
  le_mul_of_one_le_left (by positivity) (by exact_mod_cast P.Apos)
variable [NeZero m]
def columns (u : P.T → qbar) (g : P.Instrument m) : Columns P.B where
  S := P.State m
  wt := P.wt
  raw i k c := P.raw u g ⟨i,k,c⟩
  Aux := P.Aux
  Spine := P.Spine m
include T U
lemma reference :
    (columns u g).Reference P.s.β (P.price m) := by
  refine ⟨P.pad, P.κ, P.refDecoder m U.sep, P.refPad, U.ref.mono T.token_le, ?_⟩
  intro i k c x
  let d : P.Addr := ⟨i,k,c⟩
  have hs := simulate T U g P.home d x (P.refMotion m E) m le_rfl (P.A_mul_ge m)
    (fun b => by rw [ref_wire, grad_wire])
    (fun b => P.near_ref g E b)
    _ U.ref _ ((P.ref_decodes m d x U.sep (T.tight.hits d x)).mono
      (T.tight.fee.trans (by linarith only [P.rate_pos])))
  exact hs.mono le_rfl (neg_le_neg T.refCost)
lemma saving (hm : P.B.Masked M.pad) :
    (columns u g).Saving P.s.β (P.price m) M.σ.val := by
  refine ⟨(mem_GK _).mp M.fixed _ P.s.β_mem, fun i k c x => small_raw T U g M ⟨i,k,c⟩ x,
    M.pad, P.saveDecoder m M U.sep, hm, (U.save M).mono T.token_le, ?_⟩
  obtain ⟨w, hw, hH⟩ := P.near_save g E M
  intro i k c
  let d : P.Addr := ⟨i,k,c⟩
  refine ⟨fun x => play (P.plan m E M w d x),
    Braid.Ported.mono (P.port_play m E M w d) T.ports, fun x => ?_⟩
  have hs := simulate T U g M d x (P.saveMotion m E M w) (P.A * (m : ℝ)) (P.A_mul_ge m) le_rfl
    (fun b => by rw [saveMotion, grad_wire]) hH
    _ (U.save M) _ (P.save_decodes m M w d x U.sep hw T.tight)
  exact hs.mono le_rfl (neg_le_neg T.saveCost)
lemma valid_columns (hu : P.Affordable u g) :
    (columns u g).Valid P.s.β P.wtMax (P.price m) where
  wt_le := P.wt_le
  size := T.size
  aux_size := T.aux
  height i k c := hu ⟨i,k,c⟩
  reference := reference T U g
  saving := by
    rw [one_div]
    apply Often.mono P.saves le_rfl
    rintro σ ⟨h,h',pad,τ,hm,hr⟩
    exact saving T U g ⟨⟨σ,h'⟩,h,pad,τ,hr⟩ hm
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Issue ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter
open scoped Kronecker
variable (P : Config)
section
abbrev α := P.s.α
def seedTap : P.T → ℂ
  | (⟨i,k,j⟩,v) => P.s.u i k j v
lemma C_map :
    P.C.val.map P.α.ι = affMat P.s.d (P.s.V.P.val.map P.α.ι) 0 :=
  map_affMat_linear _ _ P.α.ι.toRingHom
lemma solder (d : P.Addr) (a : d.Arg) (b : Bool) :
    P.α.ι (P.signal d) • P.readX P.seedTap d a b =
      P.readX (P.link P.s.ev) d a b * P.C⁻¹.val.map P.α.ι := by
  suffices h :
      P.α.ι (P.signal d) • (P.readX P.seedTap d a b * P.C.val.map P.α.ι) =
      P.readX (P.link P.s.ev) d a b by
    rw [← h, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.map_mul,
      Units.mul_inv, Matrix.map_one, Matrix.mul_one] <;> simp
  ext i v
  refine congrFun (show P.α.ι (P.signal d) •
    ((P.readX P.seedTap d a b).row i ᵥ* P.C.val.map P.α.ι) =
    (P.readX (P.link P.s.ev) d a b).row i from ?_) v
  rw [signal, _root_.map_pow, C_map]
  rw [readX, readX, dirX, sense_x, sense_x, sum_vecMul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_vecMul, smul_comm]
  exact congrArg (_ • ·) (P.s.law _ _ j)
structure Feed where
  u : P.T → P.α.s.portableAlg
  E : ℕ → P.B.W → ℂ
  repU (t) : P.α.Rep (fun r => P.α.s.portableSpec r (u t)) (P.seedTap t)
  field (t) : ∀ᶠ r in P.α.ultra, (P.α.s.portableSpec r (u t) : ℂ) ∈ P.s.K
  repE (i) : P.α.Rep (fun r => E r i) (P.s.ev i)
lemma exists_feed : Nonempty P.Feed := by
  have tap (t : P.T) :
      ∃ z : P.α.s.portableAlg,
        P.α.Rep (fun r => P.α.s.portableSpec r z) (P.seedTap t) ∧
        ∀ᶠ r in P.α.ultra, (P.α.s.portableSpec r z : ℂ) ∈ P.s.K := by
    obtain ⟨⟨i,k,j⟩,v⟩ := t
    obtain ⟨x, hx, hr, hf⟩ := P.s.u_light i k j v
    obtain ⟨y, hy, he⟩ := hx.light'.floating.portable
    refine ⟨⟨y,hy⟩, hr.congr' he.symm, (he.and hf).mono fun r h => ?_⟩
    have e : (y r : ℂ) = x r := h.1
    exact show (y r : ℂ) ∈ P.s.K from e.symm ▸ h.2
  choose u hu hf using tap
  choose E hE using fun i => P.α.exists_rep (P.s.ev i)
  exact ⟨u, fun r i => E i r, hu, hf, hE⟩
lemma rep_sense {l : ℕ → P.T → ℂ} {l₀ : P.T → ℂ}
    (hl : ∀ t, P.α.Rep (fun r => l r t) (l₀ t))
    (x : P.L.XDir ℤ) (i j) :
    P.α.Rep (fun r => (P.L.sense (l r) * (Matrix.map x (Int.castRingHom ℂ))) i j)
      ((P.L.sense l₀ * (Matrix.map x (Int.castRingHom ℂ))) i j) := by
  simp_rw [P.L.sense_mul, dotProduct]
  apply Scale.rep_sum
  intro t _
  exact (hl t).mul (P.α.rep_qbar (x (i,t) j))
namespace Feed
variable {P} (f : P.Feed)
def wireTap (r : ℕ) := P.α.s.portableSpec r ∘ f.u
lemma stable :
    ∀ᶠ r in P.α.ultra, ∀ M : P.Mode, P.emb M.σ ∘ f.wireTap r = P.taps (f.wireTap r) :=
  (eventually_all.mpr f.field).mono fun r h M =>
    funext fun t =>
      congrArg qbar.val ((mem_GK _).mp M.fixed (f.wireTap r t) (h t))
lemma rep_link (t : P.T) :
    P.α.Rep (fun r => P.link (f.E r) t) (P.link P.s.ev t) := by
  obtain ⟨⟨i,k,j⟩,v⟩ := t
  simp only [link, vecMul, dotProduct]
  apply Scale.rep_sum
  intro a _
  apply Scale.Rep.mul _ (P.α.rep_qbar (P.s.M i j a v))
  apply Scale.rep_sum
  intro w _
  exact (f.repE w).mul (P.α.rep_qbar (P.B.T i k w a))
lemma rep_exact (x : P.L.XDir ℤ) (i j) :
    P.α.Rep (fun r =>
      (P.L.sense (P.link (f.E r)) * (Matrix.map x (Int.castRingHom ℂ)) * P.C⁻¹.val) i j)
      ((P.L.sense (P.link P.s.ev) * (Matrix.map x (Int.castRingHom ℂ)) * P.C⁻¹.val.map P.α.ι) i j) := by
  apply Scale.rep_sum
  intro k _
  exact (P.rep_sense f.rep_link x i k).mul (P.α.rep_const _)
variable (d : P.Addr) (a : d.Arg) (b : Bool)
def heard (r : ℕ) := P.readX (P.taps (f.wireTap r)) d a b
lemma rep_heard (i j) :
    P.α.Rep (fun r => f.heard d a b r i j) (P.readX P.seedTap d a b i j) :=
  P.rep_sense f.repU _ _ _
end Feed
lemma rep_xBlock (p : P.L.PadRule ℂ) (z)
    {x : ℕ → P.L.Shear ℂ} {x₀ : P.L.Shear ℂ}
    (hx : ∀ i j, P.α.Rep (fun r => x r i j) (x₀ i j)) (i j) :
    P.α.Rep (fun r => P.L.xBlock p z (x r) i j)
      (P.L.xBlock (fun t => (p t).map P.α.ι) z x₀ i j) := by
  let x' : P.L.Shear P.α.s.mildRing := of fun i j => ⟨_, (hx i j).mild⟩
  let p' := fun t => (p t).map P.α.s.mildConst
  have hres :
      (P.L.xBlock p' z x').map P.α.residue.toRingHom =
        P.L.xBlock (fun t => (p t).map P.α.ι) z x₀ := by
    rw [map_xBlock]
    refine congrArg₂ (fun q y => P.L.xBlock q z y) ?_ ?_
    · exact funext fun t => Matrix.ext fun _ _ => P.α.valSeq_const _
    · exact Matrix.ext fun i j => (hx i j).2
  rw [← hres, map_apply]
  apply (P.α.rep_residue _).congr
  intro r
  exact congrFun (congrFun (P.L.map_xBlock p' z x' (P.α.s.mildSpec r).toRingHom) i) j
namespace Feed
variable {P} (f : P.Feed) (d : P.Addr) (a : d.Arg) (b : Bool)
lemma mild_heard (p z i j) :
    P.α.s.Mild (fun r => P.L.xBlock p z (f.heard d a b r) i j) :=
  (P.rep_xBlock p z (f.rep_heard d a b) i j).mild
lemma residual (p z i j) :
    P.α.s.Tiny (fun r =>
      P.L.xBlock p z (P.signal d • f.heard d a b r) i j -
      P.L.xBlock p z (P.target (f.E r) d a b) i j) := by
  have hs (i j) :
      P.α.Rep (fun r => (P.signal d • f.heard d a b r) i j)
        ((P.α.ι (P.signal d) • P.readX P.seedTap d a b) i j) :=
    (P.α.rep_const (P.signal d)).mul (f.rep_heard d a b i j)
  rw [P.solder d a b] at hs
  exact ((P.rep_xBlock p z hs i j).eq_iff_tiny
    (P.rep_xBlock p z (f.rep_exact (P.dirX d a b)) i j)).mp rfl
lemma height_xBlock (p z i j) :
    P.α.s.HeightO (fun r =>
      P.L.xBlock p z (P.readX (f.wireTap r) d a b) i j) := by
  let p' := fun t => (p t).map (algebraMap qbar P.α.s.portableAlg)
  let N := P.L.xBlock p' z (P.readX f.u d a b)
  have he (r) :
      P.L.xBlock p z (P.readX (f.wireTap r) d a b) =
      N.map (P.α.s.portableSpec r).toRingHom := by
    rw [map_xBlock, map_readX]
    rfl
  simp_rw [he]
  exact (P.α.s.portableSpec_portable (N i j)).height
end Feed
end
section
open Fintype Real
def length (n : ℕ × ℕ) := n.1 * P.α.h n.2
abbrev tick (n : ℕ × ℕ) := token (P.length n)
abbrev along : Filter (ℕ × ℕ) := atTop.curry P.α.ultra
lemma length_top : Tendsto P.length P.along atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (P.α.pos n.2))
    (tendsto_fst.mono_left curry_le_prod)
lemma tick_top : Tendsto P.tick P.along atTop :=
  (tendsto_natCast_atTop_atTop.comp P.length_top).atTop_div_const (by norm_num)
lemma along_ultra : Tendsto Prod.snd P.along P.α.s.U :=
  tendsto_snd.mono_left curry_le_prod
lemma tick_nonneg (n) : 0 ≤ P.tick n := by unfold tick token; positivity
lemma tick_gain (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, c * P.α.s.B n.2 ≤ P.tick n / d := by
  rw [along, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1000*d*c))]
    with k hk
  exact Eventually.of_forall fun r => by
    rw [le_div_iff₀ hd, tick, token, le_div_iff₀ (by norm_num)]
    simp only [Scale.s_B, length, Nat.cast_mul]
    calc
      _ = 1000*d*c * (P.α.h r : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)
lemma tick_for_mild {x : ℕ → ℂ} (hx : P.α.s.Mild x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, ‖x n.2‖ ≤ exp (P.tick n / d) := by
  obtain ⟨c, _, h⟩ := P.α.s.mild_iff.mp hx
  filter_upwards [P.along_ultra.eventually h, P.tick_gain c hd] with n hn hle
  exact hn.trans (exp_le_exp.mpr hle)
lemma tick_for_sep {x : ℕ → ℂ} (hx : ¬ P.α.s.Tiny x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, exp (-(P.tick n / d)) ≤ ‖x n.2‖ := by
  obtain ⟨c, _, h⟩ := P.α.s.not_tiny_iff.mp hx
  filter_upwards [P.along_ultra.eventually h, P.tick_gain c hd] with n hn hle
  exact le_trans (exp_le_exp.mpr (by rwa [neg_mul, neg_le_neg_iff])) hn
lemma tiny_along {x : ℕ → ℂ} (hx : P.α.s.Tiny x) :
    ∀ᶠ n in P.along, ‖x n.2‖ ≤ exp (-(P.A * (P.length n : ℝ))) := by
  rw [along, eventually_curry_iff]
  exact Eventually.of_forall fun k => by
    simpa only [Scale.s_U, Scale.s_B, neg_mul, mul_assoc, length, Nat.cast_mul]
      using P.α.s.tiny_iff.mp hx (P.A * (k : ℝ))
lemma ev_sep : P.Sep P.s.ev := by
  intro x y h
  have he := linearIndependent_iffₛ.mp P.s.ev_indep
    (fun i => ((x i).val : ℚ)) (fun i => ((y i).val : ℚ)) (by
      simpa only [Rat.cast_natCast, Rat.smul_def, node, dotProduct, mul_comm] using h)
  funext i
  exact ZMod.val_injective _ (by exact_mod_cast he i)
namespace Feed
variable {P} (f : P.Feed)
lemma rep_node (x : P.Nodes) :
    P.α.Rep (fun r => P.node (f.E r) x) (P.node P.s.ev x) := by
  apply Scale.rep_sum
  intro i _
  exact (f.repE i).mul (P.α.rep_qbar (x i).val)
lemma tame {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, Grid.Tame (P.tick n / d) (P.node (f.E n.2)) := by
  have hu := eventually_all.mpr fun x => P.tick_for_mild (f.rep_node x).mild hd
  have hl :
      ∀ᶠ n in P.along, ∀ x y : P.Nodes, x ≠ y →
        exp (-(P.tick n / d)) ≤ ‖P.node (f.E n.2) x - P.node (f.E n.2) y‖ := by
    simp only [eventually_all]
    exact fun x y h => P.tick_for_sep
      (mt ((f.rep_node x).eq_iff_tiny (f.rep_node y)).mpr (P.ev_sep.ne h)) hd
  exact (hu.and hl).mono fun n h => ⟨div_nonneg (P.tick_nonneg _) hd.le, h.1, h.2⟩
private lemma soaks (P : Config) (c d : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in P.along, c * (P.tick n / e) + d ≤ P.tick n / 3 := by
  obtain ⟨e, he⟩ := exists_gt (max (6*c) 0)
  obtain ⟨he, ep⟩ := max_lt_iff.mp he
  refine ⟨e, ep, ?_⟩
  filter_upwards [P.tick_top.eventually (eventually_ge_atTop (6*d))] with n hn
  have h : 6*c * (P.tick n / e) ≤ P.tick n := by
    rw [← mul_div_assoc, div_le_iff₀ ep, mul_comm _ e]
    exact mul_le_mul_of_nonneg_right he.le (P.tick_nonneg _)
  linarith
lemma sonde_ok :
    ∀ᶠ n in P.along, ∃ he : P.Sep (f.E n.2), ∀ M, (P.sonde he M).Small (P.tick n / 3) := by
  obtain ⟨e, ep, h⟩ := soaks P (card P.L.Cell * (P.pages * 2))
    (card P.L.Cell * (P.pages + log (card P.B.Label)))
  filter_upwards [h, f.tame ep] with n hn ht
  refine ⟨ht.injective, fun M =>
    (P.L.grid_small _ (P.wave_small ht.injective ht (P.freq M))).mono ?_⟩
  exact le_trans (le_of_eq (by ring)) hn
section Gauge
variable (a : GL P.T P.Zn) (c : P.Znˣ)
private def exactSys (r : ℕ) : P.L.System where
  C := P.C
  ℓ := P.link (f.E r)
  twist := a
  p := P.padC c
  padRep := P.padC_rep c
private abbrev MildMat (P : Config) (g : ℕ → Matrix P.L.Reg P.L.Reg ℂ) :=
  ∀ i j, P.α.s.Mild (fun r => g r i j)
private lemma mild_mat_mul {g h} (hg : MildMat P g) (hh : MildMat P h) :
    MildMat P (fun r => g r * h r) := by
  intro i j
  apply ExpScale.mild_sum
  exact fun k _ => (hg i k).mul (hh k j)
private lemma mild_XB (x y) :
    MildMat P (fun r => (f.exactSys a c r).XB x y) :=
  fun i j => (P.rep_xBlock (P.padC c)
    ((P.L.repeatRows a).val * (Matrix.map x (Int.castRingHom P.Zn)) * y) (f.rep_exact x) i j).mild
private lemma mild_HB (g) :
    MildMat P (fun r => (f.exactSys a c r).HB g) :=
  fun i j => P.α.s.mild_const ((f.exactSys a c 0).HB g i j)
private lemma mild_YB (y) :
    MildMat P (fun r => (f.exactSys a c r).YB y) :=
  fun i j => P.α.s.mild_const ((f.exactSys a c 0).YB y i j)
private lemma here_eventually (s : P.L.Shell P.H) :
    ∀ᶠ n in P.along, (P.baseChart.here (f.exactSys a c n.2) s).Small (P.tick n / 3) := by
  let g r := P.baseChart.here (f.exactSys a c r) s
  let x := P.baseChart.repX (f.exactSys a c 0) s
  have h : MildMat P (fun r => (g r).mat) := mild_mat_mul (f.mild_HB a c (P.tile s.2))
    (mild_mat_mul (f.mild_YB a c (P.baseChart.lo s)) (f.mild_XB a c x (P.baseChart.hi s)))
  have h' : MildMat P (fun r => (g r).inv) := mild_mat_mul (f.mild_XB a c (-x) (P.baseChart.hi s))
    (mild_mat_mul (f.mild_YB a c (-P.baseChart.lo s)) (f.mild_HB a c (P.tile s.2)⁻¹))
  have low (m) (hm : MildMat P m) :
      ∀ᶠ n in P.along, MatSmall (P.tick n / 3) (m n.2) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => P.tick_for_mild (hm i j) (by norm_num)
  exact ((low _ h).and (low _ h')).mono fun _ h => ⟨h.1,h.2⟩
end Gauge
lemma gauges_ok :
    ∀ᶠ n in P.along, ∃ he : P.Sep (f.E n.2),
      (P.refDecoder (P.length n) he).Small (P.tick n) ∧
      ∀ M, (P.saveDecoder (P.length n) M he).Small (P.tick n) := by
  have hr := eventually_all.mpr fun a => eventually_all.mpr fun c =>
    eventually_all.mpr (f.here_eventually a c)
  filter_upwards [f.sonde_ok, hr,
    P.tick_top.eventually (eventually_ge_atTop (3 * log (card P.L.Reg)))] with n hg hn hd
  obtain ⟨he, hs⟩ := hg
  refine ⟨he, ?_, fun M => ?_⟩
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    exact Coord.blockDiagonal_small fun _ => (hs P.home).mono (by linarith [P.tick_nonneg n])
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    refine Coord.blockDiagonal_small fun s => ?_
    have hl :
        ((P.chart _ M.σ).here (P.sys (f.E n.2) M.σ) s).Small (P.tick n / 3) :=
      hn (P.twist M.σ) (P.cyc M.σ) (s.1, P.head _ M s.2)
    exact (hl.comp (hs M)).mono (by linarith)
lemma tune :
    ∀ᶠ n in P.along, P.Tuned (P.length n) (f.wireTap n.2) (f.E n.2) := by
  have low :
      ∀ᶠ n in P.along, ∀ c z d a b, MatSmall (P.tick n)
        (P.L.xBlock (P.padC c) z (f.heard d a b n.2)) := by
    simp only [MatSmall, eventually_all]
    intro c z d a b i j
    simpa using P.tick_for_mild (f.mild_heard d a b (P.padC c) z i j) one_pos
  have err :=
    eventually_all.mpr fun c => eventually_all.mpr fun z => eventually_all.mpr fun d =>
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
    P.tiny_along (f.residual d a b (P.padC c) z i j)
  filter_upwards [P.along_ultra.eventually f.stable, f.gauges_ok, low, err]
    with n h hg hl he
  obtain ⟨sep, h₁, h₂⟩ := hg
  refine ⟨sep, h₁, h₂, fun M d a b => ?_, fun M d a b => ?_⟩
  · rw [P.map_mechX _ _ _ _ _ _ (h M)]
    apply MatSmall.route
    exact fun _ => hl _ _ d a b
  · rw [P.map_mechX _ _ _ _ _ _ (h M), grad_X, exact_X]
    intro i j
    rw [Matrix.sub_apply, rawX, rawX, route_apply, route_apply]
    split_ifs
    · exact he _ _ d a b i.1 j.1
    · rw [sub_zero, norm_zero]; exact exp_nonneg _
end Feed
end
section
open Instructions Real
private lemma tick_matHeight {X m n : Type} [Fintype X] [Fintype m] [Fintype n]
    (g : ℕ → X → Matrix m n qbar)
    (h : ∀ x i j, P.α.s.HeightO (fun r => g r x i j)) :
    ∀ᶠ n in P.along, MatHeight (P.tick n) (g n.2) := by
  obtain ⟨c, _, hc⟩ := P.α.s.isBigO_B_iff.mp
    (ExpScale.affineHeightO (fun z : X × m × n => h z.1 z.2.1 z.2.2))
  filter_upwards [P.along_ultra.eventually hc, P.tick_gain c one_pos] with k hk he
  exact matHeight_iff.mpr ((le_abs_self _).trans (hk.trans (by simpa using he)))
private lemma height_magnetX (f : P.Feed) :
    ∀ᶠ n in P.along, ∀ d b,
      MatHeight (P.tick n) (fun a => P.mechX (P.length n) (f.wireTap n.2) d a b) := by
  simp only [eventually_all]
  intro d b
  let g r (x : d.Arg × P.L.ZDir P.Zn) :=
    P.L.xBlock P.padQ x.2 (P.readX (f.wireTap r) d x.1 b)
  filter_upwards [P.tick_matHeight g (fun _ => f.height_xBlock _ _ _ _ _)] with n hn
  refine hn.restrict fun a i j => ?_
  rw [mechX, rawX, route_apply]
  split_ifs
  · exact fun _ => ⟨(a,_), _, _, rfl⟩
  · simp
private lemma height_magnetY :
    ∀ᶠ n in P.along, ∀ d b, SmallHeight (P.tick n) (P.mechY (P.length n) d b) := by
  simp only [eventually_all]
  intro d b
  filter_upwards [P.tick_matHeight
    (fun _ (_ : Unit) => P.L.yBlock ((Matrix.map (P.dirY d b) (Int.castRingHom qbar))))
    (fun _ _ _ => P.α.s.heightO_const _)] with n hn
  refine hn.restrict fun _ i j => ?_
  rw [mechY, rawY, route_apply]
  split_ifs
  · exact fun _ => ⟨(), _, _, rfl⟩
  · simp
structure CanIssue : Prop where
  timed : ∀ᶠ m in atTop, P.Timed m
  drive (m : ℕ) : P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16
  cost : 2 ≤ P.repCost
  rep : SmallRep P.repCost P.rep
variable {P} (W : P.CanIssue)
include W
set_option synthInstance.maxSize 1024 in
private lemma height_mech {m} (g : P.Instrument m) (b) :
    SmallHeight (P.allowance m / 16) (P.mech g b) := by
  have hh : MatHeight (P.allowance m / 16) g.mat :=
    matHeight_iff.mpr (g.height.trans (W.drive m))
  rw [mech, inflate, ← add_zero (_ / _)]
  exact ((hh.eval _).kronecker SmallHeight.one).reindex _ _
private lemma issue (f : P.Feed) :
    ∀ᶠ n in P.along, ∃ C : Columns P.B, C.Valid P.s.β P.wtMax (P.price (P.length n)) := by
  have instr : ∀ᶠ m in atTop, Nonempty (P.Instrument m) :=
    ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono
      fun _ h => P.works.gate W.cost h.1 h.2 W.rep
  filter_upwards [P.height_magnetX f, P.height_magnetY, f.tune,
    P.length_top.eventually (eventually_gt_atTop 0), P.length_top.eventually W.timed,
    P.length_top.eventually instr] with n hX hY U hz T hg
  have : NeZero (P.length n) := ⟨hz.ne'⟩
  obtain ⟨g⟩ := hg
  refine ⟨_, valid_columns T U g ?_⟩
  intro d
  have le : P.tick n ≤ P.allowance (P.length n) / 16 := by
    unfold tick token; linarith [T.spend, T.length]
  have hh (l) : MatHeight (P.allowance (P.length n) / 16)
      (fun a => P.letter (f.wireTap n.2) g d a l) := by
    cases l <;> simp only [letter]
    case X => exact (hX _ _).mono le
    case Y => exact ((hY _ _).mono le).const
    case H => exact (height_mech W g _).const
  refine ((MatHeight.list_prod (l := word) (fun l _ => hh l)).mono ?_).affineHeight_le
  rw [word_length]
  linarith [T.dim]
lemma CanIssue.frequent :
    ∃ᶠ D in atTop, ∃ C : Columns P.B, C.Valid P.s.β P.wtMax D := by
  obtain ⟨f⟩ := P.exists_feed
  have hp : Tendsto (P.price ∘ P.length) P.along atTop :=
    (tendsto_natCast_atTop_atTop.comp P.length_top).const_mul_atTop
      (by have := NeZero.pos P.B.b; positivity)
  intro h
  obtain ⟨k,hk⟩ := (eventually_curry_iff.mp ((issue W f).and (hp.eventually h))).exists
  obtain ⟨r,h₁,h₂⟩ := hk.exists
  exact h₂ h₁
end
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Budget ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix MatrixApprox PolyAction Fintype
open Real (log exp)
open scoped Kronecker
namespace MatrixApprox
open Arith Emb
variable {K m n I J X Y σ τ : Type*}
variable {a b : ℝ}
inductive Pin [Zero K] [One K] (A : Matrix m n K) : K → Prop where
  | zero : Pin A 0
  | one : Pin A 1
  | entry (i j) : Pin A (A i j)
inductive ViaAffine (σ τ : Type*) [Fintype σ] (d : ℕ) [CommSemiring K] (A : Matrix m n K) :
    K → Prop where
  | zero : ViaAffine σ τ d A 0
  | one : ViaAffine σ τ d A 1
  | coeff (M : Matrix τ σ K) (u : τ → K)
    (_ : ∀ i j, Pin A (M i j)) (_ : ∀ i, Pin A (u i)) (p q) :
    ViaAffine σ τ d A (affMat d M u p q)
variable [Fintype σ] {d : ℕ}
lemma MatSmall.viaAffine [NormedField K] {A : Matrix m n K} {B : Matrix I J K}
    (h : MatSmall a A) (ha : 0 ≤ a) (hb : ∀ i j, ViaAffine σ τ d A (B i j)) :
    MatSmall (d * (log (card σ + 1) + a)) B := by
  have ha1 := Real.one_le_exp ha
  have hh {z} (hz : Pin A z) : ‖z‖ ≤ exp a := by
    cases hz
    · rw [norm_zero]; exact Real.exp_nonneg _
    · rw [norm_one]; exact ha1
    · apply h
  intro i j
  have hz := hb i j
  generalize B i j = z at *
  cases hz with
  | zero => rw [norm_zero]; exact Real.exp_nonneg _
  | one =>
    rw [norm_one]
    apply Real.one_le_exp
    exact mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg (by simp)) ha)
  | coeff M u hM hu p q =>
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact norm_affMat_le ha1 (fun i j => hh (hM i j)) (fun i => hh (hu i)) p q
variable [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
lemma MatHeight.viaAffine {A : X → Matrix m n K} {B : X → Matrix I J K}
    (h : MatHeight a A) (hb : ∀ x i j, ViaAffine σ τ d (A x) (B x i j)) :
    MatHeight (d * (log (card σ + 1) + a)) B := by
  obtain ⟨f,hf,h⟩ := h
  have hn : 0 ≤ log (card σ + 1) := Real.log_nonneg (by simp)
  have g := ((Budget.arch hn).add hf).const_mul (Nat.cast_nonneg (α := ℝ) d)
  refine ⟨_,g, fun v x i j => ?_⟩
  have hv := Real.one_le_exp (hf.nonneg v)
  have hh {z} (hz : Pin (A x) z) : v.abv z ≤ exp (f v) := by
    cases hz
    · rw [map_zero]; exact Real.exp_nonneg _
    · rw [map_one]; exact hv
    · apply h
  have hz := hb x i j
  generalize B x i j = z at *
  cases hz with
  | zero => rw [map_zero]; exact Real.exp_nonneg _
  | one => rw [map_one]; exact Real.one_le_exp (g.nonneg v)
  | coeff M u hM hu p q =>
    simp only [Real.exp_nat_mul, arch]
    split
    · rw [Real.exp_add, Real.exp_log (by positivity)]
      refine seminorm_affMat_le (by simp) (one_le_mul_of_one_le_of_one_le (by simp) hv)
        (fun i => ?_) p q
      rw [add_mul, one_mul]
      refine add_le_add ?_ (hh (hu i))
      exact (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hh (hM i j))).trans (by simp)
    · rw [zero_add]
      exact seminorm_affMat_nonarch_le (v.isNonarchimedean ‹_›) (by simp)
        hv (fun i j => hh (hM i j)) (fun i => hh (hu i)) p q
lemma MatHeight.sumElim {A : X → Matrix m n K} {B : Y → Matrix m n K}
    (h : MatHeight a A) (h' : MatHeight b B) : MatHeight (a+b) (Sum.elim A B) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,h'⟩ := h'
  refine ⟨_,hf.add hg, ?_⟩
  rintro v (x|y) i j
  · exact (h v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.nonneg v)))
  · exact (h' v y i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.nonneg v)))
end MatrixApprox
namespace Exponential.Lift
variable {m n K : Type*} [CommSemiring K]
namespace Book
variable (b : Book)
abbrev Via (A : Matrix m n K) :=
  ViaAffine (b.σ ⊕ b.τ) (b.σ ⊕ b.τ) b.d A
lemma via_act {A : Matrix m n K}
    {g : Matrix b.σ b.σ K} {ℓ : Matrix b.τ b.σ K} {t : K}
    {u : b.σ → K} {v : b.τ → K}
    (hg : ∀ i j, Pin A (g i j)) (hℓ : ∀ i j, Pin A (ℓ i j)) (ht : Pin A t)
    (hu : ∀ i, Pin A (u i)) (hv : ∀ i, Pin A (v i))
    (p q) : b.Via A (b.act g ℓ t u v p q) := by
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp]
    by_cases h : b.raw g ℓ t u v p q = 0
    · rw [h]; exact .zero
    have hq := (b.support g ℓ t u v hp (b.powers q) (MvPolynomial.mem_support_iff.mpr h)).1
    refine ViaAffine.coeff (b.lin g ℓ t) (Sum.elim u v) ?_ ?_ ⟨_,hp⟩ ⟨_,hq⟩
    · rintro (i|i) (j|j)
      · exact hg i j
      · exact Pin.zero
      · exact hℓ i j
      · simp [lin, one_apply]; split <;> [exact ht; exact Pin.zero]
    · rintro (i|i) <;> [exact hu i; exact hv i]
  · rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split
    · exact .one
    · exact .zero
end Book
namespace Layout
variable (L : Layout) {H : Type} [DecidableEq H]
private lemma pin_one {a : Type*} [DecidableEq a] {A : Matrix m n K} (i j : a) :
    Pin A ((1 : Matrix a a K) i j) := by
  rw [one_apply]; split <;> [exact .one; exact .zero]
private lemma pin_copies {a : Type*} [DecidableEq a] {A : Matrix m n K}
    (i : a × m) (j : a × n) : Pin A ((1 ⊗ₖ A) i j) := by
  simp [one_apply]
  split <;> [exact .entry ..; exact .zero]
lemma via_rawX {p : L.PadRule K}
    (hp : ∀ z i j, L.padAll p z i j = 0 ∨ L.padAll p z i j = 1)
    (dx : H → L.XDir L.Zn) (r : L.Shear K) (i j) :
    L.book.Via r (L.rawX p dx r i j) := by
  rw [rawX, route_apply]
  split
  · rw [xBlock, kroneckerMap_apply]
    rcases hp (dx j.2.2 * j.2.1.2) i.1.2 j.1.2 with h | h
    · rw [h, mul_zero]; exact .zero
    rw [h, mul_one]
    apply L.book.via_act pin_one pin_copies .one (fun _ => Pin.zero) (fun _ => Pin.zero)
  · exact .zero
lemma via_rawY (dy : H → L.YDir L.Zn) (v : L.YDir K) (i j) :
    L.book.Via v (L.rawY dy v i j) := by
  rw [rawY, route_apply]
  simp [yBlock, one_apply]
  split_ifs
  · apply L.book.via_act pin_one (fun _ _ => Pin.zero) .one _ (fun _ => Pin.zero)
    exact fun k => Pin.entry k.2 k.1
  all_goals exact .zero
lemma System.via_refH {L : Layout} (S : L.System) (a : GL L.V ℤ) (g : Equiv.Perm H) (i j) :
    L.book.Via (S.lin a) (S.refH a g i j) := by
  rw [System.refH, route_apply]
  simp [HB, hBlock, one_apply]
  split_ifs
  · apply L.book.via_act pin_copies (fun _ _ => Pin.zero) .one
      (fun _ => Pin.zero) (fun _ => Pin.zero)
  all_goals exact .zero
lemma card_XY :
    card L.XY = L.n ^ (card L.Lens * card L.V + card L.V * card L.Col) := by
  rw [card_prod, pow_add, card_congr (Matrix.of (m := L.Lens)).symm,
    card_congr (Matrix.of (m := L.V)).symm]
  simp only [card_fun, Zn, ZMod.card, pow_mul']
end Layout
end Exponential.Lift
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Close ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
namespace Config
open Probe Drive PolyAction MatrixApprox Layout Instructions
open Matrix Filter Fintype Real
open scoped Kronecker
variable (P : Config)
private lemma self_le_exp_real (x : ℝ) : x ≤ exp x := by
  linarith [add_one_le_exp x]
private lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by
  linarith [add_one_le_exp (1 : ℝ)]
private lemma log_two_le_one : log (2 : ℝ) ≤ 1 :=
  (log_le_iff_le_exp (by norm_num)).mpr two_le_exp_one
private lemma b_ge_100000 : 100000 ≤ P.B.b := by
  have h1 : (100000 : ℝ) ≤ (2 : ℝ) ^ 17 := by norm_num
  have h2 : (2 : ℝ) ^ 17 ≤ (2 : ℝ) ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ 1000 ≤ exp 1000 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_one 1000
    rw [← exp_nat_mul] at h
    norm_num at h
    exact h
  exact_mod_cast (h1.trans (h2.trans (h3.trans P.large)))
private lemma b_real_ge_100000 : (100000 : ℝ) ≤ (P.B.b : ℝ) := by
  exact_mod_cast P.b_ge_100000
private lemma b_real_ge_one : (1 : ℝ) ≤ (P.B.b : ℝ) := by
  linarith [P.b_real_ge_100000]
private lemma b_pos_real : (0 : ℝ) < (P.B.b : ℝ) := by
  linarith [P.b_real_ge_100000]
private lemma b_nat_pow_mono {m n : ℕ} (h : m ≤ n) : P.B.b ^ m ≤ P.B.b ^ n :=
  Nat.pow_le_pow_right (by have := P.b_ge_100000; omega) h
private lemma b_pow_mono {m n : ℕ} (h : m ≤ n) :
    (P.B.b : ℝ) ^ m ≤ (P.B.b : ℝ) ^ n :=
  pow_le_pow_right₀ P.b_real_ge_one h
private lemma b_pow_le_exp (k : ℕ) :
    (P.B.b : ℝ) ^ k ≤ exp ((k : ℝ) * (P.B.b : ℝ)) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (self_le_exp_real _) k
private lemma log_b_le : log (P.B.b : ℝ) ≤ (P.B.b : ℝ) := by
  linarith [log_le_sub_one_of_pos P.b_pos_real]
lemma pop : 0 < P.B.n := NeZero.pos _
lemma cardW : card P.B.W ≤ P.B.b := by
  simpa using P.valid.card_W
lemma cardI (i) : card (P.B.I i) ≤ P.B.b := by
  simpa using P.valid.card_I i
lemma cardV : card P.V ≤ P.B.b := by
  simpa using P.s.card_Mon
lemma cardInputs : card P.s.ι ≤ P.B.b := by
  simpa using P.s.card_ι
lemma cardCol : card P.B.Col = P.B.b ^ 500 := (card_fin _).trans P.valid.c_eq
lemma cardAxis : card P.L.Axis ≤ P.B.b ^ 502 := by
  rw [card_prod]
  change card P.B.Col * card P.V ≤ _
  calc
    card P.B.Col * card P.V ≤ P.B.b ^ 500 * P.B.b := by
      rw [P.cardCol]; exact Nat.mul_le_mul_left _ P.cardV
    _ = P.B.b ^ 501 := by ring
    _ ≤ P.B.b ^ 502 := P.b_nat_pow_mono (by omega)
lemma cardCell : card P.L.Cell ≤ P.B.b ^ 10502 := by
  rw [card_prod, card_fin P.B.r]
  change card P.B.Col * P.B.r ≤ _
  rw [P.cardCol, P.valid.r_eq]
  have hb2 : 2 ≤ P.B.b := by have := P.b_ge_100000; omega
  calc
    P.B.b ^ 500 * (2 * P.B.b ^ 10000) = 2 * P.B.b ^ 10500 := by ring
    _ ≤ P.B.b * P.B.b ^ 10500 := Nat.mul_le_mul_right _ hb2
    _ = P.B.b ^ 10501 := by ring
    _ ≤ P.B.b ^ 10502 := P.b_nat_pow_mono (by omega)
lemma cardKey : card P.Key ≤ P.B.b ^ 5 := by
  rw [card_sigma]
  have hslot : P.B.L ≤ P.B.b := P.valid.L_eq.trans_le P.valid.b_low
  have hs : P.B.s ≤ P.B.b := (Nat.le_self_pow (by omega) _).trans P.valid.b_low
  have hib := P.valid.ib_le.trans hs
  have hb2 : 2 ≤ P.B.b := by have := P.b_ge_100000; omega
  calc
    _ ≤ ∑ _i : P.B.Island, P.B.b * P.B.b := Finset.sum_le_sum fun i _ => by
      rw [card_prod, card_fin]
      exact Nat.mul_le_mul hslot (P.cardI i)
    _ = (P.B.ib + 1) * (P.B.b * P.B.b) := by
      rw [Finset.sum_const, Finset.card_univ, card_option, card_fin, smul_eq_mul]
    _ ≤ (2 * P.B.b) * (P.B.b * P.B.b) := by
      have : P.B.ib + 1 ≤ 2 * P.B.b := by omega
      exact Nat.mul_le_mul_right _ this
    _ ≤ (P.B.b * P.B.b) * (P.B.b * P.B.b) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb2)
    _ = P.B.b ^ 4 := by ring
    _ ≤ P.B.b ^ 5 := P.b_nat_pow_mono (by omega)
lemma cardLens : card P.L.Lens ≤ P.B.b ^ 10010 := by
  rw [card_prod, card_prod, card_fin]
  have hb2 : 2 ≤ P.B.b := by have := P.b_ge_100000; omega
  calc
    P.B.r * (card P.Key * card P.V) ≤ (2 * P.B.b ^ 10000) * (P.B.b ^ 5 * P.B.b) := by
      rw [P.valid.r_eq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul P.cardKey P.cardV)
    _ = 2 * P.B.b ^ 10006 := by ring
    _ ≤ P.B.b * P.B.b ^ 10006 := Nat.mul_le_mul_right _ hb2
    _ = P.B.b ^ 10007 := by ring
    _ ≤ P.B.b ^ 10010 := P.b_nat_pow_mono (by omega)
lemma powerPage : P.degree = P.pages * P.B.b ^ 50000 := P.degree_eq
lemma pages_pos : 0 < P.pages := NeZero.pos _
lemma degree_pos : 0 < P.degree := by
  rw [P.powerPage]; exact Nat.mul_pos P.pages_pos (pow_pos (NeZero.pos _) _)
lemma pages_log : log P.pages ≤ (P.B.b : ℝ) ^ 103 := by
  unfold pages
  rw [Nat.cast_pow, log_pow]
  have hW : (card P.B.W : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardW
  have hn : 0 ≤ log (P.B.n : ℝ) := log_natCast_nonneg _
  calc
    (card P.B.W : ℝ) * log (P.B.n : ℝ) ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 101 :=
      mul_le_mul hW P.valid.n_high hn (by positivity)
    _ = (P.B.b : ℝ) ^ 102 := by ring
    _ ≤ (P.B.b : ℝ) ^ 103 := P.b_pow_mono (by omega)
lemma degree_log : log (P.degree + 1) ≤ (P.B.b : ℝ) ^ 104 := by
  have hd_pos : (0 : ℝ) < (P.degree : ℝ) := by exact_mod_cast P.degree_pos
  have hdeg1 : (P.degree : ℝ) + 1 ≤ 2 * (P.degree : ℝ) := by
    have : (1 : ℝ) ≤ (P.degree : ℝ) := by exact_mod_cast P.degree_pos
    linarith
  have hlog : log ((P.degree : ℝ) + 1) ≤ log 2 + log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ) := by
    calc
      log ((P.degree : ℝ) + 1) ≤ log (2 * (P.degree : ℝ)) :=
        log_le_log (by positivity) hdeg1
      _ = log 2 + log (P.degree : ℝ) := log_mul (by norm_num) hd_pos.ne'
      _ = log 2 + (log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ)) := by
        rw [P.powerPage, Nat.cast_mul, Nat.cast_pow,
          log_mul (by exact_mod_cast P.pages_pos.ne') (pow_pos P.b_pos_real _).ne', log_pow]
        norm_num
      _ = log 2 + log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ) := by ring
  have hb := P.b_real_ge_100000
  have hb2 : 1 + 50000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 103 := by
    have h1 : 1 + 50000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith
    exact h1.trans (P.b_pow_mono (by omega))
  have hb104 : 2 * (P.B.b : ℝ) ^ 103 ≤ (P.B.b : ℝ) ^ 104 := by
    have h1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith)
      (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 103)
    have h2 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 103 = (P.B.b : ℝ) ^ 104 := by ring
    linarith
  linarith [hlog, log_two_le_one, P.pages_log, P.log_b_le]
lemma lower_log : logCard P.L.book.Lower ≤ (P.B.b : ℝ) ^ 610 := by
  rw [logCard_eq_log_fintype_card]
  change log (card (Mon P.L.Axis P.degree)) ≤ _
  have hcard : (card (Mon P.L.Axis P.degree) : ℝ) ≤ ((P.degree : ℝ) + 1) ^ card P.L.Axis := by
    exact_mod_cast Mon.card_le P.L.Axis P.degree
  have hpos : (0 : ℝ) < (card (Mon P.L.Axis P.degree) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Mon P.L.Axis P.degree)
  have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
  have hlog0 : 0 ≤ log ((P.degree : ℝ) + 1) := log_nonneg (by linarith [show (0 : ℝ) ≤ P.degree by positivity])
  calc
    log (card (Mon P.L.Axis P.degree)) ≤ log (((P.degree : ℝ) + 1) ^ card P.L.Axis) :=
      log_le_log hpos hcard
    _ = (card P.L.Axis : ℝ) * log ((P.degree : ℝ) + 1) := log_pow ..
    _ ≤ (P.B.b : ℝ) ^ 502 * (P.B.b : ℝ) ^ 104 := mul_le_mul hAx P.degree_log hlog0 (by positivity)
    _ = (P.B.b : ℝ) ^ 606 := by ring
    _ ≤ (P.B.b : ℝ) ^ 610 := P.b_pow_mono (by omega)
lemma xy_log : logCard P.L.XY ≤ (P.B.b : ℝ) ^ 10120 := by
  rw [logCard_eq_log_fintype_card, card_XY, Nat.cast_pow, log_pow]
  change ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log P.B.n ≤ _
  have hLens : (card P.L.Lens : ℝ) ≤ (P.B.b : ℝ) ^ 10010 := by exact_mod_cast P.cardLens
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  have hCol : (card P.B.Col : ℝ) = (P.B.b : ℝ) ^ 500 := by exact_mod_cast P.cardCol
  have h1 : (card P.L.Lens : ℝ) * (card P.V : ℝ) ≤ (P.B.b : ℝ) ^ 10011 := by
    calc
      (card P.L.Lens : ℝ) * (card P.V : ℝ) ≤ (P.B.b : ℝ) ^ 10010 * (P.B.b : ℝ) :=
        mul_le_mul hLens hV (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (P.B.b : ℝ) ^ 10011 := by ring
  have h2 : (card P.V : ℝ) * (card P.B.Col : ℝ) ≤ (P.B.b : ℝ) ^ 10011 := by
    rw [hCol]
    calc
      (card P.V : ℝ) * (P.B.b : ℝ) ^ 500 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 500 :=
        mul_le_mul_of_nonneg_right hV (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (P.B.b : ℝ) ^ 501 := by ring
      _ ≤ (P.B.b : ℝ) ^ 10011 := P.b_pow_mono (by omega)
  have hsum : ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) ≤
      2 * (P.B.b : ℝ) ^ 10011 := by
    push_cast; linarith
  have hb2 : (2 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
  calc
    ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log (P.B.n : ℝ)
        ≤ (2 * (P.B.b : ℝ) ^ 10011) * (P.B.b : ℝ) ^ 101 :=
          mul_le_mul hsum P.valid.n_high (log_natCast_nonneg _) (by positivity)
    _ = 2 * (P.B.b : ℝ) ^ 10112 := by ring
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10112 := mul_le_mul_of_nonneg_right hb2 (by positivity)
    _ = (P.B.b : ℝ) ^ 10113 := by ring
    _ ≤ (P.B.b : ℝ) ^ 10120 := P.b_pow_mono (by omega)
lemma aux_log : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ) ^ 200 := by
  rw [logCard_prod, P.valid.r_eq]
  push_cast
  have h1 : (P.B.b : ℝ) ^ 610 ≤ (P.B.b : ℝ) ^ 10200 := P.b_pow_mono (by omega)
  have h2 : (P.B.b : ℝ) ^ 10120 ≤ (P.B.b : ℝ) ^ 10200 := P.b_pow_mono (by omega)
  have h3 : (2 : ℝ) * (P.B.b : ℝ) ^ 10000 * (P.B.b : ℝ) ^ 200 = 2 * (P.B.b : ℝ) ^ 10200 := by ring
  linarith [P.lower_log, P.xy_log]
lemma leaf_log : logCard P.L.Leaf ≤ (P.B.b : ℝ) ^ 10610 := by
  rw [logCard_prod, logCard_fun, logCard_fin, Nat.card_eq_fintype_card]
  change logCard P.L.book.Lower + (card P.L.Cell : ℝ) * log (P.pages : ℝ) ≤ _
  have hCell : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hprod : (card P.L.Cell : ℝ) * log (P.pages : ℝ) ≤ (P.B.b : ℝ) ^ 10605 := by
    calc
      (card P.L.Cell : ℝ) * log (P.pages : ℝ) ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) ^ 103 :=
        mul_le_mul hCell P.pages_log (log_natCast_nonneg _) (by positivity)
      _ = (P.B.b : ℝ) ^ 10605 := by ring
  have h1 : (P.B.b : ℝ) ^ 610 ≤ (P.B.b : ℝ) ^ 10605 := P.b_pow_mono (by omega)
  have hb2 : (2 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
  have h2 : 2 * (P.B.b : ℝ) ^ 10605 ≤ (P.B.b : ℝ) ^ 10610 := by
    calc
      2 * (P.B.b : ℝ) ^ 10605 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10605 :=
        mul_le_mul_of_nonneg_right hb2 (by positivity)
      _ = (P.B.b : ℝ) ^ 10606 := by ring
      _ ≤ (P.B.b : ℝ) ^ 10610 := P.b_pow_mono (by omega)
  linarith [P.lower_log]
lemma ports_log : 8 * logCard P.H ≤ (P.B.b : ℝ) ^ 2000 := by
  rw [logCard_eq_log_fintype_card]
  change 8 * log (card P.deck.H) ≤ _
  have hpos : (0 : ℝ) < (card P.deck.H : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := P.deck.H)
  have hcard : (card P.deck.H : ℝ) ≤ ((P.B.n : ℝ) * (P.A : ℝ)) ^ P.cost := by
    exact_mod_cast P.works.card
  have hlogA : log (P.A : ℝ) ≤ 5000 * (P.B.b : ℝ) := by
    rw [P.Aeq, Nat.cast_pow, log_pow]
    push_cast
    linarith [P.log_b_le]
  have h5000 : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 101 := by
    have h1 : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
    exact h1.trans (P.b_pow_mono (by omega))
  have hcost : (P.cost : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cost_le
  have hlogH : log (card P.deck.H : ℝ) ≤ 2 * (P.B.b : ℝ) ^ 102 := by
    calc
      log (card P.deck.H : ℝ) ≤ log (((P.B.n : ℝ) * (P.A : ℝ)) ^ P.cost) :=
        log_le_log hpos hcard
      _ = (P.cost : ℝ) * (log (P.B.n : ℝ) + log (P.A : ℝ)) := by
        rw [log_pow, log_mul (by exact_mod_cast P.pop.ne') (by exact_mod_cast P.Apos.ne')]
      _ ≤ (P.B.b : ℝ) * (2 * (P.B.b : ℝ) ^ 101) := by
        apply mul_le_mul hcost _ (add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (by positivity)
        linarith [P.valid.n_high]
      _ = 2 * (P.B.b : ℝ) ^ 102 := by ring
  have hb16 : (16 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
  calc
    8 * log (card P.deck.H : ℝ) ≤ 16 * (P.B.b : ℝ) ^ 102 := by linarith
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 102 := mul_le_mul_of_nonneg_right hb16 (by positivity)
    _ = (P.B.b : ℝ) ^ 103 := by ring
    _ ≤ (P.B.b : ℝ) ^ 2000 := P.b_pow_mono (by omega)
lemma rep_lower : (P.B.b : ℝ) ^ 105 ≤ log P.repCost := by
  unfold repCost
  rw [Nat.cast_pow, log_pow]
  push_cast
  calc
    (P.B.b : ℝ) ^ 105 = (P.B.b : ℝ) ^ 5 * (P.B.b : ℝ) ^ 100 := by ring
    _ ≤ (P.B.b : ℝ) ^ 5 * log (P.B.n : ℝ) :=
      mul_le_mul_of_nonneg_left P.valid.n_low (by positivity)
lemma rep_upper : log P.repCost ≤ (P.B.b : ℝ) ^ 107 := by
  unfold repCost
  rw [Nat.cast_pow, log_pow]
  push_cast
  calc
    (P.B.b : ℝ) ^ 5 * log (P.B.n : ℝ) ≤ (P.B.b : ℝ) ^ 5 * (P.B.b : ℝ) ^ 101 :=
      mul_le_mul_of_nonneg_left P.valid.n_high (by positivity)
    _ = (P.B.b : ℝ) ^ 106 := by ring
    _ ≤ (P.B.b : ℝ) ^ 107 := P.b_pow_mono (by omega)
lemma rep_nat : 2 ≤ P.repCost := by
  unfold repCost
  have hn2 : 2 ≤ P.B.n := P.valid.m_low.trans (P.valid.m_lt_U.trans P.valid.U_lt_n).le
  have hb5 : 1 ≤ P.B.b ^ 5 := Nat.one_le_pow 5 P.B.b (NeZero.pos _)
  calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ (P.B.b ^ 5) := Nat.pow_le_pow_right (by omega) hb5
    _ ≤ P.B.n ^ (P.B.b ^ 5) := Nat.pow_le_pow_left hn2 _
private lemma exp_b105_le_repCost : exp ((P.B.b : ℝ) ^ 105) ≤ (P.repCost : ℝ) := by
  have hpos : (0 : ℝ) < (P.repCost : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 2) P.rep_nat
  exact (le_log_iff_exp_le hpos).mp P.rep_lower
lemma drive_bill (m : ℕ) :
    P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16 := by
  have hall : P.allowance m = (P.B.b : ℝ) ^ 600 * (m : ℝ) := by
    unfold allowance price
    have hbne : (P.B.b : ℝ) ≠ 0 := P.b_pos_real.ne'
    field_simp
  rw [hall]
  have hrep_pos : (0 : ℝ) < (P.repCost : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 2) P.rep_nat
  have hlogA : log (P.A : ℝ) ≤ 5000 * (P.B.b : ℝ) := by
    rw [P.Aeq, Nat.cast_pow, log_pow]; push_cast; linarith [P.log_b_le]
  have hlog : log ((P.B.n : ℝ) * (P.repCost : ℝ) * (P.A : ℝ)) ≤ 3 * (P.B.b : ℝ) ^ 107 := by
    rw [log_mul (mul_ne_zero (by exact_mod_cast P.pop.ne') hrep_pos.ne') (by exact_mod_cast P.Apos.ne'),
      log_mul (by exact_mod_cast P.pop.ne') hrep_pos.ne']
    have h1 : (P.B.b : ℝ) ^ 101 ≤ (P.B.b : ℝ) ^ 107 := P.b_pow_mono (by omega)
    have h2 : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 107 := by
      have : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
      exact this.trans (P.b_pow_mono (by omega))
    linarith [P.valid.n_high, P.rep_upper]
  have hcost : (P.cost : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cost_le
  have h48 : 48 * (P.B.b : ℝ) ^ 108 ≤ (P.B.b : ℝ) ^ 600 := by
    calc
      48 * (P.B.b : ℝ) ^ 108 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 108 :=
        mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (P.B.b : ℝ) ^ 109 := by ring
      _ ≤ (P.B.b : ℝ) ^ 600 := P.b_pow_mono (by omega)
  have hlog_nn : 0 ≤ log ((P.B.n : ℝ) * (P.repCost : ℝ) * (P.A : ℝ)) := by
    apply log_nonneg
    have h1 : (1 : ℝ) ≤ (P.B.n : ℝ) := by exact_mod_cast P.pop
    have h2 : (1 : ℝ) ≤ (P.repCost : ℝ) := by
      exact_mod_cast Nat.le_trans (by omega : 1 ≤ 2) P.rep_nat
    have h3 : (1 : ℝ) ≤ (P.A : ℝ) := by exact_mod_cast P.Apos
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have h1 : (P.cost : ℝ) * (m : ℝ) * log ((P.B.n : ℝ) * (P.repCost : ℝ) * (P.A : ℝ)) ≤
      (3 * (P.B.b : ℝ) ^ 108) * (m : ℝ) := by
    have hc := mul_le_mul hcost hlog hlog_nn (by positivity)
    have hm := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (m : ℝ))
    linarith [show (P.B.b : ℝ) * (3 * (P.B.b : ℝ) ^ 107) * (m : ℝ) =
        3 * (P.B.b : ℝ) ^ 108 * (m : ℝ) by ring]
  have h2 := mul_le_mul_of_nonneg_right h48 (by positivity : (0 : ℝ) ≤ (m : ℝ))
  linarith
def variablesMat := (1 : Matrix P.B.Col P.B.Col _) ⊗ₖ AGL.symPoly P.s.ι P.s.d
open scoped MvPolynomialNorm
lemma variablesMat_degree (i j) : (P.variablesMat i j).totalDegree ≤ P.s.d := by
  simp [variablesMat, one_apply]
  split_ifs <;> simp [AGL.totalDegree_symPoly_le]
lemma variablesMat_norm (i j) : ‖P.variablesMat i j‖ ≤ exp ((P.B.b : ℝ) ^ 3) := by
  simp [variablesMat, one_apply]
  split
  · refine (AGL.norm_symPoly_le _ _).trans ?_
    have hi : (card P.s.ι : ℝ) + 1 ≤ 2 * (P.B.b : ℝ) := by
      have : (card P.s.ι : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardInputs
      linarith [P.b_real_ge_one]
    have hd : P.s.d ≤ P.B.b := P.s.d_le
    calc
      ((card P.s.ι : ℝ) + 1) ^ P.s.d ≤ (2 * (P.B.b : ℝ)) ^ P.s.d :=
        pow_le_pow_left₀ (by positivity) hi _
      _ ≤ (2 * (P.B.b : ℝ)) ^ P.B.b := pow_le_pow_right₀ (by linarith [P.b_real_ge_one]) hd
      _ ≤ exp (2 * (P.B.b : ℝ)) ^ P.B.b :=
        pow_le_pow_left₀ (by positivity) (self_le_exp_real _) _
      _ = exp ((P.B.b : ℝ) * (2 * (P.B.b : ℝ))) := (exp_nat_mul ..).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 3) := by
        apply exp_le_exp.mpr
        have h2 : (2 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
        have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 2)
        have h3 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 2 = (P.B.b : ℝ) ^ 3 := by ring
        linarith [show (P.B.b : ℝ) * (2 * (P.B.b : ℝ)) = 2 * (P.B.b : ℝ) ^ 2 by ring]
  · rw [norm_zero]; exact exp_nonneg _
lemma complexity : SmallRep P.repCost P.rep := by
  have hdeg_exp : (P.degree : ℝ) ≤ exp ((P.B.b : ℝ) ^ 104) := by
    have h1 : (P.degree : ℝ) + 1 ≤ exp ((P.B.b : ℝ) ^ 104) :=
      (log_le_iff_le_exp (by positivity)).mp P.degree_log
    linarith
  constructor
  · rw [← Nat.card_eq_fintype_card, ← logCard_le_iff_le_exp]
    calc
      logCard P.L.Leaf ≤ (P.B.b : ℝ) ^ 10610 := P.leaf_log
      _ ≤ exp ((10610 : ℝ) * (P.B.b : ℝ)) := by simpa using P.b_pow_le_exp 10610
      _ ≤ exp ((P.B.b : ℝ) ^ 105) := by
        apply exp_le_exp.mpr
        have h1 : 10610 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
        exact h1.trans (P.b_pow_mono (by omega))
      _ ≤ (P.repCost : ℝ) := P.exp_b105_le_repCost
  intro i j
  refine ⟨P.L.book.H P.variablesMat i j, ?_, ?_, fun g => ?_⟩
  · refine (P.L.book.totalDegree_H_le P.variablesMat_degree i j).trans ?_
    change P.degree * P.s.d ≤ P.repCost
    have hreal : ((P.degree * P.s.d : ℕ) : ℝ) ≤ (P.repCost : ℝ) := by
      push_cast
      have hd : (P.s.d : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.s.d_le
      calc
        (P.degree : ℝ) * (P.s.d : ℝ) ≤ exp ((P.B.b : ℝ) ^ 104) * exp (P.B.b : ℝ) :=
          mul_le_mul hdeg_exp (hd.trans (self_le_exp_real _)) (by positivity) (by positivity)
        _ = exp ((P.B.b : ℝ) ^ 104 + (P.B.b : ℝ)) := (exp_add ..).symm
        _ ≤ exp ((P.B.b : ℝ) ^ 105) := by
          apply exp_le_exp.mpr
          have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 104 := by simpa using P.b_pow_mono (show 1 ≤ 104 by decide)
          have h2 : 2 * (P.B.b : ℝ) ^ 104 ≤ (P.B.b : ℝ) ^ 105 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 104)
            have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 104 = (P.B.b : ℝ) ^ 105 := by ring
            linarith
          linarith
        _ ≤ (P.repCost : ℝ) := P.exp_b105_le_repCost
    exact_mod_cast hreal
  · rw [← MvPolynomial.norm_eq_sum]
    refine (P.L.book.norm_H_le (one_le_exp (by positivity)) P.variablesMat_norm i j).trans ?_
    rw [card_sum]
    change (((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 3)) ^ P.degree ≤ _
    calc
      _ ≤ exp ((P.B.b : ℝ) ^ 4) ^ P.degree := by
        apply pow_le_pow_left₀ (by positivity)
        have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 10502 :=
          (Nat.cast_le.mpr P.cardAxis).trans (by exact_mod_cast P.b_nat_pow_mono (show 502 ≤ 10502 by decide))
        have hCe : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
        have h1 : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := one_le_pow₀ P.b_real_ge_one
        have hsum : ((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := by
          push_cast
          have h3 : 3 * (P.B.b : ℝ) ^ 10502 ≤ (P.B.b : ℝ) ^ 10503 := by
            have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 10502)
            have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10502 = (P.B.b : ℝ) ^ 10503 := by ring
            linarith
          linarith
        calc
          ((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 3)
              ≤ (P.B.b : ℝ) ^ 10503 * exp ((P.B.b : ℝ) ^ 3) := by gcongr
          _ ≤ exp ((10503 : ℝ) * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 3) := by
              gcongr; simpa using P.b_pow_le_exp 10503
          _ = exp (10503 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 3) := (exp_add ..).symm
          _ ≤ exp ((P.B.b : ℝ) ^ 4) := by
              apply exp_le_exp.mpr
              have h1' : 10503 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by
                have : 10503 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
                exact this.trans (P.b_pow_mono (by omega))
              have h2' : 2 * (P.B.b : ℝ) ^ 3 ≤ (P.B.b : ℝ) ^ 4 := by
                have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                  (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 3)
                have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 3 = (P.B.b : ℝ) ^ 4 := by ring
                linarith
              linarith
      _ = exp ((P.degree : ℝ) * (P.B.b : ℝ) ^ 4) := (exp_nat_mul ..).symm
      _ ≤ exp (P.repCost : ℝ) := by
        apply exp_le_exp.mpr
        calc
          (P.degree : ℝ) * (P.B.b : ℝ) ^ 4
              ≤ exp ((P.B.b : ℝ) ^ 104) * exp (4 * (P.B.b : ℝ)) :=
                mul_le_mul hdeg_exp (by simpa using P.b_pow_le_exp 4) (by positivity) (by positivity)
          _ = exp ((P.B.b : ℝ) ^ 104 + 4 * (P.B.b : ℝ)) := (exp_add ..).symm
          _ ≤ exp ((P.B.b : ℝ) ^ 105) := by
            apply exp_le_exp.mpr
            have h4 : 4 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 104 := by
              have : 4 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
              exact this.trans (P.b_pow_mono (by omega))
            have h2 : 2 * (P.B.b : ℝ) ^ 104 ≤ (P.B.b : ℝ) ^ 105 := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 104)
              have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 104 = (P.B.b : ℝ) ^ 105 := by ring
              linarith
            linarith
          _ ≤ (P.repCost : ℝ) := P.exp_b105_le_repCost
  · change (P.L.book.H P.variablesMat).map (MvPolynomial.aeval g.coord).toRingHom i j = _
    rw [Book.map_H, variablesMat, map_kronecker]
    simp [rep, AGL.map_symPoly]
lemma tile_small (h : P.H) (i j) :
    ‖(P.tile h).val i j‖ ≤ exp ((P.B.b : ℝ) ^ 8) ∧
      ‖(P.tile h)⁻¹.val i j‖ ≤ exp ((P.B.b : ℝ) ^ 8) := by
  have ht (k) :
      ‖(P.deck.tile P.A h).coord k‖ ≤ exp ((P.B.b : ℝ) ^ 4) := by
    rw [Int.norm_eq_abs]
    have hsm : |((P.deck.tile P.A h).coord k : ℝ)| ≤ (P.A : ℝ) ^ P.cost := by
      have h1 := P.works.small P.A2 le_rfl h k
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast h1
    calc
      |((P.deck.tile P.A h).coord k : ℝ)| ≤ ((P.B.b : ℝ) ^ 5000) ^ P.cost := by
        simpa [P.Aeq] using hsm
      _ = (P.B.b : ℝ) ^ (5000 * P.cost) := (pow_mul ..).symm
      _ ≤ (P.B.b : ℝ) ^ (5000 * P.B.b) := P.b_pow_mono (Nat.mul_le_mul_left 5000 P.cost_le)
      _ ≤ exp ((5000 * P.B.b : ℕ) * (P.B.b : ℝ)) := P.b_pow_le_exp (5000 * P.B.b)
      _ ≤ exp ((P.B.b : ℝ) ^ 4) := by
        apply exp_le_exp.mpr
        push_cast
        have h1 : 5000 * (P.B.b : ℝ) * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_right (show (5000 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
            (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 2)
          have h3 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 2 = (P.B.b : ℝ) ^ 3 := by ring
          linarith [show 5000 * (P.B.b : ℝ) * (P.B.b : ℝ) = 5000 * (P.B.b : ℝ) ^ 2 by ring]
        exact h1.trans (P.b_pow_mono (by omega))
  have ho : 1 ≤ exp ((P.B.b : ℝ) ^ 4) := one_le_exp (by positivity)
  have up :
      ((card P.s.ι + 1) * exp ((P.B.b : ℝ) ^ 4)) ^ P.s.d ≤ exp ((P.B.b : ℝ) ^ 8) := by
    have hi : (card P.s.ι : ℝ) + 1 ≤ 2 * (P.B.b : ℝ) := by
      have : (card P.s.ι : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardInputs
      linarith [P.b_real_ge_one]
    have hbase : ((card P.s.ι : ℝ) + 1) * exp ((P.B.b : ℝ) ^ 4) ≤ exp (2 * (P.B.b : ℝ) ^ 4) := by
      calc
        ((card P.s.ι : ℝ) + 1) * exp ((P.B.b : ℝ) ^ 4)
            ≤ exp (2 * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 4) := by
              gcongr; exact hi.trans (self_le_exp_real _)
        _ = exp (2 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 4) := (exp_add ..).symm
        _ ≤ exp (2 * (P.B.b : ℝ) ^ 4) := by
              apply exp_le_exp.mpr
              have h1 : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 4 := by
                have : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
                exact this.trans (P.b_pow_mono (by omega))
              linarith
    calc
      ((card P.s.ι + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 4)) ^ P.s.d
          ≤ exp (2 * (P.B.b : ℝ) ^ 4) ^ P.s.d := pow_le_pow_left₀ (by positivity) hbase _
      _ = exp ((P.s.d : ℝ) * (2 * (P.B.b : ℝ) ^ 4)) := (exp_nat_mul ..).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 8) := by
          apply exp_le_exp.mpr
          have hd : (P.s.d : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.s.d_le
          have h1 : (P.s.d : ℝ) * (2 * (P.B.b : ℝ) ^ 4) ≤ 2 * (P.B.b : ℝ) ^ 5 := by
            have := mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 2 * (P.B.b : ℝ) ^ 4)
            linarith [show (P.B.b : ℝ) * (2 * (P.B.b : ℝ) ^ 4) = 2 * (P.B.b : ℝ) ^ 5 by ring]
          have h2 : 2 * (P.B.b : ℝ) ^ 5 ≤ (P.B.b : ℝ) ^ 6 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 5)
            have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 5 = (P.B.b : ℝ) ^ 6 := by ring
            linarith
          exact h1.trans (h2.trans (P.b_pow_mono (by omega)))
  rw [tile, ← map_inv]
  exact ⟨(AGL.norm_sym_le ho ht i j).trans up, (AGL.norm_sym_inv_le ho ht i j).trans up⟩
lemma window_bounds :
    exp ((P.B.b : ℝ) ^ 20) ≤ P.window ∧ (P.window : ℝ) ≤ exp ((P.B.b : ℝ) ^ 21) := by
  unfold window
  constructor
  · rw [Nat.cast_min]
    refine le_min ?_ (Nat.le_ceil _)
    have h1 : (P.B.b : ℝ) ^ 20 ≤ log (P.B.n : ℝ) :=
      (P.b_pow_mono (show 20 ≤ 100 by decide)).trans P.valid.n_low
    exact (le_log_iff_exp_le (by exact_mod_cast P.pop)).mp h1
  · rw [Nat.cast_min]
    refine (min_le_right ..).trans ?_
    have h1 : (⌈exp ((P.B.b : ℝ) ^ 20)⌉₊ : ℝ) ≤ exp ((P.B.b : ℝ) ^ 20) + 1 :=
      (Nat.ceil_lt_add_one (exp_pos _).le).le
    have h2 : (1 : ℝ) ≤ exp ((P.B.b : ℝ) ^ 20) := one_le_exp (by positivity)
    calc
      (⌈exp ((P.B.b : ℝ) ^ 20)⌉₊ : ℝ) ≤ 2 * exp ((P.B.b : ℝ) ^ 20) := by linarith
      _ ≤ exp 1 * exp ((P.B.b : ℝ) ^ 20) := by gcongr; exact two_le_exp_one
      _ = exp (1 + (P.B.b : ℝ) ^ 20) := (exp_add ..).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 21) := by
        apply exp_le_exp.mpr
        have h1' : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 20 := one_le_pow₀ P.b_real_ge_one
        have h2' : 2 * (P.B.b : ℝ) ^ 20 ≤ (P.B.b : ℝ) ^ 21 := by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
            (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 20)
          have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 20 = (P.B.b : ℝ) ^ 21 := by ring
          linarith
        linarith
lemma gap_tame {z : ℤ} (hz : ‖z‖ ≤ P.B.U * exp ((P.B.b : ℝ) ^ 40)) :
    3 * |(z : ℝ)| ≤ P.dust * P.B.n := by
  rw [← Int.norm_eq_abs, dust]
  have hUpos : (0 : ℝ) < (P.B.U : ℝ) := by exact_mod_cast NeZero.pos P.B.U
  have hUn : (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50) ≤ (P.B.n : ℝ) := by
    have hlog : log ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50)) ≤ log (P.B.n : ℝ) := by
      rw [log_mul hUpos.ne' (exp_pos _).ne', log_exp]
      linarith [P.valid.U_gap]
    exact (log_le_log_iff (by positivity) (by exact_mod_cast P.pop)).mp hlog
  have hfac : 3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40) ≤ exp ((P.B.b : ℝ) ^ 50) := by
    calc
      3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40)
          ≤ exp 3 * exp ((30000 : ℝ) * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 40) := by
            gcongr
            · exact self_le_exp_real 3
            · simpa using P.b_pow_le_exp 30000
      _ = exp (3 + 30000 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 40) := by
            simp only [← exp_add]
      _ ≤ exp ((P.B.b : ℝ) ^ 50) := by
            apply exp_le_exp.mpr
            have h1 : 3 + 30000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 40 := by
              have : 3 + 30000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
              exact this.trans (P.b_pow_mono (by omega))
            have h2 : 2 * (P.B.b : ℝ) ^ 40 ≤ (P.B.b : ℝ) ^ 50 := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 40)
              have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 40 = (P.B.b : ℝ) ^ 41 := by ring
              have h41 : (P.B.b : ℝ) ^ 41 ≤ (P.B.b : ℝ) ^ 50 := P.b_pow_mono (by omega)
              linarith
            linarith
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos P.b_pos_real _)]
  calc
    3 * ‖z‖ * (P.B.b : ℝ) ^ 30000
        ≤ 3 * ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40)) * (P.B.b : ℝ) ^ 30000 := by gcongr
    _ = (P.B.U : ℝ) * (3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40)) := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50) := by gcongr
    _ ≤ (P.B.n : ℝ) := hUn
lemma dot_step {I : Type} [Fintype I] {u v : I → ℤ} {a b : ℝ}
    (ha : ∀ i, ‖u i‖ ≤ a) (hb : ∀ i, ‖v i‖ ≤ b) :
    ‖u ⬝ᵥ v‖ ≤ card I * (a * b) := by
  suffices ∀ i, ‖u i * v i‖ ≤ a * b from
    (norm_sum_le_of_le _ (fun i _ => this i)).trans (by simp)
  exact fun i => (norm_mul_le ..).trans
    (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))
section
variable (d : P.Addr) (a : d.Arg) (b : Bool)
lemma coeff_small (r j) : ‖P.coeff d a b r j‖ ≤ P.B.U := by
  rw [Int.norm_eq_abs]
  simpa using Nat.cast_le (α := ℝ) |>.mpr (P.coeff_lt d a b r j).le
lemma dirX_small (i j) :
    ‖P.dirX d a b i j‖ ≤ card (P.B.I d.i) * ((P.B.U : ℝ) * 1) := by
  simp only [dirX, x, of_apply, select, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply dot_step (P.coeff_small d a b _)
  intro k; simp [atKey]; split <;> simp
lemma x_carry (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n := by
  apply P.gap_tame
  refine (dot_step (I := P.V) (P.dirX_small d a b i)
    (fun k => (P.tile_small h k j).1)).trans ?_
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  have hI : (card (P.B.I d.i) : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardI d.i
  have hfac : (card P.V : ℝ) * (card (P.B.I d.i) : ℝ) * exp ((P.B.b : ℝ) ^ 8) ≤
      exp ((P.B.b : ℝ) ^ 40) := by
    calc
      (card P.V : ℝ) * (card (P.B.I d.i) : ℝ) * exp ((P.B.b : ℝ) ^ 8)
          ≤ (P.B.b : ℝ) * (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 8) := by gcongr
      _ ≤ exp (P.B.b : ℝ) * exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 8) := by
          gcongr <;> exact self_le_exp_real _
      _ = exp (2 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 8) := by simp only [← exp_add]; ring_nf
      _ ≤ exp ((P.B.b : ℝ) ^ 40) := by
          apply exp_le_exp.mpr
          have h1 : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 8 := by
            have : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
            exact this.trans (P.b_pow_mono (by omega))
          have h2 : 2 * (P.B.b : ℝ) ^ 8 ≤ (P.B.b : ℝ) ^ 40 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 8)
            have h9 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 8 = (P.B.b : ℝ) ^ 9 := by ring
            have h40 : (P.B.b : ℝ) ^ 9 ≤ (P.B.b : ℝ) ^ 40 := P.b_pow_mono (by omega)
            linarith
          linarith
  calc
    (card P.V : ℝ) * ((card (P.B.I d.i) : ℝ) * ((P.B.U : ℝ) * 1) * exp ((P.B.b : ℝ) ^ 8))
        = (P.B.U : ℝ) * ((card P.V : ℝ) * (card (P.B.I d.i) : ℝ) * exp ((P.B.b : ℝ) ^ 8)) := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40) := by gcongr
lemma dirY_small (i j) : ‖P.dirY d b i j‖ ≤ 1 := by
  have he : ‖P.e i‖ ≤ 1 := by
    simpa [e] using norm_evalVec_le (a := (0 : P.s.ι → ℤ)) le_rfl (by simp) i
  cases b <;> simp [dirY, insertY] <;> split <;> simp [he]
lemma y_carry (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window := by
  rw [← Int.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (dot_step (I := P.V) (fun k => (P.tile_small h i k).2)
    (fun k => P.dirY_small d b k j)) (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  rw [dust, inv_mul_eq_div, le_div_iff₀ (pow_pos P.b_pos_real _)]
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  calc
    3 * ((card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * 1)) * (P.B.b : ℝ) ^ 30000
        ≤ 3 * (P.B.b : ℝ) ^ 30001 * exp ((P.B.b : ℝ) ^ 8) := by
          have h1 : 3 * ((card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * 1)) * (P.B.b : ℝ) ^ 30000 =
              3 * (card P.V : ℝ) * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 8) := by ring
          rw [h1]
          have h2 : 3 * (P.B.b : ℝ) * (P.B.b : ℝ) ^ 30000 = 3 * (P.B.b : ℝ) ^ 30001 := by ring
          rw [← h2]
          gcongr
    _ ≤ exp 3 * exp ((30001 : ℝ) * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 8) := by
          gcongr
          · exact self_le_exp_real 3
          · simpa using P.b_pow_le_exp 30001
    _ = exp (3 + 30001 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 8) := by simp only [← exp_add]
    _ ≤ exp ((P.B.b : ℝ) ^ 20) := by
          apply exp_le_exp.mpr
          have h1 : 3 + 30001 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 8 := by
            have : 3 + 30001 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
            exact this.trans (P.b_pow_mono (by omega))
          have h2 : 2 * (P.B.b : ℝ) ^ 8 ≤ (P.B.b : ℝ) ^ 20 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 8)
            have h9 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 8 = (P.B.b : ℝ) ^ 9 := by ring
            have h20 : (P.B.b : ℝ) ^ 9 ≤ (P.B.b : ℝ) ^ 20 := P.b_pow_mono (by omega)
            linarith
          linarith
    _ ≤ (P.window : ℝ) := P.window_bounds.1
lemma localY_small (h xy i j) : ‖P.localY h xy i j‖ ≤ exp ((P.B.b : ℝ) ^ 25) := by
  have hl (k) : ‖P.baseChart.lo (xy, h) k j‖ ≤ P.window := by
    rw [Int.norm_eq_abs]
    simpa using! Nat.cast_le (α := ℝ) |>.mpr (P.baseChart.lo_lt (xy, h) k j).le
  refine (dot_step (I := P.V) (fun k => (P.tile_small h i k).1) hl).trans ?_
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  calc
    (card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * (P.window : ℝ))
        ≤ exp (P.B.b : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * exp ((P.B.b : ℝ) ^ 21)) := by
          gcongr
          · exact hV.trans (self_le_exp_real _)
          · exact P.window_bounds.2
    _ = exp ((P.B.b : ℝ) + (P.B.b : ℝ) ^ 8 + (P.B.b : ℝ) ^ 21) := by
          simp only [← exp_add]; ring_nf
    _ ≤ exp ((P.B.b : ℝ) ^ 25) := by
          apply exp_le_exp.mpr
          have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 21 := by simpa using P.b_pow_mono (show 1 ≤ 21 by decide)
          have h8 : (P.B.b : ℝ) ^ 8 ≤ (P.B.b : ℝ) ^ 21 := P.b_pow_mono (by omega)
          have h3 : 3 * (P.B.b : ℝ) ^ 21 ≤ (P.B.b : ℝ) ^ 25 := by
            have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 21)
            have h22 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 21 = (P.B.b : ℝ) ^ 22 := by ring
            have h25 : (P.B.b : ℝ) ^ 22 ≤ (P.B.b : ℝ) ^ 25 := P.b_pow_mono (by omega)
            linarith
          linarith
lemma aim_small (i j) : ‖P.aim d i j‖ ≤ exp ((P.B.b : ℝ) ^ 25) := by
  have hx (i) : ‖P.s.x i‖ ≤ P.B.b := by
    simpa [Int.norm_eq_abs] using Nat.cast_le (α := ℝ) |>.mpr (P.s.x_le i)
  rw [aim, insertY, of_apply]
  split
  · refine (norm_evalVec_le (by exact_mod_cast NeZero.pos P.B.b) hx i).trans ?_
    change (P.B.b : ℝ) ^ P.s.d ≤ _
    calc
      (P.B.b : ℝ) ^ P.s.d ≤ (P.B.b : ℝ) ^ P.B.b := P.b_pow_mono P.s.d_le
      _ ≤ exp ((P.B.b : ℝ) * (P.B.b : ℝ)) := P.b_pow_le_exp P.B.b
      _ ≤ exp ((P.B.b : ℝ) ^ 25) := by
        apply exp_le_exp.mpr
        rw [← sq]
        exact P.b_pow_mono (by omega)
  · rw [norm_zero]; exact exp_nonneg _
lemma hits (y : P.L.YDir ℤ) (hy : ∀ i j, ‖y i j‖ ≤ exp ((P.B.b : ℝ) ^ 25)) :
    P.Hits d.i d.k (P.coeff d a b) y := by
  intro r j w
  have hT (i) : ‖P.B.T d.i d.k w i‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.valid.T_le ..
  have hM (i i' k) : ‖P.s.M d.i i i' k‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.s.M_le ..
  have hI : (card (P.B.I d.i) : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardI d.i
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  have ha (i) :
      ‖P.arg d.i (P.coeff d a b r) (y.col j) i‖ ≤ P.B.U * exp ((P.B.b : ℝ) ^ 30) := by
    simp only [arg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (dot_step (P.coeff_small d a b r) (fun k =>
      dot_step (I := P.V) (hM k i) (fun u => hy u j))).trans ?_
    have hfac : (card (P.B.I d.i) : ℝ) * (card P.V : ℝ) *
        (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25)) ≤ exp ((P.B.b : ℝ) ^ 30) := by
      calc
        (card (P.B.I d.i) : ℝ) * (card P.V : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25))
            ≤ exp (P.B.b : ℝ) * exp (P.B.b : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25)) := by
              gcongr
              · exact hI.trans (self_le_exp_real _)
              · exact hV.trans (self_le_exp_real _)
        _ = exp (3 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 25) := by
              simp only [← exp_add]; ring_nf
        _ ≤ exp ((P.B.b : ℝ) ^ 30) := by
              apply exp_le_exp.mpr
              have h1 : 3 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 25 := by
                have : 3 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
                exact this.trans (P.b_pow_mono (by omega))
              have h2 : 2 * (P.B.b : ℝ) ^ 25 ≤ (P.B.b : ℝ) ^ 30 := by
                have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                  (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 25)
                have h26 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 25 = (P.B.b : ℝ) ^ 26 := by ring
                have h30 : (P.B.b : ℝ) ^ 26 ≤ (P.B.b : ℝ) ^ 30 := P.b_pow_mono (by omega)
                linarith
              linarith
    calc
      (card (P.B.I d.i) : ℝ) * ((P.B.U : ℝ) * ((card P.V : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25))))
          = (P.B.U : ℝ) * ((card (P.B.I d.i) : ℝ) * (card P.V : ℝ) *
              (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25))) := by ring
      _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 30) := by gcongr
  apply P.gap_tame
  refine (dot_step hT ha).trans ?_
  have hfac : (card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30)) ≤
      exp ((P.B.b : ℝ) ^ 40) := by
    calc
      (card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30))
          ≤ exp (P.B.b : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30)) := by
            gcongr; exact hI.trans (self_le_exp_real _)
      _ = exp (2 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 30) := by simp only [← exp_add]; ring_nf
      _ ≤ exp ((P.B.b : ℝ) ^ 40) := by
            apply exp_le_exp.mpr
            have h1 : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 30 := by
              have : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
              exact this.trans (P.b_pow_mono (by omega))
            have h2 : 2 * (P.B.b : ℝ) ^ 30 ≤ (P.B.b : ℝ) ^ 40 := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 30)
              have h31 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 30 = (P.B.b : ℝ) ^ 31 := by ring
              have h40 : (P.B.b : ℝ) ^ 31 ≤ (P.B.b : ℝ) ^ 40 := P.b_pow_mono (by omega)
              linarith
            linarith
  calc
    (card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 30)))
        = (P.B.U : ℝ) * ((card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30))) := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40) := by gcongr
end
lemma waste_small : P.L.book.waste ≤ P.dust := by
  have h : card P.L.Cell * P.pages ≤ P.degree := by
    rw [P.powerPage, mul_comm P.pages]
    exact Nat.mul_le_mul_right _ (P.cardCell.trans (P.b_nat_pow_mono (by omega)))
  refine (P.L.book.waste_le P.degree_pos h).trans ?_
  change (card P.L.Cell * (P.pages : ℝ) * card P.L.Axis) / P.degree ≤ _
  rw [P.powerPage, dust, Nat.cast_mul, Nat.cast_pow]
  have hp_pos : (0 : ℝ) < (P.pages : ℝ) := by exact_mod_cast P.pages_pos
  have hb0 := P.b_pos_real
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hCe : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
  have h1 : (card P.L.Cell : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000 ≤ (P.B.b : ℝ) ^ 50000 := by
    calc
      (card P.L.Cell : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000
          ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) ^ 502 * (P.B.b : ℝ) ^ 30000 := by gcongr
      _ = (P.B.b : ℝ) ^ 41004 := by ring
      _ ≤ (P.B.b : ℝ) ^ 50000 := P.b_pow_mono (by omega)
  have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
  linarith [show (card P.L.Cell : ℝ) * (P.pages : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000 =
      (P.pages : ℝ) * ((card P.L.Cell : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000) by ring]
lemma fee_small : P.fee ≤ P.rate / 2 := by
  unfold fee
  have hCe : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hW : (card P.B.W : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardW
  have h1 : P.L.book.waste + (card P.L.Cell : ℝ) * ((card P.B.W : ℝ) * P.dust) ≤
      (1 + (P.B.b : ℝ) ^ 10503) * P.dust := by
    have hprod : (card P.L.Cell : ℝ) * (card P.B.W : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := by
      calc
        (card P.L.Cell : ℝ) * (card P.B.W : ℝ) ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) :=
          mul_le_mul hCe hW (by positivity) (by positivity)
        _ = (P.B.b : ℝ) ^ 10503 := by ring
    have hmul := mul_le_mul_of_nonneg_right hprod P.dust_pos.le
    linarith [P.waste_small]
  refine h1.trans ?_
  have hb0 := P.b_pos_real
  rw [dust, rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div, div_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1' : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := one_le_pow₀ P.b_real_ge_one
  calc
    (1 + (P.B.b : ℝ) ^ 10503) * ((P.B.b : ℝ) ^ 5000 * 2)
        ≤ (2 * (P.B.b : ℝ) ^ 10503) * ((P.B.b : ℝ) ^ 5000 * 2) := by gcongr; linarith
    _ = 4 * (P.B.b : ℝ) ^ 15503 := by ring
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 15503 :=
        mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
    _ = (P.B.b : ℝ) ^ 15504 := by ring
    _ ≤ (P.B.b : ℝ) ^ 30000 := P.b_pow_mono (by omega)
lemma tight_proven : P.Tight where
  hits d a := P.hits d a false _ (P.aim_small d)
  kick d a b h xy := P.hits d a b _ (P.localY_small h xy)
  x := P.x_carry
  y := P.y_carry
  xFee := by
    rw [card_prod]
    have h1 : (card P.V : ℝ) * (card P.L.Lens : ℝ) * P.dust ≤ P.rate / 2 := by
      have hb0 := P.b_pos_real
      rw [dust, rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div, div_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
      have hLens : (card P.L.Lens : ℝ) ≤ (P.B.b : ℝ) ^ 10010 := by exact_mod_cast P.cardLens
      calc
        (card P.V : ℝ) * (card P.L.Lens : ℝ) * ((P.B.b : ℝ) ^ 5000 * 2)
            ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10010 * ((P.B.b : ℝ) ^ 5000 * 2) := by gcongr
        _ = 2 * (P.B.b : ℝ) ^ 15011 := by ring
        _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 15011 :=
            mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
        _ = (P.B.b : ℝ) ^ 15012 := by ring
        _ ≤ (P.B.b : ℝ) ^ 30000 := P.b_pow_mono (by omega)
    push_cast
    linarith [P.fee_small]
  yFee := by
    have hb0 := P.b_pos_real
    rw [dust, rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
    calc
      (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 5000 ≤ (P.B.b : ℝ) ^ 502 * (P.B.b : ℝ) ^ 5000 := by gcongr
      _ = (P.B.b : ℝ) ^ 5502 := by ring
      _ ≤ (P.B.b : ℝ) ^ 30000 := P.b_pow_mono (by omega)
  fee := P.fee_small.trans (half_le_self P.rate_pos.le)
lemma token_big (z : ℂ) : ∀ᶠ m in atTop, ‖z‖ ≤ exp (token m) :=
  (tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).eventually
    (eventually_ge_atTop _)
set_option synthInstance.maxSize 1024 in
lemma grad_small :
    ∀ᶠ m in atTop, ∀ d, (P.grad d m).Small (token m) := by
  apply eventually_all.mpr
  intro d
  let f i := P.signal d ^ P.L.book.weight i
  filter_upwards [eventually_all.mpr fun i => token_big (f i),
    eventually_all.mpr fun i => token_big (f i)⁻¹] with m h h'
  exact ⟨MatSmall.diagonal (fun _ => h _), MatSmall.diagonal (fun _ => h' _)⟩
set_option synthInstance.maxSize 1024 in
lemma y_small :
    ∀ᶠ m in atTop, ∀ d b,
      MatSmall (token m) (P.L.rawY (P.incrY m d b) (Matrix.map (P.dirY d b) (Int.castRingHom ℂ))) := by
  rw [eventually_all]; intro d
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.L.yBlock (Matrix.map (P.dirY d b) (Int.castRingHom ℂ)) i j)] with m h
  exact MatSmall.route (fun _ => h) _
lemma std_small :
    ∀ᶠ m in atTop, ∀ b, MatSmall (token m) (P.std m b) := by
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.rep (P.s.V.dR (AGL.shift (P.pulse b).1)) i j)] with m h
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
  simp only [std, Deck.ideal, of_apply]
  split
  · apply h
  · rw [norm_zero]; exact exp_nonneg _
def staticCost := logCard P.L.Reg + logCard P.L.XY + logCard P.H
lemma state_log (m : ℕ) [NeZero m] :
    logCard (P.State m) = P.staticCost + log m := by
  rw [logCard_prod, logCard_prod P.L.XY, logCard_prod P.H, logCard_fin, staticCost]
  ring
lemma timed : ∀ᶠ m in atTop, P.Timed m := by
  let Kdim : ℝ := 2000 * (P.staticCost + log 2000)
  let Ksize : ℝ := max 1 (|P.staticCost| + 200000)
  let Kref : ℝ := (2 * (P.B.b : ℝ) ^ 1200) ^ 100
  let M0 : ℝ := max 1000 (max Kdim (max (Ksize ^ 200000) Kref))
  filter_upwards [P.grad_small, P.std_small, P.y_small,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M0)] with m hg hs hy hm
  have hm1000 : (1000 : ℝ) ≤ (m : ℝ) := le_trans (le_max_left ..) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_nat : 0 < m := by exact_mod_cast hm_pos
  have : NeZero m := ⟨hm_nat.ne'⟩
  refine ⟨P.tight_proven, P.aux_log, P.ports_log, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg, hs, hy⟩
  · have hb0 := P.b_pos_real
    rw [rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      16 * (P.B.b : ℝ) ^ 600 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
      _ = (P.B.b : ℝ) ^ 601 := by ring
      _ ≤ (P.B.b : ℝ) ^ 5000 := P.b_pow_mono (by omega)
  · exact hm1000
  · rw [← logCard_eq_log_fintype_card, P.state_log, token]
    have hlogm : log (m : ℝ) ≤ log 2000 + (m : ℝ) / 2000 := by
      have heq : (m : ℝ) = 2000 * ((m : ℝ) / 2000) := by ring
      rw [heq, log_mul (by norm_num) (by positivity)]
      linarith [log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / 2000 by positivity)]
    have hKdim : Kdim ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_left ..) (le_max_right ..)) hm
    dsimp only [Kdim] at hKdim
    linarith
  · rw [P.state_log]
    have hKsize1 : (1 : ℝ) ≤ Ksize := le_max_left ..
    have hKsize_pos : 0 < Ksize := by linarith
    have hm_size : Ksize ^ 200000 ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))) hm
    let y : ℝ := (m : ℝ) ^ (0.000005 : ℝ)
    have hy_pos : 0 < y := rpow_pos_of_pos hm_pos _
    have hy_ge : Ksize ≤ y := by
      have h1 : (Ksize ^ (200000 : ℕ)) ^ (0.000005 : ℝ) ≤ y :=
        rpow_le_rpow (by positivity) hm_size (by norm_num)
      have h2 : (Ksize ^ (200000 : ℕ)) ^ (0.000005 : ℝ) = Ksize := by
        rw [← rpow_natCast, ← rpow_mul hKsize_pos.le]
        norm_num
      rwa [h2] at h1
    have hy1 : 1 ≤ y := hKsize1.trans hy_ge
    have hlogm : log (m : ℝ) ≤ 200000 * y := by
      have hly : log y ≤ y := by linarith [log_le_sub_one_of_pos hy_pos]
      rw [show log y = (0.000005 : ℝ) * log (m : ℝ) from log_rpow hm_pos _] at hly
      linarith
    have hstatic : P.staticCost ≤ |P.staticCost| * y :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy1)
    have hyy : y * y = (m : ℝ) ^ (0.00001 : ℝ) := by
      dsimp only [y]
      rw [← rpow_add hm_pos]
      norm_num
    have hprice : (m : ℝ) ≤ P.price m := by
      unfold price
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ P.b_real_ge_one)
    calc
      P.staticCost + log (m : ℝ) ≤ (|P.staticCost| + 200000) * y := by linarith
      _ ≤ Ksize * y := mul_le_mul_of_nonneg_right (le_max_right ..) hy_pos.le
      _ ≤ y * y := mul_le_mul_of_nonneg_right hy_ge hy_pos.le
      _ = (m : ℝ) ^ (0.00001 : ℝ) := hyy
      _ ≤ P.price m ^ (0.00001 : ℝ) := rpow_le_rpow (by positivity) hprice (by norm_num)
  · unfold allowance price
    have hbne : (P.B.b : ℝ) ≠ 0 := P.b_pos_real.ne'
    have hall : (P.B.b : ℝ) ^ 1200 * (m : ℝ) / (P.B.b : ℝ) ^ 600 = (P.B.b : ℝ) ^ 600 * (m : ℝ) := by
      field_simp
    rw [hall]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ P.b_real_ge_one)
  · unfold price
    have hm_ref : Kref ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))) hm
    have hB12 : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 1200 := one_le_pow₀ P.b_real_ge_one
    have hB12_rpow : ((P.B.b : ℝ) ^ 1200) ^ (0.99 : ℝ) ≤ (P.B.b : ℝ) ^ 1200 := by
      simpa using rpow_le_rpow_of_exponent_le hB12 (show (0.99 : ℝ) ≤ 1 by norm_num)
    have hm01 : 2 * (P.B.b : ℝ) ^ 1200 ≤ (m : ℝ) ^ (0.01 : ℝ) := by
      have h1 : (Kref) ^ (0.01 : ℝ) ≤ (m : ℝ) ^ (0.01 : ℝ) :=
        rpow_le_rpow (by positivity) hm_ref (by norm_num)
      have h2 : (Kref) ^ (0.01 : ℝ) = 2 * (P.B.b : ℝ) ^ 1200 := by
        dsimp only [Kref]
        rw [← rpow_natCast, ← rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    rw [mul_rpow (by positivity) (by positivity)]
    calc
      ((P.B.b : ℝ) ^ 1200) ^ (0.99 : ℝ) * (m : ℝ) ^ (0.99 : ℝ)
          ≤ (P.B.b : ℝ) ^ 1200 * (m : ℝ) ^ (0.99 : ℝ) :=
            mul_le_mul_of_nonneg_right hB12_rpow (by positivity)
      _ ≤ ((m : ℝ) ^ (0.01 : ℝ) / 2) * (m : ℝ) ^ (0.99 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((m : ℝ) ^ (0.01 : ℝ) * (m : ℝ) ^ (0.99 : ℝ)) / 2 := by ring
      _ = (m : ℝ) / 2 := by rw [← rpow_add hm_pos]; norm_num
  · unfold price
    rw [P.Aeq, Nat.cast_pow]
    have h2 : 2 * (P.B.b : ℝ) ^ 2200 ≤ (P.B.b : ℝ) ^ 5000 := by
      calc
        2 * (P.B.b : ℝ) ^ 2200 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 2200 :=
          mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
        _ = (P.B.b : ℝ) ^ 2201 := by ring
        _ ≤ (P.B.b : ℝ) ^ 5000 := P.b_pow_mono (by omega)
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (m : ℝ))
    linarith [show (P.B.b : ℝ) ^ 1000 * ((P.B.b : ℝ) ^ 1200 * (m : ℝ)) =
        (P.B.b : ℝ) ^ 2200 * (m : ℝ) by ring]
lemma issues : P.CanIssue :=
  ⟨P.timed, P.drive_bill, P.rep_nat, P.complexity⟩
end Config
open Probe Instructions Filter
private lemma le_pow_of_pos (b k : ℕ) (hb : 0 < b) (hk : 1 ≤ k) : b ≤ b ^ k := by
  simpa using Nat.pow_le_pow_right hb hk
theorem NoLift.assemblyStep (stop : NoColumn) : NoLift := by
  have big : ∀ᶠ s : ℕ in atTop, Real.exp 1000 ≤ s :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [stop, big] with s stop hb
  intro B he v S κ ha pad href hs
  have large : Real.exp 1000 ≤ B.b := by
    rw [← he] at hb
    exact hb.trans (Nat.cast_le.mpr ((Nat.le_self_pow (by omega) _).trans v.b_low))
  have hn : 2 ≤ B.n := v.m_low.trans (v.m_lt_U.trans v.U_lt_n).le
  obtain ⟨cost, hcost, hdeck⟩ := S.decks
  let A := B.b ^ 5000
  have hA : 2 ≤ A := by
    have hb2_real : (2 : ℝ) ≤ (B.b : ℝ) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 1 ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
      exact h1.trans (h2.trans large)
    have hb2 : 2 ≤ B.b := by exact_mod_cast hb2_real
    exact hb2.trans (le_pow_of_pos B.b 5000 (NeZero.pos B.b) (by omega))
  obtain ⟨deck, works⟩ := hdeck hn hA
  let P : Config := ⟨B, v, large, S, κ, ha, pad, href, hs, A, rfl, hA, cost, hcost, deck, works, _, rfl⟩
  obtain ⟨_, ⟨C, hC⟩, bad⟩ :=
    (P.issues.frequent.and_eventually (stop P.B he.symm P.valid P.s.β P.wtMax)).exists
  exact bad C hC
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end


section
open OAI.NumberTheory.Transcendence.Exponential
theorem OMA.solution : OMA.R_Exponentials_four_exponentials_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := fun hS hR =>
  Probe.NoPacket.assemblyStep hS (Lift.NoLift.assemblyStep (Instructions.NoColumn.assemblyStep hR))
end
