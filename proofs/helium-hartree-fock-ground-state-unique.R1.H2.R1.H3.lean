import OMAReductions.R_helium_hartree_fock_ground_state_unique_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_helium_hartree_fock_ground_state_unique_R1_H2_R1_H3

open BigOperators MeasureTheory Filter Topology Real Set
open OMA.S_helium_hartree_fock_ground_state_unique
open OMA.R_helium_hartree_fock_ground_state_unique_R1
open OMA.R_helium_hartree_fock_ground_state_unique_R1_H2_R1
open scoped ComplexConjugate ENNReal Convolution

/-! ### Section 1: Elementary 1D calculus inequalities -/

private lemma hasDerivAt_norm_sq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * (star (f x) * f').re) x := by
  have h1 : HasDerivAt (fun t => (f t).re ^ 2 + (f t).im ^ 2)
      (2 * (f x).re * f'.re + 2 * (f x).im * f'.im) x := by
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
    exact (((hr.pow 2).add (hi.pow 2)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
      (by simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]; ring)
  have heq : (fun t => ‖f t‖ ^ 2) = (fun t => (f t).re ^ 2 + (f t).im ^ 2) := by
    ext t; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [heq]; convert h1 using 1; simp [Complex.mul_re]; ring

private lemma norm_add_real_mul_sq (a b : ℂ) (c : ℝ) :
    ‖a + (c : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + 2 * c * (star b * a).re + c ^ 2 * ‖b‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma tendsto_intervalIntegral_Ioi_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ r in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), f r) atTop
      (𝓝 (∫ r in Set.Ioi (0 : ℝ), f r)) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let R : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hR_top : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lt1 : ∀ n, ε n < 1 := fun n => by
    dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_gt1 : ∀ n, 1 < R n := fun n => by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_t0 : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hε_pos⟩
    exact (tendsto_inv_atTop_zero.comp hR_top).congr fun n => by simp [ε, R]
  have hsplit : ∀ n, ∫ r in ε n..R n, f r = (∫ r in ε n..1, f r) + (∫ r in 1..R n, f r) := by
    intro n
    have ha : IntervalIntegrable f volume (ε n) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_lt1 n).le).mpr
        (hf.mono_set fun x hx => lt_trans (hε_pos n) hx.1)
    have hb : IntervalIntegrable f volume 1 (R n) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hR_gt1 n).le).mpr
        (hf.mono_set fun x hx => lt_trans zero_lt_one hx.1)
    exact (intervalIntegral.integral_add_adjacent_intervals ha hb).symm
  change Tendsto (fun n => ∫ r in ε n..R n, f r) atTop _
  simp_rw [hsplit]
  have hf01 : IntegrableOn f (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (hf.mono_set Set.Ioc_subset_Ioi_self).congr_set_ae Ioc_ae_eq_Icc.symm
  have hF := intervalIntegral.continuousOn_primitive_interval hf01
  have ht1 : Tendsto (fun n => ∫ r in ε n..1, f r) atTop (𝓝 (∫ r in Set.Ioc (0 : ℝ) 1, f r)) := by
    have heq : ∀ n, ∫ r in ε n..1, f r = (∫ r in (0 : ℝ)..1, f r) - (∫ r in (0 : ℝ)..(ε n), f r) := by
      intro n
      have ha : IntervalIntegrable f volume 0 (ε n) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_pos n).le).mpr
          (hf.mono_set Set.Ioc_subset_Ioi_self)
      have hb : IntervalIntegrable f volume (ε n) 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_lt1 n).le).mpr
          (hf.mono_set fun x hx => lt_trans (hε_pos n) hx.1)
      linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
    simp_rw [heq]
    have h0 : Tendsto (fun n => ∫ r in (0 : ℝ)..(ε n), f r) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n => ∫ r in (0 : ℝ)..(ε n), f r) atTop (𝓝 (∫ t in (0 : ℝ)..(0 : ℝ), f t)) := by
        refine (hF 0 Set.left_mem_uIcc).tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hε_t0.mono_right nhdsWithin_le_nhds, Eventually.of_forall fun n => by
          rw [Set.uIcc_of_le zero_le_one]; exact ⟨(hε_pos n).le, (hε_lt1 n).le⟩⟩
      simpa only [intervalIntegral.integral_same] using hlim
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa using tendsto_const_nhds.sub h0
  have ht2 := intervalIntegral_tendsto_integral_Ioi 1
    (hf.mono_set (Set.Ioi_subset_Ioi zero_le_one)) hR_top
  have hunion : (∫ r in Set.Ioc (0 : ℝ) 1, f r) + (∫ r in Set.Ioi (1 : ℝ), f r) =
      ∫ r in Set.Ioi (0 : ℝ), f r := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
        Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [← hunion]
  exact ht1.add ht2

private lemma integral_Ioi_r2_exp2 (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-2 * r)) (Set.Ioi a) ∧
    ∫ r in Set.Ioi a, r ^ 2 * Real.exp (-2 * r) =
      ((2 * a ^ 2 + 2 * a + 1) / 4) * Real.exp (-2 * a) := by
  let G : ℝ → ℝ := fun t => -((2 * t ^ 2 + 2 * t + 1) / 4) * Real.exp (-2 * t)
  have hderiv : ∀ r ∈ Set.Ici a, HasDerivAt G (r ^ 2 * Real.exp (-2 * r)) r := by
    intro r _
    have h1 : HasDerivAt (fun t : ℝ => -((2 * t ^ 2 + 2 * t + 1) / 4)) (-((4 * r + 2) / 4)) r := by
      have hp : HasDerivAt (fun t : ℝ => 2 * t ^ 2 + 2 * t + 1) (4 * r + 2) r := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
        exact ((((hsq.const_mul 2).add ((hasDerivAt_id r).const_mul 2)).add (hasDerivAt_const r (1 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
      exact (hp.div_const 4).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * r)) r := by
      have hl : HasDerivAt (fun t : ℝ => (-2 : ℝ) * t) (-2) r := by simpa using (hasDerivAt_id r).const_mul (-2 : ℝ)
      exact hl.exp.congr_deriv (by ring)
    exact ((h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hpos : ∀ r ∈ Set.Ioi a, 0 ≤ r ^ 2 * Real.exp (-2 * r) := fun r _ => by positivity
  have htop : Tendsto G atTop (𝓝 0) := by
    have he : ∀ n : ℕ, Tendsto (fun t : ℝ => t ^ n * Real.exp (-2 * t)) atTop (𝓝 0) := by
      intro n
      have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have h2 : Tendsto (fun t : ℝ => (1 / (2 : ℝ) ^ n) * ((2 * t) ^ n * Real.exp (-(2 * t)))) atTop (𝓝 0) := by
        simpa using h.const_mul (1 / (2 : ℝ) ^ n)
      refine h2.congr fun t => ?_
      rw [mul_pow, show -(2 * t) = -2 * t by ring]; field_simp
    have hsum : Tendsto (fun t : ℝ =>
        -(1 / 2 : ℝ) * (t ^ 2 * Real.exp (-2 * t)) -
        (1 / 2 : ℝ) * (t ^ 1 * Real.exp (-2 * t)) -
        (1 / 4 : ℝ) * (t ^ 0 * Real.exp (-2 * t))) atTop (𝓝 0) := by
      simpa using (((he 2).const_mul (-(1 / 2 : ℝ))).sub ((he 1).const_mul (1 / 2 : ℝ))).sub ((he 0).const_mul (1 / 4 : ℝ))
    refine hsum.congr fun t => ?_; dsimp only [G]; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htop, ?_⟩
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htop
  dsimp only [G] at hI; linarith

private lemma integrableOn_Ioi_pow_mul_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-a * r)) (Set.Ioi 0) := by
  have h1 : Tendsto (fun r : ℝ => r ^ k * Real.exp (-(a / 2) * r)) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop (half_pos ha))
    have h2 : Tendsto (fun t : ℝ => (1 / (a / 2) ^ k) * ((a / 2 * t) ^ k * Real.exp (-(a / 2 * t)))) atTop (𝓝 0) := by
      simpa using h.const_mul (1 / (a / 2) ^ k)
    refine h2.congr fun t => ?_
    rw [mul_pow, show -(a / 2 * t) = -(a / 2) * t by ring]
    have hne : (a / 2) ≠ 0 := (half_pos ha).ne'
    field_simp
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (h1.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [(Set.Ioc_union_Ioi_eq_Ioi hR'.le).symm, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun r : ℝ => r ^ k * Real.exp (-a * r)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  · have hexp : IntegrableOn (fun r : ℝ => Real.exp (-(a / 2) * r)) (Set.Ioi R') :=
      integrableOn_exp_mul_Ioi (a := -(a / 2)) (by linarith) R'
    have hc : Continuous (fun r : ℝ => r ^ k * Real.exp (-a * r)) := by fun_prop
    refine hexp.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrp : 0 < r := lt_trans hR' hr
    have hrR : R ≤ r := (le_max_left R 1).trans hr.le
    have hball := hR r hrR
    rw [Real.dist_eq, sub_zero] at hball
    rw [Real.norm_of_nonneg (by positivity)]
    have hle1 : r ^ k * Real.exp (-(a / 2) * r) ≤ 1 := by
      have := le_abs_self (r ^ k * Real.exp (-(a / 2) * r)); linarith
    have hdecomp : r ^ k * Real.exp (-a * r) = (r ^ k * Real.exp (-(a / 2) * r)) * Real.exp (-(a / 2) * r) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hdecomp]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hle1

private lemma wirtinger_2pi {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc 0 (2 * π)))
    (hper : f (2 * π) = f 0)
    (hmean : ∫ x in (0 : ℝ)..(2 * π), f x = 0) :
    ∫ x in (0 : ℝ)..(2 * π), ‖f x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..(2 * π), ‖f' x‖ ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hcont_f : ContinuousOn f (Set.Icc 0 (2 * π)) := fun x hx =>
    (hf x (by rwa [Set.uIcc_of_le h2pi.le])).continuousAt.continuousWithinAt
  have hL2_f : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * π))) :=
    (memLp_two_iff_integrable_sq_norm ((hcont_f.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      (((hcont_f.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
  have hL2_f' : MemLp f' 2 (volume.restrict (Set.Ioc 0 (2 * π))) :=
    (memLp_two_iff_integrable_sq_norm ((hf'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      (((hf'.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
  have hint_f' : IntervalIntegrable f' volume 0 (2 * π) :=
    hf'.intervalIntegrable_of_Icc h2pi.le
  have hsum_f := hasSum_sq_fourierCoeffOn h2pi hL2_f
  have hsum_f' := hasSum_sq_fourierCoeffOn h2pi hL2_f'
  have hterm : ∀ n : ℤ, ‖fourierCoeffOn h2pi f n‖ ^ 2 ≤ ‖fourierCoeffOn h2pi f' n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [fourierCoeffOn_eq_integral]
      simp only [neg_zero, fourier_zero, one_smul, hmean, smul_zero, norm_zero,
        zero_pow (by decide : 2 ≠ 0)]
      positivity
    · rw [fourierCoeffOn_of_hasDerivAt h2pi hn hf hint_f', hper, sub_self, mul_zero, zero_sub]
      simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have heq : 1 / (-2 * (π : ℂ) * Complex.I * (n : ℂ)) * (-(2 * (π : ℂ) * fourierCoeffOn h2pi f' n)) =
          (1 / (Complex.I * (n : ℂ))) * fourierCoeffOn h2pi f' n := by
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp
      rw [heq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hle : 1 / |(n : ℝ)| * ‖fourierCoeffOn h2pi f' n‖ ≤ 1 * ‖fourierCoeffOn h2pi f' n‖ := by
        gcongr; exact div_le_one_of_le₀ h1 (abs_nonneg _)
      rw [one_mul] at hle
      exact pow_le_pow_left₀ (by positivity) hle 2
  have hle := hasSum_le hterm hsum_f hsum_f'
  simp only [sub_zero, smul_eq_mul] at hle
  exact le_of_mul_le_mul_left hle (inv_pos.mpr h2pi)

private lemma tendsto_trim_zero_pi {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 π) :
    Tendsto (fun n : ℕ => ∫ θ in (π / (4 * ((n : ℝ) + 2)))..(π - π / (4 * ((n : ℝ) + 2))), h θ)
      atTop (𝓝 (∫ θ in (0 : ℝ)..π, h θ)) := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  let ε : ℕ → ℝ := fun n => π / (4 * ((n : ℝ) + 2))
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lt : ∀ n, ε n < π / 4 := fun n => by
    dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  have hε_t0 : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    simpa [ε, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul π
  have hpiε_t : Tendsto (fun n => π - ε n) atTop (𝓝 π) := by simpa using tendsto_const_nhds.sub hε_t0
  have hF := intervalIntegral.continuousOn_primitive_interval (by
    rw [Set.uIcc_of_le hpi.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp hh).congr_set_ae Ioc_ae_eq_Icc.symm)
  have hsplit : ∀ n, ∫ θ in ε n..(π - ε n), h θ =
      (∫ θ in (0 : ℝ)..(π - ε n), h θ) - (∫ θ in (0 : ℝ)..(ε n), h θ) := by
    intro n
    have ha : IntervalIntegrable h volume 0 (ε n) :=
      hh.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hpi.le]; exact ⟨(hε_pos n).le, by linarith [hε_lt n]⟩))
    have hb : IntervalIntegrable h volume (ε n) (π - ε n) :=
      hh.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hpi.le]; exact ⟨(hε_pos n).le, by linarith [hε_lt n]⟩)
        (by rw [Set.uIcc_of_le hpi.le]; exact ⟨by linarith [hε_lt n], by linarith [hε_pos n]⟩))
    linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
  change Tendsto (fun n : ℕ => ∫ θ in ε n..(π - ε n), h θ) atTop (𝓝 (∫ θ in (0 : ℝ)..π, h θ))
  simp_rw [hsplit]
  have hA : Tendsto (fun n => ∫ θ in (0 : ℝ)..(π - ε n), h θ) atTop (𝓝 (∫ θ in (0 : ℝ)..π, h θ)) := by
    refine (hF π Set.right_mem_uIcc).tendsto.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hpiε_t, Eventually.of_forall fun n => by
      rw [Set.uIcc_of_le hpi.le]; exact ⟨by linarith [hε_lt n], by linarith [hε_pos n]⟩⟩
  have hB : Tendsto (fun n => ∫ θ in (0 : ℝ)..(ε n), h θ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ∫ θ in (0 : ℝ)..(ε n), h θ) atTop (𝓝 (∫ t in (0 : ℝ)..(0 : ℝ), h t)) := by
      refine (hF 0 Set.left_mem_uIcc).tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hε_t0, Eventually.of_forall fun n => by
        rw [Set.uIcc_of_le hpi.le]; exact ⟨(hε_pos n).le, by linarith [hε_lt n]⟩⟩
    simpa only [intervalIntegral.integral_same] using hlim
  simpa using hA.sub hB

private lemma theta_l1_ineq {g g' : ℝ → ℂ} {M : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 π))
    (hderiv : ∀ θ ∈ Set.Ioo 0 π, HasDerivAt g (g' θ) θ)
    (hg' : ContinuousOn g' (Set.Icc 0 π))
    (hM : 0 ≤ M)
    (hbound : ∀ θ ∈ Set.Ioo 0 π, ‖g θ‖ ≤ M * Real.sin θ) :
    2 * ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 * Real.sin θ ≤
      (∫ θ in (0 : ℝ)..π, ‖g' θ‖ ^ 2 * Real.sin θ) +
      ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 / Real.sin θ := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hε_ineq : ∀ ε : ℝ, 0 < ε → ε < π / 4 →
      0 ≤ (∫ θ in ε..(π - ε), ‖g' θ‖ ^ 2 * Real.sin θ) +
          (∫ θ in ε..(π - ε), ‖g θ‖ ^ 2 / Real.sin θ) -
          2 * (∫ θ in ε..(π - ε), ‖g θ‖ ^ 2 * Real.sin θ) -
          (Real.cos (π - ε) * ‖g (π - ε)‖ ^ 2 - Real.cos ε * ‖g ε‖ ^ 2) := by
    intro ε hε hε4
    have hle : ε ≤ π - ε := by linarith
    have hsub : Set.uIcc ε (π - ε) ⊆ Set.Ioo 0 π := by
      rw [Set.uIcc_of_le hle]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsub_icc : Set.Icc ε (π - ε) ⊆ Set.Icc 0 π := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsin_pos : ∀ θ ∈ Set.uIcc ε (π - ε), 0 < Real.sin θ := fun θ hθ =>
      Real.sin_pos_of_pos_of_lt_pi (hsub hθ).1 (hsub hθ).2
    have hsin_ne : ∀ θ ∈ Set.uIcc ε (π - ε), Real.sin θ ≠ 0 := fun θ hθ => (hsin_pos θ hθ).ne'
    have hF_deriv : ∀ θ ∈ Set.uIcc ε (π - ε),
        HasDerivAt (fun t => Real.cos t * ‖g t‖ ^ 2)
          (-Real.sin θ * ‖g θ‖ ^ 2 + Real.cos θ * (2 * (star (g θ) * g' θ).re)) θ := fun θ hθ =>
      (Real.hasDerivAt_cos θ).mul (hasDerivAt_norm_sq (hderiv θ (hsub hθ)))
    have h1_int : IntervalIntegrable (fun θ => ‖g' θ‖ ^ 2 * Real.sin θ) volume ε (π - ε) :=
      (((hg'.mono hsub_icc).norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hle
    have h2_int : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 / Real.sin θ) volume ε (π - ε) :=
      (((hg.mono hsub_icc).norm.pow 2).div Real.continuous_sin.continuousOn
        (fun θ hθ => hsin_ne θ (by rwa [Set.uIcc_of_le hle]))).intervalIntegrable_of_Icc hle
    have h3_int : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 * Real.sin θ) volume ε (π - ε) :=
      (((hg.mono hsub_icc).norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hle
    have hF'_int : IntervalIntegrable
        (fun θ => -Real.sin θ * ‖g θ‖ ^ 2 + Real.cos θ * (2 * (star (g θ) * g' θ).re)) volume ε (π - ε) :=
      (((Real.continuous_sin.neg.continuousOn).mul ((hg.mono hsub_icc).norm.pow 2)).add
        (Real.continuous_cos.continuousOn.mul (continuousOn_const.mul
          (Complex.continuous_re.comp_continuousOn
            ((Complex.continuous_conj.comp_continuousOn (hg.mono hsub_icc)).mul (hg'.mono hsub_icc)))))).intervalIntegrable_of_Icc hle
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
    have hnonneg : 0 ≤ ∫ θ in ε..(π - ε),
        (‖g' θ‖ ^ 2 * Real.sin θ + ‖g θ‖ ^ 2 / Real.sin θ - 2 * (‖g θ‖ ^ 2 * Real.sin θ) -
          (-Real.sin θ * ‖g θ‖ ^ 2 + Real.cos θ * (2 * (star (g θ) * g' θ).re))) := by
      refine intervalIntegral.integral_nonneg hle fun θ hθ => ?_
      have hsp := hsin_pos θ (by rwa [Set.uIcc_of_le hle]); have hsne := hsp.ne'
      have hsq : 0 ≤ Real.sin θ * ‖g' θ + ((-(Real.cos θ / Real.sin θ) : ℝ) : ℂ) * g θ‖ ^ 2 := by positivity
      have hid : Real.sin θ * ‖g' θ + ((-(Real.cos θ / Real.sin θ) : ℝ) : ℂ) * g θ‖ ^ 2 =
          ‖g' θ‖ ^ 2 * Real.sin θ + ‖g θ‖ ^ 2 / Real.sin θ - 2 * (‖g θ‖ ^ 2 * Real.sin θ) -
          (-Real.sin θ * ‖g θ‖ ^ 2 + Real.cos θ * (2 * (star (g θ) * g' θ).re)) := by
        rw [norm_add_real_mul_sq]
        have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
        field_simp; nlinarith [hcs]
      linarith
    rw [intervalIntegral.integral_sub ((h1_int.add h2_int).sub (h3_int.const_mul 2)) hF'_int,
        intervalIntegral.integral_sub (h1_int.add h2_int) (h3_int.const_mul 2),
        intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul, hFTC] at hnonneg
    exact hnonneg
  let ε : ℕ → ℝ := fun n => π / (4 * ((n : ℝ) + 2))
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lt : ∀ n, ε n < π / 4 := fun n => by
    dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  have hε_t0 : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    simpa [ε, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul π
  have hpiε_t : Tendsto (fun n => π - ε n) atTop (𝓝 π) := by simpa using tendsto_const_nhds.sub hε_t0
  have hi1 : IntervalIntegrable (fun θ => ‖g' θ‖ ^ 2 * Real.sin θ) volume 0 π :=
    ((hg'.norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi.le
  have hi3 : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 * Real.sin θ) volume 0 π :=
    ((hg.norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi.le
  have hi2 : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 / Real.sin θ) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le]
    have hmeas : AEStronglyMeasurable (fun θ => ‖g θ‖ ^ 2 / Real.sin θ) (volume.restrict (Set.Ioo 0 π)) :=
      (((hg.mono Set.Ioo_subset_Icc_self).norm.pow 2).div Real.continuous_sin.continuousOn
        (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).aestronglyMeasurable measurableSet_Ioo
    refine Integrable.mono' (g := fun _ => M ^ 2) (integrableOn_const (by simp)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖g θ‖ ^ 2 ≤ M ^ 2 * Real.sin θ ^ 2 := by
      calc ‖g θ‖ ^ 2 ≤ (M * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound θ hθ) 2
        _ = M ^ 2 * Real.sin θ ^ 2 := by ring
    have h2 : ‖g θ‖ ^ 2 / Real.sin θ ≤ M ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
    exact h2.trans (mul_le_of_le_one_right (sq_nonneg M) (Real.sin_le_one θ))
  have hb1 : Tendsto (fun n => Real.cos (ε n) * ‖g (ε n)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by
      simpa using (((Real.continuous_sin.tendsto 0).comp hε_t0).pow 2).const_mul (M ^ 2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖g (ε n)‖)]
    have h2 : ‖g (ε n)‖ ^ 2 ≤ M ^ 2 * Real.sin (ε n) ^ 2 := by
      calc ‖g (ε n)‖ ^ 2 ≤ (M * Real.sin (ε n)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hbound (ε n) ⟨hε_pos n, by linarith [hε_lt n]⟩) 2
        _ = M ^ 2 * Real.sin (ε n) ^ 2 := by ring
    calc |Real.cos (ε n)| * ‖g (ε n)‖ ^ 2 ≤ 1 * (M ^ 2 * Real.sin (ε n) ^ 2) :=
          mul_le_mul (Real.abs_cos_le_one _) h2 (sq_nonneg _) zero_le_one
      _ = M ^ 2 * Real.sin (ε n) ^ 2 := one_mul _
  have hb2 : Tendsto (fun n => Real.cos (π - ε n) * ‖g (π - ε n)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by
      simpa only [Real.sin_pi, zero_pow two_ne_zero, mul_zero] using
        (((Real.continuous_sin.tendsto π).comp hpiε_t).pow 2).const_mul (M ^ 2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖g (π - ε n)‖)]
    have h2 : ‖g (π - ε n)‖ ^ 2 ≤ M ^ 2 * Real.sin (π - ε n) ^ 2 := by
      calc ‖g (π - ε n)‖ ^ 2 ≤ (M * Real.sin (π - ε n)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hbound (π - ε n) ⟨by linarith [hε_lt n], by linarith [hε_pos n]⟩) 2
        _ = M ^ 2 * Real.sin (π - ε n) ^ 2 := by ring
    calc |Real.cos (π - ε n)| * ‖g (π - ε n)‖ ^ 2 ≤ 1 * (M ^ 2 * Real.sin (π - ε n) ^ 2) :=
          mul_le_mul (Real.abs_cos_le_one _) h2 (sq_nonneg _) zero_le_one
      _ = M ^ 2 * Real.sin (π - ε n) ^ 2 := one_mul _
  have hlim := (((tendsto_trim_zero_pi hi1).add (tendsto_trim_zero_pi hi2)).sub
    ((tendsto_trim_zero_pi hi3).const_mul 2)).sub (hb2.sub hb1)
  have hge := ge_of_tendsto hlim (Eventually.of_forall fun n => hε_ineq (ε n) (hε_pos n) (hε_lt n))
  linarith

private lemma theta_legendre_poincare {g g' : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc 0 π))
    (hderiv : ∀ θ ∈ Set.Ioo 0 π, HasDerivAt g (g' θ) θ)
    (hg' : ContinuousOn g' (Set.Icc 0 π))
    (hmean : ∫ θ in (0 : ℝ)..π, g θ * (Real.sin θ : ℂ) = 0) :
    2 * ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 * Real.sin θ ≤
      ∫ θ in (0 : ℝ)..π, ‖g' θ‖ ^ 2 * Real.sin θ := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  let V : ℝ → ℂ := fun θ => ∫ t in (0 : ℝ)..θ, g t * (Real.sin t : ℂ)
  have hgsin_cont : ContinuousOn (fun t => g t * (Real.sin t : ℂ)) (Set.Icc 0 π) :=
    hg.mul (Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn
  have hV_deriv : ∀ θ ∈ Set.Ioo 0 π, HasDerivAt V (g θ * (Real.sin θ : ℂ)) θ := fun θ hθ =>
    intervalIntegral.integral_hasDerivAt_right
      ((hgsin_cont.mono (Set.Icc_subset_Icc_right hθ.2.le)).intervalIntegrable_of_Icc hθ.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hgsin_cont.mono Set.Ioo_subset_Icc_self) θ hθ)
      (hgsin_cont.continuousAt (Icc_mem_nhds hθ.1 hθ.2))
  have hV_cont : ContinuousOn V (Set.Icc 0 π) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := π)
      (f := fun t => g t * (Real.sin t : ℂ)) (by
        rw [Set.uIcc_of_le hpi.le]; exact hgsin_cont.integrableOn_compact isCompact_Icc)
    rwa [Set.uIcc_of_le hpi.le] at h
  have hV0 : V 0 = 0 := intervalIntegral.integral_same
  have hVpi : V π = 0 := hmean
  obtain ⟨M, hM_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hV_bound : ∀ θ ∈ Set.Ioo 0 π, ‖V θ‖ ≤ M₀ * Real.sin θ ^ 2 := by
    intro θ hθ
    have h1 : ‖V θ‖ ≤ M₀ * (1 - Real.cos θ) := by
      calc ‖V θ‖ ≤ ∫ t in (0 : ℝ)..θ, ‖g t * (Real.sin t : ℂ)‖ := intervalIntegral.norm_integral_le_integral_norm hθ.1.le
        _ ≤ ∫ t in (0 : ℝ)..θ, M₀ * Real.sin t := by
            refine intervalIntegral.integral_mono_on hθ.1.le
              ((hgsin_cont.mono (Set.Icc_subset_Icc_right hθ.2.le)).norm.intervalIntegrable_of_Icc hθ.1.le)
              ((Real.continuous_sin.continuousOn.const_mul M₀).intervalIntegrable_of_Icc hθ.1.le) fun t ht => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hθ.2.le))]
            exact mul_le_mul_of_nonneg_right ((hM_bound t ⟨ht.1, ht.2.trans hθ.2.le⟩).trans (le_max_left _ _))
              (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hθ.2.le))
        _ = M₀ * (1 - Real.cos θ) := by rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero]
    have h2 : ‖V θ‖ ≤ M₀ * (1 + Real.cos θ) := by
      have heq : V θ = -(∫ t in θ..π, g t * (Real.sin t : ℂ)) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hgsin_cont.mono (Set.Icc_subset_Icc_right hθ.2.le)).intervalIntegrable_of_Icc (μ := volume) hθ.1.le)
          ((hgsin_cont.mono (Set.Icc_subset_Icc_left hθ.1.le)).intervalIntegrable_of_Icc (μ := volume) hθ.2.le)
        rw [hmean] at hadd; exact eq_neg_of_add_eq_zero_left hadd
      calc ‖V θ‖ = ‖∫ t in θ..π, g t * (Real.sin t : ℂ)‖ := by rw [heq, norm_neg]
        _ ≤ ∫ t in θ..π, ‖g t * (Real.sin t : ℂ)‖ := intervalIntegral.norm_integral_le_integral_norm hθ.2.le
        _ ≤ ∫ t in θ..π, M₀ * Real.sin t := by
            refine intervalIntegral.integral_mono_on hθ.2.le
              ((hgsin_cont.mono (Set.Icc_subset_Icc_left hθ.1.le)).norm.intervalIntegrable_of_Icc hθ.2.le)
              ((Real.continuous_sin.continuousOn.const_mul M₀).intervalIntegrable_of_Icc hθ.2.le) fun t ht => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hθ.1.le.trans ht.1) ht.2)]
            exact mul_le_mul_of_nonneg_right ((hM_bound t ⟨hθ.1.le.trans ht.1, ht.2⟩).trans (le_max_left _ _))
              (Real.sin_nonneg_of_nonneg_of_le_pi (hθ.1.le.trans ht.1) ht.2)
        _ = M₀ * (1 + Real.cos θ) := by rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi]; ring
    have hsq_id : (1 - Real.cos θ) * (1 + Real.cos θ) = Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    by_cases hc : 0 ≤ Real.cos θ
    · exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith [hsq_id, Real.cos_le_one θ]) hM₀)
    · exact h2.trans (mul_le_mul_of_nonneg_left (by nlinarith [hsq_id, Real.neg_one_le_cos θ]) hM₀)
  have hC_int : IntervalIntegrable (fun θ => ‖V θ‖ ^ 2 / Real.sin θ) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le]
    have hmeas : AEStronglyMeasurable (fun θ => ‖V θ‖ ^ 2 / Real.sin θ) (volume.restrict (Set.Ioo 0 π)) :=
      (((hV_cont.mono Set.Ioo_subset_Icc_self).norm.pow 2).div Real.continuous_sin.continuousOn
        (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).aestronglyMeasurable measurableSet_Ioo
    refine Integrable.mono' (g := fun _ => M₀ ^ 2) (integrableOn_const (by simp)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖V θ‖ ^ 2 ≤ M₀ ^ 2 * Real.sin θ ^ 4 := by
      calc ‖V θ‖ ^ 2 ≤ (M₀ * Real.sin θ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hV_bound θ hθ) 2
        _ = M₀ ^ 2 * Real.sin θ ^ 4 := by ring
    have h2 : ‖V θ‖ ^ 2 / Real.sin θ ≤ M₀ ^ 2 * Real.sin θ ^ 3 := by rw [div_le_iff₀ hsp]; linarith
    have h3 : Real.sin θ ^ 3 ≤ 1 := by
      calc Real.sin θ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hsp.le (Real.sin_le_one θ) 3
        _ = 1 := one_pow 3
    exact h2.trans (mul_le_of_le_one_right (sq_nonneg M₀) h3)
  have hstepA : 2 * ∫ θ in (0 : ℝ)..π, ‖V θ‖ ^ 2 / Real.sin θ ≤
      ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 * Real.sin θ := by
    have hε_ineq : ∀ ε : ℝ, 0 < ε → ε < π / 4 →
        0 ≤ (∫ θ in ε..(π - ε), ‖g θ‖ ^ 2 * Real.sin θ) -
            2 * (∫ θ in ε..(π - ε), ‖V θ‖ ^ 2 / Real.sin θ) -
            (2 * Real.cos (π - ε) / Real.sin (π - ε) ^ 2 * ‖V (π - ε)‖ ^ 2 -
             2 * Real.cos ε / Real.sin ε ^ 2 * ‖V ε‖ ^ 2) := by
      intro ε hε hε4
      have hle : ε ≤ π - ε := by linarith
      have hsub : Set.uIcc ε (π - ε) ⊆ Set.Ioo 0 π := by
        rw [Set.uIcc_of_le hle]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsub_icc : Set.Icc ε (π - ε) ⊆ Set.Icc 0 π := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsin_pos : ∀ θ ∈ Set.uIcc ε (π - ε), 0 < Real.sin θ := fun θ hθ =>
        Real.sin_pos_of_pos_of_lt_pi (hsub hθ).1 (hsub hθ).2
      have hsin_ne : ∀ θ ∈ Set.uIcc ε (π - ε), Real.sin θ ≠ 0 := fun θ hθ => (hsin_pos θ hθ).ne'
      have hF_deriv : ∀ θ ∈ Set.uIcc ε (π - ε),
          HasDerivAt (fun t => (2 * Real.cos t / Real.sin t ^ 2) * ‖V t‖ ^ 2)
            (((-2 * Real.sin θ ^ 2 - 4 * Real.cos θ ^ 2) / Real.sin θ ^ 3) * ‖V θ‖ ^ 2 +
              (2 * Real.cos θ / Real.sin θ ^ 2) * (2 * (star (V θ) * (g θ * (Real.sin θ : ℂ))).re)) θ := by
        intro θ hθ
        have hsne := hsin_ne θ hθ
        have hd1 : HasDerivAt (fun t => 2 * Real.cos t / Real.sin t ^ 2)
            ((-2 * Real.sin θ ^ 2 - 4 * Real.cos θ ^ 2) / Real.sin θ ^ 3) θ :=
          ((((Real.hasDerivAt_cos θ).const_mul 2).div ((Real.hasDerivAt_sin θ).pow 2) (pow_ne_zero 2 hsne)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_sub_cancel, pow_one]; field_simp; ring)
        exact (hd1.mul (hasDerivAt_norm_sq (hV_deriv θ (hsub hθ)))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have h1_int : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 * Real.sin θ) volume ε (π - ε) :=
        (((hg.mono hsub_icc).norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hle
      have h2_int : IntervalIntegrable (fun θ => ‖V θ‖ ^ 2 / Real.sin θ) volume ε (π - ε) :=
        (((hV_cont.mono hsub_icc).norm.pow 2).div Real.continuous_sin.continuousOn
          (fun θ hθ => hsin_ne θ (by rwa [Set.uIcc_of_le hle]))).intervalIntegrable_of_Icc hle
      have hF'_int : IntervalIntegrable
          (fun θ => ((-2 * Real.sin θ ^ 2 - 4 * Real.cos θ ^ 2) / Real.sin θ ^ 3) * ‖V θ‖ ^ 2 +
            (2 * Real.cos θ / Real.sin θ ^ 2) * (2 * (star (V θ) * (g θ * (Real.sin θ : ℂ))).re)) volume ε (π - ε) := by
        refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
        have hsn : ∀ θ ∈ Set.Icc ε (π - ε), Real.sin θ ≠ 0 := fun θ hθ => hsin_ne θ (by rwa [Set.uIcc_of_le hle])
        exact (((continuousOn_const.mul (Real.continuous_sin.continuousOn.pow 2)).sub
          (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 2))).div
          (Real.continuous_sin.continuousOn.pow 3) (fun θ hθ => pow_ne_zero 3 (hsn θ hθ)) |>.mul
            ((hV_cont.mono hsub_icc).norm.pow 2)).add
          (((continuousOn_const.mul Real.continuous_cos.continuousOn).div
            (Real.continuous_sin.continuousOn.pow 2) (fun θ hθ => pow_ne_zero 2 (hsn θ hθ))).mul
            (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
              ((Complex.continuous_conj.comp_continuousOn (hV_cont.mono hsub_icc)).mul (hgsin_cont.mono hsub_icc)))))
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
      have hnonneg : 0 ≤ ∫ θ in ε..(π - ε),
          (‖g θ‖ ^ 2 * Real.sin θ - 2 * (‖V θ‖ ^ 2 / Real.sin θ) -
            (((-2 * Real.sin θ ^ 2 - 4 * Real.cos θ ^ 2) / Real.sin θ ^ 3) * ‖V θ‖ ^ 2 +
              (2 * Real.cos θ / Real.sin θ ^ 2) * (2 * (star (V θ) * (g θ * (Real.sin θ : ℂ))).re))) := by
        refine intervalIntegral.integral_nonneg hle fun θ hθ => ?_
        have hsp := hsin_pos θ (by rwa [Set.uIcc_of_le hle]); have hsne := hsp.ne'
        have hsq : 0 ≤ (1 / Real.sin θ) * ‖g θ * (Real.sin θ : ℂ) + ((-(2 * Real.cos θ / Real.sin θ) : ℝ) : ℂ) * V θ‖ ^ 2 := by positivity
        have hid : (1 / Real.sin θ) * ‖g θ * (Real.sin θ : ℂ) + ((-(2 * Real.cos θ / Real.sin θ) : ℝ) : ℂ) * V θ‖ ^ 2 =
            ‖g θ‖ ^ 2 * Real.sin θ - 2 * (‖V θ‖ ^ 2 / Real.sin θ) -
            (((-2 * Real.sin θ ^ 2 - 4 * Real.cos θ ^ 2) / Real.sin θ ^ 3) * ‖V θ‖ ^ 2 +
              (2 * Real.cos θ / Real.sin θ ^ 2) * (2 * (star (V θ) * (g θ * (Real.sin θ : ℂ))).re)) := by
          rw [norm_add_real_mul_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsp.le, mul_pow]
          field_simp; ring
        linarith
      rw [intervalIntegral.integral_sub (h1_int.sub (h2_int.const_mul 2)) hF'_int,
          intervalIntegral.integral_sub h1_int (h2_int.const_mul 2), intervalIntegral.integral_const_mul, hFTC] at hnonneg
      exact hnonneg
    let ε : ℕ → ℝ := fun n => π / (4 * ((n : ℝ) + 2))
    have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
    have hε_lt : ∀ n, ε n < π / 4 := fun n => by
      dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
    have hε_t0 : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      simpa [ε, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul π
    have hpiε_t : Tendsto (fun n => π - ε n) atTop (𝓝 π) := by simpa using tendsto_const_nhds.sub hε_t0
    have hi1 : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 * Real.sin θ) volume 0 π :=
      ((hg.norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi.le
    have hb_bound : ∀ θ ∈ Set.Ioo 0 π,
        ‖2 * Real.cos θ / Real.sin θ ^ 2 * ‖V θ‖ ^ 2‖ ≤ 2 * M₀ ^ 2 * Real.sin θ ^ 2 := by
      intro θ hθ
      have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2; have hsne := hsp.ne'
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sq_nonneg (Real.sin θ)), abs_of_nonneg (sq_nonneg ‖V θ‖)]
      have hV2 : ‖V θ‖ ^ 2 ≤ M₀ ^ 2 * Real.sin θ ^ 4 := by
        calc ‖V θ‖ ^ 2 ≤ (M₀ * Real.sin θ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hV_bound θ hθ) 2
          _ = M₀ ^ 2 * Real.sin θ ^ 4 := by ring
      have h1 : 2 * |Real.cos θ| / Real.sin θ ^ 2 * ‖V θ‖ ^ 2 ≤
          2 * 1 / Real.sin θ ^ 2 * (M₀ ^ 2 * Real.sin θ ^ 4) := by gcongr; exact Real.abs_cos_le_one _
      refine h1.trans_eq ?_; field_simp
    have hb1 : Tendsto (fun n => 2 * Real.cos (ε n) / Real.sin (ε n) ^ 2 * ‖V (ε n)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hb_bound (ε n) ⟨hε_pos n, by linarith [hε_lt n]⟩) (by
        simpa using (((Real.continuous_sin.tendsto 0).comp hε_t0).pow 2).const_mul (2 * M₀ ^ 2))
    have hb2 : Tendsto (fun n => 2 * Real.cos (π - ε n) / Real.sin (π - ε n) ^ 2 * ‖V (π - ε n)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hb_bound (π - ε n) ⟨by linarith [hε_lt n], by linarith [hε_pos n]⟩) (by
        simpa using (((Real.continuous_sin.tendsto π).comp hpiε_t).pow 2).const_mul (2 * M₀ ^ 2))
    have hlim := ((tendsto_trim_zero_pi hi1).sub ((tendsto_trim_zero_pi hC_int).const_mul 2)).sub (hb2.sub hb1)
    have hge := ge_of_tendsto hlim (Eventually.of_forall fun n => hε_ineq (ε n) (hε_pos n) (hε_lt n))
    linarith
  have hIBP : ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 * Real.sin θ =
      -∫ θ in (0 : ℝ)..π, (star (g' θ) * V θ).re := by
    have hF_deriv : ∀ θ ∈ Set.Ioo 0 π,
        HasDerivAt (fun t => (star (g t) * V t).re)
          ((star (g' θ) * V θ).re + ‖g θ‖ ^ 2 * Real.sin θ) θ := by
      intro θ hθ
      have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
        (((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ (hderiv θ hθ)).mul (hV_deriv θ hθ)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      refine hre.congr_deriv ?_
      have hconj_coe : ∀ z : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = star z := fun _ => rfl
      simp only [Function.comp_apply, Complex.reCLM_apply, hconj_coe, Complex.conjCLE_apply,
        ← Complex.star_def, Complex.add_re]
      congr 1
      rw [← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re]
    have h1_int : IntervalIntegrable (fun θ => (star (g' θ) * V θ).re) volume 0 π :=
      (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hg').mul hV_cont)).intervalIntegrable_of_Icc hpi.le
    have h2_int : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 * Real.sin θ) volume 0 π :=
      ((hg.norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi.le
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi.le
      (Complex.continuous_re.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn hg).mul hV_cont))
      hF_deriv (h1_int.add h2_int)
    dsimp only [Function.comp_apply, Pi.mul_apply] at hFTC
    rw [hVpi, hV0, mul_zero, mul_zero, Complex.zero_re, sub_self, intervalIntegral.integral_add h1_int h2_int] at hFTC
    linarith
  have hCS : ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 * Real.sin θ ≤
      (1 / 4 : ℝ) * (∫ θ in (0 : ℝ)..π, ‖g' θ‖ ^ 2 * Real.sin θ) +
      ∫ θ in (0 : ℝ)..π, ‖V θ‖ ^ 2 / Real.sin θ := by
    have hpt : ∀ θ ∈ Set.Ioo 0 π, -(star (g' θ) * V θ).re ≤
        (1 / 4 : ℝ) * (‖g' θ‖ ^ 2 * Real.sin θ) + ‖V θ‖ ^ 2 / Real.sin θ := by
      intro θ hθ
      have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hre : -(star (g' θ) * V θ).re ≤ ‖g' θ‖ * ‖V θ‖ :=
        (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star]))
      have hsq : 0 ≤ (Real.sqrt (Real.sin θ) / 2 * ‖g' θ‖ - ‖V θ‖ / Real.sqrt (Real.sin θ)) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt (Real.sin θ) ≠ 0 := (Real.sqrt_pos.mpr hsp).ne'
      have hs2 : Real.sqrt (Real.sin θ) ^ 2 = Real.sin θ := Real.sq_sqrt hsp.le
      have hexp : (Real.sqrt (Real.sin θ) / 2 * ‖g' θ‖ - ‖V θ‖ / Real.sqrt (Real.sin θ)) ^ 2 =
          (1 / 4 : ℝ) * (‖g' θ‖ ^ 2 * Real.sin θ) - ‖g' θ‖ * ‖V θ‖ + ‖V θ‖ ^ 2 / Real.sin θ := by
        field_simp; rw [hs2]; ring
      linarith
    have h1_int : IntervalIntegrable (fun θ => -(star (g' θ) * V θ).re) volume 0 π :=
      (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hg').mul hV_cont)).neg.intervalIntegrable_of_Icc hpi.le
    have hB_int : IntervalIntegrable (fun θ => ‖g' θ‖ ^ 2 * Real.sin θ) volume 0 π :=
      ((hg'.norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi.le
    have hmono : ∫ θ in (0 : ℝ)..π, -(star (g' θ) * V θ).re ≤
        ∫ θ in (0 : ℝ)..π, ((1 / 4 : ℝ) * (‖g' θ‖ ^ 2 * Real.sin θ) + ‖V θ‖ ^ 2 / Real.sin θ) := by
      rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le]
      refine integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp h1_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp ((hB_int.const_mul _).add hC_int)) ?_
      change ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 π), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [show ∀ᵐ θ ∂volume, θ ≠ π by simp [ae_iff]] with θ hne hθ
      exact hpt θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add (hB_int.const_mul _) hC_int,
        intervalIntegral.integral_const_mul] at hmono
    linarith [hIBP, hmono]
  linarith [hstepA, hCS]

private lemma radial_l1_ineq {w w' : ℝ → ℂ} {C0 : ℝ}
    (hw : ContinuousOn w (Set.Ioi 0))
    (hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt w (w' r) r)
    (hw' : ContinuousOn w' (Set.Ioi 0))
    (hC0 : 0 ≤ C0)
    (h0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖w r‖ ≤ C0 * r ^ 2)
    (hinf : Tendsto (fun r : ℝ => (1 / 2 - 2 / r) * ‖w r‖ ^ 2) atTop (𝓝 0))
    (hint1 : IntegrableOn (fun r => ‖w' r‖ ^ 2) (Set.Ioi 0))
    (hint2 : IntegrableOn (fun r => ‖w r‖ ^ 2 / r ^ 2) (Set.Ioi 0))
    (hint3 : IntegrableOn (fun r => ‖w r‖ ^ 2 / r) (Set.Ioi 0))
    (hint4 : IntegrableOn (fun r => ‖w r‖ ^ 2) (Set.Ioi 0)) :
    0 ≤ ∫ r in Set.Ioi (0 : ℝ),
      ((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) := by
  have hint_all : IntegrableOn
      (fun r => (1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) (Set.Ioi 0) := by
    have heq : (fun r => (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) =
        (fun r => ‖w r‖ ^ 2 / r ^ 2 - ‖w r‖ ^ 2 / r + (1 / 8 : ℝ) * ‖w r‖ ^ 2) := by ext r; ring
    exact (hint1.const_mul _).add (by rw [heq]; exact (hint2.sub hint3).add (hint4.const_mul _))
  have hseg : ∀ ε R : ℝ, 0 < ε → ε < R →
      0 ≤ (∫ r in ε..R, ((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2)) +
          ((1 / 2 : ℝ) * (1 / 2 - 2 / R) * ‖w R‖ ^ 2 - (1 / 2 : ℝ) * (1 / 2 - 2 / ε) * ‖w ε‖ ^ 2) := by
    intro ε R hε hεR
    have hle := hεR.le
    have hsub : Set.uIcc ε R ⊆ Set.Ioi 0 := by rw [Set.uIcc_of_le hle]; intro r hr; exact lt_of_lt_of_le hε hr.1
    have hsub_icc : Set.Icc ε R ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le hε hr.1
    have hF_deriv : ∀ r ∈ Set.uIcc ε R,
        HasDerivAt (fun t => (1 / 2 : ℝ) * (1 / 2 - 2 / t) * ‖w t‖ ^ 2)
          ((1 / r ^ 2) * ‖w r‖ ^ 2 + (1 / 2 - 2 / r) * (star (w r) * w' r).re) r := by
      intro r hr
      have hrne : r ≠ 0 := (hsub hr).ne'
      have hd1 : HasDerivAt (fun t => (1 / 2 : ℝ) * (1 / 2 - 2 / t)) (1 / r ^ 2) r := by
        have h2 : HasDerivAt (fun t => (1 / 2 : ℝ) * (1 / 2 - 2 * t⁻¹))
            ((1 / 2 : ℝ) * (0 - 2 * (-(r ^ 2)⁻¹))) r :=
          ((hasDerivAt_const r (1 / 2 : ℝ)).sub ((hasDerivAt_inv hrne).const_mul 2)).const_mul (1 / 2 : ℝ)
        convert h2 using 1
        · ext t; ring
        · field_simp; ring
      exact ((hd1.mul (hasDerivAt_norm_sq (hderiv r (hsub hr)))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hF'_int : IntervalIntegrable
        (fun r => (1 / r ^ 2) * ‖w r‖ ^ 2 + (1 / 2 - 2 / r) * (star (w r) * w' r).re) volume ε R := by
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      have hne : ∀ r ∈ Set.Icc ε R, r ≠ 0 := fun r hr => (hsub_icc hr).ne'
      exact ((continuousOn_const.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 (hne r hr))).mul
        ((hw.mono hsub_icc).norm.pow 2)).add
        ((continuousOn_const.sub (continuousOn_const.div continuousOn_id hne)).mul
          (Complex.continuous_re.comp_continuousOn
            ((Complex.continuous_conj.comp_continuousOn (hw.mono hsub_icc)).mul (hw'.mono hsub_icc))))
    have hmain_int : IntervalIntegrable
        (fun r => (1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) volume ε R := by
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      have hne : ∀ r ∈ Set.Icc ε R, r ≠ 0 := fun r hr => (hsub_icc hr).ne'
      exact (continuousOn_const.mul ((hw'.mono hsub_icc).norm.pow 2)).add
        ((((continuousOn_const.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 (hne r hr))).sub
          (continuousOn_const.div continuousOn_id hne)).add continuousOn_const).mul
          ((hw.mono hsub_icc).norm.pow 2))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
    have hnonneg : 0 ≤ ∫ r in ε..R,
        (((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) +
          ((1 / r ^ 2) * ‖w r‖ ^ 2 + (1 / 2 - 2 / r) * (star (w r) * w' r).re)) := by
      refine intervalIntegral.integral_nonneg hle fun r hr => ?_
      have hrne : r ≠ 0 := (hsub_icc hr).ne'
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖w' r + (((1 / 2 - 2 / r : ℝ)) : ℂ) * w r‖ ^ 2 := by positivity
      have hid : (1 / 2 : ℝ) * ‖w' r + (((1 / 2 - 2 / r : ℝ)) : ℂ) * w r‖ ^ 2 =
          ((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) +
          ((1 / r ^ 2) * ‖w r‖ ^ 2 + (1 / 2 - 2 / r) * (star (w r) * w' r).re) := by
        rw [norm_add_real_mul_sq]; field_simp; ring
      linarith
    rw [intervalIntegral.integral_add hmain_int hF'_int, hFTC] at hnonneg
    exact hnonneg
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let R : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hR_top : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lt1 : ∀ n, ε n < 1 := fun n => by
    dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_ltR : ∀ n, ε n < R n := fun n => by
    have := hε_lt1 n; dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_t0 : Tendsto ε atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hR_top).congr fun n => by simp [ε, R]
  have hb_inf : Tendsto (fun n => (1 / 2 : ℝ) * (1 / 2 - 2 / R n) * ‖w (R n)‖ ^ 2) atTop (𝓝 0) := by
    simpa [mul_assoc] using (hinf.comp hR_top).const_mul (1 / 2 : ℝ)
  have hb_zero : Tendsto (fun n => (1 / 2 : ℝ) * (1 / 2 - 2 / ε n) * ‖w (ε n)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using (hε_t0.pow 3).const_mul ((3 / 2 : ℝ) * C0 ^ 2))
    have hεp := hε_pos n; have hε1 := hε_lt1 n
    have hw_le : ‖w (ε n)‖ ^ 2 ≤ C0 ^ 2 * ε n ^ 4 := by
      calc ‖w (ε n)‖ ^ 2 ≤ (C0 * ε n ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h0 (ε n) ⟨hεp, hε1⟩) 2
        _ = C0 ^ 2 * ε n ^ 4 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg ‖w (ε n)‖)]
    have hcoeff : |1 / 2 - 2 / ε n| ≤ 3 / ε n := by
      rw [abs_le]
      have h2gt : 2 < 2 / ε n := by rw [lt_div_iff₀ hεp]; linarith
      have hle3 : 2 / ε n ≤ 3 / ε n := by gcongr; norm_num
      constructor <;> linarith
    have h3pos : 0 ≤ 3 / ε n := by positivity
    calc (1 / 2 : ℝ) * |1 / 2 - 2 / ε n| * ‖w (ε n)‖ ^ 2
        ≤ (1 / 2 : ℝ) * (3 / ε n) * (C0 ^ 2 * ε n ^ 4) := by gcongr
      _ = (3 / 2 : ℝ) * C0 ^ 2 * ε n ^ 3 := by field_simp
  have hlim := (tendsto_intervalIntegral_Ioi_zero hint_all).add (hb_inf.sub hb_zero)
  have hge := ge_of_tendsto hlim (Eventually.of_forall fun n => hseg (ε n) (R n) (hε_pos n) (hε_ltR n))
  linarith

private lemma radial_l1_psi {ψ ψ' : ℝ → ℂ} {R0 M : ℝ}
    (hR0 : 0 < R0)
    (hψ : ContinuousOn ψ (Set.Ici 0))
    (hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ (ψ' r) r)
    (hψ' : ContinuousOn ψ' (Set.Ici 0))
    (hM : 0 ≤ M)
    (h0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖ψ r‖ ≤ M * r)
    (hsupp : ∀ r ≥ R0, ψ r = 0) :
    0 ≤ ∫ r in Set.Ioi (0 : ℝ),
      ((1 / 2 : ℝ) * r ^ 2 * ‖ψ' r‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖ψ r‖ ^ 2) := by
  let w : ℝ → ℂ := fun r => (r : ℂ) * ψ r
  let w' : ℝ → ℂ := fun r => ψ r + (r : ℂ) * ψ' r
  have hw_cont : ContinuousOn w (Set.Ici 0) := Complex.continuous_ofReal.continuousOn.mul hψ
  have hw'_cont : ContinuousOn w' (Set.Ici 0) := hψ.add (Complex.continuous_ofReal.continuousOn.mul hψ')
  have hw_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt w (w' r) r := by
    intro r hr
    have hrC : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
    exact ((hrC.mul (hderiv r hr)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp [w'])
  have hψ'_supp : ∀ r > R0, ψ' r = 0 := by
    intro r hr
    have hloc : ψ =ᶠ[𝓝 r] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht => hsupp t (le_of_lt ht)
    exact (hderiv r (lt_trans hR0 hr)).unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hloc)
  have hw_supp : ∀ r ≥ R0, w r = 0 := fun r hr => by simp [w, hsupp r hr]
  have hw'_supp : ∀ r > R0, w' r = 0 := fun r hr => by simp [w', hsupp r (le_of_lt hr), hψ'_supp r hr]
  have hint_compact : ∀ (h : ℝ → ℝ), ContinuousOn h (Set.Ici 0) → (∀ r > R0, h r = 0) →
      IntegrableOn h (Set.Ioi 0) := by
    intro h hc hs
    rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
    refine ⟨(hc.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self, ?_⟩
    exact (integrableOn_zero (μ := volume) (s := Set.Ioi R0)).congr_fun (fun r hr => (hs r hr).symm) measurableSet_Ioi
  have hint1 := hint_compact (fun r => ‖w' r‖ ^ 2) (hw'_cont.norm.pow 2) (fun r hr => by simp [hw'_supp r hr])
  have hint2 : IntegrableOn (fun r => ‖w r‖ ^ 2 / r ^ 2) (Set.Ioi 0) := by
    have hpsi2 := hint_compact (fun r => ‖ψ r‖ ^ 2) (hψ.norm.pow 2) (fun r hr => by simp [hsupp r (le_of_lt hr)])
    refine hpsi2.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hrp : 0 < r := hr
    simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le, mul_pow]; field_simp
  have hint3 : IntegrableOn (fun r => ‖w r‖ ^ 2 / r) (Set.Ioi 0) := by
    have hpsi3 := hint_compact (fun r => r * ‖ψ r‖ ^ 2) (continuousOn_id.mul (hψ.norm.pow 2))
      (fun r hr => by simp [hsupp r (le_of_lt hr)])
    refine hpsi3.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hrp : 0 < r := hr
    simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le, mul_pow]; field_simp
  have hint4 := hint_compact (fun r => ‖w r‖ ^ 2) (hw_cont.norm.pow 2) (fun r hr => by simp [hw_supp r (le_of_lt hr)])
  have hmain := radial_l1_ineq (hw_cont.mono Set.Ioi_subset_Ici_self) hw_deriv
    (hw'_cont.mono Set.Ioi_subset_Ici_self) hM
    (fun r hr => by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      calc r * ‖ψ r‖ ≤ r * (M * r) := mul_le_mul_of_nonneg_left (h0 r hr) hr.1.le
        _ = M * r ^ 2 := by ring)
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨R0, fun r hr => by simp [hw_supp r hr]⟩))
    hint1 hint2 hint3 hint4
  have hdiff_zero : ∫ r in Set.Ioi (0 : ℝ),
      (((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) -
       ((1 / 2 : ℝ) * r ^ 2 * ‖ψ' r‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖ψ r‖ ^ 2)) = 0 := by
    have hpt : ∀ r ∈ Set.Ioi (0 : ℝ),
        (((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) -
         ((1 / 2 : ℝ) * r ^ 2 * ‖ψ' r‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖ψ r‖ ^ 2)) =
        (1 / 2 : ℝ) * (‖ψ r‖ ^ 2 + r * (2 * (star (ψ r) * ψ' r).re)) := by
      intro r hr
      have hrp : 0 < r := hr; have hrne := hrp.ne'
      have hw2 : ‖w r‖ ^ 2 = r ^ 2 * ‖ψ r‖ ^ 2 := by
        simp [w, Complex.norm_real, Real.norm_of_nonneg hrp.le, mul_pow]
      have hw'2 : ‖w' r‖ ^ 2 = ‖ψ r‖ ^ 2 + 2 * r * (star (ψ r) * ψ' r).re + r ^ 2 * ‖ψ' r‖ ^ 2 := by
        have h1 : w' r = (r : ℂ) * ψ' r + ((1 : ℝ) : ℂ) * ψ r := by simp [w']; ring
        have h2 := norm_add_real_mul_sq ((r : ℂ) * ψ' r) (ψ r) 1
        simp only [one_mul, one_pow] at h2
        rw [h1, h2]
        have h3 : ‖(r : ℂ) * ψ' r‖ ^ 2 = r ^ 2 * ‖ψ' r‖ ^ 2 := by
          simp [Complex.norm_real, Real.norm_of_nonneg hrp.le, mul_pow]
        have h4 : (star (ψ r) * ((r : ℂ) * ψ' r)).re = r * (star (ψ r) * ψ' r).re := by
          rw [mul_left_comm, Complex.re_ofReal_mul]
        rw [h3, h4]; ring
      rw [hw2, hw'2]; field_simp; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hzero_tail : ∀ r > R0, (1 / 2 : ℝ) * (‖ψ r‖ ^ 2 + r * (2 * (star (ψ r) * ψ' r).re)) = 0 := by
      intro r hr; simp [hsupp r (le_of_lt hr), hψ'_supp r hr]
    have hcont : ContinuousOn (fun r => (1 / 2 : ℝ) * (‖ψ r‖ ^ 2 + r * (2 * (star (ψ r) * ψ' r).re))) (Set.Ici 0) :=
      continuousOn_const.mul ((hψ.norm.pow 2).add
        (continuousOn_id.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
          ((Complex.continuous_conj.comp_continuousOn hψ).mul hψ')))))
    have hsplit : ∫ r in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * (‖ψ r‖ ^ 2 + r * (2 * (star (ψ r) * ψ' r).re)) =
        ∫ r in (0 : ℝ)..R0, (1 / 2 : ℝ) * (‖ψ r‖ ^ 2 + r * (2 * (star (ψ r) * ψ' r).re)) := by
      rw [intervalIntegral.integral_of_le hR0.le, (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
      · rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => hzero_tail r hr)]; simp
      · exact (hcont.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
      · exact (integrableOn_zero (μ := volume) (s := Set.Ioi R0)).congr_fun (fun r hr => (hzero_tail r hr).symm) measurableSet_Ioi
    rw [hsplit]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR0.le
      (f := fun r => (1 / 2 : ℝ) * (r * ‖ψ r‖ ^ 2))
      (continuousOn_const.mul (continuousOn_id.mul ((hψ.mono Set.Icc_subset_Ici_self).norm.pow 2)))
      (fun r hr => by simpa [one_mul] using ((hasDerivAt_id r).mul (hasDerivAt_norm_sq (hderiv r hr.1))).const_mul (1 / 2 : ℝ))
      ((hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hR0.le)
    rw [hFTC, hsupp R0 le_rfl]; simp
  have hint_lhs : IntegrableOn
      (fun r => (1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) (Set.Ioi 0) := by
    have heq : (fun r => (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) =
        (fun r => ‖w r‖ ^ 2 / r ^ 2 - ‖w r‖ ^ 2 / r + (1 / 8 : ℝ) * ‖w r‖ ^ 2) := by ext r; ring
    exact (hint1.const_mul _).add (by rw [heq]; exact (hint2.sub hint3).add (hint4.const_mul _))
  have hint_rhs := hint_compact
    (fun r => (1 / 2 : ℝ) * r ^ 2 * ‖ψ' r‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖ψ r‖ ^ 2)
    (((continuousOn_const.mul (continuousOn_id.pow 2)).mul (hψ'.norm.pow 2)).add
      (((continuousOn_const.sub continuousOn_id).add ((continuousOn_id.pow 2).div_const 8)).mul (hψ.norm.pow 2)))
    (fun r hr => by simp [hsupp r (le_of_lt hr), hψ'_supp r hr])
  rw [integral_sub hint_lhs hint_rhs] at hdiff_zero
  linarith

private lemma radial_susy_duality {φ0 φ0' W W' : ℝ → ℂ}
    (hφ0 : ContinuousOn φ0 (Set.Ioi 0))
    (hφ0_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt φ0 (φ0' r) r)
    (hφ0' : ContinuousOn φ0' (Set.Ioi 0))
    (hW : ContinuousOn W (Set.Ioi 0))
    (hW_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt W (W' r) r)
    (hW' : ContinuousOn W' (Set.Ioi 0))
    (hode : ∀ r ∈ Set.Ioi (0 : ℝ), W' r = (((1 - 1 / r : ℝ)) : ℂ) * W r + (r : ℂ) * φ0 r)
    (hl1 : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖W' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖W r‖ ^ 2))
    (hb1_0 : Tendsto (fun r : ℝ => (1 - 1 / r) * ‖W r‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hb1_inf : Tendsto (fun r : ℝ => (1 - 1 / r) * ‖W r‖ ^ 2) atTop (𝓝 0))
    (hb2_0 : Tendsto (fun r : ℝ => r * (star (φ0 r) * W r).re) (𝓝[>] 0) (𝓝 0))
    (hb2_inf : Tendsto (fun r : ℝ => r * (star (φ0 r) * W r).re) atTop (𝓝 0))
    (hi_w : IntegrableOn (fun r => r ^ 2 * ‖φ0 r‖ ^ 2) (Set.Ioi 0))
    (hi_Aw : IntegrableOn (fun r => r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) (Set.Ioi 0))
    (hi_W : IntegrableOn (fun r => ‖W r‖ ^ 2) (Set.Ioi 0))
    (hi_Wr : IntegrableOn (fun r => ‖W r‖ ^ 2 / r) (Set.Ioi 0))
    (hi_Wr2 : IntegrableOn (fun r => ‖W r‖ ^ 2 / r ^ 2) (Set.Ioi 0))
    (hi_W' : IntegrableOn (fun r => ‖W' r‖ ^ 2) (Set.Ioi 0)) :
    (3 / 4 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2) ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let R : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hR_top : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_ltR : ∀ n, ε n < R n := fun n => by
    have h1 : ε n < 1 := by dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_t0 : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨(tendsto_inv_atTop_zero.comp hR_top).congr fun n => by simp [ε, R], Eventually.of_forall hε_pos⟩
  have hstepA : (3 / 4 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), ‖W r‖ ^ 2) ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2 := by
    have hdiff_seg : ∀ a b : ℝ, 0 < a → a < b →
        (∫ r in a..b, r ^ 2 * ‖φ0 r‖ ^ 2) -
        (∫ r in a..b, (‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2)) =
        -((1 - 1 / b) * ‖W b‖ ^ 2 - (1 - 1 / a) * ‖W a‖ ^ 2) := by
      intro a b ha hab
      have hle := hab.le
      have hsub : Set.uIcc a b ⊆ Set.Ioi 0 := by rw [Set.uIcc_of_le hle]; intro r hr; exact lt_of_lt_of_le ha hr.1
      have hsub_icc : Set.Icc a b ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le ha hr.1
      have hne : ∀ r ∈ Set.Icc a b, r ≠ 0 := fun r hr => (hsub_icc hr).ne'
      have hF_deriv : ∀ r ∈ Set.uIcc a b,
          HasDerivAt (fun t => -((1 - 1 / t) * ‖W t‖ ^ 2))
            (-((1 / r ^ 2) * ‖W r‖ ^ 2 + (1 - 1 / r) * (2 * (star (W r) * W' r).re))) r := by
        intro r hr
        have hrne : r ≠ 0 := (hsub hr).ne'
        have hd1 : HasDerivAt (fun t : ℝ => 1 - 1 / t) (1 / r ^ 2) r :=
          (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_inv hrne)).congr_of_eventuallyEq
            (Eventually.of_forall fun t => by simp [one_div])).congr_deriv (by rw [zero_sub, neg_neg, one_div])
        exact ((hd1.mul (hasDerivAt_norm_sq (hW_deriv r (hsub hr)))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).neg
      have hi1 : IntervalIntegrable (fun r => r ^ 2 * ‖φ0 r‖ ^ 2) volume a b :=
        ((continuousOn_id.pow 2).mul ((hφ0.mono hsub_icc).norm.pow 2)).intervalIntegrable_of_Icc hle
      have hi2 : IntervalIntegrable (fun r => ‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2) volume a b :=
        (((hW'.mono hsub_icc).norm.pow 2).add
          (((continuousOn_const.sub (continuousOn_const.div continuousOn_id hne)).add
            (continuousOn_const.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 (hne r hr)))).mul
            ((hW.mono hsub_icc).norm.pow 2))).intervalIntegrable_of_Icc hle
      have hpt : ∀ r ∈ Set.Icc a b,
          r ^ 2 * ‖φ0 r‖ ^ 2 - (‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2) =
          -((1 / r ^ 2) * ‖W r‖ ^ 2 + (1 - 1 / r) * (2 * (star (W r) * W' r).re)) := by
        intro r hr
        have hrp : 0 < r := hsub_icc hr; have hrne := hrp.ne'
        have heq1 : (r : ℂ) * φ0 r = W' r + ((-(1 - 1 / r) : ℝ) : ℂ) * W r := by
          have := hode r hrp; rw [Complex.ofReal_neg]; linear_combination -this
        have hsq := norm_add_real_mul_sq (W' r) (W r) (-(1 - 1 / r))
        have hn1 : ‖(r : ℂ) * φ0 r‖ ^ 2 = r ^ 2 * ‖φ0 r‖ ^ 2 := by
          simp [Complex.norm_real, Real.norm_of_nonneg hrp.le, mul_pow]
        rw [← heq1, hn1] at hsq; rw [hsq]; field_simp; ring
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hcong := intervalIntegral.integral_congr (a := a) (b := b) (μ := volume) fun r hr =>
        hpt r (by rwa [Set.uIcc_of_le hle] at hr)
      rw [hcong]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        ((intervalIntegrable_congr fun r hr => hpt r (by rw [Set.uIoc_of_le hle] at hr; exact ⟨hr.1.le, hr.2⟩)).mp (hi1.sub hi2))
      rw [hFTC]; ring
    have hi_mid : IntegrableOn (fun r => ‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2) (Set.Ioi 0) := by
      have heq : (fun r => (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2) =
          (fun r => ‖W r‖ ^ 2 - 2 * (‖W r‖ ^ 2 / r) + 2 * (‖W r‖ ^ 2 / r ^ 2)) := by ext r; ring
      exact hi_W'.add (by rw [heq]; exact (hi_W.sub (hi_Wr.const_mul 2)).add (hi_Wr2.const_mul 2))
    have hlim_lhs := (tendsto_intervalIntegral_Ioi_zero hi_w).sub (tendsto_intervalIntegral_Ioi_zero hi_mid)
    have hlim_rhs : Tendsto (fun n => -((1 - 1 / R n) * ‖W (R n)‖ ^ 2 - (1 - 1 / ε n) * ‖W (ε n)‖ ^ 2)) atTop (𝓝 0) := by
      simpa using ((hb1_inf.comp hR_top).sub (hb1_0.comp hε_t0)).neg
    have heq_int : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2) -
        (∫ r in Set.Ioi (0 : ℝ), (‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2)) = 0 :=
      tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n => (hdiff_seg (ε n) (R n) (hε_pos n) (hε_ltR n)).symm)
    have hcomb : (∫ r in Set.Ioi (0 : ℝ), (‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2)) -
        (3 / 4 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), ‖W r‖ ^ 2) =
        2 * ∫ r in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖W' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖W r‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_sub hi_mid (hi_W.const_mul _), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_; ring
    linarith
  have hstepB : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2 ≤
      (2 / 3 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) +
      (3 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), ‖W r‖ ^ 2) := by
    have hseg : ∀ a b : ℝ, 0 < a → a < b →
        (∫ r in a..b, r ^ 2 * ‖φ0 r‖ ^ 2) ≤
        (2 / 3 : ℝ) * (∫ r in a..b, r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) +
        (3 / 8 : ℝ) * (∫ r in a..b, ‖W r‖ ^ 2) +
        (b * (star (φ0 b) * W b).re - a * (star (φ0 a) * W a).re) := by
      intro a b ha hab
      have hle := hab.le
      have hsub : Set.uIcc a b ⊆ Set.Ioi 0 := by rw [Set.uIcc_of_le hle]; intro r hr; exact lt_of_lt_of_le ha hr.1
      have hsub_icc : Set.Icc a b ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le ha hr.1
      have hF_deriv : ∀ r ∈ Set.uIcc a b,
          HasDerivAt (fun t => t * (star (φ0 t) * W t).re)
            (r ^ 2 * ‖φ0 r‖ ^ 2 + (star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re) r := by
        intro r hr
        have hrp : 0 < r := hsub hr; have hrne : r ≠ 0 := hrp.ne'
        have hd_all := ((hasDerivAt_id r).mul ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
          (((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hφ0_deriv r hrp)).mul (hW_deriv r hrp)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
        refine hd_all.congr_deriv ?_
        have hconj_coe : ∀ z : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = star z := fun _ => rfl
        simp only [id_eq, one_mul, Function.comp_apply, Pi.mul_apply, Complex.reCLM_apply,
          hconj_coe, Complex.conjCLE_apply, ← Complex.star_def, hode r hrp]
        have hnorm : (star (φ0 r) * ((r : ℂ) * φ0 r)).re = r * ‖φ0 r‖ ^ 2 := by
          rw [mul_left_comm, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        have hlin1 : (star (φ0 r) * ((((1 - 1 / r : ℝ)) : ℂ) * W r)).re = (1 - 1 / r) * (star (φ0 r) * W r).re := by
          rw [mul_left_comm, Complex.re_ofReal_mul]
        have hlin2 : (star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re =
            r * (star (φ0' r) * W r).re + r * (star (φ0 r) * W r).re := by
          rw [show star ((r : ℂ) * (φ0' r + φ0 r)) * W r =
              (r : ℂ) * (star (φ0' r) * W r) + (r : ℂ) * (star (φ0 r) * W r) by
            rw [star_mul, star_add, Complex.star_def, Complex.conj_ofReal]; ring]
          rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        rw [mul_add, Complex.add_re, Complex.add_re, hnorm, hlin1, hlin2]
        field_simp; ring
      have hi1 : IntervalIntegrable (fun r => r ^ 2 * ‖φ0 r‖ ^ 2) volume a b :=
        ((continuousOn_id.pow 2).mul ((hφ0.mono hsub_icc).norm.pow 2)).intervalIntegrable_of_Icc hle
      have hi2 : IntervalIntegrable (fun r => (star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re) volume a b :=
        (Complex.continuous_re.comp_continuousOn
          ((Complex.continuous_conj.comp_continuousOn
            (Complex.continuous_ofReal.continuousOn.mul ((hφ0'.mono hsub_icc).add (hφ0.mono hsub_icc)))).mul
            (hW.mono hsub_icc))).intervalIntegrable_of_Icc hle
      have hiA : IntervalIntegrable (fun r => r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) volume a b :=
        ((continuousOn_id.pow 2).mul (((hφ0'.mono hsub_icc).add (hφ0.mono hsub_icc)).norm.pow 2)).intervalIntegrable_of_Icc hle
      have hiB : IntervalIntegrable (fun r => ‖W r‖ ^ 2) volume a b :=
        ((hW.mono hsub_icc).norm.pow 2).intervalIntegrable_of_Icc hle
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2] at hFTC
      have hpt : ∀ r ∈ Set.Icc a b, -(star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re ≤
          (2 / 3 : ℝ) * (r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) + (3 / 8 : ℝ) * ‖W r‖ ^ 2 := by
        intro r hr
        have hrp : 0 < r := hsub_icc hr
        have hre : -(star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re ≤ (r * ‖φ0' r + φ0 r‖) * ‖W r‖ :=
          (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (by
            rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le]))
        have hsq : 0 ≤ (2 * (r * ‖φ0' r + φ0 r‖) - (3 / 2 : ℝ) * ‖W r‖) ^ 2 := sq_nonneg _
        nlinarith [hre, hsq]
      have hmono := intervalIntegral.integral_mono_on hle hi2.neg ((hiA.const_mul _).add (hiB.const_mul _)) hpt
      have hneg_eq : (∫ r in a..b, (-fun r : ℝ => (star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re) r) =
          -(∫ r in a..b, (star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re) := intervalIntegral.integral_neg
      rw [hneg_eq, intervalIntegral.integral_add (hiA.const_mul _) (hiB.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      linarith
    have hlim_rhs : Tendsto (fun n =>
        (2 / 3 : ℝ) * (∫ r in ε n..R n, r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) +
        (3 / 8 : ℝ) * (∫ r in ε n..R n, ‖W r‖ ^ 2) +
        (R n * (star (φ0 (R n)) * W (R n)).re - ε n * (star (φ0 (ε n)) * W (ε n)).re)) atTop
        (𝓝 ((2 / 3 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) +
            (3 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), ‖W r‖ ^ 2) + (0 - 0))) :=
      (((tendsto_intervalIntegral_Ioi_zero hi_Aw).const_mul _).add
        ((tendsto_intervalIntegral_Ioi_zero hi_W).const_mul _)).add
        ((hb2_inf.comp hR_top).sub (hb2_0.comp hε_t0))
    have hle := le_of_tendsto_of_tendsto (tendsto_intervalIntegral_Ioi_zero hi_w) hlim_rhs
      (Eventually.of_forall fun n => hseg (ε n) (R n) (hε_pos n) (hε_ltR n))
    linarith
  linarith

private lemma integrableOn_Ioi_of_poly_exp {W : ℝ → ℂ} {R0 C0 C1 K : ℝ}
    (hR0 : 0 < R0) (hW : ContinuousOn W (Set.Ioi 0))
    (h0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖W r‖ ≤ C0 * r ^ 2)
    (htail : ∀ r ≥ R0, ‖W r‖ ≤ C1 * (r + K) * Real.exp (-r))
    (k : ℤ) (hk1 : -2 ≤ k) (hk2 : k ≤ 0) :
    IntegrableOn (fun r : ℝ => r ^ k * ‖W r‖ ^ 2) (Set.Ioi 0) := by
  have hC0 : 0 ≤ C0 := by
    have := h0 (1 / 2) ⟨by norm_num, by norm_num⟩
    have hnn : 0 ≤ ‖W (1 / 2)‖ := norm_nonneg _
    nlinarith
  have hC1 : 0 ≤ C1 := by
    have hr := htail (max R0 (|K| + 1)) (le_max_left _ _)
    have hnn : 0 ≤ ‖W (max R0 (|K| + 1))‖ := norm_nonneg _
    have hpos : 0 < (max R0 (|K| + 1) + K) * Real.exp (-(max R0 (|K| + 1))) := by
      have : |K| + 1 ≤ max R0 (|K| + 1) := le_max_right _ _
      have : 0 < max R0 (|K| + 1) + K := by linarith [neg_abs_le K]
      positivity
    nlinarith
  set a := min R0 (1 / 2 : ℝ)
  have ha : 0 < a := lt_min hR0 (by norm_num)
  have haR : a ≤ R0 := min_le_left _ _
  have ha1 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, (Set.Ioc_union_Ioc_eq_Ioc ha.le haR).symm,
      integrableOn_union, integrableOn_union]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ k * ‖W r‖ ^ 2) (volume.restrict (Set.Ioc 0 a)) :=
      ((continuousOn_id.zpow₀ k (fun r hr => Or.inl hr.1.ne')).mul
        ((hW.mono Set.Ioc_subset_Ioi_self).norm.pow 2)).aestronglyMeasurable measurableSet_Ioc
    refine (integrableOn_const (C := C0 ^ 2) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrp : 0 < r := hr.1; have hr1 : r < 1 := lt_of_le_of_lt hr.2 ha1
    rw [Real.norm_of_nonneg (by positivity)]
    have hW2 : ‖W r‖ ^ 2 ≤ C0 ^ 2 * r ^ 4 := by
      calc ‖W r‖ ^ 2 ≤ (C0 * r ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h0 r ⟨hrp, hr1⟩) 2
        _ = C0 ^ 2 * r ^ 4 := by ring
    have hrk : r ^ k * r ^ 4 ≤ 1 := by
      have hn : 0 ≤ k + 4 := by omega
      have heq : r ^ k * r ^ (4 : ℕ) = r ^ (k + 4).toNat := by
        rw [← zpow_natCast r 4, ← zpow_add₀ hrp.ne', ← zpow_natCast, Int.toNat_of_nonneg hn]; rfl
      rw [heq]; exact pow_le_one₀ hrp.le hr1.le
    calc r ^ k * ‖W r‖ ^ 2 ≤ r ^ k * (C0 ^ 2 * r ^ 4) := by gcongr
      _ = C0 ^ 2 * (r ^ k * r ^ 4) := by ring
      _ ≤ C0 ^ 2 * 1 := by gcongr
      _ = C0 ^ 2 := mul_one _
  · exact ((continuousOn_id.zpow₀ k (fun r hr => Or.inl (lt_of_lt_of_le ha hr.1).ne')).mul
      ((hW.mono (fun r hr => lt_of_lt_of_le ha hr.1)).norm.pow 2)).integrableOn_compact isCompact_Icc
      |>.mono_set Set.Ioc_subset_Icc_self
  · have hi : ∀ n : ℕ, IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-2 * r)) (Set.Ioi R0) :=
      fun n => (integrableOn_Ioi_pow_mul_exp n (by norm_num : (0 : ℝ) < 2)).mono_set (Set.Ioi_subset_Ioi hR0.le)
    have hdom : IntegrableOn (fun r : ℝ =>
        R0 ^ k * (C1 ^ 2 * (r ^ 2 * Real.exp (-2 * r)) +
                  2 * C1 ^ 2 * |K| * (r ^ 1 * Real.exp (-2 * r)) +
                  C1 ^ 2 * K ^ 2 * (r ^ 0 * Real.exp (-2 * r)))) (Set.Ioi R0) :=
      ((((hi 2).const_mul _).add ((hi 1).const_mul _)).add ((hi 0).const_mul _)).const_mul _
    have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ k * ‖W r‖ ^ 2) (volume.restrict (Set.Ioi R0)) :=
      ((continuousOn_id.zpow₀ k (fun r hr => Or.inl (lt_trans hR0 hr).ne')).mul
        ((hW.mono (Set.Ioi_subset_Ioi hR0.le)).norm.pow 2)).aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrp : 0 < r := lt_trans hR0 hr
    rw [Real.norm_of_nonneg (by positivity)]
    have hrk : r ^ k ≤ R0 ^ k := by
      have hneg : 0 ≤ -k := by omega
      have hpow : R0 ^ (-k).toNat ≤ r ^ (-k).toNat := pow_le_pow_left₀ hR0.le hr.le _
      have heq1 : r ^ k = (r ^ (-k).toNat)⁻¹ := by rw [← zpow_natCast, Int.toNat_of_nonneg hneg, zpow_neg, inv_inv]
      have heq2 : R0 ^ k = (R0 ^ (-k).toNat)⁻¹ := by rw [← zpow_natCast, Int.toNat_of_nonneg hneg, zpow_neg, inv_inv]
      rw [heq1, heq2]; exact inv_anti₀ (pow_pos hR0 _) hpow
    have hW2 : ‖W r‖ ^ 2 ≤ C1 ^ 2 * (r ^ 2 * Real.exp (-2 * r)) +
        2 * C1 ^ 2 * |K| * (r ^ 1 * Real.exp (-2 * r)) +
        C1 ^ 2 * K ^ 2 * (r ^ 0 * Real.exp (-2 * r)) := by
      have hsq : ‖W r‖ ^ 2 ≤ (C1 * (r + K) * Real.exp (-r)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (htail r hr.le) 2
      have hre : Real.exp (-r) ^ 2 = Real.exp (-2 * r) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hK : (r + K) ^ 2 ≤ r ^ 2 + 2 * |K| * r + K ^ 2 := by have := le_abs_self K; nlinarith [hrp]
      have h1 : (C1 * (r + K) * Real.exp (-r)) ^ 2 = C1 ^ 2 * (r + K) ^ 2 * Real.exp (-2 * r) := by
        rw [mul_pow, mul_pow, hre]
      have h2 : C1 ^ 2 * (r + K) ^ 2 * Real.exp (-2 * r) ≤
          C1 ^ 2 * (r ^ 2 + 2 * |K| * r + K ^ 2) * Real.exp (-2 * r) := by gcongr
      linarith [show C1 ^ 2 * (r ^ 2 + 2 * |K| * r + K ^ 2) * Real.exp (-2 * r) =
          C1 ^ 2 * (r ^ 2 * Real.exp (-2 * r)) + 2 * C1 ^ 2 * |K| * (r ^ 1 * Real.exp (-2 * r)) +
          C1 ^ 2 * K ^ 2 * (r ^ 0 * Real.exp (-2 * r)) by ring]
    exact mul_le_mul hrk hW2 (sq_nonneg _) (by positivity)

set_option maxHeartbeats 1200000 in
private lemma radial_l0_gap {F0 F0' : ℝ → ℂ} {R0 : ℝ}
    (hR0 : 0 < R0)
    (hF0 : ContinuousOn F0 (Set.Ici 0))
    (hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F0 (F0' r) r)
    (hF0' : ContinuousOn F0' (Set.Ici 0))
    (hsupp : ∀ r ≥ R0, F0 r = 0) :
    0 ≤ 4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0' r‖ ^ 2) -
          (∫ r in Set.Ioi (0 : ℝ), r * ‖F0 r‖ ^ 2) +
          (1 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0 r‖ ^ 2)) +
        (3 / 8 : ℝ) * ‖4 * (Real.sqrt π : ℂ) * ∫ r in Set.Ioi (0 : ℝ),
          ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r‖ ^ 2 := by
  have hF0'_supp : ∀ r > R0, F0' r = 0 := by
    intro r hr
    have hloc : F0 =ᶠ[𝓝 r] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht => hsupp t (le_of_lt ht)
    exact (hderiv r (lt_trans hR0 hr)).unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hloc)
  have hint_compact : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (h : ℝ → E), ContinuousOn h (Set.Ici 0) → (∀ r > R0, h r = 0) →
      IntegrableOn h (Set.Ioi 0) := by
    intro E _ _ h hc hs
    rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
    refine ⟨(hc.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self, ?_⟩
    exact (integrableOn_zero (μ := volume) (s := Set.Ioi R0)).congr_fun (fun r hr => (hs r hr).symm) measurableSet_Ioi
  let I0 : ℂ := ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r
  let α : ℂ := (4 : ℂ) * I0
  have hc_norm : ‖4 * (Real.sqrt π : ℂ) * I0‖ ^ 2 = π * ‖α‖ ^ 2 := by
    have h1 : 4 * (Real.sqrt π : ℂ) * I0 = (Real.sqrt π : ℂ) * α := by simp [α]; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt Real.pi_pos.le]
  let φ0 : ℝ → ℂ := fun r => F0 r - α * ((Real.exp (-r) : ℝ) : ℂ)
  let φ0' : ℝ → ℂ := fun r => F0' r + α * ((Real.exp (-r) : ℝ) : ℂ)
  have hφ0_cont : ContinuousOn φ0 (Set.Ici 0) :=
    hF0.sub (continuousOn_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn)
  have hφ0'_cont : ContinuousOn φ0' (Set.Ici 0) :=
    hF0'.add (continuousOn_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn)
  have hφ0_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt φ0 (φ0' r) r := by
    intro r hr
    have hexp : HasDerivAt (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) (((-Real.exp (-r) : ℝ) : ℂ)) r := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-r)) r := by simpa using (hasDerivAt_neg r).exp
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r h1).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
    exact (((hderiv r hr).sub (hexp.const_mul α)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
      (by simp [φ0'])
  have hsum_eq : ∀ r, φ0' r + φ0 r = F0' r + F0 r := fun r => by simp [φ0, φ0']
  have hstep1 : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0' r + F0 r‖ ^ 2 =
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0' r‖ ^ 2) -
      2 * (∫ r in Set.Ioi (0 : ℝ), r * ‖F0 r‖ ^ 2) +
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0 r‖ ^ 2) := by
    have h1 := hint_compact (fun r => r ^ 2 * ‖F0' r‖ ^ 2) ((continuousOn_id.pow 2).mul (hF0'.norm.pow 2)) (fun r hr => by simp [hF0'_supp r hr])
    have h2 := hint_compact (fun r => r * ‖F0 r‖ ^ 2) (continuousOn_id.mul (hF0.norm.pow 2)) (fun r hr => by simp [hsupp r (le_of_lt hr)])
    have h3 := hint_compact (fun r => r ^ 2 * ‖F0 r‖ ^ 2) ((continuousOn_id.pow 2).mul (hF0.norm.pow 2)) (fun r hr => by simp [hsupp r (le_of_lt hr)])
    have h0 := hint_compact (fun r => r ^ 2 * ‖F0' r + F0 r‖ ^ 2) ((continuousOn_id.pow 2).mul ((hF0'.add hF0).norm.pow 2))
      (fun r hr => by simp [hsupp r (le_of_lt hr), hF0'_supp r hr])
    have hdiff : ∫ r in Set.Ioi (0 : ℝ),
        (r ^ 2 * ‖F0' r + F0 r‖ ^ 2 - (r ^ 2 * ‖F0' r‖ ^ 2 - 2 * (r * ‖F0 r‖ ^ 2) + r ^ 2 * ‖F0 r‖ ^ 2)) = 0 := by
      have hpt : ∀ r ∈ Set.Ioi (0 : ℝ),
          (r ^ 2 * ‖F0' r + F0 r‖ ^ 2 - (r ^ 2 * ‖F0' r‖ ^ 2 - 2 * (r * ‖F0 r‖ ^ 2) + r ^ 2 * ‖F0 r‖ ^ 2)) =
          2 * r * ‖F0 r‖ ^ 2 + r ^ 2 * (2 * (star (F0 r) * F0' r).re) := by
        intro r _
        have h := norm_add_real_mul_sq (F0' r) (F0 r) 1
        simp only [Complex.ofReal_one, one_mul, one_pow] at h; rw [h]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hpt]
      have hzt : ∀ r > R0, 2 * r * ‖F0 r‖ ^ 2 + r ^ 2 * (2 * (star (F0 r) * F0' r).re) = 0 := by
        intro r hr; simp [hsupp r (le_of_lt hr), hF0'_supp r hr]
      have hcont : ContinuousOn (fun r => 2 * r * ‖F0 r‖ ^ 2 + r ^ 2 * (2 * (star (F0 r) * F0' r).re)) (Set.Ici 0) :=
        ((continuousOn_const.mul continuousOn_id).mul (hF0.norm.pow 2)).add
          ((continuousOn_id.pow 2).mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
            ((Complex.continuous_conj.comp_continuousOn hF0).mul hF0'))))
      have hsplit : ∫ r in Set.Ioi (0 : ℝ), (2 * r * ‖F0 r‖ ^ 2 + r ^ 2 * (2 * (star (F0 r) * F0' r).re)) =
          ∫ r in (0 : ℝ)..R0, (2 * r * ‖F0 r‖ ^ 2 + r ^ 2 * (2 * (star (F0 r) * F0' r).re)) := by
        rw [intervalIntegral.integral_of_le hR0.le, (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm,
            setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
        · rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => hzt r hr)]; simp
        · exact (hcont.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
        · exact (integrableOn_zero (μ := volume) (s := Set.Ioi R0)).congr_fun (fun r hr => (hzt r hr).symm) measurableSet_Ioi
      rw [hsplit]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR0.le
        (f := fun r => r ^ 2 * ‖F0 r‖ ^ 2)
        ((continuousOn_id.pow 2).mul ((hF0.mono Set.Icc_subset_Ici_self).norm.pow 2))
        (fun r hr =>
          (((hasDerivAt_pow 2 r).mul (hasDerivAt_norm_sq (hderiv r hr.1))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp))
        ((hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hR0.le)
      rw [hFTC, hsupp R0 le_rfl]; simp
    rw [integral_sub h0 ((h1.sub' (h2.const_mul 2)).fun_add h3),
        integral_add (h1.sub' (h2.const_mul 2)) h3, integral_sub h1 (h2.const_mul 2), integral_const_mul] at hdiff
    linarith
  have hint_r2_e2 := (integral_Ioi_r2_exp2 0 le_rfl).1
  have hval_r2_e2 : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-2 * r) = 1 / 4 := by
    simpa using (integral_Ioi_r2_exp2 0 le_rfl).2
  have hint_I0 := hint_compact (fun r => ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r)
    ((Complex.continuous_ofReal.comp ((continuous_pow 2).mul (Real.continuous_exp.comp continuous_neg))).continuousOn.mul hF0)
    (fun r hr => by simp [hsupp r (le_of_lt hr)])
  have hφ0_prod_eq : (fun r => ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * φ0 r) =
      (fun r => ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r - α * ((r ^ 2 * Real.exp (-2 * r) : ℝ) : ℂ)) := by
    ext r; simp only [φ0, mul_sub]; congr 1
    have hre : Real.exp (-r) * Real.exp (-r) = Real.exp (-2 * r) := by rw [← Real.exp_add]; congr 1; ring
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]; rw [← hre, Complex.ofReal_mul]; ring
  have hint_r2_e2_C : IntegrableOn (fun r => α * ((r ^ 2 * Real.exp (-2 * r) : ℝ) : ℂ)) (Set.Ioi 0) :=
    (Complex.ofRealCLM.integrable_comp hint_r2_e2).const_mul α
  have hint_r2_e_φ0 : IntegrableOn (fun r => ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * φ0 r) (Set.Ioi 0) := by
    rw [hφ0_prod_eq]; exact hint_I0.sub' hint_r2_e2_C
  have horth : ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * φ0 r = 0 := by
    rw [hφ0_prod_eq, integral_sub hint_I0 hint_r2_e2_C,
        integral_const_mul, integral_complex_ofReal, hval_r2_e2]
    simp [α, I0]; ring
  have hi_w : IntegrableOn (fun r => r ^ 2 * ‖φ0 r‖ ^ 2) (Set.Ioi 0) := by
    have hF0_int := hint_compact (fun r => r ^ 2 * ‖F0 r‖ ^ 2) ((continuousOn_id.pow 2).mul (hF0.norm.pow 2))
      (fun r hr => by simp [hsupp r (le_of_lt hr)])
    refine ((hF0_int.const_mul 2).add (hint_r2_e2.const_mul (2 * ‖α‖ ^ 2))).mono'
      (((continuousOn_id.pow 2).mul (hφ0_cont.norm.pow 2)).mono Set.Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : ‖φ0 r‖ ≤ ‖F0 r‖ + ‖α‖ * Real.exp (-r) :=
      (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
    have hre : Real.exp (-r) ^ 2 = Real.exp (-2 * r) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h1 : ‖φ0 r‖ ^ 2 ≤ 2 * ‖F0 r‖ ^ 2 + 2 * ‖α‖ ^ 2 * Real.exp (-2 * r) := by
      have hsq : ‖φ0 r‖ ^ 2 ≤ (‖F0 r‖ + ‖α‖ * Real.exp (-r)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖F0 r‖ + ‖α‖ * Real.exp (-r)) ^ 2 ≤ 2 * ‖F0 r‖ ^ 2 + 2 * (‖α‖ * Real.exp (-r)) ^ 2 := by
        nlinarith [sq_nonneg (‖F0 r‖ - ‖α‖ * Real.exp (-r))]
      rw [mul_pow, hre] at h2; linarith
    simp only [Pi.add_apply]; nlinarith [sq_nonneg r]
  have hpyth : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2 =
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0 r‖ ^ 2) - (1 / 4 : ℝ) * ‖α‖ ^ 2 := by
    have hF0_int := hint_compact (fun r => r ^ 2 * ‖F0 r‖ ^ 2) ((continuousOn_id.pow 2).mul (hF0.norm.pow 2))
      (fun r hr => by simp [hsupp r (le_of_lt hr)])
    have hcross_int : IntegrableOn (fun r => 2 * (star α * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r)).re) (Set.Ioi 0) :=
      (Complex.reCLM.integrable_comp (hint_I0.const_mul (star α))).const_mul 2
    have hpt : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2 =
        (r ^ 2 * ‖F0 r‖ ^ 2 - 2 * (star α * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r)).re) +
        ‖α‖ ^ 2 * (r ^ 2 * Real.exp (-2 * r)) := by
      intro r _
      have hre : Real.exp (-r) ^ 2 = Real.exp (-2 * r) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have h1 := norm_add_real_mul_sq (F0 r) (-α) (Real.exp (-r))
      have heq1 : F0 r + ((Real.exp (-r) : ℝ) : ℂ) * (-α) = φ0 r := by simp [φ0]; ring
      rw [heq1, norm_neg, star_neg, neg_mul, Complex.neg_re, hre] at h1
      have h3 : r ^ 2 * (Real.exp (-r) * (star α * F0 r).re) =
          (star α * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r)).re := by
        have : star α * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r) =
            ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (star α * F0 r) := by push_cast; ring
        rw [this, Complex.re_ofReal_mul]; ring
      nlinarith
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have h_add := integral_add (hF0_int.sub' hcross_int) (hint_r2_e2.const_mul (‖α‖ ^ 2))
    have h_sub := integral_sub hF0_int hcross_int
    change ∫ x in Set.Ioi (0 : ℝ), ((x ^ 2 * ‖F0 x‖ ^ 2 - 2 * (star α * (((x ^ 2 * Real.exp (-x) : ℝ) : ℂ) * F0 x)).re) +
        ‖α‖ ^ 2 * (x ^ 2 * Real.exp (-2 * x))) = _
    rw [h_add, h_sub, integral_const_mul, integral_const_mul, hval_r2_e2]
    have hre_int : ∫ r in Set.Ioi (0 : ℝ), (star α * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r)).re =
        (star α * I0).re := by
      have := Complex.reCLM.integral_comp_comm (hint_I0.const_mul (star α))
      rw [integral_const_mul] at this; exact this
    rw [hre_int]
    have hα : (star α * I0).re = (1 / 4 : ℝ) * ‖α‖ ^ 2 := by
      have : star α * I0 = ((1 / 4 : ℝ) : ℂ) * (star α * α) := by simp [α]; ring
      rw [this, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hα]; ring
  let h : ℝ → ℂ := fun t => ((t ^ 2 * Real.exp (-t) : ℝ) : ℂ) * φ0 t
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    (Complex.continuous_ofReal.comp ((continuous_pow 2).mul (Real.continuous_exp.comp continuous_neg))).continuousOn.mul hφ0_cont
  let J : ℝ → ℂ := fun r => ∫ t in (0 : ℝ)..r, h t
  let W : ℝ → ℂ := fun r => ((Real.exp r / r : ℝ) : ℂ) * J r
  let W' : ℝ → ℂ := fun r => (((1 - 1 / r : ℝ)) : ℂ) * W r + (r : ℂ) * φ0 r
  have hW_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt W (W' r) r := by
    intro r hr
    have hrp : 0 < r := hr; have hrne : r ≠ 0 := hrp.ne'
    have hJ : HasDerivAt J (h r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hh_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hrp.le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hh_cont.mono Set.Ioi_subset_Ici_self) r hr)
        (hh_cont.continuousAt (Ici_mem_nhds hr))
    have hcoeff : HasDerivAt (fun t : ℝ => ((Real.exp t / t : ℝ) : ℂ))
        ((((Real.exp r * (r - 1) / r ^ 2 : ℝ)) : ℂ)) r := by
      have hd : HasDerivAt (fun t : ℝ => Real.exp t / t) (Real.exp r * (r - 1) / r ^ 2) r :=
        (((Real.hasDerivAt_exp r).div (hasDerivAt_id r) hrne).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp only [id_eq]; field_simp)
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
    refine ((hcoeff.mul hJ).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    have h1 : (Real.exp r : ℂ) * (Real.exp (-r) : ℂ) = 1 := by
      exact_mod_cast (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] : Real.exp r * Real.exp (-r) = 1)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrne
    dsimp only [W, W', h]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    field_simp
    linear_combination (r : ℂ) ^ 3 * φ0 r * h1
  have hW_cont : ContinuousOn W (Set.Ioi 0) := fun r hr => (hW_deriv r hr).continuousAt.continuousWithinAt
  have hW'_cont : ContinuousOn W' (Set.Ioi 0) :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun r hr => ne_of_gt hr))).mul hW_cont).add
      (Complex.continuous_ofReal.continuousOn.mul (hφ0_cont.mono Set.Ioi_subset_Ici_self))
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ0_cont.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0))
  set M₀ := max Mφ 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hW_zero : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖W r‖ ≤ (Real.exp 1 * M₀ / 3) * r ^ 2 := by
    intro r hr
    have hrp : 0 < r := hr.1
    have hJle : ‖J r‖ ≤ M₀ * (r ^ 3 / 3) := by
      calc ‖J r‖ ≤ ∫ t in (0 : ℝ)..r, ‖h t‖ := intervalIntegral.norm_integral_le_integral_norm hrp.le
        _ ≤ ∫ t in (0 : ℝ)..r, M₀ * t ^ 2 := by
            refine intervalIntegral.integral_mono_on hrp.le
              (((hh_cont.mono Set.Icc_subset_Ici_self).norm).intervalIntegrable_of_Icc hrp.le)
              ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 r) fun t ht => ?_
            simp only [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ 2 * Real.exp (-t))]
            have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
            have hφ1 : ‖φ0 t‖ ≤ M₀ := (hMφ t ⟨ht.1, ht.2.trans hr.2.le⟩).trans (le_max_left _ _)
            calc t ^ 2 * Real.exp (-t) * ‖φ0 t‖ ≤ t ^ 2 * 1 * M₀ := by gcongr
              _ = M₀ * t ^ 2 := by ring
        _ = M₀ * (r ^ 3 / 3) := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
    simp only [W, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp r / r)]
    have heR : Real.exp r ≤ Real.exp 1 := Real.exp_le_exp.mpr hr.2.le
    calc (Real.exp r / r) * ‖J r‖ ≤ (Real.exp 1 / r) * (M₀ * (r ^ 3 / 3)) := by gcongr
      _ = (Real.exp 1 * M₀ / 3) * r ^ 2 := by field_simp
  have hW_tail_bound : ∀ r ≥ R0, ‖W r‖ ≤ ‖α‖ * (r + (1 / (2 * R0) + 1)) * Real.exp (-r) := by
    intro r hr
    have hrp : 0 < r := lt_of_lt_of_le hR0 hr
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), h t = J r + ∫ t in Set.Ioi r, h t := by
      rw [(Set.Ioc_union_Ioi_eq_Ioi hrp.le).symm,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_r2_e_φ0.mono_set Set.Ioc_subset_Ioi_self)
          (hint_r2_e_φ0.mono_set (Set.Ioi_subset_Ioi hrp.le)),
          ← intervalIntegral.integral_of_le hrp.le]
    have hJr : J r = -(∫ t in Set.Ioi r, h t) := by
      have : ∫ t in Set.Ioi (0 : ℝ), h t = 0 := horth
      rw [this] at hsplit; exact eq_neg_of_add_eq_zero_left hsplit.symm
    have htail_eq : ∀ t ∈ Set.Ioi r, h t = -α * ((t ^ 2 * Real.exp (-2 * t) : ℝ) : ℂ) := by
      intro t ht
      simp only [h, φ0, hsupp t (hr.trans (le_of_lt ht)), zero_sub, mul_neg]
      have hre : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by rw [← Real.exp_add]; congr 1; ring
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]; rw [← hre, Complex.ofReal_mul]; ring
    have hW_eq : W r = α * ((((2 * r ^ 2 + 2 * r + 1) / (4 * r)) * Real.exp (-r) : ℝ) : ℂ) := by
      dsimp only [W]
      rw [hJr, setIntegral_congr_fun measurableSet_Ioi htail_eq, integral_const_mul,
          integral_complex_ofReal, (integral_Ioi_r2_exp2 r hrp.le).2, neg_mul, neg_neg]
      have h1 : (Real.exp r : ℂ) * (Real.exp (-2 * r) : ℂ) = (Real.exp (-r) : ℂ) := by
        exact_mod_cast (by rw [← Real.exp_add]; congr 1; ring : Real.exp r * Real.exp (-2 * r) = Real.exp (-r))
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrp.ne'
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
      rw [show ((Real.exp r : ℂ) / (r : ℂ)) * (α * ((2 * (r : ℂ) ^ 2 + 2 * (r : ℂ) + 1) / 4 * (Real.exp (-2 * r) : ℂ))) =
          α * ((2 * (r : ℂ) ^ 2 + 2 * (r : ℂ) + 1) / (4 * (r : ℂ)) * ((Real.exp r : ℂ) * (Real.exp (-2 * r) : ℂ))) by
        field_simp, h1]
    rw [hW_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * r ^ 2 + 2 * r + 1) / (4 * r) * Real.exp (-r))]
    have h1 : (2 * r ^ 2 + 2 * r + 1) / (4 * r) ≤ r + (1 / (2 * R0) + 1) := by
      have : (2 * r ^ 2 + 2 * r + 1) / (4 * r) = r / 2 + 1 / 2 + 1 / (4 * r) := by field_simp; ring
      rw [this]
      have h2 : 1 / (4 * r) ≤ 1 / (2 * R0) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have h2 : ‖α‖ * ((2 * r ^ 2 + 2 * r + 1) / (4 * r) * Real.exp (-r)) ≤
        ‖α‖ * ((r + (1 / (2 * R0) + 1)) * Real.exp (-r)) := by gcongr
    linarith
  have hi_W : IntegrableOn (fun r => ‖W r‖ ^ 2) (Set.Ioi 0) := by
    simpa using integrableOn_Ioi_of_poly_exp hR0 hW_cont hW_zero hW_tail_bound 0 (by norm_num) (by norm_num)
  have hi_Wr : IntegrableOn (fun r => ‖W r‖ ^ 2 / r) (Set.Ioi 0) :=
    (integrableOn_Ioi_of_poly_exp hR0 hW_cont hW_zero hW_tail_bound (-1) (by norm_num) (by norm_num)).congr_fun
      (fun r _ => by dsimp only; rw [zpow_neg_one, div_eq_inv_mul]) measurableSet_Ioi
  have hi_Wr2 : IntegrableOn (fun r => ‖W r‖ ^ 2 / r ^ 2) (Set.Ioi 0) :=
    (integrableOn_Ioi_of_poly_exp hR0 hW_cont hW_zero hW_tail_bound (-2) (by norm_num) (by norm_num)).congr_fun
      (fun r _ => by dsimp only; rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, div_eq_inv_mul]) measurableSet_Ioi
  have hi_W' : IntegrableOn (fun r => ‖W' r‖ ^ 2) (Set.Ioi 0) := by
    refine (((hi_W.const_mul 4).add (hi_Wr2.const_mul 4)).add (hi_w.const_mul 2)).mono'
      ((hW'_cont.norm.pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrp : 0 < r := hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖W' r‖ ≤ |1 - 1 / r| * ‖W r‖ + r * ‖φ0 r‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_mul (((1 - 1 / r : ℝ) : ℂ)) (W r), norm_mul (r : ℂ) (φ0 r),
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hrp.le])
    have h1 : ‖W' r‖ ^ 2 ≤ 2 * (1 - 1 / r) ^ 2 * ‖W r‖ ^ 2 + 2 * (r ^ 2 * ‖φ0 r‖ ^ 2) := by
      have hsq : (|1 - 1 / r| * ‖W r‖ + r * ‖φ0 r‖) ^ 2 ≤ 2 * (|1 - 1 / r| * ‖W r‖) ^ 2 + 2 * (r * ‖φ0 r‖) ^ 2 := by
        nlinarith [sq_nonneg (|1 - 1 / r| * ‖W r‖ - r * ‖φ0 r‖)]
      calc ‖W' r‖ ^ 2 ≤ (|1 - 1 / r| * ‖W r‖ + r * ‖φ0 r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * (|1 - 1 / r| * ‖W r‖) ^ 2 + 2 * (r * ‖φ0 r‖) ^ 2 := hsq
        _ = 2 * (1 - 1 / r) ^ 2 * ‖W r‖ ^ 2 + 2 * (r ^ 2 * ‖φ0 r‖ ^ 2) := by rw [mul_pow, sq_abs]; ring
    have h2 : (1 - 1 / r) ^ 2 ≤ 2 + 2 / r ^ 2 := by
      have hsq : 2 / r ^ 2 = 2 * (1 / r) ^ 2 := by ring
      rw [hsq]; nlinarith [sq_nonneg (1 + 1 / r)]
    have h3 : 2 * (1 - 1 / r) ^ 2 * ‖W r‖ ^ 2 ≤ 4 * ‖W r‖ ^ 2 + 4 * (‖W r‖ ^ 2 / r ^ 2) := by
      have : 2 * (1 - 1 / r) ^ 2 * ‖W r‖ ^ 2 ≤ 2 * (2 + 2 / r ^ 2) * ‖W r‖ ^ 2 := by gcongr
      linarith [show 2 * (2 + 2 / r ^ 2) * ‖W r‖ ^ 2 = 4 * ‖W r‖ ^ 2 + 4 * (‖W r‖ ^ 2 / r ^ 2) by ring]
    simp only [Pi.add_apply]; linarith
  have hW_sq_inf : Tendsto (fun r : ℝ => ‖W r‖ ^ 2) atTop (𝓝 0) := by
    set K := 1 / (2 * R0) + 1
    have he : ∀ n : ℕ, Tendsto (fun t : ℝ => t ^ n * Real.exp (-2 * t)) atTop (𝓝 0) := by
      intro n
      have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have h2 : Tendsto (fun t : ℝ => (1 / (2 : ℝ) ^ n) * ((2 * t) ^ n * Real.exp (-(2 * t)))) atTop (𝓝 0) := by
        simpa using h.const_mul (1 / (2 : ℝ) ^ n)
      refine h2.congr fun t => ?_
      rw [mul_pow, show -(2 * t) = -2 * t by ring]; field_simp
    have hsum : Tendsto (fun t : ℝ =>
        ‖α‖ ^ 2 * (t ^ 2 * Real.exp (-2 * t)) +
        2 * ‖α‖ ^ 2 * K * (t ^ 1 * Real.exp (-2 * t)) +
        ‖α‖ ^ 2 * K ^ 2 * (t ^ 0 * Real.exp (-2 * t))) atTop (𝓝 0) := by
      simpa using (((he 2).const_mul _).add ((he 1).const_mul _)).add ((he 0).const_mul _)
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [Filter.eventually_ge_atTop R0] with r hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hre : Real.exp (-r) ^ 2 = Real.exp (-2 * r) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq : ‖W r‖ ^ 2 ≤ (‖α‖ * (r + K) * Real.exp (-r)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hW_tail_bound r hr) 2
    have hexp : (‖α‖ * (r + K) * Real.exp (-r)) ^ 2 =
        ‖α‖ ^ 2 * (r ^ 2 * Real.exp (-2 * r)) +
        2 * ‖α‖ ^ 2 * K * (r ^ 1 * Real.exp (-2 * r)) +
        ‖α‖ ^ 2 * K ^ 2 * (r ^ 0 * Real.exp (-2 * r)) := by rw [mul_pow, mul_pow, hre]; ring
    linarith
  have hinf_l1 : Tendsto (fun r : ℝ => (1 / 2 - 2 / r) * ‖W r‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (1 / 2 : ℝ) - 2 / r) atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    simpa using h1.mul hW_sq_inf
  have hb1_inf : Tendsto (fun r : ℝ => (1 - 1 / r) * ‖W r‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (1 : ℝ) - 1 / r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    simpa using h1.mul hW_sq_inf
  have hb1_0 : Tendsto (fun r : ℝ => (1 - 1 / r) * ‖W r‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r : ℝ => 2 * (Real.exp 1 * M₀ / 3) ^ 2 * r ^ 3) ?_ (by
      have hc : Continuous (fun r : ℝ => 2 * (Real.exp 1 * M₀ / 3) ^ 2 * r ^ 3) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖W r‖))]
    have hcoeff : |1 - 1 / r| ≤ 2 / r := by
      rw [abs_le]
      have h1 : 1 < 1 / r := by rw [lt_div_iff₀ hr.1]; linarith [hr.2]
      have h2 : 2 / r = 2 * (1 / r) := by ring
      constructor <;> linarith
    have hW2 : ‖W r‖ ^ 2 ≤ (Real.exp 1 * M₀ / 3) ^ 2 * r ^ 4 := by
      calc ‖W r‖ ^ 2 ≤ ((Real.exp 1 * M₀ / 3) * r ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hW_zero r hr) 2
        _ = (Real.exp 1 * M₀ / 3) ^ 2 * r ^ 4 := by ring
    have hrp := hr.1; have hrne := hrp.ne'; have h2r : 0 ≤ 2 / r := by positivity
    calc |1 - 1 / r| * ‖W r‖ ^ 2 ≤ (2 / r) * ((Real.exp 1 * M₀ / 3) ^ 2 * r ^ 4) := by gcongr
      _ = 2 * (Real.exp 1 * M₀ / 3) ^ 2 * r ^ 3 := by field_simp
  have hb2_0 : Tendsto (fun r : ℝ => r * (star (φ0 r) * W r).re) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r : ℝ => M₀ * (Real.exp 1 * M₀ / 3) * r ^ 3) ?_ (by
      have hc : Continuous (fun r : ℝ => M₀ * (Real.exp 1 * M₀ / 3) * r ^ 3) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
    have hre : |(star (φ0 r) * W r).re| ≤ ‖φ0 r‖ * ‖W r‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have hφ1 : ‖φ0 r‖ ≤ M₀ := (hMφ r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left _ _)
    have hr0 : 0 ≤ r := hr.1.le; have hW0 := hW_zero r hr
    calc r * |(star (φ0 r) * W r).re| ≤ r * (‖φ0 r‖ * ‖W r‖) := by gcongr
      _ ≤ r * (M₀ * ((Real.exp 1 * M₀ / 3) * r ^ 2)) := by gcongr
      _ = M₀ * (Real.exp 1 * M₀ / 3) * r ^ 3 := by ring
  have hb2_inf : Tendsto (fun r : ℝ => r * (star (φ0 r) * W r).re) atTop (𝓝 0) := by
    set K := 1 / (2 * R0) + 1
    have he : ∀ n : ℕ, Tendsto (fun t : ℝ => t ^ n * Real.exp (-2 * t)) atTop (𝓝 0) := by
      intro n
      have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have h2 : Tendsto (fun t : ℝ => (1 / (2 : ℝ) ^ n) * ((2 * t) ^ n * Real.exp (-(2 * t)))) atTop (𝓝 0) := by
        simpa using h.const_mul (1 / (2 : ℝ) ^ n)
      refine h2.congr fun t => ?_
      rw [mul_pow, show -(2 * t) = -2 * t by ring]; field_simp
    have hsum : Tendsto (fun t : ℝ =>
        ‖α‖ ^ 2 * (t ^ 2 * Real.exp (-2 * t)) +
        ‖α‖ ^ 2 * K * (t ^ 1 * Real.exp (-2 * t))) atTop (𝓝 0) := by
      simpa using ((he 2).const_mul _).add ((he 1).const_mul _)
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [Filter.eventually_ge_atTop R0] with r hr
    have hrp : 0 < r := lt_of_lt_of_le hR0 hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hrp]
    have hre : |(star (φ0 r) * W r).re| ≤ ‖φ0 r‖ * ‖W r‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have hφ_eq : ‖φ0 r‖ = ‖α‖ * Real.exp (-r) := by
      rw [show φ0 r = -α * ((Real.exp (-r) : ℝ) : ℂ) by simp [φ0, hsupp r hr]]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hre2 : Real.exp (-r) * Real.exp (-r) = Real.exp (-2 * r) := by rw [← Real.exp_add]; congr 1; ring
    have hWtb := hW_tail_bound r hr
    calc r * |(star (φ0 r) * W r).re| ≤ r * (‖φ0 r‖ * ‖W r‖) := by gcongr
      _ ≤ r * ((‖α‖ * Real.exp (-r)) * (‖α‖ * (r + K) * Real.exp (-r))) := by rw [hφ_eq]; gcongr
      _ = ‖α‖ ^ 2 * (r ^ 2 * Real.exp (-2 * r)) + ‖α‖ ^ 2 * K * (r ^ 1 * Real.exp (-2 * r)) := by
          rw [show r * (‖α‖ * Real.exp (-r) * (‖α‖ * (r + K) * Real.exp (-r))) =
              ‖α‖ ^ 2 * (r * (r + K)) * (Real.exp (-r) * Real.exp (-r)) by ring, hre2]; ring
  have hl1 := radial_l1_ineq hW_cont hW_deriv hW'_cont (by positivity) hW_zero hinf_l1 hi_W' hi_Wr2 hi_Wr hi_W
  have hi_Aw : IntegrableOn (fun r => r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) (Set.Ioi 0) := by
    have heq : (fun r => r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) = (fun r => r ^ 2 * ‖F0' r + F0 r‖ ^ 2) := by ext r; rw [hsum_eq]
    rw [heq]
    exact hint_compact (fun r => r ^ 2 * ‖F0' r + F0 r‖ ^ 2) ((continuousOn_id.pow 2).mul ((hF0'.add hF0).norm.pow 2))
      (fun r hr => by simp [hsupp r (le_of_lt hr), hF0'_supp r hr])
  have hduality := radial_susy_duality (hφ0_cont.mono Set.Ioi_subset_Ici_self) hφ0_deriv
    (hφ0'_cont.mono Set.Ioi_subset_Ici_self) hW_cont hW_deriv hW'_cont (fun r _ => rfl)
    hl1 hb1_0 hb1_inf hb2_0 hb2_inf hi_w hi_Aw hi_W hi_Wr hi_Wr2 hi_W'
  have hAw_eq : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2 =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0' r + F0 r‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ => by rw [hsum_eq]
  rw [hAw_eq, hstep1, hpyth] at hduality
  rw [hc_norm]
  nlinarith [Real.pi_pos, hduality]

/-! ### Section 2: Spherical coordinates in ℝ³ -/

private noncomputable def sphVec (r θ φ : ℝ) : E3 :=
  WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

private noncomputable def sph (p : E3) : E3 := sphVec (p 0) (p 1) (p 2)

private def sphDom : Set E3 :=
  {p | 0 < p 0 ∧ 0 < p 1 ∧ p 1 < π ∧ 0 < p 2 ∧ p 2 < 2 * π}

private lemma measurableSet_sphDom : MeasurableSet sphDom := by
  have h0 : Measurable fun p : E3 => p 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
  have h1 : Measurable fun p : E3 => p 1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
  have h2 : Measurable fun p : E3 => p 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
  exact (measurableSet_lt measurable_const h0).inter
    ((measurableSet_lt measurable_const h1).inter
      ((measurableSet_lt h1 measurable_const).inter
        ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_const))))

private lemma norm_sphVec (r θ φ : ℝ) (hr : 0 ≤ r) : ‖sphVec r θ φ‖ = r := by
  have hsq : ‖sphVec r θ φ‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sphVec, Fin.sum_univ_three]
    linear_combination (r * Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + r ^ 2 * Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (sphVec r θ φ), hsq, sq_nonneg (‖sphVec r θ φ‖ - r)]

private lemma injOn_sph : Set.InjOn sph sphDom := by
  intro p hp q hq heq
  have hr : p 0 = q 0 := by
    have h1 := congrArg (fun x => ‖x‖) heq
    dsimp only [sph] at h1
    rwa [norm_sphVec _ _ _ hp.1.le, norm_sphVec _ _ _ hq.1.le] at h1
  have hc2 : p 0 * Real.cos (p 1) = q 0 * Real.cos (q 1) := by
    simpa [sph, sphVec] using congrArg (fun x : E3 => x 2) heq
  have hθ : p 1 = q 1 := by
    rw [hr] at hc2
    exact Real.injOn_cos ⟨hp.2.1.le, hp.2.2.1.le⟩ ⟨hq.2.1.le, hq.2.2.1.le⟩ (mul_left_cancel₀ hq.1.ne' hc2)
  have hc0 : p 0 * Real.sin (p 1) * Real.cos (p 2) = q 0 * Real.sin (q 1) * Real.cos (q 2) := by
    simpa [sph, sphVec] using congrArg (fun x : E3 => x 0) heq
  have hc1 : p 0 * Real.sin (p 1) * Real.sin (p 2) = q 0 * Real.sin (q 1) * Real.sin (q 2) := by
    simpa [sph, sphVec] using congrArg (fun x : E3 => x 1) heq
  have hrsin : q 0 * Real.sin (q 1) ≠ 0 :=
    mul_ne_zero hq.1.ne' (Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2.1).ne'
  rw [hr, hθ] at hc0 hc1
  have hcosφ : Real.cos (p 2) = Real.cos (q 2) := mul_left_cancel₀ hrsin hc0
  have hsinφ : Real.sin (p 2) = Real.sin (q 2) := mul_left_cancel₀ hrsin hc1
  have hφ : p 2 = q 2 := by
    have hdiff_cos : Real.cos (p 2 - q 2) = 1 := by
      rw [Real.cos_sub, hcosφ, hsinφ]; linarith [Real.sin_sq_add_cos_sq (q 2)]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hdiff_cos
    have hlt1 : -(2 * π) < p 2 - q 2 := by linarith [hp.2.2.2.1, hq.2.2.2.2]
    have hlt2 : p 2 - q 2 < 2 * π := by linarith [hp.2.2.2.2, hq.2.2.2.1]
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos, hk]
      · have hkge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith [Real.pi_pos, hk]
    subst hk0; simp at hk; linarith
  ext i; fin_cases i
  · exact hr
  · exact hθ
  · exact hφ

private lemma compl_image_sph_subset : (sph '' sphDom)ᶜ ⊆ {x : E3 | x 1 = 0} := by
  intro x hx
  by_contra hne
  apply hx
  set r := ‖x‖
  have hsq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hr_pos : 0 < r := by
    have hpos : 0 < r ^ 2 := by nlinarith [sq_pos_of_ne_zero hne, sq_nonneg (x 0), sq_nonneg (x 2)]
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at hpos; norm_num at hpos)
  have hx2_lt : |x 2 / r| < 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
    have hlt : x 2 ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_ne_zero hne, sq_nonneg (x 0)]
    have := sq_lt_sq.mp hlt; rwa [abs_of_pos hr_pos] at this
  set θ := Real.arccos (x 2 / r)
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr (abs_lt.mp hx2_lt).2
  have hθ_lt : θ < π := Real.arccos_lt_pi.mpr (abs_lt.mp hx2_lt).1
  have hcosθ : Real.cos θ = x 2 / r := Real.cos_arccos (abs_lt.mp hx2_lt).1.le (abs_lt.mp hx2_lt).2.le
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  set ρ := r * Real.sin θ
  have hsinθ_sq : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    have : Real.sin θ ^ 2 = 1 - (x 2 / r) ^ 2 := by rw [← hcosθ]; linarith [Real.sin_sq_add_cos_sq θ]
    have hrne := hr_pos.ne'
    calc ρ ^ 2 = r ^ 2 * Real.sin θ ^ 2 := by ring
      _ = r ^ 2 * (1 - (x 2 / r) ^ 2) := by rw [this]
      _ = r ^ 2 - x 2 ^ 2 := by field_simp
      _ = x 0 ^ 2 + x 1 ^ 2 := by linarith
  have hρ_pos : 0 < ρ := mul_pos hr_pos hsinθ_pos
  have hu_lt : |x 0 / ρ| < 1 := by
    rw [abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos]
    have hlt : x 0 ^ 2 < ρ ^ 2 := by nlinarith [sq_pos_of_ne_zero hne]
    have := sq_lt_sq.mp hlt; rwa [abs_of_pos hρ_pos] at this
  set α := Real.arccos (x 0 / ρ)
  have hα_pos : 0 < α := Real.arccos_pos.mpr (abs_lt.mp hu_lt).2
  have hα_lt : α < π := Real.arccos_lt_pi.mpr (abs_lt.mp hu_lt).1
  have hcosα : Real.cos α = x 0 / ρ := Real.cos_arccos (abs_lt.mp hu_lt).1.le (abs_lt.mp hu_lt).2.le
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hsinα_sq : (ρ * Real.sin α) ^ 2 = x 1 ^ 2 := by
    have : Real.sin α ^ 2 = 1 - (x 0 / ρ) ^ 2 := by rw [← hcosα]; linarith [Real.sin_sq_add_cos_sq α]
    have hρne := hρ_pos.ne'
    calc (ρ * Real.sin α) ^ 2 = ρ ^ 2 * Real.sin α ^ 2 := by ring
      _ = ρ ^ 2 * (1 - (x 0 / ρ) ^ 2) := by rw [this]
      _ = ρ ^ 2 - x 0 ^ 2 := by field_simp
      _ = x 1 ^ 2 := by linarith
  rcases lt_or_gt_of_ne hne with hx1_neg | hx1_pos
  · refine ⟨WithLp.toLp 2 ![r, θ, 2 * π - α], ?_, ?_⟩
    · simp only [sphDom, Set.mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact ⟨hr_pos, hθ_pos, hθ_lt, by linarith, by linarith⟩
    · have hsinα_eq : ρ * Real.sin α = -x 1 := by
        have hnn1 : 0 ≤ ρ * Real.sin α := by positivity
        nlinarith [hsinα_sq, sq_nonneg (ρ * Real.sin α - (-x 1))]
      ext i; fin_cases i
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Real.cos_two_pi_sub, hcosα]
        change ρ * (x 0 / ρ) = x 0; exact mul_div_cancel₀ _ hρ_pos.ne'
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Real.sin_two_pi_sub]
        change ρ * (-Real.sin α) = x 1; linarith
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hcosθ]
        exact mul_div_cancel₀ _ hr_pos.ne'
  · refine ⟨WithLp.toLp 2 ![r, θ, α], ?_, ?_⟩
    · simp only [sphDom, Set.mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact ⟨hr_pos, hθ_pos, hθ_lt, hα_pos, by linarith⟩
    · have hsinα_eq : ρ * Real.sin α = x 1 := by
        have hnn1 : 0 ≤ ρ * Real.sin α := by positivity
        nlinarith [hsinα_sq, sq_nonneg (ρ * Real.sin α - x 1)]
      ext i; fin_cases i
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hcosα]
        change ρ * (x 0 / ρ) = x 0; exact mul_div_cancel₀ _ hρ_pos.ne'
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
        exact hsinα_eq
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hcosθ]
        exact mul_div_cancel₀ _ hr_pos.ne'

private lemma volume_compl_image_sph : volume (sph '' sphDom)ᶜ = 0 := by
  refine measure_mono_null compl_image_sph_subset ?_
  let K : Submodule ℝ E3 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 3)).toLinearMap
  have hne : K ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ K := by rw [htop]; trivial
    simp [K] at hmem
  exact Measure.addHaar_submodule volume K hne

private noncomputable def sphDeriv (p : E3) : E3 →L[ℝ] E3 :=
  let r := p 0; let θ := p 1; let φ := p 2
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sin θ * Real.cos φ, r * Real.cos θ * Real.cos φ, -(r * Real.sin θ * Real.sin φ);
       Real.sin θ * Real.sin φ, r * Real.cos θ * Real.sin φ,   r * Real.sin θ * Real.cos φ;
       Real.cos θ,              -(r * Real.sin θ),             0]
  (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
                (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis M).toContinuousLinearMap

private lemma hasFDerivAt_sph (p : E3) : HasFDerivAt sph (sphDeriv p) p := by
  let L0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let L1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let L2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have h0 : HasFDerivAt (fun q : E3 => q 0) L0 p := L0.hasFDerivAt
  have h1 : HasFDerivAt (fun q : E3 => q 1) L1 p := L1.hasFDerivAt
  have h2 : HasFDerivAt (fun q : E3 => q 2) L2 p := L2.hasFDerivAt
  have hs1 := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p h1
  have hc1 := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p h1
  have hs2 := (Real.hasDerivAt_sin (p 2)).comp_hasFDerivAt p h2
  have hc2 := (Real.hasDerivAt_cos (p 2)).comp_hasFDerivAt p h2
  let D0 : E3 →L[ℝ] ℝ := (p 0 * Real.sin (p 1)) • (-(Real.sin (p 2)) • L2) +
    Real.cos (p 2) • (p 0 • (Real.cos (p 1) • L1) + Real.sin (p 1) • L0)
  let D1 : E3 →L[ℝ] ℝ := (p 0 * Real.sin (p 1)) • (Real.cos (p 2) • L2) +
    Real.sin (p 2) • (p 0 • (Real.cos (p 1) • L1) + Real.sin (p 1) • L0)
  let D2 : E3 →L[ℝ] ℝ := p 0 • (-(Real.sin (p 1)) • L1) + Real.cos (p 1) • L0
  have hf0 : HasFDerivAt (fun q : E3 => (sph q) 0) D0 p := (h0.mul hs1).mul hc2
  have hf1 : HasFDerivAt (fun q : E3 => (sph q) 1) D1 p := (h0.mul hs1).mul hs2
  have hf2 : HasFDerivAt (fun q : E3 => (sph q) 2) D2 p := h0.mul hc1
  have hpi : HasFDerivAt (fun q : E3 => fun i : Fin 3 => (sph q) i)
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        match i with | 0 => D0 | 1 => D1 | 2 => D2) p := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
  let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hcomp := e.toContinuousLinearMap.hasFDerivAt.comp p hpi
  have hfun : (⇑e.toContinuousLinearMap ∘ fun q : E3 => fun i : Fin 3 => (sph q) i) = sph := by
    ext q i; rfl
  have hder : e.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 => match i with | 0 => D0 | 1 => D1 | 2 => D2) =
      sphDeriv p := by
    ext v i; fin_cases i <;>
    · simp [sphDeriv, e, D0, D1, D2, L0, L1, L2, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      try ring
  rw [hfun, hder] at hcomp
  exact hcomp

private lemma det_sphDeriv (p : E3) : (sphDeriv p).det = p 0 ^ 2 * Real.sin (p 1) := by
  dsimp only [sphDeriv]
  rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  have h1 := Real.sin_sq_add_cos_sq (p 1)
  have h2 := Real.sin_sq_add_cos_sq (p 2)
  linear_combination
    p 0 ^ 2 * Real.sin (p 1) * Real.sin (p 1) ^ 2 * h2 +
    p 0 ^ 2 * Real.sin (p 1) * Real.cos (p 1) ^ 2 * h2 +
    p 0 ^ 2 * Real.sin (p 1) * h1

private noncomputable def e3ToTriple : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))))

private lemma volume_preserving_e3ToTriple : MeasurePreserving e3ToTriple volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

private lemma e3ToTriple_symm_apply (r θ φ : ℝ) :
    e3ToTriple.symm (r, (θ, φ)) = WithLp.toLp 2 ![r, θ, φ] := by
  ext i; fin_cases i <;> rfl

private lemma e3ToTriple_preimage_box :
    e3ToTriple.symm ⁻¹' sphDom = Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) := by
  ext ⟨r, θ, φ⟩; simp [sphDom, e3ToTriple_symm_apply, and_assoc]

private lemma integrable_of_spherical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E3 → F}
    (h : IntegrableOn (fun t : ℝ × (ℝ × ℝ) => (t.1 ^ 2 * Real.sin t.2.1) • g (sphVec t.1 t.2.1 t.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)))) :
    Integrable g volume := by
  have hmp := volume_preserving_e3ToTriple.symm
  have hbox : IntegrableOn
      ((fun p : E3 => (p 0 ^ 2 * Real.sin (p 1)) • g (sph p)) ∘ e3ToTriple.symm)
      (e3ToTriple.symm ⁻¹' sphDom) := by
    rw [e3ToTriple_preimage_box]
    refine h.congr_fun (fun t _ => ?_) (measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    rcases t with ⟨r, θ, φ⟩
    simp [e3ToTriple_symm_apply, sph]
  have hsph : IntegrableOn (fun p => |(sphDeriv p).det| • g (sph p)) sphDom := by
    have h1 := (hmp.integrableOn_comp_preimage e3ToTriple.symm.measurableEmbedding).mp hbox
    refine h1.congr_fun (fun p hp => ?_) measurableSet_sphDom
    dsimp only
    rw [det_sphDeriv, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2.1).le)]
  have him : IntegrableOn g (sph '' sphDom) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_sphDom
      (fun p _ => (hasFDerivAt_sph p).hasFDerivWithinAt) injOn_sph g).mpr hsph
  rw [← integrableOn_univ]
  exact him.congr_set_ae (ae_eq_univ.mpr volume_compl_image_sph).symm

private lemma integral_eq_spherical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E3 → F} (hg : Integrable g volume) :
    ∫ x : E3, g x =
      ∫ r in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) • g (sphVec r θ φ) := by
  have h1 : ∫ x : E3, g x = ∫ x in sph '' sphDom, g x := by
    rw [← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr volume_compl_image_sph)]
  rw [h1, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_sphDom
      (fun p _ => (hasFDerivAt_sph p).hasFDerivWithinAt) injOn_sph g]
  have h2 : ∫ p in sphDom, |(sphDeriv p).det| • g (sph p) =
      ∫ p in sphDom, (p 0 ^ 2 * Real.sin (p 1)) • g (sph p) := by
    refine setIntegral_congr_fun measurableSet_sphDom fun p hp => ?_
    rw [det_sphDeriv, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2.1).le)]
  rw [h2]
  have hint_sph : IntegrableOn (fun p => (p 0 ^ 2 * Real.sin (p 1)) • g (sph p)) sphDom := by
    have hi2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_sphDom
      (fun p _ => (hasFDerivAt_sph p).hasFDerivWithinAt) injOn_sph g).mp hg.integrableOn
    refine hi2.congr_fun (fun p hp => ?_) measurableSet_sphDom
    dsimp only
    rw [det_sphDeriv, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2.1).le)]
  have hmp := volume_preserving_e3ToTriple.symm
  rw [← hmp.setIntegral_preimage_emb e3ToTriple.symm.measurableEmbedding _ sphDom, e3ToTriple_preimage_box]
  have hint_box : IntegrableOn
      (fun t : ℝ × (ℝ × ℝ) => ((e3ToTriple.symm t) 0 ^ 2 * Real.sin ((e3ToTriple.symm t) 1)) • g (sph (e3ToTriple.symm t)))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) := by
    rw [← e3ToTriple_preimage_box]
    exact (hmp.integrableOn_comp_preimage e3ToTriple.symm.measurableEmbedding).mpr hint_sph
  have hbox_int : Integrable
      (fun t : ℝ × (ℝ × ℝ) => ((e3ToTriple.symm t) 0 ^ 2 * Real.sin ((e3ToTriple.symm t) 1)) • g (sph (e3ToTriple.symm t)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)))) := by
    rw [Measure.prod_restrict]; exact hint_box
  rw [show (volume : Measure (ℝ × (ℝ × ℝ))).restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]]
  rw [integral_prod _ hbox_int]
  refine integral_congr_ae ?_
  filter_upwards [hbox_int.prod_right_ae] with r hr
  have hr' : Integrable
      (fun u : ℝ × ℝ => ((e3ToTriple.symm (r, u)) 0 ^ 2 * Real.sin ((e3ToTriple.symm (r, u)) 1)) •
        g (sph (e3ToTriple.symm (r, u))))
      ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π)))) := by
    rw [Measure.prod_restrict]; exact hr
  rw [show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) =
      (volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π))) by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]]
  rw [integral_prod _ hr']
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  simp [e3ToTriple_symm_apply, sph]

private noncomputable def erVec (θ φ : ℝ) : E3 :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

private noncomputable def eθVec (r θ φ : ℝ) : E3 :=
  WithLp.toLp 2 ![r * Real.cos θ * Real.cos φ, r * Real.cos θ * Real.sin φ, -(r * Real.sin θ)]

private noncomputable def eφVec (r θ φ : ℝ) : E3 :=
  WithLp.toLp 2 ![-(r * Real.sin θ * Real.sin φ), r * Real.sin θ * Real.cos φ, 0]

private lemma spherical_grad_norm_sq {f : E3 → ℂ} {r θ φ : ℝ}
    (hr : 0 < r) (hθ1 : 0 < θ) (hθ2 : θ < π) :
    let L := fderiv ℝ f (sphVec r θ φ)
    (∑ a : Fin 3, ‖L (EuclideanSpace.single a 1)‖ ^ 2) =
      ‖L (erVec θ φ)‖ ^ 2 + ‖L (eθVec r θ φ)‖ ^ 2 / r ^ 2 +
      ‖L (eφVec r θ φ)‖ ^ 2 / (r ^ 2 * Real.sin θ ^ 2) := by
  intro L
  set v0 := L (EuclideanSpace.single (0 : Fin 3) 1)
  set v1 := L (EuclideanSpace.single (1 : Fin 3) 1)
  set v2 := L (EuclideanSpace.single (2 : Fin 3) 1)
  have hdecomp : ∀ w : E3, L w = (w 0 : ℝ) • v0 + (w 1 : ℝ) • v1 + (w 2 : ℝ) • v2 := by
    intro w
    have hw : w = w 0 • EuclideanSpace.single (0 : Fin 3) 1 +
                  w 1 • EuclideanSpace.single (1 : Fin 3) 1 +
                  w 2 • EuclideanSpace.single (2 : Fin 3) 1 := by ext i; fin_cases i <;> simp
    conv_lhs => rw [hw]
    simp [map_add, map_smul, v0, v1, v2]
  have hrne : r ≠ 0 := hr.ne'
  have hsne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ1 hθ2).ne'
  rw [Fin.sum_univ_three, hdecomp (erVec θ φ), hdecomp (eθVec r θ φ), hdecomp (eφVec r θ φ)]
  simp only [erVec, eθVec, eφVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, zero_smul, add_zero]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  field_simp
  change (v0.re ^ 2 + v0.im ^ 2) + (v1.re ^ 2 + v1.im ^ 2) + (v2.re ^ 2 + v2.im ^ 2) = _
  linear_combination
    -(v0.re ^ 2 + v0.im ^ 2) * Real.cos φ ^ 2 * h1 -
    (v1.re ^ 2 + v1.im ^ 2) * Real.sin φ ^ 2 * h1 -
    (2 * (v0.re * v1.re + v0.im * v1.im) * Real.sin φ * Real.cos φ) * h1 -
    (v0.re ^ 2 + v0.im ^ 2 + v1.re ^ 2 + v1.im ^ 2) * h2 -
    (v2.re ^ 2 + v2.im ^ 2) * h1

private noncomputable def u1 (x : E3) : ℂ :=
  ((Real.sqrt (1 / π) * Real.exp (-‖x‖) : ℝ) : ℂ)

private lemma u1_memLp_and_norm : MemLp u1 2 ∧ inner2 u1 u1 = 1 := by
  have hcont : Continuous u1 := by unfold u1; fun_prop
  have hsq : ∀ x : E3, ‖u1 x‖ ^ 2 = (1 / π) * Real.exp (-2 * ‖x‖) := by
    intro x
    simp only [u1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
      mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / π)]
    rw [sq, ← Real.exp_add]; congr 2; ring
  have hint_sph : IntegrableOn
      (fun t : ℝ × (ℝ × ℝ) => (t.1 ^ 2 * Real.sin t.2.1) • ‖u1 (sphVec t.1 t.2.1 t.2.2)‖ ^ 2)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) := by
    have hprod : IntegrableOn (fun t : ℝ × (ℝ × ℝ) =>
        ((1 / π) * (t.1 ^ 2 * Real.exp (-2 * t.1))) * (Real.sin t.2.1 * (1 : ℝ)))
        (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) := by
      have h1 : IntegrableOn (fun r : ℝ => (1 / π) * (r ^ 2 * Real.exp (-2 * r))) (Set.Ioi 0) :=
        (integral_Ioi_r2_exp2 0 le_rfl).1.const_mul (1 / π)
      have h2 : IntegrableOn (fun θ : ℝ => Real.sin θ) (Set.Ioo 0 π) :=
        Real.continuous_sin.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self
      have h3 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 (2 * π)) :=
        integrableOn_const measure_Ioo_lt_top.ne
      have h23 : IntegrableOn (fun u : ℝ × ℝ => Real.sin u.1 * (1 : ℝ))
          (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact h2.mul_prod h3
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact h1.mul_prod h23
    refine hprod.congr_fun (fun t ht => ?_) (measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    dsimp only; rw [smul_eq_mul, hsq, norm_sphVec _ _ _ ht.1.le]; ring
  have hint : Integrable (fun x : E3 => ‖u1 x‖ ^ 2) volume := integrable_of_spherical hint_sph
  refine ⟨(memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint, ?_⟩
  rw [inner_self_mass]
  have hval : ∫ x : E3, ‖u1 x‖ ^ 2 = 1 := by
    rw [integral_eq_spherical hint]
    have h1 : ∀ r ∈ Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) • ‖u1 (sphVec r θ φ)‖ ^ 2) =
        4 * (r ^ 2 * Real.exp (-2 * r)) := by
      intro r hr
      have hinner : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
          (∫ φ in Set.Ioo (0 : ℝ) (2 * π), (r ^ 2 * Real.sin θ) • ‖u1 (sphVec r θ φ)‖ ^ 2) =
          (2 * π) * ((r ^ 2 * Real.sin θ) * ((1 / π) * Real.exp (-2 * r))) := by
        intro θ _
        have heq : ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * π),
            (r ^ 2 * Real.sin θ) • ‖u1 (sphVec r θ φ)‖ ^ 2 =
            (r ^ 2 * Real.sin θ) * ((1 / π) * Real.exp (-2 * r)) := fun φ _ => by
          rw [smul_eq_mul, hsq, norm_sphVec _ _ _ hr.le]
        rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by rw [sub_zero]; positivity : (0 : ℝ) ≤ 2 * π - 0), sub_zero, smul_eq_mul]
      rw [setIntegral_congr_fun measurableSet_Ioo hinner]
      have hpull : (fun θ : ℝ => (2 * π) * ((r ^ 2 * Real.sin θ) * ((1 / π) * Real.exp (-2 * r)))) =
          (fun θ : ℝ => (2 * (r ^ 2 * Real.exp (-2 * r))) * Real.sin θ) := by
        ext θ; have hpi := Real.pi_ne_zero; field_simp
      rw [hpull, integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
          integral_sin, Real.cos_pi, Real.cos_zero]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul]
    have hval2 := (integral_Ioi_r2_exp2 0 le_rfl).2
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add, Real.exp_zero, mul_one] at hval2
    rw [hval2]; norm_num
  rw [hval, Complex.ofReal_one]

/-! ### Section 3: Hydrogen spectral gap for C¹ compactly supported functions (Z = 1) -/

private lemma hasDerivAt_sphVec_r (r θ φ : ℝ) : HasDerivAt (fun t => sphVec t θ φ) (erVec θ φ) r := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpi : HasDerivAt (fun t => fun i : Fin 3 => (sphVec t θ φ) i)
      (fun i : Fin 3 => (erVec θ φ) i) r := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [sphVec, erVec] using ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.cos φ)
    · simpa [sphVec, erVec] using ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.sin φ)
    · simpa [sphVec, erVec] using (hasDerivAt_id r).mul_const (Real.cos θ)
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hpi

private lemma hasDerivAt_sphVec_θ (r θ φ : ℝ) : HasDerivAt (fun t => sphVec r t φ) (eθVec r θ φ) θ := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpi : HasDerivAt (fun t => fun i : Fin 3 => (sphVec r t φ) i)
      (fun i : Fin 3 => (eθVec r θ φ) i) θ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [sphVec, eθVec] using (((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.cos φ))
    · simpa [sphVec, eθVec] using (((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.sin φ))
    · simpa [sphVec, eθVec, mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hpi

private lemma hasDerivAt_sphVec_φ (r θ φ : ℝ) : HasDerivAt (fun t => sphVec r θ t) (eφVec r θ φ) φ := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpi : HasDerivAt (fun t => fun i : Fin 3 => (sphVec r θ t) i)
      (fun i : Fin 3 => (eφVec r θ φ) i) φ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [sphVec, eφVec, mul_neg] using (Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ)
    · simpa [sphVec, eφVec] using (Real.hasDerivAt_sin φ).const_mul (r * Real.sin θ)
    · simpa [sphVec, eφVec] using hasDerivAt_const φ (r * Real.cos θ)
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ hpi

private lemma continuous_intervalIntegral_of_continuous {G : ℝ → ℝ → ℂ} {a b : ℝ}
    (hG : Continuous (Function.uncurry G)) :
    Continuous (fun x => ∫ t in a..b, G x t) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hG.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => max M 0)
    (Eventually.of_forall fun x => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_
    intervalIntegrable_const
    (Eventually.of_forall fun t _ => hG.continuousAt.comp (continuousAt_id.prodMk continuousAt_const))
  filter_upwards [Icc_mem_nhds (sub_lt_self x₀ zero_lt_one) (lt_add_one x₀)] with x hx
  refine Eventually.of_forall fun t ht => ?_
  exact (hM (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left _ _)

private lemma continuous_intervalIntegral_prod_real {G : ℝ → ℝ → ℝ → ℝ} {a b : ℝ}
    (hG : Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ => ∫ t in a..b, G p.1 p.2 t) := by
  rw [continuous_iff_continuousAt]
  intro ⟨r₀, θ₀⟩
  have hcomp : IsCompact ((Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (θ₀ - 1) (θ₀ + 1)) ×ˢ Set.uIcc a b) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_uIcc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => max B 0)
    (Eventually.of_forall fun p => (hG.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ?_ intervalIntegrable_const
    (Eventually.of_forall fun t _ => hG.continuousAt.comp
      (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)))
  have hnhds : Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (θ₀ - 1) (θ₀ + 1) ∈ 𝓝 (r₀, θ₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (sub_lt_self r₀ zero_lt_one) (lt_add_one r₀))
      (Icc_mem_nhds (sub_lt_self θ₀ zero_lt_one) (lt_add_one θ₀))
  filter_upwards [hnhds] with p hp
  refine Eventually.of_forall fun t ht => ?_
  exact (hB (p, t) ⟨hp, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left _ _)

private lemma continuous_intervalIntegral_prod_complex {G : ℝ → ℝ → ℝ → ℂ} {a b : ℝ}
    (hG : Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ => ∫ t in a..b, G p.1 p.2 t) := by
  rw [continuous_iff_continuousAt]
  intro ⟨r₀, θ₀⟩
  have hcomp : IsCompact ((Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (θ₀ - 1) (θ₀ + 1)) ×ˢ Set.uIcc a b) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_uIcc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => max B 0)
    (Eventually.of_forall fun p => (hG.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ?_ intervalIntegrable_const
    (Eventually.of_forall fun t _ => hG.continuousAt.comp
      (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)))
  have hnhds : Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (θ₀ - 1) (θ₀ + 1) ∈ 𝓝 (r₀, θ₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (sub_lt_self r₀ zero_lt_one) (lt_add_one r₀))
      (Icc_mem_nhds (sub_lt_self θ₀ zero_lt_one) (lt_add_one θ₀))
  filter_upwards [hnhds] with p hp
  refine Eventually.of_forall fun t ht => ?_
  exact (hB (p, t) ⟨hp, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left _ _)

private lemma hasDerivAt_intervalIntegral_of_continuous {G G' : ℝ → ℝ → ℂ} {a b : ℝ}
    (hG : Continuous (Function.uncurry G))
    (hG' : Continuous (Function.uncurry G'))
    (hderiv : ∀ x t, HasDerivAt (fun y => G y t) (G' x t) x) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ t in a..b, G x t) (∫ t in a..b, G' x₀ t) x₀ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hG'.continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Set.Icc (x₀ - 1) (x₀ + 1)) (bound := fun _ => max M 0)
    (Icc_mem_nhds (sub_lt_self x₀ zero_lt_one) (lt_add_one x₀))
    (Eventually.of_forall fun x => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    ((hG'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx => (hM (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ => hderiv x t)
  exact h.2

private lemma pythagoras_interval {w : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ} (c : ℂ)
    (hw : ContinuousOn w (Set.uIcc a b))
    (hA : ContinuousOn A (Set.uIcc a b))
    (hmean : ∫ t in a..b, (w t : ℂ) * A t = 0) :
    ∫ t in a..b, w t * ‖c + A t‖ ^ 2 =
      (∫ t in a..b, w t) * ‖c‖ ^ 2 + ∫ t in a..b, w t * ‖A t‖ ^ 2 := by
  have hpt : ∀ t, w t * ‖c + A t‖ ^ 2 =
      w t * ‖c‖ ^ 2 + 2 * (star c * ((w t : ℂ) * A t)).re + w t * ‖A t‖ ^ 2 := by
    intro t
    have h1 : ‖c + A t‖ ^ 2 = ‖c‖ ^ 2 + 2 * (star c * A t).re + ‖A t‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have h2 : w t * (star c * A t).re = (star c * ((w t : ℂ) * A t)).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    rw [h1]; linarith
  simp_rw [hpt]
  have hi1 : IntervalIntegrable (fun t => w t * ‖c‖ ^ 2) volume a b := (hw.mul continuousOn_const).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => 2 * (star c * ((w t : ℂ) * A t)).re) volume a b :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hw).mul hA)))).intervalIntegrable
  have hi3 : IntervalIntegrable (fun t => w t * ‖A t‖ ^ 2) volume a b := (hw.mul (hA.norm.pow 2)).intervalIntegrable
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hzero : ∫ t in a..b, (star c * ((w t : ℂ) * A t)).re = 0 := by
    have hint : IntervalIntegrable (fun t => star c * ((w t : ℂ) * A t)) volume a b :=
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hw).mul hA)).intervalIntegrable
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
    rw [intervalIntegral.integral_const_mul, hmean, mul_zero] at hcomm
    simpa using hcomm
  rw [hzero, mul_zero, add_zero]

private lemma swap_intervalIntegral_of_bounded {H : ℝ → ℝ → ℝ} {a b c d M : ℝ}
    (hab : a < b) (hcd : c < d)
    (hcont : ContinuousOn (Function.uncurry H) (Set.Ioo a b ×ˢ Set.Ioo c d))
    (hbound : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo c d, |H x y| ≤ M) :
    ∫ x in a..b, ∫ y in c..d, H x y = ∫ y in c..d, ∫ x in a..b, H x y := by
  have hint : Integrable (Function.uncurry H)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo c d))) := by
    rw [Measure.prod_restrict]
    have hfin : volume (Set.Ioo a b ×ˢ Set.Ioo c d) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    refine (integrableOn_const hfin.ne (C := M)).mono'
      (hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact hbound p.1 hp.1 p.2 hp.2
  have hswap := MeasureTheory.integral_integral_swap hint
  have hEq : ∀ (f : ℝ → ℝ) (u v : ℝ), u < v → ∫ t in u..v, f t = ∫ t in Set.Ioo u v, f t :=
    fun f u v huv => by rw [intervalIntegral.integral_of_le huv.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [hEq _ a b hab, hEq _ c d hcd]
  exact hswap

private lemma norm_sphVec_sub_φ (r θ φ ψ : ℝ) (hr : 0 ≤ r) (hθ1 : 0 ≤ θ) (hθ2 : θ ≤ π) :
    ‖sphVec r θ φ - sphVec r θ ψ‖ ≤ 2 * r * Real.sin θ := by
  have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ1 hθ2
  have hsq : ‖sphVec r θ φ - sphVec r θ ψ‖ ^ 2 ≤ (2 * r * Real.sin θ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [sphVec, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, sub_self, Real.norm_eq_abs, sq_abs,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    have htrig : (Real.cos φ - Real.cos ψ) ^ 2 + (Real.sin φ - Real.sin ψ) ^ 2 ≤ 4 := by
      nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq ψ, Real.neg_one_le_cos (φ - ψ), Real.cos_sub φ ψ]
    have hfac : (r * Real.sin θ * Real.cos φ - r * Real.sin θ * Real.cos ψ) ^ 2 +
        (r * Real.sin θ * Real.sin φ - r * Real.sin θ * Real.sin ψ) ^ 2 =
        (r * Real.sin θ) ^ 2 * ((Real.cos φ - Real.cos ψ) ^ 2 + (Real.sin φ - Real.sin ψ) ^ 2) := by ring
    rw [hfac]; nlinarith [sq_nonneg (r * Real.sin θ), htrig]
  have hnn : 0 ≤ 2 * r * Real.sin θ := by positivity
  nlinarith [norm_nonneg (sphVec r θ φ - sphVec r θ ψ), sq_nonneg (‖sphVec r θ φ - sphVec r θ ψ‖ - 2 * r * Real.sin θ)]

private lemma norm_eφVec (r θ φ : ℝ) (hr : 0 ≤ r) (hθ1 : 0 ≤ θ) (hθ2 : θ ≤ π) :
    ‖eφVec r θ φ‖ = r * Real.sin θ := by
  have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ1 hθ2
  have hsq : ‖eφVec r θ φ‖ ^ 2 = (r * Real.sin θ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [eφVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, zero_pow (by decide : 2 ≠ 0), add_zero]
    nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (r * Real.sin θ)]
  have hnn : 0 ≤ r * Real.sin θ := by positivity
  nlinarith [norm_nonneg (eφVec r θ φ), sq_nonneg (‖eφVec r θ φ‖ - r * Real.sin θ)]

private lemma integral_Ioi_eq_interval_of_supp {h : ℝ → ℝ} {R0 : ℝ} (hR0 : 0 < R0)
    (hcont : ContinuousOn h (Set.Ici 0)) (hsupp : ∀ r ≥ R0, h r = 0) :
    ∫ r in Set.Ioi (0 : ℝ), h r = ∫ r in (0 : ℝ)..R0, h r := by
  rw [intervalIntegral.integral_of_le hR0.le, (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => hsupp r hr.le)]; simp
  · exact (hcont.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  · exact (integrableOn_zero (μ := volume) (s := Set.Ioi R0)).congr_fun (fun r hr => (hsupp r hr.le).symm) measurableSet_Ioi

-- Piece 1 nonnegativity (azimuthally symmetric, mean-zero in θ)
private lemma sph_piece1_nonneg {F1 F1_r F1_θ : ℝ → ℝ → ℂ} {R0 M : ℝ}
    (hR0 : 0 < R0) (hM : 0 ≤ M)
    (hF1 : Continuous (Function.uncurry F1))
    (hF1_r : Continuous (Function.uncurry F1_r))
    (hF1_θ : Continuous (Function.uncurry F1_θ))
    (hd_r : ∀ r θ, HasDerivAt (fun t => F1 t θ) (F1_r r θ) r)
    (hd_θ : ∀ r θ, HasDerivAt (fun t => F1 r t) (F1_θ r θ) θ)
    (hmean : ∀ r, ∫ θ in (0 : ℝ)..π, F1 r θ * (Real.sin θ : ℂ) = 0)
    (h0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ‖F1 r θ‖ ≤ M * r)
    (hsupp : ∀ r ≥ R0, ∀ θ, F1 r θ = 0)
    (hsupp_r : ∀ r ≥ R0, ∀ θ, F1_r r θ = 0)
    (hsupp_θ : ∀ r ≥ R0, ∀ θ, F1_θ r θ = 0) :
    0 ≤ ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π,
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ) := by
  have hpi := Real.pi_pos
  -- Step 1: at each r, replace (1/2) * ‖F1_θ‖^2 by ‖F1‖^2 via theta_legendre_poincare
  have hstep1 : (∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π,
      ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ) ≤
      ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ) := by
    have hcontA : Continuous (fun p : ℝ × ℝ =>
        ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F1_r p.1 p.2‖ ^ 2 + (1 - p.1 + p.1 ^ 2 / 8) * ‖F1 p.1 p.2‖ ^ 2) * Real.sin p.2) := by
      have h1 : Continuous (fun p : ℝ × ℝ => ‖F1_r p.1 p.2‖ ^ 2) := (hF1_r.norm.pow 2)
      have h2 : Continuous (fun p : ℝ × ℝ => ‖F1 p.1 p.2‖ ^ 2) := (hF1.norm.pow 2)
      fun_prop
    have hcontB : Continuous (fun p : ℝ × ℝ =>
        (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F1_r p.1 p.2‖ ^ 2 + ‖F1_θ p.1 p.2‖ ^ 2) - p.1 * ‖F1 p.1 p.2‖ ^ 2 +
          (1 / 8 : ℝ) * p.1 ^ 2 * ‖F1 p.1 p.2‖ ^ 2) * Real.sin p.2)) := by
      have h1 : Continuous (fun p : ℝ × ℝ => ‖F1_r p.1 p.2‖ ^ 2) := (hF1_r.norm.pow 2)
      have h2 : Continuous (fun p : ℝ × ℝ => ‖F1 p.1 p.2‖ ^ 2) := (hF1.norm.pow 2)
      have h3 : Continuous (fun p : ℝ × ℝ => ‖F1_θ p.1 p.2‖ ^ 2) := (hF1_θ.norm.pow 2)
      fun_prop
    have hA_int : IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..π,
        ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ) volume 0 R0 := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
        (G := fun r θ => ((((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp hcontA)
      have hCr : Continuous (fun r => ∫ θ in (0 : ℝ)..π,
          ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ) := by
        convert Complex.continuous_re.comp hC using 1
        ext r; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact hCr.intervalIntegrable 0 R0
    have hB_int : IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) volume 0 R0 := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
        (G := fun r θ => (((((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ : ℝ) : ℂ)))
        (Complex.continuous_ofReal.comp hcontB)
      have hCr : Continuous (fun r => ∫ θ in (0 : ℝ)..π,
          (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) := by
        convert Complex.continuous_re.comp hC using 1
        ext r; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact hCr.intervalIntegrable 0 R0
    refine intervalIntegral.integral_mono_on hR0.le hA_int hB_int fun r _ => ?_
    have hleg := theta_legendre_poincare (g := fun θ => F1 r θ) (g' := fun θ => F1_θ r θ)
      (hF1.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun θ _ => hd_θ r θ)
      (hF1_θ.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hmean r)
    have hiA : IntervalIntegrable (fun θ =>
        ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ) volume 0 π :=
      (hcontA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 π
    have hiB : IntervalIntegrable (fun θ =>
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) volume 0 π :=
      (hcontB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 π
    have hdiff : (∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) -
        (∫ θ in (0 : ℝ)..π,
          ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ) =
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..π, ‖F1_θ r θ‖ ^ 2 * Real.sin θ) -
        (∫ θ in (0 : ℝ)..π, ‖F1 r θ‖ ^ 2 * Real.sin θ) := by
      rw [← intervalIntegral.integral_sub hiB hiA]
      have hi1 : IntervalIntegrable (fun θ => ‖F1_θ r θ‖ ^ 2 * Real.sin θ) volume 0 π :=
        (((hF1_θ.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul Real.continuous_sin).intervalIntegrable 0 π
      have hi2 : IntervalIntegrable (fun θ => ‖F1 r θ‖ ^ 2 * Real.sin θ) volume 0 π :=
        (((hF1.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul Real.continuous_sin).intervalIntegrable 0 π
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi1.const_mul _) hi2]
      refine intervalIntegral.integral_congr fun θ _ => ?_; ring
    linarith
  -- Step 2: swap (r, θ) and apply radial_l1_psi at each θ ∈ (0, π)
  have hcontA : Continuous (fun p : ℝ × ℝ =>
      ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F1_r p.1 p.2‖ ^ 2 + (1 - p.1 + p.1 ^ 2 / 8) * ‖F1 p.1 p.2‖ ^ 2) * Real.sin p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => ‖F1_r p.1 p.2‖ ^ 2) := (hF1_r.norm.pow 2)
    have h2 : Continuous (fun p : ℝ × ℝ => ‖F1 p.1 p.2‖ ^ 2) := (hF1.norm.pow 2)
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcontA.continuousOn (s := Set.Icc (0 : ℝ) R0 ×ˢ Set.Icc (0 : ℝ) π))
  have hswap := swap_intervalIntegral_of_bounded
    (H := fun r θ => ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ)
    hR0 hpi hcontA.continuousOn
    (fun r hr θ hθ => by
      have := hB (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hθ.1.le, hθ.2.le⟩⟩
      simpa only [Real.norm_eq_abs] using this)
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..π, ∫ r in (0 : ℝ)..R0,
      ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ := by
    refine intervalIntegral.integral_nonneg hpi.le fun θ hθ => ?_
    rw [intervalIntegral.integral_mul_const]
    by_cases hθ0 : θ = 0 ∨ θ = π
    · rcases hθ0 with rfl | rfl <;> simp
    · refine mul_nonneg ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) π := ⟨lt_of_le_of_ne hθ.1 (fun h => hθ0 (Or.inl h.symm)),
        lt_of_le_of_ne hθ.2 (fun h => hθ0 (Or.inr h))⟩
      have hr_ge := radial_l1_psi (ψ := fun r => F1 r θ) (ψ' := fun r => F1_r r θ) hR0
        (hF1.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun r _ => hd_r r θ)
        (hF1_r.comp (continuous_id.prodMk continuous_const)).continuousOn
        hM (fun r hr => h0 r hr θ hθ_oo) (fun r hr => hsupp r hr θ)
      have heq := integral_Ioi_eq_interval_of_supp hR0
        (h := fun r => (1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2)
        (by
          have c1 : Continuous (fun r => ‖F1_r r θ‖ ^ 2) := (hF1_r.comp (continuous_id.prodMk continuous_const)).norm.pow 2
          have c2 : Continuous (fun r => ‖F1 r θ‖ ^ 2) := (hF1.comp (continuous_id.prodMk continuous_const)).norm.pow 2
          exact (by fun_prop : Continuous _).continuousOn)
        (fun r hr => by simp [hsupp r hr θ, hsupp_r r hr θ])
      linarith
  linarith

-- Piece 2 nonnegativity (mean-zero in φ)
set_option maxHeartbeats 800000 in
private lemma sph_piece2_nonneg {F2 F2_r F2_θ F2_φ : ℝ → ℝ → ℝ → ℂ} {R0 L : ℝ}
    (hR0 : 0 < R0) (hL : 0 ≤ L)
    (hF2 : Continuous (fun p : ℝ × (ℝ × ℝ) => F2 p.1 p.2.1 p.2.2))
    (hF2_r : Continuous (fun p : ℝ × (ℝ × ℝ) => F2_r p.1 p.2.1 p.2.2))
    (hF2_θ : Continuous (fun p : ℝ × (ℝ × ℝ) => F2_θ p.1 p.2.1 p.2.2))
    (hF2_φ : Continuous (fun p : ℝ × (ℝ × ℝ) => F2_φ p.1 p.2.1 p.2.2))
    (hd_r : ∀ r θ φ, HasDerivAt (fun t => F2 t θ φ) (F2_r r θ φ) r)
    (hd_θ : ∀ r θ φ, HasDerivAt (fun t => F2 r t φ) (F2_θ r θ φ) θ)
    (hd_φ : ∀ r θ φ, HasDerivAt (fun t => F2 r θ t) (F2_φ r θ φ) φ)
    (hper : ∀ r θ, F2 r θ (2 * π) = F2 r θ 0)
    (hmean : ∀ r θ, ∫ φ in (0 : ℝ)..(2 * π), F2 r θ φ = 0)
    (hb_F2 : ∀ r ≥ 0, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ, ‖F2 r θ φ‖ ≤ 2 * L * r * Real.sin θ)
    (hb_F2φ : ∀ r ≥ 0, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ, ‖F2_φ r θ φ‖ ≤ L * r * Real.sin θ)
    (hsupp : ∀ r ≥ R0, ∀ θ φ, F2 r θ φ = 0)
    (hsupp_r : ∀ r ≥ R0, ∀ θ φ, F2_r r θ φ = 0)
    (hsupp_θ : ∀ r ≥ R0, ∀ θ φ, F2_θ r θ φ = 0)
    (hsupp_φ : ∀ r ≥ R0, ∀ θ φ, F2_φ r θ φ = 0) :
    0 ≤ ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
        (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  -- At each r ∈ (0, R0), Wirtinger + theta_l1_ineq gives the lower bound with + ‖F2‖^2 * sin θ!
  have hslice : ∀ r ∈ Set.Ioo (0 : ℝ) R0,
      (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) ≤
      (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) := by
    intro r hr
    -- 1. Wirtinger in φ for each θ ∈ (0, π), then integrate over θ ∈ (0, π)
    have hwirt : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 / Real.sin θ ≤
        ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ := by
      have hi_l : IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 / Real.sin θ) volume 0 π := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le]
        have hcont : ContinuousOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) := by
          have h1 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2) := by
            have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
              (G := fun θ φ => ((‖F2 r θ φ‖ ^ 2 : ℝ) : ℂ))
              (Complex.continuous_ofReal.comp ((hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
            convert Complex.continuous_re.comp hC using 1
            ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
          have h2 : ContinuousOn (fun θ => (∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2) / Real.sin θ) (Set.Ioo 0 π) :=
            h1.continuousOn.div Real.continuous_sin.continuousOn (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
          exact h2.congr fun θ _ => intervalIntegral.integral_div _ _
        refine (integrableOn_const (C := (2 * π) * (2 * L * r) ^ 2) measure_Ioo_lt_top.ne).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg h2pi.le fun φ _ => by positivity)]
        have hle : ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 / Real.sin θ ≤
            ∫ _ in (0 : ℝ)..(2 * π), (2 * L * r) ^ 2 := by
          refine intervalIntegral.integral_mono_on h2pi.le
            ((((hF2.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).intervalIntegrable 0 (2 * π))
            intervalIntegrable_const fun φ _ => ?_
          have hb := hb_F2 r hr.1.le θ hθ φ
          have h1 : ‖F2 r θ φ‖ ^ 2 ≤ (2 * L * r) ^ 2 * Real.sin θ ^ 2 := by
            calc ‖F2 r θ φ‖ ^ 2 ≤ (2 * L * r * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
              _ = (2 * L * r) ^ 2 * Real.sin θ ^ 2 := by ring
          have h2 : ‖F2 r θ φ‖ ^ 2 / Real.sin θ ≤ (2 * L * r) ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
          exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ))
        simpa using hle
      have hi_r : IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) volume 0 π := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le]
        have hcont : ContinuousOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) := by
          have h1 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2) := by
            have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
              (G := fun θ φ => ((‖F2_φ r θ φ‖ ^ 2 : ℝ) : ℂ))
              (Complex.continuous_ofReal.comp ((hF2_φ.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
            convert Complex.continuous_re.comp hC using 1
            ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
          exact (h1.continuousOn.div Real.continuous_sin.continuousOn
            (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).congr fun θ _ => intervalIntegral.integral_div _ _
        refine (integrableOn_const (C := (2 * π) * (L * r) ^ 2) measure_Ioo_lt_top.ne).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg h2pi.le fun φ _ => by positivity)]
        have hle : ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤
            ∫ _ in (0 : ℝ)..(2 * π), (L * r) ^ 2 := by
          refine intervalIntegral.integral_mono_on h2pi.le
            ((((hF2_φ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).intervalIntegrable 0 (2 * π))
            intervalIntegrable_const fun φ _ => ?_
          have hb := hb_F2φ r hr.1.le θ hθ φ
          have h1 : ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r) ^ 2 * Real.sin θ ^ 2 := by
            calc ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
              _ = (L * r) ^ 2 * Real.sin θ ^ 2 := by ring
          have h2 : ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤ (L * r) ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
          exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ))
        simpa using hle
      rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le).mp hi_l)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le).mp hi_r) measurableSet_Ioo fun θ hθ => ?_
      rw [intervalIntegral.integral_div, intervalIntegral.integral_div]
      refine div_le_div_of_nonneg_right ?_ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
      exact wirtinger_2pi (fun φ _ => hd_φ r θ φ)
        (hF2_φ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        (hper r θ) (hmean r θ)
    -- 2. Swap (θ, φ) and apply theta_l1_ineq for each φ ∈ (0, 2π)
    have hsw1 : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ =
        ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 * Real.sin θ := by
      have hc : Continuous (fun p : ℝ × ℝ => ‖F2 r p.1 p.2‖ ^ 2 * Real.sin p.1) :=
        ((hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul (Real.continuous_sin.comp continuous_fst)
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hc.continuousOn (s := Set.Icc (0 : ℝ) π ×ˢ Set.Icc (0 : ℝ) (2 * π)))
      exact swap_intervalIntegral_of_bounded hpi h2pi hc.continuousOn fun θ hθ φ hφ => by
        simpa [Real.norm_eq_abs] using hB (θ, φ) ⟨⟨hθ.1.le, hθ.2.le⟩, ⟨hφ.1.le, hφ.2.le⟩⟩
    have hsw2 : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ =
        ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ := by
      have hc : Continuous (fun p : ℝ × ℝ => ‖F2_θ r p.1 p.2‖ ^ 2 * Real.sin p.1) :=
        ((hF2_θ.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul (Real.continuous_sin.comp continuous_fst)
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hc.continuousOn (s := Set.Icc (0 : ℝ) π ×ˢ Set.Icc (0 : ℝ) (2 * π)))
      exact swap_intervalIntegral_of_bounded hpi h2pi hc.continuousOn fun θ hθ φ hφ => by
        simpa [Real.norm_eq_abs] using hB (θ, φ) ⟨⟨hθ.1.le, hθ.2.le⟩, ⟨hφ.1.le, hφ.2.le⟩⟩
    have hsw3 : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 / Real.sin θ =
        ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 / Real.sin θ := by
      have hc : ContinuousOn (fun p : ℝ × ℝ => ‖F2 r p.1 p.2‖ ^ 2 / Real.sin p.1)
          (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) :=
        ((hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn.div
          (Real.continuous_sin.comp continuous_fst).continuousOn
          (fun p hp => (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne')
      exact swap_intervalIntegral_of_bounded (M := (2 * L * r) ^ 2) hpi h2pi hc fun θ hθ φ _ => by
        have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        rw [abs_of_nonneg (by positivity)]
        have h1 : ‖F2 r θ φ‖ ^ 2 ≤ (2 * L * r) ^ 2 * Real.sin θ ^ 2 := by
          calc ‖F2 r θ φ‖ ^ 2 ≤ (2 * L * r * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb_F2 r hr.1.le θ hθ φ) 2
            _ = (2 * L * r) ^ 2 * Real.sin θ ^ 2 := by ring
        have h2 : ‖F2 r θ φ‖ ^ 2 / Real.sin θ ≤ (2 * L * r) ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
        exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ))
    have hth_int : 2 * (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 * Real.sin θ) ≤
        (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
        (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 / Real.sin θ) := by
      have hi1 : IntervalIntegrable (fun φ => ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 * Real.sin θ) volume 0 (2 * π) := by
        have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
          (G := fun φ θ => ((‖F2 r θ φ‖ ^ 2 * Real.sin θ : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp
            (((hF2.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))).norm.pow 2).mul
              (Real.continuous_sin.comp continuous_snd)))
        have hCr : Continuous (fun φ => ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 * Real.sin θ) := by
          convert Complex.continuous_re.comp hC using 1
          ext φ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
        exact hCr.intervalIntegrable 0 (2 * π)
      have hi2 : IntervalIntegrable (fun φ => ∫ θ in (0 : ℝ)..π, ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) volume 0 (2 * π) := by
        have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
          (G := fun φ θ => ((‖F2_θ r θ φ‖ ^ 2 * Real.sin θ : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp
            (((hF2_θ.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))).norm.pow 2).mul
              (Real.continuous_sin.comp continuous_snd)))
        have hCr : Continuous (fun φ => ∫ θ in (0 : ℝ)..π, ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) := by
          convert Complex.continuous_re.comp hC using 1
          ext φ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
        exact hCr.intervalIntegrable 0 (2 * π)
      have hi3 : IntervalIntegrable (fun φ => ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 / Real.sin θ) volume 0 (2 * π) := by
        have hdom : Integrable (fun p : ℝ × ℝ => ‖F2 r p.1 p.2‖ ^ 2 / Real.sin p.1)
            ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π)))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          have hfin : volume (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) < ⊤ := by
            rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
          have hc : ContinuousOn (fun p : ℝ × ℝ => ‖F2 r p.1 p.2‖ ^ 2 / Real.sin p.1)
              (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) :=
            ((hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn.div
              (Real.continuous_sin.comp continuous_fst).continuousOn
              (fun p hp => (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne')
          refine (integrableOn_const hfin.ne (C := (2 * L * r) ^ 2)).mono'
            (hc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
          have hsp := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : ‖F2 r p.1 p.2‖ ^ 2 ≤ (2 * L * r) ^ 2 * Real.sin p.1 ^ 2 := by
            calc ‖F2 r p.1 p.2‖ ^ 2 ≤ (2 * L * r * Real.sin p.1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb_F2 r hr.1.le p.1 hp.1 p.2) 2
              _ = (2 * L * r) ^ 2 * Real.sin p.1 ^ 2 := by ring
          have h2 : ‖F2 r p.1 p.2‖ ^ 2 / Real.sin p.1 ≤ (2 * L * r) ^ 2 * Real.sin p.1 := by rw [div_le_iff₀ hsp]; linarith
          exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one p.1))
        have hint_phi := hdom.integral_prod_right
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h2pi.le]
        refine hint_phi.congr (Eventually.of_forall fun φ => ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi2 hi3]
      refine intervalIntegral.integral_mono_on h2pi.le (hi1.const_mul 2) (hi2.add hi3) fun φ _ => ?_
      have hrp := hr.1
      exact theta_l1_ineq
        (hF2.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
        (fun θ _ => hd_θ r θ φ)
        (hF2_θ.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
        (by positivity) (fun θ hθ => hb_F2 r hr.1.le θ hθ φ)
    -- Combine hwirt + hth_int + hsw1/2/3 with the remaining r-terms
    have hcomb : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ ≤
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) := by
      linarith [hwirt, hth_int, hsw1, hsw2, hsw3]
    -- Expand both outer integrals linearly
    have heq_sub : ∀ (θ : ℝ), θ ∈ Set.Ioo (0 : ℝ) π →
        (∫ φ in (0 : ℝ)..(2 * π),
          (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
            (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
            (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) -
        (∫ φ in (0 : ℝ)..(2 * π),
          ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) =
        (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
        (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) -
        (∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ) := by
      intro θ _
      have cF2 : Continuous (fun φ => ‖F2 r θ φ‖ ^ 2) := (hF2.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2
      have cF2r : Continuous (fun φ => ‖F2_r r θ φ‖ ^ 2) := (hF2_r.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2
      have cF2θ : Continuous (fun φ => ‖F2_θ r θ φ‖ ^ 2) := (hF2_θ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2
      have cF2φ : Continuous (fun φ => ‖F2_φ r θ φ‖ ^ 2) := (hF2_φ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2
      have iA : IntervalIntegrable (fun φ => (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
            (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ + (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
      have iB : IntervalIntegrable (fun φ => ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
      have i1 : IntervalIntegrable (fun φ => ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
      have i2 : IntervalIntegrable (fun φ => ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
      have i3 : IntervalIntegrable (fun φ => ‖F2 r θ φ‖ ^ 2 * Real.sin θ) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
      rw [← intervalIntegral.integral_sub iA iB, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
          ← intervalIntegral.integral_sub ((i1.const_mul _).add (i2.const_mul _)) i3]
      refine intervalIntegral.integral_congr fun φ _ => ?_; ring
    -- Integrate heq_sub over θ ∈ Ioo 0 π
    have hint_diff : ∀ (u : ℝ → ℝ), ContinuousOn u (Set.Ioo 0 π) → (∃ C, ∀ θ ∈ Set.Ioo (0 : ℝ) π, |u θ| ≤ C) →
        IntegrableOn u (Set.Ioo 0 π) := fun u hc ⟨C, hC⟩ =>
      (integrableOn_const (C := C) measure_Ioo_lt_top.ne).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ; simpa [Real.norm_eq_abs] using hC θ hθ)
    have hcont_I : ∀ (G : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => G p.1 p.2) →
        Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), G θ φ) := fun G hG => by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
        (G := fun θ φ => ((G θ φ : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hG)
      convert Complex.continuous_re.comp hC using 1
      ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    have hI_F2 : IntegrableOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ) (Set.Ioo 0 π) :=
      ((hcont_I (fun θ φ => ‖F2 r θ φ‖ ^ 2 * Real.sin θ)
        (((hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul
          (Real.continuous_sin.comp continuous_fst))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hI_F2θ : IntegrableOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) (Set.Ioo 0 π) :=
      ((hcont_I (fun θ φ => ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ)
        (((hF2_θ.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul
          (Real.continuous_sin.comp continuous_fst))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hI_F2φ : IntegrableOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) := by
      have hc : ContinuousOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) :=
        ((hcont_I (fun θ φ => ‖F2_φ r θ φ‖ ^ 2)
          ((hF2_φ.comp (continuous_const.prodMk continuous_id)).norm.pow 2)).continuousOn.div
          Real.continuous_sin.continuousOn (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).congr
          fun θ _ => intervalIntegral.integral_div _ _
      refine hint_diff _ hc ⟨(2 * π) * (L * r) ^ 2, fun θ hθ => ?_⟩
      have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg h2pi.le fun φ _ => by positivity)]
      have hle : ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤ ∫ _ in (0 : ℝ)..(2 * π), (L * r) ^ 2 := by
        refine intervalIntegral.integral_mono_on h2pi.le
          ((((hF2_φ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).intervalIntegrable 0 (2 * π))
          intervalIntegrable_const fun φ _ => ?_
        have h1 : ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r) ^ 2 * Real.sin θ ^ 2 := by
          calc ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb_F2φ r hr.1.le θ hθ φ) 2
            _ = (L * r) ^ 2 * Real.sin θ ^ 2 := by ring
        have h2 : ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤ (L * r) ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
        exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ))
      simpa using hle
    have hI_LHS : IntegrableOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π),
        ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) (Set.Ioo 0 π) := by
      have c1 : Continuous (fun p : ℝ × ℝ => ‖F2_r r p.1 p.2‖ ^ 2) := (hF2_r.comp (continuous_const.prodMk continuous_id)).norm.pow 2
      have c2 : Continuous (fun p : ℝ × ℝ => ‖F2 r p.1 p.2‖ ^ 2) := (hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2
      exact ((hcont_I _ (by fun_prop : Continuous _)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hI_RHS : IntegrableOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) (Set.Ioo 0 π) := by
      have heq_f : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
          (∫ φ in (0 : ℝ)..(2 * π),
            (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
              (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
              (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) =
          (∫ φ in (0 : ℝ)..(2 * π),
            ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) +
          ((1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
           (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) -
           (∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ)) := fun θ hθ => by linarith [heq_sub θ hθ]
      exact (hI_LHS.add (((hI_F2θ.const_mul _).add (hI_F2φ.const_mul _)).sub hI_F2)).congr_fun
        (fun θ hθ => (heq_f θ hθ).symm) measurableSet_Ioo
    have hint_eq : (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in (0 : ℝ)..(2 * π),
          (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
            (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
            (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) -
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in (0 : ℝ)..(2 * π),
          ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) =
        (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
        (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) -
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ) := by
      rw [← integral_sub hI_RHS hI_LHS, setIntegral_congr_fun measurableSet_Ioo heq_sub]
      have hsub1 := integral_sub ((hI_F2θ.const_mul (1 / 2 : ℝ)).add (hI_F2φ.const_mul (1 / 2 : ℝ))) hI_F2
      have hadd1 := integral_add (hI_F2θ.const_mul (1 / 2 : ℝ)) (hI_F2φ.const_mul (1 / 2 : ℝ))
      change ∫ x in Set.Ioo (0 : ℝ) π,
        (((fun θ => (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
          (fun θ => (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) x -
          (∫ φ in (0 : ℝ)..(2 * π), ‖F2 r x φ‖ ^ 2 * Real.sin x)) = _
      rw [hsub1]
      simp only [Pi.add_apply]
      rw [hadd1, integral_const_mul, integral_const_mul]
    simp_rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo] at hcomb ⊢
    linarith [hint_eq, hcomb]
  -- Integrate hslice over r ∈ (0, R0)
  have hcont_G : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 +
       (1 - p.1 + p.1 ^ 2 / 8) * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1) := by
    have c1 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2) := hF2_r.norm.pow 2
    have c2 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) := hF2.norm.pow 2
    fun_prop
  have hstep1 : (∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) ≤
      ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) := by
    rw [intervalIntegral.integral_of_le hR0.le, intervalIntegral.integral_of_le hR0.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hI1 : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) (Set.Ioo 0 R0) := by
      have h1 : Continuous (fun p : ℝ × ℝ => ∫ φ in (0 : ℝ)..(2 * π),
          ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F2_r p.1 p.2 φ‖ ^ 2 + (1 - p.1 + p.1 ^ 2 / 8) * ‖F2 p.1 p.2 φ‖ ^ 2) * Real.sin p.2) :=
        continuous_intervalIntegral_prod_real
          (G := fun r θ φ => ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ)
          hcont_G
      have h2 : Continuous (fun r => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
          ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) := by
        have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
          (G := fun r θ => ((∫ φ in (0 : ℝ)..(2 * π),
            ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp h1)
        convert Complex.continuous_re.comp hC using 1
        ext r; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact (h2.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hI2 : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) (Set.Ioo 0 R0) := by
      -- Bounded measurable function on (0, R0)
      have htri : Integrable (fun p : ℝ × (ℝ × ℝ) =>
          (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
            p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1 +
            (1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)))
          ((volume.restrict (Set.Ioo (0 : ℝ) R0)).prod
            ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π))))) := by
        rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
        have hfin : volume (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioo_lt_top (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
        have hcA : Continuous (fun p : ℝ × (ℝ × ℝ) =>
            ((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
             p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1) := by
          have c1 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2) := hF2_r.norm.pow 2
          have c2 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) := hF2_θ.norm.pow 2
          have c3 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) := hF2.norm.pow 2
          fun_prop
        obtain ⟨BA, hBA⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
          (hcA.continuousOn (s := Set.Icc (0 : ℝ) R0 ×ˢ (Set.Icc (0 : ℝ) π ×ˢ Set.Icc (0 : ℝ) (2 * π))))
        have hcAll : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
            (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
              p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1 +
              (1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)))
            (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) :=
          hcA.continuousOn.add (continuousOn_const.mul ((hF2_φ.norm.pow 2).continuousOn.div
            (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn
            (fun p hp => (Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2).ne')))
        refine (integrableOn_const hfin.ne (C := max BA 0 + (1 / 2 : ℝ) * (L * R0) ^ 2)).mono'
          (hcAll.aestronglyMeasurable (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))] with p hp
        have hsp := Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2
        have hA : ‖((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
            p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1‖ ≤ max BA 0 :=
          (hBA p ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨⟨hp.2.1.1.le, hp.2.1.2.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.le⟩⟩⟩).trans (le_max_left _ _)
        have hB : ‖(1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)‖ ≤ (1 / 2 : ℝ) * (L * R0) ^ 2 := by
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 ≤ (L * p.1) ^ 2 * Real.sin p.2.1 ^ 2 := by
            calc ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 ≤ (L * p.1 * Real.sin p.2.1) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hb_F2φ p.1 hp.1.1.le p.2.1 hp.2.1 p.2.2) 2
              _ = (L * p.1) ^ 2 * Real.sin p.2.1 ^ 2 := by ring
          have h2 : ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1 ≤ (L * p.1) ^ 2 * Real.sin p.2.1 := by
            rw [div_le_iff₀ hsp]; linarith
          have h3 : (L * p.1) ^ 2 * Real.sin p.2.1 ≤ (L * R0) ^ 2 := by
            have hLp : 0 ≤ L * p.1 := mul_nonneg hL hp.1.1.le
            have hleR : L * p.1 ≤ L * R0 := mul_le_mul_of_nonneg_left hp.1.2.le hL
            calc (L * p.1) ^ 2 * Real.sin p.2.1 ≤ (L * p.1) ^ 2 * 1 := by gcongr; exact Real.sin_le_one _
              _ = (L * p.1) ^ 2 := mul_one _
              _ ≤ (L * R0) ^ 2 := pow_le_pow_left₀ hLp hleR 2
          linarith
        exact (norm_add_le _ _).trans (add_le_add hA hB)
      have hint_r := htri.integral_prod_left
      refine hint_r.congr ?_
      filter_upwards [htri.prod_right_ae] with r hr
      rw [integral_prod _ hr]
      simp_rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le h2pi.le,
        integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on hI1 hI2 measurableSet_Ioo hslice
  -- Step 2: Swap r inside (θ, φ) on the LHS and apply radial_l1_psi for each (θ, φ)!
  have hL_nn : 0 ≤ ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ := by
    -- Swap (r, θ) then (r, φ)
    have hcont_rθ : Continuous (fun p : ℝ × ℝ => ∫ φ in (0 : ℝ)..(2 * π),
        ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F2_r p.1 p.2 φ‖ ^ 2 + (1 - p.1 + p.1 ^ 2 / 8) * ‖F2 p.1 p.2 φ‖ ^ 2) * Real.sin p.2) :=
      continuous_intervalIntegral_prod_real
        (G := fun r θ φ => ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ)
        hcont_G
    obtain ⟨B1, hB1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hcont_rθ.continuousOn (s := Set.Icc (0 : ℝ) R0 ×ˢ Set.Icc (0 : ℝ) π))
    have hsw_rθ := swap_intervalIntegral_of_bounded
      (H := fun r θ => ∫ φ in (0 : ℝ)..(2 * π),
        ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ)
      hR0 hpi hcont_rθ.continuousOn fun r hr θ hθ => by
        simpa only [Real.norm_eq_abs] using hB1 (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hθ.1.le, hθ.2.le⟩⟩
    rw [hsw_rθ]
    refine intervalIntegral.integral_nonneg hpi.le fun θ hθ => ?_
    by_cases hθ0 : θ = 0 ∨ θ = π
    · rcases hθ0 with rfl | rfl <;> simp
    · have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) π := ⟨lt_of_le_of_ne hθ.1 (fun h => hθ0 (Or.inl h.symm)),
        lt_of_le_of_ne hθ.2 (fun h => hθ0 (Or.inr h))⟩
      have hcont_rφ : Continuous (fun p : ℝ × ℝ =>
          ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F2_r p.1 θ p.2‖ ^ 2 + (1 - p.1 + p.1 ^ 2 / 8) * ‖F2 p.1 θ p.2‖ ^ 2) * Real.sin θ) :=
        hcont_G.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      obtain ⟨B2, hB2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hcont_rφ.continuousOn (s := Set.Icc (0 : ℝ) R0 ×ˢ Set.Icc (0 : ℝ) (2 * π)))
      have hsw_rφ := swap_intervalIntegral_of_bounded
        (H := fun r φ => ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ)
        hR0 h2pi hcont_rφ.continuousOn fun r hr φ hφ => by
          simpa only [Real.norm_eq_abs] using hB2 (r, φ) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hφ.1.le, hφ.2.le⟩⟩
      rw [hsw_rφ]
      refine intervalIntegral.integral_nonneg h2pi.le fun φ _ => ?_
      rw [intervalIntegral.integral_mul_const]
      refine mul_nonneg ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      have hr_ge := radial_l1_psi (ψ := fun r => F2 r θ φ) (ψ' := fun r => F2_r r θ φ) hR0
        (hF2.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
        (fun r _ => hd_r r θ φ)
        (hF2_r.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
        (by positivity : 0 ≤ 2 * L)
        (fun r hr => (hb_F2 r hr.1.le θ hθ_oo φ).trans
          (mul_le_of_le_one_right (mul_nonneg (by positivity) hr.1.le) (Real.sin_le_one θ)))
        (fun r hr => hsupp r hr θ φ)
      have heq := integral_Ioi_eq_interval_of_supp hR0
        (h := fun r => (1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2)
        (by
          have c1 : Continuous (fun r => ‖F2_r r θ φ‖ ^ 2) :=
            (hF2_r.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).norm.pow 2
          have c2 : Continuous (fun r => ‖F2 r θ φ‖ ^ 2) :=
            (hF2.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).norm.pow 2
          exact (by fun_prop : Continuous _).continuousOn)
        (fun r hr => by simp [hsupp r hr θ φ, hsupp_r r hr θ φ])
      rw [← heq]
      exact hr_ge
  linarith

private noncomputable def sphAvg (f : E3 → ℂ) (r : ℝ) : ℂ :=
  (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..π,
    (((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), f (sphVec r θ φ)) * (Real.sin θ : ℂ)

private noncomputable def sphAvgR (f : E3 → ℂ) (r : ℝ) : ℂ :=
  (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..π,
    (((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), fderiv ℝ f (sphVec r θ φ) (erVec θ φ)) * (Real.sin θ : ℂ)

-- Complete Z = 1 spectral gap split for C¹ compactly supported functions
set_option maxHeartbeats 800000 in
private lemma gap_smooth_compact_core {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    (0 ≤ (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) -
        (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (1 / 8 : ℝ) * (∫ x : E3, ‖f x‖ ^ 2) -
        4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR f r‖ ^ 2) -
          (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) +
          (1 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2))) ∧
    (0 ≤ 4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR f r‖ ^ 2) -
          (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) +
          (1 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2)) +
        (3 / 8 : ℝ) * ‖inner2 u1 f‖ ^ 2) ∧
    Continuous (sphAvg f) ∧
    (∃ R0 : ℝ, 0 < R0 ∧ ∀ r ≥ R0, sphAvg f r = 0) := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  -- Support radius R0 and Lipschitz constant L
  obtain ⟨R, hR⟩ := (hcs.isBounded).subset_ball (0 : E3)
  set R0 := max R 1 + 1
  have hR0 : 0 < R0 := by positivity
  have hsupp_f : ∀ x : E3, R0 - 1 ≤ ‖x‖ → f x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.ball (0 : E3) R := hR (subset_tsupport f (Function.mem_support.mpr hne))
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have : R ≤ max R 1 := le_max_left _ _
    linarith
  have hsupp_df : ∀ x : E3, R0 ≤ ‖x‖ → fderiv ℝ f x = 0 := by
    intro x hx
    have hloc : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      have hmem : Metric.ball x (1 / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (by norm_num)
      filter_upwards [hmem] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hny : R0 - 1 ≤ ‖y‖ := by
        rw [norm_sub_rev] at hy
        have := norm_sub_norm_le x y
        linarith
      exact hsupp_f y hny
    exact (hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hloc |>.fderiv
  have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨L0, hL0⟩ := hfd_cont.bounded_above_of_compact_support (hcs.fderiv ℝ)
  set L := max L0 0
  have hL : 0 ≤ L := le_max_right _ _
  have hfd_le : ∀ x : E3, ‖fderiv ℝ f x‖ ≤ L := fun x => (hL0 x).trans (le_max_left _ _)
  have hlip : ∀ x y : E3, ‖f x - f y‖ ≤ L * ‖x - y‖ := fun x y =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf.differentiable one_ne_zero z)
      (fun z _ => hfd_le z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  -- Spherical pullback and directional derivatives
  let F : ℝ → ℝ → ℝ → ℂ := fun r θ φ => f (sphVec r θ φ)
  let Fr : ℝ → ℝ → ℝ → ℂ := fun r θ φ => fderiv ℝ f (sphVec r θ φ) (erVec θ φ)
  let Fθ : ℝ → ℝ → ℝ → ℂ := fun r θ φ => fderiv ℝ f (sphVec r θ φ) (eθVec r θ φ)
  let Fφ : ℝ → ℝ → ℝ → ℂ := fun r θ φ => fderiv ℝ f (sphVec r θ φ) (eφVec r θ φ)
  have hsph_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => sphVec p.1 p.2.1 p.2.2) := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hpi_c : Continuous (fun p : ℝ × (ℝ × ℝ) => fun i : Fin 3 => (sphVec p.1 p.2.1 p.2.2) i) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> (dsimp [sphVec]; fun_prop)
    exact e.continuous.comp hpi_c
  have her_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => erVec p.2.1 p.2.2) := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hpi_c : Continuous (fun p : ℝ × (ℝ × ℝ) => fun i : Fin 3 => (erVec p.2.1 p.2.2) i) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> (dsimp [erVec]; fun_prop)
    exact e.continuous.comp hpi_c
  have heθ_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => eθVec p.1 p.2.1 p.2.2) := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hpi_c : Continuous (fun p : ℝ × (ℝ × ℝ) => fun i : Fin 3 => (eθVec p.1 p.2.1 p.2.2) i) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> (dsimp [eθVec]; fun_prop)
    exact e.continuous.comp hpi_c
  have heφ_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => eφVec p.1 p.2.1 p.2.2) := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hpi_c : Continuous (fun p : ℝ × (ℝ × ℝ) => fun i : Fin 3 => (eφVec p.1 p.2.1 p.2.2) i) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> (dsimp [eφVec]; fun_prop)
    exact e.continuous.comp hpi_c
  have hF_c : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2) := hf.continuous.comp hsph_cont
  have hFr_c : Continuous (fun p : ℝ × (ℝ × ℝ) => Fr p.1 p.2.1 p.2.2) := (hfd_cont.comp hsph_cont).clm_apply her_cont
  have hFθ_c : Continuous (fun p : ℝ × (ℝ × ℝ) => Fθ p.1 p.2.1 p.2.2) := (hfd_cont.comp hsph_cont).clm_apply heθ_cont
  have hFφ_c : Continuous (fun p : ℝ × (ℝ × ℝ) => Fφ p.1 p.2.1 p.2.2) := (hfd_cont.comp hsph_cont).clm_apply heφ_cont
  have hF_dr : ∀ r θ φ, HasDerivAt (fun t => F t θ φ) (Fr r θ φ) r := fun r θ φ =>
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_sphVec_r r θ φ)
  have hF_dθ : ∀ r θ φ, HasDerivAt (fun t => F r t φ) (Fθ r θ φ) θ := fun r θ φ =>
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_sphVec_θ r θ φ)
  have hF_dφ : ∀ r θ φ, HasDerivAt (fun t => F r θ t) (Fφ r θ φ) φ := fun r θ φ =>
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_sphVec_φ r θ φ)
  -- Orthogonal decomposition F = F0 + F1 + F2
  let Favg : ℝ → ℝ → ℂ := fun r θ => ((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), F r θ φ
  let Favg_r : ℝ → ℝ → ℂ := fun r θ => ((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), Fr r θ φ
  let Favg_θ : ℝ → ℝ → ℂ := fun r θ => ((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), Fθ r θ φ
  let F0 : ℝ → ℂ := fun r => (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..π, Favg r θ * (Real.sin θ : ℂ)
  let F0_r : ℝ → ℂ := fun r => (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..π, Favg_r r θ * (Real.sin θ : ℂ)
  let F1 : ℝ → ℝ → ℂ := fun r θ => Favg r θ - F0 r
  let F1_r : ℝ → ℝ → ℂ := fun r θ => Favg_r r θ - F0_r r
  let F1_θ : ℝ → ℝ → ℂ := fun r θ => Favg_θ r θ
  let F2 : ℝ → ℝ → ℝ → ℂ := fun r θ φ => F r θ φ - Favg r θ
  let F2_r : ℝ → ℝ → ℝ → ℂ := fun r θ φ => Fr r θ φ - Favg_r r θ
  let F2_θ : ℝ → ℝ → ℝ → ℂ := fun r θ φ => Fθ r θ φ - Favg_θ r θ
  let F2_φ : ℝ → ℝ → ℝ → ℂ := fun r θ φ => Fφ r θ φ
  -- Continuity of Favg, Favg_r, Favg_θ (via compact-box dominated continuity)
  have cont_avg : ∀ (G : ℝ → ℝ → ℝ → ℂ), Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2.1 p.2.2) →
      Continuous (fun p : ℝ × ℝ => ((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), G p.1 p.2 φ) :=
    fun G hG => (continuous_const : Continuous (fun _ : ℝ × ℝ => ((2 * π)⁻¹ : ℝ))).smul
      (continuous_intervalIntegral_prod_complex hG)
  have hFavg_c : Continuous (Function.uncurry Favg) := cont_avg F hF_c
  have hFavg_r_c : Continuous (Function.uncurry Favg_r) := cont_avg Fr hFr_c
  have hFavg_θ_c : Continuous (Function.uncurry Favg_θ) := cont_avg Fθ hFθ_c
  have hF0_c : Continuous F0 :=
    (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))).smul
      (continuous_intervalIntegral_of_continuous (G := fun r θ => Favg r θ * (Real.sin θ : ℂ))
        (hFavg_c.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd))))
  have hF0_r_c : Continuous F0_r :=
    (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))).smul
      (continuous_intervalIntegral_of_continuous (G := fun r θ => Favg_r r θ * (Real.sin θ : ℂ))
        (hFavg_r_c.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd))))
  have hF1_c : Continuous (Function.uncurry F1) := hFavg_c.sub (hF0_c.comp continuous_fst)
  have hF1_r_c : Continuous (Function.uncurry F1_r) := hFavg_r_c.sub (hF0_r_c.comp continuous_fst)
  have hF2_c : Continuous (fun p : ℝ × (ℝ × ℝ) => F2 p.1 p.2.1 p.2.2) :=
    hF_c.sub (hFavg_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hF2_r_c : Continuous (fun p : ℝ × (ℝ × ℝ) => F2_r p.1 p.2.1 p.2.2) :=
    hFr_c.sub (hFavg_r_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hF2_θ_c : Continuous (fun p : ℝ × (ℝ × ℝ) => F2_θ p.1 p.2.1 p.2.2) :=
    hFθ_c.sub (hFavg_θ_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  -- Derivatives under the integral sign
  have hFavg_dr : ∀ r θ, HasDerivAt (fun t => Favg t θ) (Favg_r r θ) r := fun r θ =>
    ((hasDerivAt_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
      (G := fun t φ => F t θ φ) (G' := fun t φ => Fr t θ φ)
      (hF_c.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      (hFr_c.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      (fun t φ => hF_dr t θ φ) r).const_smul ((2 * π)⁻¹ : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hFavg_dθ : ∀ r θ, HasDerivAt (fun t => Favg r t) (Favg_θ r θ) θ := fun r θ =>
    ((hasDerivAt_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
      (G := fun t φ => F r t φ) (G' := fun t φ => Fθ r t φ)
      (hF_c.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      (hFθ_c.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      (fun t φ => hF_dθ r t φ) θ).const_smul ((2 * π)⁻¹ : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hF0_dr : ∀ r, HasDerivAt F0 (F0_r r) r := fun r =>
    ((hasDerivAt_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
      (G := fun t θ => Favg t θ * (Real.sin θ : ℂ))
      (G' := fun t θ => Favg_r t θ * (Real.sin θ : ℂ))
      (hFavg_c.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)))
      (hFavg_r_c.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)))
      (fun t θ => (hFavg_dr t θ).mul_const _) r).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  -- Support vanishing for r ≥ R0
  have hsupp_F : ∀ r ≥ R0, ∀ θ φ, F r θ φ = 0 := fun r hr θ φ =>
    hsupp_f (sphVec r θ φ) (by rw [norm_sphVec _ _ _ (by linarith)]; linarith)
  have hsupp_Fr : ∀ r ≥ R0, ∀ θ φ, Fr r θ φ = 0 := fun r hr θ φ => by
    simp [Fr, hsupp_df (sphVec r θ φ) (by rw [norm_sphVec _ _ _ (by linarith)]; linarith)]
  have hsupp_Fθ : ∀ r ≥ R0, ∀ θ φ, Fθ r θ φ = 0 := fun r hr θ φ => by
    simp [Fθ, hsupp_df (sphVec r θ φ) (by rw [norm_sphVec _ _ _ (by linarith)]; linarith)]
  have hsupp_Fφ : ∀ r ≥ R0, ∀ θ φ, Fφ r θ φ = 0 := fun r hr θ φ => by
    simp [Fφ, hsupp_df (sphVec r θ φ) (by rw [norm_sphVec _ _ _ (by linarith)]; linarith)]
  have hsupp_Favg : ∀ r ≥ R0, ∀ θ, Favg r θ = 0 := fun r hr θ => by simp [Favg, hsupp_F r hr]
  have hsupp_Favg_r : ∀ r ≥ R0, ∀ θ, Favg_r r θ = 0 := fun r hr θ => by simp [Favg_r, hsupp_Fr r hr]
  have hsupp_Favg_θ : ∀ r ≥ R0, ∀ θ, Favg_θ r θ = 0 := fun r hr θ => by simp [Favg_θ, hsupp_Fθ r hr]
  have hsupp_F0 : ∀ r ≥ R0, F0 r = 0 := fun r hr => by simp [F0, hsupp_Favg r hr]
  have hsupp_F0_r : ∀ r ≥ R0, F0_r r = 0 := fun r hr => by simp [F0_r, hsupp_Favg_r r hr]
  -- Mean-zero properties
  have hmean_F2 : ∀ r θ, ∫ φ in (0 : ℝ)..(2 * π), F2 r θ φ = 0 := by
    intro r θ
    have hi : IntervalIntegrable (fun φ => F r θ φ) volume 0 (2 * π) :=
      (hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (2 * π)
    rw [show (fun φ => F2 r θ φ) = fun φ => F r θ φ - Favg r θ from rfl,
        intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
        sub_zero]
    dsimp only [Favg]
    rw [smul_smul, mul_inv_cancel₀ h2pi.ne', one_smul, sub_self]
  have hmean_F2r : ∀ r θ, ∫ φ in (0 : ℝ)..(2 * π), F2_r r θ φ = 0 := by
    intro r θ
    have hi : IntervalIntegrable (fun φ => Fr r θ φ) volume 0 (2 * π) :=
      (hFr_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (2 * π)
    rw [show (fun φ => F2_r r θ φ) = fun φ => Fr r θ φ - Favg_r r θ from rfl,
        intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
    dsimp only [Favg_r]
    rw [smul_smul, mul_inv_cancel₀ h2pi.ne', one_smul, sub_self]
  have hmean_F2θ : ∀ r θ, ∫ φ in (0 : ℝ)..(2 * π), F2_θ r θ φ = 0 := by
    intro r θ
    have hi : IntervalIntegrable (fun φ => Fθ r θ φ) volume 0 (2 * π) :=
      (hFθ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (2 * π)
    rw [show (fun φ => F2_θ r θ φ) = fun φ => Fθ r θ φ - Favg_θ r θ from rfl,
        intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
    dsimp only [Favg_θ]
    rw [smul_smul, mul_inv_cancel₀ h2pi.ne', one_smul, sub_self]
  have hmean_F1 : ∀ r, ∫ θ in (0 : ℝ)..π, F1 r θ * (Real.sin θ : ℂ) = 0 := by
    intro r
    have hi1 : IntervalIntegrable (fun θ => Favg r θ * (Real.sin θ : ℂ)) volume 0 π :=
      ((hFavg_c.comp (continuous_const.prodMk continuous_id)).mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
    have hi2 : IntervalIntegrable (fun θ => F0 r * (Real.sin θ : ℂ)) volume 0 π :=
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
    rw [show (fun θ => F1 r θ * (Real.sin θ : ℂ)) = fun θ => Favg r θ * (Real.sin θ : ℂ) - F0 r * (Real.sin θ : ℂ) by
          ext θ; simp [F1, sub_mul],
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, integral_sin, Real.cos_pi, Real.cos_zero]
    dsimp only [F0]; rw [Complex.real_smul]; push_cast; ring
  have hmean_F1r : ∀ r, ∫ θ in (0 : ℝ)..π, F1_r r θ * (Real.sin θ : ℂ) = 0 := by
    intro r
    have hi1 : IntervalIntegrable (fun θ => Favg_r r θ * (Real.sin θ : ℂ)) volume 0 π :=
      ((hFavg_r_c.comp (continuous_const.prodMk continuous_id)).mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
    have hi2 : IntervalIntegrable (fun θ => F0_r r * (Real.sin θ : ℂ)) volume 0 π :=
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
    rw [show (fun θ => F1_r r θ * (Real.sin θ : ℂ)) = fun θ => Favg_r r θ * (Real.sin θ : ℂ) - F0_r r * (Real.sin θ : ℂ) by
          ext θ; simp [F1_r, sub_mul],
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, integral_sin, Real.cos_pi, Real.cos_zero]
    dsimp only [F0_r]; rw [Complex.real_smul]; push_cast; ring
  -- Pointwise bounds on F1, F2, F2_φ
  have hb_F2 : ∀ r ≥ 0, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ, ‖F2 r θ φ‖ ≤ 2 * L * r * Real.sin θ := by
    intro r hr θ hθ φ
    have hrew : F2 r θ φ = ((2 * π)⁻¹ : ℝ) • ∫ ψ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ ψ) := by
      have hi : IntervalIntegrable (fun ψ => F r θ ψ) volume 0 (2 * π) :=
        (hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (2 * π)
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
          sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ h2pi.ne', one_smul]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le)]
    have hle : ‖∫ ψ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ ψ)‖ ≤ (2 * π) * (2 * L * r * Real.sin θ) := by
      calc ‖∫ ψ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ ψ)‖
          ≤ ∫ ψ in (0 : ℝ)..(2 * π), ‖F r θ φ - F r θ ψ‖ := intervalIntegral.norm_integral_le_integral_norm h2pi.le
        _ ≤ ∫ _ in (0 : ℝ)..(2 * π), (2 * L * r * Real.sin θ) := by
            refine intervalIntegral.integral_mono_on h2pi.le
              ((continuous_const.sub (hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).norm.intervalIntegrable 0 (2 * π))
              intervalIntegrable_const fun ψ _ => ?_
            calc ‖f (sphVec r θ φ) - f (sphVec r θ ψ)‖ ≤ L * ‖sphVec r θ φ - sphVec r θ ψ‖ := hlip _ _
              _ ≤ L * (2 * r * Real.sin θ) := mul_le_mul_of_nonneg_left (norm_sphVec_sub_φ r θ φ ψ hr hθ.1.le hθ.2.le) hL
              _ = 2 * L * r * Real.sin θ := by ring
        _ = (2 * π) * (2 * L * r * Real.sin θ) := by simp; ring
    have h1 : (2 * π)⁻¹ * ‖∫ ψ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ ψ)‖ ≤
        (2 * π)⁻¹ * ((2 * π) * (2 * L * r * Real.sin θ)) := by gcongr
    rwa [inv_mul_cancel_left₀ h2pi.ne'] at h1
  have hb_F2φ : ∀ r ≥ 0, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ, ‖F2_φ r θ φ‖ ≤ L * r * Real.sin θ := by
    intro r hr θ hθ φ
    calc ‖fderiv ℝ f (sphVec r θ φ) (eφVec r θ φ)‖ ≤ ‖fderiv ℝ f (sphVec r θ φ)‖ * ‖eφVec r θ φ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * (r * Real.sin θ) := by
          rw [norm_eφVec r θ φ hr hθ.1.le hθ.2.le]
          exact mul_le_mul_of_nonneg_right (hfd_le _) (mul_nonneg hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
      _ = L * r * Real.sin θ := by ring
  have hb_F1 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ‖F1 r θ‖ ≤ (2 * L) * r := by
    intro r hr θ _
    have hFavg_sub : ∀ θ', ‖Favg r θ - Favg r θ'‖ ≤ 2 * L * r := by
      intro θ'
      have hrew : Favg r θ - Favg r θ' = ((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ' φ) := by
        have hFi : ∀ θ₀, IntervalIntegrable (fun φ => F r θ₀ φ) volume 0 (2 * π) := fun θ₀ =>
          (hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (2 * π)
        rw [← smul_sub, ← intervalIntegral.integral_sub (hFi θ) (hFi θ')]
      rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le)]
      have hle : ‖∫ φ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ' φ)‖ ≤ (2 * π) * (2 * L * r) := by
        calc ‖∫ φ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ' φ)‖
            ≤ ∫ φ in (0 : ℝ)..(2 * π), ‖F r θ φ - F r θ' φ‖ := intervalIntegral.norm_integral_le_integral_norm h2pi.le
          _ ≤ ∫ _ in (0 : ℝ)..(2 * π), (2 * L * r) := by
              refine intervalIntegral.integral_mono_on h2pi.le
                (((hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub
                  (hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).norm.intervalIntegrable 0 (2 * π))
                intervalIntegrable_const fun φ _ => ?_
              have htri : ‖sphVec r θ φ - sphVec r θ' φ‖ ≤ 2 * r := by
                calc ‖sphVec r θ φ - sphVec r θ' φ‖ ≤ ‖sphVec r θ φ‖ + ‖sphVec r θ' φ‖ := norm_sub_le _ _
                  _ = r + r := by rw [norm_sphVec _ _ _ hr.1.le, norm_sphVec _ _ _ hr.1.le]
                  _ = 2 * r := by ring
              calc ‖f (sphVec r θ φ) - f (sphVec r θ' φ)‖ ≤ L * ‖sphVec r θ φ - sphVec r θ' φ‖ := hlip _ _
                _ ≤ L * (2 * r) := mul_le_mul_of_nonneg_left htri hL
                _ = 2 * L * r := by ring
          _ = (2 * π) * (2 * L * r) := by simp; ring
      have h1 : (2 * π)⁻¹ * ‖∫ φ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ' φ)‖ ≤ (2 * π)⁻¹ * ((2 * π) * (2 * L * r)) := by gcongr
      rwa [inv_mul_cancel_left₀ h2pi.ne'] at h1
    have hrew : F1 r θ = (1 / 2 : ℝ) • ∫ θ' in (0 : ℝ)..π, (Favg r θ - Favg r θ') * (Real.sin θ' : ℂ) := by
      have hi1 : IntervalIntegrable (fun θ' => Favg r θ * (Real.sin θ' : ℂ)) volume 0 π :=
        (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
      have hi2 : IntervalIntegrable (fun θ' => Favg r θ' * (Real.sin θ' : ℂ)) volume 0 π :=
        ((hFavg_c.comp (continuous_const.prodMk continuous_id)).mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
      have heq : (fun θ' => (Favg r θ - Favg r θ') * (Real.sin θ' : ℂ)) =
          fun θ' => Favg r θ * (Real.sin θ' : ℂ) - Favg r θ' * (Real.sin θ' : ℂ) := by ext θ'; ring
      rw [heq, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, integral_sin, Real.cos_pi, Real.cos_zero, smul_sub]
      dsimp only [F1, F0]; simp only [Complex.real_smul]; push_cast; ring
    rw [hrew, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hle : ‖∫ θ' in (0 : ℝ)..π, (Favg r θ - Favg r θ') * (Real.sin θ' : ℂ)‖ ≤ 2 * (2 * L * r) := by
      calc ‖∫ θ' in (0 : ℝ)..π, (Favg r θ - Favg r θ') * (Real.sin θ' : ℂ)‖
          ≤ ∫ θ' in (0 : ℝ)..π, ‖(Favg r θ - Favg r θ') * (Real.sin θ' : ℂ)‖ := intervalIntegral.norm_integral_le_integral_norm hpi.le
        _ ≤ ∫ θ' in (0 : ℝ)..π, (2 * L * r) * Real.sin θ' := by
            refine intervalIntegral.integral_mono_on hpi.le
              (((continuous_const.sub (hFavg_c.comp (continuous_const.prodMk continuous_id))).mul
                (Complex.continuous_ofReal.comp Real.continuous_sin)).norm.intervalIntegrable 0 π)
              ((continuous_const.mul Real.continuous_sin).intervalIntegrable 0 π) fun θ' hθ' => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 hθ'.2)]
            exact mul_le_mul_of_nonneg_right (hFavg_sub θ') (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 hθ'.2)
        _ = 2 * (2 * L * r) := by rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]; ring
    linarith
  -- Apply the three nonnegativity theorems!
  have hQ0 := radial_l0_gap hR0 hF0_c.continuousOn (fun r _ => hF0_dr r) hF0_r_c.continuousOn hsupp_F0
  have hQ1 := sph_piece1_nonneg hR0 (by positivity : 0 ≤ 2 * L) hF1_c hF1_r_c hFavg_θ_c
    (fun r θ => ((hFavg_dr r θ).sub (hF0_dr r)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    (fun r θ => by
      have h := (hFavg_dθ r θ).sub (hasDerivAt_const θ (F0 r))
      rw [sub_zero] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    hmean_F1 hb_F1
    (fun r hr θ => by simp [F1, hsupp_Favg r hr, hsupp_F0 r hr])
    (fun r hr θ => by simp [F1_r, hsupp_Favg_r r hr, hsupp_F0_r r hr])
    (fun r hr θ => by simp [hsupp_Favg_θ r hr])
  have hQ2 := sph_piece2_nonneg hR0 hL hF2_c hF2_r_c hF2_θ_c hFφ_c
    (fun r θ φ => ((hF_dr r θ φ).sub (hFavg_dr r θ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    (fun r θ φ => ((hF_dθ r θ φ).sub (hFavg_dθ r θ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    (fun r θ φ => by
      have h := (hF_dφ r θ φ).sub (hasDerivAt_const φ (Favg r θ))
      rw [sub_zero] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    (fun r θ => by
      have hsph2 : sphVec r θ (2 * π) = sphVec r θ 0 := by simp [sphVec, Real.cos_two_pi, Real.sin_two_pi]
      simp [F2, F, hsph2])
    hmean_F2 hb_F2 hb_F2φ
    (fun r hr θ φ => by simp [F2, hsupp_F r hr, hsupp_Favg r hr])
    (fun r hr θ φ => by simp [F2_r, hsupp_Fr r hr, hsupp_Favg_r r hr])
    (fun r hr θ φ => by simp [F2_θ, hsupp_Fθ r hr, hsupp_Favg_θ r hr])
    (fun r hr θ φ => by simp [hsupp_Fφ r hr])
  -- Convert the four 3D integrals to spherical coordinates and match Q0 + 2π * Q1 + Q2!
  have hi_f2 : Integrable (fun x : E3 => ‖f x‖ ^ 2) volume :=
    (hf.continuous.memLp_of_hasCompactSupport hcs).norm.integrable_sq
  have hi_grad : Integrable (fun x : E3 => ∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) volume := by
    refine integrable_finsetSum _ fun a _ => ?_
    have hc : Continuous (fun x : E3 => ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) :=
      ((hfd_cont.clm_apply continuous_const).norm.pow 2)
    have hsp : HasCompactSupport (fun x : E3 => ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact (hcs.fderiv ℝ).isCompact fun x hx => ?_
      refine subset_tsupport _ (Function.mem_support.mpr fun h0 => hx ?_)
      simp [h0]
    exact hc.integrable_of_hasCompactSupport hsp
  have hi_att : Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) volume := by
    refine integrable_of_spherical ?_
    have hsplit : Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) =
        (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) ∪
        (Set.Ici R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) := by
      ext ⟨r, θ, φ⟩; simp only [Set.mem_union, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · rintro ⟨hr, h2⟩; rcases lt_or_ge r R0 with hlt | hge
        · exact Or.inl ⟨⟨hr, hlt⟩, h2⟩
        · exact Or.inr ⟨hge, h2⟩
      · rintro (⟨⟨hr, _⟩, h2⟩ | ⟨hge, h2⟩)
        · exact ⟨hr, h2⟩
        · exact ⟨lt_of_lt_of_le hR0 hge, h2⟩
    rw [hsplit, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ × (ℝ × ℝ) => t.1 * Real.sin t.2.1 * ‖F t.1 t.2.1 t.2.2‖ ^ 2) :=
        (continuous_fst.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul (hF_c.norm.pow 2)
      have hi_c : IntegrableOn (fun t : ℝ × (ℝ × ℝ) => t.1 * Real.sin t.2.1 * ‖F t.1 t.2.1 t.2.2‖ ^ 2)
          (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) volume :=
        (hc.continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
      refine hi_c.congr_fun (fun t ht => ?_) (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
      dsimp only; rw [smul_eq_mul, norm_sphVec _ _ _ ht.1.1.le]; have := ht.1.1.ne'; field_simp; rfl
    · exact (integrableOn_zero (μ := volume)).congr_fun (fun t ht => by
        dsimp only; rw [smul_eq_mul, show f (sphVec t.1 t.2.1 t.2.2) = 0 from hsupp_F t.1 ht.1 t.2.1 t.2.2]; simp)
        (measurableSet_Ici.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have hi_ov : Integrable (fun x : E3 => star (u1 x) * f x) volume :=
    ((Complex.continuous_conj.comp (by unfold u1; fun_prop)).mul hf.continuous).integrable_of_hasCompactSupport hcs.mul_left
  -- Helper: spherical inner2 u1 f = 4 * sqrt π * ∫ r in Ioi 0, r^2 * exp(-r) * F0 r
  have hov_eq : inner2 u1 f = 4 * (Real.sqrt π : ℂ) *
      ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r := by
    unfold inner2
    rw [integral_eq_spherical hi_ov]
    have h1 : ∀ r ∈ Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) • (star (u1 (sphVec r θ φ)) * F r θ φ)) =
        (4 * (Real.sqrt π : ℂ)) * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r) := by
      intro r hr
      have hinner : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
          (∫ φ in Set.Ioo (0 : ℝ) (2 * π), (r ^ 2 * Real.sin θ) • (star (u1 (sphVec r θ φ)) * F r θ φ)) =
          ((2 * π * r ^ 2 * Real.sqrt (1 / π) * Real.exp (-r) : ℝ) : ℂ) * (Favg r θ * (Real.sin θ : ℂ)) := by
        intro θ _
        have heq : ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * π),
            (r ^ 2 * Real.sin θ) • (star (u1 (sphVec r θ φ)) * F r θ φ) =
            ((r ^ 2 * Real.sqrt (1 / π) * Real.exp (-r) * Real.sin θ : ℝ) : ℂ) * F r θ φ := fun φ _ => by
          rw [Complex.real_smul]; simp only [u1, Complex.star_def, Complex.conj_ofReal, norm_sphVec _ _ _ hr.le]
          push_cast; ring
        rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le]
        dsimp only [Favg]; rw [Complex.real_smul]
        have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp
      rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]
      dsimp only [F0]; rw [Complex.real_smul]
      have hrt : π * Real.sqrt (1 / π) = Real.sqrt π := by
        rw [one_div, Real.sqrt_inv]
        nth_rw 1 [← Real.mul_self_sqrt hpi.le]
        rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpi).ne', mul_one]
      have hrtC : (π : ℂ) * (Real.sqrt (1 / π) : ℂ) = (Real.sqrt π : ℂ) := by exact_mod_cast hrt
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one]
      linear_combination 2 * (r : ℂ) ^ 2 * (Real.exp (-r) : ℂ) * (∫ θ in (0 : ℝ)..π, Favg r θ * (Real.sin θ : ℂ)) * hrtC
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul]
  -- Convert the three real 3D integrals to r-integrals over 0..R0 via Pythagoras
  have hpyth_sph : ∀ (G : ℝ → ℝ → ℝ → ℂ) (Gavg : ℝ → ℝ → ℂ) (G0 : ℝ → ℂ) (G1 : ℝ → ℝ → ℂ) (G2 : ℝ → ℝ → ℝ → ℂ),
      Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2.1 p.2.2) →
      Continuous (Function.uncurry Gavg) → Continuous G0 →
      (∀ r θ φ, G r θ φ = Gavg r θ + G2 r θ φ) →
      (∀ r θ, Gavg r θ = G0 r + G1 r θ) →
      (∀ r θ, ∫ φ in (0 : ℝ)..(2 * π), G2 r θ φ = 0) →
      (∀ r, ∫ θ in (0 : ℝ)..π, G1 r θ * (Real.sin θ : ℂ) = 0) →
      ∀ r, (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖G r θ φ‖ ^ 2) =
        4 * π * ‖G0 r‖ ^ 2 +
        2 * π * (∫ θ in (0 : ℝ)..π, Real.sin θ * ‖G1 r θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖G2 r θ φ‖ ^ 2) := by
    intro G Gavg G0 G1 G2 hG hGavg hG0 hsp2 hsp1 hm2 hm1 r
    have hG2_c : Continuous (fun p : ℝ × (ℝ × ℝ) => G2 p.1 p.2.1 p.2.2) := by
      have : (fun p : ℝ × (ℝ × ℝ) => G2 p.1 p.2.1 p.2.2) =
          fun p => G p.1 p.2.1 p.2.2 - Gavg p.1 p.2.1 := by ext p; rw [hsp2]; ring
      rw [this]; exact hG.sub (hGavg.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have hG1_c : Continuous (Function.uncurry G1) := by
      have : Function.uncurry G1 = fun p : ℝ × ℝ => Gavg p.1 p.2 - G0 p.1 := by ext ⟨a, b⟩; dsimp; rw [hsp1]; ring
      rw [this]; exact hGavg.sub (hG0.comp continuous_fst)
    have hphi : ∀ θ, (∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖G r θ φ‖ ^ 2) =
        2 * π * (Real.sin θ * ‖Gavg r θ‖ ^ 2) + ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖G2 r θ φ‖ ^ 2 := by
      intro θ
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hp := pythagoras_interval (w := fun _ => (1 : ℝ)) (A := fun φ => G2 r θ φ) (a := (0 : ℝ)) (b := 2 * π) (Gavg r θ)
        continuousOn_const
        (hG2_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        (by simpa using hm2 r θ)
      simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hp
      have heq : (fun φ => ‖G r θ φ‖ ^ 2) = fun φ => ‖Gavg r θ + G2 r θ φ‖ ^ 2 := by ext φ; rw [hsp2]
      rw [heq, hp]; ring
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]
    simp_rw [hphi]
    have hi1 : IntervalIntegrable (fun θ => 2 * π * (Real.sin θ * ‖Gavg r θ‖ ^ 2)) volume 0 π :=
      (continuous_const.mul (Real.continuous_sin.mul ((hGavg.comp (continuous_const.prodMk continuous_id)).norm.pow 2))).intervalIntegrable 0 π
    have hi2 : IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖G2 r θ φ‖ ^ 2) volume 0 π := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
        (G := fun θ φ => ((Real.sin θ * ‖G2 r θ φ‖ ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp continuous_fst).mul
          ((hG2_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2)))
      have hCr : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖G2 r θ φ‖ ^ 2) := by
        convert Complex.continuous_re.comp hC using 1
        ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact hCr.intervalIntegrable 0 π
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    have hpθ := pythagoras_interval (w := Real.sin) (A := fun θ => G1 r θ) (a := (0 : ℝ)) (b := π) (G0 r)
      Real.continuous_sin.continuousOn
      (hG1_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      (by simpa [mul_comm] using hm1 r)
    rw [integral_sin, Real.cos_pi, Real.cos_zero] at hpθ
    have heqθ : (fun θ => Real.sin θ * ‖Gavg r θ‖ ^ 2) = fun θ => Real.sin θ * ‖G0 r + G1 r θ‖ ^ 2 := by ext θ; rw [hsp1]
    rw [heqθ, hpθ]; ring
  -- Also simpler 1-step Pythagoras for Fθ (since Fθ = F1_θ + F2_θ)
  have hpyth_Fθ : ∀ r, (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖Fθ r θ φ‖ ^ 2) =
      2 * π * (∫ θ in (0 : ℝ)..π, Real.sin θ * ‖F1_θ r θ‖ ^ 2) +
      (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_θ r θ φ‖ ^ 2) := by
    intro r
    have hphi : ∀ θ, (∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖Fθ r θ φ‖ ^ 2) =
        2 * π * (Real.sin θ * ‖F1_θ r θ‖ ^ 2) + ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_θ r θ φ‖ ^ 2 := by
      intro θ
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hp := pythagoras_interval (w := fun _ => (1 : ℝ)) (A := fun φ => F2_θ r θ φ) (a := (0 : ℝ)) (b := 2 * π) (F1_θ r θ)
        continuousOn_const
        (hF2_θ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        (by simpa using hmean_F2θ r θ)
      simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hp
      have heq : (fun φ => ‖Fθ r θ φ‖ ^ 2) = fun φ => ‖F1_θ r θ + F2_θ r θ φ‖ ^ 2 := by ext φ; simp [F1_θ, F2_θ]
      rw [heq, hp]; ring
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]
    simp_rw [hphi]
    have hi1 : IntervalIntegrable (fun θ => 2 * π * (Real.sin θ * ‖F1_θ r θ‖ ^ 2)) volume 0 π :=
      (continuous_const.mul (Real.continuous_sin.mul ((hFavg_θ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))).intervalIntegrable 0 π
    have hi2 : IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_θ r θ φ‖ ^ 2) volume 0 π := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
        (G := fun θ φ => ((Real.sin θ * ‖F2_θ r θ φ‖ ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp continuous_fst).mul
          ((hF2_θ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2)))
      have hCr : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_θ r θ φ‖ ^ 2) := by
        convert Complex.continuous_re.comp hC using 1
        ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact hCr.intervalIntegrable 0 π
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  -- Combine the 3 real 3D integrals into ONE spherical integral!
  have hi_comb : Integrable (fun x : E3 =>
      (1 / 2 : ℝ) * (∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) -
      (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2 + (1 / 8 : ℝ) * ‖f x‖ ^ 2) volume :=
    ((hi_grad.const_mul (1 / 2 : ℝ)).sub hi_att).add (hi_f2.const_mul (1 / 8 : ℝ))
  have h3D_eq : (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) -
      (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) + (1 / 8 : ℝ) * (∫ x : E3, ‖f x‖ ^ 2) =
      ∫ r in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) •
          ((1 / 2 : ℝ) * (∑ a : Fin 3, ‖fderiv ℝ f (sphVec r θ φ) (EuclideanSpace.single a 1)‖ ^ 2) -
           (1 : ℝ) / ‖sphVec r θ φ‖ * ‖f (sphVec r θ φ)‖ ^ 2 + (1 / 8 : ℝ) * ‖f (sphVec r θ φ)‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hi_grad.const_mul (1 / 2 : ℝ)) hi_att,
        ← integral_add ((hi_grad.const_mul (1 / 2 : ℝ)).sub' hi_att) (hi_f2.const_mul (1 / 8 : ℝ))]
    exact integral_eq_spherical hi_comb
  -- Evaluate the inner (θ, φ) integral at each r > 0!
  have hinner_r : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) •
          ((1 / 2 : ℝ) * (∑ a : Fin 3, ‖fderiv ℝ f (sphVec r θ φ) (EuclideanSpace.single a 1)‖ ^ 2) -
           (1 : ℝ) / ‖sphVec r θ φ‖ * ‖f (sphVec r θ φ)‖ ^ 2 + (1 / 8 : ℝ) * ‖f (sphVec r θ φ)‖ ^ 2)) =
      4 * π * ((1 / 2 : ℝ) * r ^ 2 * ‖F0_r r‖ ^ 2 - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * r ^ 2 * ‖F0 r‖ ^ 2) +
      2 * π * (∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) +
      (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) := by
    intro r hr
    have hrp : 0 < r := hr; have hrne := hrp.ne'
    have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) •
          ((1 / 2 : ℝ) * (∑ a : Fin 3, ‖fderiv ℝ f (sphVec r θ φ) (EuclideanSpace.single a 1)‖ ^ 2) -
           (1 : ℝ) / ‖sphVec r θ φ‖ * ‖f (sphVec r θ φ)‖ ^ 2 + (1 / 8 : ℝ) * ‖f (sphVec r θ φ)‖ ^ 2) =
        ((1 / 2 : ℝ) * r ^ 2) * (Real.sin θ * ‖Fr r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (Real.sin θ * ‖Fθ r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) +
        ((1 / 8 : ℝ) * r ^ 2 - r) * (Real.sin θ * ‖F r θ φ‖ ^ 2) := by
      intro θ hθ φ _
      have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2; have hsne := hsp.ne'
      rw [smul_eq_mul, norm_sphVec _ _ _ hrp.le, spherical_grad_norm_sq hrp hθ.1 hθ.2]
      change (r ^ 2 * Real.sin θ) * ((1 / 2 : ℝ) * (‖Fr r θ φ‖ ^ 2 + ‖Fθ r θ φ‖ ^ 2 / r ^ 2 +
          ‖F2_φ r θ φ‖ ^ 2 / (r ^ 2 * Real.sin θ ^ 2)) - 1 / r * ‖F r θ φ‖ ^ 2 + (1 / 8 : ℝ) * ‖F r θ φ‖ ^ 2) = _
      field_simp; ring
    have hθ_rew : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
        (∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) •
            ((1 / 2 : ℝ) * (∑ a : Fin 3, ‖fderiv ℝ f (sphVec r θ φ) (EuclideanSpace.single a 1)‖ ^ 2) -
             (1 : ℝ) / ‖sphVec r θ φ‖ * ‖f (sphVec r θ φ)‖ ^ 2 + (1 / 8 : ℝ) * ‖f (sphVec r θ φ)‖ ^ 2)) =
        ((1 / 2 : ℝ) * r ^ 2) * (∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖Fr r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖Fθ r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ φ in Set.Ioo (0 : ℝ) (2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) +
        ((1 / 8 : ℝ) * r ^ 2 - r) * (∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖F r θ φ‖ ^ 2) := by
      intro θ hθ
      rw [setIntegral_congr_fun measurableSet_Ioo (hpt θ hθ)]
      have iFr : IntegrableOn (fun φ => Real.sin θ * ‖Fr r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hFr_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have iFθ : IntegrableOn (fun φ => Real.sin θ * ‖Fθ r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hFθ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have iFφ : IntegrableOn (fun φ => ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 (2 * π)) :=
        ((((hFφ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have iF : IntegrableOn (fun φ => Real.sin θ * ‖F r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [integral_add (((iFr.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (iFθ.const_mul (1 / 2 : ℝ))).fun_add (iFφ.const_mul (1 / 2 : ℝ))) (iF.const_mul ((1 / 8 : ℝ) * r ^ 2 - r)),
          integral_add ((iFr.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (iFθ.const_mul (1 / 2 : ℝ))) (iFφ.const_mul (1 / 2 : ℝ)),
          integral_add (iFr.const_mul ((1 / 2 : ℝ) * r ^ 2)) (iFθ.const_mul (1 / 2 : ℝ))]
      simp_rw [integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hθ_rew]
    -- Integrability in θ on Ioo 0 π of the four terms
    have hcont_I : ∀ (G : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => G p.1 p.2) →
        IntegrableOn (fun θ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π), G θ φ) (Set.Ioo 0 π) := fun G hG => by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
        (G := fun θ φ => ((G θ φ : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hG)
      have hCr : Continuous (fun θ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π), G θ φ) := by
        convert Complex.continuous_re.comp hC using 1
        ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re,
          intervalIntegral.integral_of_le h2pi.le, integral_Ioc_eq_integral_Ioo]
      exact (hCr.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have i1 := hcont_I (fun θ φ => Real.sin θ * ‖Fr r θ φ‖ ^ 2)
      ((Real.continuous_sin.comp continuous_fst).mul ((hFr_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
    have i2 := hcont_I (fun θ φ => Real.sin θ * ‖Fθ r θ φ‖ ^ 2)
      ((Real.continuous_sin.comp continuous_fst).mul ((hFθ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
    have i4 := hcont_I (fun θ φ => Real.sin θ * ‖F r θ φ‖ ^ 2)
      ((Real.continuous_sin.comp continuous_fst).mul ((hF_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
    have i3 : IntegrableOn (fun θ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
        (G := fun θ φ => ((‖F2_φ r θ φ‖ ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp ((hFφ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
      have hCr : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2) := by
        convert Complex.continuous_re.comp hC using 1
        ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      have hc : ContinuousOn (fun θ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) :=
        (hCr.continuousOn.div Real.continuous_sin.continuousOn
          (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).congr fun θ _ => by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_div]; rfl
      refine (integrableOn_const (C := (2 * π) * (L * r) ^ 2) measure_Ioo_lt_top.ne).mono'
        (hc.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le,
          Real.norm_of_nonneg (intervalIntegral.integral_nonneg h2pi.le fun φ _ => by positivity)]
      have hle : ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤ ∫ _ in (0 : ℝ)..(2 * π), (L * r) ^ 2 := by
        refine intervalIntegral.integral_mono_on h2pi.le
          ((((hFφ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).intervalIntegrable 0 (2 * π))
          intervalIntegrable_const fun φ _ => ?_
        have h1 : ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r) ^ 2 * Real.sin θ ^ 2 := by
          calc ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb_F2φ r hrp.le θ hθ φ) 2
            _ = (L * r) ^ 2 * Real.sin θ ^ 2 := by ring
        have h2 : ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤ (L * r) ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
        exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ))
      simpa using hle
    rw [integral_add (((i1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (i2.const_mul (1 / 2 : ℝ))).fun_add (i3.const_mul (1 / 2 : ℝ))) (i4.const_mul ((1 / 8 : ℝ) * r ^ 2 - r)),
        integral_add ((i1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (i2.const_mul (1 / 2 : ℝ))) (i3.const_mul (1 / 2 : ℝ)),
        integral_add (i1.const_mul ((1 / 2 : ℝ) * r ^ 2)) (i2.const_mul (1 / 2 : ℝ)),
        integral_const_mul ((1 / 2 : ℝ) * r ^ 2), integral_const_mul (1 / 2 : ℝ),
        integral_const_mul (1 / 2 : ℝ), integral_const_mul ((1 / 8 : ℝ) * r ^ 2 - r)]
    rw [hpyth_sph Fr Favg_r F0_r F1_r F2_r hFr_c hFavg_r_c hF0_r_c (fun _ _ _ => by simp [F2_r]) (fun _ _ => by simp [F1_r]) hmean_F2r hmean_F1r r,
        hpyth_Fθ r,
        hpyth_sph F Favg F0 F1 F2 hF_c hFavg_c hF0_c (fun _ _ _ => by simp [F2]) (fun _ _ => by simp [F1]) hmean_F2 hmean_F1 r]
    -- Recombine the F1 θ-integrals and F2 (θ, φ)-integrals!
    have hF1_comb : ((1 / 2 : ℝ) * r ^ 2) * (∫ θ in (0 : ℝ)..π, Real.sin θ * ‖F1_r r θ‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..π, Real.sin θ * ‖F1_θ r θ‖ ^ 2) +
        ((1 / 8 : ℝ) * r ^ 2 - r) * (∫ θ in (0 : ℝ)..π, Real.sin θ * ‖F1 r θ‖ ^ 2) =
        ∫ θ in (0 : ℝ)..π, (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ) := by
      have j1 : IntervalIntegrable (fun θ => Real.sin θ * ‖F1_r r θ‖ ^ 2) volume 0 π :=
        (Real.continuous_sin.mul ((hF1_r_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2)).intervalIntegrable 0 π
      have j2 : IntervalIntegrable (fun θ => Real.sin θ * ‖F1_θ r θ‖ ^ 2) volume 0 π :=
        (Real.continuous_sin.mul ((hFavg_θ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2)).intervalIntegrable 0 π
      have j3 : IntervalIntegrable (fun θ => Real.sin θ * ‖F1 r θ‖ ^ 2) volume 0 π :=
        (Real.continuous_sin.mul ((hF1_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2)).intervalIntegrable 0 π
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (j1.const_mul ((1 / 2 : ℝ) * r ^ 2)) (j2.const_mul (1 / 2 : ℝ)),
          ← intervalIntegral.integral_add ((j1.const_mul ((1 / 2 : ℝ) * r ^ 2)).add (j2.const_mul (1 / 2 : ℝ))) (j3.const_mul ((1 / 8 : ℝ) * r ^ 2 - r))]
      refine intervalIntegral.integral_congr fun θ _ => ?_; ring
    have hF2_comb : ((1 / 2 : ℝ) * r ^ 2) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_r r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_θ r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) +
        ((1 / 8 : ℝ) * r ^ 2 - r) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2 r θ φ‖ ^ 2) =
        ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
          (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
            (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
            (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) := by
      have k1 := hcont_I (fun θ φ => Real.sin θ * ‖F2_r r θ φ‖ ^ 2)
        ((Real.continuous_sin.comp continuous_fst).mul ((hF2_r_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
      have k2 := hcont_I (fun θ φ => Real.sin θ * ‖F2_θ r θ φ‖ ^ 2)
        ((Real.continuous_sin.comp continuous_fst).mul ((hF2_θ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
      have k4 := hcont_I (fun θ φ => Real.sin θ * ‖F2 r θ φ‖ ^ 2)
        ((Real.continuous_sin.comp continuous_fst).mul ((hF2_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
      simp_rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo,
               intervalIntegral.integral_of_le h2pi.le, integral_Ioc_eq_integral_Ioo]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (k1.const_mul ((1 / 2 : ℝ) * r ^ 2)) (k2.const_mul (1 / 2 : ℝ)),
          ← integral_add ((k1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (k2.const_mul (1 / 2 : ℝ))) (i3.const_mul (1 / 2 : ℝ)),
          ← integral_add (((k1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (k2.const_mul (1 / 2 : ℝ))).fun_add (i3.const_mul (1 / 2 : ℝ))) (k4.const_mul ((1 / 8 : ℝ) * r ^ 2 - r))]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      have m1 : IntegrableOn (fun φ => Real.sin θ * ‖F2_r r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hF2_r_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have m2 : IntegrableOn (fun φ => Real.sin θ * ‖F2_θ r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hF2_θ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have m3 : IntegrableOn (fun φ => ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 (2 * π)) :=
        ((((hFφ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have m4 : IntegrableOn (fun φ => Real.sin θ * ‖F2 r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hF2_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (m1.const_mul ((1 / 2 : ℝ) * r ^ 2)) (m2.const_mul (1 / 2 : ℝ)),
          ← integral_add ((m1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (m2.const_mul (1 / 2 : ℝ))) (m3.const_mul (1 / 2 : ℝ)),
          ← integral_add (((m1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (m2.const_mul (1 / 2 : ℝ))).fun_add (m3.const_mul (1 / 2 : ℝ))) (m4.const_mul ((1 / 8 : ℝ) * r ^ 2 - r))]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_; ring
    linear_combination 2 * π * hF1_comb + hF2_comb
  -- Now integrate hinner_r over r ∈ Ioi 0 (splits into 3 integrals over 0..R0)!
  have hi_r0 : IntegrableOn (fun r => 4 * π * ((1 / 2 : ℝ) * r ^ 2 * ‖F0_r r‖ ^ 2 - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * r ^ 2 * ‖F0 r‖ ^ 2)) (Set.Ioi 0) := by
    have hc : Continuous (fun r => 4 * π * ((1 / 2 : ℝ) * r ^ 2 * ‖F0_r r‖ ^ 2 - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * r ^ 2 * ‖F0 r‖ ^ 2)) := by
      have c1 : Continuous (fun r => ‖F0_r r‖ ^ 2) := hF0_r_c.norm.pow 2
      have c2 : Continuous (fun r => ‖F0 r‖ ^ 2) := hF0_c.norm.pow 2
      fun_prop
    rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
    exact ⟨(hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
      (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le, hsupp_F0_r r hr.le]) measurableSet_Ioi⟩
  have hi_r1 : IntegrableOn (fun r => 2 * π * (∫ θ in (0 : ℝ)..π,
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ))) (Set.Ioi 0) := by
    have hcontB : Continuous (fun p : ℝ × ℝ =>
        (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F1_r p.1 p.2‖ ^ 2 + ‖F1_θ p.1 p.2‖ ^ 2) - p.1 * ‖F1 p.1 p.2‖ ^ 2 +
          (1 / 8 : ℝ) * p.1 ^ 2 * ‖F1 p.1 p.2‖ ^ 2) * Real.sin p.2)) := by
      have c1 : Continuous (fun p : ℝ × ℝ => ‖F1_r p.1 p.2‖ ^ 2) := hF1_r_c.norm.pow 2
      have c2 : Continuous (fun p : ℝ × ℝ => ‖F1_θ p.1 p.2‖ ^ 2) := hFavg_θ_c.norm.pow 2
      have c3 : Continuous (fun p : ℝ × ℝ => ‖F1 p.1 p.2‖ ^ 2) := hF1_c.norm.pow 2
      fun_prop
    have hcI : Continuous (fun r => ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
        (G := fun r θ => (((((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ : ℝ) : ℂ)))
        (Complex.continuous_ofReal.comp hcontB)
      convert Complex.continuous_re.comp hC using 1
      ext r; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
    exact ⟨((hcI.const_mul _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
      (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by
        simp [F1, F1_r, F1_θ, hsupp_Favg r hr.le, hsupp_F0 r hr.le, hsupp_Favg_r r hr.le, hsupp_F0_r r hr.le, hsupp_Favg_θ r hr.le]) measurableSet_Ioi⟩
  have hi_r2 : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
        (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) (Set.Ioi 0) := by
    -- Same integrability via triple integral on (0, R0) × (0, π) × (0, 2π) and zero on Ioi R0!
    rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have htri : Integrable (fun p : ℝ × (ℝ × ℝ) =>
          (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
            p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1 +
            (1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)))
          ((volume.restrict (Set.Ioo (0 : ℝ) R0)).prod
            ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π))))) := by
        rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
        have hfin : volume (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioo_lt_top (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
        have hcA : Continuous (fun p : ℝ × (ℝ × ℝ) =>
            ((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
             p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1) := by
          have c1 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2) := hF2_r_c.norm.pow 2
          have c2 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) := hF2_θ_c.norm.pow 2
          have c3 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) := hF2_c.norm.pow 2
          fun_prop
        obtain ⟨BA, hBA⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
          (hcA.continuousOn (s := Set.Icc (0 : ℝ) R0 ×ˢ (Set.Icc (0 : ℝ) π ×ˢ Set.Icc (0 : ℝ) (2 * π))))
        have hcAll : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
            (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
              p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1 +
              (1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)))
            (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) :=
          hcA.continuousOn.add (continuousOn_const.mul ((hFφ_c.norm.pow 2).continuousOn.div
            (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn
            (fun p hp => (Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2).ne')))
        refine (integrableOn_const hfin.ne (C := max BA 0 + (1 / 2 : ℝ) * (L * R0) ^ 2)).mono'
          (hcAll.aestronglyMeasurable (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))] with p hp
        have hsp := Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2
        have hA := (hBA p ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨⟨hp.2.1.1.le, hp.2.1.2.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.le⟩⟩⟩).trans (le_max_left BA 0)
        have hB : ‖(1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)‖ ≤ (1 / 2 : ℝ) * (L * R0) ^ 2 := by
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 ≤ (L * p.1) ^ 2 * Real.sin p.2.1 ^ 2 := by
            calc ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 ≤ (L * p.1 * Real.sin p.2.1) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hb_F2φ p.1 hp.1.1.le p.2.1 hp.2.1 p.2.2) 2
              _ = (L * p.1) ^ 2 * Real.sin p.2.1 ^ 2 := by ring
          have h2 : ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1 ≤ (L * p.1) ^ 2 * Real.sin p.2.1 := by rw [div_le_iff₀ hsp]; linarith
          have h3 : (L * p.1) ^ 2 * Real.sin p.2.1 ≤ (L * R0) ^ 2 := by
            have hLp : 0 ≤ L * p.1 := mul_nonneg hL hp.1.1.le
            have hleR : L * p.1 ≤ L * R0 := mul_le_mul_of_nonneg_left hp.1.2.le hL
            calc (L * p.1) ^ 2 * Real.sin p.2.1 ≤ (L * p.1) ^ 2 * 1 := by gcongr; exact Real.sin_le_one _
              _ = (L * p.1) ^ 2 := mul_one _
              _ ≤ (L * R0) ^ 2 := pow_le_pow_left₀ hLp hleR 2
          linarith
        exact (norm_add_le _ _).trans (add_le_add hA hB)
      have hioo : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
          (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
            (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
            (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) (Set.Ioo 0 R0) := by
        refine htri.integral_prod_left.congr ?_
        filter_upwards [htri.prod_right_ae] with r hr
        rw [integral_prod _ hr]
        simp_rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le h2pi.le, integral_Ioc_eq_integral_Ioo]
      exact hioo.congr_set_ae Ioo_ae_eq_Ioc.symm
    · exact (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by
        simp [F2, F2_r, F2_θ, F2_φ, hsupp_F r hr.le, hsupp_Favg r hr.le, hsupp_Fr r hr.le, hsupp_Favg_r r hr.le,
              hsupp_Fθ r hr.le, hsupp_Favg_θ r hr.le, hsupp_Fφ r hr.le]) measurableSet_Ioi
  -- Rewrite the three Ioi 0 integrals to match hQ0, hQ1, hQ2!
  have h0_eq : (∫ r in Set.Ioi (0 : ℝ), 4 * π * ((1 / 2 : ℝ) * r ^ 2 * ‖F0_r r‖ ^ 2 - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * r ^ 2 * ‖F0 r‖ ^ 2)) =
      4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0_r r‖ ^ 2) -
        (∫ r in Set.Ioi (0 : ℝ), r * ‖F0 r‖ ^ 2) + (1 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0 r‖ ^ 2)) := by
    have j1 : IntegrableOn (fun r => r ^ 2 * ‖F0_r r‖ ^ 2) (Set.Ioi 0) := by
      rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
      exact ⟨(((continuous_pow 2).mul (hF0_r_c.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
        (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0_r r hr.le]) measurableSet_Ioi⟩
    have j2 : IntegrableOn (fun r => r * ‖F0 r‖ ^ 2) (Set.Ioi 0) := by
      rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
      exact ⟨((continuous_id.mul (hF0_c.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
        (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le]) measurableSet_Ioi⟩
    have j3 : IntegrableOn (fun r => r ^ 2 * ‖F0 r‖ ^ 2) (Set.Ioi 0) := by
      rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
      exact ⟨(((continuous_pow 2).mul (hF0_c.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
        (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le]) measurableSet_Ioi⟩
    rw [integral_const_mul]
    have hsplit : (fun r => (1 / 2 : ℝ) * r ^ 2 * ‖F0_r r‖ ^ 2 - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * r ^ 2 * ‖F0 r‖ ^ 2) =
        (fun r => (1 / 2 : ℝ) * (r ^ 2 * ‖F0_r r‖ ^ 2) - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * (r ^ 2 * ‖F0 r‖ ^ 2)) := by ext r; ring
    rw [hsplit, integral_add ((j1.const_mul (1 / 2 : ℝ)).sub' j2) (j3.const_mul (1 / 8 : ℝ)),
        integral_sub (j1.const_mul (1 / 2 : ℝ)) j2, integral_const_mul, integral_const_mul]
  have h1_eq : (∫ r in Set.Ioi (0 : ℝ), 2 * π * (∫ θ in (0 : ℝ)..π,
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ))) =
      2 * π * (∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) := by
    have hi_r1' : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) (Set.Ioi 0) :=
      (hi_r1.const_mul (2 * π)⁻¹).congr (Eventually.of_forall fun r => by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ h2pi.ne', one_mul])
    rw [integral_const_mul, intervalIntegral.integral_of_le hR0.le, (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hi_r1'.mono_set Set.Ioc_subset_Ioi_self)
          (hi_r1'.mono_set (Set.Ioi_subset_Ioi hR0.le))]
    have hz : ∫ r in Set.Ioi R0, ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) fun r hr => by
        simp [F1, F1_r, F1_θ, hsupp_Favg r hr.le, hsupp_F0 r hr.le, hsupp_Favg_r r hr.le, hsupp_F0_r r hr.le, hsupp_Favg_θ r hr.le],
        integral_zero]
    rw [hz, add_zero]
  have h2_eq : (∫ r in Set.Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
        (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) =
      ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) := by
    rw [intervalIntegral.integral_of_le hR0.le, (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hi_r2.mono_set Set.Ioc_subset_Ioi_self) (hi_r2.mono_set (Set.Ioi_subset_Ioi hR0.le))]
    have hz : ∫ r in Set.Ioi R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) fun r hr => by
        simp [F2, F2_r, F2_θ, F2_φ, hsupp_F r hr.le, hsupp_Favg r hr.le, hsupp_Fr r hr.le, hsupp_Favg_r r hr.le,
              hsupp_Fθ r hr.le, hsupp_Favg_θ r hr.le, hsupp_Fφ r hr.le],
        integral_zero]
    rw [hz, add_zero]
  have hQ1' : 0 ≤ ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π,
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ) := hQ1
  have hQ2' : 0 ≤ ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
        (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) := hQ2
  have hQ0_rw : 0 ≤ 4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0_r r‖ ^ 2) -
      (∫ r in Set.Ioi (0 : ℝ), r * ‖F0 r‖ ^ 2) + (1 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0 r‖ ^ 2)) +
      (3 / 8 : ℝ) * ‖inner2 u1 f‖ ^ 2 := by
    rw [hov_eq]; exact hQ0
  have hAng_rw : 0 ≤ (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) -
      (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) + (1 / 8 : ℝ) * (∫ x : E3, ‖f x‖ ^ 2) -
      4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0_r r‖ ^ 2) -
        (∫ r in Set.Ioi (0 : ℝ), r * ‖F0 r‖ ^ 2) + (1 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0 r‖ ^ 2)) := by
    rw [h3D_eq, setIntegral_congr_fun measurableSet_Ioi hinner_r,
        integral_add (hi_r0.fun_add hi_r1) hi_r2, integral_add hi_r0 hi_r1, h0_eq, h1_eq, h2_eq]
    linarith [mul_nonneg h2pi.le hQ1', hQ2']
  exact ⟨hAng_rw, hQ0_rw, hF0_c, ⟨R0, hR0, hsupp_F0⟩⟩

private lemma gap_smooth_compact {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    0 ≤ (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) -
        (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (1 / 8 : ℝ) * (∫ x : E3, ‖f x‖ ^ 2) +
        (3 / 8 : ℝ) * ‖inner2 u1 f‖ ^ 2 := by
  have h := gap_smooth_compact_core hf hcs
  linarith [h.1, h.2.1]

/-! ### Section 4: Extension from C¹ compactly supported functions to H¹(ℝ³) (Z = 1) -/

private lemma fatou_nonneg_bound {F : ℕ → E3 → ℝ} {f : E3 → ℝ} {B : ℕ → ℝ} {b : ℝ}
    (hF0 : ∀ n x, 0 ≤ F n x) (hf0 : ∀ x, 0 ≤ f x)
    (hFm : ∀ n, AEMeasurable (F n) volume) (hfi : Integrable f volume)
    (hFi : ∀ n, Integrable (F n) volume)
    (hpt : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hle : ∀ n, ∫ x, F n x ≤ B n) (hB : Tendsto B atTop (𝓝 b)) :
    ∫ x, f x ≤ b := by
  have hb0 : 0 ≤ b := ge_of_tendsto hB (Eventually.of_forall fun n =>
    (integral_nonneg (hF0 n)).trans (hle n))
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal b := by
    calc ∫⁻ x, ENNReal.ofReal (f x)
        ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt] with x hx
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm.le
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x)) atTop :=
          lintegral_liminf_le' fun n => (hFm n).ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (B n)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (Eventually.of_forall (hF0 n))]
          exact ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal b := ((ENNReal.continuous_ofReal.tendsto b).comp hB).liminf_eq
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf0)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff hb0).mp hlint

set_option maxHeartbeats 800000 in
private lemma inner2_u1_mol_tendsto {f : E3 → ℂ} (hf : MemLp f 2)
    (φ : ℕ → ContDiffBump (0 : E3)) (χ : ContDiffBump (0 : E3))
    (hφ_out : ∀ n, (φ n).rOut = 2 / ((n : ℝ) + 1))
    (hχ_one : χ 0 = 1) :
    let r : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    let v : ℕ → E3 → ℂ := fun n x =>
      χ (r n • x) • ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
    Tendsto (fun n => inner2 u1 (v n)) atTop (𝓝 (inner2 u1 f)) := by
  intro r v
  have hrt : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu1_c : Continuous u1 := by unfold u1; fun_prop
  have hu1_L2 : MemLp u1 2 := u1_memLp_and_norm.1
  -- Rewrite inner2 u1 (v n) = ∫ y, g_n y * f y by Fubini!
  let g : ℕ → E3 → ℂ := fun n y =>
    ∫ t : E3, star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)
  have hrew : ∀ n, inner2 u1 (v n) = ∫ y : E3, g n y * f y := by
    intro n
    let η : E3 → ℝ := (φ n).normed volume
    have hη_nn : ∀ t, 0 ≤ η t := (φ n).nonneg_normed
    have hη_int : Integrable η volume := (φ n).integrable_normed
    have hη_c : Continuous η := (φ n).continuous_normed
    have hη_supp : HasCompactSupport η := (φ n).hasCompactSupport_normed
    -- Product integrability of (x, t) ↦ star (u1 x) * χ(r n • x) * η t * f (x - t)
    have hprod_int : Integrable (fun p : E3 × E3 =>
        star (u1 p.1) * ((χ (r n • p.1) : ℝ) : ℂ) * ((η p.2 : ℝ) : ℂ) * f (p.1 - p.2))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E3 × E3 =>
          star (u1 p.1) * ((χ (r n • p.1) : ℝ) : ℂ) * ((η p.2 : ℝ) : ℂ) * f (p.1 - p.2))
          (volume.prod volume) := by
        have m1 : Continuous (fun p : E3 × E3 => star (u1 p.1) * ((χ (r n • p.1) : ℝ) : ℂ) * ((η p.2 : ℝ) : ℂ)) :=
          ((Complex.continuous_conj.comp (hu1_c.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp (χ.continuous.comp (continuous_fst.const_smul (r n))))).mul
            (Complex.continuous_ofReal.comp (hη_c.comp continuous_snd))
        have m2 : AEStronglyMeasurable (fun p : E3 × E3 => f (p.1 - p.2)) (volume.prod volume) :=
          hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
        exact m1.aestronglyMeasurable.mul m2
      -- Use Fubini-Tonelli bound: ∫ t, η t * ∫ x, ‖u1 x‖ * ‖f (x - t)‖ ≤ ‖u1‖_2 * ‖f‖_2 < ∞!
      have hnorm_int : Integrable (fun p : E3 × E3 => η p.2 * (‖u1 p.1‖ * ‖f (p.1 - p.2)‖)) (volume.prod volume) := by
        have hm_norm : AEStronglyMeasurable (fun p : E3 × E3 => η p.2 * (‖u1 p.1‖ * ‖f (p.1 - p.2)‖)) (volume.prod volume) := by
          have m2 : AEStronglyMeasurable (fun p : E3 × E3 => ‖f (p.1 - p.2)‖) (volume.prod volume) :=
            hf.aestronglyMeasurable.norm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
          exact (hη_c.comp continuous_snd).aestronglyMeasurable.mul
            ((hu1_c.norm.comp continuous_fst).aestronglyMeasurable.mul m2)
        rw [integrable_prod_iff' hm_norm]
        refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
        · have hf_shift : MemLp (fun x => f (x - t)) 2 :=
            hf.comp_measurePreserving (measurePreserving_sub_right volume t)
          exact (hu1_L2.norm.integrable_mul hf_shift.norm).const_mul (η t)
        · have hbound : ∀ t, ∫ x, ‖η t * (‖u1 x‖ * ‖f (x - t)‖)‖ ≤ η t * ((∫ x, ‖u1 x‖ ^ 2) + ∫ x, ‖f x‖ ^ 2) := by
            intro t
            have h1 : ∀ x, ‖η t * (‖u1 x‖ * ‖f (x - t)‖)‖ = η t * (‖u1 x‖ * ‖f (x - t)‖) := fun x =>
              Real.norm_of_nonneg (mul_nonneg (hη_nn t) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            simp_rw [h1, integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ (hη_nn t)
            have hf_shift : MemLp (fun x => f (x - t)) 2 :=
              hf.comp_measurePreserving (measurePreserving_sub_right volume t)
            have h2 : ∫ x, ‖u1 x‖ * ‖f (x - t)‖ ≤ ∫ x, (‖u1 x‖ ^ 2 + ‖f (x - t)‖ ^ 2) := by
              refine integral_mono (hu1_L2.norm.integrable_mul hf_shift.norm)
                ((hu1_L2.norm.integrable_sq).add (hf_shift.norm.integrable_sq)) fun x => ?_
              nlinarith [sq_nonneg (‖u1 x‖ - ‖f (x - t)‖), norm_nonneg (u1 x), norm_nonneg (f (x - t))]
            rw [integral_add hu1_L2.norm.integrable_sq hf_shift.norm.integrable_sq,
                integral_sub_right_eq_self (fun x => ‖f x‖ ^ 2) t] at h2
            exact h2
          have hm_int : AEStronglyMeasurable (fun t => ∫ x, ‖η t * (‖u1 x‖ * ‖f (x - t)‖)‖) volume :=
            (hm_norm.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
          refine (hη_int.mul_const ((∫ x, ‖u1 x‖ ^ 2) + ∫ x, ‖f x‖ ^ 2)).mono' hm_int
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
              exact hbound t)
      refine hnorm_int.mono' hmeas ?_
      refine Eventually.of_forall fun p => ?_
      rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg (hη_nn p.2)]
      have hχ1 : χ (r n • p.1) ≤ 1 := χ.le_one
      have hη0 : 0 ≤ η p.2 := hη_nn p.2
      have hle : ‖u1 p.1‖ * χ (r n • p.1) * η p.2 * ‖f (p.1 - p.2)‖ ≤
          ‖u1 p.1‖ * 1 * η p.2 * ‖f (p.1 - p.2)‖ := by gcongr
      linarith
    -- Now compute inner2 u1 (v n) via integral_integral_swap and shift x = y + t!
    unfold inner2
    have hv_eq : ∀ x : E3, star (u1 x) * v n x =
        ∫ t : E3, star (u1 x) * ((χ (r n • x) : ℝ) : ℂ) * ((η t : ℝ) : ℂ) * f (x - t) := by
      intro x
      dsimp only [v, η, convolution, ContinuousLinearMap.lsmul_apply]
      rw [Complex.real_smul, ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only; rw [Complex.real_smul]; ring
    simp_rw [hv_eq]
    rw [integral_integral_swap hprod_int]
    have hshift_t : ∀ t : E3,
        (∫ x : E3, star (u1 x) * ((χ (r n • x) : ℝ) : ℂ) * ((η t : ℝ) : ℂ) * f (x - t)) =
        ∫ y : E3, star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * ((η t : ℝ) : ℂ) * f y := by
      intro t
      have := integral_add_right_eq_self (μ := volume)
        (fun y : E3 => star (u1 y) * ((χ (r n • y) : ℝ) : ℂ) * ((η t : ℝ) : ℂ) * f (y - t)) t
      simpa [add_sub_cancel_right] using this.symm
    simp_rw [hshift_t]
    have hprod_int2 : Integrable (fun p : E3 × E3 =>
        star (u1 (p.2 + p.1)) * ((χ (r n • (p.2 + p.1)) : ℝ) : ℂ) * ((η p.1 : ℝ) : ℂ) * f p.2)
        (volume.prod volume) := by
      have hm2 : AEStronglyMeasurable (fun p : E3 × E3 =>
          star (u1 (p.2 + p.1)) * ((χ (r n • (p.2 + p.1)) : ℝ) : ℂ) * ((η p.1 : ℝ) : ℂ) * f p.2)
          (volume.prod volume) := by
        have csum : Continuous (fun p : E3 × E3 => p.2 + p.1) := continuous_snd.add continuous_fst
        have m1 : Continuous (fun p : E3 × E3 =>
            star (u1 (p.2 + p.1)) * ((χ (r n • (p.2 + p.1)) : ℝ) : ℂ) * ((η p.1 : ℝ) : ℂ)) :=
          ((Complex.continuous_conj.comp (hu1_c.comp csum)).mul
            (Complex.continuous_ofReal.comp (χ.continuous.comp (csum.const_smul (r n))))).mul
            (Complex.continuous_ofReal.comp (hη_c.comp continuous_fst))
        exact m1.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
      rw [integrable_prod_iff hm2]
      refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
      · have hu_shift : MemLp (fun y => u1 (y + t)) 2 :=
          hu1_L2.comp_measurePreserving (measurePreserving_add_right volume t)
        have hdom_t : Integrable (fun y => η t * (‖u1 (y + t)‖ * ‖f y‖)) volume :=
          (hu_shift.norm.integrable_mul hf.norm).const_mul (η t)
        have csum : Continuous (fun y : E3 => y + t) := continuous_id.add continuous_const
        have m1 : Continuous (fun y : E3 => star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * ((η t : ℝ) : ℂ)) :=
          ((Complex.continuous_conj.comp (hu1_c.comp csum)).mul
            (Complex.continuous_ofReal.comp (χ.continuous.comp (csum.const_smul (r n))))).mul continuous_const
        refine hdom_t.mono' (m1.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg (hη_nn t)]
        have hχ1 : χ (r n • (y + t)) ≤ 1 := χ.le_one
        have hη0 : 0 ≤ η t := hη_nn t
        have hle : ‖u1 (y + t)‖ * χ (r n • (y + t)) * η t * ‖f y‖ ≤ ‖u1 (y + t)‖ * 1 * η t * ‖f y‖ := by gcongr
        linarith
      · refine (hη_int.mul_const ((∫ x, ‖u1 x‖ ^ 2) + ∫ x, ‖f x‖ ^ 2)).mono'
          hm2.norm.integral_prod_right' (Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
        have hu_shift : MemLp (fun y => u1 (y + t)) 2 :=
          hu1_L2.comp_measurePreserving (measurePreserving_add_right volume t)
        have h1 : ∫ y, ‖star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * ((η t : ℝ) : ℂ) * f y‖ ≤
            ∫ y, η t * (‖u1 (y + t)‖ ^ 2 + ‖f y‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((hu_shift.norm.integrable_sq.add hf.norm.integrable_sq).const_mul (η t)) (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg (hη_nn t)]
          have hχ1 : χ (r n • (y + t)) ≤ 1 := χ.le_one
          have hη0 : 0 ≤ η t := hη_nn t
          have hle1 : ‖u1 (y + t)‖ * χ (r n • (y + t)) * η t * ‖f y‖ ≤ η t * (‖u1 (y + t)‖ * ‖f y‖) := by
            have : ‖u1 (y + t)‖ * χ (r n • (y + t)) * η t * ‖f y‖ ≤ ‖u1 (y + t)‖ * 1 * η t * ‖f y‖ := by gcongr
            linarith
          have hle2 : ‖u1 (y + t)‖ * ‖f y‖ ≤ ‖u1 (y + t)‖ ^ 2 + ‖f y‖ ^ 2 := by
            nlinarith [sq_nonneg (‖u1 (y + t)‖ - ‖f y‖), norm_nonneg (u1 (y + t)), norm_nonneg (f y)]
          exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (hη_nn t))
        rw [integral_const_mul, integral_add hu_shift.norm.integrable_sq hf.norm.integrable_sq,
            integral_add_right_eq_self (fun y => ‖u1 y‖ ^ 2) t] at h1
        exact h1
    rw [integral_integral_swap hprod_int2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [g]
    rw [← integral_mul_const]
  simp_rw [hrew]
  -- Dominated convergence for ∫ y, g n y * f y → ∫ y, star (u1 y) * f y!
  have hdom : Integrable (fun y : E3 => Real.exp 2 * (‖u1 y‖ * ‖f y‖)) volume :=
    (hu1_L2.norm.integrable_mul hf.norm).const_mul (Real.exp 2)
  have hg_bound : ∀ n y, ‖g n y‖ ≤ Real.exp 2 * ‖u1 y‖ := by
    intro n y
    have hη_nn : ∀ t, 0 ≤ (φ n).normed volume t := (φ n).nonneg_normed
    have hη_one : ∫ t, (φ n).normed volume t = 1 := (φ n).integral_normed
    have hη_int : Integrable ((φ n).normed volume) volume := (φ n).integrable_normed
    calc ‖g n y‖ ≤ ∫ t : E3, ‖star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : E3, (Real.exp 2 * ‖u1 y‖) * (φ n).normed volume t := by
          have hint_l : Integrable (fun t : E3 => ‖star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)‖) volume := by
            have h1 : Integrable (fun t : E3 => (Real.exp 2 * ‖u1 y‖) * (φ n).normed volume t) volume :=
              hη_int.const_mul _
            have hcm : Continuous (fun t : E3 => ‖star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)‖) := by
              have c0 : Continuous (fun t : E3 => y + t) := continuous_const.add continuous_id
              have c1 : Continuous (fun t : E3 => χ (r n • (y + t))) := χ.continuous.comp (c0.const_smul (r n))
              have c2 : Continuous (fun t : E3 => (φ n).normed volume t) := (φ n).continuous_normed
              exact (((Complex.continuous_conj.comp (hu1_c.comp c0)).mul (Complex.continuous_ofReal.comp c1)).mul
                (Complex.continuous_ofReal.comp c2)).norm
            refine h1.mono' hcm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
            rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_star,
                Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg (hη_nn t)]
            by_cases ht : t ∈ Metric.ball (0 : E3) (φ n).rOut
            · rw [Metric.mem_ball, dist_zero_right, hφ_out n] at ht
              have ht2 : ‖t‖ ≤ 2 := ht.le.trans (div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
              have htri : ‖y‖ - 2 ≤ ‖y + t‖ := by
                have := norm_add_le (y + t) (-t); simp only [add_neg_cancel_right, norm_neg] at this; linarith
              have hu_le : ‖u1 (y + t)‖ ≤ Real.exp 2 * ‖u1 y‖ := by
                simp only [u1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
                rw [show Real.exp 2 * (Real.sqrt (1 / π) * Real.exp (-‖y‖)) = Real.sqrt (1 / π) * Real.exp (2 - ‖y‖) by
                  rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]]
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
              have hχ0 : 0 ≤ χ (r n • (y + t)) := χ.nonneg
              have hχ1 : χ (r n • (y + t)) ≤ 1 := χ.le_one
              have hη0 : 0 ≤ (φ n).normed volume t := hη_nn t
              calc ‖u1 (y + t)‖ * χ (r n • (y + t)) * (φ n).normed volume t
                  ≤ (Real.exp 2 * ‖u1 y‖) * 1 * (φ n).normed volume t := by gcongr
                _ = Real.exp 2 * ‖u1 y‖ * (φ n).normed volume t := by rw [mul_one]
            · have h0 : (φ n).normed volume t = 0 := by
                rw [(φ n).normed_def t]; simp [(φ n).zero_of_le_dist (le_of_not_gt (by simpa [Metric.mem_ball] using ht))]
              rw [h0, mul_zero, mul_zero]
          refine integral_mono hint_l (hη_int.const_mul _) fun t => ?_
          dsimp only
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg (hη_nn t)]
          by_cases ht : t ∈ Metric.ball (0 : E3) (φ n).rOut
          · rw [Metric.mem_ball, dist_zero_right, hφ_out n] at ht
            have ht2 : ‖t‖ ≤ 2 := ht.le.trans (div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            have htri : ‖y‖ - 2 ≤ ‖y + t‖ := by
              have := norm_add_le (y + t) (-t); simp only [add_neg_cancel_right, norm_neg] at this; linarith
            have hu_le : ‖u1 (y + t)‖ ≤ Real.exp 2 * ‖u1 y‖ := by
              simp only [u1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
              rw [show Real.exp 2 * (Real.sqrt (1 / π) * Real.exp (-‖y‖)) = Real.sqrt (1 / π) * Real.exp (2 - ‖y‖) by
                rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
            have hχ0 : 0 ≤ χ (r n • (y + t)) := χ.nonneg
            have hχ1 : χ (r n • (y + t)) ≤ 1 := χ.le_one
            have hη0 : 0 ≤ (φ n).normed volume t := hη_nn t
            calc ‖u1 (y + t)‖ * χ (r n • (y + t)) * (φ n).normed volume t
                ≤ (Real.exp 2 * ‖u1 y‖) * 1 * (φ n).normed volume t := by gcongr
              _ = Real.exp 2 * ‖u1 y‖ * (φ n).normed volume t := by rw [mul_one]
          · have h0 : (φ n).normed volume t = 0 := by
              rw [(φ n).normed_def t]; simp [(φ n).zero_of_le_dist (le_of_not_gt (by simpa [Metric.mem_ball] using ht))]
            rw [h0, mul_zero, mul_zero]
      _ = Real.exp 2 * ‖u1 y‖ := by rw [integral_const_mul, hη_one, mul_one]
  have hg_tend : ∀ y : E3, Tendsto (fun n => g n y) atTop (𝓝 (star (u1 y))) := by
    intro y
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- By continuity of (t, s) ↦ star (u1 (y + t)) * χ (s • (y + t)) at (0, 0), find δ > 0
    have hcont : ContinuousAt (fun p : E3 × ℝ => star (u1 (y + p.1)) * ((χ (p.2 • (y + p.1)) : ℝ) : ℂ)) (0, 0) := by
      have c1 : Continuous (fun p : E3 × ℝ => star (u1 (y + p.1)) * ((χ (p.2 • (y + p.1)) : ℝ) : ℂ)) := by
        have h1 : Continuous (fun p : E3 × ℝ => y + p.1) := continuous_const.add continuous_fst
        have h2 : Continuous (fun p : E3 × ℝ => p.2 • (y + p.1)) := continuous_snd.smul h1
        exact (Complex.continuous_conj.comp (hu1_c.comp h1)).mul (Complex.continuous_ofReal.comp (χ.continuous.comp h2))
      exact c1.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont (ε / 2) (half_pos hε)
    have hr_ev : ∀ᶠ n in atTop, r n < δ := hrt.eventually (Iio_mem_nhds hδ)
    have hout_ev : ∀ᶠ n in atTop, (φ n).rOut < δ := by
      have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
        have : (fun n => (φ n).rOut) = fun n => 2 * r n := by ext n; rw [hφ_out n, div_eq_mul_inv]
        rw [this]; simpa using hrt.const_mul 2
      exact ht.eventually (Iio_mem_nhds hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hr_ev.and hout_ev)
    refine ⟨N, fun n hn => ?_⟩
    have ⟨hrn, houtn⟩ := hN n hn
    have hη_nn : ∀ t, 0 ≤ (φ n).normed volume t := (φ n).nonneg_normed
    have hη_one : ∫ t, (φ n).normed volume t = 1 := (φ n).integral_normed
    have hη_int : Integrable ((φ n).normed volume) volume := (φ n).integrable_normed
    have hdiff_eq : g n y - star (u1 y) =
        ∫ t : E3, (star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) - star (u1 y)) * (((φ n).normed volume t : ℝ) : ℂ) := by
      have hi1 : Integrable (fun t : E3 => star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)) volume := by
        have hc : Continuous (fun t : E3 => star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)) := by
          have c0 : Continuous (fun t : E3 => y + t) := continuous_const.add continuous_id
          have c1 : Continuous (fun t : E3 => χ (r n • (y + t))) := χ.continuous.comp (c0.const_smul (r n))
          have c2 : Continuous (fun t : E3 => (φ n).normed volume t) := (φ n).continuous_normed
          exact ((Complex.continuous_conj.comp (hu1_c.comp c0)).mul (Complex.continuous_ofReal.comp c1)).mul
            (Complex.continuous_ofReal.comp c2)
        exact hc.integrable_of_hasCompactSupport ((φ n).hasCompactSupport_normed.comp_left Complex.ofReal_zero |>.mul_left)
      have hi2 : Integrable (fun t : E3 => star (u1 y) * (((φ n).normed volume t : ℝ) : ℂ)) volume :=
        (Complex.ofRealCLM.integrable_comp hη_int).const_mul _
      have h2 : ∫ t : E3, star (u1 y) * (((φ n).normed volume t : ℝ) : ℂ) = star (u1 y) := by
        rw [integral_const_mul, integral_complex_ofReal, hη_one, Complex.ofReal_one, mul_one]
      have hsub := integral_sub hi1 hi2
      rw [h2] at hsub
      rw [← hsub]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_); ring
    rw [dist_eq_norm, hdiff_eq]
    have hle : ‖∫ t : E3, (star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) - star (u1 y)) * (((φ n).normed volume t : ℝ) : ℂ)‖ ≤
        ε / 2 := by
      calc _ ≤ ∫ t : E3, ‖(star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) - star (u1 y)) * (((φ n).normed volume t : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : E3, (ε / 2) * (φ n).normed volume t := by
            have hi_lhs : Integrable (fun t : E3 =>
                ‖(star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) - star (u1 y)) * (((φ n).normed volume t : ℝ) : ℂ)‖) volume := by
              have hc : Continuous (fun t : E3 =>
                  ‖(star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) - star (u1 y)) * (((φ n).normed volume t : ℝ) : ℂ)‖) := by
                have c0 : Continuous (fun t : E3 => y + t) := continuous_const.add continuous_id
                have c1 : Continuous (fun t : E3 => χ (r n • (y + t))) := χ.continuous.comp (c0.const_smul (r n))
                have c2 : Continuous (fun t : E3 => (φ n).normed volume t) := (φ n).continuous_normed
                exact ((((Complex.continuous_conj.comp (hu1_c.comp c0)).mul (Complex.continuous_ofReal.comp c1)).sub continuous_const).mul
                  (Complex.continuous_ofReal.comp c2)).norm
              exact hc.integrable_of_hasCompactSupport
                (((φ n).hasCompactSupport_normed.comp_left Complex.ofReal_zero |>.mul_left).norm)
            refine integral_mono hi_lhs (hη_int.const_mul _) fun t => ?_
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_nn t)]
            by_cases ht : t ∈ Metric.ball (0 : E3) (φ n).rOut
            · rw [Metric.mem_ball, dist_zero_right] at ht
              have hd : dist (t, r n) ((0 : E3), (0 : ℝ)) < δ := by
                rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_of_nonneg (by positivity : 0 ≤ r n)]
                exact max_lt (ht.trans houtn) hrn
              have hb := hball hd
              simp only [add_zero, zero_smul, hχ_one, Complex.ofReal_one, mul_one, dist_eq_norm] at hb
              exact mul_le_mul_of_nonneg_right hb.le (hη_nn t)
            · have h0 : (φ n).normed volume t = 0 := by
                rw [(φ n).normed_def t]; simp [(φ n).zero_of_le_dist (le_of_not_gt (by simpa [Metric.mem_ball] using ht))]
              rw [h0, mul_zero, mul_zero]
        _ = ε / 2 := by rw [integral_const_mul, hη_one, mul_one]
    linarith
  have hg_meas : ∀ n, AEStronglyMeasurable (fun y => g n y * f y) volume := fun n => by
    have hgc : Continuous (g n) := by
      -- g n is continuous because it is convolution with compactly supported η
      refine continuous_of_dominated
        (F := fun y t => star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ))
        (bound := fun t => Real.sqrt (1 / π) * (φ n).normed volume t)
        (fun y => by
          have c1 : Continuous (fun t : E3 => y + t) := continuous_const.add continuous_id
          have c2 : Continuous (fun t : E3 => χ (r n • (y + t))) := χ.continuous.comp (c1.const_smul (r n))
          have c3 : Continuous (fun t : E3 => (φ n).normed volume t) := (φ n).continuous_normed
          exact (((Complex.continuous_conj.comp (hu1_c.comp c1)).mul (Complex.continuous_ofReal.comp c2)).mul
            (Complex.continuous_ofReal.comp c3)).aestronglyMeasurable)
        (fun y => Eventually.of_forall fun t => ?_)
        ((φ n).integrable_normed.const_mul _)
        (Eventually.of_forall fun t => by
          have c1 : Continuous (fun y : E3 => y + t) := continuous_id.add continuous_const
          have c2 : Continuous (fun y : E3 => χ (r n • (y + t))) := χ.continuous.comp (c1.const_smul (r n))
          exact ((Complex.continuous_conj.comp (hu1_c.comp c1)).mul (Complex.continuous_ofReal.comp c2)).mul continuous_const)
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg ((φ n).nonneg_normed t)]
      have hu1_le : ‖u1 (y + t)‖ ≤ Real.sqrt (1 / π) := by
        simp only [u1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [norm_nonneg (y + t)]))
      have hχ0 : 0 ≤ χ (r n • (y + t)) := χ.nonneg
      have hχ1 : χ (r n • (y + t)) ≤ 1 := χ.le_one
      have hη0 : 0 ≤ (φ n).normed volume t := (φ n).nonneg_normed t
      calc ‖u1 (y + t)‖ * χ (r n • (y + t)) * (φ n).normed volume t
          ≤ Real.sqrt (1 / π) * 1 * (φ n).normed volume t := by gcongr
        _ = Real.sqrt (1 / π) * (φ n).normed volume t := by rw [mul_one]
    exact hgc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  exact tendsto_integral_of_dominated_convergence (fun y => Real.exp 2 * (‖u1 y‖ * ‖f y‖))
    hg_meas hdom (fun n => Eventually.of_forall fun y => by
      rw [norm_mul]; have := hg_bound n y; nlinarith [norm_nonneg (f y)])
    (Eventually.of_forall fun y => (hg_tend y).mul tendsto_const_nhds)

-- Smooth compactly supported H¹ approximation with strong L² convergence
set_option maxHeartbeats 800000 in
private lemma h1_smooth_approx {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2) (hg : ∀ a, MemLp (g a) 2) (hfg : IsWeakGrad f g) :
    ∃ (v : ℕ → E3 → ℂ) (G : ℕ → ℝ),
      (∀ n, ContDiff ℝ 1 (v n)) ∧
      (∀ n, HasCompactSupport (v n)) ∧
      (∀ n, MemLp (v n) 2) ∧
      (∀ n, Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖v n x‖ ^ 2) volume) ∧
      (∀ n, ∫ x : E3, ‖v n x‖ ^ 2 ≤ ∫ x : E3, ‖f x‖ ^ 2) ∧
      (∀ n, ∫ x : E3, (∑ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2) ≤ G n) ∧
      Tendsto G atTop (𝓝 (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2)) ∧
      (∀ᵐ x : E3, Tendsto (fun n => v n x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => ∫ x : E3, ‖v n x - f x‖ ^ 2) atTop (𝓝 0) := by
  let φ : ℕ → ContDiffBump (0 : E3) := fun n =>
    ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by gcongr; norm_num⟩
  let χ : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, by norm_num⟩
  have hχ1 : ContDiff ℝ 1 χ := χ.contDiff
  have hχ_zero : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  obtain ⟨K0, hK0⟩ := (hχ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  set K := max K0 0
  have hK : ∀ x : E3, ‖fderiv ℝ χ x‖ ≤ K := fun x => (hK0 x).trans (le_max_left _ _)
  let r : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have r0 : ∀ n, 0 < r n := fun n => by positivity
  have r1 : ∀ n, r n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrt : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let mol : ℕ → (E3 → ℂ) → E3 → ℂ := fun n h =>
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  let w : ℕ → E3 → ℂ := fun n => mol n f
  let v : ℕ → E3 → ℂ := fun n x => χ (r n • x) • w n x
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed (hf.locallyIntegrable (by norm_num))
  have hv1 : ∀ n, ContDiff ℝ 1 (v n) := fun n =>
    (hχ1.comp (contDiff_const_smul (r n))).smul (hw1 n)
  have hv_cs : ∀ n, HasCompactSupport (v n) := fun n =>
    (χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (r n) (r0 n).ne')).smul_right
  have hv_L2 : ∀ n, MemLp (v n) 2 := fun n => (hv1 n).continuous.memLp_of_hasCompactSupport (hv_cs n)
  have hw_fderiv : ∀ n x (a : Fin 3), fderiv ℝ (w n) x (EuclideanSpace.single a 1) = mol n (g a) x := by
    intro n x a
    have h1 := bump_conv_hasDerivAt_coord (φ n) ⟨hf, hg, hfg⟩ a x
    have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single a (1 : ℝ))
        (EuclideanSpace.single a (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add x
    have h2 : HasDerivAt (fun t : ℝ => w n (x + t • EuclideanSpace.single a (1 : ℝ)))
        (fderiv ℝ (w n) x (EuclideanSpace.single a (1 : ℝ))) 0 := by
      have hfd : HasFDerivAt (w n) (fderiv ℝ (w n) x) (x + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) := by
        simpa only [zero_smul, add_zero] using ((hw1 n).differentiable one_ne_zero x).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hline
    exact h2.unique h1
  have hv_mass : ∀ n, ∫ x : E3, ‖v n x‖ ^ 2 ≤ ∫ x : E3, ‖f x‖ ^ 2 := by
    intro n
    have ⟨hw_L2, hw_le⟩ := bump_conv_memLp_and_norm_sq_le (φ n) hf
    refine le_trans ?_ hw_le
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hw_L2.norm.integrable_sq
      (Eventually.of_forall fun x => ?_)
    have hle : ‖v n x‖ ≤ ‖w n x‖ := by
      change ‖χ (r n • x) • w n x‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hv_grad : ∀ n, ∫ x : E3, (∑ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2) ≤
      (1 + r n) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2) + 6 * K ^ 2 * r n * (∫ x : E3, ‖f x‖ ^ 2) := by
    intro n
    have hd : ∀ x (a : Fin 3), fderiv ℝ (v n) x (EuclideanSpace.single a 1) =
        χ (r n • x) • mol n (g a) x + (r n * fderiv ℝ χ (r n • x) (EuclideanSpace.single a 1)) • w n x := by
      intro x a
      have d1 : HasFDerivAt (fun x : E3 => χ (r n • x)) (r n • fderiv ℝ χ (r n • x)) x := by
        have h := ((hχ1.differentiable one_ne_zero (r n • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul (r n))
        have e : r n • fderiv ℝ χ (r n • x) = (fderiv ℝ χ (r n • x)).comp (r n • ContinuousLinearMap.id ℝ E3) := by
          rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
        rwa [e]
      have d3' : HasFDerivAt (v n) _ x := d1.smul ((hw1 n).differentiable one_ne_zero x).hasFDerivAt
      rw [d3'.fderiv, ← hw_fderiv n x a]; simp [w]
    have hpt : ∀ x, (∑ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2) ≤
        (1 + r n) * (∑ a : Fin 3, ‖mol n (g a) x‖ ^ 2) + 6 * K ^ 2 * r n * ‖w n x‖ ^ 2 := by
      intro x
      have h1 : ∀ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2 ≤
          (1 + r n) * ‖mol n (g a) x‖ ^ 2 + 2 * K ^ 2 * r n * ‖w n x‖ ^ 2 := by
        intro a
        have hb : ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ≤ ‖mol n (g a) x‖ + r n * (K * ‖w n x‖) := by
          rw [hd x a]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
          · rw [norm_smul, norm_mul, Real.norm_of_nonneg (r0 n).le, mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (r0 n).le
            refine ((fderiv ℝ χ (r n • x)).le_opNorm _).trans ?_
            rw [EuclideanSpace.norm_single, norm_one, mul_one]; exact hK _
        set m := ‖mol n (g a) x‖; set t := K * ‖w n x‖
        have e : 2 * K ^ 2 * r n * ‖w n x‖ ^ 2 = 2 * r n * t ^ 2 := by simp only [t]; ring
        rw [e]
        refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
        nlinarith [mul_nonneg (r0 n).le (sq_nonneg (m - t)),
                   mul_nonneg (mul_nonneg (r0 n).le (sub_nonneg.mpr (r1 n))) (sq_nonneg t)]
      calc ∑ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2
          ≤ ∑ a : Fin 3, ((1 + r n) * ‖mol n (g a) x‖ ^ 2 + 2 * K ^ 2 * r n * ‖w n x‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => h1 a
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have i1 : ∀ a ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun x => ‖mol n (g a) x‖ ^ 2) volume :=
      fun a _ => (bump_conv_memLp_and_norm_sq_le (φ n) (hg a)).1.norm.integrable_sq
    have i2 : Integrable (fun x => ‖w n x‖ ^ 2) volume := (bump_conv_memLp_and_norm_sq_le (φ n) hf).1.norm.integrable_sq
    calc ∫ x, ∑ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2
        ≤ ∫ x, ((1 + r n) * (∑ a : Fin 3, ‖mol n (g a) x‖ ^ 2) + 6 * K ^ 2 * r n * ‖w n x‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (((integrable_finsetSum _ i1).const_mul (1 + r n)).fun_add (i2.const_mul (6 * K ^ 2 * r n))) (Eventually.of_forall hpt)
      _ = (1 + r n) * (∑ a : Fin 3, ∫ x, ‖mol n (g a) x‖ ^ 2) + 6 * K ^ 2 * r n * (∫ x, ‖w n x‖ ^ 2) := by
          rw [integral_add ((integrable_finsetSum _ i1).const_mul (1 + r n)) (i2.const_mul (6 * K ^ 2 * r n)),
              integral_const_mul, integral_const_mul, integral_finsetSum _ i1]
      _ ≤ (1 + r n) * (∑ a : Fin 3, ∫ x, ‖g a x‖ ^ 2) + 6 * K ^ 2 * r n * (∫ x, ‖f x‖ ^ 2) := by
          have h1 : ∑ a : Fin 3, ∫ x, ‖mol n (g a) x‖ ^ 2 ≤ ∑ a : Fin 3, ∫ x, ‖g a x‖ ^ 2 :=
            Finset.sum_le_sum fun a _ => (bump_conv_memLp_and_norm_sq_le (φ n) (hg a)).2
          have h2 : ∫ x, ‖w n x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 := (bump_conv_memLp_and_norm_sq_le (φ n) hf).2
          have hrp := (r0 n).le
          gcongr
  have hv_ae : ∀ᵐ x : E3, Tendsto (fun n => v n x) atTop (𝓝 (f x)) := by
    have ho : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
      have : (fun n => (φ n).rOut) = fun n => 2 * r n := by ext n; change 2 / ((n : ℝ) + 1) = _; rw [div_eq_mul_inv]
      rw [this]; simpa using hrt.const_mul 2
    have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure E3)) (φ := φ) (K := 2) ho
      (Eventually.of_forall fun n => by change 2 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1)); rw [mul_one_div])
      (hf.locallyIntegrable (by norm_num))
    filter_upwards [ha] with x hx
    have hc : Tendsto (fun n => χ (r n • x)) atTop (𝓝 1) := by
      rw [← hχ_zero]; exact (χ.continuous.tendsto 0).comp (by simpa using hrt.smul_const x)
    simpa only [one_smul] using hc.smul hx
  have hFi : ∀ n, Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖v n x‖ ^ 2) volume := by
    intro n
    have hv_wg : IsWeakGrad (v n) (fun a x => fderiv ℝ (v n) x (EuclideanSpace.single a 1)) := by
      intro ψ hψ hψs a
      have hre : (∫ x, v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ)) +
          (∫ x, fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)) = 0 := by
        have hi1 : Integrable (fun x => v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ)) volume :=
          ((hv1 n).continuous.mul (Complex.continuous_ofReal.comp ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const))).integrable_of_hasCompactSupport
            ((hv_cs n).mul_right)
        have hi2 : Integrable (fun x => fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)) volume :=
          ((((hv1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            (Complex.continuous_ofReal.comp hψ.continuous)).integrable_of_hasCompactSupport
            ((hψs.comp_left Complex.ofReal_zero).mul_left)
        rw [← integral_add hi1 hi2]
        have hcomp : ∀ (L : ℂ →L[ℝ] ℝ), ∫ x, L (v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ) +
            fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)) = 0 := by
          intro L
          refine integral_eq_zero_of_partial_hasDerivAt a
            (F := fun x => L (v n x * (ψ x : ℂ)))
            (dF := fun x => L (v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ) +
              fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)))
            (by
              have hc := L.continuous.comp ((hv1 n).continuous.mul (Complex.continuous_ofReal.comp hψ.continuous))
              exact hc.integrable_of_hasCompactSupport ((hv_cs n).mul_right.comp_left (map_zero L)))
            (L.integrable_comp (hi1.fun_add hi2))
            (fun x => by
              have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single a (1 : ℝ))
                  (EuclideanSpace.single a (1 : ℝ)) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add x
              have dv : HasDerivAt (fun t : ℝ => v n (x + t • EuclideanSpace.single a (1 : ℝ)))
                  (fderiv ℝ (v n) x (EuclideanSpace.single a (1 : ℝ))) 0 := by
                have hfd : HasFDerivAt (v n) (fderiv ℝ (v n) x) (x + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) := by
                  simpa only [zero_smul, add_zero] using ((hv1 n).differentiable one_ne_zero x).hasFDerivAt
                exact hfd.comp_hasDerivAt 0 hline
              have dψ : HasDerivAt (fun t : ℝ => (ψ (x + t • EuclideanSpace.single a (1 : ℝ)) : ℂ))
                  ((fderiv ℝ ψ x (EuclideanSpace.single a (1 : ℝ)) : ℂ)) 0 := by
                have hψd : HasDerivAt (fun t : ℝ => ψ (x + t • EuclideanSpace.single a (1 : ℝ)))
                    (fderiv ℝ ψ x (EuclideanSpace.single a (1 : ℝ))) 0 := by
                  have hfd : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) := by
                    simpa only [zero_smul, add_zero] using (hψ.differentiable one_ne_zero x).hasFDerivAt
                  exact hfd.comp_hasDerivAt 0 hline
                exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hψd).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
              have hmul := (dv.mul dψ).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
              have hL := (L.hasFDerivAt.comp_hasDerivAt 0 hmul).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
              exact hL.congr_deriv (by simp only [zero_smul, add_zero, add_comm]))
        apply Complex.ext
        · rw [Complex.zero_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hi1.fun_add hi2)]
          exact hcomp Complex.reCLM
        · rw [Complex.zero_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hi1.fun_add hi2)]
          exact hcomp Complex.imCLM
      exact eq_neg_of_add_eq_zero_left hre
    have hdv_L2 : ∀ a, MemLp (fun x => fderiv ℝ (v n) x (EuclideanSpace.single a 1)) 2 := fun a =>
      (((hv1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ((hv_cs n).fderiv ℝ).isCompact fun x hx =>
          subset_tsupport _ (Function.mem_support.mpr fun h0 => hx (by simp [h0])))
    have hh := (coulomb_grad_bound ⟨hv_L2 n, hdv_L2, hv_wg⟩ 0).1
    simp only [sub_zero] at hh
    exact hh.congr (Eventually.of_forall fun x => by ring)
  have hG_tend : Tendsto (fun n => (1 + r n) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2) +
      6 * K ^ 2 * r n * (∫ x : E3, ‖f x‖ ^ 2)) atTop (𝓝 (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2)) := by
    have ha : Tendsto (fun n => (1 + r n) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2)) atTop
        (𝓝 ((1 + 0) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2))) :=
      (tendsto_const_nhds.add hrt).mul_const _
    have hb : Tendsto (fun n => 6 * K ^ 2 * r n * (∫ x : E3, ‖f x‖ ^ 2)) atTop (𝓝 0) := by
      simpa using ((hrt.const_mul (6 * K ^ 2)).mul_const (∫ x : E3, ‖f x‖ ^ 2))
    simpa using ha.add hb
  -- Strong L² convergence via Fatou on 2‖v n‖² + 2‖f‖² - ‖v n - f‖² ≥ 0!
  have hL2_tend : Tendsto (fun n => ∫ x : E3, ‖v n x - f x‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hex : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ∫ x : E3, ‖v n x - f x‖ ^ 2 := fun N => by
      obtain ⟨n, hn, hd⟩ := hnot N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hd
      exact ⟨n, hn, hd⟩
    choose next hnext_ge hnext_eps using hex
    let seq : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun k => Nat.lt_of_succ_le (hnext_ge (seq k + 1))
    have hseq_eps : ∀ k, ε ≤ ∫ x : E3, ‖v (seq k) x - f x‖ ^ 2 := fun k => by
      cases k with
      | zero => exact hnext_eps 0
      | succ k => exact hnext_eps (seq k + 1)
    let F : ℕ → E3 → ℝ := fun k x => 2 * ‖v (seq k) x‖ ^ 2 + 2 * ‖f x‖ ^ 2 - ‖v (seq k) x - f x‖ ^ 2
    have hF_nn : ∀ k x, 0 ≤ F k x := fun k x => by
      dsimp only [F]
      have h1 : ‖v (seq k) x - f x‖ ≤ ‖v (seq k) x‖ + ‖f x‖ := norm_sub_le _ _
      have h2 : ‖v (seq k) x - f x‖ ^ 2 ≤ (‖v (seq k) x‖ + ‖f x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖v (seq k) x‖ - ‖f x‖)]
    have hdiff_int : ∀ k, Integrable (fun x : E3 => ‖v (seq k) x - f x‖ ^ 2) volume := fun k =>
      ((hv_L2 (seq k)).sub hf).norm.integrable_sq
    have h12_int : ∀ k, Integrable (fun x : E3 => 2 * ‖v (seq k) x‖ ^ 2 + 2 * ‖f x‖ ^ 2) volume := fun k =>
      ((hv_L2 (seq k)).norm.integrable_sq.const_mul 2).add (hf.norm.integrable_sq.const_mul 2)
    have hF_int : ∀ k, Integrable (F k) volume := fun k => (h12_int k).sub (hdiff_int k)
    have hfat := fatou_nonneg_bound (F := F) (f := fun x => 4 * ‖f x‖ ^ 2)
      hF_nn (fun x => by positivity)
      (fun k => (hF_int k).aestronglyMeasurable.aemeasurable)
      (hf.norm.integrable_sq.const_mul 4) hF_int
      (by
        filter_upwards [hv_ae] with x hx
        have hsub : Tendsto (fun k => v (seq k) x) atTop (𝓝 (f x)) := hx.comp hseq_mono.tendsto_atTop
        have h1 : Tendsto (fun k => 2 * ‖v (seq k) x‖ ^ 2 + 2 * ‖f x‖ ^ 2 - ‖v (seq k) x - f x‖ ^ 2)
            atTop (𝓝 (2 * ‖f x‖ ^ 2 + 2 * ‖f x‖ ^ 2 - ‖f x - f x‖ ^ 2)) :=
          (((hsub.norm.pow 2).const_mul 2).add tendsto_const_nhds).sub ((hsub.sub tendsto_const_nhds).norm.pow 2)
        simpa only [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero, show 2 * ‖f x‖ ^ 2 + 2 * ‖f x‖ ^ 2 = 4 * ‖f x‖ ^ 2 by ring] using h1)
      (B := fun _ => 4 * (∫ x : E3, ‖f x‖ ^ 2) - ε)
      (fun k => by
        dsimp only [F]
        rw [integral_sub (h12_int k) (hdiff_int k),
          integral_add ((hv_L2 (seq k)).norm.integrable_sq.const_mul 2) (hf.norm.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
        linarith [hv_mass (seq k), hseq_eps k])
      tendsto_const_nhds
    rw [integral_const_mul] at hfat
    linarith
  exact ⟨v, fun n => (1 + r n) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2) + 6 * K ^ 2 * r n * (∫ x : E3, ‖f x‖ ^ 2),
    hv1, hv_cs, hv_L2, hFi, hv_mass, hv_grad, hG_tend, hv_ae, hL2_tend⟩

-- Z = 1 hydrogen spectral gap for all f ∈ H¹(ℝ³)
set_option maxHeartbeats 800000 in
private lemma gap_H1_one {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2) (hg : ∀ a, MemLp (g a) 2) (hfg : IsWeakGrad f g) :
    0 ≤ (1 / 2 : ℝ) * dirichlet f - (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (1 / 8 : ℝ) * (inner2 f f).re + (3 / 8 : ℝ) * ‖inner2 u1 f‖ ^ 2 := by
  obtain ⟨v, G, hv1, hv_cs, hv_L2, hFi, hv_mass, hv_grad, hG_tend, hv_ae, hL2_tend⟩ :=
    h1_smooth_approx hf hg hfg
  have hov_t : Tendsto (fun n => ‖inner2 u1 (v n)‖ ^ 2) atTop (𝓝 (‖inner2 u1 f‖ ^ 2)) := by
    have hrt0 : Tendsto (fun n => Real.sqrt (∫ x, ‖u1 x‖ ^ 2) * Real.sqrt (∫ x, ‖v n x - f x‖ ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => Real.sqrt (∫ x, ‖v n x - f x‖ ^ 2)) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp hL2_tend
        rwa [Real.sqrt_zero] at this
      simpa only [mul_zero] using h1.const_mul (Real.sqrt (∫ x, ‖u1 x‖ ^ 2))
    have hdiff : Tendsto (fun n => inner2 u1 (v n) - inner2 u1 f) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hrt0
      have heq : inner2 u1 (v n) - inner2 u1 f = ∫ x, star (u1 x) * (v n x - f x) := by
        unfold inner2
        have hi1 : Integrable (fun x : E3 => star (u1 x) * v n x) volume :=
          u1_memLp_and_norm.1.star.integrable_mul (hv_L2 n)
        have hi2 : Integrable (fun x : E3 => star (u1 x) * f x) volume :=
          u1_memLp_and_norm.1.star.integrable_mul hf
        rw [← integral_sub hi1 hi2]
        exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
      rw [heq]
      have h1 : ‖∫ x, star (u1 x) * (v n x - f x)‖ ≤ ∫ x, ‖u1 x‖ * ‖v n x - f x‖ :=
        (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [norm_mul, norm_star])))
      have h2 : (∫ x, ‖u1 x‖ * ‖v n x - f x‖) ^ 2 ≤ (∫ x, ‖u1 x‖ ^ 2) * (∫ x, ‖v n x - f x‖ ^ 2) := by
        have ha : Integrable (fun x : E3 => ‖u1 x‖ ^ 2) volume := u1_memLp_and_norm.1.norm.integrable_sq
        have hb : Integrable (fun x : E3 => ‖v n x - f x‖ ^ 2) volume := ((hv_L2 n).sub hf).norm.integrable_sq
        have hab : Integrable (fun x : E3 => ‖u1 x‖ * ‖v n x - f x‖) volume :=
          u1_memLp_and_norm.1.norm.integrable_mul ((hv_L2 n).sub hf).norm
        have hq : ∀ s : ℝ, 0 ≤ s ^ 2 * (∫ x, ‖u1 x‖ ^ 2) + 2 * s * (∫ x, ‖u1 x‖ * ‖v n x - f x‖) + (∫ x, ‖v n x - f x‖ ^ 2) := fun s => by
          have hpt : (fun x => (s * ‖u1 x‖ + ‖v n x - f x‖) ^ 2) = fun x => s ^ 2 * ‖u1 x‖ ^ 2 + 2 * s * (‖u1 x‖ * ‖v n x - f x‖) + ‖v n x - f x‖ ^ 2 := by ext x; ring
          have hnn : 0 ≤ ∫ x, (s * ‖u1 x‖ + ‖v n x - f x‖) ^ 2 := integral_nonneg fun _ => sq_nonneg _
          have h12 : Integrable (fun x : E3 => s ^ 2 * ‖u1 x‖ ^ 2 + 2 * s * (‖u1 x‖ * ‖v n x - f x‖)) volume :=
            (ha.const_mul (s ^ 2)).add (hab.const_mul (2 * s))
          rw [hpt, integral_add h12 hb, integral_add (ha.const_mul (s ^ 2)) (hab.const_mul (2 * s)), integral_const_mul, integral_const_mul] at hnn
          linarith
        have hu1_1 : ∫ x, ‖u1 x‖ ^ 2 = 1 := by
          have := u1_memLp_and_norm.2; rw [inner_self_mass] at this; exact_mod_cast this
        have hmin := hq (-(∫ x, ‖u1 x‖ * ‖v n x - f x‖))
        rw [hu1_1] at hmin ⊢; nlinarith
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at h3
      exact h1.trans h3
    have ht : Tendsto (fun n => inner2 u1 (v n)) atTop (𝓝 (inner2 u1 f)) := by
      have hsum := hdiff.add (tendsto_const_nhds (x := inner2 u1 f))
      rw [zero_add] at hsum
      exact hsum.congr (fun n => sub_add_cancel _ _)
    exact (ht.norm).pow 2
  let B : ℕ → ℝ := fun n =>
    (1 / 2 : ℝ) * G n + (1 / 8 : ℝ) * (∫ x : E3, ‖f x‖ ^ 2) + (3 / 8 : ℝ) * ‖inner2 u1 (v n)‖ ^ 2
  have hB_tend : Tendsto B atTop (𝓝
      ((1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2) +
       (1 / 8 : ℝ) * (∫ x : E3, ‖f x‖ ^ 2) + (3 / 8 : ℝ) * ‖inner2 u1 f‖ ^ 2)) :=
    ((hG_tend.const_mul (1 / 2 : ℝ)).add tendsto_const_nhds).add (hov_t.const_mul (3 / 8 : ℝ))
  have hf_att_int : Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) volume := by
    have hh := (coulomb_grad_bound ⟨hf, hg, hfg⟩ 0).1
    simp only [sub_zero] at hh
    exact hh.congr (Eventually.of_forall fun x => by ring)
  have hfatou := fatou_nonneg_bound
    (F := fun n x => (1 : ℝ) / ‖x‖ * ‖v n x‖ ^ 2)
    (f := fun x => (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2)
    (fun n x => by positivity) (fun x => by positivity)
    (fun n => (hFi n).aestronglyMeasurable.aemeasurable) hf_att_int hFi
    (by filter_upwards [hv_ae] with x hx; exact ((hx.norm.pow 2).const_mul ((1 : ℝ) / ‖x‖)))
    (fun n => by
      have hgap := gap_smooth_compact (hv1 n) (hv_cs n)
      have hm := hv_mass n
      have hgr := hv_grad n
      dsimp only [B]; linarith)
    hB_tend
  have hdir : dirichlet f = ∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2 := by
    rw [he_dir hf hg hfg]; simp_rw [inner_self_mass, Complex.ofReal_re]
  rw [hdir, inner_self_mass, Complex.ofReal_re]
  linarith

/-! ### Section 5: Scaling from Z = 1 to general nuclear charge Z ≥ 2 -/

private lemma gap_H1_Z (Z : ℕ) (hZ : 2 ≤ Z) :
    let u := fun x : E3 => ((Real.sqrt ((Z : ℝ) ^ 3 / π) * Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
    MemLp u 2 ∧ inner2 u u = 1 ∧
    ∀ f : E3 → ℂ, (MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g) →
      0 ≤ ((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (Z : ℝ) ^ 2 / 8 * (inner2 f f).re +
        3 * (Z : ℝ) ^ 2 / 8 * ‖inner2 u f‖ ^ 2 := by
  intro u
  have hZp : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hZne : (Z : ℝ) ≠ 0 := hZp.ne'
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hu_scale : ∀ x : E3, u x = ((Real.sqrt ((Z : ℝ) ^ 3) : ℝ) : ℂ) * u1 ((Z : ℝ) • x) := by
    intro x
    simp only [u, u1, norm_smul, Real.norm_of_nonneg hZp.le]
    have h1 : Real.sqrt ((Z : ℝ) ^ 3 / π) = Real.sqrt ((Z : ℝ) ^ 3) * Real.sqrt (1 / π) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (Z : ℝ) ^ 3), mul_one_div]
    rw [h1, neg_mul]; push_cast; ring
  have hu_cont : Continuous u := by unfold u; fun_prop
  have hu_norm_sq : ∫ x : E3, ‖u x‖ ^ 2 = 1 := by
    have hpt : (fun x : E3 => ‖u x‖ ^ 2) = fun x => (Z : ℝ) ^ 3 * ‖u1 ((Z : ℝ) • x)‖ ^ 2 := by
      ext x
      rw [hu_scale x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z : ℝ) ^ 3)]
    rw [hpt, integral_const_mul, Measure.integral_comp_smul (μ := volume) (fun x => ‖u1 x‖ ^ 2) (Z : ℝ), hdim,
        smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hZp 3))]
    have hu1_1 : ∫ x : E3, ‖u1 x‖ ^ 2 = 1 := by
      have h := u1_memLp_and_norm.2; rw [inner_self_mass] at h; exact Complex.ofReal_injective h
    rw [hu1_1, mul_one, mul_inv_cancel₀ (pow_ne_zero 3 hZne)]
  have hu_L2 : MemLp u 2 := by
    rw [memLp_two_iff_integrable_sq_norm hu_cont.aestronglyMeasurable]
    have hpt : (fun x : E3 => ‖u x‖ ^ 2) = fun x => (Z : ℝ) ^ 3 * ‖u1 ((Z : ℝ) • x)‖ ^ 2 := by
      ext x
      rw [hu_scale x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z : ℝ) ^ 3)]
    rw [hpt]
    exact (u1_memLp_and_norm.1.norm.integrable_sq.comp_smul hZne).const_mul ((Z : ℝ) ^ 3)
  refine ⟨hu_L2, by rw [inner_self_mass, hu_norm_sq, Complex.ofReal_one], ?_⟩
  rintro f ⟨hf, g, hg, hfg⟩
  -- Rescale h(y) = f(Z⁻¹ • y), k_a(y) = Z⁻¹ * g_a(Z⁻¹ • y)
  let h : E3 → ℂ := fun y => f ((Z : ℝ)⁻¹ • y)
  let k : Fin 3 → E3 → ℂ := fun a y => (((Z : ℝ)⁻¹ : ℝ) : ℂ) * g a ((Z : ℝ)⁻¹ • y)
  have hh_L2 : MemLp h 2 := by
    have hmeas : AEStronglyMeasurable h volume :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hZne))
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    exact hf.norm.integrable_sq.comp_smul (inv_ne_zero hZne)
  have hk_L2 : ∀ a, MemLp (k a) 2 := fun a => by
    have hmeas : AEStronglyMeasurable (fun y => g a ((Z : ℝ)⁻¹ • y)) volume :=
      (hg a).aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hZne))
    have h1 : MemLp (fun y => g a ((Z : ℝ)⁻¹ • y)) 2 :=
      (memLp_two_iff_integrable_sq_norm hmeas).mpr ((hg a).norm.integrable_sq.comp_smul (inv_ne_zero hZne))
    exact h1.const_mul _
  have hhk : IsWeakGrad h k := by
    intro ψ hψ hψs a
    let ψZ : E3 → ℝ := fun x => ψ ((Z : ℝ) • x)
    have hψZ_cd : ContDiff ℝ 1 ψZ := hψ.comp (contDiff_const_smul (Z : ℝ))
    have hψZ_cs : HasCompactSupport ψZ := hψs.comp_homeomorph (Homeomorph.smulOfNeZero (Z : ℝ) hZne)
    have hψZ_df : ∀ x : E3, fderiv ℝ ψZ x (EuclideanSpace.single a 1) =
        (Z : ℝ) * fderiv ℝ ψ ((Z : ℝ) • x) (EuclideanSpace.single a 1) := by
      intro x
      have hd : HasFDerivAt ψZ
          ((fderiv ℝ ψ ((Z : ℝ) • x)).comp ((Z : ℝ) • ContinuousLinearMap.id ℝ E3)) x :=
        (hψ.differentiable one_ne_zero ((Z : ℝ) • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (Z : ℝ))
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    have hwg := hfg ψZ hψZ_cd hψZ_cs a
    simp_rw [hψZ_df] at hwg
    have hL : (∫ y : E3, h y * (fderiv ℝ ψ y (EuclideanSpace.single a 1) : ℂ)) =
        ((Z : ℝ) ^ 2 : ℂ) * (∫ x : E3, f x * (((Z : ℝ) * fderiv ℝ ψ ((Z : ℝ) • x) (EuclideanSpace.single a 1) : ℝ) : ℂ)) := by
      have hsub := Measure.integral_comp_inv_smul (μ := volume)
        (fun y : E3 => f y * (fderiv ℝ ψ ((Z : ℝ) • y) (EuclideanSpace.single a 1) : ℂ)) (Z : ℝ)
      simp only [hdim, smul_inv_smul₀ hZne, abs_of_pos (pow_pos hZp 3), Complex.real_smul] at hsub
      change (∫ y : E3, f ((Z : ℝ)⁻¹ • y) * (fderiv ℝ ψ y (EuclideanSpace.single a 1) : ℂ)) = _
      rw [hsub]
      have hpull : (∫ x : E3, f x * (((Z : ℝ) * fderiv ℝ ψ ((Z : ℝ) • x) (EuclideanSpace.single a 1) : ℝ) : ℂ)) =
          (Z : ℂ) * ∫ x : E3, f x * (fderiv ℝ ψ ((Z : ℝ) • x) (EuclideanSpace.single a 1) : ℂ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_); push_cast; ring
      rw [hpull]; push_cast; ring
    have hR : (∫ y : E3, k a y * (ψ y : ℂ)) =
        ((Z : ℝ) ^ 2 : ℂ) * (∫ x : E3, g a x * (ψZ x : ℂ)) := by
      have hsub := Measure.integral_comp_inv_smul (μ := volume)
        (fun x : E3 => g a x * (ψ ((Z : ℝ) • x) : ℂ)) (Z : ℝ)
      simp only [hdim, smul_inv_smul₀ hZne, abs_of_pos (pow_pos hZp 3), Complex.real_smul] at hsub
      dsimp only [k, ψZ]
      have hrew : (fun y : E3 => (((Z : ℝ)⁻¹ : ℝ) : ℂ) * g a ((Z : ℝ)⁻¹ • y) * (ψ y : ℂ)) =
          fun y => (((Z : ℝ)⁻¹ : ℝ) : ℂ) * (g a ((Z : ℝ)⁻¹ • y) * (ψ y : ℂ)) := by
        ext y; ring
      rw [hrew, integral_const_mul, hsub]
      have hZneC : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZne
      push_cast; field_simp
    rw [hL, hR, hwg]; ring
  -- Apply gap_H1_one to (h, k) and scale back!
  have h1 := gap_H1_one hh_L2 hk_L2 hhk
  have hdir_h : dirichlet h = (Z : ℝ) * dirichlet f := by
    rw [he_dir hh_L2 hk_L2 hhk, he_dir hf hg hfg]
    simp_rw [inner_self_mass, Complex.ofReal_re]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpt : (fun y : E3 => ‖k a y‖ ^ 2) = fun y => (Z : ℝ)⁻¹ ^ 2 * ‖g a ((Z : ℝ)⁻¹ • y)‖ ^ 2 := by
      ext y; simp [k, mul_pow]
    rw [hpt, integral_const_mul, Measure.integral_comp_inv_smul (μ := volume) (fun x => ‖g a x‖ ^ 2) (Z : ℝ),
        hdim, smul_eq_mul, abs_of_pos (pow_pos hZp 3)]
    field_simp
  have hatt_h : (∫ y : E3, (1 : ℝ) / ‖y‖ * ‖h y‖ ^ 2) = (Z : ℝ) * (∫ x : E3, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) := by
    have hpt : (fun y : E3 => (1 : ℝ) / ‖y‖ * ‖h y‖ ^ 2) =
        fun y => (Z : ℝ)⁻¹ * ((1 : ℝ) / ‖(Z : ℝ)⁻¹ • y‖ * ‖f ((Z : ℝ)⁻¹ • y)‖ ^ 2) := by
      ext y
      simp only [h, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZp.le)]
      by_cases hy : ‖y‖ = 0
      · simp [hy]
      · field_simp
    rw [hpt, integral_const_mul, Measure.integral_comp_inv_smul (μ := volume) (fun x => (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) (Z : ℝ),
        hdim, smul_eq_mul, abs_of_pos (pow_pos hZp 3)]
    have hpull : (∫ x : E3, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) = (Z : ℝ) * ∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2 := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
    rw [hpull]; field_simp
  have hmass_h : (inner2 h h).re = (Z : ℝ) ^ 3 * (inner2 f f).re := by
    rw [inner_self_mass, inner_self_mass, Complex.ofReal_re, Complex.ofReal_re]
    have := Measure.integral_comp_inv_smul (μ := volume) (fun x : E3 => ‖f x‖ ^ 2) (Z : ℝ)
    simpa [h, hdim, abs_of_pos (pow_pos hZp 3)] using this
  have hov_h : ‖inner2 u1 h‖ ^ 2 = (Z : ℝ) ^ 3 * ‖inner2 u f‖ ^ 2 := by
    unfold inner2
    have hsub := Measure.integral_comp_inv_smul (μ := volume) (fun x : E3 => star (u1 ((Z : ℝ) • x)) * f x) (Z : ℝ)
    simp only [hdim, smul_inv_smul₀ hZne, abs_of_pos (pow_pos hZp 3), Complex.real_smul] at hsub
    change ‖∫ y : E3, star (u1 y) * f ((Z : ℝ)⁻¹ • y)‖ ^ 2 = _
    rw [hsub]
    have huf : (∫ x : E3, star (u x) * f x) =
        ((Real.sqrt ((Z : ℝ) ^ 3) : ℝ) : ℂ) * ∫ x : E3, star (u1 ((Z : ℝ) • x)) * f x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hu_scale x, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [huf, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hZp.le 3), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z : ℝ) ^ 3)]
    ring
  rw [hdir_h, hatt_h, hmass_h, hov_h] at h1
  have hfac : (1 / 2 : ℝ) * ((Z : ℝ) * dirichlet f) - (Z : ℝ) * (∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
      (1 / 8 : ℝ) * ((Z : ℝ) ^ 3 * (inner2 f f).re) + (3 / 8 : ℝ) * ((Z : ℝ) ^ 3 * ‖inner2 u f‖ ^ 2) =
      (Z : ℝ) * (((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (Z : ℝ) ^ 2 / 8 * (inner2 f f).re + 3 * (Z : ℝ) ^ 2 / 8 * ‖inner2 u f‖ ^ 2) := by ring
  rw [hfac] at h1
  exact nonneg_of_mul_nonneg_right h1 hZp


/-! Rational polynomials as lists, with exact integrals against exponentials. -/
private def ladd : List ℚ → List ℚ → List ℚ
  | [], b => b
  | x :: a, b => match b with
    | [] => x :: a
    | y :: b => (x + y) :: ladd a b
private def lsm (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | x :: a => (c * x) :: lsm c a
private def lmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: a, b => ladd (lsm x b) (0 :: lmul a b)
private def lder : List ℚ → List ℚ
  | [] => []
  | _ :: a => ladd a (0 :: lder a)
private def lJ (a : ℚ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | n, c :: l => c * ((n.factorial : ℚ) / a ^ (n + 1)) + lJ a (n + 1) l
private def lanti (a : ℚ) (l : List ℚ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => lsm (-1 / a) (ladd l (lsm (-1) (lder (lanti a l n))))
private def lzero : List ℚ → Bool
  | [] => true
  | x :: a => decide (x = 0) && lzero a
private noncomputable def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: l, r => (c : ℝ) + r * ev l r

private lemma ev_add (a b : List ℚ) (r : ℝ) : ev (ladd a b) r = ev a r + ev b r := by
  induction a generalizing b with
  | nil => simp [ladd, ev]
  | cons x a ih => cases b with
    | nil => simp [ladd, ev]
    | cons y b => simp only [ladd, ev, ih]; push_cast; ring
private lemma ev_sm (c : ℚ) (a : List ℚ) (r : ℝ) : ev (lsm c a) r = c * ev a r := by
  induction a with
  | nil => simp [lsm, ev]
  | cons x a ih => simp only [lsm, ev, ih]; push_cast; ring
private lemma ev_X (a : List ℚ) (r : ℝ) : ev (0 :: a) r = r * ev a r := by simp [ev]
private lemma ev_mul (a b : List ℚ) (r : ℝ) : ev (lmul a b) r = ev a r * ev b r := by
  induction a with
  | nil => simp [lmul, ev]
  | cons x a ih => simp only [lmul, ev_add, ev_sm, ev_X, ih, ev]; ring
private lemma ev_zero {a : List ℚ} (h : lzero a = true) (r : ℝ) : ev a r = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [lzero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [ev, h.1, ih h.2]
private lemma ev_der (a : List ℚ) (r : ℝ) : HasDerivAt (ev a) (ev (lder a) r) r := by
  induction a with
  | nil => simpa [lder, ev] using hasDerivAt_const r (0 : ℝ)
  | cons x a ih =>
    have h := ((hasDerivAt_id r).mul ih).const_add (x : ℝ)
    have e : ev (lder (x :: a)) r = 1 * ev a r + id r * ev (lder a) r := by
      simp only [lder, ev_add, ev_X, id]; ring
    rw [e]
    exact h

private noncomputable def pe (l : List ℚ) (a : ℚ) (r : ℝ) : ℝ := ev l r * Real.exp (-(a : ℝ) * r)

private lemma pe_mul (l m : List ℚ) (a b : ℚ) (r : ℝ) :
    pe l a r * pe m b r = pe (lmul l m) (a + b) r := by
  unfold pe
  rw [ev_mul, show -(((a + b : ℚ)) : ℝ) * r = -(a : ℝ) * r + -(b : ℝ) * r by push_cast; ring,
    Real.exp_add]
  ring
private def dl (a : ℚ) (l : List ℚ) : List ℚ := ladd (lder l) (lsm (-a) l)
private lemma pe_der (l : List ℚ) (a : ℚ) (r : ℝ) :
    HasDerivAt (pe l a) (pe (dl a l) a r) r := by
  have h1 : HasDerivAt (fun r : ℝ => Real.exp (-(a : ℝ) * r))
      (Real.exp (-(a : ℝ) * r) * (-(a : ℝ) * 1)) r :=
    ((hasDerivAt_id r).const_mul (-(a : ℝ))).exp
  have e : pe (dl a l) a r = ev (lder l) r * Real.exp (-(a : ℝ) * r) +
      ev l r * (Real.exp (-(a : ℝ) * r) * (-(a : ℝ) * 1)) := by
    simp only [pe, dl, ev_add, ev_sm]; push_cast; ring
  rw [e]
  exact (ev_der l r).mul h1

private lemma pe_int_aux {a : ℚ} (ha : 0 < a) (l : List ℚ) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * pe l a r) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0 : ℝ), r ^ n * pe l a r = (lJ a n l : ℝ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  induction l generalizing n with
  | nil => simp [pe, ev, lJ]
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih (n + 1)
    have e : (fun r : ℝ => r ^ n * pe (c :: l) a r) =
        fun r => (c : ℝ) * (r ^ n * Real.exp (-(a : ℝ) * r)) + r ^ (n + 1) * pe l a r := by
      funext r; simp only [pe, ev]; ring
    have hv : ∫ r in Set.Ioi (0 : ℝ), r ^ n * Real.exp (-(a : ℝ) * r) =
        (n.factorial : ℝ) / (a : ℝ) ^ (n + 1) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := (a : ℝ))
        (by positivity) haR
      rw [Real.Gamma_nat_eq_factorial] at h
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
      rw [show (n.factorial : ℝ) / (a : ℝ) ^ (n + 1) = (1 / (a : ℝ)) ^ (n + 1) * n.factorial by
        rw [one_div, inv_pow]; ring, ← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
      congr 2; ring
    have hi : IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(a : ℝ) * r)) (Set.Ioi 0) := by
      by_contra hc
      have h0 := integral_undef hc
      rw [hv] at h0
      have : (0 : ℝ) < (n.factorial : ℝ) / (a : ℝ) ^ (n + 1) := by positivity
      linarith
    rw [e]
    refine ⟨(hi.const_mul _).add h1, ?_⟩
    rw [integral_add (hi.const_mul _) h1, integral_const_mul, hv, h2]
    simp only [lJ]; push_cast; ring

private lemma pe_int {a : ℚ} (ha : 0 < a) (l : List ℚ) :
    IntegrableOn (pe l a) (Set.Ioi 0) ∧ ∫ r in Set.Ioi (0 : ℝ), pe l a r = (lJ a 0 l : ℝ) := by
  simpa using pe_int_aux ha l 0

private lemma ev_bound (l : List ℚ) : ∀ d : ℝ, 0 < d →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → |ev l r| ≤ C * Real.exp (d * r) := by
  induction l with
  | nil => exact fun d _ => ⟨0, le_rfl, fun r _ => by simp [ev]⟩
  | cons c l ih =>
    intro d hd
    obtain ⟨C, hC, h⟩ := ih (d / 2) (by positivity)
    refine ⟨|(c : ℝ)| + 2 / d * C, by positivity, fun r hr => ?_⟩
    have h1 : (1 : ℝ) ≤ Real.exp (d * r) := Real.one_le_exp (by positivity)
    have h2 : r ≤ 2 / d * Real.exp (d / 2 * r) := by
      have h3 := Real.add_one_le_exp (d / 2 * r)
      have h4 : 2 / d * (d / 2 * r) = r := by field_simp
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / d by positivity)
      have h6 : 0 < 2 / d := by positivity
      nlinarith
    have h7 : Real.exp (d * r) = Real.exp (d / 2 * r) * Real.exp (d / 2 * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |ev (c :: l) r| ≤ |(c : ℝ)| + r * |ev l r| := by
          simp only [ev]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hr]
      _ ≤ |(c : ℝ)| * Real.exp (d * r) +
          (2 / d * Real.exp (d / 2 * r)) * (C * Real.exp (d / 2 * r)) := by
          gcongr
          · exact le_mul_of_one_le_right (abs_nonneg _) h1
          · exact h r hr
      _ = _ := by rw [h7]; ring

private lemma pe_bound (l : List ℚ) {a : ℚ} {b : ℝ} (hb : b < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → |pe l a r| ≤ C * Real.exp (-b * r) := by
  obtain ⟨C, hC, h⟩ := ev_bound l ((a : ℝ) - b) (by linarith)
  refine ⟨C, hC, fun r hr => ?_⟩
  unfold pe
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ C * Real.exp (((a : ℝ) - b) * r) * Real.exp (-(a : ℝ) * r) := by
        gcongr; exact h r hr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma pe_cont (l : List ℚ) (a : ℚ) : Continuous (pe l a) :=
  continuous_iff_continuousAt.mpr fun r => (pe_der l a r).continuousAt

private lemma pe_tendsto (l : List ℚ) {a : ℚ} (ha : 0 < a) : Tendsto (pe l a) atTop (𝓝 0) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨C, hC, h⟩ := pe_bound l (a := a) (b := (a : ℝ) / 2) (by linarith)
  have h1 : Tendsto (fun r : ℝ => C * Real.exp (-((a : ℝ) / 2) * r)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ => -((a : ℝ) / 2) * r) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact h r hr

private lemma pe_ftc (l q : List ℚ) {a : ℚ} (ha : 0 < a)
    (hq : lzero (ladd (dl a q) (lsm (-1) l)) = true) (R : ℝ) (hR : 0 ≤ R) :
    (∫ r in Set.Ioc 0 R, pe l a r) = pe q a R - pe q a 0 ∧
    (∫ r in Set.Ioi R, pe l a r) = - pe q a R := by
  have hd : ∀ r, HasDerivAt (pe q a) (pe l a r) r := by
    intro r
    have h := ev_zero hq r
    rw [ev_add, ev_sm] at h
    push_cast at h
    have e : pe l a r = pe (dl a q) a r := by
      unfold pe
      rw [show ev l r = ev (dl a q) r by linarith]
    rw [e]
    exact pe_der q a r
  constructor
  · rw [← intervalIntegral.integral_of_le hR]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((pe_cont l a).intervalIntegrable _ _)
  · rw [integral_Ioi_of_hasDerivAt_of_tendsto (pe_cont q a).continuousWithinAt (fun r _ => hd r)
      ((pe_int ha l).1.mono_set (Set.Ioi_subset_Ioi hR)) (pe_tendsto q ha)]
    ring

/-! Integration by parts against test functions with a singular point at the origin. -/
private lemma st_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ (∀ t, |deriv Real.smoothTransition t| ≤ M) ∧
    (∀ t, 1 < t → deriv Real.smoothTransition t = 0) ∧
    (∀ t, t < 0 → deriv Real.smoothTransition t = 0) := by
  have h1 : ∀ t, 1 < t → deriv Real.smoothTransition t = 0 := by
    intro t ht
    have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    rw [this.deriv_eq]; simp
  have h0 : ∀ t, t < 0 → deriv Real.smoothTransition t = 0 := by
    intro t ht
    have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [this.deriv_eq]; simp
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, hM0, fun t => ?_, h1, h0⟩
  by_cases a : t < 0
  · rw [h0 t a]; simpa
  by_cases b : 1 < t
  · rw [h1 t b]; simpa
  exact hM t ⟨not_lt.mp a, not_lt.mp b⟩

private noncomputable def cutf (k t : ℝ) : ℝ :=
  Real.smoothTransition (k * t - 1) * Real.smoothTransition (2 - t / k)

private lemma cutf_contDiff (k : ℝ) : ContDiff ℝ 1 (cutf k) := by
  unfold cutf
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const k)))

private lemma cutf_abs (k t : ℝ) : |cutf k t| ≤ 1 := by
  unfold cutf
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

private lemma cutf_deriv (k t : ℝ) : HasDerivAt (cutf k)
    (deriv Real.smoothTransition (k * t - 1) * k * Real.smoothTransition (2 - t / k) +
      Real.smoothTransition (k * t - 1) * (deriv Real.smoothTransition (2 - t / k) * (-(1 / k)))) t := by
  have hS : ∀ s, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s := fun s =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt
  have a1 : HasDerivAt (fun t : ℝ => k * t - 1) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).sub_const 1
  have a2 : HasDerivAt (fun t : ℝ => 2 - t / k) (-(1 / k)) t := by
    simpa using ((hasDerivAt_id t).div_const k).const_sub 2
  exact ((hS _).comp t a1).mul ((hS _).comp t a2)

private lemma cutf_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ k t : ℝ, 1 ≤ k → 0 < t →
    |deriv (cutf k) t| ≤ M / t ∧ (2 < k * t → t < k → deriv (cutf k) t = 0 ∧ cutf k t = 1) := by
  obtain ⟨M, hM, hb, h1, h0⟩ := st_deriv_bound
  refine ⟨4 * M, by positivity, fun k t hk ht => ?_⟩
  have hk0 : 0 < k := by linarith
  rw [(cutf_deriv k t).deriv]
  constructor
  · have b1 : |deriv Real.smoothTransition (k * t - 1) * k| ≤ 2 * M / t := by
      by_cases h : 1 < k * t - 1
      · rw [h1 _ h]; simp; positivity
      · rw [abs_mul, abs_of_pos hk0, le_div_iff₀ ht, mul_assoc]
        calc _ ≤ M * 2 := by
              refine mul_le_mul (hb _) (by linarith) (by positivity) hM
          _ = _ := by ring
    have b2 : |deriv Real.smoothTransition (2 - t / k) * (-(1 / k))| ≤ 2 * M / t := by
      by_cases h : 2 - t / k < 0
      · rw [h0 _ h]; simp; positivity
      · rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / k), le_div_iff₀ ht, mul_assoc]
        calc _ ≤ M * 2 := by
              refine mul_le_mul (hb _) ?_ (by positivity) hM
              rw [one_div_mul_eq_div]; linarith
          _ = _ := by ring
    have c1 := Real.smoothTransition.nonneg (2 - t / k)
    have c2 := Real.smoothTransition.le_one (2 - t / k)
    have d1 := Real.smoothTransition.nonneg (k * t - 1)
    have d2 := Real.smoothTransition.le_one (k * t - 1)
    calc _ ≤ 2 * M / t * 1 + 1 * (2 * M / t) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul b1 (by rw [abs_of_nonneg c1]; exact c2) (abs_nonneg _) (by positivity)
          · rw [abs_mul]
            exact mul_le_mul (by rw [abs_of_nonneg d1]; exact d2) b2 (abs_nonneg _) zero_le_one
      _ = _ := by ring
  · intro h2 h3
    have e : t / k < 1 := (div_lt_one hk0).mpr h3
    constructor
    · rw [h1 _ (by linarith), h1 _ (by linarith)]; simp
    · unfold cutf
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private lemma ibp_ext {p : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hp : MemLp p 2)
    (hg : ∀ a, MemLp (g a) 2) (hw : IsWeakGrad p g)
    {h : E3 → ℝ} (hc : ContDiffOn ℝ 1 h {0}ᶜ) (a : Fin 3)
    (h2 : MemLp (fun x => (h x : ℂ)) 2) (h3 : MemLp (fun x => ((h x / ‖x‖ : ℝ) : ℂ)) 2)
    (h4 : MemLp (fun x => ((fderiv ℝ h x (EuclideanSpace.single a 1) : ℝ) : ℂ)) 2) :
    ∫ x, p x * ((fderiv ℝ h x (EuclideanSpace.single a 1) : ℝ) : ℂ) = -∫ x, g a x * (h x : ℂ) := by
  obtain ⟨M, hM, hb⟩ := cutf_deriv_bound
  let e : E3 := EuclideanSpace.single a 1
  have he : ‖e‖ = 1 := by simp [e]
  let k : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hk : ∀ n, 1 ≤ k n := fun n => by simp [k]
  let H : ℕ → E3 → ℝ := fun n x => cutf (k n) ‖x‖ * h x
  have hat : ∀ x : E3, x ≠ 0 → ContDiffAt ℝ 1 h x := fun x hx =>
    hc.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  have hH : ∀ n, ContDiff ℝ 1 (H n) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 : H n =ᶠ[𝓝 0] fun _ => 0 := by
        have hk0 : 0 < k n := by linarith [hk n]
        filter_upwards [Metric.ball_mem_nhds (0 : E3) (show 0 < 1 / k n by positivity)] with y hy
        rw [mem_ball_zero_iff, lt_div_iff₀ hk0] at hy
        simp only [H, cutf]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · exact ((cutf_contDiff (k n)).contDiffAt.comp x (contDiffAt_norm ℝ hx)).mul (hat x hx)
  have hS : ∀ n, HasCompactSupport (H n) := by
    intro n
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * k n)) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hh
    apply hx
    have hk0 : 0 < k n := by linarith [hk n]
    simp only [H, cutf]
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 - ‖x‖ / k n)]
    · simp
    · rw [sub_nonpos, le_div_iff₀ hk0]; linarith
  have hD : ∀ n x, x ≠ 0 → fderiv ℝ (H n) x e =
      cutf (k n) ‖x‖ * fderiv ℝ h x e + h x * (deriv (cutf (k n)) ‖x‖ * fderiv ℝ (fun y : E3 => ‖y‖) x e) := by
    intro n x hx
    have d1 : HasFDerivAt (fun y : E3 => ‖y‖) (fderiv ℝ (fun y : E3 => ‖y‖) x) x :=
      ((contDiffAt_norm ℝ hx (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
    have d2 : HasDerivAt (cutf (k n)) (deriv (cutf (k n)) ‖x‖) ‖x‖ :=
      ((cutf_contDiff (k n)).differentiable one_ne_zero _).hasDerivAt
    have d3 := d2.comp_hasFDerivAt x d1
    have d4 := d3.mul ((hat x hx).differentiableAt one_ne_zero).hasFDerivAt
    have d5 : fderiv ℝ (H n) x = _ := d4.fderiv
    rw [d5]
    simp [smul_eq_mul]
  have hN : ∀ x : E3, |fderiv ℝ (fun y : E3 => ‖y‖) x e| ≤ 1 := by
    intro x
    have := (fderiv ℝ (fun y : E3 => ‖y‖) x).le_opNorm e
    rw [he, mul_one] at this
    refine this.trans ?_
    simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E3)) (x₀ := x)
  have hne : ∀ᵐ x : E3, x ≠ 0 := by
    refine (ae_iff.mpr ?_)
    simp
  have hev : ∀ x : E3, x ≠ 0 → ∀ᶠ n in atTop, 2 < k n * ‖x‖ ∧ ‖x‖ < k n := by
    intro x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have t : Tendsto k atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    filter_upwards [t.eventually_gt_atTop (2 / ‖x‖), t.eventually_gt_atTop ‖x‖] with n h1 h2
    exact ⟨(div_lt_iff₀ hx0).mp h1, h2⟩
  have L1 : Tendsto (fun n => ∫ x, p x * ((fderiv ℝ (H n) x e : ℝ) : ℂ)) atTop
      (𝓝 (∫ x, p x * ((fderiv ℝ h x e : ℝ) : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖p x‖ * ‖((fderiv ℝ h x e : ℝ) : ℂ)‖ + M * (‖p x‖ * ‖((h x / ‖x‖ : ℝ) : ℂ)‖)) ?_ ?_ ?_ ?_
    · intro n
      refine hp.1.mul (Complex.continuous_ofReal.comp ?_).aestronglyMeasurable
      exact ((hH n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact (hp.norm.integrable_mul h4.norm).add ((hp.norm.integrable_mul h3.norm).const_mul M)
    · intro n
      filter_upwards [hne] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [norm_mul, ← mul_left_comm, ← mul_add]
      gcongr
      rw [hD n x hx, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have q := (hb (k n) ‖x‖ (hk n) hx0).1
      calc _ ≤ 1 * |fderiv ℝ h x e| + |h x| * (M / ‖x‖ * 1) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; gcongr; exact cutf_abs _ _
            · rw [abs_mul, abs_mul]; gcongr; exact hN x
        _ = _ := by rw [abs_div, abs_of_pos hx0]; ring
    · filter_upwards [hne] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx] with n hn
      have q := (hb (k n) ‖x‖ (hk n) hx0).2 hn.1 hn.2
      rw [hD n x hx, q.1, q.2]; simp
  have L2 : Tendsto (fun n => ∫ x, g a x * (H n x : ℂ)) atTop (𝓝 (∫ x, g a x * (h x : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g a x‖ * ‖(h x : ℂ)‖) ?_ ?_ ?_ ?_
    · intro n
      exact (hg a).1.mul (Complex.continuous_ofReal.comp (hH n).continuous).aestronglyMeasurable
    · exact (hg a).norm.integrable_mul h2.norm
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      gcongr
      rw [Complex.norm_real, Complex.norm_real, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutf_abs _ _)
    · filter_upwards [hne] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx] with n hn
      have q := (hb (k n) ‖x‖ (hk n) hx0).2 hn.1 hn.2
      simp only [H, q.2, one_mul]
  refine tendsto_nhds_unique L1 (L2.neg.congr fun n => ?_)
  exact (hw (H n) (hH n) (hS n) a).symm

/-! The potential of a radial density. -/
private lemma newton_theta {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hne : R ≠ r) :
    ∫ θ in Set.Ioo (0 : ℝ) π, Real.sin θ / Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ) =
      2 / max R r := by
  have hpos : ∀ θ : ℝ, 0 < R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ := by
    intro θ
    have h1 := Real.cos_le_one θ
    have h2 : 0 < (R - r) ^ 2 := by positivity [sub_ne_zero.mpr hne]
    have h3 : R * r * Real.cos θ ≤ R * r * 1 := by gcongr
    nlinarith
  have hd : ∀ θ : ℝ, HasDerivAt
      (fun θ => Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ) / (R * r))
      (Real.sin θ / Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ)) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ => R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ)
        (-(2 * R * r * -Real.sin θ)) θ := ((Real.hasDerivAt_cos θ).const_mul _).const_sub _
    have h2 := (h1.sqrt (hpos θ).ne').div_const (R * r)
    have h3 := Real.sqrt_pos.mpr (hpos θ)
    have e : Real.sin θ / Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ) =
        -(2 * R * r * -Real.sin θ) / (2 * Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ)) /
          (R * r) := by
      rw [div_div, div_eq_div_iff h3.ne' (by positivity)]; ring
    rw [e]
    exact h2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)]
  · rw [Real.cos_pi, Real.cos_zero,
      show R ^ 2 + r ^ 2 - 2 * R * r * -1 = (R + r) ^ 2 by ring,
      show R ^ 2 + r ^ 2 - 2 * R * r * 1 = (R - r) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [max_eq_right h.le, abs_of_neg (by linarith)]; field_simp; ring
    · rw [max_eq_left h.le, abs_of_pos (by linarith)]; field_simp; ring
  · refine Continuous.intervalIntegrable ?_ _ _
    exact Real.continuous_sin.div (by fun_prop) fun θ => (Real.sqrt_pos.mpr (hpos θ)).ne'

private lemma newton {f : ℝ → ℝ} {x : E3} (hx : x ≠ 0)
    (hi : Integrable (fun y : E3 => f ‖y‖ / dist x y)) :
    ∫ y : E3, f ‖y‖ / dist x y = 4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r / max ‖x‖ r := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let e : E3 := sphVec ‖x‖ 0 0
  have hen : ‖e‖ = ‖x‖ := norm_sphVec _ _ _ hR.le
  let T := Submodule.reflection (Submodule.span ℝ ({e - x} : Set E3))ᗮ
  have hT : T e = x := Submodule.reflection_sub hen
  have hc : (fun y : E3 => f ‖y‖ / dist e y) = (fun y : E3 => f ‖y‖ / dist x y) ∘ T := by
    funext y
    simp only [Function.comp, T.norm_map]
    rw [← hT, T.dist_map]
  have hi' : Integrable (fun y : E3 => f ‖y‖ / dist e y) := by
    rw [hc]
    exact (T.measurePreserving.integrable_comp_emb T.toMeasurableEquiv.measurableEmbedding).mpr hi
  have h0 : ∫ y : E3, f ‖y‖ / dist x y = ∫ y : E3, f ‖y‖ / dist e y := by
    rw [hc]
    exact (T.measurePreserving.integral_comp T.toMeasurableEquiv.measurableEmbedding
      (fun y : E3 => f ‖y‖ / dist x y)).symm
  have hdist : ∀ r θ φ : ℝ, dist e (sphVec r θ φ) =
      Real.sqrt (‖x‖ ^ 2 + r ^ 2 - 2 * ‖x‖ * r * Real.cos θ) := by
    intro r θ φ
    rw [EuclideanSpace.dist_eq]
    congr 1
    simp [e, sphVec, Fin.sum_univ_three, Real.dist_eq, sq_abs]
    linear_combination (r * Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [h0, integral_eq_spherical hi', ← integral_const_mul]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), r ≠ ‖x‖ :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with r hr1 hr
  have hr0 : (0 : ℝ) < r := hr
  have h1 : ∀ θ ∈ Set.Ioo (0 : ℝ) π, (∫ φ in Set.Ioo (0 : ℝ) (2 * π),
      (r ^ 2 * Real.sin θ) • (f ‖sphVec r θ φ‖ / dist e (sphVec r θ φ))) =
      (2 * π * r ^ 2 * f r) *
        (Real.sin θ / Real.sqrt (‖x‖ ^ 2 + r ^ 2 - 2 * ‖x‖ * r * Real.cos θ)) := by
    intro θ _
    simp_rw [hdist, norm_sphVec _ _ _ hr0.le]
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by rw [sub_zero]; positivity : (0 : ℝ) ≤ 2 * π - 0), sub_zero,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_const_mul,
    newton_theta hR hr0 (Ne.symm hr1)]
  ring

private lemma int_radial (f : ℝ → ℝ) :
    ∫ x : E3, f ‖x‖ = 4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [integral_fun_norm_addHaar volume f]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Measure.real,
    EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

private lemma int_radial_on (f : ℝ → ℝ) :
    Integrable (fun x : E3 => f ‖x‖) ↔ IntegrableOn (fun r => r ^ 2 * f r) (Set.Ioi (0 : ℝ)) := by
  have h := integrable_fun_norm_addHaar (volume : Measure E3) (f := f)
  simpa only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] using h

/-! Radial functions: square integrability and the Laplacian identity. -/
private lemma ne0_ae : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp

private lemma L2of {F H : E3 → ℝ} (hH : MemLp (fun x => (H x : ℂ)) 2) (hF : Measurable F)
    (h : ∀ x, x ≠ 0 → |F x| ≤ |H x|) : MemLp (fun x => (F x : ℂ)) 2 := by
  refine hH.mono (Complex.measurable_ofReal.comp hF).aestronglyMeasurable ?_
  filter_upwards [ne0_ae] with x hx
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h x hx

private lemma L2base (C : ℝ) {c : ℝ} (hc : 0 < c) :
    MemLp (fun x : E3 => ((C * Real.exp (-c * ‖x‖) / ‖x‖ : ℝ) : ℂ)) 2 := by
  have hm : Measurable (fun x : E3 => C * Real.exp (-c * ‖x‖) / ‖x‖) := by fun_prop
  apply (memLp_two_iff_integrable_sq_norm (Complex.measurable_ofReal.comp hm).aestronglyMeasurable).mpr
  have e : (fun x : E3 => ‖((C * Real.exp (-c * ‖x‖) / ‖x‖ : ℝ) : ℂ)‖ ^ 2) =
      fun x => (fun r : ℝ => (C * Real.exp (-c * r) / r) ^ 2) ‖x‖ := by
    funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change Integrable (fun x : E3 => ‖((C * Real.exp (-c * ‖x‖) / ‖x‖ : ℝ) : ℂ)‖ ^ 2)
  rw [e]
  refine (int_radial_on (fun r : ℝ => (C * Real.exp (-c * r) / r) ^ 2)).mpr ?_
  have h1 : IntegrableOn (fun r : ℝ => C ^ 2 * Real.exp (-(2 * c) * r)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0).const_mul _
  refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : (0 : ℝ) < r := hr
  dsimp only
  rw [show -(2 * c) * r = -c * r + -c * r by ring, Real.exp_add]
  field_simp

private lemma pe_meas (l : List ℚ) (a : ℚ) : Measurable (fun x : E3 => pe l a ‖x‖) :=
  ((pe_cont l a).comp continuous_norm).measurable

private lemma L2b (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    MemLp (fun x : E3 => ((pe l a ‖x‖ / ‖x‖ : ℝ) : ℂ)) 2 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨C, hC, h⟩ := pe_bound l (a := a) (b := (a : ℝ) / 2) (by linarith)
  refine L2of (L2base C (c := (a : ℝ) / 2) (by linarith)) ((pe_meas l a).div measurable_norm) ?_
  intro x _
  rw [abs_div, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity : 0 ≤ C * Real.exp (-((a : ℝ) / 2) * ‖x‖))]
  exact h _ (norm_nonneg _)

private lemma L2a (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    MemLp (fun x : E3 => ((pe l a ‖x‖ : ℝ) : ℂ)) 2 := by
  refine L2of (L2b (0 :: l) ha) (pe_meas l a) ?_
  intro x hx
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have : pe (0 :: l) a ‖x‖ / ‖x‖ = pe l a ‖x‖ := by
    unfold pe; rw [ev_X]; field_simp
  rw [this]

private lemma coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using EuclideanSpace.norm_eq x ▸ (PiLp.norm_apply_le x i)

private lemma coord_sum (x : E3) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

private lemma norm_deriv {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖) ((1 / ‖x‖) • (innerSL ℝ x)) x := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 := ((contDiffAt_norm ℝ hx (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := h1.pow 2
  have h3 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h4 := h2.unique h3
  have e : (1 / ‖x‖) • (innerSL ℝ x) = fderiv ℝ (fun y : E3 => ‖y‖) x := by
   ext v
   have h5 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) h4
   simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
     Nat.add_one_sub_one, pow_one, ContinuousLinearMap.coe_smul', Pi.smul_apply] at h5 ⊢
   rw [one_div, inv_mul_eq_iff_eq_mul₀ h0]
   linarith
  rw [e]
  exact h1

private lemma rad_deriv {q : ℝ → ℝ} {q' : ℝ} {x : E3} (hx : x ≠ 0) (hq : HasDerivAt q q' ‖x‖)
    (i : Fin 3) :
    fderiv ℝ (fun y : E3 => q ‖y‖) x (EuclideanSpace.single i 1) = q' * (x i / ‖x‖) := by
  have h : HasFDerivAt (fun y : E3 => q ‖y‖) _ x := hq.comp_hasFDerivAt x (norm_deriv hx)
  rw [h.fderiv]
  have k : (innerSL ℝ x) (EuclideanSpace.single i (1 : ℝ)) = x i := by
    simp [EuclideanSpace.inner_single_right]
  simp only [ContinuousLinearMap.smul_apply, k, smul_eq_mul]
  ring

private lemma rad_deriv2 {q : ℝ → ℝ} {q' : ℝ} {x : E3} (hx : x ≠ 0) (hq : HasDerivAt q q' ‖x‖)
    (i : Fin 3) :
    fderiv ℝ (fun y : E3 => q ‖y‖ * y i) x (EuclideanSpace.single i 1) =
      q' * (x i / ‖x‖) * x i + q ‖x‖ := by
  have h : HasFDerivAt (fun y : E3 => q ‖y‖) _ x := hq.comp_hasFDerivAt x (norm_deriv hx)
  have h2 : HasFDerivAt (fun y : E3 => y i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun y : E3 => q ‖y‖ * y i) _ x := h.mul h2
  rw [h3.fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

private lemma ev_contDiff (l : List ℚ) : ContDiff ℝ 1 (ev l) := by
  induction l with
  | nil => exact contDiff_const
  | cons c l ih => exact contDiff_const.add (contDiff_id.mul ih)

private lemma pe_contDiff (l : List ℚ) (a : ℚ) : ContDiff ℝ 1 (pe l a) :=
  (ev_contDiff l).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma test_grad {ψ : E3 → ℝ} (h1 : ContDiff ℝ 1 ψ) (h2 : HasCompactSupport ψ) :
    MemLp (fun x => (ψ x : ℂ)) 2 ∧
    (∀ i : Fin 3, MemLp (fun x => ((fderiv ℝ ψ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) 2) ∧
    IsWeakGrad (fun x => (ψ x : ℂ))
      (fun i x => ((fderiv ℝ ψ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) := by
  have hcd : ∀ {χ : E3 → ℝ}, ContDiff ℝ 1 χ → ∀ v : E3, Continuous (fun x => fderiv ℝ χ x v) :=
    fun h v => (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : ∀ v : E3, HasCompactSupport (fun x => fderiv ℝ ψ x v) := fun v =>
    HasCompactSupport.of_support_subset_isCompact (h2.fderiv ℝ) fun x hx =>
      subset_tsupport (fderiv ℝ ψ) fun h0 => hx (by simp [h0])
  refine ⟨(Complex.continuous_ofReal.comp h1.continuous).memLp_of_hasCompactSupport
      (h2.comp_left Complex.ofReal_zero), fun i =>
      (Complex.continuous_ofReal.comp (hcd h1 _)).memLp_of_hasCompactSupport
      ((hcs _).comp_left Complex.ofReal_zero), ?_⟩
  intro χ g1 g2 i
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
    (f := ψ) (g := χ) (v := EuclideanSpace.single i 1)
    (((hcd h1 _).mul g1.continuous).integrable_of_hasCompactSupport (hcs _).mul_right)
    ((h1.continuous.mul (hcd g1 _)).integrable_of_hasCompactSupport h2.mul_right)
    ((h1.continuous.mul g1.continuous).integrable_of_hasCompactSupport h2.mul_right)
    (fun x _ => h1.differentiable one_ne_zero x) (fun x _ => g1.differentiable one_ne_zero x)
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
  rw [h]; push_cast; rfl

private lemma pe_grad (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    (∀ i : Fin 3, MemLp (fun x : E3 => ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ)) 2) ∧
    IsWeakGrad (fun x => ((pe l a ‖x‖ : ℝ) : ℂ))
      (fun i x => ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ)) := by
  have hco : ∀ i : Fin 3, Measurable (fun x : E3 => x i) := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.measurable
  have hG : ∀ i : Fin 3, MemLp (fun x : E3 => ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ)) 2 := by
    intro i
    refine L2of (L2a (dl a l) ha) ((pe_meas _ _).mul ((hco i).div measurable_norm)) ?_
    intro x _
    rw [abs_mul, abs_div, abs_of_nonneg (norm_nonneg x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ (coord_le x i) (norm_nonneg _))
  refine ⟨hG, ?_⟩
  intro ψ h1 h2 i
  obtain ⟨t1, t2, t3⟩ := test_grad h1 h2
  have e : ∀ x : E3, x ≠ 0 → fderiv ℝ (fun y : E3 => pe l a ‖y‖) x (EuclideanSpace.single i 1) =
      pe (dl a l) a ‖x‖ * (x i / ‖x‖) := fun x hx => rad_deriv hx (pe_der l a _) i
  have hc : ContDiffOn ℝ 1 (fun y : E3 => pe l a ‖y‖) {0}ᶜ := fun x hx =>
    ((pe_contDiff l a).contDiffAt.comp x (contDiffAt_norm ℝ hx)).contDiffWithinAt
  have hae : (fun x : E3 => ((fderiv ℝ (fun y : E3 => pe l a ‖y‖) x (EuclideanSpace.single i 1) : ℝ) : ℂ))
      =ᵐ[volume] fun x => ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ) := by
    filter_upwards [ne0_ae] with x hx
    rw [e x hx]
  have h := ibp_ext t1 t2 t3 hc i (L2a l ha) (L2b l ha) ((memLp_congr_ae hae).mpr (hG i))
  have h' : (∫ x : E3, (ψ x : ℂ) * ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ)) =
      -∫ x, ((fderiv ℝ ψ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ((pe l a ‖x‖ : ℝ) : ℂ) := by
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  simp_rw [mul_comm (((pe l a ‖_‖ : ℝ) : ℂ))]
  simp_rw [mul_comm (((pe (dl a l) a ‖_‖ * _ : ℝ) : ℂ))]
  rw [h', neg_neg]

/-- Polarized kinetic energy of a radial exponential against any Sobolev function. -/
private lemma pe_kin (l : List ℚ) {a : ℚ} (ha : 0 < a) {p : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hp : MemLp p 2) (hg : ∀ i, MemLp (g i) 2) (hw : IsWeakGrad p g) :
    ∑ i, ∫ x, star (g i x) * ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ) =
      -∫ x, star (p x) *
        ((pe (dl a (dl a l)) a ‖x‖ + 2 * (pe (dl a l) a ‖x‖ / ‖x‖) : ℝ) : ℂ) := by
  have hco : ∀ i : Fin 3, Measurable (fun x : E3 => x i) := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.measurable
  set f1 := pe (dl a l) a with hf1
  set f2 := pe (dl a (dl a l)) a with hf2
  let D : Fin 3 → E3 → ℝ := fun i x =>
    f2 ‖x‖ * (x i / ‖x‖) ^ 2 + f1 ‖x‖ / ‖x‖ * (1 - (x i / ‖x‖) ^ 2)
  have hle : ∀ (x : E3) (i : Fin 3), (x i / ‖x‖) ^ 2 ≤ 1 := by
    intro x i
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_nonneg (norm_nonneg x)]
    exact div_le_one_of_le₀ (coord_le x i) (norm_nonneg _)
  have hD2 : ∀ i, MemLp (fun x => (D i x : ℂ)) 2 := by
    intro i
    have m1 : MemLp (fun x : E3 => ((f2 ‖x‖ * (x i / ‖x‖) ^ 2 : ℝ) : ℂ)) 2 := by
      refine L2of (L2a (dl a (dl a l)) ha)
        ((pe_meas _ _).mul (((hco i).div measurable_norm).pow_const 2)) ?_
      intro x _
      rw [abs_mul, abs_of_nonneg (sq_nonneg (x i / ‖x‖))]
      exact mul_le_of_le_one_right (abs_nonneg _) (hle x i)
    have m2 : MemLp (fun x : E3 => ((f1 ‖x‖ / ‖x‖ * (1 - (x i / ‖x‖) ^ 2) : ℝ) : ℂ)) 2 := by
      refine L2of (L2b (dl a l) ha) (((pe_meas _ _).div measurable_norm).mul
        (measurable_const.sub (((hco i).div measurable_norm).pow_const 2))) ?_
      intro x _
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hle x i))]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [sq_nonneg (x i / ‖x‖)])
    have := m1.add m2
    refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp this
    simp only [Pi.add_apply, D]; push_cast; ring
  have step : ∀ i, ∫ x, p x * (D i x : ℂ) =
      -∫ x, g i x * ((f1 ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ) := by
    intro i
    let q : ℝ → ℝ := fun r => f1 r / r
    let h : E3 → ℝ := fun y => q ‖y‖ * y i
    have hq : ∀ x : E3, x ≠ 0 → HasDerivAt q ((f2 ‖x‖ * ‖x‖ - f1 ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
      fun x hx => (pe_der (dl a l) a ‖x‖).div (hasDerivAt_id _) (norm_ne_zero_iff.mpr hx)
    have hc : ContDiffOn ℝ 1 h {0}ᶜ := by
      intro x hx
      have hn := contDiffAt_norm ℝ hx (n := 1)
      exact ((((pe_contDiff _ a).contDiffAt.comp x hn).div hn (norm_ne_zero_iff.mpr hx)).mul
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt).contDiffWithinAt
    have hh : ∀ x, h x = f1 ‖x‖ * (x i / ‖x‖) := fun x => by simp only [h, q]; ring
    have hae : (fun x : E3 => ((fderiv ℝ h x (EuclideanSpace.single i 1) : ℝ) : ℂ))
        =ᵐ[volume] fun x => (D i x : ℂ) := by
      filter_upwards [ne0_ae] with x hx
      have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      rw [rad_deriv2 hx (hq x hx) i]
      congr 1
      simp only [D, q]
      field_simp
      ring
    have k := ibp_ext hp hg hw hc i ?_ ?_ ((memLp_congr_ae hae).mpr (hD2 i))
    · simp_rw [hh] at k
      rw [← k]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [← hx]
    · simp_rw [hh]; exact (pe_grad l ha).1 i
    · simp_rw [hh]
      refine L2of (L2b (dl a l) ha)
        (((pe_meas _ _).mul ((hco i).div measurable_norm)).div measurable_norm) ?_
      intro x _
      rw [abs_div, abs_div, abs_mul, abs_div, abs_of_nonneg (norm_nonneg x)]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _)
        (div_le_one_of_le₀ (coord_le x i) (norm_nonneg _))
  have hsum : ∑ i, ∫ x, p x * (D i x : ℂ) =
      ∫ x, p x * ((f2 ‖x‖ + 2 * (f1 ‖x‖ / ‖x‖) : ℝ) : ℂ) := by
    rw [← integral_finsetSum _ (fun i _ =>
      (hp.integrable_mul (hD2 i) : Integrable (fun x => p x * (D i x : ℂ))))]
    refine integral_congr_ae ?_
    filter_upwards [ne0_ae] with x hx
    have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    congr 2
    have hs : ∑ i, (x i / ‖x‖) ^ 2 = 1 := by
      simp_rw [div_pow]
      rw [← Finset.sum_div, coord_sum, div_self (pow_ne_zero 2 h0)]
    simp only [D]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hs]
    simp; ring
  have conjI : ∀ (F : E3 → ℂ) (r : E3 → ℝ), ∫ x, star (F x) * (r x : ℂ) = star (∫ x, F x * (r x : ℂ)) := by
    intro F r
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  simp_rw [conjI]
  rw [← hsum, ← star_sum, ← star_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [step i, neg_neg]

/-! The exact rational test of a trial orbital. -/
private def hd0 : List ℚ → ℚ
  | [] => 0
  | c :: _ => c
private def P2 (P : List ℚ) : List ℚ := lmul P P
private def nu (z : ℚ) (P : List ℚ) : ℚ := lJ (z + z) 0 (0 :: 0 :: P2 P)
private def A1 (z : ℚ) (P : List ℚ) : List ℚ :=
  lanti (z + z) (0 :: 0 :: P2 P) ((P2 P).length + 3)
private def A2 (z : ℚ) (P : List ℚ) : List ℚ := lanti (z + z) (0 :: P2 P) ((P2 P).length + 2)
private def VP (z : ℚ) (P : List ℚ) : List ℚ :=
  lsm (1 / nu z P) (ladd (A1 z P) (lsm (-1) (0 :: A2 z P)))
private def R0 (Z : ℕ) (z : ℚ) (P : List ℚ) : List ℚ :=
  ladd (lsm (-1 / 2) (0 :: dl z (dl z P))) (ladd (lsm (-1) (dl z P)) (lsm (1 - (Z : ℚ)) P))
private def R2 (z : ℚ) (P : List ℚ) : List ℚ := lmul (VP z P) P
private def muq (Z : ℕ) (z : ℚ) (P : List ℚ) : ℚ :=
  (lJ (z + z) 0 (0 :: lmul P (R0 Z z P)) + lJ (z + (z + z + z)) 0 (0 :: lmul P (R2 z P))) / nu z P
private def R1 (Z : ℕ) (z : ℚ) (P : List ℚ) : List ℚ :=
  ladd (R0 Z z P) (lsm (-muq Z z P) (0 :: P))
private def res2 (Z : ℕ) (z : ℚ) (P : List ℚ) : ℚ :=
  (lJ (z + z) 0 (lmul (R1 Z z P) (R1 Z z P)) +
    2 * lJ (z + (z + z + z)) 0 (lmul (R1 Z z P) (R2 z P)) +
    lJ (z + z + z + (z + z + z)) 0 (lmul (R2 z P) (R2 z P))) / nu z P
private def Dq (z : ℚ) (P : List ℚ) : ℚ :=
  (lJ (z + z) 0 (0 :: P2 P) + lJ (z + z + (z + z)) 0 (0 :: lmul (VP z P) (P2 P))) / nu z P
private def Sj (Z : ℕ) (z : ℚ) (P : List ℚ) : ℚ := lJ ((Z : ℚ) + z) 0 (0 :: 0 :: lmul [1] P)

private def goodP (Z : ℕ) (z : ℚ) (P : List ℚ) (rho T : ℚ) : Prop :=
  0 < z ∧ 0 < nu z P ∧
  lzero (ladd (dl (z + z) (A1 z P)) (lsm (-1) (0 :: 0 :: P2 P))) = true ∧
  lzero (ladd (dl (z + z) (A2 z P)) (lsm (-1) (0 :: P2 P))) = true ∧
  hd0 (A1 z P) = -nu z P ∧
  lJ (z + z) 0 (0 :: lmul P (R1 Z z P)) + lJ (z + (z + z + z)) 0 (0 :: lmul P (R2 z P)) = 0 ∧
  0 < -(muq Z z P + (Z : ℚ) ^ 2 / 8) ∧ 0 ≤ rho ∧ 0 ≤ T ∧
  res2 Z z P ≤ (rho * -(muq Z z P + (Z : ℚ) ^ 2 / 8)) ^ 2 ∧ 0 < Sj Z z P ∧
  1 - 4 * (Z : ℚ) ^ 3 * Sj Z z P ^ 2 / nu z P ≤ T ^ 2 ∧
  (982 / 1000) ^ 2 * (1 + 4 * rho ^ 2 + 4 * rho * T) ≤ 4 * (Z : ℚ) ^ 3 * Sj Z z P ^ 2 / nu z P ∧
  2 * muq Z z P - Dq z P ≤ -(143 / 200) * (Z : ℚ) ^ 2

private lemma ev_at0 (l : List ℚ) : ev l 0 = hd0 l := by cases l <;> simp [ev, hd0]

private lemma pe_X (l : List ℚ) (a : ℚ) (r : ℝ) : pe (0 :: l) a r = r * pe l a r := by
  unfold pe; rw [ev_X]; ring
private lemma pe_add (l m : List ℚ) (a : ℚ) (r : ℝ) :
    pe (ladd l m) a r = pe l a r + pe m a r := by unfold pe; rw [ev_add]; ring
private lemma pe_sm (c : ℚ) (l : List ℚ) (a : ℚ) (r : ℝ) :
    pe (lsm c l) a r = c * pe l a r := by unfold pe; rw [ev_sm]; ring

private lemma int0 (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    Integrable (fun x : E3 => pe l a ‖x‖) ∧
    ∫ x : E3, pe l a ‖x‖ = 4 * π * (lJ a 0 (0 :: 0 :: l) : ℝ) := by
  have h := pe_int ha (0 :: 0 :: l)
  have e : ∀ r : ℝ, r ^ 2 * pe l a r = pe (0 :: 0 :: l) a r := fun r => by
    rw [pe_X, pe_X]; ring
  constructor
  · rw [int_radial_on (pe l a)]; simp_rw [e]; exact h.1
  · rw [int_radial (pe l a)]; simp_rw [e]; rw [h.2]

private lemma int1 (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    Integrable (fun x : E3 => pe l a ‖x‖ / ‖x‖) ∧
    ∫ x : E3, pe l a ‖x‖ / ‖x‖ = 4 * π * (lJ a 0 (0 :: l) : ℝ) := by
  have h := pe_int ha (0 :: l)
  have e : ∀ r ∈ Set.Ioi (0 : ℝ), pe (0 :: l) a r = r ^ 2 * (pe l a r / r) := fun r hr => by
    have : r ≠ 0 := (ne_of_gt hr)
    rw [pe_X]; field_simp
  constructor
  · exact (int_radial_on (fun r => pe l a r / r)).mpr (h.1.congr_fun e measurableSet_Ioi)
  · rw [int_radial (fun r => pe l a r / r), ← h.2, setIntegral_congr_fun measurableSet_Ioi e]

private lemma int2 (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    Integrable (fun x : E3 => pe l a ‖x‖ / ‖x‖ ^ 2) ∧
    ∫ x : E3, pe l a ‖x‖ / ‖x‖ ^ 2 = 4 * π * (lJ a 0 l : ℝ) := by
  have h := pe_int ha l
  have e : ∀ r ∈ Set.Ioi (0 : ℝ), pe l a r = r ^ 2 * (pe l a r / r ^ 2) := fun r hr => by
    have : r ≠ 0 := (ne_of_gt hr)
    field_simp
  constructor
  · exact (int_radial_on (fun r => pe l a r / r ^ 2)).mpr (h.1.congr_fun e measurableSet_Ioi)
  · rw [int_radial (fun r => pe l a r / r ^ 2), ← h.2, setIntegral_congr_fun measurableSet_Ioi e]

private lemma grad_smul {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsWeakGrad f g) (c : ℂ) :
    IsWeakGrad (fun x => c * f x) (fun i x => c * g i x) := by
  intro ψ h1 h2 i
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h ψ h1 h2 i, mul_neg]

private noncomputable def phi (s : ℝ) (z : ℚ) (P : List ℚ) (x : E3) : ℂ :=
  (s : ℂ) * ((pe P z ‖x‖ : ℝ) : ℂ)
private noncomputable def Gr (s : ℝ) (z : ℚ) (P : List ℚ) (i : Fin 3) (x : E3) : ℂ :=
  (s : ℂ) * ((pe (dl z P) z ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ)
private noncomputable def Vv (z : ℚ) (P : List ℚ) (x : E3) : ℝ :=
  (1 + pe (VP z P) (z + z) ‖x‖) / ‖x‖
private noncomputable def rs (s : ℝ) (Z : ℕ) (z : ℚ) (P : List ℚ) (x : E3) : ℂ :=
  (s : ℂ) * (((pe (R1 Z z P) z ‖x‖ + pe (R2 z P) (z + z + z) ‖x‖) / ‖x‖ : ℝ) : ℂ)

private lemma phi_H (s : ℝ) {z : ℚ} (hz : 0 < z) (P : List ℚ) :
    MemLp (phi s z P) 2 ∧ (∀ i, MemLp (Gr s z P i) 2) ∧ IsWeakGrad (phi s z P) (Gr s z P) :=
  ⟨(L2a P hz).const_mul _, fun i => ((pe_grad P hz).1 i).const_mul _,
    grad_smul (pe_grad P hz).2 _⟩

private lemma phi_sq (s : ℝ) (z : ℚ) (P : List ℚ) (x : E3) :
    ‖phi s z P x‖ ^ 2 = s ^ 2 * pe (P2 P) (z + z) ‖x‖ := by
  unfold phi P2
  rw [norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, ← pe_mul]; ring

private lemma phi_newton {s : ℝ} {z : ℚ} {P : List ℚ} (hz : 0 < z) (hn : 0 < nu z P)
    (h1 : lzero (ladd (dl (z + z) (A1 z P)) (lsm (-1) (0 :: 0 :: P2 P))) = true)
    (h2 : lzero (ladd (dl (z + z) (A2 z P)) (lsm (-1) (0 :: P2 P))) = true)
    (h3 : hd0 (A1 z P) = -nu z P) (hs : 4 * π * s ^ 2 = 1 / (nu z P : ℝ)) {x : E3} (hx : x ≠ 0) :
    ∫ y, ‖phi s z P y‖ ^ 2 / dist x y = Vv z P x := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hzz : 0 < z + z := by linarith
  have hn' : (nu z P : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hi : Integrable (fun y : E3 => (fun r => s ^ 2 * pe (P2 P) (z + z) r) ‖y‖ / dist x y) := by
    have h := (coulomb_grad_bound (phi_H s hz P) x).1
    refine h.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [phi_sq, dist_comm, dist_eq_norm]
  have h := newton (f := fun r => s ^ 2 * pe (P2 P) (z + z) r) hx hi
  simp_rw [phi_sq]
  refine h.trans ?_
  obtain ⟨a1, _⟩ := pe_ftc _ _ hzz h1 ‖x‖ hR.le
  obtain ⟨_, a2⟩ := pe_ftc _ _ hzz h2 ‖x‖ hR.le
  have e1 : ∀ r ∈ Set.Ioc (0 : ℝ) ‖x‖, r ^ 2 * (s ^ 2 * pe (P2 P) (z + z) r) / max ‖x‖ r =
      s ^ 2 / ‖x‖ * pe (0 :: 0 :: P2 P) (z + z) r := by
    intro r hr
    rw [max_eq_left hr.2, pe_X, pe_X]; ring
  have e2 : ∀ r ∈ Set.Ioi ‖x‖, r ^ 2 * (s ^ 2 * pe (P2 P) (z + z) r) / max ‖x‖ r =
      s ^ 2 * pe (0 :: P2 P) (z + z) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hR.trans hr).ne'
    rw [max_eq_right (le_of_lt hr), pe_X]; field_simp
  have i1 : IntegrableOn (fun r => s ^ 2 / ‖x‖ * pe (0 :: 0 :: P2 P) (z + z) r) (Set.Ioc 0 ‖x‖) :=
    ((pe_int hzz _).1.mono_set Set.Ioc_subset_Ioi_self).const_mul _
  have i2 : IntegrableOn (fun r => s ^ 2 * pe (0 :: P2 P) (z + z) r) (Set.Ioi ‖x‖) :=
    ((pe_int hzz _).1.mono_set (Set.Ioi_subset_Ioi hR.le)).const_mul _
  rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (i1.congr_fun (fun r hr => (e1 r hr).symm) measurableSet_Ioc)
    (i2.congr_fun (fun r hr => (e2 r hr).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc e1, setIntegral_congr_fun measurableSet_Ioi e2,
    integral_const_mul, integral_const_mul, a1, a2]
  have h0 : pe (A1 z P) (z + z) 0 = -(nu z P : ℝ) := by
    unfold pe; rw [ev_at0, h3]; simp
  rw [h0]
  unfold Vv VP
  rw [pe_sm, pe_add, pe_sm, pe_X]
  have hs' : s ^ 2 = 1 / (nu z P : ℝ) / (4 * π) := by
    rw [← hs]; field_simp
  rw [hs']
  push_cast
  field_simp
  ring

private lemma phi_cross {s : ℝ} (Z : ℕ) {z : ℚ} {P : List ℚ} (hz : 0 < z) {p : E3 → ℂ}
    {g : Fin 3 → E3 → ℂ} (hp : MemLp p 2) (hg : ∀ i, MemLp (g i) 2) (hw : IsWeakGrad p g) :
    (1 / 2 : ℂ) * (∑ i, ∫ x, star (g i x) * Gr s z P i x) -
        (∫ x, (((Z : ℝ) / ‖x‖ : ℝ) : ℂ) * (star (p x) * phi s z P x)) +
        (∫ x, (Vv z P x : ℂ) * (star (p x) * phi s z P x)) =
      (((muq Z z P : ℚ) : ℝ) : ℂ) * inner2 p (phi s z P) + inner2 p (rs s Z z P) := by
  have h3 : 0 < z + z + z := by linarith
  let f0 : E3 → ℂ := fun x => ((pe P z ‖x‖ : ℝ) : ℂ)
  let L0 : E3 → ℂ := fun x =>
    ((pe (dl z (dl z P)) z ‖x‖ + 2 * (pe (dl z P) z ‖x‖ / ‖x‖) : ℝ) : ℂ)
  let N0 : E3 → ℂ := fun x => ((pe P z ‖x‖ / ‖x‖ : ℝ) : ℂ)
  let W1 : E3 → ℂ := fun x => ((pe (R2 z P) (z + z + z) ‖x‖ / ‖x‖ : ℝ) : ℂ)
  let r0 : E3 → ℂ := fun x =>
    (((pe (R1 Z z P) z ‖x‖ + pe (R2 z P) (z + z + z) ‖x‖) / ‖x‖ : ℝ) : ℂ)
  have mf : MemLp f0 2 := L2a P hz
  have mN : MemLp N0 2 := L2b P hz
  have mW : MemLp W1 2 := L2b _ h3
  have mL : MemLp L0 2 := by
    refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp
      ((L2a (dl z (dl z P)) hz).add ((L2b (dl z P) hz).const_mul 2))
    simp only [Pi.add_apply, L0]; push_cast; ring
  have k0 := pe_kin P hz hp hg hw
  have e1 : ∑ i, ∫ x, star (g i x) * Gr s z P i x = -((s : ℂ) * inner2 p L0) := by
    have : ∀ i, ∫ x, star (g i x) * Gr s z P i x =
        (s : ℂ) * ∫ x, star (g i x) * ((pe (dl z P) z ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ) := by
      intro i
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Gr]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, k0, mul_neg]; rfl
  have e2 : (∫ x, (((Z : ℝ) / ‖x‖ : ℝ) : ℂ) * (star (p x) * phi s z P x)) =
      (s : ℂ) * ((Z : ℂ) * inner2 p N0) := by
    unfold inner2
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [phi, N0]; push_cast; ring
  have e3 : (∫ x, (Vv z P x : ℂ) * (star (p x) * phi s z P x)) =
      (s : ℂ) * inner2 p (N0 + (1 : ℂ) • W1) := by
    unfold inner2
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [phi, N0, W1, Vv, R2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [← pe_mul]
    push_cast; ring
  have e4 : inner2 p (phi s z P) = (s : ℂ) * inner2 p f0 := by
    unfold inner2
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [phi, f0]; ring
  have e5 : inner2 p (rs s Z z P) = (s : ℂ) * inner2 p r0 := by
    unfold inner2
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [rs, r0]; ring
  have e6 : r0 =ᵐ[volume] (((N0 + (1 : ℂ) • W1) + (-(1 / 2) : ℂ) • L0) + (-(Z : ℂ)) • N0) +
      (-(((muq Z z P : ℚ) : ℝ) : ℂ)) • f0 := by
    filter_upwards [ne0_ae] with x hx
    have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have h0C : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast h0
    simp only [r0, N0, W1, L0, f0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, R1, R0, pe_add,
      pe_sm, pe_X]
    push_cast
    field_simp
    ring
  have m1 : MemLp (N0 + (1 : ℂ) • W1) 2 := mN.add (mW.const_smul (1 : ℂ))
  have m2 : MemLp ((N0 + (1 : ℂ) • W1) + (-(1 / 2) : ℂ) • L0) 2 :=
    m1.add (mL.const_smul (-(1 / 2) : ℂ))
  have m3 : MemLp (((N0 + (1 : ℂ) • W1) + (-(1 / 2) : ℂ) • L0) + (-(Z : ℂ)) • N0) 2 :=
    m2.add (mN.const_smul (-(Z : ℂ)))
  have e7 : inner2 p r0 = _ := he_inner_ae e6
  rw [he_inner_lin hp m3 mf, he_inner_lin hp m2 mN, he_inner_lin hp m1 mL] at e7
  rw [e1, e2, e3, e4, e5, e7]
  ring

/-! Overlap of a minimizer with a hydrogen orbital from a residual bound. -/
private abbrev HS := OMA.S_helium_hartree_fock_ground_state_unique.H1

private lemma ip_int {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    Integrable (fun x => star (a x) * b x) := ha.star.integrable_mul hb

private lemma sqexp {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) (t : ℂ) :
    ∫ x, ‖a x - t * b x‖ ^ 2 = (∫ x, ‖a x‖ ^ 2) - 2 * (t * ∫ x, star (a x) * b x).re +
      ‖t‖ ^ 2 * ∫ x, ‖b x‖ ^ 2 := by
  have h1 : Integrable (fun x => ‖a x‖ ^ 2) := ha.norm.integrable_sq
  have h2 : Integrable (fun x => ‖b x‖ ^ 2) := hb.norm.integrable_sq
  have h3 : Integrable (fun x => t * (star (a x) * b x)) :=
    (ha.star.integrable_mul hb).const_mul t
  have h4 : (t * ∫ x, star (a x) * b x).re = ∫ x, (t * (star (a x) * b x)).re := by
    rw [← integral_const_mul]
    exact (Complex.reCLM.integral_comp_comm h3).symm
  have h5 : Integrable (fun x => (t * (star (a x) * b x)).re) := Complex.reCLM.integrable_comp h3
  have e : (fun x => ‖a x - t * b x‖ ^ 2) = fun x =>
      ‖a x‖ ^ 2 - 2 * (t * (star (a x) * b x)).re + ‖t‖ ^ 2 * ‖b x‖ ^ 2 := by
    funext x
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have h6 : Integrable (fun x => ‖a x‖ ^ 2 - 2 * (t * (star (a x) * b x)).re) :=
    h1.sub (h5.const_mul 2)
  rw [e, h4, integral_add h6 (h2.const_mul _),
    integral_sub h1 (h5.const_mul 2), integral_const_mul, integral_const_mul]

private lemma cs {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    ‖∫ x, star (a x) * b x‖ ^ 2 ≤ (∫ x, ‖a x‖ ^ 2) * ∫ x, ‖b x‖ ^ 2 := by
  set I := ∫ x, star (a x) * b x
  set A := ∫ x, ‖a x‖ ^ 2
  set B := ∫ x, ‖b x‖ ^ 2
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have h : ∀ l : ℝ, 0 ≤ A - 2 * (l * ‖I‖ ^ 2) + l ^ 2 * ‖I‖ ^ 2 * B := by
    intro l
    have h1 := sqexp ha hb ((l : ℂ) * star I)
    have h2 : 0 ≤ ∫ x, ‖a x - ((l : ℂ) * star I) * b x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h3 : (((l : ℂ) * star I) * I).re = l * ‖I‖ ^ 2 := by
      rw [mul_assoc, ← square_as_product, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h4 : ‖(l : ℂ) * star I‖ ^ 2 = l ^ 2 * ‖I‖ ^ 2 := by
      rw [norm_mul, norm_star, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1, h3, h4] at h2
    exact h2
  by_cases hB0 : B = 0
  · rw [hB0, mul_zero]
    by_contra hc
    push Not at hc
    have h1 := h ((A + 1) / (2 * ‖I‖ ^ 2))
    rw [hB0, mul_zero, add_zero] at h1
    have h2 : 2 * ((A + 1) / (2 * ‖I‖ ^ 2) * ‖I‖ ^ 2) = A + 1 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hc.ne']; ring
    linarith
  · have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have h1 := h (1 / B)
    have h2 : A - 2 * (1 / B * ‖I‖ ^ 2) + (1 / B) ^ 2 * ‖I‖ ^ 2 * B = (A * B - ‖I‖ ^ 2) / B := by
      field_simp; ring
    rw [h2] at h1
    have := (div_nonneg_iff.mp h1)
    rcases this with h3 | h3 <;> linarith [h3.1, h3.2]

private lemma sqexpw {w : E3 → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) {a b : E3 → ℂ}
    (ha : MemLp a 2) (hb : MemLp b 2)
    (hia : Integrable (fun x => w x * ‖a x‖ ^ 2)) (hib : Integrable (fun x => w x * ‖b x‖ ^ 2))
    (t : ℂ) :
    ∫ x, w x * ‖a x - t * b x‖ ^ 2 = (∫ x, w x * ‖a x‖ ^ 2) -
      2 * (t * ∫ x, (w x : ℂ) * (star (a x) * b x)).re + ‖t‖ ^ 2 * ∫ x, w x * ‖b x‖ ^ 2 := by
  have h := sqexp (he_root_integrable hw hn ha.1 hia) (he_root_integrable hw hn hb.1 hib) t
  have e1 : ∀ (z : ℂ) x, ‖(Real.sqrt (w x) : ℂ) * z‖ ^ 2 = w x * ‖z‖ ^ 2 := by
    intro z x
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hn x)]
  have e2 : ∀ x, star ((Real.sqrt (w x) : ℂ) * a x) * ((Real.sqrt (w x) : ℂ) * b x) =
      (w x : ℂ) * (star (a x) * b x) := by
    intro x
    have : (Real.sqrt (w x) : ℂ) * (Real.sqrt (w x) : ℂ) = (w x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hn x)]
    rw [star_mul, show star (Real.sqrt (w x) : ℂ) = (Real.sqrt (w x) : ℂ) by simp, ← this]
    ring
  have e3 : ∀ x, (Real.sqrt (w x) : ℂ) * a x - t * ((Real.sqrt (w x) : ℂ) * b x) =
      (Real.sqrt (w x) : ℂ) * (a x - t * b x) := fun x => by ring
  simp_rw [e3, e1, e2] at h
  exact h

private lemma refF {Z : ℝ} {φ res : E3 → ℂ} {G : Fin 3 → E3 → ℂ} {V : E3 → ℝ}
    {mu : ℝ} (hφ : MemLp φ 2) (hG : ∀ i, MemLp (G i) 2) (hwφ : IsWeakGrad φ G)
    (hφ1 : inner2 φ φ = 1)
    (hcross : ∀ p g, MemLp p 2 → (∀ i, MemLp (g i) 2) → IsWeakGrad p g →
      (1 / 2 : ℂ) * (∑ i, ∫ x, star (g i x) * G i x) -
        (∫ x, ((Z / ‖x‖ : ℝ) : ℂ) * (star (p x) * φ x)) +
        (∫ x, (V x : ℂ) * (star (p x) * φ x)) = (mu : ℂ) * inner2 p φ + inner2 p res)
    (hort : inner2 φ res = 0) :
    (1 / 2 : ℝ) * (∑ i, ∫ x, ‖G i x‖ ^ 2) - (∫ x, Z / ‖x‖ * ‖φ x‖ ^ 2) +
      (∫ x, V x * ‖φ x‖ ^ 2) = mu := by
  have h := hcross φ G hφ hG hwφ
  rw [hφ1, hort, mul_one, add_zero] at h
  simp_rw [← square_as_product, ← Complex.ofReal_mul, integral_complex_ofReal] at h
  rw [← Complex.ofReal_sum] at h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h'
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
    Complex.ofReal_re] at h'
  exact h'

set_option maxHeartbeats 1000000 in
private lemma core {Z : ℝ} (hZ : 0 < Z) {u φ res : E3 → ℂ} {G : Fin 3 → E3 → ℂ} {V : E3 → ℝ}
    {mu a ρ T s : ℝ} (hφ : MemLp φ 2) (hG : ∀ i, MemLp (G i) 2) (hwφ : IsWeakGrad φ G)
    (hφ1 : inner2 φ φ = 1) (hres : MemLp res 2) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hVi : ∀ f, HS f → Integrable (fun x => V x * ‖f x‖ ^ 2))
    (hCi : ∀ f, HS f → Integrable (fun x => Z / ‖x‖ * ‖f x‖ ^ 2))
    (hcross : ∀ p g, MemLp p 2 → (∀ i, MemLp (g i) 2) → IsWeakGrad p g →
      (1 / 2 : ℂ) * (∑ i, ∫ x, star (g i x) * G i x) -
        (∫ x, ((Z / ‖x‖ : ℝ) : ℂ) * (star (p x) * φ x)) +
        (∫ x, (V x : ℂ) * (star (p x) * φ x)) = (mu : ℂ) * inner2 p φ + inner2 p res)
    (hort : inner2 φ res = 0) (hnr : ∫ x, ‖res x‖ ^ 2 ≤ (ρ * a) ^ 2) (hρ : 0 ≤ ρ) (ha : 0 < a)
    (hmu : mu + Z ^ 2 / 8 = -a) (hu : MemLp u 2) (hu1 : inner2 u u = 1)
    (hgap : ∀ f, HS f → 0 ≤ ((1 / 2 : ℝ) * dirichlet f - ∫ x, Z / ‖x‖ * ‖f x‖ ^ 2) +
      Z ^ 2 / 8 * (inner2 f f).re + 3 * Z ^ 2 / 8 * ‖inner2 u f‖ ^ 2)
    (hs : inner2 u φ = (s : ℂ)) (hs0 : 0 < s) (hT0 : 0 ≤ T) (hT : 1 - s ^ 2 ≤ T ^ 2)
    (hfin : (982 / 1000 : ℝ) ^ 2 * (1 + 4 * ρ ^ 2 + 4 * ρ * T) ≤ s ^ 2)
    {p : E3 → ℂ} (hp : HS p) (hp1 : inner2 p p = 1)
    (hF : (1 / 2 : ℝ) * dirichlet p - (∫ x, Z / ‖x‖ * ‖p x‖ ^ 2) + (∫ x, V x * ‖p x‖ ^ 2) ≤ mu) :
    (982 / 1000 : ℝ) ≤ ‖inner2 u p‖ := by
  have hφH : HS φ := ⟨hφ, G, hG, hwφ⟩
  have hp' := hp
  obtain ⟨hpm, g, hg, hwp⟩ := hp'
  set t : ℂ := inner2 u p / s with ht
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  let Y : E3 → ℂ := fun x => p x - t * φ x
  have hYe : Y = p + (-t) • φ := by
    funext x; simp only [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hYm : MemLp Y 2 := by rw [hYe]; exact hpm.add (hφ.const_smul (-t))
  have hgY : ∀ i, MemLp ((g + (-t) • G) i) 2 := fun i => by
    change MemLp (g i + (-t) • G i) 2
    exact (hg i).add ((hG i).const_smul (-t))
  have hwY : IsWeakGrad Y (g + (-t) • G) := by
    rw [hYe]; exact he_grad_linear hpm hg hwp hφ hG hwφ _
  have hYH : HS Y := ⟨hYm, _, hgY, hwY⟩
  have mass1 : ∀ f : E3 → ℂ, inner2 f f = 1 → ∫ x, ‖f x‖ ^ 2 = 1 := by
    intro f hf
    rw [inner_self_mass] at hf
    exact_mod_cast hf
  have mp := mass1 p hp1
  have mφ := mass1 φ hφ1
  have mu1 := mass1 u hu1
  have dirof : ∀ {f : E3 → ℂ} {k : Fin 3 → E3 → ℂ}, MemLp f 2 → (∀ i, MemLp (k i) 2) →
      IsWeakGrad f k → dirichlet f = ∑ i, ∫ x, ‖k i x‖ ^ 2 := by
    intro f k h1 h2 h3
    rw [he_dir h1 h2 h3]
    simp_rw [inner_self_mass, Complex.ofReal_re]
  have wm : Measurable (fun x : E3 => Z / ‖x‖) := measurable_const.div measurable_norm
  have wn : ∀ x : E3, 0 ≤ Z / ‖x‖ := fun x => by positivity
  have hFφ := refF hφ hG hwφ hφ1 hcross hort
  have hcr := hcross p g hpm hg hwp
  have huY : inner2 u Y = 0 := by
    have : inner2 u Y = inner2 u p - t * inner2 u φ := by
      unfold inner2
      rw [← integral_const_mul, ← integral_sub (ip_int hu hpm)
        ((ip_int hu hφ).const_mul t)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Y]; ring
    rw [this, hs, ht, div_mul_cancel₀ _ hsC, sub_self]
  set N := ∫ x, ‖Y x‖ ^ 2 with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have N1 : N = 1 - 2 * (t * inner2 p φ).re + ‖t‖ ^ 2 := by
    have := sqexp hpm hφ t
    rw [mp, mφ, mul_one] at this
    exact this
  have dY : dirichlet Y = (∑ i, ∫ x, ‖g i x‖ ^ 2) -
      2 * (t * ∑ i, ∫ x, star (g i x) * G i x).re + ‖t‖ ^ 2 * ∑ i, ∫ x, ‖G i x‖ ^ 2 := by
    rw [dirof hYm hgY hwY]
    have : ∀ i, ∫ x, ‖(g + (-t) • G) i x‖ ^ 2 = (∫ x, ‖g i x‖ ^ 2) -
        2 * (t * ∫ x, star (g i x) * G i x).re + ‖t‖ ^ 2 * ∫ x, ‖G i x‖ ^ 2 := by
      intro i
      rw [← sqexp (hg i) (hG i) t]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg]
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Complex.re_sum, ← Finset.mul_sum]
  have cY := sqexpw wm wn hpm hφ (hCi p hp) (hCi φ hφH) t
  have vY := sqexpw hVm hV0 hpm hφ (hVi p hp) (hVi φ hφH) t
  have hg0 := hgap Y hYH
  rw [huY, norm_zero, inner_self_mass, Complex.ofReal_re] at hg0
  have hvp : 0 ≤ ∫ x, V x * ‖Y x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (hV0 x) (sq_nonneg _)
  rw [dirof hpm hg hwp] at hF
  have hcr2 : (1 / 2 : ℝ) * (t * ∑ i, ∫ x, star (g i x) * G i x).re -
      (t * ∫ x, ((Z / ‖x‖ : ℝ) : ℂ) * (star (p x) * φ x)).re +
      (t * ∫ x, (V x : ℂ) * (star (p x) * φ x)).re =
      mu * (t * inner2 p φ).re + (t * inner2 p res).re := by
    have h := congrArg (fun z : ℂ => (t * z).re) hcr
    rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul mu, ← Complex.sub_re, ← Complex.add_re,
      ← Complex.add_re]
    convert h using 2 <;> push_cast <;> ring
  have key : a * N ≤ -(2 * (t * inner2 p res).re) := by
    have e1 : (∫ x, Z / ‖x‖ * ‖Y x‖ ^ 2) = _ := cY
    have e2 : (∫ x, V x * ‖Y x‖ ^ 2) = _ := vY
    rw [dY, e1] at hg0
    rw [e2] at hvp
    have ha' : a = -(mu + Z ^ 2 / 8) := by linarith
    have hmN : mu * N = mu - 2 * (mu * (t * inner2 p φ).re) + ‖t‖ ^ 2 * mu := by rw [N1]; ring
    have hFφ2 := congrArg (fun z => ‖t‖ ^ 2 * z) hFφ
    simp only [mul_add, mul_sub] at hFφ2
    rw [ha']
    have hz : (3 * Z ^ 2 / 8 * (0 : ℝ) ^ 2) = 0 := by ring
    rw [hz] at hg0
    linarith only [hg0, hvp, hF, hcr2, hmN, hFφ2]
  have hYres : inner2 p res = inner2 Y res := by
    have : inner2 Y res = inner2 p res - star t * inner2 φ res := by
      unfold inner2
      rw [← integral_const_mul, ← integral_sub (ip_int hpm hres)
        ((ip_int hφ hres).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Y, star_sub, star_mul]; ring
    rw [this, hort, mul_zero, sub_zero]
  set y := Real.sqrt N with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hyN : y ^ 2 = N := Real.sq_sqrt hN0
  have b1 : ‖inner2 p res‖ ≤ y * (ρ * a) := by
    rw [hYres]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ N * ∫ x, ‖res x‖ ^ 2 := cs hYm hres
      _ ≤ N * (ρ * a) ^ 2 := by gcongr
      _ = _ := by rw [← hyN]; ring
  have b2 : y ≤ 2 * ‖t‖ * ρ := by
    have h1 : a * y ^ 2 ≤ 2 * (‖t‖ * (y * (ρ * a))) := by
      rw [hyN]
      refine key.trans ?_
      have h2 := (abs_le.mp (Complex.abs_re_le_norm (t * inner2 p res))).1
      rw [norm_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left b1 (norm_nonneg t)
      linarith
    by_cases h0 : y = 0
    · rw [h0]; positivity
    · have hyp : 0 < y := lt_of_le_of_ne hy0 (Ne.symm h0)
      have : (a * y) * y ≤ (a * y) * (2 * ‖t‖ * ρ) := by linarith only [h1]
      exact le_of_mul_le_mul_left this (by positivity)
  have b3 : ‖inner2 Y φ‖ ≤ y * T := by
    let q : E3 → ℂ := fun x => φ x - (s : ℂ) * u x
    have hq : MemLp q 2 := hφ.sub (hu.const_mul _)
    have hYu : inner2 Y u = 0 := by rw [inner_flip, huY, star_zero]
    have e1 : inner2 Y φ = ∫ x, star (Y x) * q x := by
      have : (∫ x, star (Y x) * q x) = inner2 Y φ - (s : ℂ) * inner2 Y u := by
        unfold inner2
        rw [← integral_const_mul, ← integral_sub (ip_int hYm hφ)
          ((ip_int hYm hu).const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [q]; ring
      rw [this, hYu, mul_zero, sub_zero]
    have e2 : ∫ x, ‖q x‖ ^ 2 = 1 - s ^ 2 := by
      have h := sqexp hφ hu (s : ℂ)
      have h2 : (∫ x, star (φ x) * u x) = (s : ℂ) := by
        change inner2 φ u = _
        rw [inner_flip, hs]; simp
      rw [mφ, mu1, h2, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] at h
      change ∫ x, ‖q x‖ ^ 2 = _ at h
      rw [h]; ring
    rw [e1]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ N * ∫ x, ‖q x‖ ^ 2 := cs hYm hq
      _ ≤ N * T ^ 2 := by rw [e2]; gcongr
      _ = _ := by rw [← hyN]; ring
  have b4 : 1 ≤ y ^ 2 + 2 * (‖t‖ * (y * T)) + ‖t‖ ^ 2 := by
    have h := sqexp hYm hφ (-t)
    have e : (∫ x, ‖Y x - -t * φ x‖ ^ 2) = 1 := by
      rw [← mp]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Y]; congr 2; ring
    rw [e, mφ, norm_neg, mul_one, ← hN, ← hyN] at h
    have h2 := (abs_le.mp (Complex.abs_re_le_norm (-t * inner2 Y φ))).1
    rw [norm_mul, norm_neg] at h2
    have h3 := mul_le_mul_of_nonneg_left b3 (norm_nonneg t)
    have h4 : (-t * ∫ x, star (Y x) * φ x).re = (-t * inner2 Y φ).re := rfl
    rw [h4] at h
    linarith
  have b5 : 1 ≤ ‖t‖ ^ 2 * (1 + 4 * ρ ^ 2 + 4 * ρ * T) := by
    have h1 : y ^ 2 ≤ (2 * ‖t‖ * ρ) ^ 2 := by gcongr
    have h2 : ‖t‖ * (y * T) ≤ ‖t‖ * ((2 * ‖t‖ * ρ) * T) := by gcongr
    linarith only [h1, h2, b4]
  have b6 : ‖inner2 u p‖ = ‖t‖ * s := by
    rw [ht, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
      div_mul_cancel₀ _ hs0.ne']
  rw [b6]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc (982 / 1000 : ℝ) ^ 2 ≤ (982 / 1000 : ℝ) ^ 2 * (‖t‖ ^ 2 * (1 + 4 * ρ ^ 2 + 4 * ρ * T)) :=
        le_mul_of_one_le_right (by positivity) b5
    _ = ‖t‖ ^ 2 * ((982 / 1000 : ℝ) ^ 2 * (1 + 4 * ρ ^ 2 + 4 * ρ * T)) := by ring
    _ ≤ ‖t‖ ^ 2 * s ^ 2 := by gcongr
    _ = _ := by ring


private lemma hpairint : ∀ f g, HS f → HS g →
    Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2) (volume.prod volume) := by
  intro f g hf hg
  obtain ⟨hg, k, hk, hgk⟩ := hg
  exact coulomb_prod_integrable_sq (gv := k) hf.1 ⟨hg, hk, hgk⟩

/-- The Coulomb form is positive on differences of densities. -/
private lemma density_pos {p q : E3 → ℂ} (hp : HS p) (hq : HS q) :
    2 * (∫ x, ∫ y, ‖p x‖ ^ 2 * ‖q y‖ ^ 2 / dist x y) ≤
      (∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y) +
      ∫ x, ∫ y, ‖q x‖ ^ 2 * ‖q y‖ ^ 2 / dist x y := by
  obtain ⟨K, hK, hn, h⟩ := he_riesz
  let R : (E3 → ℂ) → E3 → ℝ := fun a z => ∫ x, K z x * ‖a x‖ ^ 2
  have hR : ∀ (a : E3 → ℂ) z, (∫ x, (K z x : ℂ) * (star (a x) * a x)) = (R a z : ℂ) := by
    intro a z
    simp_rw [← square_as_product, ← Complex.ofReal_mul]
    exact integral_complex_ofReal
  have main : ∀ a b, HS a → HS b → Integrable (fun z => R a z * R b z) ∧
      (∫ z, R a z * R b z) = ∫ x, ∫ y, ‖a x‖ ^ 2 * ‖b y‖ ^ 2 / dist x y := by
    intro a b ha hb
    obtain ⟨h1, h2⟩ := he_Kpair hpairint K hK hn h a b a b ha hb ha hb
    simp only [hR, ← Complex.ofReal_mul] at h1 h2
    have e : ∀ x y, star (a x * b y) * (a x * b y) / (dist x y : ℂ) =
        ((‖a x‖ ^ 2 * ‖b y‖ ^ 2 / dist x y : ℝ) : ℂ) := by
      intro x y
      rw [← square_as_product, norm_mul, mul_pow]; push_cast; ring
    simp_rw [e, integral_complex_ofReal] at h2
    refine ⟨?_, by exact_mod_cast h2⟩
    have := Complex.reCLM.integrable_comp h1
    simpa using this
  obtain ⟨i1, e1⟩ := main p p hp hp
  obtain ⟨i2, e2⟩ := main p q hp hq
  obtain ⟨i3, e3⟩ := main q q hq hq
  rw [← e1, ← e2, ← e3, ← integral_const_mul, ← integral_add i1 i3]
  refine integral_mono (i2.const_mul 2) (i1.add i3) fun z => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (R p z - R q z)]

private lemma r_ne (x : E3) (hx : x ≠ 0) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx

/-! ### Section H3-1: Minimizer proximity w = p - <φ, p> φ in H¹ -/

set_option maxHeartbeats 1200000 in
private lemma core_H3 {Z : ℝ} (hZ : 0 < Z) {u φ res : E3 → ℂ} {G : Fin 3 → E3 → ℂ} {V : E3 → ℝ}
    {mu a ρ T s gY : ℝ} (hφ : MemLp φ 2) (hG : ∀ i, MemLp (G i) 2) (hwφ : IsWeakGrad φ G)
    (hφ1 : inner2 φ φ = 1) (hres : MemLp res 2) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hVi : ∀ f, HS f → Integrable (fun x => V x * ‖f x‖ ^ 2))
    (hCi : ∀ f, HS f → Integrable (fun x => Z / ‖x‖ * ‖f x‖ ^ 2))
    (hcross : ∀ p g, MemLp p 2 → (∀ i, MemLp (g i) 2) → IsWeakGrad p g →
      (1 / 2 : ℂ) * (∑ i, ∫ x, star (g i x) * G i x) -
        (∫ x, ((Z / ‖x‖ : ℝ) : ℂ) * (star (p x) * φ x)) +
        (∫ x, (V x : ℂ) * (star (p x) * φ x)) = (mu : ℂ) * inner2 p φ + inner2 p res)
    (hort : inner2 φ res = 0) (hnr : ∫ x, ‖res x‖ ^ 2 ≤ (ρ * a) ^ 2) (hρ : 0 ≤ ρ) (ha : 0 < a)
    (hmu : mu + Z ^ 2 / 8 = -a) (hu : MemLp u 2) (hu1 : inner2 u u = 1)
    (hgap : ∀ f, HS f → 0 ≤ ((1 / 2 : ℝ) * dirichlet f - ∫ x, Z / ‖x‖ * ‖f x‖ ^ 2) +
      Z ^ 2 / 8 * (inner2 f f).re + 3 * Z ^ 2 / 8 * ‖inner2 u f‖ ^ 2)
    (hs : inner2 u φ = (s : ℂ)) (hs0 : 0 < s) (hT0 : 0 ≤ T) (hT : 1 - s ^ 2 ≤ T ^ 2)
    (hgY0 : 0 ≤ gY) (hgY : 4 * (2 * ρ / s) ^ 2 * (Z ^ 2 + a) ≤ gY ^ 2)
    {p : E3 → ℂ} (hp : HS p) (hp1 : inner2 p p = 1)
    (hF : (1 / 2 : ℝ) * dirichlet p - (∫ x, Z / ‖x‖ * ‖p x‖ ^ 2) + (∫ x, V x * ‖p x‖ ^ 2) ≤ mu) :
    let α := inner2 φ p
    let w : E3 → ℂ := fun x => p x - α * φ x
    HS w ∧ ‖α‖ ≤ 1 ∧ ∫ x, ‖w x‖ ^ 2 ≤ (2 * ρ / s) ^ 2 ∧
    Real.sqrt (dirichlet w) ≤ gY + T * (2 * ρ / s) * Real.sqrt (dirichlet φ) ∧
    (∀ f : E3 → ℂ, MemLp f 2 → inner2 p f = 0 →
      ‖inner2 φ f‖ ≤ (2 * ρ / s) * Real.sqrt (∫ x, ‖f x‖ ^ 2)) := by
  intro α w
  have hφH : HS φ := ⟨hφ, G, hG, hwφ⟩
  have ⟨hpm, g, hg, hwp⟩ := hp
  set t : ℂ := inner2 u p / s with ht
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  let Y : E3 → ℂ := fun x => p x - t * φ x
  have hYe : Y = p + (-t) • φ := by
    funext x; simp only [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hYm : MemLp Y 2 := by rw [hYe]; exact hpm.add (hφ.const_smul (-t))
  have hgY_L2 : ∀ i, MemLp ((g + (-t) • G) i) 2 := fun i => by
    change MemLp (g i + (-t) • G i) 2
    exact (hg i).add ((hG i).const_smul (-t))
  have hwY : IsWeakGrad Y (g + (-t) • G) := by
    rw [hYe]; exact he_grad_linear hpm hg hwp hφ hG hwφ _
  have hYH : HS Y := ⟨hYm, _, hgY_L2, hwY⟩
  have mass1 : ∀ f : E3 → ℂ, inner2 f f = 1 → ∫ x, ‖f x‖ ^ 2 = 1 := fun f hf => by
    rw [inner_self_mass] at hf; exact_mod_cast hf
  have mp := mass1 p hp1
  have mφ := mass1 φ hφ1
  have mu1 := mass1 u hu1
  have dirof : ∀ {f : E3 → ℂ} {k : Fin 3 → E3 → ℂ}, MemLp f 2 → (∀ i, MemLp (k i) 2) →
      IsWeakGrad f k → dirichlet f = ∑ i, ∫ x, ‖k i x‖ ^ 2 := fun h1 h2 h3 => by
    rw [he_dir h1 h2 h3]; simp_rw [inner_self_mass, Complex.ofReal_re]
  have hα_le : ‖α‖ ≤ 1 := by
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    have h1 := cs hφ hpm
    rw [mφ, mp, mul_one] at h1
    simpa [α, inner2] using h1
  have ht_le : ‖t‖ ≤ 1 / s := by
    have hup : ‖inner2 u p‖ ≤ 1 := by
      refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
      have h1 := cs hu hpm; rw [mu1, mp, mul_one] at h1; simpa [inner2] using h1
    rw [ht, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact div_le_div_of_nonneg_right hup hs0.le
  have wm : Measurable (fun x : E3 => Z / ‖x‖) := measurable_const.div measurable_norm
  have wn : ∀ x : E3, 0 ≤ Z / ‖x‖ := fun x => by positivity
  have hFφ := refF hφ hG hwφ hφ1 hcross hort
  have hcr := hcross p g hpm hg hwp
  have huY : inner2 u Y = 0 := by
    have : inner2 u Y = inner2 u p - t * inner2 u φ := by
      unfold inner2
      rw [← integral_const_mul, ← integral_sub (ip_int hu hpm) ((ip_int hu hφ).const_mul t)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Y]; ring)
    rw [this, hs, ht, div_mul_cancel₀ _ hsC, sub_self]
  set N := ∫ x, ‖Y x‖ ^ 2 with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have N1 : N = 1 - 2 * (t * inner2 p φ).re + ‖t‖ ^ 2 := by
    have := sqexp hpm hφ t; rw [mp, mφ, mul_one] at this; exact this
  have dY : dirichlet Y = (∑ i, ∫ x, ‖g i x‖ ^ 2) -
      2 * (t * ∑ i, ∫ x, star (g i x) * G i x).re + ‖t‖ ^ 2 * ∑ i, ∫ x, ‖G i x‖ ^ 2 := by
    rw [dirof hYm hgY_L2 hwY]
    have : ∀ i, ∫ x, ‖(g + (-t) • G) i x‖ ^ 2 = (∫ x, ‖g i x‖ ^ 2) -
        2 * (t * ∫ x, star (g i x) * G i x).re + ‖t‖ ^ 2 * ∫ x, ‖G i x‖ ^ 2 := fun i => by
      rw [← sqexp (hg i) (hG i) t]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg])
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Complex.re_sum, ← Finset.mul_sum]
  have cY := sqexpw wm wn hpm hφ (hCi p hp) (hCi φ hφH) t
  have vY := sqexpw hVm hV0 hpm hφ (hVi p hp) (hVi φ hφH) t
  have hg0 := hgap Y hYH
  rw [huY, norm_zero, inner_self_mass, Complex.ofReal_re] at hg0
  have hvp : 0 ≤ ∫ x, V x * ‖Y x‖ ^ 2 := integral_nonneg fun x => mul_nonneg (hV0 x) (sq_nonneg _)
  rw [dirof hpm hg hwp] at hF
  have hcr2 : (1 / 2 : ℝ) * (t * ∑ i, ∫ x, star (g i x) * G i x).re -
      (t * ∫ x, ((Z / ‖x‖ : ℝ) : ℂ) * (star (p x) * φ x)).re +
      (t * ∫ x, (V x : ℂ) * (star (p x) * φ x)).re =
      mu * (t * inner2 p φ).re + (t * inner2 p res).re := by
    have h := congrArg (fun z : ℂ => (t * z).re) hcr
    rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul mu, ← Complex.sub_re, ← Complex.add_re,
      ← Complex.add_re]
    convert h using 2 <;> push_cast <;> ring
  have hFY_energy : (1 / 2 : ℝ) * dirichlet Y - (∫ x, Z / ‖x‖ * ‖Y x‖ ^ 2) +
      (∫ x, V x * ‖Y x‖ ^ 2) - mu * N ≤ -(2 * (t * inner2 p res).re) := by
    have e1 : (∫ x, Z / ‖x‖ * ‖Y x‖ ^ 2) = _ := cY
    have e2 : (∫ x, V x * ‖Y x‖ ^ 2) = _ := vY
    have hmN : mu * N = mu - 2 * (mu * (t * inner2 p φ).re) + ‖t‖ ^ 2 * mu := by rw [N1]; ring
    have hFφ2 := congrArg (fun z => ‖t‖ ^ 2 * z) hFφ
    simp only [mul_add, mul_sub] at hFφ2
    rw [dY, e1, e2]
    linarith only [hF, hcr2, hmN, hFφ2]
  have key : a * N ≤ -(2 * (t * inner2 p res).re) := by
    have ha' : a = -(mu + Z ^ 2 / 8) := by linarith
    have hz : (3 * Z ^ 2 / 8 * (0 : ℝ) ^ 2) = 0 := by ring
    rw [hz] at hg0
    rw [ha']
    linarith only [hg0, hvp, hFY_energy]
  have hYres : inner2 p res = inner2 Y res := by
    have : inner2 Y res = inner2 p res - star t * inner2 φ res := by
      unfold inner2
      rw [← integral_const_mul, ← integral_sub (ip_int hpm hres) ((ip_int hφ hres).const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Y, star_sub, star_mul]; ring)
    rw [this, hort, mul_zero, sub_zero]
  set y := Real.sqrt N with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hyN : y ^ 2 = N := Real.sq_sqrt hN0
  have b1 : ‖inner2 p res‖ ≤ y * (ρ * a) := by
    rw [hYres]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ N * ∫ x, ‖res x‖ ^ 2 := cs hYm hres
      _ ≤ N * (ρ * a) ^ 2 := by gcongr
      _ = _ := by rw [← hyN]; ring
  have b2 : y ≤ 2 * ‖t‖ * ρ := by
    have h1 : a * y ^ 2 ≤ 2 * (‖t‖ * (y * (ρ * a))) := by
      rw [hyN]
      refine key.trans ?_
      have h2 := (abs_le.mp (Complex.abs_re_le_norm (t * inner2 p res))).1
      rw [norm_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left b1 (norm_nonneg t)
      linarith
    by_cases h0 : y = 0
    · rw [h0]; positivity
    · have hyp : 0 < y := lt_of_le_of_ne hy0 (Ne.symm h0)
      have : (a * y) * y ≤ (a * y) * (2 * ‖t‖ * ρ) := by linarith only [h1]
      exact le_of_mul_le_mul_left this (by positivity)
  have hy_wq : y ≤ 2 * ρ / s := by
    calc y ≤ 2 * ‖t‖ * ρ := b2
      _ ≤ 2 * (1 / s) * ρ := by gcongr
      _ = 2 * ρ / s := by ring
  have b3 : ‖inner2 Y φ‖ ≤ y * T := by
    let q : E3 → ℂ := fun x => φ x - (s : ℂ) * u x
    have hq : MemLp q 2 := hφ.sub (hu.const_mul _)
    have hYu : inner2 Y u = 0 := by rw [inner_flip, huY, star_zero]
    have e1 : inner2 Y φ = ∫ x, star (Y x) * q x := by
      have : (∫ x, star (Y x) * q x) = inner2 Y φ - (s : ℂ) * inner2 Y u := by
        unfold inner2
        rw [← integral_const_mul, ← integral_sub (ip_int hYm hφ) ((ip_int hYm hu).const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only [q]; ring)
      rw [this, hYu, mul_zero, sub_zero]
    have e2 : ∫ x, ‖q x‖ ^ 2 = 1 - s ^ 2 := by
      have h := sqexp hφ hu (s : ℂ)
      have h2 : (∫ x, star (φ x) * u x) = (s : ℂ) := by
        change inner2 φ u = _; rw [inner_flip, hs]; simp
      rw [mφ, mu1, h2, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] at h
      change ∫ x, ‖q x‖ ^ 2 = _ at h; rw [h]; ring
    rw [e1]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ N * ∫ x, ‖q x‖ ^ 2 := cs hYm hq
      _ ≤ N * T ^ 2 := by rw [e2]; gcongr
      _ = _ := by rw [← hyN]; ring
  -- Bound dirichlet Y using Kato (coulomb_grad_bound) and hFY_energy!
  have hdirY_le : Real.sqrt (dirichlet Y) ≤ gY := by
    have hkato : ∫ x, Z / ‖x‖ * ‖Y x‖ ^ 2 ≤ Z * (Real.sqrt (dirichlet Y) * y) := by
      have hh := (coulomb_grad_bound (f := Y) (g := g + (-t) • G) ⟨hYm, hgY_L2, hwY⟩ 0).2
      simp only [sub_zero] at hh
      rw [← dirof hYm hgY_L2 hwY] at hh
      have heq : (∫ x, Z / ‖x‖ * ‖Y x‖ ^ 2) = Z * ∫ x, ‖Y x‖ ^ 2 / ‖x‖ := by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [heq]; exact mul_le_mul_of_nonneg_left hh hZ.le
    have hdirY_nn : 0 ≤ dirichlet Y := by
      rw [dirof hYm hgY_L2 hwY]; exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hq_kato : Z * (Real.sqrt (dirichlet Y) * y) ≤ (1 / 4 : ℝ) * dirichlet Y + Z ^ 2 * N := by
      have hsq : Real.sqrt (dirichlet Y) ^ 2 = dirichlet Y := Real.sq_sqrt hdirY_nn
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * Real.sqrt (dirichlet Y) - Z * y), hyN, hsq]
    have hres_rhs : -(2 * (t * inner2 p res).re) ≤ a * (2 * ρ / s) ^ 2 := by
      have h2 := (abs_le.mp (Complex.abs_re_le_norm (t * inner2 p res))).1
      rw [norm_mul] at h2
      have h3 : ‖t‖ * ‖inner2 p res‖ ≤ (1 / s) * ((2 * ρ / s) * (ρ * a)) :=
        mul_le_mul ht_le (b1.trans (mul_le_mul_of_nonneg_right hy_wq (by positivity))) (norm_nonneg _) (by positivity)
      have h4 : 2 * ((1 / s) * ((2 * ρ / s) * (ρ * a))) = a * (2 * ρ / s) ^ 2 := by ring
      linarith
    have hmu_neg : 0 ≤ -mu := by linarith [sq_nonneg Z]
    have hdirY_sq : dirichlet Y ≤ gY ^ 2 := by
      have hN_le : N ≤ (2 * ρ / s) ^ 2 := by rw [← hyN]; exact pow_le_pow_left₀ hy0 hy_wq 2
      have h1 : (1 / 4 : ℝ) * dirichlet Y ≤ Z ^ 2 * N + a * (2 * ρ / s) ^ 2 := by
        nlinarith [hFY_energy, hkato, hq_kato, hres_rhs, hvp, mul_nonneg hmu_neg hN0]
      have h2 : Z ^ 2 * N + a * (2 * ρ / s) ^ 2 ≤ (2 * ρ / s) ^ 2 * (Z ^ 2 + a) := by
        nlinarith [sq_nonneg Z]
      linarith
    exact (Real.sqrt_le_sqrt hdirY_sq).trans (by rw [Real.sqrt_sq hgY0])
  -- Now relate w = p - α • φ to Y = p - t • φ!
  have hwe : w = p + (-α) • φ := by
    funext x; simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hwm : MemLp w 2 := by rw [hwe]; exact hpm.add (hφ.const_smul (-α))
  have hgw_L2 : ∀ i, MemLp ((g + (-α) • G) i) 2 := fun i => by
    change MemLp (g i + (-α) • G i) 2; exact (hg i).add ((hG i).const_smul (-α))
  have hww : IsWeakGrad w (g + (-α) • G) := by
    rw [hwe]; exact he_grad_linear hpm hg hwp hφ hG hwφ _
  have hwH : HS w := ⟨hwm, _, hgw_L2, hww⟩
  have hα_t : α - t = inner2 φ Y := by
    have : inner2 φ Y = inner2 φ p - t * inner2 φ φ := by
      unfold inner2
      rw [← integral_const_mul, ← integral_sub (ip_int hφ hpm) ((ip_int hφ hφ).const_mul t)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Y]; ring)
    rw [this, hφ1, mul_one]
  have hφw : inner2 φ w = 0 := by
    have : inner2 φ w = inner2 φ p - α * inner2 φ φ := by
      unfold inner2
      rw [← integral_const_mul, ← integral_sub (ip_int hφ hpm) ((ip_int hφ hφ).const_mul α)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [w]; ring)
    rw [this, hφ1, mul_one, sub_self]
  have hw_norm_eq : ∫ x, ‖w x‖ ^ 2 = 1 - ‖α‖ ^ 2 := by
    have h := sqexp hpm hφ α
    rw [mp, mφ, mul_one, show (∫ x, star (p x) * φ x) = star α by
      change inner2 p φ = _; rw [inner_flip]] at h
    have hre : (α * star α).re = ‖α‖ ^ 2 := by
      rw [mul_comm, ← square_as_product, Complex.ofReal_re]
    rw [hre] at h; change ∫ x, ‖w x‖ ^ 2 = _ at h; linarith
  have hw_le_N : ∫ x, ‖w x‖ ^ 2 ≤ N := by
    have hYw : ∀ x, Y x = w x + (α - t) * φ x := fun x => by simp only [Y, w]; ring
    have hsq := sqexp hwm hφ (-(α - t))
    have h1 : (∫ x, ‖w x - -(α - t) * φ x‖ ^ 2) = N := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_); dsimp only; rw [hYw x]; congr 2; ring
    have h2 : (∫ x, star (w x) * φ x) = 0 := by
      change inner2 w φ = 0; rw [inner_flip, hφw, star_zero]
    rw [h1, h2, mul_zero, Complex.zero_re, mφ, mul_one, norm_neg] at hsq
    nlinarith [sq_nonneg ‖α - t‖]
  have hw_le : ∫ x, ‖w x‖ ^ 2 ≤ (2 * ρ / s) ^ 2 := by
    exact hw_le_N.trans (by rw [← hyN]; exact pow_le_pow_left₀ hy0 hy_wq 2)
  -- Bound √(dirichlet w) ≤ √(dirichlet Y) + ‖α - t‖ * √(dirichlet φ)!
  have hdirw_le : Real.sqrt (dirichlet w) ≤ gY + T * (2 * ρ / s) * Real.sqrt (dirichlet φ) := by
    set c0 : ℂ := α - t
    have hgw_eq : ∀ i x, (g + (-α) • G) i x = (g + (-t) • G) i x - c0 * G i x := fun i x => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c0]; ring
    have hdirw_exp : dirichlet w ≤ (Real.sqrt (dirichlet Y) + ‖c0‖ * Real.sqrt (dirichlet φ)) ^ 2 := by
      rw [dirof hwm hgw_L2 hww]
      have hterm : ∀ i, ∫ x, ‖(g + (-α) • G) i x‖ ^ 2 =
          (∫ x, ‖(g + (-t) • G) i x‖ ^ 2) - 2 * (c0 * ∫ x, star ((g + (-t) • G) i x) * G i x).re +
          ‖c0‖ ^ 2 * ∫ x, ‖G i x‖ ^ 2 := fun i => by
        rw [← sqexp (hgY_L2 i) (hG i) c0]
        exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hgw_eq i x])
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
      rw [← dirof hYm hgY_L2 hwY, ← dirof hφ hG hwφ]
      have hcs_sum : |(c0 * ∑ i, ∫ x, star ((g + (-t) • G) i x) * G i x).re| ≤
          ‖c0‖ * (Real.sqrt (dirichlet Y) * Real.sqrt (dirichlet φ)) := by
        have h1 : |(c0 * ∑ i, ∫ x, star ((g + (-t) • G) i x) * G i x).re| ≤
            ‖c0‖ * ∑ i, ‖∫ x, star ((g + (-t) • G) i x) * G i x‖ := by
          calc _ ≤ ‖c0 * ∑ i, ∫ x, star ((g + (-t) • G) i x) * G i x‖ := Complex.abs_re_le_norm _
            _ = ‖c0‖ * ‖∑ i, ∫ x, star ((g + (-t) • G) i x) * G i x‖ := norm_mul _ _
            _ ≤ ‖c0‖ * ∑ i, ‖∫ x, star ((g + (-t) • G) i x) * G i x‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
        have h2 : ∑ i, ‖∫ x, star ((g + (-t) • G) i x) * G i x‖ ≤
            ∑ i, Real.sqrt (∫ x, ‖(g + (-t) • G) i x‖ ^ 2) * Real.sqrt (∫ x, ‖G i x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => by
            have hcsi := cs (hgY_L2 i) (hG i)
            have hrt := Real.sqrt_le_sqrt hcsi
            rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at hrt
            exact hrt
        have h3 : (∑ i : Fin 3, Real.sqrt (∫ x, ‖(g + (-t) • G) i x‖ ^ 2) * Real.sqrt (∫ x, ‖G i x‖ ^ 2)) ^ 2 ≤
            (∑ i : Fin 3, ∫ x, ‖(g + (-t) • G) i x‖ ^ 2) * (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) := by
          have hfin := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
            (fun i => Real.sqrt (∫ x, ‖(g + (-t) • G) i x‖ ^ 2))
            (fun i => Real.sqrt (∫ x, ‖G i x‖ ^ 2))
          simpa only [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using hfin
        rw [← dirof hYm hgY_L2 hwY, ← dirof hφ hG hwφ] at h3
        have h4 := Real.sqrt_le_sqrt h3
        rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
          Real.sqrt_mul (by rw [dirof hYm hgY_L2 hwY]; exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)] at h4
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h4) (norm_nonneg _))
      have hre_lb := (abs_le.mp hcs_sum).1
      have hdY_nn : 0 ≤ dirichlet Y := by
        rw [dirof hYm hgY_L2 hwY]; exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hdφ_nn : 0 ≤ dirichlet φ := by
        rw [dirof hφ hG hwφ]; exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hsqY : Real.sqrt (dirichlet Y) ^ 2 = dirichlet Y := Real.sq_sqrt hdY_nn
      have hsqφ : Real.sqrt (dirichlet φ) ^ 2 = dirichlet φ := Real.sq_sqrt hdφ_nn
      nlinarith
    have hc0_le : ‖c0‖ ≤ T * (2 * ρ / s) := by
      have : ‖c0‖ = ‖inner2 Y φ‖ := by
        simp only [c0, hα_t]; rw [inner_flip, norm_star]
      rw [this]
      calc ‖inner2 Y φ‖ ≤ y * T := b3
        _ ≤ (2 * ρ / s) * T := mul_le_mul_of_nonneg_right hy_wq hT0
        _ = T * (2 * ρ / s) := by ring
    calc Real.sqrt (dirichlet w) ≤ Real.sqrt ((Real.sqrt (dirichlet Y) + ‖c0‖ * Real.sqrt (dirichlet φ)) ^ 2) :=
          Real.sqrt_le_sqrt hdirw_exp
      _ = Real.sqrt (dirichlet Y) + ‖c0‖ * Real.sqrt (dirichlet φ) := Real.sqrt_sq (by positivity)
      _ ≤ gY + (T * (2 * ρ / s)) * Real.sqrt (dirichlet φ) := by gcongr
  -- Bound |<φ, f>| ≤ (2*ρ/s) * √(∫ ‖f‖²) for f ⊥ p!
  have hφf_le : ∀ f : E3 → ℂ, MemLp f 2 → inner2 p f = 0 →
      ‖inner2 φ f‖ ≤ (2 * ρ / s) * Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
    intro f hf hpf
    let q : E3 → ℂ := fun x => φ x - star α * p x
    have hq : MemLp q 2 := hφ.sub (hpm.const_mul _)
    have heq : inner2 φ f = ∫ x, star (q x) * f x := by
      have : (∫ x, star (q x) * f x) = inner2 φ f - α * inner2 p f := by
        unfold inner2 q
        rw [← integral_const_mul, ← integral_sub (ip_int hφ hf) ((ip_int hpm hf).const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp [star_sub, star_mul]; ring)
      rw [this, hpf, mul_zero, sub_zero]
    have hq_norm : ∫ x, ‖q x‖ ^ 2 = 1 - ‖α‖ ^ 2 := by
      have h := sqexp hφ hpm (star α)
      rw [mφ, mp, mul_one, norm_star] at h
      have hre : (star α * ∫ x, star (φ x) * p x).re = ‖α‖ ^ 2 := by
        change (star α * α).re = _; rw [← square_as_product, Complex.ofReal_re]
      rw [hre] at h; change ∫ x, ‖q x‖ ^ 2 = _ at h; linarith
    have hcs_qf : ‖inner2 φ f‖ ^ 2 ≤ (2 * ρ / s) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
      rw [heq]
      calc ‖∫ x, star (q x) * f x‖ ^ 2 ≤ (∫ x, ‖q x‖ ^ 2) * (∫ x, ‖f x‖ ^ 2) := cs hq hf
        _ = (∫ x, ‖w x‖ ^ 2) * (∫ x, ‖f x‖ ^ 2) := by rw [hq_norm, hw_norm_eq]
        _ ≤ (2 * ρ / s) ^ 2 * ∫ x, ‖f x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw_le (integral_nonneg fun _ => sq_nonneg _)
    have hrt := Real.sqrt_le_sqrt hcs_qf
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    exact hrt
  exact ⟨hwH, hα_le, hw_le, hdirw_le, hφf_le⟩

/-! ### Section H3-2: General real-scale hydrogen orbital uReal and two-scale smooth gap -/

private noncomputable def uReal (a : ℝ) (x : E3) : ℂ :=
  ((Real.sqrt (a ^ 3 / π) * Real.exp (-a * ‖x‖) : ℝ) : ℂ)

private lemma uReal_memLp {a : ℝ} (ha : 0 < a) : MemLp (uReal a) 2 ∧ inner2 (uReal a) (uReal a) = 1 := by
  have hpi := Real.pi_pos
  have hu_scale : ∀ x : E3, uReal a x = ((Real.sqrt (a ^ 3) : ℝ) : ℂ) * u1 (a • x) := fun x => by
    simp only [uReal, u1, norm_smul, Real.norm_of_nonneg ha.le]
    have h1 : Real.sqrt (a ^ 3 / π) = Real.sqrt (a ^ 3) * Real.sqrt (1 / π) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ a ^ 3), mul_one_div]
    rw [h1, neg_mul]; push_cast; ring
  have hc : Continuous (uReal a) := by unfold uReal; fun_prop
  have hns : ∫ x : E3, ‖uReal a x‖ ^ 2 = 1 := by
    have hpt : (fun x : E3 => ‖uReal a x‖ ^ 2) = fun x => a ^ 3 * ‖u1 (a • x)‖ ^ 2 := by
      ext x; rw [hu_scale, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    rw [hpt, integral_const_mul, Measure.integral_comp_smul volume (fun y => ‖u1 y‖ ^ 2) a]
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    have hu1_1 : ∫ y : E3, ‖u1 y‖ ^ 2 = 1 := by
      have := u1_memLp_and_norm.2; rw [inner_self_mass] at this; exact_mod_cast this
    rw [hu1_1, mul_one, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity)]
  have hi : Integrable (fun x : E3 => ‖uReal a x‖ ^ 2) volume := by
    have hpt : (fun x : E3 => ‖uReal a x‖ ^ 2) = fun x => a ^ 3 * ‖u1 (a • x)‖ ^ 2 := by
      ext x; rw [hu_scale, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    rw [hpt]
    exact (u1_memLp_and_norm.1.norm.integrable_sq.comp_smul ha.ne').const_mul _
  refine ⟨(memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr hi, ?_⟩
  rw [inner_self_mass, hns]; simp

private lemma inner2_uReal_uReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    inner2 (uReal a) (uReal b) = (((2 * Real.sqrt (a * b) / (a + b)) ^ 3 : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hab : 0 < a + b := by linarith
  have heq : inner2 (uReal a) (uReal b) =
      ((Real.sqrt (a ^ 3 / π) * Real.sqrt (b ^ 3 / π) *
        ∫ x : E3, Real.exp (-(a + b) * ‖x‖) : ℝ) : ℂ) := by
    unfold inner2 uReal
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [show -(a + b) * ‖x‖ = -a * ‖x‖ + -b * ‖x‖ by ring, Real.exp_add]
    ring
  rw [heq, int_radial (fun r => Real.exp (-(a + b) * r))]
  have hint : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-(a + b) * r) = 2 / (a + b) ^ 3 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (3 : ℝ)) (r := a + b) (by norm_num) hab
    have hg : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [hg] at h
    have hrew : (fun r : ℝ => r ^ 2 * Real.exp (-(a + b) * r)) =
        fun r => r ^ ((3 : ℝ) - 1) * Real.exp (-((a + b) * r)) := by
      ext r; rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul]
    rw [hrew, h, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div, inv_pow]; ring
  rw [hint]
  congr 1
  have hrt : Real.sqrt (a ^ 3 / π) * Real.sqrt (b ^ 3 / π) = Real.sqrt (a * b) ^ 3 / π := by
    have hcube : Real.sqrt ((a * b) ^ 3) = Real.sqrt (a * b) ^ 3 := by
      rw [pow_succ, pow_two, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]; ring
    rw [← Real.sqrt_mul (by positivity),
      show a ^ 3 / π * (b ^ 3 / π) = (a * b) ^ 3 / π ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hpi.le, hcube]
  rw [hrt]
  field_simp [hpi.ne', hab.ne']
  ring

private lemma inner2_uReal_phi {s : ℝ} {a z : ℚ} {P : List ℚ} (ha : 0 < a) (hz : 0 < z) :
    inner2 (uReal (a : ℝ)) (phi s z P) =
      ((Real.sqrt ((a : ℝ) ^ 3 / π) * s * (4 * π * (lJ (a + z) 0 (0 :: 0 :: lmul [1] P) : ℝ)) : ℝ) : ℂ) := by
  have haz : 0 < a + z := by linarith
  have e : inner2 (uReal (a : ℝ)) (phi s z P) =
      ((Real.sqrt ((a : ℝ) ^ 3 / π) * s * ∫ x : E3, pe (lmul [1] P) (a + z) ‖x‖ : ℝ) : ℂ) := by
    unfold inner2 uReal
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : pe [1] a ‖x‖ = Real.exp (-(a : ℝ) * ‖x‖) := by simp [pe, ev]
    simp only [phi, ← pe_mul, h1, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [e, (int0 _ haz).2]

private lemma sphAvg_smul_scale {f : E3 → ℂ} {a : ℝ} (ha : 0 < a) (r : ℝ) :
    sphAvg (fun x => f (a⁻¹ • x)) r = sphAvg f (a⁻¹ * r) := by
  unfold sphAvg
  congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1; congr 1; refine intervalIntegral.integral_congr fun φ _ => ?_
  apply congrArg f
  ext i; fin_cases i <;> simp [sphVec] <;> ring

private lemma sphAvgR_smul_scale {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    sphAvgR (fun x => f (a⁻¹ • x)) r = a⁻¹ • sphAvgR f (a⁻¹ * r) := by
  have hd' : ∀ x v : E3, fderiv ℝ (fun y => f (a⁻¹ • y)) x v = a⁻¹ • fderiv ℝ f (a⁻¹ • x) v := fun x v => by
    have h : HasFDerivAt (fun y => f (a⁻¹ • y)) ((fderiv ℝ f (a⁻¹ • x)).comp (a⁻¹ • ContinuousLinearMap.id ℝ E3)) x :=
      ((hf.differentiable one_ne_zero (a⁻¹ • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul a⁻¹)
    rw [h.fderiv]; simp
  unfold sphAvgR
  have h1 : ∀ θ, (((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π),
      fderiv ℝ (fun y => f (a⁻¹ • y)) (sphVec r θ φ) (erVec θ φ)) * (Real.sin θ : ℂ) =
      a⁻¹ • ((((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π),
      fderiv ℝ f (sphVec (a⁻¹ * r) θ φ) (erVec θ φ)) * (Real.sin θ : ℂ)) := fun θ => by
    have hsp : ∀ φ, sphVec (a⁻¹ * r) θ φ = a⁻¹ • sphVec r θ φ := fun φ => by
      ext i; fin_cases i <;> simp [sphVec] <;> ring
    simp_rw [hd', ← hsp, intervalIntegral.integral_smul, smul_comm ((2 * π)⁻¹ : ℝ) a⁻¹, smul_mul_assoc]
  simp_rw [h1, intervalIntegral.integral_smul, smul_comm (1 / 2 : ℝ) a⁻¹]

set_option maxHeartbeats 800000 in
/-- Two-scale hydrogen spectral gap on C¹_c(ℝ³) separating radial (a0) and angular (a1) scales. -/
private lemma gap_smooth_compact_two_scale {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f)
    {a0 a1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) :
    0 ≤ (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) -
        a1 * (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (a1 ^ 2 / 8) * (∫ x : E3, ‖f x‖ ^ 2) +
        (a1 - a0) * (4 * π * ∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) +
        ((a0 ^ 2 - a1 ^ 2) / 8) * (4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2) +
        (3 * a0 ^ 2 / 8) * ‖inner2 (uReal a0) f‖ ^ 2 := by
  have hscale_1d : ∀ (a : ℝ) (ha : 0 < a) (k : ℕ) (h : ℝ → ℝ),
      ∫ r in Set.Ioi (0 : ℝ), r ^ k * h (a⁻¹ * r) = a ^ (k + 1) * ∫ t in Set.Ioi (0 : ℝ), t ^ k * h t := by
    intro a ha k h
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun t : ℝ => (a * t) ^ k * h t) (0 : ℝ) (inv_pos.mpr ha)
    simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
    have hrew : (fun r : ℝ => r ^ k * h (a⁻¹ * r)) = fun r => (a * (a⁻¹ * r)) ^ k * h (a⁻¹ * r) := by
      ext r; rw [mul_inv_cancel_left₀ ha.ne']
    rw [hrew, hcomp]
    have h2 : (fun t : ℝ => (a * t) ^ k * h t) = fun t => a ^ k * (t ^ k * h t) := by
      ext t; rw [mul_pow]; ring
    rw [h2, integral_const_mul, ← mul_assoc, ← pow_succ']
  have hscale_3d : ∀ (a : ℝ) (ha : 0 < a),
      let fa : E3 → ℂ := fun x => f (a⁻¹ • x)
      ContDiff ℝ 1 fa ∧ HasCompactSupport fa ∧
      (∫ x : E3, ∑ i : Fin 3, ‖fderiv ℝ fa x (EuclideanSpace.single i 1)‖ ^ 2) =
        a * (∫ x : E3, ∑ i : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2) ∧
      (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖fa x‖ ^ 2) = a ^ 2 * (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) ∧
      (∫ x : E3, ‖fa x‖ ^ 2) = a ^ 3 * (∫ x : E3, ‖f x‖ ^ 2) ∧
      ‖inner2 u1 fa‖ ^ 2 = a ^ 3 * ‖inner2 (uReal a) f‖ ^ 2 ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR fa r‖ ^ 2) =
        a * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR f r‖ ^ 2) ∧
      (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg fa r‖ ^ 2) =
        a ^ 2 * (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg fa r‖ ^ 2) =
        a ^ 3 * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2) := by
    intro a ha fa
    have hfa1 : ContDiff ℝ 1 fa := hf.comp (contDiff_const_smul a⁻¹)
    have hfa_cs : HasCompactSupport fa :=
      hcs.comp_homeomorph (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))
    have hgrad : (∫ x : E3, ∑ i : Fin 3, ‖fderiv ℝ fa x (EuclideanSpace.single i 1)‖ ^ 2) =
        a * (∫ x : E3, ∑ i : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2) := by
      have hpt : (fun x : E3 => ∑ i : Fin 3, ‖fderiv ℝ fa x (EuclideanSpace.single i 1)‖ ^ 2) =
          fun x => a⁻¹ ^ 2 * (∑ i : Fin 3, ‖fderiv ℝ f (a⁻¹ • x) (EuclideanSpace.single i 1)‖ ^ 2) := by
        ext x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd : HasFDerivAt fa ((fderiv ℝ f (a⁻¹ • x)).comp (a⁻¹ • ContinuousLinearMap.id ℝ E3)) x :=
          ((hf.differentiable one_ne_zero (a⁻¹ • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul a⁻¹)
        rw [hd.fderiv]; simp [norm_smul, abs_of_pos (inv_pos.mpr ha), mul_pow]
      rw [hpt, integral_const_mul, Measure.integral_comp_smul volume (fun y => ∑ i : Fin 3, ‖fderiv ℝ f y (EuclideanSpace.single i 1)‖ ^ 2) a⁻¹]
      simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
      rw [abs_of_pos (by positivity), show (a⁻¹ ^ 3)⁻¹ = a ^ 3 by field_simp [ha.ne'], ← mul_assoc]; congr 1; field_simp [ha.ne']
    have hatt : (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖fa x‖ ^ 2) = a ^ 2 * (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) := by
      have hpt : (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖fa x‖ ^ 2) =
          fun x => a⁻¹ * ((1 : ℝ) / ‖a⁻¹ • x‖ * ‖f (a⁻¹ • x)‖ ^ 2) := by
        ext x; simp only [fa, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le]
        by_cases hx : ‖x‖ = 0
        · simp [hx]
        · field_simp [ha.ne', hx]
      rw [hpt, integral_const_mul, Measure.integral_comp_smul volume (fun y => (1 : ℝ) / ‖y‖ * ‖f y‖ ^ 2) a⁻¹]
      simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
      rw [abs_of_pos (by positivity), show (a⁻¹ ^ 3)⁻¹ = a ^ 3 by field_simp [ha.ne'], ← mul_assoc]; congr 1; field_simp [ha.ne']
    have hmass : (∫ x : E3, ‖fa x‖ ^ 2) = a ^ 3 * (∫ x : E3, ‖f x‖ ^ 2) := by
      rw [show (fun x : E3 => ‖fa x‖ ^ 2) = fun x => ‖f (a⁻¹ • x)‖ ^ 2 from rfl,
        Measure.integral_comp_smul volume (fun y => ‖f y‖ ^ 2) a⁻¹]
      simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
      rw [abs_of_pos (by positivity), inv_pow, inv_inv]
    have hov : ‖inner2 u1 fa‖ ^ 2 = a ^ 3 * ‖inner2 (uReal a) f‖ ^ 2 := by
      have heq : inner2 u1 fa = ((Real.sqrt (a ^ 3) : ℝ) : ℂ) * inner2 (uReal a) f := by
        unfold inner2
        have hpt : (fun x : E3 => star (u1 x) * fa x) =
            fun x => ((Real.sqrt (a ^ 3)⁻¹ : ℝ) : ℂ) * (star (uReal a (a⁻¹ • x)) * f (a⁻¹ • x)) := by
          ext x
          have hu : uReal a (a⁻¹ • x) = ((Real.sqrt (a ^ 3) : ℝ) : ℂ) * u1 x := by
            simp only [uReal, u1, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le]
            have h1 : Real.sqrt (a ^ 3 / π) = Real.sqrt (a ^ 3) * Real.sqrt (1 / π) := by
              rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ a ^ 3), mul_one_div]
            rw [h1, show -a * (a⁻¹ * ‖x‖) = -‖x‖ by field_simp [ha.ne']]; push_cast; ring
          rw [hu, star_mul]
          have hsc : star ((Real.sqrt (a ^ 3) : ℝ) : ℂ) = ((Real.sqrt (a ^ 3) : ℝ) : ℂ) := Complex.conj_ofReal _
          have hrt : ((Real.sqrt (a ^ 3)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (a ^ 3) : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', Complex.ofReal_one]
          rw [hsc]
          calc star (u1 x) * fa x = (((Real.sqrt (a ^ 3)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (a ^ 3) : ℝ) : ℂ)) * (star (u1 x) * f (a⁻¹ • x)) := by
                rw [hrt, one_mul]
            _ = ((Real.sqrt (a ^ 3)⁻¹ : ℝ) : ℂ) * (star (u1 x) * ((Real.sqrt (a ^ 3) : ℝ) : ℂ) * f (a⁻¹ • x)) := by ring
        rw [hpt, integral_const_mul, Measure.integral_comp_smul volume (fun y => star (uReal a y) * f y) a⁻¹]
        simp only [finrank_euclideanSpace, Fintype.card_fin]
        rw [abs_of_pos (by positivity), show (a⁻¹ ^ 3)⁻¹ = a ^ 3 by field_simp [ha.ne'], Complex.real_smul, ← mul_assoc]
        congr 1
        rw [← Complex.ofReal_mul]
        congr 1
        have hrt_pos : 0 < Real.sqrt (a ^ 3) := Real.sqrt_pos.mpr (by positivity)
        rw [Real.sqrt_inv]
        calc (Real.sqrt (a ^ 3))⁻¹ * a ^ 3 = (Real.sqrt (a ^ 3))⁻¹ * (Real.sqrt (a ^ 3) * Real.sqrt (a ^ 3)) := by
              rw [Real.mul_self_sqrt (by positivity)]
          _ = Real.sqrt (a ^ 3) := by field_simp [hrt_pos.ne']
      rw [heq, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hr0 : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR fa r‖ ^ 2) =
        a * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR f r‖ ^ 2) := by
      have hpt : (fun r : ℝ => r ^ 2 * ‖sphAvgR fa r‖ ^ 2) =
          fun r => a⁻¹ ^ 2 * (r ^ 2 * ‖sphAvgR f (a⁻¹ * r)‖ ^ 2) := by
        ext r; rw [sphAvgR_smul_scale hf ha r, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, mul_pow]; ring
      rw [hpt, integral_const_mul, hscale_1d a ha 2 (fun t => ‖sphAvgR f t‖ ^ 2), ← mul_assoc]
      congr 1; field_simp [ha.ne']
    have hr1 : (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg fa r‖ ^ 2) =
        a ^ 2 * (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) := by
      have hpt : (fun r : ℝ => r * ‖sphAvg fa r‖ ^ 2) = fun r => r ^ 1 * ‖sphAvg f (a⁻¹ * r)‖ ^ 2 := by
        ext r; rw [sphAvg_smul_scale ha r, pow_one]
      rw [hpt, hscale_1d a ha 1 (fun t => ‖sphAvg f t‖ ^ 2)]
      simp only [pow_one]
    have hr2 : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg fa r‖ ^ 2) =
        a ^ 3 * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2) := by
      have hpt : (fun r : ℝ => r ^ 2 * ‖sphAvg fa r‖ ^ 2) = fun r => r ^ 2 * ‖sphAvg f (a⁻¹ * r)‖ ^ 2 := by
        ext r; rw [sphAvg_smul_scale ha r]
      rw [hpt, hscale_1d a ha 2 (fun t => ‖sphAvg f t‖ ^ 2)]
    exact ⟨hfa1, hfa_cs, hgrad, hatt, hmass, hov, hr0, hr1, hr2⟩
  obtain ⟨hf1, hcs1, hgrad1, hatt1, hmass1, _, hr01, hr11, hr21⟩ := hscale_3d a1 ha1
  obtain ⟨hf0, hcs0, _, _, _, hov0, hr00, hr10, hr20⟩ := hscale_3d a0 ha0
  have hA := (gap_smooth_compact_core hf1 hcs1).1
  rw [hgrad1, hatt1, hmass1, hr01, hr11, hr21] at hA
  have hA' : 0 ≤ (1 / 2 : ℝ) * (∫ x : E3, ∑ i : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2) -
      a1 * (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) + (a1 ^ 2 / 8) * (∫ x : E3, ‖f x‖ ^ 2) -
      4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR f r‖ ^ 2) -
        a1 * (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) +
        (a1 ^ 2 / 8) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2)) := by
    have hfac : (1 / 2 : ℝ) * (a1 * ∫ x : E3, ∑ i : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2) -
        a1 ^ 2 * (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (1 / 8 : ℝ) * (a1 ^ 3 * ∫ x : E3, ‖f x‖ ^ 2) -
        4 * π * ((1 / 2 : ℝ) * (a1 * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR f r‖ ^ 2) -
          a1 ^ 2 * (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) +
          (1 / 8 : ℝ) * (a1 ^ 3 * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2)) =
        a1 * ((1 / 2 : ℝ) * (∫ x : E3, ∑ i : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2) -
          a1 * (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) + (a1 ^ 2 / 8) * (∫ x : E3, ‖f x‖ ^ 2) -
          4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR f r‖ ^ 2) -
            a1 * (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) +
            (a1 ^ 2 / 8) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2))) := by ring
    rw [hfac] at hA
    exact nonneg_of_mul_nonneg_right hA ha1
  have hR := (gap_smooth_compact_core hf0 hcs0).2.1
  rw [hov0, hr00, hr10, hr20] at hR
  have hR' : 0 ≤ 4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR f r‖ ^ 2) -
        a0 * (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) +
        (a0 ^ 2 / 8) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2)) +
      (3 * a0 ^ 2 / 8) * ‖inner2 (uReal a0) f‖ ^ 2 := by
    have hfac : 4 * π * ((1 / 2 : ℝ) * (a0 * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR f r‖ ^ 2) -
          a0 ^ 2 * (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) +
          (1 / 8 : ℝ) * (a0 ^ 3 * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2)) +
        (3 / 8 : ℝ) * (a0 ^ 3 * ‖inner2 (uReal a0) f‖ ^ 2) =
        a0 * (4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvgR f r‖ ^ 2) -
          a0 * (∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) +
          (a0 ^ 2 / 8) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2)) +
        (3 * a0 ^ 2 / 8) * ‖inner2 (uReal a0) f‖ ^ 2) := by ring
    rw [hfac] at hR
    exact nonneg_of_mul_nonneg_right hR ha0
  linarith

/-! ### Section H3-3: Elementary exp(-x) rational bounds, Newton abs-diff, and C_ang / C_rad -/

private def evQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: l, r => c + r * evQ l r

private lemma evQ_cast (l : List ℚ) (r : ℚ) : (evQ l r : ℝ) = ev l (r : ℝ) := by
  induction l with
  | nil => simp [evQ, ev]
  | cons c l ih => simp only [evQ, ev, Rat.cast_add, Rat.cast_mul, ih]

private def A3 (z : ℚ) (P : List ℚ) : List ℚ := lanti (z + z) (0 :: 0 :: 0 :: P2 P) ((P2 P).length + 4)
private def A0 (z : ℚ) (P : List ℚ) : List ℚ := lanti (z + z) (P2 P) ((P2 P).length + 1)
private def dirq (z : ℚ) (P : List ℚ) : ℚ := lJ (z + z) 0 (0 :: 0 :: lmul (dl z P) (dl z P)) / nu z P
private def V1rq (z : ℚ) (P : List ℚ) : ℚ := lJ (z + z) 0 (0 :: P2 P) / nu z P
private def Sjq (alpha z : ℚ) (P : List ℚ) : ℚ := lJ (alpha + z) 0 (0 :: 0 :: lmul [1] P)

private def taylorSumPos (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => taylorSumPos x n + x ^ n / (n.factorial : ℚ)

private def E_up_q (x : ℚ) : ℚ :=
  let s := taylorSumPos (x / 2) 8
  1 / (s * s)

private def taylorSumAlt (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => taylorSumAlt x n + (-x) ^ n / (n.factorial : ℚ)

private def E_lo_q (x : ℚ) : ℚ :=
  let s := taylorSumAlt (x / 4) 6
  if s ≤ 0 then 0 else
    let s2 := s * s
    s2 * s2

private lemma taylorSumPos_cast (x : ℚ) (n : ℕ) :
    (taylorSumPos x n : ℝ) = ∑ k ∈ Finset.range n, (x : ℝ) ^ k / (k.factorial : ℝ) := by
  induction n with
  | zero => simp [taylorSumPos]
  | succ n ih => rw [taylorSumPos, Finset.sum_range_succ, Rat.cast_add, ih]; push_cast; ring

private lemma taylorSumAlt_cast (x : ℚ) (n : ℕ) :
    (taylorSumAlt x n : ℝ) = ∑ k ∈ Finset.range n, (-(x : ℝ)) ^ k / (k.factorial : ℝ) := by
  induction n with
  | zero => simp [taylorSumAlt]
  | succ n ih => rw [taylorSumAlt, Finset.sum_range_succ, Rat.cast_add, ih]; push_cast; ring

private lemma exp_neg_le_E_up {x : ℚ} (hx : 0 ≤ x) :
    Real.exp (-(x : ℝ)) ≤ (E_up_q x : ℝ) := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) / 2 := by
    have h0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  have hs_le : (taylorSumPos (x / 2) 8 : ℝ) ≤ Real.exp ((x : ℝ) / 2) := by
    rw [taylorSumPos_cast]
    simpa [Rat.cast_div, Rat.cast_ofNat] using Real.sum_le_exp_of_nonneg hxR 8
  have hs_pos : (0 : ℝ) < (taylorSumPos (x / 2) 8 : ℝ) := by
    rw [taylorSumPos_cast]
    have h0 : (0 : ℕ) ∈ Finset.range 8 := by decide
    have hge : (1 : ℝ) ≤ ∑ k ∈ Finset.range 8, (((x / 2 : ℚ) : ℝ) ^ k / (k.factorial : ℝ)) := by
      calc (1 : ℝ) = (((x / 2 : ℚ) : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ)) := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ => ((x / 2 : ℚ) : ℝ) ^ k / (k.factorial : ℝ)) (fun k _ => by
            have hx2 : (0 : ℝ) ≤ ((x / 2 : ℚ) : ℝ) := by exact_mod_cast (show (0 : ℚ) ≤ x / 2 by linarith)
            exact div_nonneg (pow_nonneg hx2 k) (Nat.cast_nonneg _)) h0
    linarith
  have hsq : (taylorSumPos (x / 2) 8 : ℝ) * (taylorSumPos (x / 2) 8 : ℝ) ≤ Real.exp (x : ℝ) := by
    calc _ ≤ Real.exp ((x : ℝ) / 2) * Real.exp ((x : ℝ) / 2) := mul_le_mul hs_le hs_le hs_pos.le (Real.exp_pos _).le
      _ = Real.exp (x : ℝ) := by rw [← Real.exp_add]; congr 1; ring
  rw [E_up_q, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (mul_pos hs_pos hs_pos) hsq

private lemma exp_neg_alt_bound (n : ℕ) : ∀ y : ℝ, 0 ≤ y →
    0 ≤ (-1 : ℝ) ^ n * (Real.exp (-y) - ∑ k ∈ Finset.range n, (-y) ^ k / (k.factorial : ℝ)) := by
  induction n with
  | zero => intro y _; simp [(Real.exp_pos (-y)).le]
  | succ n ih =>
    intro y hy
    let g : ℝ → ℝ := fun t =>
      (-1 : ℝ) ^ (n + 1) * (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), (-t) ^ k / (k.factorial : ℝ))
    have hg0 : g 0 = 0 := by
      simp only [g, neg_zero, Real.exp_zero]
      have : ∑ k ∈ Finset.range (n + 1), (0 : ℝ) ^ k / (k.factorial : ℝ) = 1 := by
        rw [Finset.sum_range_succ']; simp
      rw [this, sub_self, mul_zero]
    have hgd : ∀ t : ℝ, HasDerivAt g
        ((-1 : ℝ) ^ n * (Real.exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ))) t := by
      intro t
      have hd1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hd2 : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range (n + 1), (-s) ^ k / (k.factorial : ℝ))
          (-(∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ))) t := by
        rw [show (fun s : ℝ => ∑ k ∈ Finset.range (n + 1), (-s) ^ k / (k.factorial : ℝ)) =
            fun s => (∑ k ∈ Finset.range n, (-s) ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1 by
          ext s; rw [Finset.sum_range_succ']; simp]
        have hsum : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range n, (-s) ^ (k + 1) / ((k + 1).factorial : ℝ))
            (∑ k ∈ Finset.range n, -((-t) ^ k / (k.factorial : ℝ))) t := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          have hneg : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) t := (hasDerivAt_id t).neg
          have hp : HasDerivAt (fun s : ℝ => (-s) ^ (k + 1)) ((k + 1 : ℕ) * (-t) ^ k * (-1 : ℝ)) t :=
            hneg.pow (k + 1)
          have hdiv := hp.div_const ((k + 1).factorial : ℝ)
          refine hdiv.congr_deriv ?_
          rw [Nat.factorial_succ]; push_cast
          have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          have h2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          field_simp [h1, h2]
        simpa [Finset.sum_neg_distrib] using hsum.add_const (1 : ℝ)
      exact ((hd1.sub hd2).const_mul ((-1 : ℝ) ^ (n + 1))).congr_deriv (by rw [pow_succ]; ring)
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hgd t).continuousAt.continuousWithinAt)
        (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hgd t).deriv]; exact ih t (le_of_lt (by simpa [interior_Ici] using ht)))
    have hle := hmono (Set.mem_Ici.mpr le_rfl) hy hy
    rwa [hg0] at hle

private lemma E_lo_le_exp_neg {x : ℚ} (hx : 0 ≤ x) :
    (E_lo_q x : ℝ) ≤ Real.exp (-(x : ℝ)) := by
  unfold E_lo_q; dsimp only
  split_ifs with h
  · rw [Rat.cast_zero]; exact (Real.exp_pos _).le
  · push_neg at h
    have hs_pos : (0 : ℝ) < (taylorSumAlt (x / 4) 6 : ℝ) := by exact_mod_cast h
    have hy : (0 : ℝ) ≤ (x : ℝ) / 4 := by
      have h0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    have h6 := exp_neg_alt_bound 6 ((x : ℝ) / 4) hy
    norm_num at h6
    have hs_le : (taylorSumAlt (x / 4) 6 : ℝ) ≤ Real.exp (-((x : ℝ) / 4)) := by
      rw [taylorSumAlt_cast]; simpa [Rat.cast_div, Rat.cast_ofNat] using h6
    have h2 : (taylorSumAlt (x / 4) 6 : ℝ) ^ 2 ≤ (Real.exp (-((x : ℝ) / 4))) ^ 2 :=
      pow_le_pow_left₀ hs_pos.le hs_le 2
    have h4 : ((taylorSumAlt (x / 4) 6 : ℝ) ^ 2) ^ 2 ≤ ((Real.exp (-((x : ℝ) / 4))) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h2 2
    have hexp : ((Real.exp (-((x : ℝ) / 4))) ^ 2) ^ 2 = Real.exp (-(x : ℝ)) := by
      rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; ring
    push_cast
    calc _ = ((taylorSumAlt (x / 4) 6 : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ _ := h4
      _ = _ := hexp

private lemma newton_abs_diff_theta {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hne : R ≠ r) :
    ∫ θ in Set.Ioo (0 : ℝ) π,
      Real.sin θ * |1 / Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ) - 1 / max R r| =
      min R r / (max R r) ^ 2 := by
  set M := max R r; set m := min R r
  have hM : 0 < M := lt_of_lt_of_le hR (le_max_left _ _)
  have hm : 0 < m := lt_min hR hr
  have hm_lt_M : m < M := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [m, M, min_eq_left h.le, max_eq_right h.le, h]
    · simp [m, M, min_eq_right h.le, max_eq_left h.le, h]
  have hprod : R * r = M * m := by
    rcases le_total R r with h | h
    · simp [M, m, max_eq_right h, min_eq_left h, mul_comm]
    · simp [M, m, max_eq_left h, min_eq_right h]
  have hsum_sq : R ^ 2 + r ^ 2 = M ^ 2 + m ^ 2 := by
    rcases le_total R r with h | h
    · simp [M, m, max_eq_right h, min_eq_left h, add_comm]
    · simp [M, m, max_eq_left h, min_eq_right h]
  have hpos : ∀ θ : ℝ, 0 < R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ := fun θ => by
    have h1 := Real.cos_le_one θ
    have h2 : 0 < (R - r) ^ 2 := by positivity [sub_ne_zero.mpr hne]
    have h3 : R * r * Real.cos θ ≤ R * r * 1 := by gcongr
    nlinarith
  set θ0 : ℝ := Real.arccos (m / (2 * M))
  have harg1 : -1 ≤ m / (2 * M) := by linarith [div_pos hm (by positivity : (0 : ℝ) < 2 * M)]
  have harg2 : m / (2 * M) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hcos0 : Real.cos θ0 = m / (2 * M) := Real.cos_arccos harg1 harg2
  have hθ0_ge : 0 ≤ θ0 := Real.arccos_nonneg _
  have hθ0_le : θ0 ≤ π := Real.arccos_le_pi _
  let s : ℝ → ℝ := fun θ => Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ)
  have hs0 : s θ0 = M := by
    simp only [s, hsum_sq, mul_assoc 2 R r, hprod, hcos0]
    have : M ^ 2 + m ^ 2 - 2 * (M * m) * (m / (2 * M)) = M ^ 2 := by field_simp; ring
    rw [this, Real.sqrt_sq hM.le]
  have hs_at_0 : s 0 = M - m := by
    simp only [s, hsum_sq, mul_assoc 2 R r, hprod, Real.cos_zero]
    rw [show M ^ 2 + m ^ 2 - 2 * (M * m) * 1 = (M - m) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hs_at_pi : s π = M + m := by
    simp only [s, hsum_sq, mul_assoc 2 R r, hprod, Real.cos_pi]
    rw [show M ^ 2 + m ^ 2 - 2 * (M * m) * -1 = (M + m) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hd_s : ∀ θ : ℝ, HasDerivAt (fun t => s t / (R * r)) (Real.sin θ / s θ) θ := fun θ => by
    have h1 : HasDerivAt (fun t => R ^ 2 + r ^ 2 - 2 * R * r * Real.cos t)
        (-(2 * R * r * -Real.sin θ)) θ := ((Real.hasDerivAt_cos θ).const_mul _).const_sub _
    have h2 := (h1.sqrt (hpos θ).ne').div_const (R * r)
    have h3 := Real.sqrt_pos.mpr (hpos θ)
    refine h2.congr_deriv ?_
    change _ = Real.sin θ / Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ)
    rw [div_div, div_eq_div_iff (by positivity) h3.ne']; ring
  have hd_c : ∀ θ : ℝ, HasDerivAt (fun t => Real.cos t / M) (-Real.sin θ / M) θ := fun θ => by
    simpa [neg_div] using (Real.hasDerivAt_cos θ).div_const M
  have hcont : Continuous (fun θ => Real.sin θ * |1 / s θ - 1 / M|) := by
    have hcs : Continuous s := by fun_prop
    exact Real.continuous_sin.mul ((continuous_const.div hcs fun θ => (Real.sqrt_pos.mpr (hpos θ)).ne').sub continuous_const).abs
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 θ0) (hcont.intervalIntegrable θ0 π)]
  have hI1 : ∫ θ in (0 : ℝ)..θ0, Real.sin θ * |1 / s θ - 1 / M| = m / (2 * M ^ 2) := by
    have hcongr : ∀ θ ∈ Set.uIcc 0 θ0, Real.sin θ * |1 / s θ - 1 / M| = Real.sin θ / s θ - Real.sin θ / M := by
      intro θ hθ; rw [Set.uIcc_of_le hθ0_ge] at hθ
      have hcos_ge : m / (2 * M) ≤ Real.cos θ := by
        rw [← hcos0]; exact Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans hθ0_le⟩ ⟨hθ0_ge, hθ0_le⟩ hθ.2
      have hs_le : s θ ≤ M := by
        rw [← Real.sqrt_sq hM.le]; apply Real.sqrt_le_sqrt; rw [hsum_sq, mul_assoc 2 R r, hprod]
        have : 2 * (M * m) * (m / (2 * M)) = m ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hcos_ge (by positivity : (0 : ℝ) ≤ 2 * (M * m))]
      have hnn : 0 ≤ 1 / s θ - 1 / M := sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hpos θ)) hs_le)
      rw [abs_of_nonneg hnn]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd1 : ∀ θ ∈ Set.uIcc 0 θ0, HasDerivAt (fun t => s t / (R * r) + Real.cos t / M)
        (Real.sin θ / s θ - Real.sin θ / M) θ := fun θ _ => ((hd_s θ).add (hd_c θ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((Real.continuous_sin.div (by fun_prop) fun θ => (Real.sqrt_pos.mpr (hpos θ)).ne').sub
        (Real.continuous_sin.div_const M) |>.intervalIntegrable _ _)]
    rw [hs0, hs_at_0, hcos0, Real.cos_zero, hprod]; field_simp; ring
  have hI2 : ∫ θ in θ0..π, Real.sin θ * |1 / s θ - 1 / M| = m / (2 * M ^ 2) := by
    have hcongr : ∀ θ ∈ Set.uIcc θ0 π, Real.sin θ * |1 / s θ - 1 / M| = Real.sin θ / M - Real.sin θ / s θ := by
      intro θ hθ; rw [Set.uIcc_of_le hθ0_le] at hθ
      have hcos_le : Real.cos θ ≤ m / (2 * M) := by
        rw [← hcos0]; exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0_ge, hθ0_le⟩ ⟨hθ0_ge.trans hθ.1, hθ.2⟩ hθ.1
      have hs_ge : M ≤ s θ := by
        rw [← Real.sqrt_sq hM.le]; apply Real.sqrt_le_sqrt; rw [hsum_sq, mul_assoc 2 R r, hprod]
        have : 2 * (M * m) * (m / (2 * M)) = m ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hcos_le (by positivity : (0 : ℝ) ≤ 2 * (M * m))]
      have hnp : 1 / s θ - 1 / M ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le hM hs_ge)
      rw [abs_of_nonpos hnp]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd2 : ∀ θ ∈ Set.uIcc θ0 π, HasDerivAt (fun t => -(Real.cos t / M) - s t / (R * r))
        (Real.sin θ / M - Real.sin θ / s θ) θ := fun θ _ => ((hd_c θ).neg.sub (hd_s θ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
      (((Real.continuous_sin.div_const M).sub
        (Real.continuous_sin.div (by fun_prop) fun θ => (Real.sqrt_pos.mpr (hpos θ)).ne')).intervalIntegrable _ _)]
    rw [hs0, hs_at_pi, hcos0, Real.cos_pi, hprod]; field_simp; ring
  rw [hI1, hI2]; ring

private lemma newton_abs_diff {f : ℝ → ℝ} {x : E3} (hx : x ≠ 0)
    (hi : Integrable (fun y : E3 => f ‖y‖ * |1 / dist x y - 1 / max ‖x‖ ‖y‖|)) :
    ∫ y : E3, f ‖y‖ * |1 / dist x y - 1 / max ‖x‖ ‖y‖| =
      2 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r * (min ‖x‖ r / (max ‖x‖ r) ^ 2) := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let e : E3 := sphVec ‖x‖ 0 0
  have hen : ‖e‖ = ‖x‖ := norm_sphVec _ _ _ hR.le
  let T := Submodule.reflection (Submodule.span ℝ ({e - x} : Set E3))ᗮ
  have hT : T e = x := Submodule.reflection_sub hen
  have hc : (fun y : E3 => f ‖y‖ * |1 / dist e y - 1 / max ‖x‖ ‖y‖|) =
      (fun y : E3 => f ‖y‖ * |1 / dist x y - 1 / max ‖x‖ ‖y‖|) ∘ T := by
    funext y; simp only [Function.comp, T.norm_map]; rw [← hT, T.dist_map]
  have hi' : Integrable (fun y : E3 => f ‖y‖ * |1 / dist e y - 1 / max ‖x‖ ‖y‖|) := by
    rw [hc]; exact (T.measurePreserving.integrable_comp_emb T.toMeasurableEquiv.measurableEmbedding).mpr hi
  have h0 : ∫ y : E3, f ‖y‖ * |1 / dist x y - 1 / max ‖x‖ ‖y‖| =
      ∫ y : E3, f ‖y‖ * |1 / dist e y - 1 / max ‖x‖ ‖y‖| := by
    rw [hc]; exact (T.measurePreserving.integral_comp T.toMeasurableEquiv.measurableEmbedding _).symm
  have hdist : ∀ r θ φ : ℝ, dist e (sphVec r θ φ) =
      Real.sqrt (‖x‖ ^ 2 + r ^ 2 - 2 * ‖x‖ * r * Real.cos θ) := fun r θ φ => by
    rw [EuclideanSpace.dist_eq]; congr 1
    simp [e, sphVec, Fin.sum_univ_three, Real.dist_eq, sq_abs]
    linear_combination (r * Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [h0, integral_eq_spherical hi', ← integral_const_mul]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), r ≠ ‖x‖ :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with r hr1 hr
  have hr0 : (0 : ℝ) < r := hr
  have h1 : ∀ θ ∈ Set.Ioo (0 : ℝ) π, (∫ φ in Set.Ioo (0 : ℝ) (2 * π),
      (r ^ 2 * Real.sin θ) • (f ‖sphVec r θ φ‖ * |1 / dist e (sphVec r θ φ) - 1 / max ‖x‖ ‖sphVec r θ φ‖|)) =
      (2 * π * r ^ 2 * f r) *
        (Real.sin θ * |1 / Real.sqrt (‖x‖ ^ 2 + r ^ 2 - 2 * ‖x‖ * r * Real.cos θ) - 1 / max ‖x‖ r|) := by
    intro θ _
    simp_rw [hdist, norm_sphVec _ _ _ hr0.le]
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by rw [sub_zero]; positivity : (0 : ℝ) ≤ 2 * π - 0), sub_zero,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_const_mul,
    newton_abs_diff_theta hR hr0 (Ne.symm hr1)]
  ring

private def checkGridAng (Z : ℕ) (z : ℚ) (P : List ℚ) (C_ang : ℚ) : Bool :=
  let nuv := nu z P
  let a1 := A1 z P
  let a3 := A3 z P
  let a0 := A0 z P
  let r0 := (3 : ℚ) / (Z : ℚ)
  let b0 := r0 / 18
  decide (-hd0 a3 ≤ 2 * nuv * C_ang * r0) &&
  decide (evQ a1 b0 ≤ 0) &&
  decide (hd0 a0 ≤ 0) &&
  decide ((nuv + evQ a1 b0 * E_lo_q (2 * z * b0)) + b0 ^ 2 * (-hd0 a0) ≤ 2 * nuv * C_ang) &&
  (List.range 17).all fun idx =>
    let i := idx + 1
    let a := r0 * (i : ℚ) / 18
    let b := r0 * ((i + 1 : ℕ) : ℚ) / 18
    decide (evQ a3 b ≤ 0) &&
    decide (evQ a0 a ≤ 0) &&
    decide ((-hd0 a3 + evQ a3 b * E_lo_q (2 * z * b)) + b ^ 3 * (-evQ a0 a * E_up_q (2 * z * a)) ≤ 2 * nuv * C_ang * a)

set_option maxHeartbeats 1200000 in
private lemma c_ang_bound {Z : ℕ} (hZ : 0 < Z) {s : ℝ} {z C_ang : ℚ} {P : List ℚ}
    (hz : 0 < z) (hn : 0 < nu z P) (hC : 0 < C_ang)
    (l1 : lzero (ladd (dl (z + z) (A1 z P)) (lsm (-1) (0 :: 0 :: P2 P))) = true)
    (l3 : lzero (ladd (dl (z + z) (A3 z P)) (lsm (-1) (0 :: 0 :: 0 :: P2 P))) = true)
    (l0 : lzero (ladd (dl (z + z) (A0 z P)) (lsm (-1) (P2 P))) = true)
    (h10 : hd0 (A1 z P) = -nu z P)
    (hs : 4 * π * s ^ 2 = 1 / (nu z P : ℝ))
    (hgrid : checkGridAng Z z P C_ang = true) {x : E3} (hx : x ≠ 0) :
    ∫ y : E3, ‖phi s z P y‖ ^ 2 * |1 / dist x y - 1 / max ‖x‖ ‖y‖| ≤ (C_ang : ℝ) / ‖x‖ := by
  have hpi := Real.pi_pos
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hzz : 0 < z + z := by linarith
  have hnR : (0 : ℝ) < (nu z P : ℝ) := by exact_mod_cast hn
  have hC_R : (0 : ℝ) < (C_ang : ℝ) := by exact_mod_cast hC
  have hpe_nn : ∀ r : ℝ, 0 ≤ pe (P2 P) (z + z) r := fun r => by
    unfold pe P2; rw [ev_mul]; exact mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have hi_abs : Integrable (fun y : E3 => (fun r => s ^ 2 * pe (P2 P) (z + z) r) ‖y‖ *
      |1 / dist x y - 1 / max ‖x‖ ‖y‖|) := by
    have h1 := (coulomb_grad_bound (phi_H s hz P) x).1
    have h2 : Integrable (fun y : E3 => ‖phi s z P y‖ ^ 2 / ‖x‖) :=
      ((phi_H s hz P).1.norm.integrable_sq).div_const ‖x‖
    have hmeas : AEStronglyMeasurable (fun y : E3 => (fun r => s ^ 2 * pe (P2 P) (z + z) r) ‖y‖ *
        |1 / dist x y - 1 / max ‖x‖ ‖y‖|) volume := by
      have hm1 : Measurable (fun y : E3 => s ^ 2 * pe (P2 P) (z + z) ‖y‖) := measurable_const.mul (pe_meas _ _)
      have hm2 : Measurable (fun y : E3 => |1 / dist x y - 1 / max ‖x‖ ‖y‖|) :=
        ((measurable_const.div (continuous_dist.comp (continuous_const.prodMk continuous_id)).measurable).sub
          (measurable_const.div (measurable_const.max measurable_norm))).abs
      exact (hm1.mul hm2).aestronglyMeasurable
    refine (h1.add h2).mono' hmeas (Eventually.of_forall fun y => ?_)
    have hsq : s ^ 2 * pe (P2 P) (z + z) ‖y‖ = ‖phi s z P y‖ ^ 2 := (phi_sq s z P y).symm
    dsimp only; rw [hsq, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    have htri : |1 / dist x y - 1 / max ‖x‖ ‖y‖| ≤ 1 / dist x y + 1 / ‖x‖ := by
      calc _ ≤ |1 / dist x y| + |1 / max ‖x‖ ‖y‖| := abs_sub _ _
        _ = 1 / dist x y + 1 / max ‖x‖ ‖y‖ := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 1 / dist x y + 1 / ‖x‖ := add_le_add le_rfl (one_div_le_one_div_of_le hR (le_max_left _ _))
    have hdist_eq : dist x y = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdist_eq] at htri
    calc ‖phi s z P y‖ ^ 2 * |1 / dist x y - 1 / max ‖x‖ ‖y‖|
        ≤ ‖phi s z P y‖ ^ 2 * (1 / ‖y - x‖ + 1 / ‖x‖) := by
          rw [hdist_eq]; exact mul_le_mul_of_nonneg_left htri (sq_nonneg _)
      _ = ‖phi s z P y‖ ^ 2 / ‖y - x‖ + ‖phi s z P y‖ ^ 2 / ‖x‖ := by ring
  have hnewt := newton_abs_diff (f := fun r => s ^ 2 * pe (P2 P) (z + z) r) hx hi_abs
  simp_rw [phi_sq]
  rw [hnewt]
  -- Split Ioi 0 into Ioc 0 ‖x‖ and Ioi ‖x‖!
  have e1 : ∀ r ∈ Set.Ioc (0 : ℝ) ‖x‖,
      r ^ 2 * (s ^ 2 * pe (P2 P) (z + z) r) * (min ‖x‖ r / (max ‖x‖ r) ^ 2) =
      (s ^ 2 / ‖x‖ ^ 2) * pe (0 :: 0 :: 0 :: P2 P) (z + z) r := fun r hr => by
    rw [min_eq_right hr.2, max_eq_left hr.2, pe_X, pe_X, pe_X]; ring
  have e2 : ∀ r ∈ Set.Ioi ‖x‖,
      r ^ 2 * (s ^ 2 * pe (P2 P) (z + z) r) * (min ‖x‖ r / (max ‖x‖ r) ^ 2) =
      (s ^ 2 * ‖x‖) * pe (P2 P) (z + z) r := fun r hr => by
    have hr0 : r ≠ 0 := (hR.trans hr).ne'
    rw [min_eq_left hr.le, max_eq_right hr.le]; field_simp [hr0]
  have i1 : IntegrableOn (fun r => (s ^ 2 / ‖x‖ ^ 2) * pe (0 :: 0 :: 0 :: P2 P) (z + z) r) (Set.Ioc 0 ‖x‖) :=
    ((pe_int hzz _).1.mono_set Set.Ioc_subset_Ioi_self).const_mul _
  have i2 : IntegrableOn (fun r => (s ^ 2 * ‖x‖) * pe (P2 P) (z + z) r) (Set.Ioi ‖x‖) :=
    ((pe_int hzz _).1.mono_set (Set.Ioi_subset_Ioi hR.le)).const_mul _
  rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (i1.congr_fun (fun r hr => (e1 r hr).symm) measurableSet_Ioc)
      (i2.congr_fun (fun r hr => (e2 r hr).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc e1, setIntegral_congr_fun measurableSet_Ioi e2,
    integral_const_mul, integral_const_mul]
  have h2pis2 : 2 * π * s ^ 2 = 1 / (2 * (nu z P : ℝ)) := by
    have : 2 * (2 * π * s ^ 2) = 1 / (nu z P : ℝ) := by linarith
    field_simp [hnR.ne'] at this ⊢; linarith
  -- Reduce to showing (1/‖x‖) * ∫_0^‖x‖ X^3 P2 + ‖x‖^2 * ∫_‖x‖^∞ P2 ≤ 2 * nu * C_ang!
  suffices hmain : (1 / ‖x‖) * (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) +
      ‖x‖ ^ 2 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r) ≤ 2 * (nu z P : ℝ) * (C_ang : ℝ) by
    have heq : 2 * π * ((s ^ 2 / ‖x‖ ^ 2) * (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) +
        (s ^ 2 * ‖x‖) * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r)) =
        (1 / (2 * (nu z P : ℝ) * ‖x‖)) *
          ((1 / ‖x‖) * (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) +
            ‖x‖ ^ 2 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r)) := by
      have : 2 * π * s ^ 2 = 1 / (2 * (nu z P : ℝ)) := h2pis2
      calc 2 * π * ((s ^ 2 / ‖x‖ ^ 2) * (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) +
            (s ^ 2 * ‖x‖) * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r))
          = (2 * π * s ^ 2) * ((1 / ‖x‖ ^ 2) * (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) +
              ‖x‖ * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r)) := by ring
        _ = (1 / (2 * (nu z P : ℝ))) * ((1 / ‖x‖ ^ 2) * (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) +
              ‖x‖ * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r)) := by rw [this]
        _ = _ := by field_simp [hnR.ne', hR.ne']
    rw [heq]
    calc (1 / (2 * (nu z P : ℝ) * ‖x‖)) * _ ≤ (1 / (2 * (nu z P : ℝ) * ‖x‖)) * (2 * (nu z P : ℝ) * (C_ang : ℝ)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = (C_ang : ℝ) / ‖x‖ := by field_simp [hnR.ne', hR.ne']
  -- Unpack checkGridAng!
  simp only [checkGridAng, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hgrid
  obtain ⟨⟨⟨⟨hr0_check, ha1_neg⟩, ha0_neg⟩, hnear0⟩, hgrid_i⟩ := hgrid
  set r0 : ℚ := (3 : ℚ) / (Z : ℚ)
  set b0 : ℚ := r0 / 18
  have hr0_pos : (0 : ℝ) < (r0 : ℝ) := by
    have hZp : (0 : ℚ) < (Z : ℚ) := by exact_mod_cast hZ
    have : (0 : ℚ) < r0 := div_pos (by norm_num) hZp
    exact_mod_cast this
  have hb0_pos : (0 : ℝ) < (b0 : ℝ) := by simp only [b0, Rat.cast_div, Rat.cast_ofNat]; positivity
  have hpe_a3_0 : ∫ r in Set.Ioi (0 : ℝ), pe (0 :: 0 :: 0 :: P2 P) (z + z) r = -(hd0 (A3 z P) : ℝ) := by
    have := (pe_ftc _ _ hzz l3 0 le_rfl).2
    simpa [pe, ev_at0] using this
  have hpe_a0_0 : ∫ r in Set.Ioi (0 : ℝ), pe (P2 P) (z + z) r = -(hd0 (A0 z P) : ℝ) := by
    have := (pe_ftc _ _ hzz l0 0 le_rfl).2
    simpa [pe, ev_at0] using this
  -- Case 1: r0 ≤ ‖x‖
  by_cases hbig : (r0 : ℝ) ≤ ‖x‖
  · have htail : ‖x‖ ^ 3 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r) ≤
        ∫ r in Set.Ioi ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((pe_int hzz _).1.mono_set (Set.Ioi_subset_Ioi hR.le) |>.const_mul _)
        ((pe_int hzz _).1.mono_set (Set.Ioi_subset_Ioi hR.le)) measurableSet_Ioi fun r hr => ?_
      rw [pe_X, pe_X, pe_X]
      have hpow : ‖x‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hR.le (le_of_lt hr) 3
      calc ‖x‖ ^ 3 * pe (P2 P) (z + z) r ≤ r ^ 3 * pe (P2 P) (z + z) r :=
            mul_le_mul_of_nonneg_right hpow (hpe_nn r)
        _ = r * (r * (r * pe (P2 P) (z + z) r)) := by ring
    have hsum_all : (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) +
        (∫ r in Set.Ioi ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) = -(hd0 (A3 z P) : ℝ) := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((pe_int hzz _).1.mono_set Set.Ioc_subset_Ioi_self)
        ((pe_int hzz _).1.mono_set (Set.Ioi_subset_Ioi hR.le)),
        Set.Ioc_union_Ioi_eq_Ioi hR.le, hpe_a3_0]
    have hcheck : -(hd0 (A3 z P) : ℝ) ≤ 2 * (nu z P : ℝ) * (C_ang : ℝ) * (r0 : ℝ) := by
      exact_mod_cast hr0_check
    have hmul : (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) +
        ‖x‖ ^ 3 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r) ≤ 2 * (nu z P : ℝ) * (C_ang : ℝ) * ‖x‖ := by
      calc _ ≤ -(hd0 (A3 z P) : ℝ) := by linarith
        _ ≤ 2 * (nu z P : ℝ) * (C_ang : ℝ) * (r0 : ℝ) := hcheck
        _ ≤ 2 * (nu z P : ℝ) * (C_ang : ℝ) * ‖x‖ := by gcongr
    have hdiv := div_le_div_of_nonneg_right hmul hR.le
    rw [add_div, mul_div_cancel_right₀ _ hR.ne'] at hdiv
    have he1 : (1 / ‖x‖) * (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) =
        (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) / ‖x‖ := by ring
    have he2 : ‖x‖ ^ 2 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r) =
        ‖x‖ ^ 3 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r) / ‖x‖ := by field_simp [hR.ne']
    linarith
  -- Case 2: ‖x‖ ≤ b0
  by_cases hsmall : ‖x‖ ≤ (b0 : ℝ)
  · have ht1 : (1 / ‖x‖) * (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) ≤
        (nu z P : ℝ) + (evQ (A1 z P) b0 : ℝ) * (E_lo_q (2 * z * b0) : ℝ) := by
      have hle1 : (1 / ‖x‖) * (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) ≤
          ∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: P2 P) (z + z) r := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (((pe_int hzz _).1.mono_set Set.Ioc_subset_Ioi_self).const_mul _)
          ((pe_int hzz _).1.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun r hr => ?_
        rw [pe_X, pe_X, pe_X]
        have hr1 : r / ‖x‖ ≤ 1 := (div_le_one hR).mpr hr.2
        have hnn : 0 ≤ r * (r * pe (P2 P) (z + z) r) := mul_nonneg hr.1.le (mul_nonneg hr.1.le (hpe_nn r))
        calc (1 / ‖x‖) * (r * (r * (r * pe (P2 P) (z + z) r)))
            = (r / ‖x‖) * (r * (r * pe (P2 P) (z + z) r)) := by ring
          _ ≤ 1 * (r * (r * pe (P2 P) (z + z) r)) := mul_le_mul_of_nonneg_right hr1 hnn
          _ = r * (r * pe (P2 P) (z + z) r) := one_mul _
      have hle2 : ∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: P2 P) (z + z) r ≤
          ∫ r in Set.Ioc (0 : ℝ) (b0 : ℝ), pe (0 :: 0 :: P2 P) (z + z) r :=
        setIntegral_mono_set ((pe_int hzz _).1.mono_set Set.Ioc_subset_Ioi_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
            rw [pe_X, pe_X]; exact mul_nonneg hr.1.le (mul_nonneg hr.1.le (hpe_nn r)))
          (Eventually.of_forall (Set.Ioc_subset_Ioc_right hsmall))
      have hftc := (pe_ftc _ _ hzz l1 (b0 : ℝ) hb0_pos.le).1
      have h0 : pe (A1 z P) (z + z) 0 = -(nu z P : ℝ) := by unfold pe; rw [ev_at0, h10]; simp
      rw [h0] at hftc
      have hexp : Real.exp (-((2 * z * b0 : ℚ) : ℝ)) = Real.exp (-((z + z : ℚ) : ℝ) * (b0 : ℝ)) := by
        apply congrArg Real.exp; push_cast; ring
      have hev_le : (evQ (A1 z P) b0 : ℝ) ≤ 0 := by exact_mod_cast ha1_neg
      have hpe_le : pe (A1 z P) (z + z) (b0 : ℝ) ≤ (evQ (A1 z P) b0 : ℝ) * (E_lo_q (2 * z * b0) : ℝ) := by
        unfold pe
        rw [← evQ_cast, ← hexp]
        have hlo := E_lo_le_exp_neg (x := 2 * z * b0) (by
          have hb0q : (0 : ℚ) < b0 := by exact_mod_cast hb0_pos
          exact mul_nonneg (mul_nonneg zero_le_two hz.le) hb0q.le)
        nlinarith only [hev_le, hlo]
      linarith
    have ht2 : ‖x‖ ^ 2 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r) ≤ (b0 : ℝ) ^ 2 * -(hd0 (A0 z P) : ℝ) := by
      have hm1 : ∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r ≤ ∫ r in Set.Ioi (0 : ℝ), pe (P2 P) (z + z) r :=
        setIntegral_mono_set (pe_int hzz _).1 (Eventually.of_forall hpe_nn)
          (Eventually.of_forall (Set.Ioi_subset_Ioi hR.le))
      rw [hpe_a0_0] at hm1
      have hnn : 0 ≤ -(hd0 (A0 z P) : ℝ) := by
        have : (hd0 (A0 z P) : ℝ) ≤ 0 := by exact_mod_cast ha0_neg
        linarith
      exact mul_le_mul (pow_le_pow_left₀ hR.le hsmall 2) hm1 (setIntegral_nonneg measurableSet_Ioi fun r _ => hpe_nn r) (sq_nonneg _)
    have hchk : ((nu z P : ℝ) + (evQ (A1 z P) b0 : ℝ) * (E_lo_q (2 * z * b0) : ℝ)) +
        (b0 : ℝ) ^ 2 * -(hd0 (A0 z P) : ℝ) ≤ 2 * (nu z P : ℝ) * (C_ang : ℝ) := by
      exact_mod_cast hnear0
    linarith
  -- Case 3: b0 < ‖x‖ < r0
  push_neg at hbig hsmall
  set i : ℕ := Nat.floor (18 * ‖x‖ / (r0 : ℝ))
  have hi_ge : 1 ≤ i := by
    rw [Nat.one_le_floor_iff]
    rw [le_div_iff₀ hr0_pos]
    simp only [b0, Rat.cast_div, Rat.cast_ofNat] at hsmall; linarith
  have hi_lt : i < 18 := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ hr0_pos]; push_cast; linarith
  set idx : ℕ := i - 1
  have hidx_lt : idx < 17 := by omega
  have hi_eq : idx + 1 = i := by omega
  obtain ⟨⟨ha3_neg, ha0_neg_i⟩, hstep⟩ := hgrid_i idx hidx_lt
  rw [hi_eq] at ha3_neg ha0_neg_i hstep
  set a_q : ℚ := r0 * (i : ℚ) / 18
  set b_q : ℚ := r0 * ((i + 1 : ℕ) : ℚ) / 18
  have ha_le : (a_q : ℝ) ≤ ‖x‖ := by
    have hfl : (i : ℝ) ≤ 18 * ‖x‖ / (r0 : ℝ) := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hr0_pos] at hfl
    simp only [a_q, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    linarith
  have hb_ge : ‖x‖ ≤ (b_q : ℝ) := by
    have hfl : 18 * ‖x‖ / (r0 : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hr0_pos] at hfl
    simp only [b_q, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    push_cast; linarith
  have ha_pos : (0 : ℝ) < (a_q : ℝ) := by
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    simp only [a_q, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]; positivity
  have hb_pos : (0 : ℝ) < (b_q : ℝ) := lt_of_lt_of_le hR hb_ge
  have ht1 : ∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r ≤
      -(hd0 (A3 z P) : ℝ) + (evQ (A3 z P) b_q : ℝ) * (E_lo_q (2 * z * b_q) : ℝ) := by
    have hmono : ∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r ≤
        ∫ r in Set.Ioc (0 : ℝ) (b_q : ℝ), pe (0 :: 0 :: 0 :: P2 P) (z + z) r :=
      setIntegral_mono_set ((pe_int hzz _).1.mono_set Set.Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
          rw [pe_X, pe_X, pe_X]; exact mul_nonneg hr.1.le (mul_nonneg hr.1.le (mul_nonneg hr.1.le (hpe_nn r))))
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right hb_ge))
    have hftc := (pe_ftc _ _ hzz l3 (b_q : ℝ) hb_pos.le).1
    have h0 : pe (A3 z P) (z + z) 0 = (hd0 (A3 z P) : ℝ) := by unfold pe; rw [ev_at0]; simp
    rw [h0] at hftc
    have hexp : Real.exp (-((2 * z * b_q : ℚ) : ℝ)) = Real.exp (-((z + z : ℚ) : ℝ) * (b_q : ℝ)) := by
      apply congrArg Real.exp; push_cast; ring
    have hev_le : (evQ (A3 z P) b_q : ℝ) ≤ 0 := by exact_mod_cast ha3_neg
    have hlo := E_lo_le_exp_neg (x := 2 * z * b_q) (by
      have hbq : (0 : ℚ) < b_q := by exact_mod_cast hb_pos
      exact mul_nonneg (mul_nonneg zero_le_two hz.le) hbq.le)
    have hpe_le : pe (A3 z P) (z + z) (b_q : ℝ) ≤ (evQ (A3 z P) b_q : ℝ) * (E_lo_q (2 * z * b_q) : ℝ) := by
      unfold pe; rw [← evQ_cast, ← hexp]; nlinarith only [hev_le, hlo]
    linarith
  have ht2 : ‖x‖ ^ 3 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r) ≤
      (b_q : ℝ) ^ 3 * (-(evQ (A0 z P) a_q : ℝ) * (E_up_q (2 * z * a_q) : ℝ)) := by
    have hmono : ∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r ≤ ∫ r in Set.Ioi (a_q : ℝ), pe (P2 P) (z + z) r :=
      setIntegral_mono_set ((pe_int hzz _).1.mono_set (Set.Ioi_subset_Ioi ha_pos.le))
        (Eventually.of_forall hpe_nn) (Eventually.of_forall (Set.Ioi_subset_Ioi ha_le))
    have hftc := (pe_ftc _ _ hzz l0 (a_q : ℝ) ha_pos.le).2
    have hexp : Real.exp (-((2 * z * a_q : ℚ) : ℝ)) = Real.exp (-((z + z : ℚ) : ℝ) * (a_q : ℝ)) := by
      apply congrArg Real.exp; push_cast; ring
    have hev_nn : 0 ≤ -(evQ (A0 z P) a_q : ℝ) := by
      have : (evQ (A0 z P) a_q : ℝ) ≤ 0 := by exact_mod_cast ha0_neg_i
      linarith
    have hup := exp_neg_le_E_up (x := 2 * z * a_q) (by
      have haq : (0 : ℚ) < a_q := by exact_mod_cast ha_pos
      exact mul_nonneg (mul_nonneg zero_le_two hz.le) haq.le)
    have hpe_le : -pe (A0 z P) (z + z) (a_q : ℝ) ≤ -(evQ (A0 z P) a_q : ℝ) * (E_up_q (2 * z * a_q) : ℝ) := by
      unfold pe; rw [← evQ_cast, ← hexp]; nlinarith only [hev_nn, hup]
    exact mul_le_mul (pow_le_pow_left₀ hR.le hb_ge 3) (hmono.trans (by linarith))
      (setIntegral_nonneg measurableSet_Ioi fun r _ => hpe_nn r) (by positivity)
  have hchk : (-(hd0 (A3 z P) : ℝ) + (evQ (A3 z P) b_q : ℝ) * (E_lo_q (2 * z * b_q) : ℝ)) +
      (b_q : ℝ) ^ 3 * (-(evQ (A0 z P) a_q : ℝ) * (E_up_q (2 * z * a_q) : ℝ)) ≤
      2 * (nu z P : ℝ) * (C_ang : ℝ) * (a_q : ℝ) := by
    exact_mod_cast hstep
  have hmul : (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) +
      ‖x‖ ^ 3 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r) ≤ 2 * (nu z P : ℝ) * (C_ang : ℝ) * ‖x‖ := by
    calc _ ≤ 2 * (nu z P : ℝ) * (C_ang : ℝ) * (a_q : ℝ) := by linarith
      _ ≤ 2 * (nu z P : ℝ) * (C_ang : ℝ) * ‖x‖ := by gcongr
  have hdiv := div_le_div_of_nonneg_right hmul hR.le
  rw [add_div, mul_div_cancel_right₀ _ hR.ne'] at hdiv
  have he1 : (1 / ‖x‖) * (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) =
      (∫ r in Set.Ioc (0 : ℝ) ‖x‖, pe (0 :: 0 :: 0 :: P2 P) (z + z) r) / ‖x‖ := by ring
  have he2 : ‖x‖ ^ 2 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r) =
      ‖x‖ ^ 3 * (∫ r in Set.Ioi ‖x‖, pe (P2 P) (z + z) r) / ‖x‖ := by field_simp [hR.ne']
  linarith

/-! ### Section H3-4: 1D Radial IBP Exchange Bound and C_rad -/

private lemma integral_sq_le_cs {S : Set ℝ} (hS : MeasurableSet S) {a b : ℝ → ℝ}
    (ha : IntegrableOn (fun s => a s ^ 2) S) (hb : IntegrableOn (fun s => b s ^ 2) S)
    (hab : IntegrableOn (fun s => a s * b s) S) :
    (∫ s in S, a s * b s) ^ 2 ≤ (∫ s in S, a s ^ 2) * (∫ s in S, b s ^ 2) := by
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ s in S, a s ^ 2) + 2 * t * (∫ s in S, a s * b s) + (∫ s in S, b s ^ 2) := by
    intro t
    have hpt : (fun s => (t * a s + b s) ^ 2) = fun s => t ^ 2 * a s ^ 2 + 2 * t * (a s * b s) + b s ^ 2 := by
      ext s; ring
    have hnn : 0 ≤ ∫ s in S, (t * a s + b s) ^ 2 := setIntegral_nonneg hS fun _ _ => sq_nonneg _
    have h12 : IntegrableOn (fun s => t ^ 2 * a s ^ 2 + 2 * t * (a s * b s)) S :=
      (ha.const_mul (t ^ 2)).add (hab.const_mul (2 * t))
    rw [hpt, integral_add h12 hb, integral_add (ha.const_mul (t ^ 2)) (hab.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  set A := ∫ s in S, a s ^ 2; set B := ∫ s in S, b s ^ 2; set C := ∫ s in S, a s * b s
  have hA : 0 ≤ A := setIntegral_nonneg hS fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := setIntegral_nonneg hS fun _ _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by
      by_contra hne
      have h1 := hq (-(B + 1) / (2 * C))
      have hne2 : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hne
      have : 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) := by field_simp [hne2]
      rw [hA0, mul_zero, zero_add, this] at h1; linarith
    rw [hA0, hC0]; norm_num
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := hq (-C / A)
    have : (-C / A) ^ 2 * A + 2 * (-C / A) * C = -C ^ 2 / A := by field_simp [hAp.ne']; ring
    rw [this] at h1
    have := mul_nonneg h1 hAp.le
    rw [add_mul, div_mul_cancel₀ _ hAp.ne'] at this
    linarith

private lemma integral_inv_sq_Ioc {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    ∫ r in Set.Ioc s R, (1 : ℝ) / r ^ 2 = 1 / s - 1 / R := by
  rw [← intervalIntegral.integral_of_le hsR]
  have hd : ∀ r ∈ Set.uIcc s R, HasDerivAt (fun t : ℝ => -(1 / t)) (1 / r ^ 2) r := fun r hr => by
    rw [Set.uIcc_of_le hsR] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le hs hr.1).ne'
    have h1 : HasDerivAt (fun t : ℝ => (-1 : ℝ) / t) (1 / r ^ 2) r :=
      ((hasDerivAt_const r (-1 : ℝ)).div (hasDerivAt_id r) hr0).congr_deriv (by simp only [id]; ring)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by ring)
  have hc : IntervalIntegrable (fun r : ℝ => (1 : ℝ) / r ^ 2) volume s R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hsR]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun r hr => pow_ne_zero 2 (lt_of_lt_of_le hs hr.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]; ring

private lemma integral_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => (1 : ℝ) / r ^ 2) (Set.Ioi a) ∧
    ∫ r in Set.Ioi a, (1 : ℝ) / r ^ 2 = 1 / a := by
  have hi : IntegrableOn (fun r : ℝ => (1 : ℝ) / r ^ 2) (Set.Ioi a) := by
    have := integrableOn_Ioi_rpow_of_lt (a := -2) (c := a) (by norm_num) ha
    refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : 0 < r := ha.trans hr
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast, one_div]
  refine ⟨hi, ?_⟩
  have hd : ∀ r ∈ Set.Ioi a, HasDerivAt (fun t : ℝ => -(1 / t)) (1 / r ^ 2) r := fun r hr => by
    have hr0 : r ≠ 0 := (ha.trans hr).ne'
    have h1 : HasDerivAt (fun t : ℝ => (-1 : ℝ) / t) (1 / r ^ 2) r :=
      ((hasDerivAt_const r (-1 : ℝ)).div (hasDerivAt_id r) hr0).congr_deriv (by simp only [id]; ring)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by ring)
  have ht : Tendsto (fun t : ℝ => -(1 / t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0)).neg
  have hc : ContinuousWithinAt (fun t : ℝ => -(1 / t)) (Set.Ici a) a :=
    ((continuousAt_const.div continuousAt_id ha.ne').neg).continuousWithinAt
  have hv := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi ht
  linarith

set_option maxHeartbeats 600000 in
private lemma radial_ibp_bound
    {φr : ℝ → ℝ} {G : ℝ → ℂ} {R C_rad : ℝ}
    (hR : 0 < R)
    (hφ_c : Continuous φr) (hG_c : Continuous G)
    (hφ_dec : ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ r ≥ 0, |φr r| ≤ C * Real.exp (-a * r))
    (hG_dec : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ≥ 0, ‖G r‖ ≤ M)
    (hG_int : IntegrableOn (fun s => 4 * π * s * ‖G s‖ ^ 2) (Set.Ioi 0))
    (hφ_s3 : IntegrableOn (fun s => 4 * π * s ^ 3 * φr s ^ 2) (Set.Ioi 0))
    (horth : ∫ s in Set.Ioi (0 : ℝ), ((4 * π * s ^ 2 * φr s : ℝ) : ℂ) * G s = 0)
    (hIL : ∫ s in Set.Ioc (0 : ℝ) R, 4 * π * s ^ 3 * φr s ^ 2 * (1 / s - 1 / R) ≤ C_rad)
    (hIR : ∫ s in Set.Ioi R, 4 * π * s ^ 3 * φr s ^ 2 * (1 / R - 1 / s) ≤ C_rad) :
    (∫ r in Set.Ioi (0 : ℝ), ∫ s in Set.Ioi (0 : ℝ),
        star (((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * G r) *
        (((4 * π * s ^ 2 * φr s : ℝ) : ℂ) * G s) / ((max r s : ℝ) : ℂ)).re ≤
      C_rad * ∫ s in Set.Ioi (0 : ℝ), 4 * π * s * ‖G s‖ ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨Cφ, aφ, hCφ, haφ, hφ_ub⟩ := hφ_dec
  obtain ⟨MG, hMG, hG_ub⟩ := hG_dec
  let H : ℝ → ℂ := fun s => ((4 * π * s ^ 2 * φr s : ℝ) : ℂ) * G s
  have hH_c : Continuous H := (Complex.continuous_ofReal.comp (by fun_prop)).mul hG_c
  have hH_norm : ∀ s ≥ 0, ‖H s‖ = (Real.sqrt (4 * π * s ^ 3) * |φr s|) * (Real.sqrt (4 * π * s) * ‖G s‖) := by
    intro s hs
    have h4 : 0 ≤ 4 * π * s ^ 2 := by positivity
    have hsq : Real.sqrt (4 * π * s ^ 3) * Real.sqrt (4 * π * s) = 4 * π * s ^ 2 := by
      rw [← Real.sqrt_mul (by positivity),
        show 4 * π * s ^ 3 * (4 * π * s) = (4 * π * s ^ 2) ^ 2 by ring, Real.sqrt_sq h4]
    have h1 : ‖H s‖ = 4 * π * s ^ 2 * |φr s| * ‖G s‖ := by
      simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4), abs_of_pos hpi, abs_of_nonneg (sq_nonneg s)]
    rw [h1, ← hsq]; ring
  have hH_bound : ∀ s ≥ 0, ‖H s‖ ≤ (4 * π * Cφ * MG) * (s ^ 2 * Real.exp (-aφ * s)) := by
    intro s hs
    have h4 : 0 ≤ 4 * π * s ^ 2 := by positivity
    have h1 : ‖H s‖ = 4 * π * s ^ 2 * |φr s| * ‖G s‖ := by
      simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4), abs_of_pos hpi, abs_of_nonneg (sq_nonneg s)]
    rw [h1]
    calc 4 * π * s ^ 2 * |φr s| * ‖G s‖ ≤ 4 * π * s ^ 2 * (Cφ * Real.exp (-aφ * s)) * MG := by
          gcongr; exact hφ_ub s hs; exact hG_ub s hs
      _ = _ := by ring
  have hexp_int : ∀ k : ℕ, IntegrableOn (fun s : ℝ => s ^ k * Real.exp (-aφ * s)) (Set.Ioi 0) := by
    intro k
    have hv := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := aφ) (by positivity) haφ
    have hpos : (0 : ℝ) < (1 / aφ) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) :=
      mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr haφ) _) (Real.Gamma_pos_of_pos (by positivity))
    have hi : IntegrableOn (fun s : ℝ => s ^ ((k : ℝ) + 1 - 1) * Real.exp (-(aφ * s))) (Set.Ioi 0) := by
      by_contra hc; have h0 := integral_undef hc; rw [hv] at h0; linarith only [hpos, h0]
    refine hi.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  have hH_int : IntegrableOn H (Set.Ioi 0) := by
    refine ((hexp_int 2).const_mul (4 * π * Cφ * MG)).mono' hH_c.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hH_bound s hs.le
  have hH_div_int : IntegrableOn (fun s => ‖H s‖ / s) (Set.Ioi 0) := by
    refine ((hexp_int 1).const_mul (4 * π * Cφ * MG)).mono'
      (hH_c.norm.measurable.div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hs0]
    calc ‖H s‖ ≤ (4 * π * Cφ * MG) * (s ^ 2 * Real.exp (-aφ * s)) := hH_bound s hs0.le
      _ = (4 * π * Cφ * MG) * (s ^ 1 * Real.exp (-aφ * s)) * s := by ring
  let Q : ℝ → ℂ := fun r => ∫ s in Set.Ioc (0 : ℝ) r, H s
  have hQ_eq_tail : ∀ r ≥ 0, Q r = -(∫ s in Set.Ioi r, H s) := by
    intro r hr
    have hu := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := r)) measurableSet_Ioi
      (hH_int.mono_set Set.Ioc_subset_Ioi_self) (hH_int.mono_set (Set.Ioi_subset_Ioi hr))
    rw [Set.Ioc_union_Ioi_eq_Ioi hr, horth] at hu
    exact eq_neg_of_add_eq_zero_left hu.symm
  have hQ_deriv : ∀ r > 0, HasDerivAt Q (H r) r := by
    intro r hr
    have hev : Q =ᶠ[𝓝 r] fun t => ∫ s in (0 : ℝ)..t, H s := by
      filter_upwards [lt_mem_nhds hr] with t ht; simp only [Q, intervalIntegral.integral_of_le ht.le]
    exact (intervalIntegral.integral_hasDerivAt_right (hH_c.intervalIntegrable 0 r)
      (hH_c.stronglyMeasurableAtFilter volume (𝓝 r)) hH_c.continuousAt).congr_of_eventuallyEq hev
  have hQ_cont : ContinuousOn Q (Set.Ioi 0) := fun r hr => (hQ_deriv r hr).continuousAt.continuousWithinAt
  have hQ_cs : ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Set.Ioi 0 →
      ‖∫ s in S, H s‖ ^ 2 ≤ (∫ s in S, 4 * π * s ^ 3 * φr s ^ 2) * (∫ s in S, 4 * π * s * ‖G s‖ ^ 2) := by
    intro S hSm hSsub
    have hn : ‖∫ s in S, H s‖ ≤ ∫ s in S, (Real.sqrt (4 * π * s ^ 3) * |φr s|) * (Real.sqrt (4 * π * s) * ‖G s‖) := by
      calc ‖∫ s in S, H s‖ ≤ ∫ s in S, ‖H s‖ := norm_integral_le_integral_norm _
        _ = _ := setIntegral_congr_fun hSm fun s hs => hH_norm s (le_of_lt (hSsub hs))
    have ha : IntegrableOn (fun s => (Real.sqrt (4 * π * s ^ 3) * |φr s|) ^ 2) S :=
      (hφ_s3.mono_set hSsub).congr_fun (fun s hs => by
        have hs0 : 0 ≤ s := le_of_lt (hSsub hs); rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]) hSm
    have hb : IntegrableOn (fun s => (Real.sqrt (4 * π * s) * ‖G s‖) ^ 2) S :=
      (hG_int.mono_set hSsub).congr_fun (fun s hs => by
        have hs0 : 0 ≤ s := le_of_lt (hSsub hs); rw [mul_pow, Real.sq_sqrt (by positivity)]) hSm
    have hab : IntegrableOn (fun s => (Real.sqrt (4 * π * s ^ 3) * |φr s|) * (Real.sqrt (4 * π * s) * ‖G s‖)) S :=
      ((hH_int.mono_set hSsub).norm).congr (by filter_upwards [ae_restrict_mem hSm] with s hs; exact hH_norm s (le_of_lt (hSsub hs)))
    have hcs := integral_sq_le_cs hSm ha hb hab
    have ha_eq : ∫ s in S, (Real.sqrt (4 * π * s ^ 3) * |φr s|) ^ 2 = ∫ s in S, 4 * π * s ^ 3 * φr s ^ 2 :=
      setIntegral_congr_fun hSm fun s hs => by
        have hs0 : 0 ≤ s := le_of_lt (hSsub hs); rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    have hb_eq : ∫ s in S, (Real.sqrt (4 * π * s) * ‖G s‖) ^ 2 = ∫ s in S, 4 * π * s * ‖G s‖ ^ 2 :=
      setIntegral_congr_fun hSm fun s hs => by
        have hs0 : 0 ≤ s := le_of_lt (hSsub hs); rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [ha_eq, hb_eq] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs
  let fL : ℝ → ℝ := fun r => (∫ s in Set.Ioc (0 : ℝ) r, 4 * π * s ^ 3 * φr s ^ 2) / r ^ 2
  have hFL_int : IntegrableOn fL (Set.Ioc 0 R) ∧
      ∫ r in Set.Ioc (0 : ℝ) R, fL r = ∫ s in Set.Ioc (0 : ℝ) R, 4 * π * s ^ 3 * φr s ^ 2 * (1 / s - 1 / R) := by
    let μL := volume.restrict (Set.Ioc (0 : ℝ) R)
    let K : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2)
    have hK_meas : AEStronglyMeasurable K (μL.prod μL) := by
      have hm1 : Measurable (fun p : ℝ × ℝ => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2) := by fun_prop
      exact (hm1.indicator (measurableSet_le measurable_snd measurable_fst)).aestronglyMeasurable
    obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ_c.continuousOn (s := Set.Icc 0 R))
    have hMφ0 : 0 ≤ max Mφ 0 := le_max_right _ _
    have hK_int : Integrable K (μL.prod μL) := by
      refine (integrable_const (4 * π * R * (max Mφ 0) ^ 2)).mono' hK_meas ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂(μL.prod μL), p.1 ∈ Set.Ioc (0 : ℝ) R ∧ p.2 ∈ Set.Ioc (0 : ℝ) R := by
        rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae] with p ⟨hp1, hp2⟩
      by_cases hle : p.2 ≤ p.1
      · simp only [K, Set.indicator_of_mem, Set.mem_setOf_eq, hle]
        have hr0 : 0 < p.1 := hp1.1; have hs0 : 0 < p.2 := hp2.1
        have hnn : 0 ≤ 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2 :=
          div_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hs0.le 3)) (sq_nonneg _)) (sq_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        have hsr : p.2 ^ 3 / p.1 ^ 2 ≤ R := by
          rw [div_le_iff₀ (sq_pos_of_pos hr0)]
          calc p.2 ^ 3 = p.2 * p.2 ^ 2 := by ring
            _ ≤ R * p.1 ^ 2 := mul_le_mul hp2.2 (pow_le_pow_left₀ hs0.le hle 2) (sq_nonneg _) hR.le
        have hφb : φr p.2 ^ 2 ≤ (max Mφ 0) ^ 2 := by
          have h1 : |φr p.2| ≤ max Mφ 0 := (hMφ p.2 ⟨hs0.le, hp2.2⟩).trans (le_max_left _ _)
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2 = 4 * π * (p.2 ^ 3 / p.1 ^ 2) * φr p.2 ^ 2 := by ring
          _ ≤ 4 * π * R * (max Mφ 0) ^ 2 := by gcongr
      · simp only [K, Set.indicator_of_notMem, Set.mem_setOf_eq, hle, not_false_eq_true, norm_zero]
        exact mul_nonneg (by positivity) (sq_nonneg _)
    have hleft2 : ∀ r ∈ Set.Ioc (0 : ℝ) R, (∫ s, K (r, s) ∂μL) = fL r := by
      intro r hr; simp only [μL, K, fL]
      have h1 : Set.Ioc (0 : ℝ) R ∩ Set.Iic r = Set.Ioc 0 r := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hr.2⟩, h2⟩⟩
      have heq : (∫ s in Set.Ioc (0 : ℝ) R, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
          (fun p => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2) (r, s)) =
          ∫ s in Set.Ioc (0 : ℝ) r, 4 * π * s ^ 3 * φr s ^ 2 / r ^ 2 := by
        have hind : (fun s => Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
            (fun p => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2) (r, s)) =
            Set.indicator (Set.Iic r) (fun s => 4 * π * s ^ 3 * φr s ^ 2 / r ^ 2) := by
          ext s; by_cases hs : s ≤ r <;> simp [hs]
        rw [hind, setIntegral_indicator measurableSet_Iic, h1]
      rw [heq, integral_div]
    have hright : ∀ s ∈ Set.Ioc (0 : ℝ) R, (∫ r, K (r, s) ∂μL) = 4 * π * s ^ 3 * φr s ^ 2 * (1 / s - 1 / R) := by
      intro s hs; simp only [μL, K]
      have h1 : Set.Ioc (0 : ℝ) R ∩ Set.Ici s = Set.Icc s R := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le hs.1 h1, h2⟩, h1⟩⟩
      have heq : (∫ r in Set.Ioc (0 : ℝ) R, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
          (fun p => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2) (r, s)) =
          ∫ r in Set.Ioc s R, 4 * π * s ^ 3 * φr s ^ 2 * (1 / r ^ 2) := by
        have hind : (fun r => Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
            (fun p => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2) (r, s)) =
            Set.indicator (Set.Ici s) (fun r => 4 * π * s ^ 3 * φr s ^ 2 * (1 / r ^ 2)) := by
          ext r; by_cases hr : s ≤ r
          · simp [hr]; ring
          · simp [hr]
        rw [hind, setIntegral_indicator measurableSet_Ici, h1, integral_Icc_eq_integral_Ioc]
      rw [heq, integral_const_mul, integral_inv_sq_Ioc hs.1 hs.2]
    refine ⟨hK_int.integral_prod_left.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact hleft2 r hr), ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioc hleft2, integral_integral_swap (f := fun r s => K (r, s)) hK_int]
    exact setIntegral_congr_fun measurableSet_Ioc hright
  let fR : ℝ → ℝ := fun r => (∫ s in Set.Ioi r, 4 * π * s ^ 3 * φr s ^ 2) / r ^ 2
  have hFR_int : IntegrableOn fR (Set.Ioi R) ∧
      ∫ r in Set.Ioi R, fR r = ∫ s in Set.Ioi R, 4 * π * s ^ 3 * φr s ^ 2 * (1 / R - 1 / s) := by
    let μR := volume.restrict (Set.Ioi R)
    let K : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2)
    have hK_meas : AEStronglyMeasurable K (μR.prod μR) := by
      have hm1 : Measurable (fun p : ℝ × ℝ => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2) := by fun_prop
      exact (hm1.indicator (measurableSet_lt measurable_fst measurable_snd)).aestronglyMeasurable
    have hK_int : Integrable K (μR.prod μR) := by
      have hprod := (integral_inv_sq_Ioi hR).1.mul_prod (hφ_s3.mono_set (Set.Ioi_subset_Ioi hR.le))
      refine hprod.mono' hK_meas ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂(μR.prod μR), p.1 ∈ Set.Ioi R ∧ p.2 ∈ Set.Ioi R := by
        rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
      filter_upwards [hae] with p ⟨hp1, hp2⟩
      have hr0 : 0 < p.1 := hR.trans hp1; have hs0 : 0 < p.2 := hR.trans hp2
      by_cases hlt : p.1 < p.2
      · simp only [K, Set.indicator_of_mem, Set.mem_setOf_eq, hlt]
        have hnn : 0 ≤ 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2 :=
          div_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hs0.le 3)) (sq_nonneg _)) (sq_nonneg _)
        rw [Real.norm_of_nonneg hnn]; exact le_of_eq (by ring)
      · simp only [K, Set.indicator_of_notMem, Set.mem_setOf_eq, hlt, not_false_eq_true, norm_zero]
        exact mul_nonneg (div_nonneg zero_le_one (sq_nonneg _))
          (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hs0.le 3)) (sq_nonneg _))
    have hleft : ∀ r ∈ Set.Ioi R, (∫ s, K (r, s) ∂μR) = fR r := by
      intro r hr; simp only [μR, K, fR]
      have h1 : Set.Ioi R ∩ Set.Ioi r = Set.Ioi r := Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hr.le)
      have heq : (∫ s in Set.Ioi R, Set.indicator {p : ℝ × ℝ | p.1 < p.2}
          (fun p => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2) (r, s)) =
          ∫ s in Set.Ioi r, 4 * π * s ^ 3 * φr s ^ 2 / r ^ 2 := by
        have hind : (fun s => Set.indicator {p : ℝ × ℝ | p.1 < p.2}
            (fun p => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2) (r, s)) =
            Set.indicator (Set.Ioi r) (fun s => 4 * π * s ^ 3 * φr s ^ 2 / r ^ 2) := by
          ext s; by_cases hs : r < s <;> simp [hs]
        rw [hind, setIntegral_indicator measurableSet_Ioi, h1]
      rw [heq, integral_div]
    have hright : ∀ s ∈ Set.Ioi R, (∫ r, K (r, s) ∂μR) = 4 * π * s ^ 3 * φr s ^ 2 * (1 / R - 1 / s) := by
      intro s hs; simp only [μR, K]
      have h1 : Set.Ioi R ∩ Set.Iio s = Set.Ioo R s := rfl
      have heq : (∫ r in Set.Ioi R, Set.indicator {p : ℝ × ℝ | p.1 < p.2}
          (fun p => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2) (r, s)) =
          ∫ r in Set.Ioc R s, 4 * π * s ^ 3 * φr s ^ 2 * (1 / r ^ 2) := by
        have hind : (fun r => Set.indicator {p : ℝ × ℝ | p.1 < p.2}
            (fun p => 4 * π * p.2 ^ 3 * φr p.2 ^ 2 / p.1 ^ 2) (r, s)) =
            Set.indicator (Set.Iio s) (fun r => 4 * π * s ^ 3 * φr s ^ 2 * (1 / r ^ 2)) := by
          ext r; by_cases hr : r < s
          · simp [hr]; ring
          · simp [hr]
        rw [hind, setIntegral_indicator measurableSet_Iio, h1, integral_Ioc_eq_integral_Ioo]
      rw [heq, integral_const_mul, integral_inv_sq_Ioc hR (le_of_lt hs)]
    refine ⟨hK_int.integral_prod_left.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact hleft r hr), ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hleft, integral_integral_swap (f := fun r s => K (r, s)) hK_int]
    exact setIntegral_congr_fun measurableSet_Ioi hright
  have hQ_sq_int_L : IntegrableOn (fun r => ‖Q r‖ ^ 2 / r ^ 2) (Set.Ioc 0 R) ∧
      ∫ r in Set.Ioc (0 : ℝ) R, ‖Q r‖ ^ 2 / r ^ 2 ≤
        C_rad * ∫ s in Set.Ioc (0 : ℝ) R, 4 * π * s * ‖G s‖ ^ 2 := by
    set ML := ∫ s in Set.Ioc (0 : ℝ) R, 4 * π * s * ‖G s‖ ^ 2
    have hML : 0 ≤ ML := setIntegral_nonneg measurableSet_Ioc fun s hs => by positivity [hs.1.le]
    have hmeas : AEStronglyMeasurable (fun r => ‖Q r‖ ^ 2 / r ^ 2) (volume.restrict (Set.Ioc 0 R)) :=
      ((hQ_cont.mono Set.Ioc_subset_Ioi_self).norm.pow 2 |>.div (continuousOn_id.pow 2)
        fun r hr => pow_ne_zero 2 hr.1.ne').aestronglyMeasurable measurableSet_Ioc
    have hdom : ∀ r ∈ Set.Ioc (0 : ℝ) R, ‖Q r‖ ^ 2 / r ^ 2 ≤ fL r * ML := by
      intro r hr; have hr0 : 0 < r := hr.1
      have hcs := hQ_cs measurableSet_Ioc Set.Ioc_subset_Ioi_self (S := Set.Ioc 0 r)
      have hmono : ∫ s in Set.Ioc (0 : ℝ) r, 4 * π * s * ‖G s‖ ^ 2 ≤ ML :=
        setIntegral_mono_set (hG_int.mono_set Set.Ioc_subset_Ioi_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by positivity [hs.1.le])
          (Eventually.of_forall (Set.Ioc_subset_Ioc_right hr.2))
      have hnum : ‖Q r‖ ^ 2 ≤ (∫ s in Set.Ioc (0 : ℝ) r, 4 * π * s ^ 3 * φr s ^ 2) * ML :=
        hcs.trans (mul_le_mul_of_nonneg_left hmono
          (setIntegral_nonneg measurableSet_Ioc fun s hs => by positivity [hs.1.le]))
      rw [div_le_iff₀ (sq_pos_of_pos hr0)]
      simpa only [fL, div_mul_eq_mul_div, div_mul_cancel₀ _ (sq_pos_of_pos hr0).ne'] using hnum
    have hi : IntegrableOn (fun r => ‖Q r‖ ^ 2 / r ^ 2) (Set.Ioc 0 R) := by
      refine (hFL_int.1.mul_const ML).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (by positivity)]; exact hdom r hr
    refine ⟨hi, ?_⟩
    calc ∫ r in Set.Ioc (0 : ℝ) R, ‖Q r‖ ^ 2 / r ^ 2
        ≤ ∫ r in Set.Ioc (0 : ℝ) R, fL r * ML := setIntegral_mono_on hi (hFL_int.1.mul_const ML) measurableSet_Ioc hdom
      _ = (∫ r in Set.Ioc (0 : ℝ) R, fL r) * ML := integral_mul_const _ _
      _ ≤ C_rad * ML := by rw [hFL_int.2]; exact mul_le_mul_of_nonneg_right hIL hML
  have hQ_sq_int_R : IntegrableOn (fun r => ‖Q r‖ ^ 2 / r ^ 2) (Set.Ioi R) ∧
      ∫ r in Set.Ioi R, ‖Q r‖ ^ 2 / r ^ 2 ≤
        C_rad * ∫ s in Set.Ioi R, 4 * π * s * ‖G s‖ ^ 2 := by
    set MR := ∫ s in Set.Ioi R, 4 * π * s * ‖G s‖ ^ 2
    have hMR : 0 ≤ MR := setIntegral_nonneg measurableSet_Ioi fun s hs => by positivity [(hR.trans hs).le]
    have hmeas : AEStronglyMeasurable (fun r => ‖Q r‖ ^ 2 / r ^ 2) (volume.restrict (Set.Ioi R)) :=
      ((hQ_cont.mono (Set.Ioi_subset_Ioi hR.le)).norm.pow 2 |>.div (continuousOn_id.pow 2)
        fun r hr => pow_ne_zero 2 (hR.trans hr).ne').aestronglyMeasurable measurableSet_Ioi
    have hdom : ∀ r ∈ Set.Ioi R, ‖Q r‖ ^ 2 / r ^ 2 ≤ fR r * MR := by
      intro r hr; have hr0 : 0 < r := hR.trans hr
      have hcs := hQ_cs measurableSet_Ioi (Set.Ioi_subset_Ioi hr0.le) (S := Set.Ioi r)
      rw [show ‖Q r‖ = ‖∫ s in Set.Ioi r, H s‖ by rw [hQ_eq_tail r hr0.le, norm_neg]]
      have hmono : ∫ s in Set.Ioi r, 4 * π * s * ‖G s‖ ^ 2 ≤ MR :=
        setIntegral_mono_set (hG_int.mono_set (Set.Ioi_subset_Ioi hR.le))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by positivity [(hR.trans hs).le])
          (Eventually.of_forall (Set.Ioi_subset_Ioi hr.le))
      have hnum : ‖∫ s in Set.Ioi r, H s‖ ^ 2 ≤ (∫ s in Set.Ioi r, 4 * π * s ^ 3 * φr s ^ 2) * MR :=
        hcs.trans (mul_le_mul_of_nonneg_left hmono
          (setIntegral_nonneg measurableSet_Ioi fun s hs => by positivity [(hr0.trans hs).le]))
      rw [div_le_iff₀ (sq_pos_of_pos hr0)]
      simpa only [fR, div_mul_eq_mul_div, div_mul_cancel₀ _ (sq_pos_of_pos hr0).ne'] using hnum
    have hi : IntegrableOn (fun r => ‖Q r‖ ^ 2 / r ^ 2) (Set.Ioi R) := by
      refine (hFR_int.1.mul_const MR).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_of_nonneg (by positivity)]; exact hdom r hr
    refine ⟨hi, ?_⟩
    calc ∫ r in Set.Ioi R, ‖Q r‖ ^ 2 / r ^ 2
        ≤ ∫ r in Set.Ioi R, fR r * MR := setIntegral_mono_on hi (hFR_int.1.mul_const MR) measurableSet_Ioi hdom
      _ = (∫ r in Set.Ioi R, fR r) * MR := integral_mul_const _ _
      _ ≤ C_rad * MR := by rw [hFR_int.2]; exact mul_le_mul_of_nonneg_right hIR hMR
  have hQ_sq_int : IntegrableOn (fun r => ‖Q r‖ ^ 2 / r ^ 2) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le]; exact hQ_sq_int_L.1.union hQ_sq_int_R.1
  have hQ_sq_bound : ∫ r in Set.Ioi (0 : ℝ), ‖Q r‖ ^ 2 / r ^ 2 ≤
      C_rad * ∫ s in Set.Ioi (0 : ℝ), 4 * π * s * ‖G s‖ ^ 2 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hQ_sq_int_L.1 hQ_sq_int_R.1,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hG_int.mono_set Set.Ioc_subset_Ioi_self) (hG_int.mono_set (Set.Ioi_subset_Ioi hR.le))]
    linarith [hQ_sq_int_L.2, hQ_sq_int_R.2]
  let μ0 := volume.restrict (Set.Ioi (0 : ℝ))
  have hD_int : Integrable (fun p : ℝ × ℝ => star (H p.1) * H p.2 / ((max p.1 p.2 : ℝ) : ℂ)) (μ0.prod μ0) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => star (H p.1) * H p.2 / ((max p.1 p.2 : ℝ) : ℂ)) (μ0.prod μ0) :=
      ((hH_c.comp continuous_fst).star.mul (hH_c.comp continuous_snd) |>.measurable.div
        (Complex.continuous_ofReal.comp (continuous_fst.max continuous_snd)).measurable).aestronglyMeasurable
    refine (hH_div_int.mul_prod hH_int.norm).mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ0.prod μ0), p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2 ∈ Set.Ioi (0 : ℝ) := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hae] with p ⟨hp1, hp2⟩
    have hr0 : 0 < p.1 := hp1; have hmax : p.1 ≤ max p.1 p.2 := le_max_left _ _
    rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hr0 hmax)]
    calc ‖H p.1‖ * ‖H p.2‖ / max p.1 p.2 ≤ ‖H p.1‖ * ‖H p.2‖ / p.1 := div_le_div_of_nonneg_left (by positivity) hr0 hmax
      _ = ‖H p.1‖ / p.1 * ‖H p.2‖ := by ring
  have hD_eq : (∫ r in Set.Ioi (0 : ℝ), ∫ s in Set.Ioi (0 : ℝ),
      star (H r) * H s / ((max r s : ℝ) : ℂ)).re =
      ∫ r in Set.Ioi (0 : ℝ), 2 * (star (Q r) * H r).re / r := by
    let F1 : ℝ × ℝ → ℂ := Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => star (H p.1) * H p.2 / ((max p.1 p.2 : ℝ) : ℂ))
    let F2 : ℝ × ℝ → ℂ := Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p => star (H p.1) * H p.2 / ((max p.1 p.2 : ℝ) : ℂ))
    have hF1 : Integrable F1 (μ0.prod μ0) := hD_int.indicator (measurableSet_le measurable_snd measurable_fst)
    have hF2 : Integrable F2 (μ0.prod μ0) := hD_int.indicator (measurableSet_lt measurable_fst measurable_snd)
    have hsplit : ∀ p : ℝ × ℝ, star (H p.1) * H p.2 / ((max p.1 p.2 : ℝ) : ℂ) = F1 p + F2 p := fun p => by
      by_cases hle : p.2 ≤ p.1
      · have hnot : ¬ p.1 < p.2 := not_lt.mpr hle; simp [F1, F2, hle, hnot]
      · have hlt : p.1 < p.2 := not_le.mp hle; simp [F1, F2, hle, hlt]
    have hI_sum : (∫ r, ∫ s, star (H r) * H s / ((max r s : ℝ) : ℂ) ∂μ0 ∂μ0) =
        (∫ p, F1 p ∂(μ0.prod μ0)) + (∫ p, F2 p ∂(μ0.prod μ0)) := by
      rw [← integral_prod _ hD_int, ← integral_add hF1 hF2]
      exact integral_congr_ae (Eventually.of_forall hsplit)
    have hI1 : (∫ p, F1 p ∂(μ0.prod μ0)) = ∫ r in Set.Ioi (0 : ℝ), star (H r) * Q r / (r : ℂ) := by
      rw [integral_prod _ hF1]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have heq : (∫ s in Set.Ioi (0 : ℝ), F1 (r, s)) = ∫ s in Set.Ioc (0 : ℝ) r, star (H r) * H s / (r : ℂ) := by
        have hind : (fun s => F1 (r, s)) = Set.indicator (Set.Iic r) (fun s => star (H r) * H s / (r : ℂ)) := by
          ext s; by_cases hs : s ≤ r
          · simp [F1, hs, max_eq_left hs]
          · simp [F1, hs]
        have h1 : Set.Ioi (0 : ℝ) ∩ Set.Iic r = Set.Ioc 0 r := rfl
        rw [hind, setIntegral_indicator measurableSet_Iic, h1]
      rw [heq]
      have : (fun s => star (H r) * H s / (r : ℂ)) = fun s => (star (H r) / (r : ℂ)) * H s := by ext s; ring
      rw [this, integral_const_mul]; simp only [Q]; ring
    have hI2 : (∫ p, F2 p ∂(μ0.prod μ0)) = star (∫ r in Set.Ioi (0 : ℝ), star (H r) * Q r / (r : ℂ)) := by
      rw [integral_prod_symm _ hF2]
      have hswap : (∫ s in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi (0 : ℝ), F2 (r, s)) =
          ∫ s in Set.Ioi (0 : ℝ), star (star (H s) * Q s / (s : ℂ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have heq : (∫ r in Set.Ioi (0 : ℝ), F2 (r, s)) = ∫ r in Set.Ioo (0 : ℝ) s, star (H r) * H s / (s : ℂ) := by
          have hind : (fun r => F2 (r, s)) = Set.indicator (Set.Iio s) (fun r => star (H r) * H s / (s : ℂ)) := by
            ext r; by_cases hr : r < s
            · simp [F2, hr, max_eq_right hr.le]
            · simp [F2, hr]
          have h1 : Set.Ioi (0 : ℝ) ∩ Set.Iio s = Set.Ioo 0 s := rfl
          rw [hind, setIntegral_indicator measurableSet_Iio, h1]
        rw [heq, ← integral_Ioc_eq_integral_Ioo]
        have : (fun r => star (H r) * H s / (s : ℂ)) = fun r => (H s / (s : ℂ)) * star (H r) := by ext r; ring
        rw [this, integral_const_mul]
        change (H s / (s : ℂ)) * (∫ r in Set.Ioc (0 : ℝ) s, starRingEnd ℂ (H r)) = _
        rw [integral_conj]
        simp only [Q, star_div₀, star_mul, star_star, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]; ring
      rw [hswap]; change (∫ s in Set.Ioi (0 : ℝ), starRingEnd ℂ _) = starRingEnd ℂ _; rw [integral_conj]
    have hQH_int : IntegrableOn (fun r => star (H r) * Q r / (r : ℂ)) (Set.Ioi 0) := by
      have hQb : ∀ r > 0, ‖Q r‖ ≤ ∫ s in Set.Ioi (0 : ℝ), ‖H s‖ := fun r _ =>
        (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hH_int.norm
          (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall Set.Ioc_subset_Ioi_self))
      have hmeas : AEStronglyMeasurable (fun r => star (H r) * Q r / (r : ℂ)) (volume.restrict (Set.Ioi 0)) :=
        (((hH_c.continuousOn.star.mul hQ_cont).div (Complex.continuous_ofReal.continuousOn)
          fun r hr => by exact_mod_cast hr.ne')).aestronglyMeasurable measurableSet_Ioi
      refine (hH_div_int.mul_const (∫ s in Set.Ioi (0 : ℝ), ‖H s‖)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (hQb r hr0) (by positivity)
    change (∫ r, ∫ s, star (H r) * H s / ((max r s : ℝ) : ℂ) ∂μ0 ∂μ0).re = _
    rw [hI_sum, hI1, hI2, Complex.add_re, show (star (∫ r in Set.Ioi (0 : ℝ), star (H r) * Q r / (r : ℂ))).re =
        (∫ r in Set.Ioi (0 : ℝ), star (H r) * Q r / (r : ℂ)).re from Complex.conj_re _]
    rw [← two_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hQH_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Complex.reCLM_apply]
    rw [Complex.div_ofReal_re, show (star (H r) * Q r).re = (star (Q r) * H r).re by
      have : star (H r) * Q r = star (star (Q r) * H r) := by simp [star_mul, mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]]
    ring
  rw [hD_eq]
  have hterm_int : IntegrableOn (fun r => 2 * (star (Q r) * H r).re / r) (Set.Ioi 0) := by
    have hQb : ∀ r > 0, ‖Q r‖ ≤ ∫ s in Set.Ioi (0 : ℝ), ‖H s‖ := fun r _ =>
      (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hH_int.norm
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall Set.Ioc_subset_Ioi_self))
    have hmeas : AEStronglyMeasurable (fun r => 2 * (star (Q r) * H r).re / r) (volume.restrict (Set.Ioi 0)) :=
      ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hQ_cont.star.mul hH_c.continuousOn))).div
        continuousOn_id fun r hr => hr.ne').aestronglyMeasurable measurableSet_Ioi
    refine ((hH_div_int.mul_const (∫ s in Set.Ioi (0 : ℝ), ‖H s‖)).const_mul 2).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr0, abs_mul, abs_of_pos two_pos]
    have hre : |(star (Q r) * H r).re| ≤ ‖Q r‖ * ‖H r‖ := by
      calc |(star (Q r) * H r).re| ≤ ‖star (Q r) * H r‖ := Complex.abs_re_le_norm _
        _ = ‖Q r‖ * ‖H r‖ := by rw [norm_mul, norm_star]
    have : |(star (Q r) * H r).re| ≤ (∫ s in Set.Ioi (0 : ℝ), ‖H s‖) * ‖H r‖ :=
      hre.trans (mul_le_mul_of_nonneg_right (hQb r hr0) (norm_nonneg _))
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this two_pos.le) hr0.le
    linarith [show 2 * ((∫ s in Set.Ioi (0 : ℝ), ‖H s‖) * ‖H r‖) / r =
        2 * (‖H r‖ / r * ∫ s in Set.Ioi (0 : ℝ), ‖H s‖) by ring]
  have hFTC : ∀ n : ℕ, ∫ r in Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2), 2 * (star (Q r) * H r).re / r ≤
      (∫ r in Set.Ioi (0 : ℝ), ‖Q r‖ ^ 2 / r ^ 2) + ‖Q ((n : ℝ) + 2)‖ ^ 2 / ((n : ℝ) + 2) := by
    intro n; set ε : ℝ := 1 / ((n : ℝ) + 2); set M : ℝ := (n : ℝ) + 2
    have hε : 0 < ε := by positivity
    have hεM : ε ≤ M := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have h2 : ε ≤ 1 := div_le_one_of_le₀ h1 (by positivity); linarith
    have hd : ∀ r ∈ Set.uIcc ε M, HasDerivAt (fun t => -(‖Q t‖ ^ 2 / t))
        (‖Q r‖ ^ 2 / r ^ 2 - 2 * (star (Q r) * H r).re / r) r := fun r hr => by
      rw [Set.uIcc_of_le hεM] at hr; have hr0 : 0 < r := lt_of_lt_of_le hε hr.1
      have h1 := (hasDerivAt_norm_sq (hQ_deriv r hr0)).div (hasDerivAt_id r) hr0.ne'
      exact h1.neg.congr_deriv (by simp only [id]; field_simp [hr0.ne']; ring)
    have hci : IntervalIntegrable (fun r => ‖Q r‖ ^ 2 / r ^ 2 - 2 * (star (Q r) * H r).re / r) volume ε M := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hεM]
      have hsub : Set.Icc ε M ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le hε hr.1
      exact (((hQ_cont.mono hsub).norm.pow 2).div (continuousOn_id.pow 2) fun r hr => pow_ne_zero 2 (hsub hr).ne').sub
        ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ((hQ_cont.mono hsub).star.mul hH_c.continuousOn))).div
          continuousOn_id fun r hr => (hsub hr).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci
    rw [intervalIntegral.integral_of_le hεM,
      integral_sub (hQ_sq_int.mono_set (fun r hr => lt_of_lt_of_le hε hr.1.le))
        (hterm_int.mono_set (fun r hr => lt_of_lt_of_le hε hr.1.le))] at hftc
    have hmono : ∫ r in Set.Ioc ε M, ‖Q r‖ ^ 2 / r ^ 2 ≤ ∫ r in Set.Ioi (0 : ℝ), ‖Q r‖ ^ 2 / r ^ 2 :=
      setIntegral_mono_set hQ_sq_int (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun r hr => lt_of_lt_of_le hε hr.1.le)
    have hε_nn : 0 ≤ ‖Q ε‖ ^ 2 / ε := by positivity
    linarith
  have hL_tend : Tendsto (fun n : ℕ => ∫ r in Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2), 2 * (star (Q r) * H r).re / r)
      atTop (𝓝 (∫ r in Set.Ioi (0 : ℝ), 2 * (star (Q r) * H r).re / r)) := by
    have hrew : ∀ n : ℕ, (∫ r in Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2), 2 * (star (Q r) * H r).re / r) =
        ∫ r in Set.Ioi (0 : ℝ), (Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)).indicator
          (fun r => 2 * (star (Q r) * H r).re / r) r := fun n => by
      rw [setIntegral_indicator measurableSet_Ioc,
        (Set.inter_eq_right (s := Set.Ioi (0 : ℝ)) (t := Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2))).mpr
          (fun r hr => lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)) hr.1.le)]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun r => ‖2 * (star (Q r) * H r).re / r‖)
      (fun n => hterm_int.aestronglyMeasurable.indicator measurableSet_Ioc) hterm_int.norm
      (fun n => Eventually.of_forall fun r => norm_indicator_le_norm_self _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr; refine tendsto_const_nhds.congr' ?_
    obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / r); obtain ⟨N2, hN2⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn
    have h1 : 1 / ((n : ℝ) + 2) < r := by
      have : (1 / r) < (n : ℝ) + 2 := by
        have : (N1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn); linarith
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hr0] at this; linarith
    have h2 : r ≤ (n : ℝ) + 2 := by
      have : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn); linarith
    exact (Set.indicator_of_mem (show r ∈ Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) from ⟨h1, h2⟩)
      (fun r => 2 * (star (Q r) * H r).re / r)).symm
  have hR_tend : Tendsto (fun n : ℕ => (∫ r in Set.Ioi (0 : ℝ), ‖Q r‖ ^ 2 / r ^ 2) +
      ‖Q ((n : ℝ) + 2)‖ ^ 2 / ((n : ℝ) + 2)) atTop (𝓝 (∫ r in Set.Ioi (0 : ℝ), ‖Q r‖ ^ 2 / r ^ 2)) := by
    have hQb : ∀ n : ℕ, ‖Q ((n : ℝ) + 2)‖ ^ 2 / ((n : ℝ) + 2) ≤ (∫ s in Set.Ioi (0 : ℝ), ‖H s‖) ^ 2 / ((n : ℝ) + 2) := fun n => by
      have h1 : ‖Q ((n : ℝ) + 2)‖ ≤ ∫ s in Set.Ioi (0 : ℝ), ‖H s‖ :=
        (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hH_int.norm
          (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall Set.Ioc_subset_Ioi_self))
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity)
    have hz : Tendsto (fun n : ℕ => ‖Q ((n : ℝ) + 2)‖ ^ 2 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      squeeze_zero (fun n => by positivity) hQb
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using tendsto_const_nhds.add hz
  exact (le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall hFTC)).trans hQ_sq_bound

set_option maxHeartbeats 600000 in
private lemma c_rad_bound {s : ℝ} {z R_q C_rad : ℚ} {P : List ℚ}
    (hz : 0 < z) (hn : 0 < nu z P) (hRq : 0 < R_q)
    (l1 : lzero (ladd (dl (z + z) (A1 z P)) (lsm (-1) (0 :: 0 :: P2 P))) = true)
    (l3 : lzero (ladd (dl (z + z) (A3 z P)) (lsm (-1) (0 :: 0 :: 0 :: P2 P))) = true)
    (h10 : hd0 (A1 z P) = -nu z P)
    (hs : 4 * π * s ^ 2 = 1 / (nu z P : ℝ))
    (hBR_nn : 0 ≤ (evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P)
    (hIL_q : 1 + hd0 (A3 z P) / (nu z P * R_q) +
      ((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P) * E_up_q (2 * z * R_q) ≤ C_rad)
    (hIR_q : ((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P) * E_up_q (2 * z * R_q) ≤ C_rad) :
    let φr : ℝ → ℝ := fun r => s * pe P z r
    (∫ r in Set.Ioc (0 : ℝ) (R_q : ℝ), 4 * π * r ^ 3 * φr r ^ 2 * (1 / r - 1 / (R_q : ℝ))) ≤ (C_rad : ℝ) ∧
    (∫ r in Set.Ioi (R_q : ℝ), 4 * π * r ^ 3 * φr r ^ 2 * (1 / (R_q : ℝ) - 1 / r)) ≤ (C_rad : ℝ) := by
  intro φr
  have hzz : 0 < z + z := by linarith
  have hR_pos : (0 : ℝ) < (R_q : ℝ) := by exact_mod_cast hRq
  have hn_pos : (0 : ℝ) < (nu z P : ℝ) := by exact_mod_cast hn
  have hφsq : ∀ r : ℝ, 4 * π * φr r ^ 2 = (1 / (nu z P : ℝ)) * pe (P2 P) (z + z) r := fun r => by
    simp only [φr, mul_pow, ← pe_mul, P2]; rw [← mul_assoc, hs, sq]
  have hftc1 := pe_ftc _ _ hzz l1 (R_q : ℝ) hR_pos.le
  have hftc3 := pe_ftc _ _ hzz l3 (R_q : ℝ) hR_pos.le
  have h01 : pe (A1 z P) (z + z) 0 = -(nu z P : ℝ) := by
    unfold pe; rw [ev_at0, h10, mul_zero, Real.exp_zero, mul_one, Rat.cast_neg]
  have h03 : pe (A3 z P) (z + z) 0 = (hd0 (A3 z P) : ℝ) := by
    unfold pe; rw [ev_at0, mul_zero, Real.exp_zero, mul_one]
  have hexp : Real.exp (-((z + z : ℚ) : ℝ) * (R_q : ℝ)) = Real.exp (-((2 * z * R_q : ℚ) : ℝ)) := by
    apply congrArg Real.exp; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]; ring
  have hEup := exp_neg_le_E_up (x := 2 * z * R_q) (mul_nonneg (mul_nonneg zero_le_two hz.le) hRq.le)
  have hBR_R : (0 : ℝ) ≤ (((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P : ℚ) : ℝ) := by
    exact_mod_cast hBR_nn
  constructor
  · have hrew : ∀ r ∈ Set.Ioc (0 : ℝ) (R_q : ℝ),
        4 * π * r ^ 3 * φr r ^ 2 * (1 / r - 1 / (R_q : ℝ)) =
        (1 / (nu z P : ℝ)) * pe (0 :: 0 :: P2 P) (z + z) r -
        (1 / ((nu z P : ℝ) * (R_q : ℝ))) * pe (0 :: 0 :: 0 :: P2 P) (z + z) r := fun r hr => by
      have hr0 : r ≠ 0 := hr.1.ne'
      have h1 : 4 * π * r ^ 3 * φr r ^ 2 = r ^ 3 * (4 * π * φr r ^ 2) := by ring
      rw [h1, hφsq r]; simp only [pe_X]; field_simp [hr0, hn_pos.ne', hR_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioc hrew,
      integral_sub (((pe_int hzz _).1.mono_set Set.Ioc_subset_Ioi_self).const_mul _)
        (((pe_int hzz _).1.mono_set Set.Ioc_subset_Ioi_self).const_mul _),
      integral_const_mul, integral_const_mul, hftc1.1, hftc3.1, h01, h03]
    have hval : (1 / (nu z P : ℝ)) * (pe (A1 z P) (z + z) (R_q : ℝ) - -(nu z P : ℝ)) -
        (1 / ((nu z P : ℝ) * (R_q : ℝ))) * (pe (A3 z P) (z + z) (R_q : ℝ) - (hd0 (A3 z P) : ℝ)) =
        1 + (hd0 (A3 z P) : ℝ) / ((nu z P : ℝ) * (R_q : ℝ)) +
        (((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P : ℚ) : ℝ) * Real.exp (-((2 * z * R_q : ℚ) : ℝ)) := by
      unfold pe; rw [hexp, ← evQ_cast, ← evQ_cast]; push_cast; field_simp [hn_pos.ne', hR_pos.ne']; ring
    rw [hval]
    have hchk : 1 + (hd0 (A3 z P) : ℝ) / ((nu z P : ℝ) * (R_q : ℝ)) +
        (((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P : ℚ) : ℝ) * (E_up_q (2 * z * R_q) : ℝ) ≤ (C_rad : ℝ) := by
      have : ((1 + hd0 (A3 z P) / (nu z P * R_q) +
        ((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P) * E_up_q (2 * z * R_q) : ℚ) : ℝ) ≤ (C_rad : ℝ) := by
        exact_mod_cast hIL_q
      push_cast at this ⊢; exact this
    have := mul_le_mul_of_nonneg_left hEup hBR_R
    linarith
  · have hrew : ∀ r ∈ Set.Ioi (R_q : ℝ),
        4 * π * r ^ 3 * φr r ^ 2 * (1 / (R_q : ℝ) - 1 / r) =
        (1 / ((nu z P : ℝ) * (R_q : ℝ))) * pe (0 :: 0 :: 0 :: P2 P) (z + z) r -
        (1 / (nu z P : ℝ)) * pe (0 :: 0 :: P2 P) (z + z) r := fun r hr => by
      have hr0 : r ≠ 0 := (hR_pos.trans hr).ne'
      have h1 : 4 * π * r ^ 3 * φr r ^ 2 = r ^ 3 * (4 * π * φr r ^ 2) := by ring
      rw [h1, hφsq r]; simp only [pe_X]; field_simp [hr0, hn_pos.ne', hR_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hrew,
      integral_sub (((pe_int hzz _).1.mono_set (Set.Ioi_subset_Ioi hR_pos.le)).const_mul _)
        (((pe_int hzz _).1.mono_set (Set.Ioi_subset_Ioi hR_pos.le)).const_mul _),
      integral_const_mul, integral_const_mul, hftc3.2, hftc1.2]
    have hval : (1 / ((nu z P : ℝ) * (R_q : ℝ))) * -pe (A3 z P) (z + z) (R_q : ℝ) -
        (1 / (nu z P : ℝ)) * -pe (A1 z P) (z + z) (R_q : ℝ) =
        (((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P : ℚ) : ℝ) * Real.exp (-((2 * z * R_q : ℚ) : ℝ)) := by
      unfold pe; rw [hexp, ← evQ_cast, ← evQ_cast]; push_cast; field_simp [hn_pos.ne', hR_pos.ne']; ring
    rw [hval]
    have hchk : (((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P : ℚ) : ℝ) * (E_up_q (2 * z * R_q) : ℝ) ≤ (C_rad : ℝ) := by
      have : ((((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P) * E_up_q (2 * z * R_q) : ℚ) : ℝ) ≤ (C_rad : ℝ) := by
        exact_mod_cast hIR_q
      push_cast at this ⊢; exact this
    exact (mul_le_mul_of_nonneg_left hEup hBR_R).trans hchk

/-! ### Section H3-5: Spherical Split of Exchange on C¹_c(ℝ³) and 2x2 Gram Bound -/

private lemma newton_complex {h : ℝ → ℂ} {x : E3} (hx : x ≠ 0)
    (hi : Integrable (fun y : E3 => h ‖y‖ / (dist x y : ℂ)))
    (him : Integrable (fun y : E3 => h ‖y‖ / ((max ‖x‖ ‖y‖ : ℝ) : ℂ))) :
    ∫ y : E3, h ‖y‖ * ((1 / dist x y - 1 / max ‖x‖ ‖y‖ : ℝ) : ℂ) = 0 := by
  have hre_int : Integrable (fun y : E3 => (h ‖y‖).re / dist x y) :=
    (Complex.reCLM.integrable_comp hi).congr (Eventually.of_forall fun y => by simp [Complex.div_ofReal_re])
  have him_int : Integrable (fun y : E3 => (h ‖y‖).im / dist x y) :=
    (Complex.imCLM.integrable_comp hi).congr (Eventually.of_forall fun y => by simp [Complex.div_ofReal_im])
  have hre_m : Integrable (fun y : E3 => (h ‖y‖).re / max ‖x‖ ‖y‖) :=
    (Complex.reCLM.integrable_comp him).congr (Eventually.of_forall fun y => by simp [Complex.div_ofReal_re])
  have him_m : Integrable (fun y : E3 => (h ‖y‖).im / max ‖x‖ ‖y‖) :=
    (Complex.imCLM.integrable_comp him).congr (Eventually.of_forall fun y => by simp [Complex.div_ofReal_im])
  have hre_eq : ∫ y : E3, (h ‖y‖).re / dist x y = ∫ y : E3, (h ‖y‖).re / max ‖x‖ ‖y‖ := by
    rw [newton (f := fun r => (h r).re) hx hre_int, int_radial (fun r => (h r).re / max ‖x‖ r)]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  have him_eq : ∫ y : E3, (h ‖y‖).im / dist x y = ∫ y : E3, (h ‖y‖).im / max ‖x‖ ‖y‖ := by
    rw [newton (f := fun r => (h r).im) hx him_int, int_radial (fun r => (h r).im / max ‖x‖ r)]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  have hsub : (fun y : E3 => h ‖y‖ * ((1 / dist x y - 1 / max ‖x‖ ‖y‖ : ℝ) : ℂ)) =
      fun y => h ‖y‖ / (dist x y : ℂ) - h ‖y‖ / ((max ‖x‖ ‖y‖ : ℝ) : ℂ) := by
    ext y; push_cast; ring
  rw [hsub, integral_sub hi him]
  apply Complex.ext
  · rw [Complex.sub_re, Complex.zero_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hi, ← Complex.reCLM.integral_comp_comm him]
    simp only [Complex.reCLM_apply, Complex.div_ofReal_re]
    linarith [hre_eq]
  · rw [Complex.sub_im, Complex.zero_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hi, ← Complex.imCLM.integral_comp_comm him]
    simp only [Complex.imCLM_apply, Complex.div_ofReal_im]
    linarith [him_eq]

private lemma sphAvg_int_zero {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (w : ℝ → ℂ)
    (hi : Integrable (fun x : E3 => w ‖x‖ * (f x - sphAvg f ‖x‖))) :
    ∫ x : E3, w ‖x‖ * (f x - sphAvg f ‖x‖) = 0 := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rw [integral_eq_spherical hi]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have hr0 : 0 < r := hr
  have hsph_c : Continuous (fun p : ℝ × ℝ => sphVec r p.1 p.2) := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hpi_c : Continuous (fun p : ℝ × ℝ => fun i : Fin 3 => (sphVec r p.1 p.2) i) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> (dsimp [sphVec]; fun_prop)
    exact e.continuous.comp hpi_c
  have hfc : Continuous (fun p : ℝ × ℝ => f (sphVec r p.1 p.2)) := hf.continuous.comp hsph_c
  have hinner : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      (∫ φ in Set.Ioo (0 : ℝ) (2 * π), (r ^ 2 * Real.sin θ) • (w ‖sphVec r θ φ‖ * (f (sphVec r θ φ) - sphAvg f ‖sphVec r θ φ‖))) =
      ((r ^ 2 : ℝ) : ℂ) * w r * ((∫ φ in (0 : ℝ)..(2 * π), f (sphVec r θ φ)) * (Real.sin θ : ℂ) -
        ((2 * π : ℝ) : ℂ) * sphAvg f r * (Real.sin θ : ℂ)) := by
    intro θ _
    have hpt : ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) • (w ‖sphVec r θ φ‖ * (f (sphVec r θ φ) - sphAvg f ‖sphVec r θ φ‖)) =
        (((r ^ 2 : ℝ) : ℂ) * w r * (Real.sin θ : ℂ)) * (f (sphVec r θ φ) - sphAvg f r) := fun φ _ => by
      rw [norm_sphVec _ _ _ hr0.le, Complex.real_smul]; push_cast; ring
    have hsub_int : ∫ φ in (0 : ℝ)..(2 * π), (f (sphVec r θ φ) - sphAvg f r) =
        (∫ φ in (0 : ℝ)..(2 * π), f (sphVec r θ φ)) - ∫ _ in (0 : ℝ)..(2 * π), sphAvg f r :=
      intervalIntegral.integral_sub
        ((hfc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * π))
        intervalIntegrable_const
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le,
      hsub_int, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]
  have hI1 : IntervalIntegrable (fun θ => (∫ φ in (0 : ℝ)..(2 * π), f (sphVec r θ φ)) * (Real.sin θ : ℂ)) volume 0 π := by
    have hc : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), f (sphVec r θ φ)) :=
      continuous_intervalIntegral_of_continuous (G := fun θ φ => f (sphVec r θ φ)) (a := (0 : ℝ)) (b := 2 * π) hfc
    exact (hc.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
  have hI2 : IntervalIntegrable (fun θ => ((2 * π : ℝ) : ℂ) * sphAvg f r * (Real.sin θ : ℂ)) volume 0 π :=
    (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
  rw [intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_sin, Real.cos_pi, Real.cos_zero]
  have havg : ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), f (sphVec r θ φ)) * (Real.sin θ : ℂ) =
      ((4 * π : ℝ) : ℂ) * sphAvg f r := by
    unfold sphAvg
    have hsm : ∀ θ, (((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), f (sphVec r θ φ)) * (Real.sin θ : ℂ) =
        (((2 * π)⁻¹ : ℝ) : ℂ) * ((∫ φ in (0 : ℝ)..(2 * π), f (sphVec r θ φ)) * (Real.sin θ : ℂ)) := fun θ => by
      rw [Complex.real_smul]; ring
    simp_rw [hsm, intervalIntegral.integral_const_mul, Complex.real_smul]
    have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hpiC]; ring
  rw [havg]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg]; ring

set_option maxHeartbeats 600000 in
private lemma sph_pyth_smooth {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    let f0 : E3 → ℂ := fun x => sphAvg f ‖x‖
    let fang : E3 → ℂ := fun x => f x - f0 x
    (∫ x : E3, ‖f x‖ ^ 2) = (4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2) + ∫ x : E3, ‖fang x‖ ^ 2 ∧
    (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) =
      (4 * π * ∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2) + ∫ x : E3, (1 : ℝ) / ‖x‖ * ‖fang x‖ ^ 2 ∧
    (∀ w : ℝ → ℂ, Continuous w → Integrable (fun x : E3 => w ‖x‖ * f x) →
      Integrable (fun x : E3 => w ‖x‖ * f0 x) ∧
      ∫ x : E3, w ‖x‖ * f x = 4 * π * ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * (w r * sphAvg f r)) := by
  intro f0 fang
  obtain ⟨_, _, hF0_c, ⟨R0, hR0, hsupp_F0⟩⟩ := gap_smooth_compact_core hf hcs
  have hf0_c : Continuous f0 := hF0_c.comp continuous_norm
  have hf0_cs : HasCompactSupport f0 := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R0) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    exact hx (hsupp_F0 ‖x‖ hlt.le)
  have hfang_c : Continuous fang := hf.continuous.sub hf0_c
  have hfang_cs : HasCompactSupport fang := hcs.sub hf0_cs
  have hcross1 : ∫ x : E3, (star (f0 x) * fang x).re = 0 := by
    have hi : Integrable (fun x : E3 => star (sphAvg f ‖x‖) * (f x - sphAvg f ‖x‖)) :=
      ((Complex.continuous_conj.comp hf0_c).mul hfang_c).integrable_of_hasCompactSupport
        ((hf0_cs.comp_left (map_zero (starRingEnd ℂ))).mul_right)
    have hz := sphAvg_int_zero hf (fun r => star (sphAvg f r)) hi
    have hre := congrArg Complex.re hz
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi] at hre
    exact hre
  have h1 : (∫ x : E3, ‖f x‖ ^ 2) = (∫ x : E3, ‖f0 x‖ ^ 2) + ∫ x : E3, ‖fang x‖ ^ 2 := by
    have hpt : ∀ x : E3, ‖f x‖ ^ 2 = ‖f0 x‖ ^ 2 + 2 * (star (f0 x) * fang x).re + ‖fang x‖ ^ 2 := fun x => by
      have hx : f x = f0 x + fang x := by simp [fang]
      have hre_id : ((2 * (star (f0 x) * fang x).re : ℝ) : ℂ) = star (f0 x) * fang x + star (star (f0 x) * fang x) := by
        rw [Complex.star_def, Complex.add_conj]
      rw [hx]; apply Complex.ofReal_injective
      rw [Complex.ofReal_add, Complex.ofReal_add, hre_id, square_as_product, square_as_product, square_as_product]
      simp only [star_add, star_mul, star_star]; ring
    have i1 : Integrable (fun x : E3 => ‖f0 x‖ ^ 2) := (hf0_c.norm.pow 2).integrable_of_hasCompactSupport (hf0_cs.norm.comp_left (zero_pow two_ne_zero))
    have i2 : Integrable (fun x : E3 => 2 * (star (f0 x) * fang x).re) :=
      (continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp hf0_c).mul hfang_c))).integrable_of_hasCompactSupport
        ((hfang_cs.mul_left.comp_left Complex.zero_re).mul_left)
    have i3 : Integrable (fun x : E3 => ‖fang x‖ ^ 2) := (hfang_c.norm.pow 2).integrable_of_hasCompactSupport (hfang_cs.norm.comp_left (zero_pow two_ne_zero))
    have i12 : Integrable (fun x : E3 => ‖f0 x‖ ^ 2 + 2 * (star (f0 x) * fang x).re) := i1.add i2
    simp_rw [hpt]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, hcross1]; ring
  have h1_rad : ∫ x : E3, ‖f0 x‖ ^ 2 = 4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg f r‖ ^ 2 :=
    int_radial (fun r => ‖sphAvg f r‖ ^ 2)
  have hint_1r : ∀ {h : E3 → ℂ}, Continuous h → HasCompactSupport h →
      Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖h x‖ ^ 2) := by
    intro h hc hcs_h
    obtain ⟨Rh, hRh⟩ := hcs_h.isBounded.subset_ball (0 : E3)
    obtain ⟨Mh, hMh⟩ := hc.bounded_above_of_compact_support hcs_h
    have hdom : Integrable (fun x : E3 => ((max Mh 0) ^ 2 * Set.indicator (Metric.ball (0 : E3) (max Rh 1)) (fun y => (1 : ℝ) / ‖y‖) x)) := by
      rw [show (fun x : E3 => (max Mh 0) ^ 2 * Set.indicator (Metric.ball (0 : E3) (max Rh 1)) (fun y => (1 : ℝ) / ‖y‖) x) =
          fun x => (fun r => (max Mh 0) ^ 2 * (if r < max Rh 1 then (1 : ℝ) / r else 0)) ‖x‖ by
        ext x; simp [Set.indicator, Metric.mem_ball, dist_zero_right]]
      rw [int_radial_on (fun r => (max Mh 0) ^ 2 * (if r < max Rh 1 then (1 : ℝ) / r else 0))]
      have hsub : Set.Ioi (0 : ℝ) = Set.Ioo 0 (max Rh 1) ∪ Set.Ici (max Rh 1) := by
        ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        exact ⟨fun hr => (lt_or_ge r (max Rh 1)).imp (fun h => ⟨hr, h⟩) id,
          fun h => h.elim And.left (lt_of_lt_of_le (by positivity))⟩
      rw [hsub, integrableOn_union]
      refine ⟨?_, (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [not_lt.mpr (Set.mem_Ici.mp hr)]) measurableSet_Ici⟩
      have hc1 : Continuous (fun r : ℝ => (max Mh 0) ^ 2 * r) := by fun_prop
      refine ((hc1.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
        (fun r hr => by dsimp only; rw [if_pos hr.2]; field_simp [hr.1.ne']) measurableSet_Ioo
    refine hdom.mono' ((measurable_const.div measurable_norm).mul (hc.norm.pow 2).measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hx : x ∈ Metric.ball (0 : E3) (max Rh 1)
    · rw [Set.indicator_of_mem hx]
      have hle : ‖h x‖ ≤ max Mh 0 := (hMh x).trans (le_max_left _ _)
      have hsq : ‖h x‖ ^ 2 ≤ (max Mh 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hdiv : 0 ≤ (1 : ℝ) / ‖x‖ := by positivity
      calc (1 : ℝ) / ‖x‖ * ‖h x‖ ^ 2 ≤ (1 : ℝ) / ‖x‖ * (max Mh 0) ^ 2 := mul_le_mul_of_nonneg_left hsq hdiv
        _ = (max Mh 0) ^ 2 * ((1 : ℝ) / ‖x‖) := by ring
    · have h0 : h x = 0 := by
        by_contra hne
        have hm := hRh (subset_tsupport h (Function.mem_support.mpr hne))
        rw [Metric.mem_ball, dist_zero_right] at hm
        exact hx (by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hm (le_max_left _ _))
      simp [h0, Set.indicator_of_notMem hx]
  have hcross2 : ∫ x : E3, (1 : ℝ) / ‖x‖ * (star (f0 x) * fang x).re = 0 := by
    have hi : Integrable (fun x : E3 => ((1 / ‖x‖ : ℝ) : ℂ) * star (sphAvg f ‖x‖) * (f x - sphAvg f ‖x‖)) := by
      have hi1 := hint_1r hf0_c hf0_cs
      have hi2 := hint_1r hfang_c hfang_cs
      have hmeas : AEStronglyMeasurable (fun x : E3 => ((1 / ‖x‖ : ℝ) : ℂ) * star (sphAvg f ‖x‖) * (f x - sphAvg f ‖x‖)) volume :=
        (((Complex.measurable_ofReal.comp (measurable_const.div measurable_norm)).mul
          (Complex.continuous_conj.comp hf0_c).measurable).mul hfang_c.measurable).aestronglyMeasurable
      refine (hi1.add hi2).mono' hmeas (Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_star]
      have h1 : ‖sphAvg f ‖x‖‖ * ‖f x - sphAvg f ‖x‖‖ ≤ ‖f0 x‖ ^ 2 + ‖fang x‖ ^ 2 := by
        change ‖f0 x‖ * ‖fang x‖ ≤ _; nlinarith [sq_nonneg (‖f0 x‖ - ‖fang x‖)]
      calc (1 : ℝ) / ‖x‖ * ‖sphAvg f ‖x‖‖ * ‖f x - sphAvg f ‖x‖‖
          = (1 : ℝ) / ‖x‖ * (‖sphAvg f ‖x‖‖ * ‖f x - sphAvg f ‖x‖‖) := by ring
        _ ≤ (1 : ℝ) / ‖x‖ * (‖f0 x‖ ^ 2 + ‖fang x‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 : ℝ) / ‖x‖ * ‖f0 x‖ ^ 2 + (1 : ℝ) / ‖x‖ * ‖fang x‖ ^ 2 := by ring
    have hz := sphAvg_int_zero hf (fun r => ((1 / r : ℝ) : ℂ) * star (sphAvg f r)) hi
    have hre := congrArg Complex.re hz
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi] at hre
    simp only [Complex.reCLM_apply, mul_assoc, Complex.re_ofReal_mul] at hre
    exact hre
  have h2 : (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) =
      (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f0 x‖ ^ 2) + ∫ x : E3, (1 : ℝ) / ‖x‖ * ‖fang x‖ ^ 2 := by
    have hpt : ∀ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2 =
        (1 : ℝ) / ‖x‖ * ‖f0 x‖ ^ 2 + 2 * ((1 : ℝ) / ‖x‖ * (star (f0 x) * fang x).re) + (1 : ℝ) / ‖x‖ * ‖fang x‖ ^ 2 := fun x => by
      have hx : f x = f0 x + fang x := by simp [fang]
      have hre_id : ((2 * (star (f0 x) * fang x).re : ℝ) : ℂ) = star (f0 x) * fang x + star (star (f0 x) * fang x) := by
        rw [Complex.star_def, Complex.add_conj]
      have hsq : ‖f x‖ ^ 2 = ‖f0 x‖ ^ 2 + 2 * (star (f0 x) * fang x).re + ‖fang x‖ ^ 2 := by
        rw [hx]; apply Complex.ofReal_injective
        rw [Complex.ofReal_add, Complex.ofReal_add, hre_id, square_as_product, square_as_product, square_as_product]
        simp only [star_add, star_mul, star_star]; ring
      rw [hsq]; ring
    have i1 := hint_1r hf0_c hf0_cs
    have i3 := hint_1r hfang_c hfang_cs
    have i2 : Integrable (fun x : E3 => 2 * ((1 : ℝ) / ‖x‖ * (star (f0 x) * fang x).re)) := by
      refine ((i1.add i3).const_mul 2).mono'
        ((measurable_const.mul ((measurable_const.div measurable_norm).mul
          (Complex.continuous_re.comp ((Complex.continuous_conj.comp hf0_c).mul hfang_c)).measurable)).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / ‖x‖)]
      have hre : |(star (f0 x) * fang x).re| ≤ ‖f0 x‖ ^ 2 + ‖fang x‖ ^ 2 := by
        calc |(star (f0 x) * fang x).re| ≤ ‖star (f0 x) * fang x‖ := Complex.abs_re_le_norm _
          _ = ‖f0 x‖ * ‖fang x‖ := by rw [norm_mul, norm_star]
          _ ≤ ‖f0 x‖ ^ 2 + ‖fang x‖ ^ 2 := by nlinarith only [sq_nonneg (‖f0 x‖ - ‖fang x‖)]
      have hm := mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ (1 : ℝ) / ‖x‖)
      have heq : 2 * ((1 : ℝ) / ‖x‖ * (‖f0 x‖ ^ 2 + ‖fang x‖ ^ 2)) =
          2 * ((1 : ℝ) / ‖x‖ * ‖f0 x‖ ^ 2 + (1 : ℝ) / ‖x‖ * ‖fang x‖ ^ 2) := by ring
      simp only [Pi.add_apply]; linarith only [hm, heq]
    have i12 : Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖f0 x‖ ^ 2 + 2 * ((1 : ℝ) / ‖x‖ * (star (f0 x) * fang x).re)) := i1.add i2
    simp_rw [hpt]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, hcross2]; ring
  have h2_rad : ∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f0 x‖ ^ 2 = 4 * π * ∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg f r‖ ^ 2 := by
    rw [int_radial (fun r => (1 : ℝ) / r * ‖sphAvg f r‖ ^ 2)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'; field_simp [hr0]
  refine ⟨by rw [h1, h1_rad], by rw [h2, h2_rad], ?_⟩
  intro w hw hi
  have hi0 : Integrable (fun x : E3 => w ‖x‖ * f0 x) :=
    ((hw.comp continuous_norm).mul hf0_c).integrable_of_hasCompactSupport hf0_cs.mul_left
  refine ⟨hi0, ?_⟩
  have hsub := sphAvg_int_zero hf w ((hi.sub hi0).congr (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply, f0]; ring))
  have heq : ∫ x : E3, w ‖x‖ * f x = ∫ x : E3, w ‖x‖ * f0 x := by
    have : ∫ x : E3, (w ‖x‖ * f x - w ‖x‖ * f0 x) = 0 := by
      simpa only [mul_sub] using hsub
    rw [integral_sub hi hi0] at this; exact sub_eq_zero.mp this
  rw [heq]
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi0]
    have hrad := int_radial (fun r => (w r * sphAvg f r).re)
    simp only [Complex.reCLM_apply] at hrad ⊢
    rw [hrad, show (4 * (π : ℂ) * ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * (w r * sphAvg f r)).re =
        4 * π * (∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * (w r * sphAvg f r)).re by
      have : (4 * (π : ℂ)) = ((4 * π : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]]
    congr 1
    have hi_r : IntegrableOn (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ) * (w r * sphAvg f r)) (Set.Ioi 0) := by
      have hc : Continuous (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ) * (w r * sphAvg f r)) :=
        (Complex.continuous_ofReal.comp (continuous_pow 2)).mul (hw.mul hF0_c)
      rw [← Set.Ioc_union_Ioi_eq_Ioi hR0.le, integrableOn_union]
      exact ⟨(hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
        (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le]) measurableSet_Ioi⟩
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi_r]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi0]
    have hrad := int_radial (fun r => (w r * sphAvg f r).im)
    simp only [Complex.imCLM_apply] at hrad ⊢
    rw [hrad, show (4 * (π : ℂ) * ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * (w r * sphAvg f r)).im =
        4 * π * (∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * (w r * sphAvg f r)).im by
      have : (4 * (π : ℂ)) = ((4 * π : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.im_ofReal_mul]]
    congr 1
    have hi_r : IntegrableOn (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ) * (w r * sphAvg f r)) (Set.Ioi 0) := by
      have hc : Continuous (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ) * (w r * sphAvg f r)) :=
        (Complex.continuous_ofReal.comp (continuous_pow 2)).mul (hw.mul hF0_c)
      rw [← Set.Ioc_union_Ioi_eq_Ioi hR0.le, integrableOn_union]
      exact ⟨(hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
        (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le]) measurableSet_Ioi⟩
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi_r]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by simp only [Complex.imCLM_apply, Complex.im_ofReal_mul]

set_option maxHeartbeats 1200000 in
private lemma exchange_split_bound {Z : ℕ} (hZ : 0 < Z) {s : ℝ} {z C_ang C_rad R_q : ℚ} {P : List ℚ}
    (hz : 0 < z) (hn : 0 < nu z P) (hCang : 0 < C_ang) (hRq : 0 < R_q)
    (l1 : lzero (ladd (dl (z + z) (A1 z P)) (lsm (-1) (0 :: 0 :: P2 P))) = true)
    (l3 : lzero (ladd (dl (z + z) (A3 z P)) (lsm (-1) (0 :: 0 :: 0 :: P2 P))) = true)
    (l0 : lzero (ladd (dl (z + z) (A0 z P)) (lsm (-1) (P2 P))) = true)
    (h10 : hd0 (A1 z P) = -nu z P)
    (hs : 4 * π * s ^ 2 = 1 / (nu z P : ℝ))
    (hgrid : checkGridAng Z z P C_ang = true)
    (hBR_nn : 0 ≤ (evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P)
    (hIL_q : 1 + hd0 (A3 z P) / (nu z P * R_q) +
      ((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P) * E_up_q (2 * z * R_q) ≤ C_rad)
    (hIR_q : ((evQ (A1 z P) R_q - evQ (A3 z P) R_q / R_q) / nu z P) * E_up_q (2 * z * R_q) ≤ C_rad)
    {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    let φ := phi s z P
    let c := inner2 φ f
    let g : E3 → ℂ := fun x => f x - c * φ x
    let g0 : ℝ → ℂ := fun r => sphAvg f r - c * ((s * pe P z r : ℝ) : ℂ)
    let fang : E3 → ℂ := fun x => f x - sphAvg f ‖x‖
    (∫ x : E3, ∫ y : E3, star (g x * φ y) * (φ x * g y) / (dist x y : ℂ)).re ≤
      (C_rad : ℝ) * (4 * π * ∫ r in Set.Ioi (0 : ℝ), r * ‖g0 r‖ ^ 2) +
      (C_ang : ℝ) * (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖fang x‖ ^ 2) := by
  intro φ c g g0 fang
  have hpi := Real.pi_pos
  have hzz : 0 < z + z := by linarith
  have hR_pos : (0 : ℝ) < (R_q : ℝ) := by exact_mod_cast hRq
  obtain ⟨_, _, hF0_c, ⟨R0, hR0, hsupp_F0⟩⟩ := gap_smooth_compact_core hf hcs
  let φr : ℝ → ℝ := fun r => s * pe P z r
  have hφr_c : Continuous φr := continuous_const.mul (pe_cont P z)
  have hφ_eq : ∀ x : E3, φ x = (φr ‖x‖ : ℂ) := fun x => by simp only [φ, phi, φr]; push_cast; rfl
  have hφ_dec : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0, |φr r| ≤ C * Real.exp (-((z : ℝ) / 2) * r) := by
    obtain ⟨C, hC, hb⟩ := pe_bound P (a := z) (b := (z : ℝ) / 2) (by
      have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
      linarith)
    refine ⟨|s| * C, by positivity, fun r hr => ?_⟩
    simp only [φr, abs_mul]
    calc |s| * |pe P z r| ≤ |s| * (C * Real.exp (-((z : ℝ) / 2) * r)) := mul_le_mul_of_nonneg_left (hb r hr) (abs_nonneg _)
      _ = _ := by ring
  obtain ⟨Cφ, hCφ, hφ_ub⟩ := hφ_dec
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hf0_c : Continuous (fun x : E3 => sphAvg f ‖x‖) := hF0_c.comp continuous_norm
  have hf0_cs : HasCompactSupport (fun x : E3 => sphAvg f ‖x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R0) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt; exact hx (hsupp_F0 ‖x‖ hlt.le)
  have hfang_c : Continuous fang := hf.continuous.sub hf0_c
  have hfang_cs : HasCompactSupport fang := hcs.sub hf0_cs
  obtain ⟨M0_raw, hM0_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF0_c.continuousOn (s := Set.Icc 0 R0))
  set M0 := max M0_raw 0
  have hM0_b : ∀ r ≥ 0, ‖sphAvg f r‖ ≤ M0 := fun r hr => by
    by_cases hle : r ≤ R0
    · exact (hM0_raw r ⟨hr, hle⟩).trans (le_max_left _ _)
    · rw [hsupp_F0 r (le_of_not_ge hle), norm_zero]; exact le_max_right _ _
  have hg0_b : ∀ r ≥ 0, ‖g0 r‖ ≤ M0 + ‖c‖ * Cφ := fun r hr => by
    calc ‖sphAvg f r - c * ((φr r : ℝ) : ℂ)‖ ≤ ‖sphAvg f r‖ + ‖c‖ * |φr r| := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ M0 + ‖c‖ * (Cφ * Real.exp (-((z : ℝ) / 2) * r)) := by gcongr; exact hM0_b r hr; exact hφ_ub r hr
      _ ≤ M0 + ‖c‖ * Cφ := by
          have hexp : Real.exp (-((z : ℝ) / 2) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hz_pos, hr])
          have hmul : Cφ * Real.exp (-((z : ℝ) / 2) * r) ≤ Cφ := by nlinarith only [hexp, hCφ]
          nlinarith only [hmul, norm_nonneg c]
  obtain ⟨Mang_raw, hMang_raw⟩ := hfang_c.bounded_above_of_compact_support hfang_cs
  set Mang := max Mang_raw 0
  have hMang_b : ∀ x : E3, ‖fang x‖ ≤ Mang := fun x => (hMang_raw x).trans (le_max_left _ _)
  -- Exponential majorant e_half with ‖e_half x‖^2 = exp(-(z/2) * ‖x‖)!
  have hz4 : (0 : ℚ) < z / 4 := by linarith
  let e_half : E3 → ℂ := phi 1 (z / 4) [1]
  have he_half_H : HS e_half := by
    obtain ⟨h1, h2, h3⟩ := phi_H 1 hz4 [1]; exact ⟨h1, _, h2, h3⟩
  have he_half_sq : ∀ x : E3, ‖e_half x‖ ^ 2 = Real.exp (-((z : ℝ) / 2) * ‖x‖) := fun x => by
    change ‖phi 1 (z / 4) [1] x‖ ^ 2 = _
    simp only [phi, pe, ev, Rat.cast_one, Complex.ofReal_one, mul_zero, add_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
    apply congrArg Real.exp; simp only [Rat.cast_div, Rat.cast_ofNat]; ring
  have hphi_le_eh : ∀ x : E3, ‖φ x‖ ≤ Cφ * ‖e_half x‖ ^ 2 := fun x => by
    rw [hφ_eq x, Complex.norm_real, Real.norm_eq_abs, he_half_sq x]
    exact hφ_ub ‖x‖ (norm_nonneg x)
  have he_prod_dist : Integrable (fun p : E3 × E3 => ‖e_half p.1‖ ^ 2 * ‖e_half p.2‖ ^ 2 / dist p.1 p.2) (volume.prod volume) :=
    hpairint e_half e_half he_half_H he_half_H
  have he_L1 : Integrable (fun x : E3 => ‖e_half x‖ ^ 2) volume := he_half_H.1.norm.integrable_sq
  have he_1r : Integrable (fun x : E3 => ‖e_half x‖ ^ 2 / ‖x‖) volume := by
    obtain ⟨h1, k, hk, hwk⟩ := he_half_H
    simpa only [sub_zero] using (coulomb_grad_bound ⟨h1, hk, hwk⟩ 0).1
  have he_prod_max : Integrable (fun p : E3 × E3 => ‖e_half p.1‖ ^ 2 * ‖e_half p.2‖ ^ 2 / max ‖p.1‖ ‖p.2‖) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => ‖e_half p.1‖ ^ 2 * ‖e_half p.2‖ ^ 2 / max ‖p.1‖ ‖p.2‖) (volume.prod volume) := by
      have hc1 : Continuous (fun p : E3 × E3 => ‖e_half p.1‖ ^ 2 * ‖e_half p.2‖ ^ 2) := by
        simp_rw [he_half_sq]; fun_prop
      exact (hc1.measurable.div (continuous_norm.comp continuous_fst |>.max (continuous_norm.comp continuous_snd)).measurable).aestronglyMeasurable
    refine (he_1r.mul_prod he_L1).mono' hmeas ?_
    have hae : ∀ᵐ p : E3 × E3 ∂(volume.prod volume), p.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae ne0_ae
    filter_upwards [hae] with p hp1
    have h1 : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1
    have hm : ‖p.1‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_left _ _
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖e_half p.1‖ ^ 2 * ‖e_half p.2‖ ^ 2 / max ‖p.1‖ ‖p.2‖
        ≤ ‖e_half p.1‖ ^ 2 * ‖e_half p.2‖ ^ 2 / ‖p.1‖ := div_le_div_of_nonneg_left (by positivity) h1 hm
      _ = (‖e_half p.1‖ ^ 2 / ‖p.1‖) * ‖e_half p.2‖ ^ 2 := by ring
  -- Define h0_3d and h_ang so φ x * g x = h0_3d x + h_ang x
  let h0 : ℝ → ℂ := fun r => (φr r : ℂ) * g0 r
  let h0_3d : E3 → ℂ := fun x => h0 ‖x‖
  let h_ang : E3 → ℂ := fun x => φ x * fang x
  let h_tot : E3 → ℂ := fun x => φ x * g x
  have htot_eq : ∀ x : E3, h_tot x = h0_3d x + h_ang x := fun x => by
    simp only [h_tot, h0_3d, h0, h_ang, g, g0, fang, hφ_eq]; ring
  have hstar_eq : ∀ x y : E3, star (g x * φ y) * (φ x * g y) = star (h_tot x) * h_tot y := fun x y => by
    simp only [h_tot, hφ_eq, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
  have hh0_c : Continuous h0_3d := ((Complex.continuous_ofReal.comp hφr_c).mul (hF0_c.sub (continuous_const.mul (Complex.continuous_ofReal.comp hφr_c)))).comp continuous_norm
  have hhang_c : Continuous h_ang := ((Complex.continuous_ofReal.comp (hφr_c.comp continuous_norm)).mul hfang_c).congr
    (fun x => by simp only [Pi.mul_apply, Function.comp, h_ang, hφ_eq])
  have hh0_b : ∀ x : E3, ‖h0_3d x‖ ≤ ((M0 + ‖c‖ * Cφ) * Cφ) * ‖e_half x‖ ^ 2 := fun x => by
    simp only [h0_3d, h0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hφ_ub ‖x‖ (norm_nonneg x); rw [← he_half_sq x] at h1
    calc |φr ‖x‖| * ‖g0 ‖x‖‖ ≤ (Cφ * ‖e_half x‖ ^ 2) * (M0 + ‖c‖ * Cφ) :=
          mul_le_mul h1 (hg0_b ‖x‖ (norm_nonneg x)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hhang_b : ∀ x : E3, ‖h_ang x‖ ≤ (Mang * Cφ) * ‖e_half x‖ ^ 2 := fun x => by
    simp only [h_ang, norm_mul]
    calc ‖φ x‖ * ‖fang x‖ ≤ (Cφ * ‖e_half x‖ ^ 2) * Mang :=
          mul_le_mul (hphi_le_eh x) (hMang_b x) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hint_dist : ∀ {a b : E3 → ℂ} {Ca Cb : ℝ}, Continuous a → Continuous b → 0 ≤ Ca → 0 ≤ Cb →
      (∀ x, ‖a x‖ ≤ Ca * ‖e_half x‖ ^ 2) → (∀ x, ‖b x‖ ≤ Cb * ‖e_half x‖ ^ 2) →
      Integrable (fun p : E3 × E3 => star (a p.1) * b p.2 / (dist p.1 p.2 : ℂ)) (volume.prod volume) := by
    intro a b Ca Cb ha hb hCa hCb hba hbb
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => star (a p.1) * b p.2 / (dist p.1 p.2 : ℂ)) (volume.prod volume) :=
      (((Complex.continuous_conj.comp (ha.comp continuous_fst)).mul (hb.comp continuous_snd)).measurable.div
        (Complex.continuous_ofReal.comp continuous_dist).measurable).aestronglyMeasurable
    refine (he_prod_dist.const_mul (Ca * Cb)).mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg dist_nonneg]
    calc ‖a p.1‖ * ‖b p.2‖ / dist p.1 p.2
        ≤ (Ca * ‖e_half p.1‖ ^ 2) * (Cb * ‖e_half p.2‖ ^ 2) / dist p.1 p.2 :=
          div_le_div_of_nonneg_right (mul_le_mul (hba p.1) (hbb p.2) (norm_nonneg _) (by positivity)) dist_nonneg
      _ = Ca * Cb * (‖e_half p.1‖ ^ 2 * ‖e_half p.2‖ ^ 2 / dist p.1 p.2) := by ring
  have hint_max : ∀ {a b : E3 → ℂ} {Ca Cb : ℝ}, Continuous a → Continuous b → 0 ≤ Ca → 0 ≤ Cb →
      (∀ x, ‖a x‖ ≤ Ca * ‖e_half x‖ ^ 2) → (∀ x, ‖b x‖ ≤ Cb * ‖e_half x‖ ^ 2) →
      Integrable (fun p : E3 × E3 => star (a p.1) * b p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) := by
    intro a b Ca Cb ha hb hCa hCb hba hbb
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => star (a p.1) * b p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) :=
      (((Complex.continuous_conj.comp (ha.comp continuous_fst)).mul (hb.comp continuous_snd)).measurable.div
        (Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))).measurable).aestronglyMeasurable
    refine (he_prod_max.const_mul (Ca * Cb)).mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))]
    calc ‖a p.1‖ * ‖b p.2‖ / max ‖p.1‖ ‖p.2‖
        ≤ (Ca * ‖e_half p.1‖ ^ 2) * (Cb * ‖e_half p.2‖ ^ 2) / max ‖p.1‖ ‖p.2‖ :=
          div_le_div_of_nonneg_right (mul_le_mul (hba p.1) (hbb p.2) (norm_nonneg _) (by positivity))
            (le_trans (norm_nonneg _) (le_max_left _ _))
      _ = Ca * Cb * (‖e_half p.1‖ ^ 2 * ‖e_half p.2‖ ^ 2 / max ‖p.1‖ ‖p.2‖) := by ring
  set C0 := (M0 + ‖c‖ * Cφ) * Cφ; set C1 := Mang * Cφ
  have hC0_nn : 0 ≤ C0 := by positivity
  have hC1_nn : 0 ≤ C1 := by positivity
  have htot_c : Continuous h_tot := (hh0_c.add hhang_c).congr (fun x => (htot_eq x).symm)
  have htot_b : ∀ x, ‖h_tot x‖ ≤ (C0 + C1) * ‖e_half x‖ ^ 2 := fun x => by
    rw [htot_eq x]; exact (norm_add_le _ _).trans (by linarith [hh0_b x, hhang_b x])
  have i_tot_dist := hint_dist htot_c htot_c (by positivity) (by positivity) htot_b htot_b
  have i_tot_max := hint_max htot_c htot_c (by positivity) (by positivity) htot_b htot_b
  have i_00_dist := hint_dist hh0_c hh0_c hC0_nn hC0_nn hh0_b hh0_b
  have i_01_dist := hint_dist hh0_c hhang_c hC0_nn hC1_nn hh0_b hhang_b
  have i_10_dist := hint_dist hhang_c hh0_c hC1_nn hC0_nn hhang_b hh0_b
  have i_11_dist := hint_dist hhang_c hhang_c hC1_nn hC1_nn hhang_b hhang_b
  have i_00_max := hint_max hh0_c hh0_c hC0_nn hC0_nn hh0_b hh0_b
  have i_01_max := hint_max hh0_c hhang_c hC0_nn hC1_nn hh0_b hhang_b
  have i_10_max := hint_max hhang_c hh0_c hC1_nn hC0_nn hhang_b hh0_b
  have i_11_max := hint_max hhang_c hhang_c hC1_nn hC1_nn hhang_b hhang_b
  -- Split total integral = (1/max on h0,h0) + (diff on h_ang,h_ang)!
  have hsplit_eq : (∫ x : E3, ∫ y : E3, star (g x * φ y) * (φ x * g y) / (dist x y : ℂ)) =
      (∫ x : E3, ∫ y : E3, star (h0_3d x) * h0_3d y / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) +
      (∫ x : E3, ∫ y : E3, star (h_ang x) * h_ang y * ((1 / dist x y - 1 / max ‖x‖ ‖y‖ : ℝ) : ℂ)) := by
    simp_rw [hstar_eq]
    rw [← integral_prod _ i_tot_dist]
    have hsum1 : (∫ p : E3 × E3, star (h_tot p.1) * h_tot p.2 / (dist p.1 p.2 : ℂ) ∂(volume.prod volume)) =
        (∫ p : E3 × E3, star (h_tot p.1) * h_tot p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) ∂(volume.prod volume)) +
        (∫ p : E3 × E3, star (h_tot p.1) * h_tot p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) ∂(volume.prod volume)) := by
      have hi_diff : Integrable (fun p : E3 × E3 => star (h_tot p.1) * h_tot p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) :=
        (i_tot_dist.sub i_tot_max).congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; push_cast; ring)
      rw [← integral_add i_tot_max hi_diff]
      exact integral_congr_ae (Eventually.of_forall fun p => by push_cast; ring)
    rw [hsum1]
    congr 1
    · -- First part: 1/max kills any factor with h_ang via sphAvg_int_zero!
      have hexp : ∀ p : E3 × E3, star (h_tot p.1) * h_tot p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) =
          (star (h0_3d p.1) * h0_3d p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) +
           star (h0_3d p.1) * h_ang p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) +
          (star (h_ang p.1) * h0_3d p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) +
           star (h_ang p.1) * h_ang p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) := fun p => by
        rw [htot_eq p.1, htot_eq p.2, star_add]; ring
      have h01_m : Integrable (fun p : E3 × E3 => star (h0_3d p.1) * h0_3d p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) +
          star (h0_3d p.1) * h_ang p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) := i_00_max.add i_01_max
      have h10_m : Integrable (fun p : E3 × E3 => star (h_ang p.1) * h0_3d p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) +
          star (h_ang p.1) * h_ang p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) := i_10_max.add i_11_max
      rw [integral_congr_ae (Eventually.of_forall hexp),
        integral_add h01_m h10_m, integral_add i_00_max i_01_max, integral_add i_10_max i_11_max,
        integral_prod _ i_00_max]
      have hz01 : ∫ p : E3 × E3, star (h0_3d p.1) * h_ang p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) ∂(volume.prod volume) = 0 := by
        rw [integral_prod _ i_01_max]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [i_01_max.prod_right_ae] with x hx
        have heq : (fun y : E3 => star (h0_3d x) * h_ang y / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) =
            fun y => (star (h0_3d x) * (φr ‖y‖ : ℂ) / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) * (f y - sphAvg f ‖y‖) := by
          ext y; simp only [h_ang, hφ_eq, fang]; ring
        rw [heq] at hx ⊢
        exact sphAvg_int_zero hf (fun r => star (h0_3d x) * (φr r : ℂ) / ((max ‖x‖ r : ℝ) : ℂ)) hx
      have hz10 : ∫ p : E3 × E3, star (h_ang p.1) * h0_3d p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) ∂(volume.prod volume) = 0 := by
        rw [integral_prod_symm _ i_10_max]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [i_10_max.prod_left_ae] with y hy
        have hconj : (∫ x : E3, star (h_ang x) * h0_3d y / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) =
            star (∫ x : E3, (star (h0_3d y) * (φr ‖x‖ : ℂ) / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) * (f x - sphAvg f ‖x‖)) := by
          change _ = starRingEnd ℂ _
          rw [← integral_conj]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [h_ang, hφ_eq, fang, map_mul, map_div₀, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
          ring
        have hconj_int : Integrable (fun x : E3 => (star (h0_3d y) * (φr ‖x‖ : ℂ) / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) * (f x - sphAvg f ‖x‖)) := by
          have := Complex.conjCLE.toContinuousLinearMap.integrable_comp hy
          refine this.congr (Eventually.of_forall fun x => ?_)
          simp only [Function.comp, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, h_ang, hφ_eq, fang, map_div₀, map_mul,
            Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]; ring
        rw [hconj, sphAvg_int_zero hf (fun r => star (h0_3d y) * (φr r : ℂ) / ((max r ‖y‖ : ℝ) : ℂ)) hconj_int, star_zero]; rfl
      have hz11 : ∫ p : E3 × E3, star (h_ang p.1) * h_ang p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) ∂(volume.prod volume) = 0 := by
        rw [integral_prod _ i_11_max]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [i_11_max.prod_right_ae] with x hx
        have heq : (fun y : E3 => star (h_ang x) * h_ang y / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) =
            fun y => (star (h_ang x) * (φr ‖y‖ : ℂ) / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) * (f y - sphAvg f ‖y‖) := by
          ext y; simp only [h_ang, hφ_eq, fang]; ring
        rw [heq] at hx ⊢
        exact sphAvg_int_zero hf (fun r => star (h_ang x) * (φr r : ℂ) / ((max ‖x‖ r : ℝ) : ℂ)) hx
      rw [hz01, hz10, hz11]; ring
    · -- Second part: (1/dist - 1/max) kills any factor with h0_3d via newton_complex!
      have idiff_00 : Integrable (fun p : E3 × E3 => star (h0_3d p.1) * h0_3d p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) :=
        (i_00_dist.sub i_00_max).congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; push_cast; ring)
      have idiff_01 : Integrable (fun p : E3 × E3 => star (h0_3d p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) :=
        (i_01_dist.sub i_01_max).congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; push_cast; ring)
      have idiff_10 : Integrable (fun p : E3 × E3 => star (h_ang p.1) * h0_3d p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) :=
        (i_10_dist.sub i_10_max).congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; push_cast; ring)
      have idiff_11 : Integrable (fun p : E3 × E3 => star (h_ang p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) :=
        (i_11_dist.sub i_11_max).congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; push_cast; ring)
      have hexp : ∀ p : E3 × E3, star (h_tot p.1) * h_tot p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) =
          (star (h0_3d p.1) * h0_3d p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) +
           star (h0_3d p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) +
          (star (h_ang p.1) * h0_3d p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) +
           star (h_ang p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) := fun p => by
        rw [htot_eq p.1, htot_eq p.2, star_add]; ring
      have hd01_m : Integrable (fun p : E3 × E3 => star (h0_3d p.1) * h0_3d p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) +
          star (h0_3d p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) := idiff_00.add idiff_01
      have hd10_m : Integrable (fun p : E3 × E3 => star (h_ang p.1) * h0_3d p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) +
          star (h_ang p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) := idiff_10.add idiff_11
      rw [integral_congr_ae (Eventually.of_forall hexp),
        integral_add hd01_m hd10_m, integral_add idiff_00 idiff_01, integral_add idiff_10 idiff_11,
        integral_prod _ idiff_11]
      have hz_right : ∀ (a : E3 → ℂ) (ha_d : Integrable (fun p : E3 × E3 => star (a p.1) * h0_3d p.2 / (dist p.1 p.2 : ℂ)) (volume.prod volume))
          (ha_m : Integrable (fun p : E3 × E3 => star (a p.1) * h0_3d p.2 / ((max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume)),
          ∫ p : E3 × E3, star (a p.1) * h0_3d p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) ∂(volume.prod volume) = 0 := by
        intro a ha_d ha_m
        have hid : Integrable (fun p : E3 × E3 => star (a p.1) * h0_3d p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) :=
          (ha_d.sub ha_m).congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; push_cast; ring)
        rw [integral_prod _ hid]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ne0_ae, ha_d.prod_right_ae, ha_m.prod_right_ae] with x hx hd hm
        by_cases hax : a x = 0
        · simp [hax, Pi.zero_apply]
        · have hne : star (a x) ≠ 0 := by simpa using hax
          have hd' : Integrable (fun y : E3 => h0 ‖y‖ / (dist x y : ℂ)) :=
            (hd.const_mul (star (a x))⁻¹).congr (Eventually.of_forall fun y => by
              simp only [h0_3d]; rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul])
          have hm' : Integrable (fun y : E3 => h0 ‖y‖ / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) :=
            (hm.const_mul (star (a x))⁻¹).congr (Eventually.of_forall fun y => by
              simp only [h0_3d]; rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul])
          have heq : (fun y : E3 => star (a x) * h0_3d y * ((1 / dist x y - 1 / max ‖x‖ ‖y‖ : ℝ) : ℂ)) =
              fun y => star (a x) * (h0 ‖y‖ * ((1 / dist x y - 1 / max ‖x‖ ‖y‖ : ℝ) : ℂ)) := by ext y; simp only [h0_3d]; ring
          rw [heq, integral_const_mul, newton_complex hx hd' hm', mul_zero]; rfl
      have hz00 := hz_right h0_3d i_00_dist i_00_max
      have hz10 := hz_right h_ang i_10_dist i_10_max
      have hz01 : ∫ p : E3 × E3, star (h0_3d p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) ∂(volume.prod volume) = 0 := by
        rw [integral_prod_symm _ idiff_01]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ne0_ae, i_01_dist.prod_left_ae, i_01_max.prod_left_ae] with y hy hd hm
        by_cases hay : h_ang y = 0
        · simp [hay, Pi.zero_apply]
        · have hd' : Integrable (fun x : E3 => star (h0 ‖x‖) / (dist y x : ℂ)) :=
            (hd.const_mul (h_ang y)⁻¹).congr (Eventually.of_forall fun x => by
              simp only [h0_3d]; rw [dist_comm]; field_simp [hay])
          have hm' : Integrable (fun x : E3 => star (h0 ‖x‖) / ((max ‖y‖ ‖x‖ : ℝ) : ℂ)) :=
            (hm.const_mul (h_ang y)⁻¹).congr (Eventually.of_forall fun x => by
              simp only [h0_3d]; rw [max_comm]; field_simp [hay])
          have heq : (fun x : E3 => star (h0_3d x) * h_ang y * ((1 / dist x y - 1 / max ‖x‖ ‖y‖ : ℝ) : ℂ)) =
              fun x => h_ang y * (star (h0 ‖x‖) * ((1 / dist y x - 1 / max ‖y‖ ‖x‖ : ℝ) : ℂ)) := by
            ext x; simp only [h0_3d, dist_comm, max_comm]; ring
          rw [heq, integral_const_mul, newton_complex (h := fun r => star (h0 r)) hy hd' hm', mul_zero]; rfl
      rw [hz00, hz01, hz10]; ring
  rw [hsplit_eq, Complex.add_re]
  refine add_le_add ?_ ?_
  · -- Bound the radial part using radial_ibp_bound + c_rad_bound!
    have hrad_eq : (∫ x : E3, ∫ y : E3, star (h0_3d x) * h0_3d y / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) =
        ∫ r in Set.Ioi (0 : ℝ), ∫ s in Set.Ioi (0 : ℝ),
          star (((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * g0 r) *
          (((4 * π * s ^ 2 * φr s : ℝ) : ℂ) * g0 s) / ((max r s : ℝ) : ℂ) := by
      have hint_rad_c : ∀ (u : ℝ → ℂ), Integrable (fun x : E3 => u ‖x‖) →
          ∫ x : E3, u ‖x‖ = ∫ r in Set.Ioi (0 : ℝ), ((4 * π * r ^ 2 : ℝ) : ℂ) * u r := by
        intro u hu
        have hre : Integrable (fun x : E3 => (u ‖x‖).re) := Complex.reCLM.integrable_comp hu
        have him : Integrable (fun x : E3 => (u ‖x‖).im) := Complex.imCLM.integrable_comp hu
        have hre_on : IntegrableOn (fun r => r ^ 2 * (u r).re) (Set.Ioi 0) := (int_radial_on (fun r => (u r).re)).mp hre
        have him_on : IntegrableOn (fun r => r ^ 2 * (u r).im) (Set.Ioi 0) := (int_radial_on (fun r => (u r).im)).mp him
        have hu_on : IntegrableOn (fun r => ((4 * π * r ^ 2 : ℝ) : ℂ) * u r) (Set.Ioi 0) := by
          have heq : (fun r => ((4 * π * r ^ 2 : ℝ) : ℂ) * u r) =
              fun r => ((4 * π * (r ^ 2 * (u r).re) : ℝ) : ℂ) + ((4 * π * (r ^ 2 * (u r).im) : ℝ) : ℂ) * Complex.I := by
            ext r; apply Complex.ext <;> simp <;> ring
          rw [heq]
          exact (Complex.ofRealCLM.integrable_comp (hre_on.const_mul (4 * π))).add
            ((Complex.ofRealCLM.integrable_comp (him_on.const_mul (4 * π))).mul_const Complex.I)
        apply Complex.ext
        · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hu,
            ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hu_on]
          simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
          rw [int_radial (fun r => (u r).re), ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
        · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hu,
            ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hu_on]
          simp only [Complex.imCLM_apply, Complex.im_ofReal_mul]
          rw [int_radial (fun r => (u r).im), ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
      have hinner_eq : ∀ᵐ x : E3, (∫ y : E3, star (h0_3d x) * h0_3d y / ((max ‖x‖ ‖y‖ : ℝ) : ℂ)) =
          ∫ s in Set.Ioi (0 : ℝ), ((4 * π * s ^ 2 : ℝ) : ℂ) * (star (h0 ‖x‖) * h0 s / ((max ‖x‖ s : ℝ) : ℂ)) := by
        filter_upwards [i_00_max.prod_right_ae] with x hx
        exact hint_rad_c (fun r => star (h0 ‖x‖) * h0 r / ((max ‖x‖ r : ℝ) : ℂ)) hx
      rw [integral_congr_ae hinner_eq]
      have hout_int : Integrable (fun x : E3 => (fun r => ∫ s in Set.Ioi (0 : ℝ),
          ((4 * π * s ^ 2 : ℝ) : ℂ) * (star (h0 r) * h0 s / ((max r s : ℝ) : ℂ))) ‖x‖) :=
        i_00_max.integral_prod_left.congr hinner_eq
      rw [hint_rad_c (fun r => ∫ s in Set.Ioi (0 : ℝ), ((4 * π * s ^ 2 : ℝ) : ℂ) * (star (h0 r) * h0 s / ((max r s : ℝ) : ℂ))) hout_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      simp only [h0, star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hrad_eq]
    have hcrad := c_rad_bound hz hn hRq l1 l3 h10 hs hBR_nn hIL_q hIR_q
    have hG_int : IntegrableOn (fun r => 4 * π * r * ‖g0 r‖ ^ 2) (Set.Ioi 0) := by
      have h1 : IntegrableOn (fun r => r * ‖sphAvg f r‖ ^ 2) (Set.Ioi 0) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi hR0.le, integrableOn_union]
        exact ⟨((continuous_id.mul (hF0_c.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
          (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le]) measurableSet_Ioi⟩
      have h2 : IntegrableOn (fun r => r * φr r ^ 2) (Set.Ioi 0) := by
        refine ((pe_int hzz (0 :: P2 P)).1.const_mul (s ^ 2)).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
        simp only [φr, mul_pow, pe_X, ← pe_mul, P2]; ring
      have hc_g0 : Continuous (fun r => 4 * π * r * ‖g0 r‖ ^ 2) := by
        have hg0_c : Continuous g0 := hF0_c.sub (continuous_const.mul (Complex.continuous_ofReal.comp hφr_c))
        exact (continuous_const.mul continuous_id).mul (hg0_c.norm.pow 2)
      refine (((h1.const_mul (8 * π)).add (h2.const_mul (8 * π * ‖c‖ ^ 2)))).mono' hc_g0.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖g0 r‖ ^ 2 ≤ 2 * ‖sphAvg f r‖ ^ 2 + 2 * ‖c‖ ^ 2 * φr r ^ 2 := by
        have h1' : ‖sphAvg f r - c * (φr r : ℂ)‖ ≤ ‖sphAvg f r‖ + ‖c‖ * |φr r| := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2' := pow_le_pow_left₀ (norm_nonneg _) h1' 2
        nlinarith only [h2', sq_nonneg (‖sphAvg f r‖ - ‖c‖ * |φr r|), sq_abs (φr r)]
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * π * r)
      simp only [Pi.add_apply]; linarith only [hm]
    have hφ_s3 : IntegrableOn (fun r => 4 * π * r ^ 3 * φr r ^ 2) (Set.Ioi 0) := by
      refine ((pe_int hzz (0 :: 0 :: 0 :: P2 P)).1.const_mul (4 * π * s ^ 2)).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
      simp only [φr, mul_pow, pe_X, ← pe_mul, P2]; ring
    have horth : ∫ r in Set.Ioi (0 : ℝ), ((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * g0 r = 0 := by
      have h1 := (sph_pyth_smooth hf hcs).2.2 (fun r => (φr r : ℂ)) (Complex.continuous_ofReal.comp hφr_c)
        (((phi_H s hz P).1.star.integrable_mul (hf.continuous.memLp_of_hasCompactSupport (p := 2) hcs)).congr
          (Eventually.of_forall fun x => by change star (φ x) * f x = _; rw [hφ_eq x, Complex.star_def, Complex.conj_ofReal]))
      have hc_eq : c = 4 * π * ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * ((φr r : ℂ) * sphAvg f r) := by
        have := h1.2
        rw [← this]; unfold c inner2
        exact integral_congr_ae (Eventually.of_forall fun x => by simp [hφ_eq, Complex.star_def, Complex.conj_ofReal])
      have hnorm_phi : 4 * π * ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * ((φr r : ℂ) * (φr r : ℂ)) = 1 := by
        have h1' : ∫ x : E3, ‖φ x‖ ^ 2 = 1 := by
          simp_rw [φ, phi_sq]; rw [integral_const_mul, (int0 _ hzz).2]
          change s ^ 2 * (4 * π * (nu z P : ℝ)) = 1
          rw [show s ^ 2 * (4 * π * (nu z P : ℝ)) = (4 * π * s ^ 2) * (nu z P : ℝ) by ring, hs]
          have hnR : (nu z P : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          field_simp [hnR]
        rw [← Complex.ofReal_one, ← h1', show (fun x : E3 => ‖φ x‖ ^ 2) = fun x => φr ‖x‖ ^ 2 by
          ext x; rw [hφ_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs], int_radial (fun r => φr r ^ 2)]
        push_cast; rw [← integral_complex_ofReal]; congr 1
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by push_cast; ring
      have hi1 : IntegrableOn (fun r => ((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * sphAvg f r) (Set.Ioi 0) := by
        have hc : Continuous (fun r => ((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * sphAvg f r) :=
          (Complex.continuous_ofReal.comp (by fun_prop)).mul hF0_c
        rw [← Set.Ioc_union_Ioi_eq_Ioi hR0.le, integrableOn_union]
        exact ⟨(hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
          (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le]) measurableSet_Ioi⟩
      have hi2 : IntegrableOn (fun r => c * (((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * (φr r : ℂ))) (Set.Ioi 0) := by
        have hsq_on : IntegrableOn (fun r => 4 * π * r ^ 2 * φr r ^ 2) (Set.Ioi 0) := by
          refine ((pe_int hzz (0 :: 0 :: P2 P)).1.const_mul (4 * π * s ^ 2)).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
          simp only [φr, mul_pow, pe_X, ← pe_mul, P2]; ring
        exact ((Complex.ofRealCLM.integrable_comp hsq_on).const_mul c).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => by
          simp only [Function.comp, Complex.ofRealCLM_apply]; push_cast; ring)
      have hrew : (fun r => ((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * g0 r) =
          fun r => ((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * sphAvg f r - c * (((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * (φr r : ℂ)) := by
        ext r; simp only [g0, φr]; ring
      rw [hrew, integral_sub hi1 hi2]
      have e1 : ∫ r in Set.Ioi (0 : ℝ), ((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * sphAvg f r = c := by
        rw [hc_eq, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by push_cast; ring
      have e2 : ∫ r in Set.Ioi (0 : ℝ), c * (((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * (φr r : ℂ)) = c := by
        rw [integral_const_mul, show (∫ r in Set.Ioi (0 : ℝ), ((4 * π * r ^ 2 * φr r : ℝ) : ℂ) * (φr r : ℂ)) =
            4 * π * ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * ((φr r : ℂ) * (φr r : ℂ)) by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by push_cast; ring,
          hnorm_phi, mul_one]
      rw [e1, e2, sub_self]
    have hg0_c : Continuous g0 := hF0_c.sub (continuous_const.mul (Complex.continuous_ofReal.comp hφr_c))
    have hribp := radial_ibp_bound hR_pos hφr_c hg0_c ⟨Cφ, (z : ℝ) / 2, hCφ, by positivity, hφ_ub⟩
      ⟨M0 + ‖c‖ * Cφ, by positivity, hg0_b⟩ hG_int hφ_s3 horth hcrad.1 hcrad.2
    refine hribp.trans (le_of_eq ?_)
    apply congrArg ((C_rad : ℝ) * ·)
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  · -- Bound the angular part using AM-GM + symmetry + c_ang_bound!
    have h1r_fang : Integrable (fun x : E3 => ‖fang x‖ ^ 2 / ‖x‖) := by
      have hi_f0_att : Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖sphAvg f ‖x‖‖ ^ 2) volume := by
        rw [show (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖sphAvg f ‖x‖‖ ^ 2) = fun x => (fun r => (1 : ℝ) / r * ‖sphAvg f r‖ ^ 2) ‖x‖ from rfl,
          int_radial_on (fun r => (1 : ℝ) / r * ‖sphAvg f r‖ ^ 2), ← Set.Ioc_union_Ioi_eq_Ioi hR0.le, integrableOn_union]
        refine ⟨?_, (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le]) measurableSet_Ioi⟩
        have hc : Continuous (fun r : ℝ => r * ‖sphAvg f r‖ ^ 2) := continuous_id.mul (hF0_c.norm.pow 2)
        exact ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).congr_fun
          (fun r hr => by field_simp [hr.1.ne']) measurableSet_Ioc
      have hi_f_att : Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) volume := by
        obtain ⟨Rf, hRf⟩ := hcs.isBounded.subset_ball (0 : E3)
        obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hcs
        have hdom : Integrable (fun x : E3 => (fun r => (max Mf 0) ^ 2 * (if r < max Rf 1 then (1 : ℝ) / r else 0)) ‖x‖) := by
          rw [int_radial_on (fun r => (max Mf 0) ^ 2 * (if r < max Rf 1 then (1 : ℝ) / r else 0))]
          have hsub : Set.Ioi (0 : ℝ) = Set.Ioo 0 (max Rf 1) ∪ Set.Ici (max Rf 1) := by
            ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
            exact ⟨fun hr => (lt_or_ge r (max Rf 1)).imp (fun h => ⟨hr, h⟩) id,
              fun h => h.elim And.left (lt_of_lt_of_le (by positivity))⟩
          rw [hsub, integrableOn_union]
          refine ⟨?_, (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [not_lt.mpr (Set.mem_Ici.mp hr)]) measurableSet_Ici⟩
          have hc1 : Continuous (fun r : ℝ => (max Mf 0) ^ 2 * r) := by fun_prop
          exact ((hc1.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
            (fun r hr => by dsimp only; rw [if_pos hr.2]; field_simp [hr.1.ne']) measurableSet_Ioo
        refine hdom.mono' ((measurable_const.div measurable_norm).mul (hf.continuous.norm.pow 2).measurable).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        by_cases hx : ‖x‖ < max Rf 1
        · dsimp only; rw [if_pos hx]
          have hle : ‖f x‖ ^ 2 ≤ (max Mf 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((hMf x).trans (le_max_left _ _)) 2
          have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (1 : ℝ) / ‖x‖); linarith only [hm]
        · dsimp only; rw [if_neg hx, mul_zero]
          have h0 : f x = 0 := by
            by_contra hne
            have hm := hRf (subset_tsupport f (Function.mem_support.mpr hne))
            rw [Metric.mem_ball, dist_zero_right] at hm
            exact hx (lt_of_lt_of_le hm (le_max_left _ _))
          simp [h0]
      refine (((hi_f_att.const_mul 2).add (hi_f0_att.const_mul 2)).mono'
        ((hfang_c.norm.pow 2).measurable.div measurable_norm).aestronglyMeasurable (Eventually.of_forall fun x => ?_))
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖fang x‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖sphAvg f ‖x‖‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f x) (sphAvg f ‖x‖)) 2
        nlinarith only [h1, sq_nonneg (‖f x‖ - ‖sphAvg f ‖x‖‖)]
      have hdiv := div_le_div_of_nonneg_right hsq (norm_nonneg x)
      have heq : (2 * ‖f x‖ ^ 2 + 2 * ‖sphAvg f ‖x‖‖ ^ 2) / ‖x‖ =
          2 * ((1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) + 2 * ((1 : ℝ) / ‖x‖ * ‖sphAvg f ‖x‖‖ ^ 2) := by ring
      simp only [Pi.add_apply]; linarith only [hdiv, heq]
    have hre_le : (∫ x : E3, ∫ y : E3, star (h_ang x) * h_ang y * ((1 / dist x y - 1 / max ‖x‖ ‖y‖ : ℝ) : ℂ)).re ≤
        ∫ p : E3 × E3, ‖h_ang p.1‖ * ‖h_ang p.2‖ * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖| ∂(volume.prod volume) := by
      have hid11 : Integrable (fun p : E3 × E3 => star (h_ang p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) :=
        (i_11_dist.sub i_11_max).congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; push_cast; ring)
      rw [← integral_prod _ hid11]
      calc (∫ p : E3 × E3, star (h_ang p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) ∂(volume.prod volume)).re
          ≤ ‖∫ p : E3 × E3, star (h_ang p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ) ∂(volume.prod volume)‖ := Complex.re_le_norm _
        _ ≤ ∫ p : E3 × E3, ‖star (h_ang p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)‖ ∂(volume.prod volume) := norm_integral_le_integral_norm _
        _ = _ := integral_congr_ae (Eventually.of_forall fun p => by
            dsimp only; rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs])
    have hi_amgm : Integrable (fun p : E3 × E3 => ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖|) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖|) (volume.prod volume) := by
        have hm1 : Continuous (fun p : E3 × E3 => ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2) :=
          ((hfang_c.comp continuous_fst).norm.pow 2).mul ((Complex.continuous_ofReal.comp (hφr_c.comp continuous_norm) |>.congr (fun x => (hφ_eq x).symm) |>.comp continuous_snd).norm.pow 2)
        have hm2 : Measurable (fun p : E3 × E3 => |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖|) :=
          ((measurable_const.div continuous_dist.measurable).sub
            (measurable_const.div ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)).measurable)).abs
        exact (hm1.measurable.mul hm2).aestronglyMeasurable
      have hdom1 : Integrable (fun p : E3 × E3 => ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 / dist p.1 p.2) (volume.prod volume) := by
        obtain ⟨h1, h2, h3⟩ := phi_H s hz P
        exact coulomb_prod_integrable_sq (gv := Gr s z P) (hfang_c.memLp_of_hasCompactSupport hfang_cs) ⟨h1, h2, h3⟩
      have hdom2 : Integrable (fun p : E3 × E3 => ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 / max ‖p.1‖ ‖p.2‖) (volume.prod volume) := by
        have hm2 : AEStronglyMeasurable (fun p : E3 × E3 => ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 / max ‖p.1‖ ‖p.2‖) (volume.prod volume) := by
          have hc1 : Continuous (fun p : E3 × E3 => ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2) :=
            ((hfang_c.comp continuous_fst).norm.pow 2).mul ((Complex.continuous_ofReal.comp (hφr_c.comp continuous_norm) |>.congr (fun x => (hφ_eq x).symm) |>.comp continuous_snd).norm.pow 2)
          exact (hc1.measurable.div ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)).measurable).aestronglyMeasurable
        refine (h1r_fang.mul_prod (phi_H s hz P).1.norm.integrable_sq).mono' hm2 ?_
        have hae : ∀ᵐ p : E3 × E3 ∂(volume.prod volume), p.1 ≠ 0 :=
          Measure.quasiMeasurePreserving_fst.ae ne0_ae
        filter_upwards [hae] with p hp1
        have h1 : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (le_trans (norm_nonneg _) (le_max_left _ _)))]
        calc ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 / max ‖p.1‖ ‖p.2‖
            ≤ ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 / ‖p.1‖ := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) h1 (le_max_left _ _)
          _ = (‖fang p.1‖ ^ 2 / ‖p.1‖) * ‖φ p.2‖ ^ 2 := by ring
      refine (hdom1.add hdom2).mono' hmeas (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _))]
      have htri : |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖| ≤ 1 / dist p.1 p.2 + 1 / max ‖p.1‖ ‖p.2‖ := by
        calc _ ≤ |1 / dist p.1 p.2| + |1 / max ‖p.1‖ ‖p.2‖| := abs_sub _ _
          _ = _ := by rw [abs_of_nonneg (div_nonneg zero_le_one dist_nonneg),
              abs_of_nonneg (div_nonneg zero_le_one (le_trans (norm_nonneg _) (le_max_left _ _)))]
      calc ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖|
          ≤ ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 * (1 / dist p.1 p.2 + 1 / max ‖p.1‖ ‖p.2‖) :=
            mul_le_mul_of_nonneg_left htri (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 / dist p.1 p.2 + ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 / max ‖p.1‖ ‖p.2‖ := by ring
    have hi_swap : Integrable (fun p : E3 × E3 => ‖fang p.2‖ ^ 2 * ‖φ p.1‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖|) (volume.prod volume) := by
      have h := (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hi_amgm
      refine h.congr (Eventually.of_forall fun p => ?_)
      simp only [Function.comp, Prod.swap, dist_comm, max_comm]
    have hswap_eq : (∫ p : E3 × E3, ‖fang p.2‖ ^ 2 * ‖φ p.1‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖| ∂(volume.prod volume)) =
        ∫ p : E3 × E3, ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖| ∂(volume.prod volume) := by
      have h := (Measure.measurePreserving_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))).integral_comp
        (MeasurableEquiv.prodComm.measurableEmbedding)
        (fun p : E3 × E3 => ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖|)
      rw [← h]; refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Function.comp, Prod.swap, dist_comm, max_comm]
    have hamgm_step : (∫ p : E3 × E3, ‖h_ang p.1‖ * ‖h_ang p.2‖ * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖| ∂(volume.prod volume)) ≤
        ∫ p : E3 × E3, ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖| ∂(volume.prod volume) := by
      have hid_norm : Integrable (fun p : E3 × E3 => ‖h_ang p.1‖ * ‖h_ang p.2‖ * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖|) (volume.prod volume) := by
        have h1 : Integrable (fun p : E3 × E3 => star (h_ang p.1) * h_ang p.2 * ((1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖ : ℝ) : ℂ)) (volume.prod volume) :=
          (i_11_dist.sub i_11_max).congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; push_cast; ring)
        exact h1.norm.congr (Eventually.of_forall fun p => by
          dsimp only; rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs])
      have hsum_amgm : Integrable (fun p : E3 × E3 =>
          ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖| +
          ‖fang p.2‖ ^ 2 * ‖φ p.1‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖|) (volume.prod volume) := hi_amgm.add hi_swap
      have hle := integral_mono hid_norm (hsum_amgm.const_mul (1 / 2 : ℝ)) fun p => by
        dsimp only
        have hpt : ‖h_ang p.1‖ * ‖h_ang p.2‖ ≤ (1 / 2 : ℝ) * (‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 + ‖fang p.2‖ ^ 2 * ‖φ p.1‖ ^ 2) := by
          simp only [h_ang, norm_mul]
          nlinarith only [sq_nonneg (‖fang p.1‖ * ‖φ p.2‖ - ‖fang p.2‖ * ‖φ p.1‖)]
        have hm := mul_le_mul_of_nonneg_right hpt (abs_nonneg (1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖))
        have heq : (1 / 2 : ℝ) * (‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 + ‖fang p.2‖ ^ 2 * ‖φ p.1‖ ^ 2) * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖| =
            (1 / 2 : ℝ) * (‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖| +
              ‖fang p.2‖ ^ 2 * ‖φ p.1‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖|) := by ring
        linarith only [hm, heq]
      rw [integral_const_mul, integral_add hi_amgm hi_swap, hswap_eq] at hle
      linarith only [hle]
    have hcang_step : (∫ p : E3 × E3, ‖fang p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 * |1 / dist p.1 p.2 - 1 / max ‖p.1‖ ‖p.2‖| ∂(volume.prod volume)) ≤
        (C_ang : ℝ) * ∫ x : E3, (1 : ℝ) / ‖x‖ * ‖fang x‖ ^ 2 := by
      rw [integral_prod _ hi_amgm, ← integral_const_mul]
      have h1r_int : Integrable (fun x : E3 => (C_ang : ℝ) * ((1 : ℝ) / ‖x‖ * ‖fang x‖ ^ 2)) :=
        (h1r_fang.const_mul (C_ang : ℝ)).congr (Eventually.of_forall fun x => by ring)
      refine integral_mono_ae hi_amgm.integral_prod_left h1r_int ?_
      filter_upwards [ne0_ae] with x hx
      have heq : (∫ y : E3, ‖fang x‖ ^ 2 * ‖φ y‖ ^ 2 * |1 / dist x y - 1 / max ‖x‖ ‖y‖|) =
          ‖fang x‖ ^ 2 * ∫ y : E3, ‖φ y‖ ^ 2 * |1 / dist x y - 1 / max ‖x‖ ‖y‖| := by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
      rw [heq]
      have hcb := c_ang_bound hZ hz hn hCang l1 l3 l0 h10 hs hgrid hx
      calc ‖fang x‖ ^ 2 * ∫ y : E3, ‖φ y‖ ^ 2 * |1 / dist x y - 1 / max ‖x‖ ‖y‖|
          ≤ ‖fang x‖ ^ 2 * ((C_ang : ℝ) / ‖x‖) := mul_le_mul_of_nonneg_left hcb (sq_nonneg _)
        _ = (C_ang : ℝ) * ((1 : ℝ) / ‖x‖ * ‖fang x‖ ^ 2) := by ring
    exact (hre_le.trans hamgm_step).trans hcang_step

/-! ### Section H3-6: 2x2 Gram Bound, Smooth-to-H¹ Exchange Bound, Transfer, and Assembly -/

private lemma gram_two_bound {v1 v2 w : E3 → ℂ} (hv1 : MemLp v1 2) (hv2 : MemLp v2 2) (hw : MemLp w 2)
    {g11 g22 det_ub c1 c2 Lam : ℝ}
    (hg11 : ∫ x, ‖v1 x‖ ^ 2 = g11) (hg22 : ∫ x, ‖v2 x‖ ^ 2 = g22)
    (hg11_pos : 0 < g11)
    (hdet : g11 * g22 - ‖inner2 v1 v2‖ ^ 2 ≤ det_ub)
    (hLam1 : det_ub * c2 ≤ Lam * g11)
    (hLam2 : det_ub * c1 * c2 ≤ Lam ^ 2 + Lam * (g11 * c1 - g22 * c2))
    (hLam0 : 0 < Lam) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    c2 * ‖inner2 v2 w‖ ^ 2 - c1 * ‖inner2 v1 w‖ ^ 2 ≤ Lam * ∫ x, ‖w x‖ ^ 2 := by
  set x := inner2 v1 w; set y := inner2 v2 w; set g12 := inner2 v1 v2
  set det := g11 * g22 - ‖g12‖ ^ 2
  have hcs12 : ‖g12‖ ^ 2 ≤ g11 * g22 := by rw [← hg11, ← hg22]; exact cs hv1 hv2
  have hdet_nn : 0 ≤ det := sub_nonneg.mpr hcs12
  have hLam1' : det * c2 ≤ Lam * g11 := (mul_le_mul_of_nonneg_right hdet hc2).trans hLam1
  have hLam2' : det * c1 * c2 ≤ Lam ^ 2 + Lam * (g11 * c1 - g22 * c2) := by
    have hc12 : 0 ≤ c1 * c2 := mul_nonneg hc1 hc2; nlinarith
  let u2 : E3 → ℂ := fun t => (g11 : ℂ) * v2 t - g12 * v1 t
  have hu2_L2 : MemLp u2 2 := (hv2.const_mul _).sub (hv1.const_mul _)
  have h12_orth : inner2 v1 u2 = 0 := by
    unfold inner2 u2
    have h1 : Integrable (fun t => star (v1 t) * ((g11 : ℂ) * v2 t)) :=
      ((ip_int hv1 hv2).const_mul (g11 : ℂ)).congr (Eventually.of_forall fun t => by ring)
    have h2 : Integrable (fun t => star (v1 t) * (g12 * v1 t)) :=
      ((ip_int hv1 hv1).const_mul g12).congr (Eventually.of_forall fun t => by ring)
    have hsub : (fun t => star (v1 t) * ((g11 : ℂ) * v2 t - g12 * v1 t)) =
        fun t => star (v1 t) * ((g11 : ℂ) * v2 t) - star (v1 t) * (g12 * v1 t) := by ext t; ring
    rw [hsub, integral_sub h1 h2]
    have e1 : (∫ t, star (v1 t) * ((g11 : ℂ) * v2 t)) = (g11 : ℂ) * g12 := by
      rw [show (fun t => star (v1 t) * ((g11 : ℂ) * v2 t)) = fun t => (g11 : ℂ) * (star (v1 t) * v2 t) by ext t; ring,
        integral_const_mul]; rfl
    have e2 : (∫ t, star (v1 t) * (g12 * v1 t)) = g12 * (g11 : ℂ) := by
      rw [show (fun t => star (v1 t) * (g12 * v1 t)) = fun t => g12 * (star (v1 t) * v1 t) by ext t; ring,
        integral_const_mul]; change g12 * inner2 v1 v1 = _; rw [inner_self_mass, hg11]
    rw [e1, e2]; ring
  have hu2_norm : ∫ t, ‖u2 t‖ ^ 2 = g11 * det := by
    have hinner : inner2 u2 u2 = ((g11 * det : ℝ) : ℂ) := by
      have : inner2 u2 u2 = (g11 : ℂ) * inner2 v2 u2 - star g12 * inner2 v1 u2 := by
        unfold inner2 u2
        have h1 : Integrable (fun t => (g11 : ℂ) * (star (v2 t) * u2 t)) := (ip_int hv2 hu2_L2).const_mul _
        have h2 : Integrable (fun t => star g12 * (star (v1 t) * u2 t)) := (ip_int hv1 hu2_L2).const_mul _
        have heq : (fun t => star ((g11 : ℂ) * v2 t - g12 * v1 t) * ((g11 : ℂ) * v2 t - g12 * v1 t)) =
            fun t => (g11 : ℂ) * (star (v2 t) * u2 t) - star g12 * (star (v1 t) * u2 t) := by
          ext t; simp only [u2, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
        rw [heq, integral_sub h1 h2, integral_const_mul, integral_const_mul]
      rw [this, h12_orth, mul_zero, sub_zero]
      have hv2u2 : inner2 v2 u2 = (g11 : ℂ) * (g22 : ℂ) - g12 * star g12 := by
        unfold inner2 u2
        have h1 : Integrable (fun t => (g11 : ℂ) * (star (v2 t) * v2 t)) := (ip_int hv2 hv2).const_mul _
        have h2 : Integrable (fun t => g12 * (star (v2 t) * v1 t)) := (ip_int hv2 hv1).const_mul _
        have heq : (fun t => star (v2 t) * ((g11 : ℂ) * v2 t - g12 * v1 t)) =
            fun t => (g11 : ℂ) * (star (v2 t) * v2 t) - g12 * (star (v2 t) * v1 t) := by ext t; ring
        rw [heq, integral_sub h1 h2, integral_const_mul, integral_const_mul]
        change (g11 : ℂ) * inner2 v2 v2 - g12 * inner2 v2 v1 = _
        rw [inner_self_mass, hg22, inner_flip]
      rw [hv2u2, show g12 * star g12 = ((‖g12‖ ^ 2 : ℝ) : ℂ) by rw [mul_comm, ← square_as_product]]
      simp only [det]; push_cast; ring
    rw [inner_self_mass] at hinner; exact_mod_cast hinner
  have hu2_w : inner2 u2 w = (g11 : ℂ) * y - star g12 * x := by
    unfold inner2 u2
    have h1 : Integrable (fun t => (g11 : ℂ) * (star (v2 t) * w t)) := (ip_int hv2 hw).const_mul _
    have h2 : Integrable (fun t => star g12 * (star (v1 t) * w t)) := (ip_int hv1 hw).const_mul _
    have heq : (fun t => star ((g11 : ℂ) * v2 t - g12 * v1 t) * w t) =
        fun t => (g11 : ℂ) * (star (v2 t) * w t) - star g12 * (star (v1 t) * w t) := by
      ext t; simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [heq, integral_sub h1 h2, integral_const_mul, integral_const_mul]; rfl
  by_cases hdet0 : det = 0
  · have hu2z : inner2 u2 w = 0 := by
      have h0 : ∫ t, ‖u2 t‖ ^ 2 = 0 := by rw [hu2_norm, hdet0, mul_zero]
      have hae : u2 =ᵐ[volume] 0 := by
        have := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖u2 t‖) hu2_L2.norm.integrable_sq).mp h0
        filter_upwards [this] with t ht; simpa using ht
      change ∫ t, star (u2 t) * w t = 0
      rw [integral_congr_ae (f := fun t => star (u2 t) * w t) (g := fun _ => (0 : ℂ))
        (by filter_upwards [hae] with t ht; simp [ht])]
      exact integral_zero _ _
    have hxy : (g11 : ℂ) * y = star g12 * x := sub_eq_zero.mp (hu2_w.symm.trans hu2z)
    have hny : g11 ^ 2 * ‖y‖ ^ 2 = ‖g12‖ ^ 2 * ‖x‖ ^ 2 := by
      have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) hxy
      simpa [norm_mul, mul_pow, Complex.norm_real, abs_of_pos hg11_pos] using h
    have hg12sq : ‖g12‖ ^ 2 = g11 * g22 := by linarith
    have hyx : g11 * ‖y‖ ^ 2 = g22 * ‖x‖ ^ 2 := by rw [hg12sq] at hny; nlinarith
    have hx_b : ‖x‖ ^ 2 ≤ g11 * ∫ t, ‖w t‖ ^ 2 := by rw [← hg11]; exact cs hv1 hw
    have hquad : g11 * (c2 * ‖y‖ ^ 2 - c1 * ‖x‖ ^ 2) = (c2 * g22 - c1 * g11) * ‖x‖ ^ 2 := by nlinarith
    have hlam_ge : c2 * g22 - c1 * g11 ≤ Lam := by rw [hdet0, zero_mul, zero_mul] at hLam2'; nlinarith
    have hmul : g11 * (c2 * ‖y‖ ^ 2 - c1 * ‖x‖ ^ 2) ≤ g11 * (Lam * ∫ t, ‖w t‖ ^ 2) := by
      calc g11 * (c2 * ‖y‖ ^ 2 - c1 * ‖x‖ ^ 2) = (c2 * g22 - c1 * g11) * ‖x‖ ^ 2 := hquad
        _ ≤ Lam * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hlam_ge (sq_nonneg _)
        _ ≤ Lam * (g11 * ∫ t, ‖w t‖ ^ 2) := mul_le_mul_of_nonneg_left hx_b hLam0.le
        _ = g11 * (Lam * ∫ t, ‖w t‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul hg11_pos
  · have hdet_pos : 0 < det := lt_of_le_of_ne hdet_nn (Ne.symm hdet0)
    set a1 : ℂ := x / (g11 : ℂ); set z : ℂ := inner2 u2 w; set a2 : ℂ := z / ((g11 * det : ℝ) : ℂ)
    let rem : E3 → ℂ := fun t => w t - a1 * v1 t - a2 * u2 t
    have hrem : 0 ≤ ∫ t, ‖rem t‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hrem_eq : ∫ t, ‖rem t‖ ^ 2 = (∫ t, ‖w t‖ ^ 2) - ‖x‖ ^ 2 / g11 - ‖z‖ ^ 2 / (g11 * det) := by
      have hi_rem : MemLp rem 2 := (hw.sub (hv1.const_mul a1)).sub (hu2_L2.const_mul a2)
      have hinner : inner2 rem rem = ((∫ t, ‖w t‖ ^ 2 : ℝ) : ℂ) -
          ((‖x‖ ^ 2 / g11 : ℝ) : ℂ) - ((‖z‖ ^ 2 / (g11 * det) : ℝ) : ℂ) := by
        have hlin : ∀ f : E3 → ℂ, MemLp f 2 →
            inner2 f rem = inner2 f w - a1 * inner2 f v1 - a2 * inner2 f u2 := by
          intro f hf; change ∫ t, star (f t) * (w t - a1 * v1 t - a2 * u2 t) = _
          have h1 := ip_int hf hw; have h2 := (ip_int hf hv1).const_mul a1; have h3 := (ip_int hf hu2_L2).const_mul a2
          have h12 : Integrable (fun t => star (f t) * w t - a1 * (star (f t) * v1 t)) := h1.sub h2
          have hpt : (fun t => star (f t) * (w t - a1 * v1 t - a2 * u2 t)) =
              fun t => (star (f t) * w t - a1 * (star (f t) * v1 t)) - a2 * (star (f t) * u2 t) := by ext t; ring
          rw [hpt, integral_sub h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul]; rfl
        have hrem_l : inner2 rem rem = inner2 w rem - star a1 * inner2 v1 rem - star a2 * inner2 u2 rem := by
          change ∫ t, star (w t - a1 * v1 t - a2 * u2 t) * rem t = _
          have h1 := ip_int hw hi_rem; have h2 := (ip_int hv1 hi_rem).const_mul (star a1); have h3 := (ip_int hu2_L2 hi_rem).const_mul (star a2)
          have h12 : Integrable (fun t => star (w t) * rem t - star a1 * (star (v1 t) * rem t)) := h1.sub h2
          have hpt : (fun t => star (w t - a1 * v1 t - a2 * u2 t) * rem t) =
              fun t => (star (w t) * rem t - star a1 * (star (v1 t) * rem t)) - star a2 * (star (u2 t) * rem t) := by
            ext t; simp only [star_sub, star_mul]; ring
          rw [hpt, integral_sub h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul]; rfl
        have hv1_rem : inner2 v1 rem = 0 := by
          rw [hlin v1 hv1, h12_orth, mul_zero, sub_zero, inner_self_mass, hg11]
          have hgC : (g11 : ℂ) ≠ 0 := by exact_mod_cast hg11_pos.ne'
          simp only [a1, x]; field_simp [hgC]; ring
        have hu2_rem : inner2 u2 rem = 0 := by
          rw [hlin u2 hu2_L2, inner_flip v1 u2, h12_orth, star_zero, mul_zero, sub_zero, inner_self_mass, hu2_norm]
          have hgdC : ((g11 * det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hg11_pos hdet_pos).ne'
          simp only [a2, z]; field_simp [hgdC]; ring
        rw [hrem_l, hv1_rem, hu2_rem, mul_zero, mul_zero, sub_zero, sub_zero, hlin w hw,
          inner_self_mass, inner_flip v1 w, inner_flip u2 w]
        have hgC : (g11 : ℂ) ≠ 0 := by exact_mod_cast hg11_pos.ne'
        have hgdC : ((g11 * det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hg11_pos hdet_pos).ne'
        simp only [a1, a2, x, z, Complex.ofReal_div, square_as_product]; field_simp [hgC, hgdC]
      rw [inner_self_mass] at hinner; exact_mod_cast hinner
    have hbessel : g11 * det * (‖x‖ ^ 2 / g11 + ‖z‖ ^ 2 / (g11 * det)) ≤ g11 * det * ∫ t, ‖w t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hg11_pos hdet_pos).le
    have hkey : det * ‖x‖ ^ 2 + ‖z‖ ^ 2 ≤ g11 * det * ∫ t, ‖w t‖ ^ 2 := by
      have h1 : g11 * det * (‖x‖ ^ 2 / g11 + ‖z‖ ^ 2 / (g11 * det)) = det * ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
        field_simp [hg11_pos.ne', hdet_pos.ne']
      linarith
    have hnormz : ‖z‖ ^ 2 = g11 ^ 2 * ‖y‖ ^ 2 - 2 * g11 * (star g12 * x * star y).re + ‖g12‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [show z = (g11 : ℂ) * y - star g12 * x from hu2_w]
      have hre_id : ((2 * (star g12 * x * star y).re : ℝ) : ℂ) = star g12 * x * star y + star (star g12 * x * star y) := by
        rw [Complex.star_def, Complex.add_conj]
      apply Complex.ofReal_injective
      have h2re : ((2 * g11 * (star g12 * x * star y).re : ℝ) : ℂ) = (g11 : ℂ) * (star g12 * x * star y + star (star g12 * x * star y)) := by
        rw [show 2 * g11 * (star g12 * x * star y).re = g11 * (2 * (star g12 * x * star y).re) by ring,
          Complex.ofReal_mul, hre_id]
      rw [Complex.ofReal_add, Complex.ofReal_sub, h2re, Complex.ofReal_mul, Complex.ofReal_mul,
        square_as_product, square_as_product, square_as_product, square_as_product, Complex.ofReal_pow]
      simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]; ring
    have hdiff : Lam * (det * ‖x‖ ^ 2 + ‖z‖ ^ 2) - g11 * det * (c2 * ‖y‖ ^ 2 - c1 * ‖x‖ ^ 2) =
        g11 * ((Lam * g22 + det * c1) * ‖x‖ ^ 2 - 2 * Lam * (star g12 * x * star y).re +
          (Lam * g11 - det * c2) * ‖y‖ ^ 2) := by rw [hnormz]; simp only [det]; ring
    have hquad_nn : 0 ≤ (Lam * g22 + det * c1) * ‖x‖ ^ 2 - 2 * Lam * (star g12 * x * star y).re +
        (Lam * g11 - det * c2) * ‖y‖ ^ 2 := by
      have hre : (star g12 * x * star y).re ≤ ‖g12‖ * ‖x‖ * ‖y‖ := by
        calc (star g12 * x * star y).re ≤ ‖star g12 * x * star y‖ := Complex.re_le_norm _
          _ = ‖g12‖ * ‖x‖ * ‖y‖ := by simp
      have hA : 0 ≤ Lam * g11 - det * c2 := by linarith
      have hB : 0 ≤ Lam * g22 + det * c1 := by
        have hg22_nn : 0 ≤ g22 := by rw [← hg22]; exact integral_nonneg fun _ => sq_nonneg _
        positivity
      have hdisc : (Lam * ‖g12‖) ^ 2 ≤ (Lam * g22 + det * c1) * (Lam * g11 - det * c2) := by
        have hfac : (Lam * g22 + det * c1) * (Lam * g11 - det * c2) - (Lam * ‖g12‖) ^ 2 =
            det * (Lam ^ 2 + Lam * (g11 * c1 - g22 * c2) - det * c1 * c2) := by simp only [det]; ring
        have : 0 ≤ det * (Lam ^ 2 + Lam * (g11 * c1 - g22 * c2) - det * c1 * c2) := mul_nonneg hdet_nn (by linarith)
        linarith
      by_cases hA0 : Lam * g11 - det * c2 = 0
      · have hL0 : Lam * ‖g12‖ = 0 := by
          have hsq0 : (Lam * ‖g12‖) ^ 2 ≤ 0 := by rw [hA0, mul_zero] at hdisc; exact hdisc
          exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
        have hmul0 : Lam * (star g12 * x * star y).re ≤ 0 := by
          have h1 := mul_le_mul_of_nonneg_left hre hLam0.le
          have h2 : Lam * (‖g12‖ * ‖x‖ * ‖y‖) = (Lam * ‖g12‖) * (‖x‖ * ‖y‖) := by ring
          rw [h2, hL0, zero_mul] at h1; exact h1
        rw [hA0, zero_mul, add_zero]
        nlinarith only [hB, sq_nonneg ‖x‖, hmul0]
      · have hAp : 0 < Lam * g11 - det * c2 := lt_of_le_of_ne hA (Ne.symm hA0)
        have hmul : 0 ≤ (Lam * g11 - det * c2) *
            ((Lam * g22 + det * c1) * ‖x‖ ^ 2 - 2 * Lam * (‖g12‖ * ‖x‖ * ‖y‖) +
              (Lam * g11 - det * c2) * ‖y‖ ^ 2) := by
          nlinarith only [hdisc, sq_nonneg ((Lam * g11 - det * c2) * ‖y‖ - Lam * ‖g12‖ * ‖x‖), sq_nonneg ‖x‖]
        have hmid := nonneg_of_mul_nonneg_right hmul hAp
        have h1 := mul_le_mul_of_nonneg_left hre hLam0.le; linarith only [hmid, h1]
    have hmul_le : g11 * det * (c2 * ‖y‖ ^ 2 - c1 * ‖x‖ ^ 2) ≤ g11 * det * (Lam * ∫ t, ‖w t‖ ^ 2) := by
      have h1 : 0 ≤ Lam * (det * ‖x‖ ^ 2 + ‖z‖ ^ 2) - g11 * det * (c2 * ‖y‖ ^ 2 - c1 * ‖x‖ ^ 2) := by
        rw [hdiff]; exact mul_nonneg hg11_pos.le hquad_nn
      have h2 := mul_le_mul_of_nonneg_left hkey hLam0.le; linarith
    exact le_of_mul_le_mul_left hmul_le (mul_pos hg11_pos hdet_pos)

/-- Helper: Cauchy-Schwarz upper bound on exchange quadratic form via coulomb_grad_bound. -/
private lemma exchange_le_grad_norm {w f : E3 → ℂ} (hw : HS w) (hf : HS f) :
    (∫ x : E3, ∫ y : E3, star (f x * w y) * (w x * f y) / (dist x y : ℂ)).re ≤
      Real.sqrt (dirichlet w) * Real.sqrt (∫ y : E3, ‖w y‖ ^ 2) * ∫ x : E3, ‖f x‖ ^ 2 := by
  have hi : Integrable (fun p : E3 × E3 => star (f p.1 * w p.2) * (w p.1 * f p.2) / (dist p.1 p.2 : ℂ)) (volume.prod volume) := by
    have h1 := hpairint f w hf hw
    have h2 := hpairint w f hw hf
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => star (f p.1 * w p.2) * (w p.1 * f p.2) / (dist p.1 p.2 : ℂ)) (volume.prod volume) := by
      have m1 := (hf.1.aestronglyMeasurable.comp_fst.mul hw.1.aestronglyMeasurable.comp_snd).star
      have m2 := hw.1.aestronglyMeasurable.comp_fst.mul hf.1.aestronglyMeasurable.comp_snd
      have hinv : AEStronglyMeasurable (fun p : E3 × E3 => (dist p.1 p.2 : ℂ)⁻¹) (volume.prod volume) :=
        (Complex.continuous_ofReal.comp (continuous_dist (α := E3))).measurable.inv.aestronglyMeasurable
      exact ((m1.mul m2).mul hinv).congr (Eventually.of_forall fun p => (div_eq_mul_inv _ _).symm)
    refine ((h1.add h2).const_mul (1 / 2 : ℝ)).mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_div, norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg dist_nonneg]
    have hpt : ‖f p.1‖ * ‖w p.2‖ * (‖w p.1‖ * ‖f p.2‖) ≤ (1 / 2 : ℝ) * (‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 + ‖w p.1‖ ^ 2 * ‖f p.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖f p.1‖ * ‖w p.2‖ - ‖w p.1‖ * ‖f p.2‖)]
    have := div_le_div_of_nonneg_right hpt (dist_nonneg (x := p.1) (y := p.2))
    simp only [Pi.add_apply]
    linarith [show (1 / 2 : ℝ) * (‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 + ‖w p.1‖ ^ 2 * ‖f p.2‖ ^ 2) / dist p.1 p.2 =
        (1 / 2 : ℝ) * (‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 / dist p.1 p.2 + ‖w p.1‖ ^ 2 * ‖f p.2‖ ^ 2 / dist p.1 p.2) by ring]
  have hswap : ∫ p : E3 × E3, ‖w p.1‖ ^ 2 * ‖f p.2‖ ^ 2 / dist p.1 p.2 ∂(volume.prod volume) =
      ∫ p : E3 × E3, ‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 / dist p.1 p.2 ∂(volume.prod volume) := by
    have h := (Measure.measurePreserving_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))).integral_comp
      (MeasurableEquiv.prodComm.measurableEmbedding)
      (fun p : E3 × E3 => ‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 / dist p.1 p.2)
    rw [← h]; exact integral_congr_ae (Eventually.of_forall fun p => by simp [Prod.swap, dist_comm, mul_comm])
  have hle1 : (∫ x : E3, ∫ y : E3, star (f x * w y) * (w x * f y) / (dist x y : ℂ)).re ≤
      ∫ p : E3 × E3, ‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 / dist p.1 p.2 ∂(volume.prod volume) := by
    rw [← integral_prod _ hi]
    have h1 : (∫ p : E3 × E3, star (f p.1 * w p.2) * (w p.1 * f p.2) / (dist p.1 p.2 : ℂ) ∂(volume.prod volume)).re ≤
        ∫ p : E3 × E3, ‖star (f p.1 * w p.2) * (w p.1 * f p.2) / (dist p.1 p.2 : ℂ)‖ ∂(volume.prod volume) :=
      (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)
    have h2 : ∫ p : E3 × E3, ‖star (f p.1 * w p.2) * (w p.1 * f p.2) / (dist p.1 p.2 : ℂ)‖ ∂(volume.prod volume) ≤
        (1 / 2 : ℝ) * ((∫ p : E3 × E3, ‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 / dist p.1 p.2 ∂(volume.prod volume)) +
          ∫ p : E3 × E3, ‖w p.1‖ ^ 2 * ‖f p.2‖ ^ 2 / dist p.1 p.2 ∂(volume.prod volume)) := by
      have hsum_fw : Integrable (fun p : E3 × E3 => ‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 / dist p.1 p.2 +
          ‖w p.1‖ ^ 2 * ‖f p.2‖ ^ 2 / dist p.1 p.2) (volume.prod volume) := (hpairint f w hf hw).add (hpairint w f hw hf)
      rw [← integral_add (hpairint f w hf hw) (hpairint w f hw hf), ← integral_const_mul]
      refine integral_mono hi.norm (hsum_fw.const_mul (1 / 2 : ℝ)) fun p => ?_
      dsimp only
      rw [norm_div, norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg dist_nonneg]
      have hpt : ‖f p.1‖ * ‖w p.2‖ * (‖w p.1‖ * ‖f p.2‖) ≤ (1 / 2 : ℝ) * (‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 + ‖w p.1‖ ^ 2 * ‖f p.2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖f p.1‖ * ‖w p.2‖ - ‖w p.1‖ * ‖f p.2‖)]
      have := div_le_div_of_nonneg_right hpt (dist_nonneg (x := p.1) (y := p.2))
      linarith [show (1 / 2 : ℝ) * (‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 + ‖w p.1‖ ^ 2 * ‖f p.2‖ ^ 2) / dist p.1 p.2 =
          (1 / 2 : ℝ) * (‖f p.1‖ ^ 2 * ‖w p.2‖ ^ 2 / dist p.1 p.2 + ‖w p.1‖ ^ 2 * ‖f p.2‖ ^ 2 / dist p.1 p.2) by ring]
    rw [hswap] at h2; linarith
  obtain ⟨hwm, gw, hgw, hww⟩ := hw
  have hdirw : dirichlet w = ∑ a : Fin 3, ∫ y : E3, ‖gw a y‖ ^ 2 := by
    rw [he_dir hwm hgw hww]; simp_rw [inner_self_mass, Complex.ofReal_re]
  refine hle1.trans ?_
  rw [integral_prod _ (hpairint f w hf ⟨hwm, gw, hgw, hww⟩), ← integral_const_mul]
  refine integral_mono (hpairint f w hf ⟨hwm, gw, hgw, hww⟩).integral_prod_left (hf.1.norm.integrable_sq.const_mul _) fun x => ?_
  have heq : (∫ y : E3, ‖f x‖ ^ 2 * ‖w y‖ ^ 2 / dist x y) = ‖f x‖ ^ 2 * ∫ y : E3, ‖w y‖ ^ 2 / ‖y - x‖ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [dist_comm, dist_eq_norm, mul_div_assoc])
  rw [heq, hdirw]
  have hc := (coulomb_grad_bound ⟨hwm, hgw, hww⟩ x).2
  calc ‖f x‖ ^ 2 * ∫ y : E3, ‖w y‖ ^ 2 / ‖y - x‖ ≤ ‖f x‖ ^ 2 * (Real.sqrt (∑ a, ∫ y, ‖gw a y‖ ^ 2) * Real.sqrt (∫ y, ‖w y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by ring

private structure H3Cert where
  C_ang : ℚ
  C_rad : ℚ
  R_q : ℚ
  rho : ℚ
  s1_lo : ℚ
  s1_hi : ℚ
  T_ub : ℚ
  gY_q : ℚ
  dir_ub : ℚ
  Tw_q : ℚ
  D_ub : ℚ
  delta : ℚ
  eps2 : ℚ
  s2_lo : ℚ
  s3_hi : ℚ
  Lam : ℚ
  g11_ub : ℚ
  g22_ub : ℚ

private def goodH3 (Z : ℕ) (z : ℚ) (P : List ℚ) (c : H3Cert) : Bool :=
  let nuv := nu z P
  let a1 := A1 z P
  let a2 := A2 z P
  let a3 := A3 z P
  let a0 := A0 z P
  let a_gap := -(muq Z z P + (Z : ℚ) ^ 2 / 8)
  let s1_sq := 4 * (Z : ℚ) ^ 3 * (Sjq (Z : ℚ) z P) ^ 2 / nuv
  let c0 := (1 + c.delta) * (1 + c.eps2) * c.C_rad
  let c1 := (1 + c.delta) * c.C_ang
  let Z0 := (Z : ℚ) + c0
  let Z1 := (Z : ℚ) + c1
  let s2_sq := (4 * (Z : ℚ) * Z0 / ((Z : ℚ) + Z0) ^ 2) ^ 3
  let s3_sq := 4 * Z0 ^ 3 * (Sjq Z0 z P) ^ 2 / nuv
  let g11 := 1 - s1_sq
  let g22 := 1 - s3_sq
  let g12_lo := max 0 (c.s2_lo - c.s1_hi * c.s3_hi)
  let det_ub := g11 * g22 - g12_lo ^ 2
  let cc1 := (3 / 8 : ℚ) * (Z : ℚ) ^ 2
  let cc2 := (3 / 8 : ℚ) * Z0 ^ 2
  let w_q := 2 * c.rho / c.s1_lo
  let gw_q := c.gY_q + c.T_ub * w_q * c.dir_ub
  let B_q := w_q * c.D_ub + c.Tw_q
  let ov_err := 2 * cc2 * c.s3_hi * w_q * c.g22_ub + cc2 * (c.s3_hi * w_q) ^ 2 + 2 * cc1 * c.s1_hi * w_q * c.g11_ub
  let err_q := (1 + c.delta) * (1 + 1 / c.eps2) * c.C_rad * w_q ^ 2 * V1rq z P + (1 + 1 / c.delta) * B_q ^ 2
  let B_R := (evQ a1 c.R_q - evQ a3 c.R_q / c.R_q) / nuv
  let E_up_R := E_up_q (2 * z * c.R_q)
  decide (0 < z) && decide (0 < nuv) &&
  lzero (ladd (dl (z + z) a1) (lsm (-1) (0 :: 0 :: P2 P))) &&
  lzero (ladd (dl (z + z) a2) (lsm (-1) (0 :: P2 P))) &&
  lzero (ladd (dl (z + z) a3) (lsm (-1) (0 :: 0 :: 0 :: P2 P))) &&
  lzero (ladd (dl (z + z) a0) (lsm (-1) (P2 P))) &&
  decide (hd0 a1 = -nuv) &&
  decide (lJ (z + z) 0 (0 :: lmul P (R1 Z z P)) + lJ (z + (z + z + z)) 0 (0 :: lmul P (R2 z P)) = 0) &&
  decide (0 < a_gap) && decide (0 ≤ c.rho) && decide (0 < c.s1_lo) && decide (0 < c.s1_hi) &&
  decide (0 ≤ c.T_ub) && decide (0 < c.gY_q) && decide (0 < c.dir_ub) && decide (0 ≤ c.Tw_q) &&
  decide (0 < c.D_ub) && decide (0 < c.delta) && decide (0 < c.eps2) && decide (0 < c.C_ang) &&
  decide (0 < c.C_rad) && decide (0 < c.R_q) && decide (0 < c.Lam) &&
  decide (0 ≤ c.s2_lo) && decide (0 < c.s3_hi) && decide (0 ≤ c.g11_ub) && decide (0 ≤ c.g22_ub) &&
  decide (res2 Z z P ≤ (c.rho * a_gap) ^ 2) &&
  decide (0 < Sjq (Z : ℚ) z P) && decide (0 < Sjq Z0 z P) &&
  decide (c.s1_lo ^ 2 ≤ s1_sq) && decide (s1_sq ≤ c.s1_hi ^ 2) &&
  decide (1 - s1_sq ≤ c.T_ub ^ 2) &&
  decide (4 * w_q ^ 2 * ((Z : ℚ) ^ 2 + a_gap) ≤ c.gY_q ^ 2) &&
  decide (dirq z P ≤ c.dir_ub ^ 2) &&
  decide (w_q * gw_q ≤ c.Tw_q ^ 2) &&
  decide (Dq z P ≤ c.D_ub ^ 2) &&
  decide (c.s2_lo ^ 2 ≤ s2_sq) && decide (s3_sq ≤ c.s3_hi ^ 2) &&
  decide (0 < g11) && decide (g11 ≤ c.g11_ub ^ 2) && decide (g22 ≤ c.g22_ub ^ 2) &&
  decide (det_ub * cc2 ≤ c.Lam * g11) &&
  decide (det_ub * cc1 * cc2 ≤ c.Lam ^ 2 + c.Lam * (g11 * cc1 - g22 * cc2)) &&
  decide (0 ≤ B_R) &&
  decide (1 + hd0 a3 / (nuv * c.R_q) + B_R * E_up_R ≤ c.C_rad) &&
  decide (B_R * E_up_R ≤ c.C_rad) &&
  checkGridAng Z z P c.C_ang &&
  decide (Z0 ^ 2 / 8 + c.Lam + err_q + ov_err ≤ (3 / 16 : ℚ) * (Z : ℚ) ^ 2) &&
  decide (Z1 ^ 2 / 8 + err_q + ov_err ≤ (3 / 16 : ℚ) * (Z : ℚ) ^ 2)

private def certZ : ℕ → H3Cert
  | 2 => ⟨(37/100 : ℚ), (121/500 : ℚ), (93/100 : ℚ), (11/5000 : ℚ), (9837/10000 : ℚ), (4919/5000 : ℚ), (1797/10000 : ℚ), (19/1000 : ℚ), (423/250 : ℚ), (6/625 : ℚ), (1013/1000 : ℚ), (3/100 : ℚ), (1/100 : ℚ), (9947/10000 : ℚ), (9621/10000 : ℚ), (959/10000 : ℚ), (1797/10000 : ℚ), (273/1000 : ℚ)⟩
  | 3 => ⟨(37/100 : ℚ), (49/200 : ℚ), (7/12 : ℚ), (1/100 : ℚ), (993/1000 : ℚ), (497/500 : ℚ), (117/1000 : ℚ), (7/50 : ℚ), (269/100 : ℚ), (11/200 : ℚ), (129/100 : ℚ), (1/20 : ℚ), (1/20 : ℚ), (997/1000 : ℚ), (983/1000 : ℚ), (107/1000 : ℚ), (117/1000 : ℚ), (47/250 : ℚ)⟩
  | 4 => ⟨(37/100 : ℚ), (49/200 : ℚ), (33/80 : ℚ), (1/125 : ℚ), (249/250 : ℚ), (997/1000 : ℚ), (43/500 : ℚ), (3/20 : ℚ), (37/10 : ℚ), (1/20 : ℚ), (151/100 : ℚ), (1/20 : ℚ), (1/20 : ℚ), (499/500 : ℚ), (991/1000 : ℚ), (27/250 : ℚ), (43/500 : ℚ), (141/1000 : ℚ)⟩
  | 5 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/25 : ℚ), (23/1000 : ℚ), (997/1000 : ℚ), (499/500 : ℚ), (77/1000 : ℚ), (13/25 : ℚ), (117/25 : ℚ), (79/500 : ℚ), (17/10 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (499/500 : ℚ), (124/125 : ℚ), (71/500 : ℚ), (77/1000 : ℚ), (16/125 : ℚ)⟩
  | 6 => ⟨(2/5 : ℚ), (53/200 : ℚ), (4/15 : ℚ), (21/1000 : ℚ), (997/1000 : ℚ), (499/500 : ℚ), (13/200 : ℚ), (29/50 : ℚ), (142/25 : ℚ), (159/1000 : ℚ), (47/25 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (499/500 : ℚ), (199/200 : ℚ), (149/1000 : ℚ), (13/200 : ℚ), (27/250 : ℚ)⟩
  | 7 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/35 : ℚ), (19/1000 : ℚ), (499/500 : ℚ), (999/1000 : ℚ), (7/125 : ℚ), (61/100 : ℚ), (167/25 : ℚ), (31/200 : ℚ), (51/25 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (249/250 : ℚ), (29/200 : ℚ), (7/125 : ℚ), (93/1000 : ℚ)⟩
  | 8 => ⟨(2/5 : ℚ), (53/200 : ℚ), (1/5 : ℚ), (17/1000 : ℚ), (499/500 : ℚ), (999/1000 : ℚ), (49/1000 : ℚ), (63/100 : ℚ), (192/25 : ℚ), (37/250 : ℚ), (219/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (997/1000 : ℚ), (73/500 : ℚ), (49/1000 : ℚ), (41/500 : ℚ)⟩
  | 9 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/45 : ℚ), (3/200 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (11/250 : ℚ), (31/50 : ℚ), (217/25 : ℚ), (69/500 : ℚ), (58/25 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (499/500 : ℚ), (17/100 : ℚ), (11/250 : ℚ), (73/1000 : ℚ)⟩
  | 10 => ⟨(2/5 : ℚ), (53/200 : ℚ), (4/25 : ℚ), (7/500 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (1/25 : ℚ), (13/20 : ℚ), (242/25 : ℚ), (137/1000 : ℚ), (123/50 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (499/500 : ℚ), (167/1000 : ℚ), (1/25 : ℚ), (33/500 : ℚ)⟩
  | 11 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/55 : ℚ), (13/1000 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (9/250 : ℚ), (33/50 : ℚ), (267/25 : ℚ), (133/1000 : ℚ), (129/50 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (999/1000 : ℚ), (87/500 : ℚ), (9/250 : ℚ), (3/50 : ℚ)⟩
  | 12 => ⟨(2/5 : ℚ), (53/200 : ℚ), (2/15 : ℚ), (3/250 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (17/500 : ℚ), (67/100 : ℚ), (292/25 : ℚ), (16/125 : ℚ), (27/10 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (999/1000 : ℚ), (87/500 : ℚ), (17/500 : ℚ), (7/125 : ℚ)⟩
  | 13 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/65 : ℚ), (3/250 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (31/1000 : ℚ), (18/25 : ℚ), (317/25 : ℚ), (133/1000 : ℚ), (281/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (999/1000 : ℚ), (87/500 : ℚ), (31/1000 : ℚ), (51/1000 : ℚ)⟩
  | 14 => ⟨(2/5 : ℚ), (53/200 : ℚ), (4/35 : ℚ), (11/1000 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (29/1000 : ℚ), (18/25 : ℚ), (342/25 : ℚ), (127/1000 : ℚ), (73/25 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (999/1000 : ℚ), (87/500 : ℚ), (29/1000 : ℚ), (6/125 : ℚ)⟩
  | 15 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/75 : ℚ), (1/100 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (27/1000 : ℚ), (7/10 : ℚ), (367/25 : ℚ), (3/25 : ℚ), (303/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (27/1000 : ℚ), (9/200 : ℚ)⟩
  | 16 => ⟨(2/5 : ℚ), (53/200 : ℚ), (1/10 : ℚ), (1/100 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (1/40 : ℚ), (3/4 : ℚ), (392/25 : ℚ), (31/250 : ℚ), (313/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (1/40 : ℚ), (21/500 : ℚ)⟩
  | 17 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/85 : ℚ), (9/1000 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (3/125 : ℚ), (71/100 : ℚ), (417/25 : ℚ), (57/500 : ℚ), (323/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (3/125 : ℚ), (1/25 : ℚ)⟩
  | 18 => ⟨(2/5 : ℚ), (53/200 : ℚ), (4/45 : ℚ), (9/1000 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (23/1000 : ℚ), (19/25 : ℚ), (1767/100 : ℚ), (59/500 : ℚ), (83/25 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (23/1000 : ℚ), (37/1000 : ℚ)⟩
  | 19 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/95 : ℚ), (9/1000 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (11/500 : ℚ), (4/5 : ℚ), (1867/100 : ℚ), (121/1000 : ℚ), (341/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (11/500 : ℚ), (9/250 : ℚ)⟩
  | 20 => ⟨(2/5 : ℚ), (53/200 : ℚ), (2/25 : ℚ), (1/125 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (21/1000 : ℚ), (3/4 : ℚ), (1967/100 : ℚ), (111/1000 : ℚ), (351/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (21/1000 : ℚ), (17/500 : ℚ)⟩
  | 21 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/105 : ℚ), (1/125 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (1/50 : ℚ), (79/100 : ℚ), (2067/100 : ℚ), (113/1000 : ℚ), (359/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (1/50 : ℚ), (4/125 : ℚ)⟩
  | 22 => ⟨(2/5 : ℚ), (53/200 : ℚ), (4/55 : ℚ), (1/125 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (19/1000 : ℚ), (41/50 : ℚ), (2167/100 : ℚ), (29/250 : ℚ), (92/25 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (19/1000 : ℚ), (31/1000 : ℚ)⟩
  | 23 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/115 : ℚ), (7/1000 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (9/500 : ℚ), (3/4 : ℚ), (2267/100 : ℚ), (103/1000 : ℚ), (94/25 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (9/500 : ℚ), (3/100 : ℚ)⟩
  | 24 => ⟨(2/5 : ℚ), (53/200 : ℚ), (1/15 : ℚ), (7/1000 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (17/1000 : ℚ), (79/100 : ℚ), (2367/100 : ℚ), (53/500 : ℚ), (77/20 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (17/1000 : ℚ), (7/250 : ℚ)⟩
  | 25 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/125 : ℚ), (7/1000 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (17/1000 : ℚ), (41/50 : ℚ), (2467/100 : ℚ), (27/250 : ℚ), (393/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (17/1000 : ℚ), (27/1000 : ℚ)⟩
  | 26 => ⟨(2/5 : ℚ), (53/200 : ℚ), (4/65 : ℚ), (7/1000 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (2/125 : ℚ), (17/20 : ℚ), (2567/100 : ℚ), (11/100 : ℚ), (401/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (2/125 : ℚ), (13/500 : ℚ)⟩
  | 27 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/135 : ℚ), (7/1000 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (3/200 : ℚ), (22/25 : ℚ), (2667/100 : ℚ), (14/125 : ℚ), (102/25 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (87/500 : ℚ), (3/200 : ℚ), (1/40 : ℚ)⟩
  | 28 => ⟨(2/5 : ℚ), (53/200 : ℚ), (2/35 : ℚ), (3/500 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (3/200 : ℚ), (79/100 : ℚ), (2767/100 : ℚ), (49/500 : ℚ), (104/25 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (173/1000 : ℚ), (3/200 : ℚ), (3/125 : ℚ)⟩
  | 29 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/145 : ℚ), (3/500 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (7/500 : ℚ), (41/50 : ℚ), (2867/100 : ℚ), (1/10 : ℚ), (423/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (173/1000 : ℚ), (7/500 : ℚ), (3/125 : ℚ)⟩
  | 30 => ⟨(2/5 : ℚ), (53/200 : ℚ), (4/75 : ℚ), (3/500 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (7/500 : ℚ), (21/25 : ℚ), (2967/100 : ℚ), (101/1000 : ℚ), (431/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (173/1000 : ℚ), (7/500 : ℚ), (23/1000 : ℚ)⟩
  | 31 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/155 : ℚ), (3/500 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (7/500 : ℚ), (87/100 : ℚ), (3067/100 : ℚ), (103/1000 : ℚ), (219/50 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (173/1000 : ℚ), (7/500 : ℚ), (11/500 : ℚ)⟩
  | 32 => ⟨(2/5 : ℚ), (53/200 : ℚ), (1/20 : ℚ), (3/500 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (13/1000 : ℚ), (9/10 : ℚ), (3167/100 : ℚ), (21/200 : ℚ), (89/20 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (173/1000 : ℚ), (13/1000 : ℚ), (21/1000 : ℚ)⟩
  | 33 => ⟨(2/5 : ℚ), (53/200 : ℚ), (8/165 : ℚ), (3/500 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (13/1000 : ℚ), (93/100 : ℚ), (3267/100 : ℚ), (53/500 : ℚ), (113/25 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (173/1000 : ℚ), (13/1000 : ℚ), (21/1000 : ℚ)⟩
  | _ => ⟨(2/5 : ℚ), (53/200 : ℚ), (4/85 : ℚ), (3/500 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (3/250 : ℚ), (24/25 : ℚ), (3367/100 : ℚ), (27/250 : ℚ), (459/100 : ℚ), (1/10 : ℚ), (1/10 : ℚ), (999/1000 : ℚ), (1/1 : ℚ), (173/1000 : ℚ), (3/250 : ℚ), (1/50 : ℚ)⟩

private def zTrial : ℕ → ℚ
  | 2 => 12 / 5
  | 3 => 11 / 4
  | 4 => 22 / 5
  | Z => (Z : ℚ)

private def pTrial : ℕ → List ℚ
  | 2 => [1, 39921 / 100000, 29357 / 100000, 16697 / 100000, -6833 / 100000, 4801 / 100000, -509 / 50000, 31 / 25000]
  | 3 => [1, -2477 / 10000, 823 / 2000, -303 / 2000, 257 / 10000]
  | 4 => [1, 2 / 5, 77 / 125, 52 / 625]
  | Z => [1, 0, (Z : ℚ) / 9]

private lemma goodH3_2 : goodH3 2 (zTrial 2) (pTrial 2) (certZ 2) = true := by decide +kernel
private lemma goodH3_3 : goodH3 3 (zTrial 3) (pTrial 3) (certZ 3) = true := by decide +kernel
private lemma goodH3_4 : goodH3 4 (zTrial 4) (pTrial 4) (certZ 4) = true := by decide +kernel
private lemma goodH3_5_14 : ∀ Z : Fin 15, 5 ≤ Z.val → goodH3 Z.val (zTrial Z.val) (pTrial Z.val) (certZ Z.val) = true := by decide +kernel
private lemma goodH3_15_24 : ∀ Z : Fin 25, 15 ≤ Z.val → goodH3 Z.val (zTrial Z.val) (pTrial Z.val) (certZ Z.val) = true := by decide +kernel
private lemma goodH3_25_34 : ∀ Z : Fin 35, 25 ≤ Z.val → goodH3 Z.val (zTrial Z.val) (pTrial Z.val) (certZ Z.val) = true := by decide +kernel

private lemma goodH3_all (Z : ℕ) (hZ : 2 ≤ Z) (hmax : Z ≤ 34) :
    goodH3 Z (zTrial Z) (pTrial Z) (certZ Z) = true := by
  by_cases h2 : Z = 2
  · subst h2; exact goodH3_2
  by_cases h3 : Z = 3
  · subst h3; exact goodH3_3
  by_cases h4 : Z = 4
  · subst h4; exact goodH3_4
  by_cases h14 : Z ≤ 14
  · exact goodH3_5_14 ⟨Z, by omega⟩ (by simp only; omega)
  by_cases h24 : Z ≤ 24
  · exact goodH3_15_24 ⟨Z, by omega⟩ (by simp only; omega)
  exact goodH3_25_34 ⟨Z, by omega⟩ (by simp only; omega)

private lemma L2_sqrt_add_le {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    Real.sqrt (∫ z, ‖a z + b z‖ ^ 2) ≤ Real.sqrt (∫ z, ‖a z‖ ^ 2) + Real.sqrt (∫ z, ‖b z‖ ^ 2) := by
  have h1 : ∫ z, ‖a z + b z‖ ^ 2 ≤ (Real.sqrt (∫ z, ‖a z‖ ^ 2) + Real.sqrt (∫ z, ‖b z‖ ^ 2)) ^ 2 := by
    have hsq := sqexp ha hb (-1)
    have he : (∫ z, ‖a z - -1 * b z‖ ^ 2) = ∫ z, ‖a z + b z‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun z => by congr 2; ring)
    rw [he, norm_neg, norm_one, one_pow, one_mul] at hsq
    have hcs := Real.sqrt_le_sqrt (cs ha hb)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at hcs
    have hre := (abs_le.mp (Complex.abs_re_le_norm (-1 * ∫ z, star (a z) * b z))).1
    rw [norm_mul, norm_neg, norm_one, one_mul] at hre
    have hsa : Real.sqrt (∫ z, ‖a z‖ ^ 2) ^ 2 = ∫ z, ‖a z‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hsb : Real.sqrt (∫ z, ‖b z‖ ^ 2) ^ 2 = ∫ z, ‖b z‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    nlinarith only [hsq, hcs, hre, hsa, hsb]
  exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])

private lemma hphi_smooth_to_H1 {Z : ℕ} {φ : E3 → ℂ} (hφH : HS φ) (nφ : ∫ x, ‖φ x‖ ^ 2 = 1)
    (hu : MemLp (uReal (Z : ℝ)) 2) (hCi : ∀ q, HS q → Integrable (fun x => (Z : ℝ) / ‖x‖ * ‖q x‖ ^ 2))
    {δ cc1 M_max C_lin C_sq : ℝ} (hMmax_nn : 0 ≤ M_max) (hClin_nn : 0 ≤ C_lin)
    (hphi_smooth : ∀ (q : E3 → ℂ), ContDiff ℝ 1 q → HasCompactSupport q →
      let cq := inner2 φ q
      let gq : E3 → ℂ := fun x => q x - cq * φ x
      (1 + δ) * (∫ x, ∫ y, star (gq x * φ y) * (φ x * gq y) / (dist x y : ℂ)).re +
        (∫ x, (Z : ℝ) / ‖x‖ * ‖q x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x : E3, ∑ i : Fin 3, ‖fderiv ℝ q x (EuclideanSpace.single i 1)‖ ^ 2) +
        cc1 * ‖inner2 (uReal (Z : ℝ)) q‖ ^ 2 +
        M_max * (∫ x : E3, ‖q x‖ ^ 2) +
        C_lin * ‖cq‖ * Real.sqrt (∫ x : E3, ‖q x‖ ^ 2) +
        C_sq * ‖cq‖ ^ 2)
    {f : E3 → ℂ} (hf : HS f) :
    let cf := inner2 φ f
    let gf0 : E3 → ℂ := fun x => f x - cf * φ x
    (1 + δ) * (∫ x, ∫ y, star (gf0 x * φ y) * (φ x * gf0 y) / (dist x y : ℂ)).re +
      (∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) ≤
    (1 / 2 : ℝ) * dirichlet f +
      cc1 * ‖inner2 (uReal (Z : ℝ)) f‖ ^ 2 +
      M_max * (∫ x : E3, ‖f x‖ ^ 2) +
      C_lin * ‖cf‖ * Real.sqrt (∫ x : E3, ‖f x‖ ^ 2) +
      C_sq * ‖cf‖ ^ 2 := by
  intro cf gf0
  obtain ⟨mφ, Gφ, mG, wφ⟩ := hφH
  have hφH' : HS φ := ⟨mφ, Gφ, mG, wφ⟩
  obtain ⟨hf_m, gf, hgf, hwf⟩ := hf
  obtain ⟨v, G, hv1, hv_cs, hv_L2, hFi, hv_mass, hv_grad, hG_tend, hv_ae, hL2_tend⟩ :=
    h1_smooth_approx hf_m hgf hwf
  obtain ⟨Sφ, hSφ_m, hSφ_id⟩ := he_coulomb_root hpairint φ hφH'
  have hip_tend : ∀ {h : E3 → ℂ}, MemLp h 2 → Tendsto (fun n => inner2 h (v n)) atTop (𝓝 (inner2 h f)) := by
    intro h hh
    have hdiff : Tendsto (fun n => inner2 h (v n) - inner2 h f) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (a := fun n => Real.sqrt (∫ x, ‖h x‖ ^ 2) * Real.sqrt (∫ x, ‖v n x - f x‖ ^ 2)) ?_
      · have heq : inner2 h (v n) - inner2 h f = ∫ x, star (h x) * (v n x - f x) := by
          unfold inner2
          rw [← integral_sub (ip_int hh (hv_L2 n)) (ip_int hh hf_m)]
          exact integral_congr_ae (Eventually.of_forall fun x => by ring)
        rw [heq]
        have h1 := Real.sqrt_le_sqrt (cs hh ((hv_L2 n).sub hf_m))
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at h1
        exact h1
      · simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hL2_tend).const_mul (Real.sqrt (∫ x, ‖h x‖ ^ 2))
    simpa using hdiff.add (tendsto_const_nhds (x := inner2 h f))
  have hv_H : ∀ n, HS (v n) := fun n => by
    have hdv : ∀ a, MemLp (fun x => fderiv ℝ (v n) x (EuclideanSpace.single a 1)) 2 := fun a =>
      (((hv1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ((hv_cs n).fderiv ℝ).isCompact fun x hx =>
          subset_tsupport _ (Function.mem_support.mpr fun h0 => hx (by simp [h0])))
    have hwg : IsWeakGrad (v n) (fun a x => fderiv ℝ (v n) x (EuclideanSpace.single a 1)) := by
      intro ψ hψ hψs a
      have hi1 : Integrable (fun x => v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ)) volume :=
        ((hv1 n).continuous.mul (Complex.continuous_ofReal.comp ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const))).integrable_of_hasCompactSupport (hv_cs n).mul_right
      have hi2 : Integrable (fun x => fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)) volume :=
        ((((hv1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (Complex.continuous_ofReal.comp hψ.continuous)).integrable_of_hasCompactSupport
          ((hψs.comp_left Complex.ofReal_zero).mul_left)
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← integral_add hi1 hi2]
      have hcomp : ∀ (L : ℂ →L[ℝ] ℝ), ∫ x, L (v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ) +
          fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)) = 0 := fun L =>
        integral_eq_zero_of_partial_hasDerivAt a
          (F := fun x => L (v n x * (ψ x : ℂ)))
          (dF := fun x => L (v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ) +
            fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)))
          ((L.continuous.comp ((hv1 n).continuous.mul (Complex.continuous_ofReal.comp hψ.continuous))).integrable_of_hasCompactSupport
            ((hv_cs n).mul_right.comp_left (map_zero L)))
          (L.integrable_comp (hi1.fun_add hi2))
          (fun x => by
            have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ)) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add x
            have dv' : HasDerivAt (fun t : ℝ => v n (x + t • EuclideanSpace.single a (1 : ℝ)))
                (fderiv ℝ (v n) x (EuclideanSpace.single a (1 : ℝ))) 0 :=
              ((((hv1 n).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt 0 hline).congr_deriv (by simp)
            have dψ' : HasDerivAt (fun t : ℝ => (ψ (x + t • EuclideanSpace.single a (1 : ℝ)) : ℂ))
                (fderiv ℝ ψ x (EuclideanSpace.single a (1 : ℝ)) : ℂ) 0 :=
              (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
                (((hψ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt 0 hline)).congr_deriv (by simp)
            exact (L.hasFDerivAt.comp_hasDerivAt 0 (dv'.mul dψ')).congr_deriv (by simp [add_comm]))
      apply Complex.ext
      · rw [Complex.zero_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hi1.fun_add hi2)]; exact hcomp Complex.reCLM
      · rw [Complex.zero_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hi1.fun_add hi2)]; exact hcomp Complex.imCLM
    exact ⟨hv_L2 n, _, hdv, hwg⟩
  have hgn_H : ∀ n, HS (fun x => v n x - inner2 φ (v n) * φ x) := fun n => by
    obtain ⟨h1, k, hk, hwk⟩ := hv_H n
    have heq : (fun x => v n x - inner2 φ (v n) * φ x) = v n + (-inner2 φ (v n)) • φ := by
      ext x; simp [Pi.add_apply, Pi.smul_apply]; ring
    rw [heq]; exact ⟨h1.add (mφ.const_smul _), k + (-inner2 φ (v n)) • Gφ,
      fun i => (hk i).add ((mG i).const_smul (-inner2 φ (v n))), he_grad_linear h1 hk hwk mφ mG wφ _⟩
  have hgf0_H : HS gf0 := by
    have heq : gf0 = f + (-cf) • φ := by ext x; simp [gf0, Pi.add_apply, Pi.smul_apply]; ring
    rw [heq]; exact ⟨hf_m.add (mφ.const_smul _), gf + (-cf) • Gφ,
      fun i => (hgf i).add ((mG i).const_smul (-cf)), he_grad_linear hf_m hgf hwf mφ mG wφ _⟩
  have hex_tend : Tendsto (fun n => (∫ x, ∫ y, star ((v n x - inner2 φ (v n) * φ x) * φ y) *
      (φ x * (v n y - inner2 φ (v n) * φ y)) / (dist x y : ℂ)).re) atTop
      (𝓝 (∫ x, ∫ y, star (gf0 x * φ y) * (φ x * gf0 y) / (dist x y : ℂ)).re) := by
    have hid_fn : ∀ (q : E3 → ℂ), HS q →
        (∫ x, ∫ y, star (q x * φ y) * (φ x * q y) / (dist x y : ℂ)).re = ∫ z, ‖Sφ q z‖ ^ 2 := fun q hq => by
      have h := (hSφ_id q q hq hq).2
      rw [inner_self_mass] at h; exact_mod_cast (congrArg Complex.re h).symm
    have hdiff_H : ∀ n, HS (fun x => (v n x - inner2 φ (v n) * φ x) - gf0 x) := fun n => by
      obtain ⟨h1, k1, hk1, hw1⟩ := hgn_H n; obtain ⟨h2, k2, hk2, hw2⟩ := hgf0_H
      have heq : (fun x => (v n x - inner2 φ (v n) * φ x) - gf0 x) = (fun x => v n x - inner2 φ (v n) * φ x) + (-1 : ℂ) • gf0 := by
        ext x; simp [Pi.add_apply, Pi.smul_apply]; ring
      rw [heq]; exact ⟨h1.add (h2.const_smul _), k1 + (-1 : ℂ) • k2,
        fun i => (hk1 i).add ((hk2 i).const_smul (-1 : ℂ)), he_grad_linear h1 hk1 hw1 h2 hk2 hw2 _⟩
    have hgn_L2 : Tendsto (fun n => ∫ x, ‖(v n x - inner2 φ (v n) * φ x) - gf0 x‖ ^ 2) atTop (𝓝 0) := by
      have hle : ∀ n, ∫ x, ‖(v n x - inner2 φ (v n) * φ x) - gf0 x‖ ^ 2 ≤
          2 * (∫ x, ‖v n x - f x‖ ^ 2) + 2 * ‖inner2 φ (v n) - cf‖ ^ 2 := fun n => by
        have hpt : ∀ x, ‖(v n x - inner2 φ (v n) * φ x) - gf0 x‖ ^ 2 ≤
            2 * ‖v n x - f x‖ ^ 2 + 2 * ‖inner2 φ (v n) - cf‖ ^ 2 * ‖φ x‖ ^ 2 := fun x => by
          have heq : (v n x - inner2 φ (v n) * φ x) - gf0 x = (v n x - f x) - (inner2 φ (v n) - cf) * φ x := by
            simp only [gf0]; ring
          rw [heq]
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v n x - f x) ((inner2 φ (v n) - cf) * φ x)) 2
          rw [norm_mul] at h1
          nlinarith only [h1, sq_nonneg (‖v n x - f x‖ - ‖inner2 φ (v n) - cf‖ * ‖φ x‖)]
        have hi1 : Integrable (fun x => 2 * ‖v n x - f x‖ ^ 2) := ((hv_L2 n).sub hf_m).norm.integrable_sq.const_mul 2
        have hi2 : Integrable (fun x => 2 * ‖inner2 φ (v n) - cf‖ ^ 2 * ‖φ x‖ ^ 2) :=
          (mφ.norm.integrable_sq.const_mul (2 * ‖inner2 φ (v n) - cf‖ ^ 2))
        calc ∫ x, ‖(v n x - inner2 φ (v n) * φ x) - gf0 x‖ ^ 2
            ≤ ∫ x, (2 * ‖v n x - f x‖ ^ 2 + 2 * ‖inner2 φ (v n) - cf‖ ^ 2 * ‖φ x‖ ^ 2) :=
              integral_mono ((hdiff_H n).1.norm.integrable_sq) (hi1.add hi2) hpt
          _ = 2 * (∫ x, ‖v n x - f x‖ ^ 2) + 2 * ‖inner2 φ (v n) - cf‖ ^ 2 := by
              rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, nφ, mul_one]
      refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hle ?_
      have h1 : Tendsto (fun n => 2 * ∫ x, ‖v n x - f x‖ ^ 2) atTop (𝓝 0) := by simpa using hL2_tend.const_mul 2
      have h2 : Tendsto (fun n => 2 * ‖inner2 φ (v n) - cf‖ ^ 2) atTop (𝓝 0) := by
        have ht : Tendsto (fun n => inner2 φ (v n) - cf) atTop (𝓝 0) := by
          simpa [cf] using (hip_tend mφ).sub (tendsto_const_nhds (x := cf))
        simpa [Function.comp] using ((ht.norm).pow 2).const_mul 2
      simpa using h1.add h2
    have hS_lin : ∀ n, ∫ z, ‖Sφ (fun x => v n x - inner2 φ (v n) * φ x) z - Sφ gf0 z‖ ^ 2 =
        (∫ x, ∫ y, star (((v n x - inner2 φ (v n) * φ x) - gf0 x) * φ y) *
          (φ x * ((v n y - inner2 φ (v n) * φ y) - gf0 y)) / (dist x y : ℂ)).re := fun n => by
      let d := fun x => (v n x - inner2 φ (v n) * φ x) - gf0 x
      let gn := fun x => v n x - inner2 φ (v n) * φ x
      have h1 := (hSφ_id gn gn (hgn_H n) (hgn_H n)).2
      have h2 := (hSφ_id gn gf0 (hgn_H n) hgf0_H).2
      have h3 := (hSφ_id gf0 gn hgf0_H (hgn_H n)).2
      have h4 := (hSφ_id gf0 gf0 hgf0_H hgf0_H).2
      have hLHS : (∫ z, ‖Sφ gn z - Sφ gf0 z‖ ^ 2 : ℝ) =
          (inner2 (Sφ gn) (Sφ gn) - inner2 (Sφ gn) (Sφ gf0) - inner2 (Sφ gf0) (Sφ gn) + inner2 (Sφ gf0) (Sφ gf0)).re := by
        have hexp : ∀ z, ‖Sφ gn z - Sφ gf0 z‖ ^ 2 =
            (star (Sφ gn z) * Sφ gn z - star (Sφ gn z) * Sφ gf0 z - star (Sφ gf0 z) * Sφ gn z + star (Sφ gf0 z) * Sφ gf0 z).re := fun z => by
          have hsym : star (Sφ gn z) * Sφ gn z - star (Sφ gn z) * Sφ gf0 z - star (Sφ gf0 z) * Sφ gn z + star (Sφ gf0 z) * Sφ gf0 z =
              ((‖Sφ gn z - Sφ gf0 z‖ ^ 2 : ℝ) : ℂ) := by
            rw [square_as_product, star_sub]; ring
          rw [hsym, Complex.ofReal_re]
        have i1 := ip_int (hSφ_m gn (hgn_H n)) (hSφ_m gn (hgn_H n))
        have i2 := ip_int (hSφ_m gn (hgn_H n)) (hSφ_m gf0 hgf0_H)
        have i3 := ip_int (hSφ_m gf0 hgf0_H) (hSφ_m gn (hgn_H n))
        have i4 := ip_int (hSφ_m gf0 hgf0_H) (hSφ_m gf0 hgf0_H)
        have i12 : Integrable (fun z => star (Sφ gn z) * Sφ gn z - star (Sφ gn z) * Sφ gf0 z) := i1.sub i2
        have i123 : Integrable (fun z => star (Sφ gn z) * Sφ gn z - star (Sφ gn z) * Sφ gf0 z - star (Sφ gf0 z) * Sφ gn z) := i12.sub i3
        have i1234 : Integrable (fun z => star (Sφ gn z) * Sφ gn z - star (Sφ gn z) * Sφ gf0 z - star (Sφ gf0 z) * Sφ gn z + star (Sφ gf0 z) * Sφ gf0 z) := i123.add i4
        simp_rw [hexp]
        have hcomm : (∫ z, (star (Sφ gn z) * Sφ gn z - star (Sφ gn z) * Sφ gf0 z - star (Sφ gf0 z) * Sφ gn z + star (Sφ gf0 z) * Sφ gf0 z).re) =
            (∫ z, (star (Sφ gn z) * Sφ gn z - star (Sφ gn z) * Sφ gf0 z - star (Sφ gf0 z) * Sφ gn z + star (Sφ gf0 z) * Sφ gf0 z)).re :=
          Complex.reCLM.integral_comp_comm i1234
        rw [hcomm, integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2]; rfl
      have hpair_lin : ∀ a b, HS a → HS b →
          Integrable (fun p : E3 × E3 => star (a p.1 * φ p.2) * (φ p.1 * b p.2) / (dist p.1 p.2 : ℂ)) (volume.prod volume) := by
        intro a b ha hb
        have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => star (a p.1 * φ p.2) * (φ p.1 * b p.2) / (dist p.1 p.2 : ℂ)) (volume.prod volume) := by
          have m1 := (ha.1.aestronglyMeasurable.comp_fst.mul mφ.aestronglyMeasurable.comp_snd).star
          have m2 := mφ.aestronglyMeasurable.comp_fst.mul hb.1.aestronglyMeasurable.comp_snd
          have hinv : AEStronglyMeasurable (fun p : E3 × E3 => (dist p.1 p.2 : ℂ)⁻¹) (volume.prod volume) :=
            (Complex.continuous_ofReal.comp (continuous_dist (α := E3))).measurable.inv.aestronglyMeasurable
          exact ((m1.mul m2).mul hinv).congr (Eventually.of_forall fun p => (div_eq_mul_inv _ _).symm)
        refine (((hpairint a φ ha hφH').add (hpairint φ b hφH' hb)).const_mul (1 / 2 : ℝ)).mono' hmeas (Eventually.of_forall fun p => ?_)
        rw [norm_div, norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg dist_nonneg]
        have hpt : ‖a p.1‖ * ‖φ p.2‖ * (‖φ p.1‖ * ‖b p.2‖) ≤ (1 / 2 : ℝ) * (‖a p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 + ‖φ p.1‖ ^ 2 * ‖b p.2‖ ^ 2) := by
          nlinarith only [sq_nonneg (‖a p.1‖ * ‖φ p.2‖ - ‖φ p.1‖ * ‖b p.2‖)]
        have hdv := div_le_div_of_nonneg_right hpt (dist_nonneg (x := p.1) (y := p.2))
        have heq_p : (1 / 2 : ℝ) * (‖a p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 + ‖φ p.1‖ ^ 2 * ‖b p.2‖ ^ 2) / dist p.1 p.2 =
            (1 / 2 : ℝ) * (‖a p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 / dist p.1 p.2 + ‖φ p.1‖ ^ 2 * ‖b p.2‖ ^ 2 / dist p.1 p.2) := by ring
        simp only [Pi.add_apply]; linarith only [hdv, heq_p]
      rw [hLHS, h1, h2, h3, h4]
      congr 1
      have i1 := hpair_lin gn gn (hgn_H n) (hgn_H n); have i2 := hpair_lin gn gf0 (hgn_H n) hgf0_H
      have i3 := hpair_lin gf0 gn hgf0_H (hgn_H n); have i4 := hpair_lin gf0 gf0 hgf0_H hgf0_H
      have i12 : Integrable (fun p : E3 × E3 => star (gn p.1 * φ p.2) * (φ p.1 * gn p.2) / (dist p.1 p.2 : ℂ) -
          star (gn p.1 * φ p.2) * (φ p.1 * gf0 p.2) / (dist p.1 p.2 : ℂ)) (volume.prod volume) := i1.sub i2
      have i123 : Integrable (fun p : E3 × E3 => star (gn p.1 * φ p.2) * (φ p.1 * gn p.2) / (dist p.1 p.2 : ℂ) -
          star (gn p.1 * φ p.2) * (φ p.1 * gf0 p.2) / (dist p.1 p.2 : ℂ) -
          star (gf0 p.1 * φ p.2) * (φ p.1 * gn p.2) / (dist p.1 p.2 : ℂ)) (volume.prod volume) := i12.sub i3
      rw [← integral_prod _ i1, ← integral_prod _ i2, ← integral_prod _ i3, ← integral_prod _ i4,
        ← integral_prod _ (hpair_lin d d (hdiff_H n) (hdiff_H n)),
        ← integral_sub i1 i2, ← integral_sub i12 i3, ← integral_add i123 i4]
      exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply, Pi.add_apply]; simp only [d, gn, sub_mul, mul_sub, star_sub, star_mul, sub_div, add_div]; ring)
    have hS_diff_tend : Tendsto (fun n => Real.sqrt (∫ z, ‖Sφ (fun x => v n x - inner2 φ (v n) * φ x) z - Sφ gf0 z‖ ^ 2)) atTop (𝓝 0) := by
      have hle : ∀ n, ∫ z, ‖Sφ (fun x => v n x - inner2 φ (v n) * φ x) z - Sφ gf0 z‖ ^ 2 ≤
          Real.sqrt (dirichlet φ) * Real.sqrt (∫ y, ‖φ y‖ ^ 2) * ∫ x, ‖(v n x - inner2 φ (v n) * φ x) - gf0 x‖ ^ 2 := fun n => by
        rw [hS_lin n]; exact exchange_le_grad_norm hφH' (hdiff_H n)
      have hsq : Tendsto (fun n => ∫ z, ‖Sφ (fun x => v n x - inner2 φ (v n) * φ x) z - Sφ gf0 z‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hle
          (by simpa using hgn_L2.const_mul (Real.sqrt (dirichlet φ) * Real.sqrt (∫ y, ‖φ y‖ ^ 2)))
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    have hrt_tend : Tendsto (fun n => Real.sqrt (∫ z, ‖Sφ (fun x => v n x - inner2 φ (v n) * φ x) z‖ ^ 2)) atTop
        (𝓝 (Real.sqrt (∫ z, ‖Sφ gf0 z‖ ^ 2))) := by
      have htri : ∀ n, |Real.sqrt (∫ z, ‖Sφ (fun x => v n x - inner2 φ (v n) * φ x) z‖ ^ 2) - Real.sqrt (∫ z, ‖Sφ gf0 z‖ ^ 2)| ≤
          Real.sqrt (∫ z, ‖Sφ (fun x => v n x - inner2 φ (v n) * φ x) z - Sφ gf0 z‖ ^ 2) := fun n => by
        have hsub : ∀ (a b : E3 → ℂ), MemLp a 2 → MemLp b 2 →
            Real.sqrt (∫ z, ‖a z‖ ^ 2) ≤ Real.sqrt (∫ z, ‖b z‖ ^ 2) + Real.sqrt (∫ z, ‖a z - b z‖ ^ 2) := fun a b ha hb => by
          have heq : (∫ z, ‖b z + (a z - b z)‖ ^ 2) = ∫ z, ‖a z‖ ^ 2 :=
            integral_congr_ae (Eventually.of_forall fun z => by congr 2; ring)
          rw [← heq]; exact L2_sqrt_add_le hb (ha.sub hb)
        rw [abs_le]
        constructor
        · have h2 := hsub (Sφ gf0) (Sφ (fun x => v n x - inner2 φ (v n) * φ x)) (hSφ_m gf0 hgf0_H) (hSφ_m _ (hgn_H n))
          have hsym : (∫ z, ‖Sφ gf0 z - Sφ (fun x => v n x - inner2 φ (v n) * φ x) z‖ ^ 2) =
              ∫ z, ‖Sφ (fun x => v n x - inner2 φ (v n) * φ x) z - Sφ gf0 z‖ ^ 2 :=
            integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [norm_sub_rev])
          rw [hsym] at h2; linarith only [h2]
        · have h2 := hsub (Sφ (fun x => v n x - inner2 φ (v n) * φ x)) (Sφ gf0) (hSφ_m _ (hgn_H n)) (hSφ_m gf0 hgf0_H)
          linarith only [h2]
      have hdiff0 : Tendsto (fun n => Real.sqrt (∫ z, ‖Sφ (fun x => v n x - inner2 φ (v n) * φ x) z‖ ^ 2) -
          Real.sqrt (∫ z, ‖Sφ gf0 z‖ ^ 2)) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact htri n) hS_diff_tend
      have hsum := hdiff0.add (tendsto_const_nhds (x := Real.sqrt (∫ z, ‖Sφ gf0 z‖ ^ 2)))
      rw [zero_add] at hsum
      exact hsum.congr (fun n => sub_add_cancel _ _)
    have hsq_tend := hrt_tend.pow 2
    simp_rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq_tend
    simpa only [hid_fn _ (hgn_H _), hid_fn gf0 hgf0_H] using hsq_tend
  let Bn : ℕ → ℝ := fun n =>
    (1 / 2 : ℝ) * G n + cc1 * ‖inner2 (uReal (Z : ℝ)) (v n)‖ ^ 2 +
    M_max * (∫ x : E3, ‖f x‖ ^ 2) +
    C_lin * ‖inner2 φ (v n)‖ * Real.sqrt (∫ x : E3, ‖f x‖ ^ 2) +
    C_sq * ‖inner2 φ (v n)‖ ^ 2 -
    (1 + δ) * (∫ x, ∫ y, star ((v n x - inner2 φ (v n) * φ x) * φ y) *
      (φ x * (v n y - inner2 φ (v n) * φ y)) / (dist x y : ℂ)).re
  have hBn_tend : Tendsto Bn atTop (𝓝 (
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : E3, ‖gf a x‖ ^ 2) +
      cc1 * ‖inner2 (uReal (Z : ℝ)) f‖ ^ 2 +
      M_max * (∫ x : E3, ‖f x‖ ^ 2) +
      C_lin * ‖cf‖ * Real.sqrt (∫ x : E3, ‖f x‖ ^ 2) +
      C_sq * ‖cf‖ ^ 2 -
      (1 + δ) * (∫ x, ∫ y, star (gf0 x * φ y) * (φ x * gf0 y) / (dist x y : ℂ)).re)) := by
    have h1 := (hG_tend.const_mul (1 / 2 : ℝ))
    have h2 := (((hip_tend hu).norm).pow 2).const_mul cc1
    have h4 := (((hip_tend mφ).norm).const_mul C_lin).mul_const (Real.sqrt (∫ x : E3, ‖f x‖ ^ 2))
    have h5 := (((hip_tend mφ).norm).pow 2).const_mul C_sq
    have h6 := hex_tend.const_mul (1 + δ)
    exact ((((h1.add h2).add tendsto_const_nhds).add h4).add h5).sub h6
  have hFiZ : ∀ n, Integrable (fun x : E3 => (Z : ℝ) / ‖x‖ * ‖v n x‖ ^ 2) volume := fun n =>
    ((hFi n).const_mul (Z : ℝ)).congr (Eventually.of_forall fun x => by ring)
  have hfZ : Integrable (fun x : E3 => (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) volume := hCi f ⟨hf_m, gf, hgf, hwf⟩
  have hfat := fatou_nonneg_bound
    (F := fun n x => (Z : ℝ) / ‖x‖ * ‖v n x‖ ^ 2)
    (f := fun x => (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2)
    (fun n x => by positivity) (fun x => by positivity)
    (fun n => (hFiZ n).aestronglyMeasurable.aemeasurable) hfZ hFiZ
    (by filter_upwards [hv_ae] with x hx; exact (hx.norm.pow 2).const_mul ((Z : ℝ) / ‖x‖))
    (fun n => by
      have hsm := hphi_smooth (v n) (hv1 n) (hv_cs n)
      have hrt : Real.sqrt (∫ x, ‖v n x‖ ^ 2) ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2) := Real.sqrt_le_sqrt (hv_mass n)
      have hm1 : M_max * (∫ x, ‖v n x‖ ^ 2) ≤ M_max * (∫ x, ‖f x‖ ^ 2) := mul_le_mul_of_nonneg_left (hv_mass n) hMmax_nn
      have hm2 : C_lin * ‖inner2 φ (v n)‖ * Real.sqrt (∫ x, ‖v n x‖ ^ 2) ≤
          C_lin * ‖inner2 φ (v n)‖ * Real.sqrt (∫ x, ‖f x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hrt (mul_nonneg hClin_nn (norm_nonneg _))
      have hgr := hv_grad n
      dsimp only [Bn]; linarith only [hsm, hm1, hm2, hgr])
    hBn_tend
  have hdirf : dirichlet f = ∑ a : Fin 3, ∫ x : E3, ‖gf a x‖ ^ 2 := by
    rw [he_dir hf_m hgf hwf]; simp_rw [inner_self_mass, Complex.ofReal_re]
  rw [hdirf]; linarith only [hfat]

set_option maxHeartbeats 1200000 in
private lemma assemble_H3 {Z : ℕ} (hZ : 2 ≤ Z) {z : ℚ} {P : List ℚ} {c : H3Cert}
    (hgood : goodH3 Z z P c = true)
    (hgapZ : let u := uReal (Z : ℝ)
      MemLp u 2 ∧ inner2 u u = 1 ∧ ∀ f : E3 → ℂ, HS f →
      0 ≤ ((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (Z : ℝ) ^ 2 / 8 * (inner2 f f).re + 3 * (Z : ℝ) ^ 2 / 8 * ‖inner2 u f‖ ^ 2)
    {p : E3 → ℂ} (hp : HS p) (hp1 : inner2 p p = 1)
    (hmin : ∀ f, HS f → inner2 f f = 1 →
      2 * ((1 / 2 : ℝ) * dirichlet p - ∫ x, (Z : ℝ) / ‖x‖ * ‖p x‖ ^ 2) +
        (∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y) ≤
      2 * ((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        ∫ x, ∫ y, ‖f x‖ ^ 2 * ‖f y‖ ^ 2 / dist x y)
    {f : E3 → ℂ} (hf : HS f) (hpf : inner2 p f = 0) :
    (∫ x, ∫ y, star (f x * p y) * (p x * f y) / (dist x y : ℂ)).re ≤
      ((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (Z : ℝ) ^ 2 / 8 * (inner2 f f).re +
        3 * (Z : ℝ) ^ 2 / 8 * ‖inner2 (uReal (Z : ℝ)) f‖ ^ 2 +
        (Z : ℝ) ^ 2 / 16 * (inner2 f f).re := by
  -- Unpack all rational conditions from goodH3!
  unfold goodH3 at hgood
  dsimp only at hgood
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hz, hn⟩, l1⟩, l2⟩, l3⟩, l0⟩, h10⟩,
    hort_q⟩, hagap_pos⟩, hrho_nn⟩, hs1lo_pos⟩, hs1hi_pos⟩, hTub_nn⟩, hgY_pos⟩, hdir_pos⟩, hTw_nn⟩,
    hD_pos⟩, hdel_pos⟩, heps2_pos⟩, hCang_pos⟩, hCrad_pos⟩, hRq_pos⟩, hLam_pos⟩,
    hs2lo_nn⟩, hs3hi_pos⟩, hg11ub_nn⟩, hg22ub_nn⟩, hres2_q⟩, hSj1_pos⟩, hSj3_pos⟩,
    hs1lo_sq⟩, hs1hi_sq⟩, hTub_sq⟩, hgY_sq⟩, hdir_sq⟩, hTw_sq⟩, hD_sq⟩,
    hs2lo_sq⟩, hs3hi_sq⟩, hg11_pos_q⟩, hg11ub_sq⟩, hg22ub_sq⟩,
    hLam1_q⟩, hLam2_q⟩, hBR_nn⟩, hIL_q⟩, hIR_q⟩, hgrid⟩, hfin_rad⟩, hfin_ang⟩ := hgood
  obtain ⟨hu, hu1, hgap⟩ := hgapZ
  have hZpos_N : 0 < Z := by omega
  have hZ0 : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZpos_N
  have hpi := Real.pi_pos
  have hnR : (0 : ℝ) < (nu z P : ℝ) := by exact_mod_cast hn
  set s : ℝ := Real.sqrt (1 / (nu z P : ℝ) / (4 * π)) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 1 / (nu z P : ℝ) / (4 * π) := Real.sq_sqrt (by positivity)
  have hs : 4 * π * s ^ 2 = 1 / (nu z P : ℝ) := by rw [hs2]; field_simp
  have hzz : 0 < z + z := by linarith
  have h3z : 0 < z + z + z := by linarith
  have h4z : 0 < z + (z + z + z) := by linarith
  have h4z' : 0 < z + z + (z + z) := by linarith
  have h6z : 0 < z + z + z + (z + z + z) := by linarith
  let φ : E3 → ℂ := phi s z P
  obtain ⟨mφ, mG, wφ⟩ := phi_H s hz P
  have hφH : HS φ := ⟨mφ, _, mG, wφ⟩
  have cast_mul : ∀ {a b : ℝ}, s ^ 2 * (4 * π * a) = b ↔ a / (nu z P : ℝ) = b := fun {a b} => by
    rw [show s ^ 2 * (4 * π * a) = (4 * π * s ^ 2) * a by ring, hs, one_div_mul_eq_div]
  have nφ : ∫ x, ‖φ x‖ ^ 2 = 1 := by
    simp_rw [φ, phi_sq]; rw [integral_const_mul, (int0 _ hzz).2]; exact cast_mul.mpr (div_self hnR.ne')
  have hφ1 : inner2 φ φ = 1 := by rw [inner_self_mass, nφ]; simp
  have hnewt : ∀ x : E3, x ≠ 0 → ∫ y, ‖φ y‖ ^ 2 / dist x y = Vv z P x :=
    fun x hx => phi_newton hz hn l1 l2 h10 hs hx
  have hV0 : ∀ x, 0 ≤ Vv z P x := fun x => by
    by_cases hx : x = 0
    · simp [Vv, hx]
    · rw [← hnewt x hx]; exact integral_nonneg fun _ => by positivity
  have hVm : Measurable (Vv z P) := (measurable_const.add (pe_meas _ _)).div measurable_norm
  have hin : ∀ (q : E3 → ℂ) x, x ≠ 0 → ∫ y, ‖q x‖ ^ 2 * ‖φ y‖ ^ 2 / dist x y = Vv z P x * ‖q x‖ ^ 2 := fun q x hx => by
    simp_rw [mul_div_assoc]; rw [integral_const_mul, hnewt x hx, mul_comm]
  have hdens : ∀ q : E3 → ℂ, ∫ x, ∫ y, ‖q x‖ ^ 2 * ‖φ y‖ ^ 2 / dist x y = ∫ x, Vv z P x * ‖q x‖ ^ 2 := fun q =>
    integral_congr_ae (by filter_upwards [ne0_ae] with x hx; exact hin q x hx)
  have hVi : ∀ q, HS q → Integrable (fun x => Vv z P x * ‖q x‖ ^ 2) := fun q hq =>
    (hpairint q φ hq hφH).integral_prod_left.congr (by filter_upwards [ne0_ae] with x hx; exact hin q x hx)
  have hCi : ∀ q, HS q → Integrable (fun x => (Z : ℝ) / ‖x‖ * ‖q x‖ ^ 2) := fun q hq => by
    obtain ⟨hq1, k, hk, hwk⟩ := hq
    exact ((coulomb_grad_bound ⟨hq1, hk, hwk⟩ 0).1.const_mul (Z : ℝ)).congr (Eventually.of_forall fun x => by simp; ring)
  have mres : MemLp (rs s Z z P) 2 := by
    refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp
      (((L2b (R1 Z z P) hz).add (L2b (R2 z P) h3z)).const_mul (s : ℂ))
    simp only [Pi.add_apply, rs]; push_cast; ring
  have hcross : ∀ q k, MemLp q 2 → (∀ i, MemLp (k i) 2) → IsWeakGrad q k → _ :=
    fun q k h1 h2 h3 => phi_cross (s := s) Z (P := P) hz h1 h2 h3
  have hort : inner2 φ (rs s Z z P) = 0 := by
    have e : inner2 φ (rs s Z z P) = ((s ^ 2 * ∫ x : E3,
        (pe (lmul P (R1 Z z P)) (z + z) ‖x‖ / ‖x‖ + pe (lmul P (R2 z P)) (z + (z + z + z)) ‖x‖ / ‖x‖) : ℝ) : ℂ) := by
      unfold inner2
      rw [← integral_const_mul, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [φ, phi, rs, ← pe_mul, star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [e, integral_add (int1 _ hzz).1 (int1 _ h4z).1, (int1 _ hzz).2, (int1 _ h4z).2]
    have hq' : (lJ (z + z) 0 (0 :: lmul P (R1 Z z P)) : ℝ) + (lJ (z + (z + z + z)) 0 (0 :: lmul P (R2 z P)) : ℝ) = 0 := by
      exact_mod_cast hort_q
    rw [← mul_add, hq']; simp
  have hres2 : ∫ x, ‖rs s Z z P x‖ ^ 2 = (res2 Z z P : ℝ) := by
    have e : ∀ x : E3, ‖rs s Z z P x‖ ^ 2 = s ^ 2 *
        (pe (lmul (R1 Z z P) (R1 Z z P)) (z + z) ‖x‖ / ‖x‖ ^ 2 +
        2 * (pe (lmul (R1 Z z P) (R2 z P)) (z + (z + z + z)) ‖x‖ / ‖x‖ ^ 2) +
        pe (lmul (R2 z P) (R2 z P)) (z + z + z + (z + z + z)) ‖x‖ / ‖x‖ ^ 2) := fun x => by
      unfold rs; rw [norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, ← pe_mul, ← pe_mul, ← pe_mul]; ring
    simp_rw [e]
    have i12 : Integrable (fun x : E3 => pe (lmul (R1 Z z P) (R1 Z z P)) (z + z) ‖x‖ / ‖x‖ ^ 2 +
        2 * (pe (lmul (R1 Z z P) (R2 z P)) (z + (z + z + z)) ‖x‖ / ‖x‖ ^ 2)) :=
      (int2 (lmul (R1 Z z P) (R1 Z z P)) hzz).1.add ((int2 (lmul (R1 Z z P) (R2 z P)) h4z).1.const_mul 2)
    rw [integral_const_mul, integral_add i12 (int2 (lmul (R2 z P) (R2 z P)) h6z).1,
      integral_add (int2 (lmul (R1 Z z P) (R1 Z z P)) hzz).1 ((int2 (lmul (R1 Z z P) (R2 z P)) h4z).1.const_mul 2), integral_const_mul,
      (int2 _ hzz).2, (int2 _ h4z).2, (int2 _ h6z).2,
      show ∀ a b d : ℝ, 4 * π * a + 2 * (4 * π * b) + 4 * π * d = 4 * π * (a + 2 * b + d) from fun _ _ _ => by ring]
    refine cast_mul.mpr ?_; unfold res2; push_cast; rfl
  have hD : ∫ x, Vv z P x * ‖φ x‖ ^ 2 = (Dq z P : ℝ) := by
    have e : ∀ x : E3, Vv z P x * ‖φ x‖ ^ 2 = s ^ 2 *
        (pe (P2 P) (z + z) ‖x‖ / ‖x‖ + pe (lmul (VP z P) (P2 P)) (z + z + (z + z)) ‖x‖ / ‖x‖) := fun x => by
      rw [show φ = phi s z P from rfl, phi_sq, ← pe_mul]; unfold Vv; ring
    simp_rw [e]
    rw [integral_const_mul, integral_add (int1 _ hzz).1 (int1 _ h4z').1, (int1 _ hzz).2, (int1 _ h4z').2, ← mul_add]
    refine cast_mul.mpr ?_; unfold Dq; push_cast; rfl
  have hD_ex : (∫ x, ∫ y, star (φ x * φ y) * (φ x * φ y) / (dist x y : ℂ)).re = (Dq z P : ℝ) := by
    have heq : ∀ x y : E3, star (φ x * φ y) * (φ x * φ y) / (dist x y : ℂ) = ((‖φ x‖ ^ 2 * ‖φ y‖ ^ 2 / dist x y : ℝ) : ℂ) := fun x y => by
      rw [← square_as_product, norm_mul, mul_pow]; push_cast; ring
    simp_rw [heq, integral_complex_ofReal, Complex.ofReal_re, hdens, hD]
  have hdir_φ : dirichlet φ = (dirq z P : ℝ) := by
    rw [he_dir mφ mG wφ]
    simp_rw [inner_self_mass, Complex.ofReal_re]
    have hsum : ∑ i : Fin 3, ∫ x : E3, ‖Gr s z P i x‖ ^ 2 = s ^ 2 * ∫ x : E3, pe (lmul (dl z P) (dl z P)) (z + z) ‖x‖ := by
      rw [← integral_finsetSum _ (fun i _ => (mG i).norm.integrable_sq), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ne0_ae] with x hx
      have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hcsum : ∑ i : Fin 3, (x i / ‖x‖) ^ 2 = 1 := by
        simp_rw [div_pow]; rw [← Finset.sum_div, coord_sum, div_self (pow_ne_zero 2 h0)]
      have hpt : ∀ i : Fin 3, ‖Gr s z P i x‖ ^ 2 = (s ^ 2 * pe (lmul (dl z P) (dl z P)) (z + z) ‖x‖) * (x i / ‖x‖) ^ 2 := fun i => by
        simp only [Gr, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pe_mul]; ring
      simp_rw [hpt, ← Finset.mul_sum, hcsum, mul_one]
    rw [hsum, (int0 _ hzz).2]
    exact cast_mul.mpr (by unfold dirq; push_cast; rfl)
  have hV1r_φ : 4 * π * ∫ r in Set.Ioi (0 : ℝ), r * (s * pe P z r) ^ 2 = (V1rq z P : ℝ) := by
    have h1 : (∫ r in Set.Ioi (0 : ℝ), r * (s * pe P z r) ^ 2) = s ^ 2 * ∫ r in Set.Ioi (0 : ℝ), pe (0 :: P2 P) (z + z) r := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by simp only [mul_pow, pe_X, ← pe_mul, P2]; ring
    rw [h1, (pe_int hzz _).2, show 4 * π * (s ^ 2 * (lJ (z + z) 0 (0 :: P2 P) : ℝ)) = s ^ 2 * (4 * π * (lJ (z + z) 0 (0 :: P2 P) : ℝ)) by ring]
    exact cast_mul.mpr (by unfold V1rq; push_cast; rfl)
  -- Energy inequality hF for minimizer p!
  have hFφ := refF (Z := (Z : ℝ)) mφ mG wφ hφ1 hcross hort
  have dφ : dirichlet φ = ∑ i, ∫ x, ‖Gr s z P i x‖ ^ 2 := by
    rw [he_dir mφ mG wφ]; simp_rw [inner_self_mass, Complex.ofReal_re]
  rw [← dφ, hD] at hFφ
  have hm := hmin φ hφH hφ1
  rw [hdens, hD] at hm
  have hpos := density_pos hp hφH
  rw [hdens, hdens, hD] at hpos
  have hF : (1 / 2 : ℝ) * dirichlet p - (∫ x, (Z : ℝ) / ‖x‖ * ‖p x‖ ^ 2) +
      (∫ x, Vv z P x * ‖p x‖ ^ 2) ≤ (muq Z z P : ℝ) := by linarith
  -- Overlaps s1, s2, s3!
  set c0_q : ℚ := (1 + c.delta) * (1 + c.eps2) * c.C_rad
  set c1_q : ℚ := (1 + c.delta) * c.C_ang
  set Z0_q : ℚ := (Z : ℚ) + c0_q
  set Z1_q : ℚ := (Z : ℚ) + c1_q
  have hZ0q_pos : (0 : ℚ) < Z0_q := by
    have : (0 : ℚ) < (Z : ℚ) := by exact_mod_cast hZpos_N
    have : (0 : ℚ) < c0_q := by positivity
    linarith
  have hZ1q_pos : (0 : ℚ) < Z1_q := by
    have : (0 : ℚ) < (Z : ℚ) := by exact_mod_cast hZpos_N
    have : (0 : ℚ) < c1_q := by positivity
    linarith
  have hZ0_pos : (0 : ℝ) < (Z0_q : ℝ) := by exact_mod_cast hZ0q_pos
  have hZ1_pos : (0 : ℝ) < (Z1_q : ℝ) := by exact_mod_cast hZ1q_pos
  set s1 : ℝ := Real.sqrt ((Z : ℝ) ^ 3 / π) * s * (4 * π * (Sjq (Z : ℚ) z P : ℝ))
  have hs1_pos : 0 < s1 := by
    have : (0 : ℝ) < (Sjq (Z : ℚ) z P : ℝ) := by exact_mod_cast hSj1_pos
    positivity
  have hs1_sq : s1 ^ 2 = 4 * (Z : ℝ) ^ 3 * (Sjq (Z : ℚ) z P : ℝ) ^ 2 / (nu z P : ℝ) := by
    simp only [s1, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z : ℝ) ^ 3 / π), hs2]; field_simp
  have hov1 : inner2 (uReal (Z : ℝ)) φ = (s1 : ℂ) := by
    have hZ_q : (0 : ℚ) < (Z : ℚ) := by exact_mod_cast hZpos_N
    simpa only [uReal, φ, s1, Sjq, Rat.cast_natCast] using inner2_uReal_phi (s := s) (a := (Z : ℚ)) hZ_q hz (P := P)
  set s3 : ℝ := Real.sqrt ((Z0_q : ℝ) ^ 3 / π) * s * (4 * π * (Sjq Z0_q z P : ℝ))
  have hs3_pos : 0 < s3 := by
    have : (0 : ℝ) < (Sjq Z0_q z P : ℝ) := by exact_mod_cast hSj3_pos
    positivity
  have hs3_sq : s3 ^ 2 = 4 * (Z0_q : ℝ) ^ 3 * (Sjq Z0_q z P : ℝ) ^ 2 / (nu z P : ℝ) := by
    simp only [s3, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z0_q : ℝ) ^ 3 / π), hs2]; field_simp
  have hov3 : inner2 (uReal (Z0_q : ℝ)) φ = (s3 : ℂ) := by
    simpa only [φ, s3, Sjq] using inner2_uReal_phi (s := s) (a := Z0_q) hZ0q_pos hz (P := P)
  set s2 : ℝ := (2 * Real.sqrt ((Z : ℝ) * (Z0_q : ℝ)) / ((Z : ℝ) + (Z0_q : ℝ))) ^ 3
  have hs2_pos : 0 < s2 := by positivity
  have hs2_sq : s2 ^ 2 = (4 * (Z : ℝ) * (Z0_q : ℝ) / ((Z : ℝ) + (Z0_q : ℝ)) ^ 2) ^ 3 := by
    dsimp only [s2]
    rw [← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, div_pow, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z : ℝ) * (Z0_q : ℝ))]
    ring
  have hov2 : inner2 (uReal (Z : ℝ)) (uReal (Z0_q : ℝ)) = (s2 : ℂ) := inner2_uReal_uReal hZ0 hZ0_pos
  -- Bound s1, s2, s3 by rationals!
  have hs1_ge_lo : (c.s1_lo : ℝ) ≤ s1 := by
    refine abs_le_of_sq_le_sq' ?_ hs1_pos.le |>.2
    rw [hs1_sq]; have : ((c.s1_lo ^ 2 : ℚ) : ℝ) ≤ ((4 * (Z : ℚ) ^ 3 * (Sjq (Z : ℚ) z P) ^ 2 / nu z P : ℚ) : ℝ) := by exact_mod_cast hs1lo_sq
    push_cast at this; linarith
  have hs1_le_hi : s1 ≤ (c.s1_hi : ℝ) := by
    refine abs_le_of_sq_le_sq' ?_ (by exact_mod_cast hs1hi_pos.le) |>.2
    rw [hs1_sq]; have : ((4 * (Z : ℚ) ^ 3 * (Sjq (Z : ℚ) z P) ^ 2 / nu z P : ℚ) : ℝ) ≤ ((c.s1_hi ^ 2 : ℚ) : ℝ) := by exact_mod_cast hs1hi_sq
    push_cast at this; linarith
  have hs2_ge_lo : (c.s2_lo : ℝ) ≤ s2 := by
    refine abs_le_of_sq_le_sq' ?_ hs2_pos.le |>.2
    rw [hs2_sq]; have : ((c.s2_lo ^ 2 : ℚ) : ℝ) ≤ (((4 * (Z : ℚ) * Z0_q / ((Z : ℚ) + Z0_q) ^ 2) ^ 3 : ℚ) : ℝ) := by exact_mod_cast hs2lo_sq
    push_cast at this; linarith
  have hs3_le_hi : s3 ≤ (c.s3_hi : ℝ) := by
    refine abs_le_of_sq_le_sq' ?_ (by exact_mod_cast hs3hi_pos.le) |>.2
    rw [hs3_sq]; have : ((4 * Z0_q ^ 3 * (Sjq Z0_q z P) ^ 2 / nu z P : ℚ) : ℝ) ≤ ((c.s3_hi ^ 2 : ℚ) : ℝ) := by exact_mod_cast hs3hi_sq
    push_cast at this; linarith
  -- Apply core_H3!
  set a : ℝ := -((muq Z z P : ℝ) + (Z : ℝ) ^ 2 / 8)
  have ha0 : 0 < a := by
    have : ((0 : ℚ) : ℝ) < ((-(muq Z z P + (Z : ℚ) ^ 2 / 8) : ℚ) : ℝ) := by exact_mod_cast hagap_pos
    push_cast at this; simp only [a]; linarith
  set w_q : ℚ := 2 * c.rho / c.s1_lo
  have hrho_R : (0 : ℝ) ≤ (c.rho : ℝ) := by exact_mod_cast hrho_nn
  have hw_le_wq : 2 * (c.rho : ℝ) / s1 ≤ (w_q : ℝ) := by
    simp only [w_q, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hs1lo_pos) hs1_ge_lo
  have hcore := core_H3 (Z := (Z : ℝ)) (a := a) (ρ := (c.rho : ℝ)) (T := (c.T_ub : ℝ)) (s := s1) (gY := (c.gY_q : ℝ))
    hZ0 mφ mG wφ hφ1 mres hVm hV0 hVi hCi hcross hort
    (by rw [hres2]; have : ((res2 Z z P : ℚ) : ℝ) ≤ (((c.rho * -(muq Z z P + (Z : ℚ) ^ 2 / 8)) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hres2_q
        push_cast at this; simp only [a]; linarith)
    (by exact_mod_cast hrho_nn) ha0 (by simp only [a]; ring) hu hu1 hgap hov1 hs1_pos
    (by exact_mod_cast hTub_nn)
    (by rw [hs1_sq]; have : ((1 - 4 * (Z : ℚ) ^ 3 * (Sjq (Z : ℚ) z P) ^ 2 / nu z P : ℚ) : ℝ) ≤ ((c.T_ub ^ 2 : ℚ) : ℝ) := by exact_mod_cast hTub_sq
        push_cast at this; linarith)
    (by exact_mod_cast hgY_pos.le)
    (by have h1 : 4 * (2 * (c.rho : ℝ) / s1) ^ 2 * ((Z : ℝ) ^ 2 + a) ≤ 4 * (w_q : ℝ) ^ 2 * ((Z : ℝ) ^ 2 + a) := by
          gcongr
        have h2 : 4 * (w_q : ℝ) ^ 2 * ((Z : ℝ) ^ 2 + a) ≤ (c.gY_q : ℝ) ^ 2 := by
          have : ((4 * w_q ^ 2 * ((Z : ℚ) ^ 2 + -(muq Z z P + (Z : ℚ) ^ 2 / 8)) : ℚ) : ℝ) ≤ ((c.gY_q ^ 2 : ℚ) : ℝ) := by exact_mod_cast hgY_sq
          push_cast at this; simp only [a]; linarith
        exact h1.trans h2)
    hp hp1 hF
  obtain ⟨hwH, hα_le, hw_L2, hdirw_le, hφf_le⟩ := hcore
  set α := inner2 φ p
  let w : E3 → ℂ := fun x => p x - α * φ x
  -- Smooth-to-H¹ exchange bound on φ:
  -- For EVERY smooth compactly supported q, bound (1 + delta) * K_φ(q - <φ, q> φ)!!
  set cc1 : ℝ := (3 / 8 : ℝ) * (Z : ℝ) ^ 2
  set cc2 : ℝ := (3 / 8 : ℝ) * (Z0_q : ℝ) ^ 2
  set M_rad : ℝ := (Z0_q : ℝ) ^ 2 / 8 + (c.Lam : ℝ)
  set M_ang : ℝ := (Z1_q : ℝ) ^ 2 / 8
  set M_max : ℝ := max M_rad M_ang
  set C_lin : ℝ := 2 * cc2 * (c.s3_hi : ℝ) * (c.g22_ub : ℝ) + 2 * cc1 * (c.s1_hi : ℝ) * (c.g11_ub : ℝ)
  set C_sq : ℝ := cc2 * (c.s3_hi : ℝ) ^ 2 + (1 + (c.delta : ℝ)) * (1 + 1 / (c.eps2 : ℝ)) * (c.C_rad : ℝ) * (V1rq z P : ℝ)
  have hphi_smooth : ∀ (q : E3 → ℂ), ContDiff ℝ 1 q → HasCompactSupport q →
      let cq := inner2 φ q
      let gq : E3 → ℂ := fun x => q x - cq * φ x
      (1 + (c.delta : ℝ)) * (∫ x, ∫ y, star (gq x * φ y) * (φ x * gq y) / (dist x y : ℂ)).re +
        (∫ x, (Z : ℝ) / ‖x‖ * ‖q x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x : E3, ∑ i : Fin 3, ‖fderiv ℝ q x (EuclideanSpace.single i 1)‖ ^ 2) +
        cc1 * ‖inner2 (uReal (Z : ℝ)) q‖ ^ 2 +
        M_max * (∫ x : E3, ‖q x‖ ^ 2) +
        C_lin * ‖cq‖ * Real.sqrt (∫ x : E3, ‖q x‖ ^ 2) +
        C_sq * ‖cq‖ ^ 2 := by
    intro q hq1 hqcs cq gq
    have hex := exchange_split_bound hZpos_N hz hn hCang_pos hRq_pos l1 l3 l0 h10 hs hgrid hBR_nn hIL_q hIR_q hq1 hqcs
    have hpy := sph_pyth_smooth hq1 hqcs
    have htwo := gap_smooth_compact_two_scale hq1 hqcs hZ0_pos hZ1_pos
    -- Bound 4*π*∫ r * ‖g0 r‖^2 via (1 + eps2) and (1 + 1/eps2)!
    have heps2_R : (0 : ℝ) < (c.eps2 : ℝ) := by exact_mod_cast heps2_pos
    have hdel_R : (0 : ℝ) < (c.delta : ℝ) := by exact_mod_cast hdel_pos
    have hCrad_R : (0 : ℝ) < (c.C_rad : ℝ) := by exact_mod_cast hCrad_pos
    have hCang_R : (0 : ℝ) < (c.C_ang : ℝ) := by exact_mod_cast hCang_pos
    obtain ⟨_, _, hF0_c, ⟨R0, hR0, hsupp_F0⟩⟩ := gap_smooth_compact_core hq1 hqcs
    have hi_r0 : IntegrableOn (fun r => r * ‖sphAvg q r‖ ^ 2) (Set.Ioi 0) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hR0.le, integrableOn_union]
      exact ⟨((continuous_id.mul (hF0_c.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
        (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le]) measurableSet_Ioi⟩
    have hi_rφ : IntegrableOn (fun r => r * (s * pe P z r) ^ 2) (Set.Ioi 0) :=
      ((pe_int hzz (0 :: P2 P)).1.const_mul (s ^ 2)).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => by simp only [mul_pow, pe_X, ← pe_mul, P2]; ring)
    have hg0_split : 4 * π * ∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg q r - cq * ((s * pe P z r : ℝ) : ℂ)‖ ^ 2 ≤
        (1 + (c.eps2 : ℝ)) * (4 * π * ∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg q r‖ ^ 2) +
        (1 + 1 / (c.eps2 : ℝ)) * ‖cq‖ ^ 2 * (V1rq z P : ℝ) := by
      have hi_lhs : IntegrableOn (fun r => r * ‖sphAvg q r - cq * ((s * pe P z r : ℝ) : ℂ)‖ ^ 2) (Set.Ioi 0) := by
        have hc : Continuous (fun r => r * ‖sphAvg q r - cq * ((s * pe P z r : ℝ) : ℂ)‖ ^ 2) :=
          continuous_id.mul ((hF0_c.sub (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul (pe_cont P z))))).norm.pow 2)
        refine ((hi_r0.const_mul 2).add (hi_rφ.const_mul (2 * ‖cq‖ ^ 2))).mono' hc.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := hr; rw [Real.norm_of_nonneg (by positivity)]
        have h1 : ‖sphAvg q r - cq * ((s * pe P z r : ℝ) : ℂ)‖ ≤ ‖sphAvg q r‖ + ‖cq‖ * |s * pe P z r| := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : ‖sphAvg q r - cq * ((s * pe P z r : ℝ) : ℂ)‖ ^ 2 ≤ 2 * ‖sphAvg q r‖ ^ 2 + 2 * ‖cq‖ ^ 2 * (s * pe P z r) ^ 2 := by
          nlinarith only [h2, sq_nonneg (‖sphAvg q r‖ - ‖cq‖ * |s * pe P z r|), sq_abs (s * pe P z r)]
        have h4 := mul_le_mul_of_nonneg_left h3 hr0.le
        have heq_r : r * (2 * ‖sphAvg q r‖ ^ 2 + 2 * ‖cq‖ ^ 2 * (s * pe P z r) ^ 2) =
            2 * (r * ‖sphAvg q r‖ ^ 2) + 2 * ‖cq‖ ^ 2 * (r * (s * pe P z r) ^ 2) := by ring
        simp only [Pi.add_apply]; linarith only [h4, heq_r]
      have hmono : ∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg q r - cq * ((s * pe P z r : ℝ) : ℂ)‖ ^ 2 ≤
          ∫ r in Set.Ioi (0 : ℝ), ((1 + (c.eps2 : ℝ)) * (r * ‖sphAvg q r‖ ^ 2) +
            (1 + 1 / (c.eps2 : ℝ)) * ‖cq‖ ^ 2 * (r * (s * pe P z r) ^ 2)) := by
        refine setIntegral_mono_on hi_lhs ((hi_r0.const_mul _).add (hi_rφ.const_mul _)) measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 < r := hr
        have h1 : ‖sphAvg q r - cq * ((s * pe P z r : ℝ) : ℂ)‖ ≤ ‖sphAvg q r‖ + ‖cq‖ * |s * pe P z r| := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : (‖sphAvg q r‖ + ‖cq‖ * |s * pe P z r|) ^ 2 ≤
            (1 + (c.eps2 : ℝ)) * ‖sphAvg q r‖ ^ 2 + (1 + 1 / (c.eps2 : ℝ)) * (‖cq‖ * |s * pe P z r|) ^ 2 := by
          have hsq := sq_nonneg (Real.sqrt (c.eps2 : ℝ) * ‖sphAvg q r‖ - (1 / Real.sqrt (c.eps2 : ℝ)) * (‖cq‖ * |s * pe P z r|))
          have hs1 : Real.sqrt (c.eps2 : ℝ) ^ 2 = (c.eps2 : ℝ) := Real.sq_sqrt heps2_R.le
          have hs2' : (1 / Real.sqrt (c.eps2 : ℝ)) ^ 2 = 1 / (c.eps2 : ℝ) := by rw [one_div, inv_pow, hs1, one_div]
          have hprod : Real.sqrt (c.eps2 : ℝ) * (1 / Real.sqrt (c.eps2 : ℝ)) = 1 :=
            mul_one_div_cancel (Real.sqrt_pos.mpr heps2_R).ne'
          nlinarith only [hsq, hs1, hs2', hprod]
        have h4 : (‖cq‖ * |s * pe P z r|) ^ 2 = ‖cq‖ ^ 2 * (s * pe P z r) ^ 2 := by rw [mul_pow, sq_abs]
        rw [h4] at h3
        have h5 := mul_le_mul_of_nonneg_left (h2.trans h3) hr0.le
        linarith only [h5]
      rw [integral_add (hi_r0.const_mul _) (hi_rφ.const_mul _), integral_const_mul, integral_const_mul] at hmono
      have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 4 * π)
      rw [← hV1r_φ]; linarith
    -- Bound cc2 * ‖inner2 u_{Z0} q‖^2 - cc1 * ‖inner2 u_Z q‖^2 via gram_two_bound on f0_perp!
    let v1 : E3 → ℂ := fun x => uReal (Z : ℝ) x - (s1 : ℂ) * φ x
    let v2 : E3 → ℂ := fun x => uReal (Z0_q : ℝ) x - (s3 : ℂ) * φ x
    let q0 : E3 → ℂ := fun x => sphAvg q ‖x‖
    let q0p : E3 → ℂ := fun x => q0 x - cq * φ x
    have huZ0_m := (uReal_memLp hZ0_pos).1
    have huZ0_1 := (uReal_memLp hZ0_pos).2
    have hv1_m : MemLp v1 2 := hu.sub (mφ.const_mul _)
    have hv2_m : MemLp v2 2 := huZ0_m.sub (mφ.const_mul _)
    have hq0_m : MemLp q0 2 := by
      have hc : Continuous q0 := hF0_c.comp continuous_norm
      have hcs0 : HasCompactSupport q0 := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R0) fun x hx => ?_
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt; exact hx (hsupp_F0 ‖x‖ hlt.le)
      exact hc.memLp_of_hasCompactSupport hcs0
    have hq0p_m : MemLp q0p 2 := hq0_m.sub (mφ.const_mul _)
    have hg11_eq : ∫ x, ‖v1 x‖ ^ 2 = 1 - s1 ^ 2 := by
      have h := sqexp hu mφ (s1 : ℂ)
      have hu_1 : ∫ x, ‖uReal (Z : ℝ) x‖ ^ 2 = 1 := by rw [inner_self_mass] at hu1; exact_mod_cast hu1
      have hip : (∫ x, star (uReal (Z : ℝ) x) * φ x) = (s1 : ℂ) := hov1
      rw [hu_1, nφ, hip, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hs1_pos.le] at h
      change ∫ x, ‖v1 x‖ ^ 2 = _ at h; linarith
    have hg22_eq : ∫ x, ‖v2 x‖ ^ 2 = 1 - s3 ^ 2 := by
      have h := sqexp huZ0_m mφ (s3 : ℂ)
      have hu_1 : ∫ x, ‖uReal (Z0_q : ℝ) x‖ ^ 2 = 1 := by rw [inner_self_mass] at huZ0_1; exact_mod_cast huZ0_1
      have hip : (∫ x, star (uReal (Z0_q : ℝ) x) * φ x) = (s3 : ℂ) := hov3
      rw [hu_1, nφ, hip, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hs3_pos.le] at h
      change ∫ x, ‖v2 x‖ ^ 2 = _ at h; linarith
    have hg12_eq : inner2 v1 v2 = ((s2 - s1 * s3 : ℝ) : ℂ) := by
      unfold inner2 v1 v2
      have h1 := ip_int hu huZ0_m; have h2 := (ip_int hu mφ).const_mul (s3 : ℂ)
      have h3 := (ip_int mφ huZ0_m).const_mul (s1 : ℂ); have h4 := (ip_int mφ mφ).const_mul ((s1 : ℂ) * (s3 : ℂ))
      have h12 : Integrable (fun x => star (uReal (Z : ℝ) x) * uReal (Z0_q : ℝ) x - (s3 : ℂ) * (star (uReal (Z : ℝ) x) * φ x)) := h1.sub h2
      have h34 : Integrable (fun x => (s1 : ℂ) * (star (φ x) * uReal (Z0_q : ℝ) x) - ((s1 : ℂ) * (s3 : ℂ)) * (star (φ x) * φ x)) := h3.sub h4
      have hpt : (fun x => star (uReal (Z : ℝ) x - (s1 : ℂ) * φ x) * (uReal (Z0_q : ℝ) x - (s3 : ℂ) * φ x)) =
          fun x => (star (uReal (Z : ℝ) x) * uReal (Z0_q : ℝ) x - (s3 : ℂ) * (star (uReal (Z : ℝ) x) * φ x)) -
            ((s1 : ℂ) * (star (φ x) * uReal (Z0_q : ℝ) x) - ((s1 : ℂ) * (s3 : ℂ)) * (star (φ x) * φ x)) := by
        ext x; simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      rw [hpt, integral_sub h12 h34, integral_sub h1 h2, integral_sub h3 h4,
        integral_const_mul, integral_const_mul, integral_const_mul]
      change inner2 (uReal (Z : ℝ)) (uReal (Z0_q : ℝ)) - (s3 : ℂ) * inner2 (uReal (Z : ℝ)) φ -
        ((s1 : ℂ) * inner2 φ (uReal (Z0_q : ℝ)) - ((s1 : ℂ) * (s3 : ℂ)) * inner2 φ φ) = _
      rw [hov2, hov1, inner_flip (uReal (Z0_q : ℝ)) φ, hov3, hφ1]
      simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    have hφq0_eq : inner2 φ q0 = cq := by
      have hstar_φ : ∀ x : E3, star (φ x) = ((s * pe P z ‖x‖ : ℝ) : ℂ) := fun x => by
        simp only [φ, phi, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      have hi_φq : Integrable (fun x : E3 => ((s * pe P z ‖x‖ : ℝ) : ℂ) * q x) :=
        (mφ.star.integrable_mul (hq1.continuous.memLp_of_hasCompactSupport (p := 2) hqcs)).congr
          (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply, Pi.star_apply]; rw [hstar_φ x])
      have h1 := hpy.2.2 (fun r => ((s * pe P z r : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp (continuous_const.mul (pe_cont P z))) hi_φq
      have hi_diff : Integrable (fun x : E3 => ((s * pe P z ‖x‖ : ℝ) : ℂ) * (q x - sphAvg q ‖x‖)) :=
        (hi_φq.sub h1.1).congr (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)
      have hz := sphAvg_int_zero hq1 (fun r => ((s * pe P z r : ℝ) : ℂ)) hi_diff
      have heq : ∫ x, ((s * pe P z ‖x‖ : ℝ) : ℂ) * q x = ∫ x, ((s * pe P z ‖x‖ : ℝ) : ℂ) * q0 x := by
        have hsub_i := integral_sub hi_φq h1.1
        have hsub : (fun x => ((s * pe P z ‖x‖ : ℝ) : ℂ) * q x - ((s * pe P z ‖x‖ : ℝ) : ℂ) * q0 x) =
            fun x => ((s * pe P z ‖x‖ : ℝ) : ℂ) * (q x - sphAvg q ‖x‖) := by ext x; simp [q0]; ring
        rw [hsub, hz] at hsub_i; exact sub_eq_zero.mp hsub_i.symm
      unfold cq inner2
      rw [show (∫ x, star (φ x) * q0 x) = ∫ x, ((s * pe P z ‖x‖ : ℝ) : ℂ) * q0 x from
        integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hstar_φ x]),
        ← heq]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hstar_φ x])
    have hq0p_norm : ∫ x, ‖q0p x‖ ^ 2 ≤ 4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg q r‖ ^ 2 := by
      have hsq := sqexp hq0_m mφ cq
      have hq0_φ : (∫ x, star (q0 x) * φ x) = star cq := by
        change inner2 q0 φ = _; rw [inner_flip, hφq0_eq]
      rw [hq0_φ, nφ, mul_one, show (cq * star cq).re = ‖cq‖ ^ 2 by rw [mul_comm, ← square_as_product, Complex.ofReal_re]] at hsq
      have hrad : ∫ x, ‖q0 x‖ ^ 2 = 4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg q r‖ ^ 2 :=
        int_radial (fun r => ‖sphAvg q r‖ ^ 2)
      change ∫ x, ‖q0p x‖ ^ 2 = _ at hsq
      linarith [sq_nonneg ‖cq‖, hrad]
    have hq0p_norm_le_q : ∫ x, ‖q0p x‖ ^ 2 ≤ ∫ x, ‖q x‖ ^ 2 := by
      have : 0 ≤ ∫ x, ‖q x - sphAvg q ‖x‖‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      linarith [hpy.1]
    have hu_q0 : ∀ (a_r : ℝ), 0 < a_r → inner2 (uReal a_r) q0 = inner2 (uReal a_r) q := fun a_r ha_r => by
      have hstar_u : ∀ x : E3, star (uReal a_r x) = ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * ‖x‖) : ℝ) : ℂ) := fun x => by
        simp only [uReal, Complex.star_def, Complex.conj_ofReal]
      have hi_uq : Integrable (fun x : E3 => ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * ‖x‖) : ℝ) : ℂ) * q x) :=
        ((uReal_memLp ha_r).1.star.integrable_mul (hq1.continuous.memLp_of_hasCompactSupport (p := 2) hqcs)).congr
          (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply, Pi.star_apply]; rw [hstar_u x])
      have hcont_u : Continuous (fun r : ℝ => ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * r) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      have h1 := hpy.2.2 (fun r => ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * r) : ℝ) : ℂ)) hcont_u hi_uq
      have hi_diff : Integrable (fun x : E3 => ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * ‖x‖) : ℝ) : ℂ) * (q x - sphAvg q ‖x‖)) :=
        (hi_uq.sub h1.1).congr (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)
      have hz := sphAvg_int_zero hq1 (fun r => ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * r) : ℝ) : ℂ)) hi_diff
      have heq := integral_sub hi_uq h1.1
      have hsub : (fun x => ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * ‖x‖) : ℝ) : ℂ) * q x -
          ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * ‖x‖) : ℝ) : ℂ) * q0 x) =
          fun x => ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * ‖x‖) : ℝ) : ℂ) * (q x - sphAvg q ‖x‖) := by ext x; simp [q0]; ring
      rw [hsub, hz] at heq
      unfold inner2
      have e1 : (∫ x, star (uReal a_r x) * q0 x) = ∫ x, ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * ‖x‖) : ℝ) : ℂ) * q0 x :=
        integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hstar_u x])
      have e2 : (∫ x, star (uReal a_r x) * q x) = ∫ x, ((Real.sqrt (a_r ^ 3 / π) * Real.exp (-a_r * ‖x‖) : ℝ) : ℂ) * q x :=
        integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hstar_u x])
      rw [e1, e2]; exact (sub_eq_zero.mp heq.symm).symm
    have hφq0p : inner2 φ q0p = 0 := by
      unfold inner2 q0p
      rw [show (fun x => star (φ x) * (q0 x - cq * φ x)) = fun x => star (φ x) * q0 x - cq * (star (φ x) * φ x) by ext x; ring,
        integral_sub (ip_int mφ hq0_m) ((ip_int mφ mφ).const_mul cq), integral_const_mul]
      change inner2 φ q0 - cq * inner2 φ φ = 0
      rw [hφq0_eq, hφ1, mul_one, sub_self]
    have hv1_q0p : inner2 v1 q0p = inner2 (uReal (Z : ℝ)) q - (s1 : ℂ) * cq := by
      change ∫ x, star (uReal (Z : ℝ) x - (s1 : ℂ) * φ x) * q0p x = _
      have h1 := ip_int hu hq0p_m; have h2 := (ip_int mφ hq0p_m).const_mul (s1 : ℂ)
      rw [show (fun x => star (uReal (Z : ℝ) x - (s1 : ℂ) * φ x) * q0p x) =
          fun x => star (uReal (Z : ℝ) x) * q0p x - (s1 : ℂ) * (star (φ x) * q0p x) by
        ext x; simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring,
        integral_sub h1 h2, integral_const_mul]
      change inner2 (uReal (Z : ℝ)) q0p - (s1 : ℂ) * inner2 φ q0p = _
      rw [hφq0p, mul_zero, sub_zero]
      change ∫ x, star (uReal (Z : ℝ) x) * (q0 x - cq * φ x) = _
      rw [show (fun x => star (uReal (Z : ℝ) x) * (q0 x - cq * φ x)) =
          fun x => star (uReal (Z : ℝ) x) * q0 x - cq * (star (uReal (Z : ℝ) x) * φ x) by ext x; ring,
        integral_sub (ip_int hu hq0_m) ((ip_int hu mφ).const_mul cq), integral_const_mul]
      change inner2 (uReal (Z : ℝ)) q0 - cq * inner2 (uReal (Z : ℝ)) φ = _
      rw [hu_q0 (Z : ℝ) hZ0, hov1]; ring
    have hv2_q0p : inner2 v2 q0p = inner2 (uReal (Z0_q : ℝ)) q - (s3 : ℂ) * cq := by
      change ∫ x, star (uReal (Z0_q : ℝ) x - (s3 : ℂ) * φ x) * q0p x = _
      have h1 := ip_int huZ0_m hq0p_m; have h2 := (ip_int mφ hq0p_m).const_mul (s3 : ℂ)
      rw [show (fun x => star (uReal (Z0_q : ℝ) x - (s3 : ℂ) * φ x) * q0p x) =
          fun x => star (uReal (Z0_q : ℝ) x) * q0p x - (s3 : ℂ) * (star (φ x) * q0p x) by
        ext x; simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring,
        integral_sub h1 h2, integral_const_mul]
      change inner2 (uReal (Z0_q : ℝ)) q0p - (s3 : ℂ) * inner2 φ q0p = _
      rw [hφq0p, mul_zero, sub_zero]
      change ∫ x, star (uReal (Z0_q : ℝ) x) * (q0 x - cq * φ x) = _
      rw [show (fun x => star (uReal (Z0_q : ℝ) x) * (q0 x - cq * φ x)) =
          fun x => star (uReal (Z0_q : ℝ) x) * q0 x - cq * (star (uReal (Z0_q : ℝ) x) * φ x) by ext x; ring,
        integral_sub (ip_int huZ0_m hq0_m) ((ip_int huZ0_m mφ).const_mul cq), integral_const_mul]
      change inner2 (uReal (Z0_q : ℝ)) q0 - cq * inner2 (uReal (Z0_q : ℝ)) φ = _
      rw [hu_q0 (Z0_q : ℝ) hZ0_pos, hov3]; ring
    -- Apply gram_two_bound!
    set g11_q : ℚ := 1 - 4 * (Z : ℚ) ^ 3 * (Sjq (Z : ℚ) z P) ^ 2 / nu z P
    set g22_q : ℚ := 1 - 4 * Z0_q ^ 3 * (Sjq Z0_q z P) ^ 2 / nu z P
    set g12_lo_q : ℚ := max 0 (c.s2_lo - c.s1_hi * c.s3_hi)
    set det_ub_q : ℚ := g11_q * g22_q - g12_lo_q ^ 2
    have hg11_cast : 1 - s1 ^ 2 = (g11_q : ℝ) := by rw [hs1_sq]; simp only [g11_q]; push_cast; ring
    have hg22_cast : 1 - s3 ^ 2 = (g22_q : ℝ) := by rw [hs3_sq]; simp only [g22_q]; push_cast; ring
    have hdet_le : (g11_q : ℝ) * (g22_q : ℝ) - ‖inner2 v1 v2‖ ^ 2 ≤ (det_ub_q : ℝ) := by
      rw [hg12_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hlo : (g12_lo_q : ℝ) ^ 2 ≤ (s2 - s1 * s3) ^ 2 := by
        simp only [g12_lo_q, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul]
        by_cases h0 : (c.s2_lo : ℝ) - (c.s1_hi : ℝ) * (c.s3_hi : ℝ) ≤ 0
        · rw [max_eq_left h0, zero_pow two_ne_zero]; exact sq_nonneg _
        · push Not at h0; rw [max_eq_right h0.le]
          have hle : (c.s2_lo : ℝ) - (c.s1_hi : ℝ) * (c.s3_hi : ℝ) ≤ s2 - s1 * s3 := by
            have : s1 * s3 ≤ (c.s1_hi : ℝ) * (c.s3_hi : ℝ) :=
              mul_le_mul hs1_le_hi hs3_le_hi hs3_pos.le (by exact_mod_cast hs1hi_pos.le)
            linarith
          exact pow_le_pow_left₀ h0.le hle 2
      simp only [det_ub_q, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow]; linarith
    have hgram := gram_two_bound hv1_m hv2_m hq0p_m (hg11_eq.trans hg11_cast) (hg22_eq.trans hg22_cast)
      (by exact_mod_cast hg11_pos_q) hdet_le
      (by have : ((det_ub_q * ((3 / 8 : ℚ) * Z0_q ^ 2) : ℚ) : ℝ) ≤ ((c.Lam * g11_q : ℚ) : ℝ) := by exact_mod_cast hLam1_q
          push_cast at this; simpa only [cc2] using this)
      (by have : ((det_ub_q * ((3 / 8 : ℚ) * (Z : ℚ) ^ 2) * ((3 / 8 : ℚ) * Z0_q ^ 2) : ℚ) : ℝ) ≤
            ((c.Lam ^ 2 + c.Lam * (g11_q * ((3 / 8 : ℚ) * (Z : ℚ) ^ 2) - g22_q * ((3 / 8 : ℚ) * Z0_q ^ 2)) : ℚ) : ℝ) := by
            exact_mod_cast hLam2_q
          push_cast at this; simpa only [cc1, cc2] using this)
      (by exact_mod_cast hLam_pos) (by positivity) (by positivity)
    -- Bound the cq perturbation on uReal Z0 and uReal Z!
    have hv1_b : ‖inner2 v1 q0p‖ ≤ (c.g11_ub : ℝ) * Real.sqrt (∫ x, ‖q x‖ ^ 2) := by
      have h1 : ‖inner2 v1 q0p‖ ^ 2 ≤ (c.g11_ub : ℝ) ^ 2 * ∫ x, ‖q x‖ ^ 2 := by
        calc ‖inner2 v1 q0p‖ ^ 2 ≤ (∫ x, ‖v1 x‖ ^ 2) * (∫ x, ‖q0p x‖ ^ 2) := cs hv1_m hq0p_m
          _ ≤ (c.g11_ub : ℝ) ^ 2 * ∫ x, ‖q x‖ ^ 2 := by
              rw [hg11_eq, hg11_cast]
              have hg11_le : (g11_q : ℝ) ≤ (c.g11_ub : ℝ) ^ 2 := by exact_mod_cast hg11ub_sq
              exact mul_le_mul hg11_le hq0p_norm_le_q (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      have hrt := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by exact_mod_cast hg11ub_nn)] at hrt
      exact hrt
    have hv2_b : ‖inner2 v2 q0p‖ ≤ (c.g22_ub : ℝ) * Real.sqrt (∫ x, ‖q x‖ ^ 2) := by
      have h1 : ‖inner2 v2 q0p‖ ^ 2 ≤ (c.g22_ub : ℝ) ^ 2 * ∫ x, ‖q x‖ ^ 2 := by
        calc ‖inner2 v2 q0p‖ ^ 2 ≤ (∫ x, ‖v2 x‖ ^ 2) * (∫ x, ‖q0p x‖ ^ 2) := cs hv2_m hq0p_m
          _ ≤ (c.g22_ub : ℝ) ^ 2 * ∫ x, ‖q x‖ ^ 2 := by
              rw [hg22_eq, hg22_cast]
              have hg22_le : (g22_q : ℝ) ≤ (c.g22_ub : ℝ) ^ 2 := by exact_mod_cast hg22ub_sq
              exact mul_le_mul hg22_le hq0p_norm_le_q (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      have hrt := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by exact_mod_cast hg22ub_nn)] at hrt
      exact hrt
    have hov_diff : cc2 * ‖inner2 (uReal (Z0_q : ℝ)) q‖ ^ 2 - cc1 * ‖inner2 (uReal (Z : ℝ)) q‖ ^ 2 ≤
        (c.Lam : ℝ) * (4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg q r‖ ^ 2) +
        C_lin * ‖cq‖ * Real.sqrt (∫ x, ‖q x‖ ^ 2) + cc2 * (c.s3_hi : ℝ) ^ 2 * ‖cq‖ ^ 2 := by
      have hu2_le : ‖inner2 (uReal (Z0_q : ℝ)) q‖ ^ 2 ≤ ‖inner2 v2 q0p‖ ^ 2 +
          2 * (c.s3_hi : ℝ) * ‖cq‖ * ((c.g22_ub : ℝ) * Real.sqrt (∫ x, ‖q x‖ ^ 2)) + (c.s3_hi : ℝ) ^ 2 * ‖cq‖ ^ 2 := by
        have h1 : inner2 (uReal (Z0_q : ℝ)) q = inner2 v2 q0p + (s3 : ℂ) * cq := by rw [hv2_q0p]; ring
        have h2 : ‖inner2 (uReal (Z0_q : ℝ)) q‖ ≤ ‖inner2 v2 q0p‖ + s3 * ‖cq‖ := by
          rw [h1]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs3_pos.le]
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have h4 : s3 * ‖cq‖ ≤ (c.s3_hi : ℝ) * ‖cq‖ := mul_le_mul_of_nonneg_right hs3_le_hi (norm_nonneg _)
        have h5 : s3 ^ 2 ≤ (c.s3_hi : ℝ) ^ 2 := pow_le_pow_left₀ hs3_pos.le hs3_le_hi 2
        have hs3hi_R : (0 : ℝ) ≤ (c.s3_hi : ℝ) := by exact_mod_cast hs3hi_pos.le
        have h4b : s3 * ‖cq‖ * ‖inner2 v2 q0p‖ ≤ (c.s3_hi : ℝ) * ‖cq‖ * ((c.g22_ub : ℝ) * Real.sqrt (∫ x, ‖q x‖ ^ 2)) :=
          mul_le_mul h4 hv2_b (norm_nonneg _) (mul_nonneg hs3hi_R (norm_nonneg _))
        have h5b : (s3 * ‖cq‖) ^ 2 ≤ (c.s3_hi : ℝ) ^ 2 * ‖cq‖ ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
        nlinarith only [h3, h4b, h5b]
      have hu1_ge : ‖inner2 v1 q0p‖ ^ 2 - 2 * (c.s1_hi : ℝ) * ‖cq‖ * ((c.g11_ub : ℝ) * Real.sqrt (∫ x, ‖q x‖ ^ 2)) ≤
          ‖inner2 (uReal (Z : ℝ)) q‖ ^ 2 := by
        have h1 : inner2 (uReal (Z : ℝ)) q = inner2 v1 q0p + (s1 : ℂ) * cq := by rw [hv1_q0p]; ring
        have h2 : ‖inner2 (uReal (Z : ℝ)) q‖ ^ 2 = ‖inner2 v1 q0p‖ ^ 2 +
            2 * (star (inner2 v1 q0p) * ((s1 : ℂ) * cq)).re + s1 ^ 2 * ‖cq‖ ^ 2 := by
          rw [h1]
          have hre_id : ((2 * (star (inner2 v1 q0p) * ((s1 : ℂ) * cq)).re : ℝ) : ℂ) =
              star (inner2 v1 q0p) * ((s1 : ℂ) * cq) + star (star (inner2 v1 q0p) * ((s1 : ℂ) * cq)) := by
            rw [Complex.star_def, Complex.add_conj]
          apply Complex.ofReal_injective
          rw [Complex.ofReal_add, Complex.ofReal_add, hre_id, Complex.ofReal_mul (s1 ^ 2),
            square_as_product, square_as_product, square_as_product, Complex.ofReal_pow]
          simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]; ring
        have hre : -(s1 * ‖cq‖ * ‖inner2 v1 q0p‖) ≤ (star (inner2 v1 q0p) * ((s1 : ℂ) * cq)).re := by
          have := (abs_le.mp (Complex.abs_re_le_norm (star (inner2 v1 q0p) * ((s1 : ℂ) * cq)))).1
          rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs1_pos.le] at this; linarith only [this]
        have hs1hi_R : (0 : ℝ) ≤ (c.s1_hi : ℝ) := by exact_mod_cast hs1hi_pos.le
        have h3 : s1 * ‖cq‖ * ‖inner2 v1 q0p‖ ≤ (c.s1_hi : ℝ) * ‖cq‖ * ((c.g11_ub : ℝ) * Real.sqrt (∫ x, ‖q x‖ ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hs1_le_hi (norm_nonneg _)) hv1_b (norm_nonneg _) (by positivity)
        have hsq_nn : 0 ≤ s1 ^ 2 * ‖cq‖ ^ 2 := by positivity
        linarith only [h2, hre, h3, hsq_nn]
      have hlam_R : 0 ≤ (c.Lam : ℝ) := by exact_mod_cast hLam_pos.le
      have hgram' : cc2 * ‖inner2 v2 q0p‖ ^ 2 - cc1 * ‖inner2 v1 q0p‖ ^ 2 ≤
          (c.Lam : ℝ) * (4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg q r‖ ^ 2) :=
        hgram.trans (mul_le_mul_of_nonneg_left hq0p_norm hlam_R)
      have hcc1_nn : 0 ≤ cc1 := by positivity
      have hcc2_nn : 0 ≤ cc2 := by positivity
      have hm2 := mul_le_mul_of_nonneg_left hu2_le hcc2_nn
      have hm1 := mul_le_mul_of_nonneg_left hu1_ge hcc1_nn
      simp only [C_lin]
      linarith only [hgram', hm2, hm1]
    -- Combine EVERYTHING!
    have hZ_att : ∫ x : E3, (Z : ℝ) / ‖x‖ * ‖q x‖ ^ 2 = (Z : ℝ) * ∫ x : E3, (1 : ℝ) / ‖x‖ * ‖q x‖ ^ 2 := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hM_comb : M_rad * (4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg q r‖ ^ 2) +
        M_ang * (∫ x : E3, ‖q x - sphAvg q ‖x‖‖ ^ 2) ≤ M_max * (∫ x : E3, ‖q x‖ ^ 2) := by
      rw [hpy.1]
      have h1 : 0 ≤ 4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg q r‖ ^ 2 :=
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun r _ => by positivity)
      have h2 : 0 ≤ ∫ x : E3, ‖q x - sphAvg q ‖x‖‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hm1 := mul_le_mul_of_nonneg_right (le_max_left M_rad M_ang) h1
      have hm2 := mul_le_mul_of_nonneg_right (le_max_right M_rad M_ang) h2
      linarith only [hm1, hm2]
    have htwo' : ((Z0_q : ℝ) - (Z : ℝ)) * (4 * π * ∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg q r‖ ^ 2) +
        ((Z1_q : ℝ) - (Z : ℝ)) * (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖q x - sphAvg q ‖x‖‖ ^ 2) +
        (Z : ℝ) * (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖q x‖ ^ 2) ≤
        (1 / 2 : ℝ) * (∫ x : E3, ∑ i : Fin 3, ‖fderiv ℝ q x (EuclideanSpace.single i 1)‖ ^ 2) +
        ((Z0_q : ℝ) ^ 2 / 8) * (4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖sphAvg q r‖ ^ 2) +
        ((Z1_q : ℝ) ^ 2 / 8) * (∫ x : E3, ‖q x - sphAvg q ‖x‖‖ ^ 2) +
        cc2 * ‖inner2 (uReal (Z0_q : ℝ)) q‖ ^ 2 := by
      rw [hpy.1, hpy.2.1] at htwo
      rw [hpy.2.1]
      simp only [cc2, mul_add, sub_mul, sub_div] at htwo ⊢
      linarith only [htwo]
    have hex_scaled : (1 + (c.delta : ℝ)) * (∫ x, ∫ y, star (gq x * φ y) * (φ x * gq y) / (dist x y : ℂ)).re ≤
        ((Z0_q : ℝ) - (Z : ℝ)) * (4 * π * ∫ r in Set.Ioi (0 : ℝ), r * ‖sphAvg q r‖ ^ 2) +
        ((Z1_q : ℝ) - (Z : ℝ)) * (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖q x - sphAvg q ‖x‖‖ ^ 2) +
        (1 + (c.delta : ℝ)) * (1 + 1 / (c.eps2 : ℝ)) * (c.C_rad : ℝ) * (V1rq z P : ℝ) * ‖cq‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ 1 + (c.delta : ℝ))
      have h2 := mul_le_mul_of_nonneg_left hg0_split (by positivity : 0 ≤ (1 + (c.delta : ℝ)) * (c.C_rad : ℝ))
      have hz0 : (Z0_q : ℝ) - (Z : ℝ) = (1 + (c.delta : ℝ)) * (1 + (c.eps2 : ℝ)) * (c.C_rad : ℝ) := by
        simp only [Z0_q, c0_q]; push_cast; ring
      have hz1 : (Z1_q : ℝ) - (Z : ℝ) = (1 + (c.delta : ℝ)) * (c.C_ang : ℝ) := by
        simp only [Z1_q, c1_q]; push_cast; ring
      rw [hz0, hz1]; linarith only [h1, h2]
    rw [hZ_att]; simp only [M_rad, M_ang, C_sq, add_mul] at hM_comb ⊢
    linarith only [hex_scaled, htwo', hM_comb, hov_diff]
  -- Pass hphi_smooth from C¹_c to f ∈ H¹ using hphi_smooth_to_H1!
  have hMmax_nn : 0 ≤ M_max := le_trans (by positivity : 0 ≤ M_ang) (le_max_right _ _)
  have hClin_nn : 0 ≤ C_lin := by
    have : (0 : ℝ) ≤ c.s3_hi := by exact_mod_cast hs3hi_pos.le
    have : (0 : ℝ) ≤ c.g22_ub := by exact_mod_cast hg22ub_nn
    have : (0 : ℝ) ≤ c.s1_hi := by exact_mod_cast hs1hi_pos.le
    have : (0 : ℝ) ≤ c.g11_ub := by exact_mod_cast hg11ub_nn
    positivity
  have hphi_H1 := hphi_smooth_to_H1 hφH nφ hu hCi hMmax_nn hClin_nn hphi_smooth hf
  obtain ⟨hf_m, gf, hgf, hwf⟩ := hf
  -- Final transfer from φ to minimizer p = α • φ + w using he_riesz!
  obtain ⟨K, hK, hnK, hK_id⟩ := he_riesz
  let T : (E3 → ℂ) → (E3 → ℂ) → E3 → ℂ := fun u v z => ∫ x, (K z x : ℂ) * (star (u x) * v x)
  have hT_L2 : ∀ u v, HS u → HS v → MemLp (T u v) 2 ∧
      (∫ z, ‖T u v z‖ ^ 2) = (∫ x, ∫ y, star (v x * u y) * (u x * v y) / (dist x y : ℂ)).re := by
    intro u v hu' hv'
    have hm : AEStronglyMeasurable (T u v) :=
      he_Ksymm K hK (fun x => star (u x) * v x) (hu'.1.aestronglyMeasurable.star.mul hv'.1.aestronglyMeasurable)
    have hadj : ∀ z, T v u z = star (T u v z) := fun z => he_Kadj K u v z
    obtain ⟨hh1, hh2⟩ := he_Kpair hpairint K hK hnK hK_id v u u v hv' hu' hu' hv'
    have hL2 : MemLp (T u v) 2 := (memLp_two_iff_integrable_sq_norm hm).mpr
      (hh1.norm.congr (Eventually.of_forall fun z => by
        change ‖T v u z * T u v z‖ = ‖T u v z‖ ^ 2
        rw [hadj z, norm_mul, norm_star, sq]))
    refine ⟨hL2, ?_⟩
    have hrew : (∫ z, T v u z * T u v z) = ((∫ z, ‖T u v z‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hadj, ← square_as_product, integral_complex_ofReal]
    rw [hrew] at hh2
    exact_mod_cast (congrArg Complex.re hh2)
  have hT_inner : ∀ u1 v1 u2 v2, HS u1 → HS v1 → HS u2 → HS v2 →
      inner2 (T u1 v1) (T u2 v2) = ∫ x, ∫ y, star (v1 x * u2 y) * (u1 x * v2 y) / (dist x y : ℂ) := by
    intro u1 v1 u2 v2 hu1 hv1 hu2 hv2
    have hadj : ∀ z, T v1 u1 z = star (T u1 v1 z) := fun z => he_Kadj K u1 v1 z
    have h2 := (he_Kpair hpairint K hK hnK hK_id v1 u2 u1 v2 hv1 hu2 hu1 hv2).2
    unfold inner2
    have heq : (∫ z, star (T u1 v1 z) * T u2 v2 z) = ∫ z, T v1 u1 z * T u2 v2 z :=
      integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [hadj z])
    rw [heq]; exact h2
  have hfH : HS f := ⟨hf_m, gf, hgf, hwf⟩
  set cf := inner2 φ f
  let gf0 : E3 → ℂ := fun x => f x - cf * φ x
  have hgf0_H : HS gf0 := by
    have heq : gf0 = f + (-cf) • φ := by ext x; simp [gf0, Pi.add_apply, Pi.smul_apply]; ring
    rw [heq]; exact ⟨hf_m.add (mφ.const_smul _), gf + (-cf) • Gr s z P,
      fun i => (hgf i).add ((mG i).const_smul (-cf)), he_grad_linear hf_m hgf hwf mφ mG wφ _⟩
  let B : E3 → ℂ := fun z => star α * T φ gf0 z + (star α * cf) * T φ φ z + T w f z
  have hB_L2 : MemLp B 2 :=
    (((hT_L2 φ gf0 hφH hgf0_H).1.const_mul (star α)).add
      ((hT_L2 φ φ hφH hφH).1.const_mul (star α * cf))).add (hT_L2 w f hwH hfH).1
  have hT_diff_zero : ∫ z, ‖T p f z - B z‖ ^ 2 = 0 := by
    let cs4 : Fin 4 → ℂ := fun i => match i with | 0 => 1 | 1 => -star α | 2 => -(star α * cf) | 3 => -1
    let us4 : Fin 4 → E3 → ℂ := fun i => match i with | 0 => p | 1 => φ | 2 => φ | 3 => w
    let vs4 : Fin 4 → E3 → ℂ := fun i => match i with | 0 => f | 1 => gf0 | 2 => φ | 3 => f
    have hus4 : ∀ i, HS (us4 i) := fun i => by fin_cases i <;> assumption
    have hvs4 : ∀ i, HS (vs4 i) := fun i => by fin_cases i <;> assumption
    have hsum_eq : ∀ z, T p f z - B z = ∑ i : Fin 4, cs4 i * T (us4 i) (vs4 i) z := fun z => by
      simp only [Fin.sum_univ_four, cs4, us4, vs4, B]; ring
    have hzero_pt : ∀ x, ∑ i : Fin 4, cs4 i * (star (us4 i x) * vs4 i x) = 0 := fun x => by
      simp only [Fin.sum_univ_four, cs4, us4, vs4, w, gf0, star_sub, star_mul]; ring
    have hT4_m : ∀ i, MemLp (T (us4 i) (vs4 i)) 2 := fun i => (hT_L2 _ _ (hus4 i) (hvs4 i)).1
    have hpair_int4 : ∀ i j : Fin 4,
        Integrable (fun q : E3 × E3 => (star (cs4 i) * cs4 j) *
          (star (vs4 i q.1 * us4 j q.2) * (us4 i q.1 * vs4 j q.2) / (dist q.1 q.2 : ℂ))) (volume.prod volume) := by
      intro i j
      have hm : AEStronglyMeasurable (fun q : E3 × E3 =>
          star (vs4 i q.1 * us4 j q.2) * (us4 i q.1 * vs4 j q.2) / (dist q.1 q.2 : ℂ)) (volume.prod volume) := by
        have m1 := ((hvs4 i).1.aestronglyMeasurable.comp_fst.mul (hus4 j).1.aestronglyMeasurable.comp_snd).star
        have m2 := (hus4 i).1.aestronglyMeasurable.comp_fst.mul (hvs4 j).1.aestronglyMeasurable.comp_snd
        have hinv : AEStronglyMeasurable (fun q : E3 × E3 => (dist q.1 q.2 : ℂ)⁻¹) (volume.prod volume) :=
          (Complex.continuous_ofReal.comp (continuous_dist (α := E3))).measurable.inv.aestronglyMeasurable
        exact ((m1.mul m2).mul hinv).congr (Eventually.of_forall fun q => (div_eq_mul_inv _ _).symm)
      have hdom : Integrable (fun q : E3 × E3 =>
          star (vs4 i q.1 * us4 j q.2) * (us4 i q.1 * vs4 j q.2) / (dist q.1 q.2 : ℂ)) (volume.prod volume) := by
        refine (((hpairint (vs4 i) (us4 j) (hvs4 i) (hus4 j)).add
          (hpairint (us4 i) (vs4 j) (hus4 i) (hvs4 j))).const_mul (1 / 2 : ℝ)).mono' hm (Eventually.of_forall fun q => ?_)
        rw [norm_div, norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg dist_nonneg]
        have hpt : ‖vs4 i q.1‖ * ‖us4 j q.2‖ * (‖us4 i q.1‖ * ‖vs4 j q.2‖) ≤
            (1 / 2 : ℝ) * (‖vs4 i q.1‖ ^ 2 * ‖us4 j q.2‖ ^ 2 + ‖us4 i q.1‖ ^ 2 * ‖vs4 j q.2‖ ^ 2) := by
          nlinarith only [sq_nonneg (‖vs4 i q.1‖ * ‖us4 j q.2‖ - ‖us4 i q.1‖ * ‖vs4 j q.2‖)]
        have := div_le_div_of_nonneg_right hpt (dist_nonneg (x := q.1) (y := q.2))
        simp only [Pi.add_apply]
        linarith only [this, show (1 / 2 : ℝ) * (‖vs4 i q.1‖ ^ 2 * ‖us4 j q.2‖ ^ 2 + ‖us4 i q.1‖ ^ 2 * ‖vs4 j q.2‖ ^ 2) / dist q.1 q.2 =
            (1 / 2 : ℝ) * (‖vs4 i q.1‖ ^ 2 * ‖us4 j q.2‖ ^ 2 / dist q.1 q.2 + ‖us4 i q.1‖ ^ 2 * ‖vs4 j q.2‖ ^ 2 / dist q.1 q.2) by ring]
      exact hdom.const_mul _
    have hexp_pt : ∀ z, ‖T p f z - B z‖ ^ 2 =
        (∑ i : Fin 4, ∑ j : Fin 4, (star (cs4 i) * cs4 j) * (star (T (us4 i) (vs4 i) z) * T (us4 j) (vs4 j) z)).re := fun z => by
      rw [hsum_eq z]
      have h1 : ((‖∑ i : Fin 4, cs4 i * T (us4 i) (vs4 i) z‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin 4, ∑ j : Fin 4, (star (cs4 i) * cs4 j) * (star (T (us4 i) (vs4 i) z) * T (us4 j) (vs4 j) z) := by
        rw [square_as_product, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul]; ring
      rw [← h1, Complex.ofReal_re]
    simp_rw [hexp_pt]
    have hint_ij : ∀ i j : Fin 4, Integrable (fun z => (star (cs4 i) * cs4 j) * (star (T (us4 i) (vs4 i) z) * T (us4 j) (vs4 j) z)) :=
      fun i j => (ip_int (hT4_m i) (hT4_m j)).const_mul _
    have hint_sum : Integrable (fun z => ∑ i : Fin 4, ∑ j : Fin 4,
        (star (cs4 i) * cs4 j) * (star (T (us4 i) (vs4 i) z) * T (us4 j) (vs4 j) z)) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j
    simp_rw [← Complex.reCLM_apply]
    rw [Complex.reCLM.integral_comp_comm hint_sum, Complex.reCLM_apply]
    have hC0 : (∫ z, ∑ i : Fin 4, ∑ j : Fin 4,
        (star (cs4 i) * cs4 j) * (star (T (us4 i) (vs4 i) z) * T (us4 j) (vs4 j) z)) = 0 := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
      have hrew : ∀ i : Fin 4, (∫ z, ∑ j : Fin 4,
          (star (cs4 i) * cs4 j) * (star (T (us4 i) (vs4 i) z) * T (us4 j) (vs4 j) z)) =
          ∑ j : Fin 4, ∫ q : E3 × E3, (star (cs4 i) * cs4 j) *
            (star (vs4 i q.1 * us4 j q.2) * (us4 i q.1 * vs4 j q.2) / (dist q.1 q.2 : ℂ)) ∂(volume.prod volume) := fun i => by
        rw [integral_finsetSum _ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, show (∫ z, star (T (us4 i) (vs4 i) z) * T (us4 j) (vs4 j) z) =
            inner2 (T (us4 i) (vs4 i)) (T (us4 j) (vs4 j)) from rfl,
          hT_inner _ _ _ _ (hus4 i) (hvs4 i) (hus4 j) (hvs4 j),
          integral_prod _ (hpair_int4 i j), ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => (integral_const_mul _ _).symm)
      simp_rw [hrew]
      have hrew2 : ∀ i : Fin 4, (∑ j : Fin 4, ∫ q : E3 × E3, (star (cs4 i) * cs4 j) *
          (star (vs4 i q.1 * us4 j q.2) * (us4 i q.1 * vs4 j q.2) / (dist q.1 q.2 : ℂ)) ∂(volume.prod volume)) =
          ∫ q : E3 × E3, ∑ j : Fin 4, (star (cs4 i) * cs4 j) *
            (star (vs4 i q.1 * us4 j q.2) * (us4 i q.1 * vs4 j q.2) / (dist q.1 q.2 : ℂ)) ∂(volume.prod volume) := fun i =>
        (integral_finsetSum _ fun j _ => hpair_int4 i j).symm
      rw [Finset.sum_congr rfl fun i _ => hrew2 i,
        ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair_int4 i j]
      have hpt0 : ∀ q : E3 × E3, (∑ i : Fin 4, ∑ j : Fin 4, (star (cs4 i) * cs4 j) *
          (star (vs4 i q.1 * us4 j q.2) * (us4 i q.1 * vs4 j q.2) / (dist q.1 q.2 : ℂ))) = 0 := fun q => by
        have hfac : (∑ i : Fin 4, ∑ j : Fin 4, (star (cs4 i) * cs4 j) *
            (star (vs4 i q.1 * us4 j q.2) * (us4 i q.1 * vs4 j q.2) / (dist q.1 q.2 : ℂ))) =
            (star (∑ i : Fin 4, cs4 i * (star (us4 i q.1) * vs4 i q.1)) *
              (∑ j : Fin 4, cs4 j * (star (us4 j q.2) * vs4 j q.2))) / (dist q.1 q.2 : ℂ) := by
          rw [star_sum, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [star_mul, star_star]; ring
        rw [hfac, hzero_pt q.1, hzero_pt q.2]; simp
      simp_rw [hpt0, integral_zero]
    rw [hC0]; simp
  have hL2_tri : ∀ (a b : E3 → ℂ), MemLp a 2 → MemLp b 2 →
      Real.sqrt (∫ z, ‖a z + b z‖ ^ 2) ≤ Real.sqrt (∫ z, ‖a z‖ ^ 2) + Real.sqrt (∫ z, ‖b z‖ ^ 2) := fun _ _ ha hb =>
    L2_sqrt_add_le ha hb
  have hL2_smul : ∀ (k : ℂ) (a : E3 → ℂ), Real.sqrt (∫ z, ‖k * a z‖ ^ 2) = ‖k‖ * Real.sqrt (∫ z, ‖a z‖ ^ 2) := fun k a => by
    simp_rw [norm_mul, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hTpf_tri : Real.sqrt (∫ z, ‖T p f z‖ ^ 2) ≤
      ‖α‖ * Real.sqrt (∫ z, ‖T φ gf0 z‖ ^ 2) +
      ‖α‖ * ‖cf‖ * Real.sqrt (∫ z, ‖T φ φ z‖ ^ 2) +
      Real.sqrt (∫ z, ‖T w f z‖ ^ 2) := by
    have h0 : Real.sqrt (∫ z, ‖T p f z‖ ^ 2) ≤ Real.sqrt (∫ z, ‖T p f z - B z‖ ^ 2) + Real.sqrt (∫ z, ‖B z‖ ^ 2) := by
      have heq : (∫ z, ‖(T p f z - B z) + B z‖ ^ 2) = ∫ z, ‖T p f z‖ ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun z => by ring_nf)
      rw [← heq]; exact hL2_tri (fun z => T p f z - B z) B ((hT_L2 p f hp hfH).1.sub hB_L2) hB_L2
    rw [hT_diff_zero, Real.sqrt_zero, zero_add] at h0
    have h1 := hL2_tri (fun z => star α * T φ gf0 z + (star α * cf) * T φ φ z) (T w f)
      (((hT_L2 φ gf0 hφH hgf0_H).1.const_mul _).add ((hT_L2 φ φ hφH hφH).1.const_mul _)) (hT_L2 w f hwH hfH).1
    have h2 := hL2_tri (fun z => star α * T φ gf0 z) (fun z => (star α * cf) * T φ φ z)
      ((hT_L2 φ gf0 hφH hgf0_H).1.const_mul _) ((hT_L2 φ φ hφH hφH).1.const_mul _)
    rw [hL2_smul, hL2_smul, norm_mul, norm_star] at h2
    exact h0.trans (h1.trans (by linarith))
  -- Bound each piece by rational certificates!
  set N2 : ℝ := Real.sqrt (∫ x, ‖f x‖ ^ 2)
  have hN2_nn : 0 ≤ N2 := Real.sqrt_nonneg _
  have hN2_sq : N2 ^ 2 = ∫ x, ‖f x‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hcf_le : ‖cf‖ ≤ (w_q : ℝ) * N2 :=
    (hφf_le f hf_m hpf).trans (mul_le_mul_of_nonneg_right hw_le_wq hN2_nn)
  have hTφφ_le : Real.sqrt (∫ z, ‖T φ φ z‖ ^ 2) ≤ (c.D_ub : ℝ) := by
    rw [(hT_L2 φ φ hφH hφH).2, hD_ex]
    refine Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hD_pos.le, ?_⟩
    have : ((Dq z P : ℚ) : ℝ) ≤ ((c.D_ub ^ 2 : ℚ) : ℝ) := by exact_mod_cast hD_sq
    push_cast at this; exact this
  have hTwf_le : Real.sqrt (∫ z, ‖T w f z‖ ^ 2) ≤ (c.Tw_q : ℝ) * N2 := by
    have h1 : ∫ z, ‖T w f z‖ ^ 2 ≤ Real.sqrt (dirichlet w) * Real.sqrt (∫ y, ‖w y‖ ^ 2) * ∫ x, ‖f x‖ ^ 2 := by
      rw [(hT_L2 w f hwH hfH).2]; exact exchange_le_grad_norm hwH hfH
    have hw_rt : Real.sqrt (∫ y, ‖w y‖ ^ 2) ≤ (w_q : ℝ) := by
      have hwq_nn : (0 : ℝ) ≤ (w_q : ℝ) := by
        have h1' : (0 : ℝ) ≤ 2 * (c.rho : ℝ) / s1 := div_nonneg (by positivity) hs1_pos.le
        exact h1'.trans hw_le_wq
      exact (Real.sqrt_le_sqrt (hw_L2.trans (pow_le_pow_left₀ (by positivity) hw_le_wq 2))).trans (by rw [Real.sqrt_sq hwq_nn])
    have hdirφ_rt : Real.sqrt (dirichlet φ) ≤ (c.dir_ub : ℝ) := by
      rw [hdir_φ]
      refine Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hdir_pos.le, ?_⟩
      have : ((dirq z P : ℚ) : ℝ) ≤ ((c.dir_ub ^ 2 : ℚ) : ℝ) := by exact_mod_cast hdir_sq
      push_cast at this; exact this
    set gw_q : ℚ := c.gY_q + c.T_ub * w_q * c.dir_ub
    have hdirw_rt : Real.sqrt (dirichlet w) ≤ (gw_q : ℝ) := by
      have hTub_R : (0 : ℝ) ≤ (c.T_ub : ℝ) := by exact_mod_cast hTub_nn
      have hstep : (c.T_ub : ℝ) * (2 * (c.rho : ℝ) / s1) * Real.sqrt (dirichlet φ) ≤
          (c.T_ub : ℝ) * (w_q : ℝ) * (c.dir_ub : ℝ) := by
        have h2' : (0 : ℝ) ≤ 2 * (c.rho : ℝ) / s1 := div_nonneg (by positivity) hs1_pos.le
        calc (c.T_ub : ℝ) * (2 * (c.rho : ℝ) / s1) * Real.sqrt (dirichlet φ)
            ≤ (c.T_ub : ℝ) * (w_q : ℝ) * Real.sqrt (dirichlet φ) := by gcongr
          _ ≤ (c.T_ub : ℝ) * (w_q : ℝ) * (c.dir_ub : ℝ) :=
              mul_le_mul_of_nonneg_left hdirφ_rt (mul_nonneg hTub_R (h2'.trans hw_le_wq))
      have hcast : (gw_q : ℝ) = (c.gY_q : ℝ) + (c.T_ub : ℝ) * (w_q : ℝ) * (c.dir_ub : ℝ) := by simp [gw_q]
      linarith
    have hprod_le : Real.sqrt (dirichlet w) * Real.sqrt (∫ y, ‖w y‖ ^ 2) ≤ (c.Tw_q : ℝ) ^ 2 := by
      have hgw_nn : (0 : ℝ) ≤ (gw_q : ℝ) := le_trans (Real.sqrt_nonneg _) hdirw_rt
      have htw : ((w_q * gw_q : ℚ) : ℝ) ≤ ((c.Tw_q ^ 2 : ℚ) : ℝ) := by exact_mod_cast hTw_sq
      push_cast at htw
      have hm := mul_le_mul hdirw_rt hw_rt (Real.sqrt_nonneg _) hgw_nn
      linarith
    have hsq_le : ∫ z, ‖T w f z‖ ^ 2 ≤ ((c.Tw_q : ℝ) * N2) ^ 2 := by
      rw [mul_pow, hN2_sq]
      exact h1.trans (mul_le_mul_of_nonneg_right hprod_le (integral_nonneg fun _ => sq_nonneg _))
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by exact_mod_cast hTw_nn) hN2_nn, hsq_le⟩
  set B_q : ℚ := w_q * c.D_ub + c.Tw_q
  set X : ℝ := Real.sqrt (∫ z, ‖T φ gf0 z‖ ^ 2)
  set Y : ℝ := (B_q : ℝ) * N2
  have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
  have hBq_nn : (0 : ℝ) ≤ (B_q : ℝ) := by
    have h1 : (0 : ℝ) ≤ (w_q : ℝ) := le_trans (div_nonneg (by positivity) hs1_pos.le) hw_le_wq
    have h2 : (0 : ℝ) ≤ (c.D_ub : ℝ) := by exact_mod_cast hD_pos.le
    have h3 : (0 : ℝ) ≤ (c.Tw_q : ℝ) := by exact_mod_cast hTw_nn
    have hcast : (B_q : ℝ) = (w_q : ℝ) * (c.D_ub : ℝ) + (c.Tw_q : ℝ) := by simp [B_q]
    rw [hcast]; exact add_nonneg (mul_nonneg h1 h2) h3
  have hY_nn : 0 ≤ Y := mul_nonneg hBq_nn hN2_nn
  have hTpf_le_XY : Real.sqrt (∫ z, ‖T p f z‖ ^ 2) ≤ X + Y := by
    have h1 : ‖α‖ * X ≤ X := by nlinarith only [hα_le, hX_nn]
    have h2 : ‖α‖ * ‖cf‖ * Real.sqrt (∫ z, ‖T φ φ z‖ ^ 2) ≤ (w_q : ℝ) * (c.D_ub : ℝ) * N2 := by
      calc ‖α‖ * ‖cf‖ * Real.sqrt (∫ z, ‖T φ φ z‖ ^ 2)
          ≤ 1 * ((w_q : ℝ) * N2) * (c.D_ub : ℝ) :=
            mul_le_mul (mul_le_mul hα_le hcf_le (norm_nonneg _) zero_le_one) hTφφ_le (Real.sqrt_nonneg _)
              (mul_nonneg zero_le_one (le_trans (norm_nonneg _) hcf_le))
        _ = (w_q : ℝ) * (c.D_ub : ℝ) * N2 := by ring
    have hcast : Y = (w_q : ℝ) * (c.D_ub : ℝ) * N2 + (c.Tw_q : ℝ) * N2 := by simp [Y, B_q]; ring
    linarith
  have hdel_R : (0 : ℝ) < (c.delta : ℝ) := by exact_mod_cast hdel_pos
  have hTpf_sq : (∫ x, ∫ y, star (f x * p y) * (p x * f y) / (dist x y : ℂ)).re ≤
      (1 + (c.delta : ℝ)) * (∫ x, ∫ y, star (gf0 x * φ y) * (φ x * gf0 y) / (dist x y : ℂ)).re +
      (1 + 1 / (c.delta : ℝ)) * (B_q : ℝ) ^ 2 * (∫ x, ‖f x‖ ^ 2) := by
    rw [← (hT_L2 p f hp hfH).2, ← (hT_L2 φ gf0 hφH hgf0_H).2]
    have hsq1 : ∫ z, ‖T p f z‖ ^ 2 ≤ (X + Y) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hTpf_le_XY 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at this
    have hsq2 : (X + Y) ^ 2 ≤ (1 + (c.delta : ℝ)) * X ^ 2 + (1 + 1 / (c.delta : ℝ)) * Y ^ 2 := by
      have hmul : (c.delta : ℝ) * ((1 + (c.delta : ℝ)) * X ^ 2 + (1 + 1 / (c.delta : ℝ)) * Y ^ 2 - (X + Y) ^ 2) =
          ((c.delta : ℝ) * X - Y) ^ 2 := by
        have hdi : (c.delta : ℝ) * (1 / (c.delta : ℝ)) = 1 := mul_one_div_cancel hdel_R.ne'
        linear_combination Y ^ 2 * hdi
      have hnn : 0 ≤ (c.delta : ℝ) * ((1 + (c.delta : ℝ)) * X ^ 2 + (1 + 1 / (c.delta : ℝ)) * Y ^ 2 - (X + Y) ^ 2) := by
        rw [hmul]; exact sq_nonneg _
      exact le_of_sub_nonneg (nonneg_of_mul_nonneg_right hnn hdel_R)
    have hX2 : X ^ 2 = ∫ z, ‖T φ gf0 z‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hY2 : Y ^ 2 = (B_q : ℝ) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by simp [Y, mul_pow, hN2_sq]
    rw [hX2, hY2] at hsq2; linarith
  -- Combine with hphi_H1 f hfH and close with hfin_rad, hfin_ang!
  have hmain := hphi_H1
  have hV1r_nn : (0 : ℝ) ≤ (V1rq z P : ℝ) := by
    rw [← hV1r_φ]; exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun r hr => mul_nonneg (le_of_lt hr) (sq_nonneg _))
  have hClin_nn : 0 ≤ C_lin := by
    have : (0 : ℝ) ≤ c.s3_hi := by exact_mod_cast hs3hi_pos.le
    have : (0 : ℝ) ≤ c.g22_ub := by exact_mod_cast hg22ub_nn
    have : (0 : ℝ) ≤ c.s1_hi := by exact_mod_cast hs1hi_pos.le
    have : (0 : ℝ) ≤ c.g11_ub := by exact_mod_cast hg11ub_nn
    positivity
  have hCsq_nn : 0 ≤ C_sq := by
    have : (0 : ℝ) ≤ c.s3_hi := by exact_mod_cast hs3hi_pos.le
    have : (0 : ℝ) < c.eps2 := by exact_mod_cast heps2_pos
    have : (0 : ℝ) < c.C_rad := by exact_mod_cast hCrad_pos
    positivity
  have hlin_le : C_lin * ‖cf‖ * N2 ≤ C_lin * (w_q : ℝ) * ∫ x, ‖f x‖ ^ 2 := by
    calc C_lin * ‖cf‖ * N2 ≤ C_lin * ((w_q : ℝ) * N2) * N2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcf_le hClin_nn) hN2_nn
      _ = C_lin * (w_q : ℝ) * N2 ^ 2 := by ring
      _ = C_lin * (w_q : ℝ) * ∫ x, ‖f x‖ ^ 2 := by rw [hN2_sq]
  have hcsq_le : C_sq * ‖cf‖ ^ 2 ≤ C_sq * (w_q : ℝ) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
    have hcf2 : ‖cf‖ ^ 2 ≤ (w_q : ℝ) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hcf_le 2
      rwa [mul_pow, hN2_sq] at this
    calc C_sq * ‖cf‖ ^ 2 ≤ C_sq * ((w_q : ℝ) ^ 2 * ∫ x, ‖f x‖ ^ 2) := mul_le_mul_of_nonneg_left hcf2 hCsq_nn
      _ = C_sq * (w_q : ℝ) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by ring
  have hM_total : M_max + C_lin * (w_q : ℝ) + C_sq * (w_q : ℝ) ^ 2 + (1 + 1 / (c.delta : ℝ)) * (B_q : ℝ) ^ 2 ≤
      (Z : ℝ) ^ 2 / 8 + (Z : ℝ) ^ 2 / 16 := by
    have hrad : M_rad + C_lin * (w_q : ℝ) + C_sq * (w_q : ℝ) ^ 2 + (1 + 1 / (c.delta : ℝ)) * (B_q : ℝ) ^ 2 ≤
        (3 / 16 : ℝ) * (Z : ℝ) ^ 2 := by
      have hq : ((Z0_q ^ 2 / 8 + c.Lam +
          ((1 + c.delta) * (1 + 1 / c.eps2) * c.C_rad * w_q ^ 2 * V1rq z P + (1 + 1 / c.delta) * B_q ^ 2) +
          (2 * ((3 / 8 : ℚ) * Z0_q ^ 2) * c.s3_hi * w_q * c.g22_ub +
            ((3 / 8 : ℚ) * Z0_q ^ 2) * (c.s3_hi * w_q) ^ 2 +
            2 * ((3 / 8 : ℚ) * (Z : ℚ) ^ 2) * c.s1_hi * w_q * c.g11_ub) : ℚ) : ℝ) ≤
          (((3 / 16 : ℚ) * (Z : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hfin_rad
      push_cast at hq
      simp only [M_rad, C_lin, C_sq, cc1, cc2]; linarith
    have hang : M_ang + C_lin * (w_q : ℝ) + C_sq * (w_q : ℝ) ^ 2 + (1 + 1 / (c.delta : ℝ)) * (B_q : ℝ) ^ 2 ≤
        (3 / 16 : ℝ) * (Z : ℝ) ^ 2 := by
      have hq : ((Z1_q ^ 2 / 8 +
          ((1 + c.delta) * (1 + 1 / c.eps2) * c.C_rad * w_q ^ 2 * V1rq z P + (1 + 1 / c.delta) * B_q ^ 2) +
          (2 * ((3 / 8 : ℚ) * Z0_q ^ 2) * c.s3_hi * w_q * c.g22_ub +
            ((3 / 8 : ℚ) * Z0_q ^ 2) * (c.s3_hi * w_q) ^ 2 +
            2 * ((3 / 8 : ℚ) * (Z : ℚ) ^ 2) * c.s1_hi * w_q * c.g11_ub) : ℚ) : ℝ) ≤
          (((3 / 16 : ℚ) * (Z : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hfin_ang
      push_cast at hq
      simp only [M_ang, C_lin, C_sq, cc1, cc2]; linarith
    have hmax_le : M_max + C_lin * (w_q : ℝ) + C_sq * (w_q : ℝ) ^ 2 + (1 + 1 / (c.delta : ℝ)) * (B_q : ℝ) ^ 2 ≤
        (3 / 16 : ℝ) * (Z : ℝ) ^ 2 := by
      simp only [M_max]
      rcases le_total M_rad M_ang with h | h
      · rw [max_eq_right h]; exact hang
      · rw [max_eq_left h]; exact hrad
    linarith
  have hmass_re : (inner2 f f).re = ∫ x, ‖f x‖ ^ 2 := by rw [inner_self_mass]; simp
  have hmass_nn : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hcomb := mul_le_mul_of_nonneg_right hM_total hmass_nn
  rw [hmass_re]
  simp only [cc1] at hmain
  linarith

end OMA.P_helium_hartree_fock_ground_state_unique_R1_H2_R1_H3

open OMA.P_helium_hartree_fock_ground_state_unique_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_helium_hartree_fock_ground_state_unique_R1_H2_R1.H3 := by
  intro Z hZ hmax u p hp hp1 hmin f hf hpf
  exact assemble_H3 hZ (goodH3_all Z hZ hmax) (gap_H1_Z Z hZ) hp hp1 hmin hf hpf
