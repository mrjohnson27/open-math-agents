import OMAReductions.R_Erdos312_erdos_312_R3_H2_R1
import Mathlib

/-!
# Erdős 312 cofactor window estimate

Fourier minor-arc estimate for the R3.H2.R1.H2 step of Erdős–Graham problem 312.
-/

-- Credit: @Qwert-ly
-- Fourier and B-spline lemmas adapted from the local reduction
-- Erdos312.erdos_312.R3.H2.R1.H2.R1, following the method of Samuel Korsky.
-- The cofactor window count is inspired by Cinna Davis, The composite
-- denominators in Erdős–Graham problem 312. Here we retain independent
-- copies, and sum the first-multiple costs using a finite Euler product.

namespace E312Window
section
open Classical
open scoped Real FourierTransform

private noncomputable def mass (X : Multiset ℕ) : ℝ :=
  (X.map (fun n : ℕ => (n : ℝ)⁻¹)).sum

private noncomputable def budget (N : ℕ) : ℝ := 1 + (harmonic N : ℝ)

private def semi (n : ℕ) : Prop :=
  ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r

private lemma mass_zero : mass 0 = 0 := by simp [mass]

private lemma mass_cons (n : ℕ) (X : Multiset ℕ) : mass (n ::ₘ X) = (n : ℝ)⁻¹ + mass X := by
  simp [mass]

private lemma mass_add (X Y : Multiset ℕ) : mass (X + Y) = mass X + mass Y := by
  simp [mass]

private lemma mass_nonneg (X : Multiset ℕ) : 0 ≤ mass X := by
  unfold mass
  apply Multiset.sum_nonneg
  intro a ha
  obtain ⟨n, _, rfl⟩ := Multiset.mem_map.mp ha
  positivity

private lemma mass_mono {X Y : Multiset ℕ} (h : X ≤ Y) : mass X ≤ mass Y := by
  obtain ⟨Z, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [mass_add]
  exact le_add_of_nonneg_right (mass_nonneg Z)

private lemma mass_eq_sum_count (X : Multiset ℕ) :
    mass X = ∑ n ∈ X.toFinset, (X.count n : ℝ) * (n : ℝ)⁻¹ := by
  classical
  induction X using Multiset.induction_on with
  | empty => simp [mass]
  | cons a X ih =>
    rw [mass_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ X.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
      have hc : (a ::ₘ X).count a = X.count a + 1 := by simp
      have hrest : ∑ x ∈ X.toFinset.erase a, ((a ::ₘ X).count x : ℝ) * (x : ℝ)⁻¹ =
          ∑ x ∈ X.toFinset.erase a, (X.count x : ℝ) * (x : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        simp [Multiset.count_cons_of_ne hne]
      rw [hc, Nat.cast_add, Nat.cast_one, add_mul, one_mul, hrest]
      ring
    · rw [Finset.sum_insert ha]
      have hc0 : X.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
      have hrest : ∑ x ∈ X.toFinset, ((a ::ₘ X).count x : ℝ) * (x : ℝ)⁻¹ =
          ∑ x ∈ X.toFinset, (X.count x : ℝ) * (x : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        simp [Multiset.count_cons_of_ne hne]
      have hc : (a ::ₘ X).count a = 1 := by simp [hc0]
      rw [hc, Nat.cast_one, one_mul, hrest]

private lemma harmonic_sum (N : ℕ) :
    (harmonic N : ℝ) = ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private lemma budget_ge (N : ℕ) : 1 ≤ budget N := by
  rw [budget, harmonic_sum]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma log_add_one_le_budget (N : ℕ) : Real.log ((N : ℝ) + 1) ≤ budget N := by
  have h1 : Real.log ((N : ℝ) + 1) ≤ (harmonic N : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using log_add_one_le_harmonic N
  exact h1.trans (le_add_of_nonneg_left zero_le_one)

private lemma minFac_cube_le_of_not_semi {n : ℕ} (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n)
    (hns : ¬ semi n) : n.minFac ^ 3 ≤ n := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : n.minFac ∣ n := Nat.minFac_dvd n
  obtain ⟨m, hm⟩ := hd
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 0 ∨ m = 1 := by omega
    rcases hm1 with rfl | rfl
    · omega
    · rw [mul_one] at hm; exact hnp (hm ▸ hp)
  have hm_np : ¬ Nat.Prime m := fun hmp => hns ⟨n.minFac, m, hp, hmp, hm⟩
  have hqm : m.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 0 ∨ k = 1 := by omega
    rcases hk1 with rfl | rfl
    · omega
    · rw [mul_one] at hk; exact hm_np (hk ▸ hqm)
  have hpm : n.minFac ≤ m.minFac :=
    Nat.minFac_le_of_dvd hqm.two_le (dvd_trans (Nat.minFac_dvd m) (by rw [hm]; exact dvd_mul_left m n.minFac))
  have hpk : n.minFac ≤ k := by
    have hk_min : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hd1 : k.minFac ∣ n := by
      rw [hm, hk]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.minFac_dvd k) m.minFac) n.minFac
    exact (Nat.minFac_le_of_dvd hk_min.two_le hd1).trans (Nat.minFac_le (by omega))
  calc n.minFac ^ 3 = n.minFac * (n.minFac * n.minFac) := by ring
    _ ≤ n.minFac * (m.minFac * k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hpm hpk)
    _ = n := by rw [← hk, ← hm]

/- Part 4: Elementary calculus & B-spline Fourier inversion -/

private noncomputable def sinc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

private lemma sinc_zero : sinc 0 = 1 := by simp [sinc]

private lemma continuous_sinc : Continuous sinc := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, sinc_zero, Metric.tendsto_nhds]
    intro ε hε
    have h1 : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
    rw [hasDerivAt_iff_tendsto_slope_zero, Real.cos_zero, Metric.tendsto_nhds] at h1
    have h2 := h1 ε hε
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2] with t ht
    by_cases ht0 : t = 0
    · simpa [ht0, sinc] using hε
    · simpa [ht0, sinc, smul_eq_mul, div_eq_inv_mul] using ht ht0
  · have hopen : {y : ℝ | y ≠ 0} ∈ nhds x := isOpen_ne.mem_nhds hx
    refine ((Real.continuous_sin.continuousAt.div continuous_id.continuousAt hx)).congr ?_
    filter_upwards [hopen] with y hy
    simp [sinc, hy]

private lemma abs_sinc_le_one (x : ℝ) : |sinc x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [sinc, hx]
  · rw [sinc, if_neg hx, abs_div, div_le_one (abs_pos.mpr hx)]
    exact Real.abs_sin_le_abs

private lemma abs_sinc_le_inv (x : ℝ) (hx : x ≠ 0) : |sinc x| ≤ |x|⁻¹ := by
  rw [sinc, if_neg hx, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one x)

private lemma sin_sub_le_cube {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.sin u ∧ u - Real.sin u ≤ u ^ 3 / 6 := by
  constructor
  · have := Real.sin_le hu; linarith
  · have hmono : MonotoneOn (fun t : ℝ => t ^ 3 / 6 - (t - Real.sin t)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have hd : HasDerivAt (fun z : ℝ => z ^ 3 / 6 - (z - Real.sin z)) (t ^ 2 / 2 - 1 + Real.cos t) t := by
          have h1 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (t ^ 2 / 2) t := by
            have h0 := (hasDerivAt_pow 3 t).div_const 6
            have he : ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 = t ^ 2 / 2 := by push_cast; ring
            exact he ▸ h0
          have h2 : HasDerivAt (fun z : ℝ => z - Real.sin z) (1 - Real.cos t) t :=
            (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
          have h3 := h1.sub h2
          have he : t ^ 2 / 2 - (1 - Real.cos t) = t ^ 2 / 2 - 1 + Real.cos t := by ring
          exact he ▸ h3
        rw [hd.deriv]
        have := Real.one_sub_sq_div_two_le_cos (x := t)
        linarith
    have := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    simp at this
    linarith

private lemma sinc_ge_one_sub_sq {x : ℝ} : 1 - x ^ 2 / 6 ≤ sinc x := by
  by_cases hx : x = 0
  · simp [sinc, hx]
  · rw [sinc, if_neg hx]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hp : 0 < -x := by linarith
      have h1 := (sin_sub_le_cube hp.le).2
      rw [Real.sin_neg] at h1
      have h2 : Real.sin x / x = Real.sin (-x) / (-x) := by
        rw [Real.sin_neg]; ring
      rw [h2, le_div_iff₀ hp]
      have hcube : (-x) ^ 3 = x ^ 2 * (-x) := by ring
      rw [hcube] at h1
      rw [Real.sin_neg]
      linarith
    · have h1 := (sin_sub_le_cube hpos.le).2
      rw [le_div_iff₀ hpos]
      linarith

private lemma cos_sub_quad_abs {u : ℝ} :
    |Real.cos u - (1 - u ^ 2 / 2)| ≤ |u| ^ 3 / 6 := by
  have heven : ∀ t : ℝ, 0 ≤ t → |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 3 / 6 := by
    intro t ht
    rw [abs_le]
    constructor
    · have := Real.one_sub_sq_div_two_le_cos (x := t)
      have : 0 ≤ t ^ 3 / 6 := by positivity
      linarith
    · have hmono : MonotoneOn (fun z : ℝ => z ^ 3 / 6 - (Real.cos z - (1 - z ^ 2 / 2))) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · fun_prop
        · fun_prop
        · intro z hz
          have hz0 : 0 ≤ z := le_of_lt (Set.mem_Ioi.mp (by rwa [interior_Ici] at hz))
          have hd : HasDerivAt (fun w : ℝ => w ^ 3 / 6 - (Real.cos w - (1 - w ^ 2 / 2)))
              (z ^ 2 / 2 + Real.sin z - z) z := by
            have h1 : HasDerivAt (fun w : ℝ => w ^ 3 / 6) (z ^ 2 / 2) z := by
              have h0 := (hasDerivAt_pow 3 z).div_const 6
              have he : ((3 : ℕ) : ℝ) * z ^ (3 - 1) / 6 = z ^ 2 / 2 := by push_cast; ring
              exact he ▸ h0
            have h2 : HasDerivAt (fun w : ℝ => Real.cos w - (1 - w ^ 2 / 2)) (-Real.sin z + z) z := by
              have h3 : HasDerivAt (fun w : ℝ => 1 - w ^ 2 / 2) (-z) z := by
                have h0 := (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2)
                have he : 0 - ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 = -z := by push_cast; ring
                exact he ▸ h0
              have h4 := (Real.hasDerivAt_cos z).sub h3
              have he : -Real.sin z - -z = -Real.sin z + z := by ring
              exact he ▸ h4
            have h5 := h1.sub h2
            have he : z ^ 2 / 2 - (-Real.sin z + z) = z ^ 2 / 2 + Real.sin z - z := by ring
            exact he ▸ h5
          rw [hd.deriv]
          have := (sin_sub_le_cube hz0).2
          by_cases h1 : z ≤ 1
          · have : z ^ 3 ≤ z ^ 2 := by nlinarith
            nlinarith [sq_nonneg z]
          · have hsin : -1 ≤ Real.sin z := Real.neg_one_le_sin z
            nlinarith [sq_nonneg (z - 1)]
      have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
      simp at this
      linarith
  rcases le_or_gt 0 u with hu | hu
  · simpa [abs_of_nonneg hu] using heven u hu
  · have h1 := heven (-u) (by linarith)
    rw [Real.cos_neg, show (-u) ^ 2 = u ^ 2 by ring] at h1
    simpa [abs_of_neg hu] using h1

private lemma exp_neg_sub_linear {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · have hmono : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - (Real.exp (-t) - (1 - t))) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t _
        have hd : HasDerivAt (fun z : ℝ => z ^ 2 / 2 - (Real.exp (-z) - (1 - z)))
            (t + Real.exp (-t) - 1) t := by
          have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) t t := by
            have h0 := (hasDerivAt_pow 2 t).div_const 2
            have he : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by push_cast; ring
            simpa only [he] using h0
          have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
            have h0 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
            have he : Real.exp (-t) * (-1) = -Real.exp (-t) := by ring
            exact he ▸ h0
          have h3 : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
            have h0 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
            have he : (0 : ℝ) - 1 = -1 := by ring
            exact he ▸ h0
          have h4 := h1.sub (h2.sub h3)
          have he : t - (-Real.exp (-t) - -1) = t + Real.exp (-t) - 1 := by ring
          exact he ▸ h4
        rw [hd.deriv]
        linarith [Real.add_one_le_exp (-t)]
    have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simp at this
    linarith

private lemma two_mul_le_sin_pi {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (π * u) := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have hmem1 : (π / 2 : ℝ) ∈ Set.Icc 0 π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcomb := hc.2 hmem0 hmem1 (show 0 ≤ 1 - 2 * u by linarith) (show 0 ≤ 2 * u by linarith)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_two, mul_one] at hcomb
  rwa [show 2 * u * (π / 2) = π * u by ring] at hcomb

private noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

private lemma distInt_bounds (x : ℝ) : 0 ≤ distInt x ∧ distInt x ≤ 1 / 2 :=
  ⟨abs_nonneg _, abs_sub_round x⟩

private lemma two_mul_distInt_le_abs_sin (x : ℝ) :
    2 * distInt x ≤ |Real.sin (π * x)| := by
  let k : ℤ := round x
  have hshift : |Real.sin (π * x)| = |Real.sin (π * (x - k))| := by
    have : π * x = π * (x - k) + k * π := by ring
    rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hshift, distInt]
  have hle : |x - (k : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have h0 : 0 ≤ |x - (k : ℝ)| := abs_nonneg _
  have h1 := two_mul_le_sin_pi h0 hle
  have hsin_abs : Real.sin (π * |x - (k : ℝ)|) = |Real.sin (π * (x - k))| := by
    rcases le_or_gt 0 (x - (k : ℝ)) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, abs_of_nonneg h]))]
    · rw [abs_of_neg h, show π * -(x - (k : ℝ)) = -(π * (x - (k : ℝ))) by ring, Real.sin_neg]
      have hnn : 0 ≤ Real.sin (-(π * (x - (k : ℝ)))) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_neg h])
      rw [Real.sin_neg] at hnn
      rw [abs_of_nonpos (by linarith)]
  linarith

private lemma elem_norm_le {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)‖ ≤
      Real.exp (-8 * p * (1 - p) * distInt x ^ 2) := by
  have hsq : ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)‖ ^ 2 =
      1 - 4 * p * (1 - p) * Real.sin (π * x) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)).re =
        1 - p + p * Real.cos (2 * π * x) := by
      have hc : (Complex.exp (2 * π * x * Complex.I)).re = Real.cos (2 * π * x) := by
        simpa [Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_re (2 * π * x)
      simp [hc]
    have him : ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)).im =
        p * Real.sin (2 * π * x) := by
      have hs : (Complex.exp (2 * π * x * Complex.I)).im = Real.sin (2 * π * x) := by
        simpa [Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_im (2 * π * x)
      simp [hs]
    rw [hre, him]
    have hsc : Real.sin (2 * π * x) ^ 2 + Real.cos (2 * π * x) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hhalf : 1 - Real.cos (2 * π * x) = 2 * Real.sin (π * x) ^ 2 := by
      have h2 := Real.cos_two_mul' (π * x)
      rw [show (2 : ℝ) * (π * x) = 2 * π * x by ring] at h2
      have hsc2 := Real.sin_sq_add_cos_sq (π * x)
      linarith
    have hcos_eq : Real.cos (2 * π * x) = 1 - 2 * Real.sin (π * x) ^ 2 := by linarith
    have hsin2 : Real.sin (2 * π * x) ^ 2 = 4 * Real.sin (π * x) ^ 2 * (1 - Real.sin (π * x) ^ 2) := by
      have hsc2 := Real.sin_sq_add_cos_sq (π * x)
      nlinarith
    rw [hcos_eq, ← sq, ← sq]
    calc (1 - p + p * (1 - 2 * Real.sin (π * x) ^ 2)) ^ 2 + (p * Real.sin (2 * π * x)) ^ 2
        = (1 - 2 * p * Real.sin (π * x) ^ 2) ^ 2 + p ^ 2 * Real.sin (2 * π * x) ^ 2 := by ring
      _ = (1 - 2 * p * Real.sin (π * x) ^ 2) ^ 2 +
            p ^ 2 * (4 * Real.sin (π * x) ^ 2 * (1 - Real.sin (π * x) ^ 2)) := by rw [hsin2]
      _ = 1 - 4 * p * (1 - p) * Real.sin (π * x) ^ 2 := by ring
  have hsin_sq : 4 * distInt x ^ 2 ≤ Real.sin (π * x) ^ 2 := by
    have := two_mul_distInt_le_abs_sin x
    have h2 : (2 * distInt x) ^ 2 ≤ |Real.sin (π * x)| ^ 2 :=
      pow_le_pow_left₀ (by have := (distInt_bounds x).1; positivity) this 2
    rw [sq_abs, mul_pow] at h2
    norm_num at h2
    exact h2
  have hle_exp : ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)‖ ^ 2 ≤
      (Real.exp (-8 * p * (1 - p) * distInt x ^ 2)) ^ 2 := by
    rw [hsq, ← Real.exp_nat_mul]
    have h1 : 1 - 4 * p * (1 - p) * Real.sin (π * x) ^ 2 ≤
        1 - 16 * p * (1 - p) * distInt x ^ 2 := by
      have : 0 ≤ 4 * p * (1 - p) := by nlinarith
      nlinarith
    have h2 : 1 - 16 * p * (1 - p) * distInt x ^ 2 ≤
        Real.exp (-(16 * p * (1 - p) * distInt x ^ 2)) := by
      linarith [Real.add_one_le_exp (-(16 * p * (1 - p) * distInt x ^ 2))]
    refine h1.trans (h2.trans_eq ?_)
    congr 1; push_cast; ring
  nlinarith [norm_nonneg ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)),
    Real.exp_pos (-8 * p * (1 - p) * distInt x ^ 2)]

private lemma elem_norm_le_one {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)‖ ≤ 1 := by
  refine (elem_norm_le hp0 hp1).trans ?_
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  nlinarith [sq_nonneg (distInt x)]

private lemma cexp_quad_err {u : ℝ} (_hu : |u| ≤ 1) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)‖ ≤
      |u| ^ 3 / 3 := by
  have hre : (Complex.exp ((u : ℂ) * Complex.I) -
      (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)).re = Real.cos u - (1 - u ^ 2 / 2) := by
    have : (Complex.exp ((u : ℂ) * Complex.I)).re = Real.cos u := Complex.exp_ofReal_mul_I_re u
    simp [this, sq]
  have him : (Complex.exp ((u : ℂ) * Complex.I) -
      (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)).im = Real.sin u - u := by
    have : (Complex.exp ((u : ℂ) * Complex.I)).im = Real.sin u := Complex.exp_ofReal_mul_I_im u
    simp [this, sq]
  have h1 : |Real.cos u - (1 - u ^ 2 / 2)| ≤ |u| ^ 3 / 6 := cos_sub_quad_abs
  have h2 : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
    rcases le_or_gt 0 u with h | h
    · obtain ⟨a, b⟩ := sin_sub_le_cube h
      rw [abs_of_nonneg h, abs_le]; constructor <;> linarith
    · obtain ⟨a, b⟩ := sin_sub_le_cube (show 0 ≤ -u by linarith)
      rw [Real.sin_neg] at a b
      rw [abs_of_neg h, abs_le]; constructor <;> linarith
  calc ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)‖
      ≤ |(Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)).re| +
        |(Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.cos u - (1 - u ^ 2 / 2)| + |Real.sin u - u| := by rw [hre, him]
    _ ≤ |u| ^ 3 / 6 + |u| ^ 3 / 6 := add_le_add h1 h2
    _ = |u| ^ 3 / 3 := by ring

private lemma elem_taylor_bound {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : |θ| ≤ 1) :
    ‖Complex.exp (-(p : ℂ) * θ * Complex.I) *
        ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
      (Real.exp (-p * (1 - p) * θ ^ 2 / 2) : ℂ)‖ ≤ p * |θ| ^ 3 := by
  have hrew : Complex.exp (-(p : ℂ) * θ * Complex.I) *
        ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (1 - (p : ℂ)) * Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) +
      (p : ℂ) * Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_add, mul_left_comm (Complex.exp _) (p : ℂ), ← Complex.exp_add]
    have h1 : -(p : ℂ) * θ * Complex.I = ((-p * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1]
    have h2 : ((-p * θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = (((1 - p) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2]; ring
  rw [hrew]
  let q1 : ℂ := 1 + (((-p * θ : ℝ) : ℂ) * Complex.I) - (((-p * θ : ℝ) : ℂ) ^ 2 / 2)
  let q2 : ℂ := 1 + ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) - ((((1 - p) * θ : ℝ) : ℂ) ^ 2 / 2)
  have hmid : (1 - (p : ℂ)) * q1 + (p : ℂ) * q2 = ((1 - p * (1 - p) * θ ^ 2 / 2 : ℝ) : ℂ) := by
    dsimp only [q1, q2]; push_cast; ring
  have he1 : ‖Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) - q1‖ ≤ |-p * θ| ^ 3 / 3 :=
    cexp_quad_err (by rw [abs_mul, abs_neg, abs_of_nonneg hp0]; nlinarith [abs_nonneg θ])
  have he2 : ‖Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) - q2‖ ≤ |(1 - p) * θ| ^ 3 / 3 :=
    cexp_quad_err (by rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith [abs_nonneg θ])
  have hA : ‖(1 - (p : ℂ)) * (Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) - q1) +
      (p : ℂ) * (Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) - q2)‖ ≤
      p * |θ| ^ 3 / 3 := by
    have hsum := norm_add_le
      ((1 - (p : ℂ)) * (Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) - q1))
      ((p : ℂ) * (Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) - q2))
    rw [norm_mul, norm_mul, show ‖(1 : ℂ) - p‖ = 1 - p by
        rw [show (1 : ℂ) - p = ((1 - p : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)],
      show ‖(p : ℂ)‖ = p by rw [Complex.norm_real, Real.norm_of_nonneg hp0]] at hsum
    have ha1 : |-p * θ| ^ 3 = p ^ 3 * |θ| ^ 3 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hp0, mul_pow]
    have ha2 : |(1 - p) * θ| ^ 3 = (1 - p) ^ 3 * |θ| ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by linarith), mul_pow]
    have hbound : (1 - p) * (p ^ 3 * |θ| ^ 3 / 3) + p * ((1 - p) ^ 3 * |θ| ^ 3 / 3) ≤ p * |θ| ^ 3 / 3 := by
      have h1 : (1 - p) * p ^ 2 + (1 - p) ^ 3 ≤ 1 := by
        have h0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
        have h2 : p ^ 2 + (1 - p) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have h3 : 0 ≤ p * |θ| ^ 3 / 3 := by positivity
      have heq : (1 - p) * (p ^ 3 * |θ| ^ 3 / 3) + p * ((1 - p) ^ 3 * |θ| ^ 3 / 3) =
          ((1 - p) * p ^ 2 + (1 - p) ^ 3) * (p * |θ| ^ 3 / 3) := by ring
      rw [heq]; exact mul_le_of_le_one_left h3 h1
    exact hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left (ha1 ▸ he1) (by linarith))
      (mul_le_mul_of_nonneg_left (ha2 ▸ he2) hp0)).trans hbound)
  have hB : ‖((1 - p * (1 - p) * θ ^ 2 / 2 : ℝ) : ℂ) -
      (Real.exp (-p * (1 - p) * θ ^ 2 / 2) : ℂ)‖ ≤ p * |θ| ^ 3 / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hx : 0 ≤ p * (1 - p) * θ ^ 2 / 2 := by positivity
    obtain ⟨hb1, hb2⟩ := exp_neg_sub_linear hx
    rw [show -p * (1 - p) * θ ^ 2 / 2 = -(p * (1 - p) * θ ^ 2 / 2) by ring, abs_sub_comm, abs_of_nonneg hb1]
    have h1 : (p * (1 - p) * θ ^ 2 / 2) ^ 2 / 2 = p ^ 2 * (1 - p) ^ 2 * θ ^ 4 / 8 := by ring
    rw [h1] at hb2
    have hθ4 : θ ^ 4 ≤ |θ| ^ 3 := by
      rw [show θ ^ 4 = |θ| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      calc |θ| ^ 4 = |θ| * |θ| ^ 3 := by ring
        _ ≤ 1 * |θ| ^ 3 := mul_le_mul_of_nonneg_right hθ (pow_nonneg (abs_nonneg θ) 3)
        _ = |θ| ^ 3 := one_mul _
    have hp_sq : p ^ 2 * (1 - p) ^ 2 ≤ p := by
      have h1 : p * (1 - p) ^ 2 ≤ 1 := by
        have h2 : (1 - p) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      calc p ^ 2 * (1 - p) ^ 2 = p * (p * (1 - p) ^ 2) := by ring
        _ ≤ p * 1 := mul_le_mul_of_nonneg_left h1 hp0
        _ = p := mul_one p
    have h1 : p ^ 2 * (1 - p) ^ 2 * θ ^ 4 ≤ p * |θ| ^ 3 :=
      mul_le_mul hp_sq hθ4 (by positivity) hp0
    exact hb2.trans (by linarith [show 0 ≤ p * |θ| ^ 3 by positivity])
  have hdecomp : (1 - (p : ℂ)) * Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) +
        (p : ℂ) * Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) -
        (Real.exp (-p * (1 - p) * θ ^ 2 / 2) : ℂ) =
      ((1 - (p : ℂ)) * (Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) - q1) +
        (p : ℂ) * (Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) - q2)) +
      (((1 - p * (1 - p) * θ ^ 2 / 2 : ℝ) : ℂ) -
        (Real.exp (-p * (1 - p) * θ ^ 2 / 2) : ℂ)) := by
    rw [← hmid]; ring
  rw [hdecomp]
  exact (norm_add_le _ _).trans (by linarith [mul_nonneg hp0 (pow_nonneg (abs_nonneg θ) 3)])

/- Iterated box-kernel `bump a k` (support `[-k*a, k*a]`, Fourier transform `sinc(2πat)^k`). -/

private noncomputable def boxPdf (a : ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ a then (2 * a)⁻¹ else 0

private noncomputable def bump (a : ℝ) : ℕ → ℝ → ℝ
  | 0, x => boxPdf a x
  | k + 1, x => ∫ y in Set.Icc (-a) a, (2 * a)⁻¹ * bump a k (x - y)

private lemma boxPdf_nonneg {a : ℝ} (_ha : 0 < a) (x : ℝ) : 0 ≤ boxPdf a x := by
  unfold boxPdf; split_ifs <;> positivity

private lemma boxPdf_zero_of_gt {a x : ℝ} (h : a < |x|) : boxPdf a x = 0 := by
  unfold boxPdf; rw [if_neg (not_le.mpr h)]

private lemma boxPdf_le {a : ℝ} (_ha : 0 < a) (x : ℝ) : boxPdf a x ≤ (2 * a)⁻¹ := by
  unfold boxPdf; split_ifs <;> [exact le_rfl; positivity]

private lemma boxPdf_integrable {a : ℝ} (_ha : 0 < a) : MeasureTheory.Integrable (boxPdf a) := by
  have heq : boxPdf a = (Set.Icc (-a) a).indicator (fun _ => (2 * a)⁻¹) := by
    ext x; unfold boxPdf Set.indicator
    simp [abs_le]
  rw [heq]
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
    (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

private lemma boxPdf_integral {a : ℝ} (ha : 0 < a) : ∫ x : ℝ, boxPdf a x = 1 := by
  have heq : boxPdf a = (Set.Icc (-a) a).indicator (fun _ => (2 * a)⁻¹) := by
    ext x; unfold boxPdf Set.indicator; simp [abs_le]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  field_simp; ring

private lemma bump_nonneg {a : ℝ} (ha : 0 < a) : ∀ k x, 0 ≤ bump a k x
  | 0, x => boxPdf_nonneg ha x
  | k + 1, x => MeasureTheory.setIntegral_nonneg measurableSet_Icc
      (fun y _ => mul_nonneg (by positivity) (bump_nonneg ha k (x - y)))

private lemma bump_zero_of_gt {a : ℝ} : ∀ k {x : ℝ}, ((k + 1 : ℕ) : ℝ) * a < |x| → bump a k x = 0
  | 0, _, h => boxPdf_zero_of_gt (by simpa using h)
  | k + 1, x, h => by
    unfold bump
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hy_abs : |y| ≤ a := abs_le.mpr hy
    have hgt : ((k + 1 : ℕ) : ℝ) * a < |x - y| := by
      have := abs_sub_abs_le_abs_sub x y
      push_cast at h ⊢
      linarith
    simp [bump_zero_of_gt k hgt]

private lemma bump_stronglyMeasurable {a : ℝ} :
    ∀ k, MeasureTheory.StronglyMeasurable (bump a k)
  | 0 => by
    have heq : bump a 0 = (Set.Icc (-a) a).indicator (fun _ => (2 * a)⁻¹) := by
      ext x; change boxPdf a x = _; unfold boxPdf Set.indicator; simp [abs_le]
    rw [heq]
    exact (measurable_const.indicator measurableSet_Icc).stronglyMeasurable
  | k + 1 => by
    have hbm : MeasureTheory.StronglyMeasurable (fun p : ℝ × ℝ => (2 * a)⁻¹ * bump a k (p.1 - p.2)) :=
      ((bump_stronglyMeasurable k).comp_measurable (measurable_fst.sub measurable_snd)).const_mul _
    exact hbm.integral_prod_right

private lemma bump_le {a : ℝ} (ha : 0 < a) : ∀ k x, bump a k x ≤ (2 * a)⁻¹
  | 0, x => boxPdf_le ha x
  | k + 1, x => by
    unfold bump
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (2 * a)⁻¹ * (2 * a)⁻¹) (Set.Icc (-a) a) :=
      MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hint : MeasureTheory.IntegrableOn (fun y => (2 * a)⁻¹ * bump a k (x - y)) (Set.Icc (-a) a) := by
      refine hconst.mono' ?_ ?_
      · exact (((bump_stronglyMeasurable k).comp_measurable (measurable_const.sub measurable_id)).const_mul _).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (bump_nonneg ha k _))]
        exact mul_le_mul_of_nonneg_left (bump_le ha k _) (by positivity)
    calc ∫ y in Set.Icc (-a) a, (2 * a)⁻¹ * bump a k (x - y)
        ≤ ∫ _y in Set.Icc (-a) a, (2 * a)⁻¹ * (2 * a)⁻¹ :=
          MeasureTheory.setIntegral_mono_on hint hconst measurableSet_Icc
            (fun y _ => mul_le_mul_of_nonneg_left (bump_le ha k _) (by positivity))
      _ = (2 * a)⁻¹ := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          field_simp; ring

private lemma bump_integrable {a : ℝ} (ha : 0 < a) (k : ℕ) :
    MeasureTheory.Integrable (bump a k) := by
  let R : ℝ := ((k + 1 : ℕ) : ℝ) * a
  have hdom : MeasureTheory.Integrable ((Set.Icc (-R) R).indicator (fun _ => (2 * a)⁻¹)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
      (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  refine hdom.mono' (bump_stronglyMeasurable k).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (bump_nonneg ha k x)]
  by_cases hx : |x| ≤ R
  · rw [Set.indicator_of_mem (show x ∈ Set.Icc (-R) R from abs_le.mp hx)]; exact bump_le ha k x
  · rw [Set.indicator_of_notMem (show x ∉ Set.Icc (-R) R from fun h => hx (abs_le.mpr h)),
      bump_zero_of_gt k (lt_of_not_ge hx)]

private lemma bump_continuous_of_succ {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Continuous (bump a (k + 1)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  change ContinuousAt (fun x => ∫ y in Set.Icc (-a) a, (2 * a)⁻¹ * bump a k (x - y)) x₀
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => (2 * a)⁻¹ * (2 * a)⁻¹) ?_ ?_ ?_ ?_
  · filter_upwards with x
    exact (((bump_stronglyMeasurable k).comp_measurable (measurable_const.sub measurable_id)).const_mul _).aestronglyMeasurable
  · filter_upwards with x
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (bump_nonneg ha k _))]
    exact mul_le_mul_of_nonneg_left (bump_le ha k _) (by positivity)
  · exact MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · cases k with
    | zero =>
      -- Only two discontinuity points y = x₀ ± a have measure zero!
      have hne : ∀ᵐ y : ℝ ∂(MeasureTheory.volume.restrict (Set.Icc (-a) a)),
          y ≠ x₀ - a ∧ y ≠ x₀ + a := by
        refine MeasureTheory.ae_restrict_of_ae ?_
        have h1 : ∀ᵐ y : ℝ, y ≠ x₀ - a := by simp [MeasureTheory.ae_iff]
        have h2 : ∀ᵐ y : ℝ, y ≠ x₀ + a := by simp [MeasureTheory.ae_iff]
        exact h1.and h2
      filter_upwards [hne] with y ⟨h1, h2⟩
      have habs_ne : |x₀ - y| ≠ a := by
        intro heq
        rcases eq_or_eq_neg_of_abs_eq heq with h | h <;> [exact h1 (by linarith); exact h2 (by linarith)]
      have hcont : ContinuousAt (fun x => boxPdf a (x - y)) x₀ := by
        rcases lt_or_gt_of_ne habs_ne with hlt | hgt
        · have hnhd : {x : ℝ | |x - y| < a} ∈ nhds x₀ :=
            (isOpen_lt (by fun_prop) continuous_const).mem_nhds hlt
          refine (continuousAt_const (y := (2 * a)⁻¹)).congr ?_
          filter_upwards [hnhd] with x hx
          simp [boxPdf, hx.le]
        · have hnhd : {x : ℝ | a < |x - y|} ∈ nhds x₀ :=
            (isOpen_lt continuous_const (by fun_prop)).mem_nhds hgt
          refine (continuousAt_const (y := 0)).congr ?_
          filter_upwards [hnhd] with x hx
          simp [boxPdf, not_le.mpr hx]
      exact (continuous_const.continuousAt.mul hcont)
    | succ k' =>
      filter_upwards with y
      exact (continuous_const.mul ((bump_continuous_of_succ ha k').comp (continuous_id.sub continuous_const))).continuousAt

private lemma fourier_boxPdf {a : ℝ} (ha : 0 < a) (t : ℝ) :
    𝓕 (fun x : ℝ => (boxPdf a x : ℂ)) t = (sinc (2 * π * a * t) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I) • (boxPdf a x : ℂ)) =
      (Set.Icc (-a) a).indicator (fun x => ((2 * a)⁻¹ : ℂ) * Complex.exp (↑(-2 * π * t) * Complex.I * (x : ℂ))) := by
    ext x; unfold boxPdf Set.indicator
    by_cases hx : |x| ≤ a
    · simp only [if_pos hx, abs_le.mp hx, Set.mem_Icc, and_self, smul_eq_mul]
      push_cast; ring_nf
    · simp only [if_neg hx, show ¬ x ∈ Set.Icc (-a) a from fun h => hx (abs_le.mpr h),
        if_false, Complex.ofReal_zero, smul_zero]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    intervalIntegral.integral_const_mul]
  by_cases ht : t = 0
  · subst ht
    simp [sinc]
    have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp [ha_c]; norm_num
  · have hc_ne : ((↑(-2 * π * t) * Complex.I : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, ht, Complex.I_ne_zero]
    have hftc := integral_exp_mul_complex (a := -a) (b := a) hc_ne
    rw [hftc]
    have h2piat : 2 * π * a * t ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ha.ne') ht
    rw [sinc, if_neg h2piat]
    have he1 : Complex.exp (↑(-2 * π * t) * Complex.I * (a : ℂ)) =
        Complex.exp (-(((2 * π * a * t : ℝ) : ℂ) * Complex.I)) := by
      congr 1; push_cast; ring
    have he2 : Complex.exp (↑(-2 * π * t) * Complex.I * ((-a : ℝ) : ℂ)) =
        Complex.exp (((2 * π * a * t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [he1, he2]
    have hdiff : Complex.exp (-(((2 * π * a * t : ℝ) : ℂ) * Complex.I)) -
        Complex.exp (((2 * π * a * t : ℝ) : ℂ) * Complex.I) =
        -2 * Complex.I * ((Real.sin (2 * π * a * t) : ℝ) : ℂ) := by
      rw [show -(((2 * π * a * t : ℝ) : ℂ) * Complex.I) = (((-(2 * π * a * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hdiff]
    have hdenom : (2 : ℂ) * a * (↑(-2 * π * t) * Complex.I) =
        -2 * Complex.I * ((2 * π * a * t : ℝ) : ℂ) := by push_cast; ring
    rw [mul_div_assoc', show (2 * (a : ℂ))⁻¹ * (-2 * Complex.I * (Real.sin (2 * π * a * t) : ℂ)) =
        (-2 * Complex.I * (Real.sin (2 * π * a * t) : ℂ)) / (2 * (a : ℂ)) by ring,
      div_div, hdenom]
    push_cast
    field_simp [show (2 : ℂ) * π * a * t ≠ 0 by exact_mod_cast h2piat, Complex.I_ne_zero]

private lemma fourier_bump {a : ℝ} (ha : 0 < a) :
    ∀ k t, 𝓕 (fun x : ℝ => (bump a k x : ℂ)) t = (sinc (2 * π * a * t) : ℂ) ^ (k + 1)
  | 0, t => by change 𝓕 (fun x : ℝ => (boxPdf a x : ℂ)) t = _; simpa using fourier_boxPdf ha t
  | k + 1, t => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have heq : (fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I) • (bump a (k + 1) x : ℂ)) =
        fun x => ∫ y in Set.Icc (-a) a,
          Complex.exp (↑(-2 * π * x * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) * (bump a k (x - y) : ℂ) := by
      ext x; unfold bump
      have hof : (((∫ y in Set.Icc (-a) a, (2 * a)⁻¹ * bump a k (x - y)) : ℝ) : ℂ) =
          ∫ y in Set.Icc (-a) a, (((2 * a)⁻¹ * bump a k (x - y) : ℝ) : ℂ) :=
        (integral_ofReal (f := fun y => (2 * a)⁻¹ * bump a k (x - y))
          (μ := MeasureTheory.volume.restrict (Set.Icc (-a) a))).symm
      rw [smul_eq_mul, hof, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
      cases k <;> (dsimp only [bump]; push_cast; ring)
    rw [heq]
    have hswap : ∫ x : ℝ, (∫ y in Set.Icc (-a) a,
          Complex.exp (↑(-2 * π * x * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) * (bump a k (x - y) : ℂ)) =
        ∫ y in Set.Icc (-a) a, (∫ x : ℝ,
          Complex.exp (↑(-2 * π * x * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) * (bump a k (x - y) : ℂ)) := by
      refine MeasureTheory.integral_integral_swap ?_
      have hint_b := bump_integrable ha k
      have hbm : MeasureTheory.StronglyMeasurable (fun p : ℝ × ℝ => (2 * a)⁻¹ * bump a k (p.1 - p.2)) :=
        ((bump_stronglyMeasurable k).comp_measurable (measurable_fst.sub measurable_snd)).const_mul _
      have hprod_int : MeasureTheory.Integrable
          (fun p : ℝ × ℝ => ((2 * a)⁻¹ : ℝ) * bump a k (p.1 - p.2))
          (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Icc (-a) a))) := by
        rw [MeasureTheory.integrable_prod_iff' hbm.aestronglyMeasurable]
        refine ⟨?_, ?_⟩
        · filter_upwards with y
          exact (hint_b.comp_sub_right y).const_mul _
        · have heq_n : (fun y : ℝ => ∫ x : ℝ, ‖(2 * a)⁻¹ * bump a k (x - y)‖) =
              fun _ => (2 * a)⁻¹ * ∫ x : ℝ, bump a k x := by
            ext y
            have hpt : (fun x : ℝ => ‖(2 * a)⁻¹ * bump a k (x - y)‖) =
                fun x => (2 * a)⁻¹ * bump a k (x - y) := by
              ext x; exact Real.norm_of_nonneg (mul_nonneg (by positivity) (bump_nonneg ha k _))
            rw [hpt, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self]
          rw [heq_n]
          exact MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      refine hprod_int.mono' ?_ ?_
      · have hm1 : MeasureTheory.StronglyMeasurable
            (fun p : ℝ × ℝ => Complex.exp (↑(-2 * π * p.1 * t) * Complex.I) * ((2 * a)⁻¹ : ℂ)) :=
          (by fun_prop : Continuous fun p : ℝ × ℝ =>
            Complex.exp (↑(-2 * π * p.1 * t) * Complex.I) * ((2 * a)⁻¹ : ℂ)).stronglyMeasurable
        have hm2 : MeasureTheory.StronglyMeasurable (fun p : ℝ × ℝ => (bump a k (p.1 - p.2) : ℂ)) :=
          Complex.continuous_ofReal.comp_stronglyMeasurable
            ((bump_stronglyMeasurable k).comp_measurable (measurable_fst.sub measurable_snd))
        exact (hm1.mul hm2).aestronglyMeasurable
      · filter_upwards with p
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          show ‖((2 * a : ℂ)⁻¹)‖ = (2 * a)⁻¹ by
            rw [show (2 * a : ℂ)⁻¹ = (((2 * a)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)],
          Complex.norm_real, Real.norm_of_nonneg (bump_nonneg ha k _)]
    rw [hswap]
    have hinner : ∀ y : ℝ, (∫ x : ℝ,
          Complex.exp (↑(-2 * π * x * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) * (bump a k (x - y) : ℂ)) =
        Complex.exp (↑(-2 * π * y * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) *
          𝓕 (fun x : ℝ => (bump a k x : ℂ)) t := by
      intro y
      have hshift := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
        (fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) * (bump a k (x - y) : ℂ)) y
      rw [← hshift, Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [add_sub_cancel_right, smul_eq_mul,
        show (↑(-2 * π * (x + y) * t) * Complex.I : ℂ) =
          (↑(-2 * π * y * t) * Complex.I : ℂ) + (↑(-2 * π * x * t) * Complex.I : ℂ) by push_cast; ring,
        Complex.exp_add]
      ring
    simp_rw [hinner, MeasureTheory.integral_mul_const, fourier_bump ha k t]
    have hbox : (∫ y in Set.Icc (-a) a, Complex.exp (↑(-2 * π * y * t) * Complex.I)) * ((2 * a)⁻¹ : ℂ) =
        𝓕 (fun x : ℝ => (boxPdf a x : ℂ)) t := by
      rw [← MeasureTheory.integral_mul_const, Real.fourier_real_eq_integral_exp_smul]
      have heq' : (fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I) • (boxPdf a x : ℂ)) =
          (Set.Icc (-a) a).indicator (fun y => Complex.exp (↑(-2 * π * y * t) * Complex.I) * ((2 * a)⁻¹ : ℂ)) := by
        ext x; unfold boxPdf Set.indicator
        by_cases hx : |x| ≤ a
        · simp [if_pos hx, abs_le.mp hx, smul_eq_mul]
        · simp [if_neg hx, show ¬ x ∈ Set.Icc (-a) a from fun h => hx (abs_le.mpr h)]
      rw [heq', MeasureTheory.integral_indicator measurableSet_Icc]
    rw [hbox, fourier_boxPdf ha t]; ring

private lemma sinc_pow_integrable {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) :
    MeasureTheory.Integrable (fun t : ℝ => (sinc (2 * π * a * t) : ℂ) ^ k) := by
  let c : ℝ := 2 * π * a
  have hc : 0 < c := by positivity
  let bound : ℝ → ℝ := fun t => if |c * t| ≤ 1 then 1 else |c * t|⁻¹ ^ 2
  have hb_int : MeasureTheory.Integrable bound := by
    have h1 : MeasureTheory.Integrable ((Set.Icc (-c⁻¹) c⁻¹).indicator (fun _ => (1 : ℝ))) :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    have h2 : MeasureTheory.Integrable ((Set.Ioi c⁻¹).indicator (fun t : ℝ => (c * t)⁻¹ ^ 2)) := by
      rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
      have := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := c⁻¹) (by norm_num) (by positivity)
      have hsc : MeasureTheory.IntegrableOn (fun t : ℝ => c⁻¹ ^ 2 * t ^ (-2 : ℝ)) (Set.Ioi c⁻¹) :=
        this.const_mul (c⁻¹ ^ 2)
      refine hsc.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      have ht0 : 0 < t := lt_trans (by positivity) ht
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
      ring
    have h3 : MeasureTheory.Integrable ((Set.Iio (-c⁻¹)).indicator (fun t : ℝ => (c * t)⁻¹ ^ 2)) := by
      have hcomp := h2.comp_neg
      refine hcomp.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]
      by_cases ht : t < -c⁻¹
      · rw [if_pos (by linarith), if_pos ht]; ring
      · rw [if_neg (by linarith), if_neg ht]
    refine ((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [bound]
    by_cases ht : |c * t| ≤ 1
    · rw [if_pos ht]
      have hle : |t| ≤ c⁻¹ := by
        rw [abs_mul, abs_of_pos hc, mul_comm] at ht
        rw [← one_div, le_div_iff₀ hc]
        exact ht
      have hmem : t ∈ Set.Icc (-c⁻¹) c⁻¹ := abs_le.mp hle
      have hno1 : t ∉ Set.Ioi c⁻¹ := by simp; linarith [hmem.2]
      have hno2 : t ∉ Set.Iio (-c⁻¹) := by simp; linarith [hmem.1]
      simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem hno1, Set.indicator_of_notMem hno2]
    · rw [if_neg ht]
      have hgt : c⁻¹ < |t| := by
        rw [abs_mul, abs_of_pos hc, not_le] at ht
        rw [show c⁻¹ = 1 / c by ring, div_lt_iff₀ hc]
        linarith
      have hno0 : t ∉ Set.Icc (-c⁻¹) c⁻¹ := fun h => by linarith [abs_le.mpr h]
      rcases lt_or_gt_of_ne (show t ≠ 0 by intro h; simp [h] at hgt; linarith [inv_pos.mpr hc]) with hn | hp
      · have hmem : t ∈ Set.Iio (-c⁻¹) := by rw [abs_of_neg hn] at hgt; simp; linarith
        have hno1 : t ∉ Set.Ioi c⁻¹ := by simp; linarith [inv_pos.mpr hc]
        simp [Set.indicator_of_notMem hno0, Set.indicator_of_notMem hno1, Set.indicator_of_mem hmem,
          abs_of_pos hc, abs_of_neg hn]
      · have hmem : t ∈ Set.Ioi c⁻¹ := by rw [abs_of_pos hp] at hgt; exact hgt
        have hno2 : t ∉ Set.Iio (-c⁻¹) := by simp; linarith [inv_pos.mpr hc]
        simp [Set.indicator_of_notMem hno0, Set.indicator_of_mem hmem, Set.indicator_of_notMem hno2,
          abs_of_pos hc, abs_of_pos hp]
  refine hb_int.mono'
    ((Complex.continuous_ofReal.comp (continuous_sinc.comp (continuous_const.mul continuous_id))).pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  dsimp only [bound]
  by_cases ht : |c * t| ≤ 1
  · rw [if_pos ht]; exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
  · rw [if_neg ht]
    have hne : c * t ≠ 0 := fun h => ht (by simp [h])
    have hinv_le1 : |c * t|⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (abs_pos.mpr hne)]; linarith
    calc |sinc (c * t)| ^ k ≤ |c * t|⁻¹ ^ k :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_inv _ hne) k
      _ ≤ |c * t|⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hinv_le1 hk

private lemma bump_eq_integral_sinc {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    bump a (2 * s - 1) u =
      ∫ t : ℝ, Real.cos (2 * π * t * u) * sinc (2 * π * a * t) ^ (2 * s) := by
  have hk_eq : 2 * s - 1 + 1 = 2 * s := by omega
  have hcont : Continuous (fun x : ℝ => (bump a (2 * s - 1) x : ℂ)) := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * s - 1 = k + 1 := ⟨2 * s - 2, by omega⟩
    rw [hk]
    exact Complex.continuous_ofReal.comp (bump_continuous_of_succ ha k)
  have hint : MeasureTheory.Integrable (fun x : ℝ => (bump a (2 * s - 1) x : ℂ)) :=
    (bump_integrable ha (2 * s - 1)).ofReal
  have hf_eq : 𝓕 (fun x : ℝ => (bump a (2 * s - 1) x : ℂ)) =
      fun t : ℝ => (sinc (2 * π * a * t) : ℂ) ^ (2 * s) := by
    ext t; rw [fourier_bump ha (2 * s - 1) t, hk_eq]
  have hf_int : MeasureTheory.Integrable (𝓕 (fun x : ℝ => (bump a (2 * s - 1) x : ℂ))) := by
    rw [hf_eq]; exact sinc_pow_integrable ha (by omega)
  have hinv := congrFun (hcont.fourierInv_fourier_eq hint hf_int) u
  rw [hf_eq, Real.fourierInv_eq'] at hinv
  have hre := congrArg Complex.re hinv
  rw [Complex.ofReal_re] at hre
  rw [← hre]
  have hint_v : MeasureTheory.Integrable (fun t : ℝ =>
      Complex.exp (↑(2 * π * inner ℝ t u) * Complex.I) • (sinc (2 * π * a * t) : ℂ) ^ (2 * s)) := by
    refine (sinc_pow_integrable ha (by omega : 2 ≤ 2 * s)).norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact ((by fun_prop : Continuous fun t : ℝ =>
          Complex.exp (↑(2 * π * inner ℝ t u) * Complex.I)).mul
        ((Complex.continuous_ofReal.comp (continuous_sinc.comp (continuous_const.mul continuous_id))).pow (2 * s))).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre_int := Complex.reCLM.integral_comp_comm hint_v
  change Complex.reCLM (∫ v : ℝ, Complex.exp (↑(2 * π * inner ℝ v u) * Complex.I) •
      (sinc (2 * π * a * v) : ℂ) ^ (2 * s)) = _
  rw [← hre_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Complex.reCLM_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, ← Complex.ofReal_pow]
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [show 2 * π * (u * t) = 2 * π * t * u by ring]

private lemma sinc_pow_tail_le {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 1 ≤ s) :
    let T := 4 / (2 * π * a)
    ∫ t in {t : ℝ | T < |t|}, sinc (2 * π * a * t) ^ (2 * s) ≤
      (1 / (π * a)) * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
  let c : ℝ := 2 * π * a
  have hc : 0 < c := by positivity
  let T : ℝ := 4 / c
  have hT_pos : 0 < T := by positivity
  have hpos_int : ∫ t in Set.Ioi T, (c * t)⁻¹ ^ (2 * s) =
      (1 / c) * ((2 * s - 1 : ℕ) : ℝ)⁻¹ * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
    have h1 := integral_Ioi_rpow_of_lt (a := -((2 * s : ℕ) : ℝ)) (c := T)
      (by have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          push_cast; linarith) hT_pos
    have heq_f : ∀ t ∈ Set.Ioi T, (c * t)⁻¹ ^ (2 * s) = c⁻¹ ^ (2 * s) * t ^ (-((2 * s : ℕ) : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := hT_pos.trans ht
      rw [show (c * t)⁻¹ ^ (2 * s) = c⁻¹ ^ (2 * s) * (t ^ (2 * s))⁻¹ by
          rw [mul_inv_rev, mul_pow, mul_comm, show t⁻¹ ^ (2 * s) = (t ^ (2 * s))⁻¹ from inv_pow t (2 * s)],
        Real.rpow_neg ht0.le, Real.rpow_natCast]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_f,
      MeasureTheory.integral_const_mul, h1]
    have hsub : -((2 * s : ℕ) : ℝ) + 1 = -((2 * s - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * s)]; ring
    rw [hsub, Real.rpow_neg hT_pos.le, Real.rpow_natCast]
    have hT_pow : (T ^ (2 * s - 1))⁻¹ = c ^ (2 * s - 1) * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
      dsimp only [T]; rw [div_pow, inv_div, div_eq_mul_inv]
    rw [hT_pow]
    have hc_pow : c⁻¹ ^ (2 * s) * c ^ (2 * s - 1) = c⁻¹ := by
      have : 2 * s = 2 * s - 1 + 1 := by omega
      nth_rw 1 [this]
      rw [pow_succ, inv_pow, mul_assoc, mul_comm c⁻¹ _, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
    calc c⁻¹ ^ (2 * s) * (-(c ^ (2 * s - 1) * ((4 : ℝ) ^ (2 * s - 1))⁻¹) / -((2 * s - 1 : ℕ) : ℝ))
        = (c⁻¹ ^ (2 * s) * c ^ (2 * s - 1)) * ((2 * s - 1 : ℕ) : ℝ)⁻¹ * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
          ring
      _ = (1 / c) * ((2 * s - 1 : ℕ) : ℝ)⁻¹ * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
          rw [hc_pow, one_div]
  have hsinc_int : MeasureTheory.Integrable (fun t : ℝ => sinc (c * t) ^ (2 * s)) := by
    have := (sinc_pow_integrable ha (by omega : 2 ≤ 2 * s)).re
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have hset_eq : {t : ℝ | T < |t|} = Set.Ioi T ∪ Set.Iio (-T) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith); exact Or.inl h; exact Or.inr (by linarith)]
  have hdisj : Disjoint (Set.Ioi T) (Set.Iio (-T)) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp at h1 h2; linarith
  have hsplit : ∫ t in {t : ℝ | T < |t|}, sinc (c * t) ^ (2 * s) =
      (∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s)) + (∫ t in Set.Iio (-T), sinc (c * t) ^ (2 * s)) := by
    rw [hset_eq]
    exact MeasureTheory.setIntegral_union hdisj measurableSet_Iio hsinc_int.integrableOn hsinc_int.integrableOn
  have hsym : ∫ t in Set.Iio (-T), sinc (c * t) ^ (2 * s) =
      ∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s) := by
    have hcomp := MeasureTheory.integral_neg_eq_self
      (μ := MeasureTheory.volume) (fun t => (Set.Ioi T).indicator (fun t => sinc (c * t) ^ (2 * s)) t)
    have h1 : (fun t : ℝ => (Set.Ioi T).indicator (fun t => sinc (c * t) ^ (2 * s)) (-t)) =
        (Set.Iio (-T)).indicator (fun t => sinc (c * t) ^ (2 * s)) := by
      ext t; simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]
      by_cases ht : t < -T
      · rw [if_pos (by linarith), if_pos ht]
        have : sinc (c * -t) = sinc (c * t) := by
          by_cases hz : c * t = 0
          · simp [hz]
          · simp [sinc, hz, Real.sin_neg]
        rw [this]
      · rw [if_neg (by linarith), if_neg ht]
    rw [h1, MeasureTheory.integral_indicator measurableSet_Iio,
      MeasureTheory.integral_indicator measurableSet_Ioi] at hcomp
    exact hcomp
  have hle_pos : ∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s) ≤
      (1 / c) * ((2 * s - 1 : ℕ) : ℝ)⁻¹ * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
    rw [← hpos_int]
    refine MeasureTheory.setIntegral_mono_on hsinc_int.integrableOn ?_ measurableSet_Ioi fun t ht => ?_
    · have h1 := integrableOn_Ioi_rpow_of_lt (a := -((2 * s : ℕ) : ℝ)) (c := T)
        (by
          have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          push_cast; linarith) hT_pos
      have hsc : MeasureTheory.IntegrableOn (fun t : ℝ => c⁻¹ ^ (2 * s) * t ^ (-((2 * s : ℕ) : ℝ))) (Set.Ioi T) :=
        h1.const_mul (c⁻¹ ^ (2 * s))
      refine hsc.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      have ht0 : 0 < t := hT_pos.trans ht
      rw [show (c * t)⁻¹ ^ (2 * s) = c⁻¹ ^ (2 * s) * (t ^ (2 * s))⁻¹ by
          rw [mul_inv_rev, mul_pow, mul_comm, show t⁻¹ ^ (2 * s) = (t ^ (2 * s))⁻¹ from inv_pow t (2 * s)],
        Real.rpow_neg ht0.le, Real.rpow_natCast]
    · have ht0 : 0 < t := hT_pos.trans ht
      have hct : 0 < c * t := mul_pos hc ht0
      have := abs_sinc_le_inv (c * t) hct.ne'
      rw [abs_of_pos hct] at this
      calc sinc (c * t) ^ (2 * s) = |sinc (c * t)| ^ (2 * s) := by
            rw [show 2 * s = 2 * s from rfl, pow_mul, pow_mul, sq_abs]
        _ ≤ (c * t)⁻¹ ^ (2 * s) := pow_le_pow_left₀ (abs_nonneg _) this (2 * s)
  dsimp only
  rw [hsplit, hsym]
  have hinv_le : ((2 * s - 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by exact_mod_cast (by omega : 0 < 2 * s - 1))]
    exact_mod_cast (by omega : 1 ≤ 2 * s - 1)
  have h2c : 2 * (1 / c) = 1 / (π * a) := by dsimp only [c]; ring
  calc (∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s)) + (∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s))
      = 2 * ∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s) := (two_mul _).symm
    _ ≤ 2 * ((1 / c) * ((2 * s - 1 : ℕ) : ℝ)⁻¹ * ((4 : ℝ) ^ (2 * s - 1))⁻¹) := by linarith only [hle_pos]
    _ ≤ 2 * ((1 / c) * 1 * ((4 : ℝ) ^ (2 * s - 1))⁻¹) := by
        gcongr
    _ = (1 / (π * a)) * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by rw [← h2c]; ring

/- Part 5: Bernoulli subset-sum characteristic function & Fourier minor-arc theorem -/

private noncomputable def bernSum (p : ℝ) (f : ℝ → ℝ) : List ℕ → ℝ
  | [] => f 0
  | n :: l => (1 - p) * bernSum p f l + p * bernSum p (fun u => f (u + (n : ℝ)⁻¹)) l

private lemma bernSum_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (l : List ℕ) (f : ℝ → ℝ), (∀ u, 0 ≤ f u) → 0 ≤ bernSum p f l
  | [], f, hf => hf 0
  | n :: l, f, hf =>
    add_nonneg (mul_nonneg (by linarith) (bernSum_nonneg hp0 hp1 l f hf))
      (mul_nonneg hp0 (bernSum_nonneg hp0 hp1 l (fun u => f (u + (n : ℝ)⁻¹)) (fun u => hf _)))

private lemma bernSum_exists_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (l : List ℕ) (f : ℝ → ℝ), 0 < bernSum p f l →
      ∃ S : Multiset ℕ, S ≤ (l : Multiset ℕ) ∧ 0 < f (mass S)
  | [], f, hpos => ⟨0, le_rfl, by simpa [mass, bernSum] using hpos⟩
  | n :: l, f, hpos => by
    unfold bernSum at hpos
    by_cases h1 : 0 < bernSum p f l
    · obtain ⟨S, hSl, hSf⟩ := bernSum_exists_pos hp0 hp1 l f h1
      exact ⟨S, hSl.trans (Multiset.le_cons_self _ _), hSf⟩
    · have h2 : 0 < bernSum p (fun u => f (u + (n : ℝ)⁻¹)) l := by
        by_contra hle; push Not at h1 hle
        nlinarith
      obtain ⟨S, hSl, hSf⟩ := bernSum_exists_pos hp0 hp1 l (fun u => f (u + (n : ℝ)⁻¹)) h2
      refine ⟨n ::ₘ S, Multiset.cons_le_cons n hSl, ?_⟩
      rwa [mass_cons, add_comm]

private lemma bernSum_cos_integral (p : ℝ) (c : ℝ) (g : ℝ → ℝ) (hg : MeasureTheory.Integrable g) :
    ∀ (l : List ℕ) (shift : ℝ),
      bernSum p (fun u => ∫ t : ℝ, Real.cos (2 * π * t * (u + shift - c)) * g t) l =
      ∫ t : ℝ, (Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) *
        ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re * g t := by
  intro l
  induction l with
  | nil =>
    intro shift
    simp only [bernSum, zero_add, List.map_nil, List.prod_nil, mul_one,
      Complex.exp_ofReal_mul_I_re]
  | cons n l ih =>
    intro shift
    unfold bernSum
    rw [ih shift]
    have ih2 := ih (shift + (n : ℝ)⁻¹)
    have hcongr : bernSum p (fun u => ∫ t : ℝ, Real.cos (2 * π * t * (u + (n : ℝ)⁻¹ + shift - c)) * g t) l =
        bernSum p (fun u => ∫ t : ℝ, Real.cos (2 * π * t * (u + (shift + (n : ℝ)⁻¹) - c)) * g t) l := by
      congr 1; ext u; congr 1; ext t; congr 2; ring
    rw [hcongr, ih2]
    let P_l : ℝ → ℂ := fun t =>
      (l.map fun k : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)).prod
    have hPl_cont : Continuous P_l := by
      have haux : ∀ l' : List ℕ, Continuous fun t : ℝ =>
          (l'.map fun k : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)).prod := by
        intro l'
        induction l' with
        | nil => simpa using continuous_const
        | cons k l'' ihl =>
          simp only [List.map_cons, List.prod_cons]
          exact (by fun_prop : Continuous fun t : ℝ =>
            (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)).mul ihl
      exact haux l
    have hPl_bdd : ∀ (l' : List ℕ) (t : ℝ),
        ‖(l'.map fun k : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)).prod‖ ≤
          (1 + |p| * 2) ^ l'.length := by
      intro l' t
      induction l' with
      | nil => simp
      | cons k l'' ihl' =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
        refine mul_le_mul ?_ ihl' (norm_nonneg _) (by positivity)
        calc ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)‖
            ≤ ‖(1 - (p : ℂ))‖ + ‖(p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)‖ := norm_add_le _ _
          _ ≤ (1 + |p|) + |p| * 1 := by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
              have : ‖(1 : ℂ) - p‖ ≤ 1 + |p| := by
                calc ‖(1 : ℂ) - p‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ)‖ := norm_sub_le _ _
                  _ = 1 + |p| := by simp [Complex.norm_real]
              linarith
          _ = 1 + |p| * 2 := by ring
    have hint1 : MeasureTheory.Integrable (fun t : ℝ =>
        (Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t).re * g t) := by
      refine (hg.norm.const_mul ((1 + |p| * 2) ^ l.length)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact (Complex.continuous_re.comp ((by fun_prop : Continuous fun t : ℝ =>
          Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I)).mul hPl_cont)).aestronglyMeasurable.mul
          hg.aestronglyMeasurable
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖(Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t).re‖
            ≤ ‖Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t‖ := Complex.abs_re_le_norm _
          _ = ‖P_l t‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          _ ≤ (1 + |p| * 2) ^ l.length := hPl_bdd l t
    have hint2 : MeasureTheory.Integrable (fun t : ℝ =>
        (Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t).re * g t) := by
      refine (hg.norm.const_mul ((1 + |p| * 2) ^ l.length)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact (Complex.continuous_re.comp ((by fun_prop : Continuous fun t : ℝ =>
          Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I)).mul hPl_cont)).aestronglyMeasurable.mul
          hg.aestronglyMeasurable
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖(Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t).re‖
            ≤ ‖Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t‖ := Complex.abs_re_le_norm _
          _ = ‖P_l t‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          _ ≤ (1 + |p| * 2) ^ l.length := hPl_bdd l t
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hint1.const_mul _) (hint2.const_mul _)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hfact : Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) *
        ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)) * P_l t =
        (1 - (p : ℂ)) * (Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t) +
        (p : ℂ) * (Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t) := by
      have he : Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) *
          Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) =
          Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (p : ℂ) * P_l t * he
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    have hrew_pl : (List.map (fun n : ℕ => 1 - (p : ℂ) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)) l).prod = P_l t := rfl
    rw [hrew_pl, hfact, Complex.add_re]
    have hre1 : ((1 - (p : ℂ)) * (Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t)).re =
        (1 - p) * (Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t).re := by
      rw [show (1 : ℂ) - p = ((1 - p : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre2 : ((p : ℂ) * (Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t)).re =
        p * (Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre1, hre2]; ring

private lemma psi_gauss_err {X : Multiset ℕ} {M c p τ t : ℝ}
    (hM_ge_big : (10 : ℝ) ^ 20 ≤ M)
    (hX_rng : ∀ n ∈ X, M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M)
    (hX_mass : 2 ≤ mass X)
    (hc_lt1 : c < 1)
    (hp_def : p = c / mass X)
    (hp_pos : 0 < p) (hp_le1 : p ≤ 1)
    (hτ6 : τ ≤ 6 * Real.sqrt M)
    (ht : |t| ≤ τ) :
    let l := X.toList
    let V := (l.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum
    let σ2 := p * (1 - p) * V
    ‖Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod) -
      (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ)‖ ≤ 200000 / Real.sqrt M := by
  let l : List ℕ := X.toList
  have hl_coe : (l : Multiset ℕ) = X := Multiset.coe_toList X
  have hsum_inv : (l.map fun n : ℕ => (n : ℝ)⁻¹).sum = mass X := by
    change ((l : Multiset ℕ).map fun n : ℕ => (n : ℝ)⁻¹).sum = mass X
    rw [hl_coe]; rfl
  let V : ℝ := (l.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum
  let σ2 : ℝ := p * (1 - p) * V
  let ψ : ℝ → ℂ := fun u =>
    Complex.exp (↑(2 * π * u * (-c)) * Complex.I) *
      ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * u * (n : ℝ)⁻¹) * Complex.I)).prod)
  have hM_pos : 0 < M := by linarith only [hM_ge_big]
  have hsqM : (10 : ℝ) ^ 10 ≤ Real.sqrt M := by
    have := Real.sqrt_le_sqrt hM_ge_big
    rw [show (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  change ‖ψ t - (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ)‖ ≤ 200000 / Real.sqrt M
  have ht_fac : ψ t = (l.map fun n : ℕ =>
      Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) *
        ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I))).prod := by
    have hprod : ∀ l' : List ℕ,
        Complex.exp (↑(-2 * π * t * p * (l'.map fun n : ℕ => (n : ℝ)⁻¹).sum) * Complex.I) *
          (l'.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod =
        (l'.map fun n : ℕ =>
          Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) *
            ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I))).prod := by
      intro l'
      induction l' with
      | nil => simp
      | cons n l'' ih =>
        simp only [List.map_cons, List.sum_cons, List.prod_cons]
        have he : Complex.exp (↑(-2 * π * t * p * ((n : ℝ)⁻¹ + (l''.map fun k : ℕ => (k : ℝ)⁻¹).sum)) * Complex.I) =
            Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) *
            Complex.exp (↑(-2 * π * t * p * (l''.map fun k : ℕ => (k : ℝ)⁻¹).sum) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he, ← ih]
        set E1 := Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)
        set E2 := Complex.exp (↑(-2 * π * t * p * (l''.map fun k : ℕ => (k : ℝ)⁻¹).sum) * Complex.I)
        set F1 := (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)
        set P2 := (l''.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod
        ring
    have hcp : -2 * π * t * p * (l.map fun n : ℕ => (n : ℝ)⁻¹).sum = 2 * π * t * (-c) := by
      rw [hsum_inv]; rw [hp_def]; field_simp [show mass X ≠ 0 by linarith only [hX_mass]]
    dsimp only [ψ]; rw [← hprod l, hcp]
  have hg_fac : (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ) =
      (l.map fun n : ℕ => (Real.exp (-p * (1 - p) * (2 * π * t * (n : ℝ)⁻¹) ^ 2 / 2) : ℂ)).prod := by
    have haux : ∀ l' : List ℕ,
        (l'.map fun n : ℕ => (Real.exp (-p * (1 - p) * (2 * π * t * (n : ℝ)⁻¹) ^ 2 / 2) : ℂ)).prod =
        (Real.exp (-2 * π ^ 2 * p * (1 - p) * t ^ 2 * (l'.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum) : ℂ) := by
      intro l'
      induction l' with
      | nil => simp
      | cons n l'' ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; ring
    rw [haux l]; dsimp only [σ2, V]; congr 2; ring
  have htele : ∀ (l' : List ℕ) (f g : ℕ → ℂ),
      (∀ n ∈ l', ‖f n‖ ≤ 1) → (∀ n ∈ l', ‖g n‖ ≤ 1) →
      ‖(l'.map f).prod - (l'.map g).prod‖ ≤ (l'.map fun n => ‖f n - g n‖).sum := by
    have hprod_le1 : ∀ (l' : List ℕ) (f : ℕ → ℂ), (∀ x ∈ l', ‖f x‖ ≤ 1) → ‖(l'.map f).prod‖ ≤ 1 := by
      intro l' f hf
      induction l' with
      | nil => simp
      | cons k l'' ih' =>
        simp only [List.map_cons, List.prod_cons, norm_mul]
        exact mul_le_one₀ (hf k (by simp)) (norm_nonneg _) (ih' fun x hx => hf x (by simp [hx]))
    intro l' f g hf hg
    induction l' with
    | nil => simp
    | cons n l'' ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have heq : f n * (l''.map f).prod - g n * (l''.map g).prod =
          (f n - g n) * (l''.map f).prod + g n * ((l''.map f).prod - (l''.map g).prod) := by ring
      rw [heq]
      have hpf : ‖(l''.map f).prod‖ ≤ 1 := hprod_le1 l'' f (fun x hx => hf x (by simp [hx]))
      calc ‖(f n - g n) * (l''.map f).prod + g n * ((l''.map f).prod - (l''.map g).prod)‖
          ≤ ‖(f n - g n) * (l''.map f).prod‖ + ‖g n * ((l''.map f).prod - (l''.map g).prod)‖ := norm_add_le _ _
        _ = ‖f n - g n‖ * ‖(l''.map f).prod‖ + ‖g n‖ * ‖(l''.map f).prod - (l''.map g).prod‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ‖f n - g n‖ * 1 + 1 * (l''.map fun k => ‖f k - g k‖).sum :=
            add_le_add (mul_le_mul_of_nonneg_left hpf (norm_nonneg _))
              (mul_le_mul (hg n (by simp)) (ih (fun x hx => hf x (by simp [hx]))
                (fun x hx => hg x (by simp [hx]))) (norm_nonneg _) zero_le_one)
        _ = ‖f n - g n‖ + (l''.map fun k => ‖f k - g k‖).sum := by ring
  rw [ht_fac, hg_fac]
  refine (htele l _ _ ?_ ?_).trans ?_
  · intro n _
    rw [norm_mul, show -(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I =
        ↑(-p * (2 * π * t * (n : ℝ)⁻¹)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul,
      show (↑(2 * π * t * (n : ℝ)⁻¹) : ℂ) * Complex.I =
        2 * ↑π * ↑(t * (n : ℝ)⁻¹) * Complex.I by push_cast; ring]
    exact elem_norm_le_one (x := t * (n : ℝ)⁻¹) hp_pos.le hp_le1
  · intro n _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp_pos.le (sub_nonneg.mpr hp_le1)
    have hsnn := sq_nonneg (2 * π * t * (n : ℝ)⁻¹)
    nlinarith only [mul_nonneg hp1p hsnn]
  · have hsum_err : (l.map fun n : ℕ =>
        ‖Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) *
            ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)) -
          (Real.exp (-p * (1 - p) * (2 * π * t * (n : ℝ)⁻¹) ^ 2 / 2) : ℂ)‖).sum ≤
        (l.map fun n : ℕ => p * (2 * π * |t|) ^ 3 * (n : ℝ)⁻¹ ^ 3).sum := by
      have haux : ∀ l' : List ℕ, (∀ n ∈ l', M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M) →
          (l'.map fun n : ℕ =>
            ‖Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) *
                ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)) -
              (Real.exp (-p * (1 - p) * (2 * π * t * (n : ℝ)⁻¹) ^ 2 / 2) : ℂ)‖).sum ≤
            (l'.map fun n : ℕ => p * (2 * π * |t|) ^ 3 * (n : ℝ)⁻¹ ^ 3).sum := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons n l'' ih =>
          simp only [List.map_cons, List.sum_cons]
          refine add_le_add ?_ (ih (fun x hx => hl' x (by simp [hx])))
          have hn1 := (hl' n (by simp)).1
          have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM_pos hn1
          have hθ : |2 * π * t * (n : ℝ)⁻¹| ≤ 1 := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos (inv_pos.mpr hn_pos)]
            have hpi : π < 4 := Real.pi_lt_four
            have ht_inv : |t| * (n : ℝ)⁻¹ ≤ 6 / Real.sqrt M := by
              calc |t| * (n : ℝ)⁻¹ ≤ (6 * Real.sqrt M) * M⁻¹ :=
                    mul_le_mul (ht.trans hτ6) (inv_anti₀ hM_pos hn1) (by positivity) (by positivity)
                _ = (6 * Real.sqrt M) / (Real.sqrt M * Real.sqrt M) := by
                    rw [div_eq_mul_inv, Real.mul_self_sqrt hM_pos.le]
                _ = 6 / Real.sqrt M := by
                    field_simp [show Real.sqrt M ≠ 0 by positivity]
            rw [mul_assoc]
            calc 2 * π * (|t| * (n : ℝ)⁻¹) ≤ 2 * 4 * (6 / Real.sqrt M) := by gcongr
              _ = 48 / Real.sqrt M := by ring
              _ ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith only [hsqM]
          have := elem_taylor_bound hp_pos.le hp_le1 hθ
          refine this.trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
            abs_of_pos (inv_pos.mpr hn_pos), mul_pow]
          ring
      exact haux l (fun n hn => hX_rng n (by rwa [← hl_coe, Multiset.mem_coe]))
    have hsum_3 : (l.map fun n : ℕ => p * (2 * π * |t|) ^ 3 * (n : ℝ)⁻¹ ^ 3).sum ≤
        p * (2 * π * |t|) ^ 3 * (mass X / M ^ 2) := by
      have haux : ∀ l' : List ℕ, (∀ n ∈ l', M ≤ (n : ℝ)) →
          (l'.map fun n : ℕ => p * (2 * π * |t|) ^ 3 * (n : ℝ)⁻¹ ^ 3).sum ≤
            p * (2 * π * |t|) ^ 3 * ((l'.map fun n : ℕ => (n : ℝ)⁻¹).sum / M ^ 2) := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons n l'' ih =>
          simp only [List.map_cons, List.sum_cons, add_div, mul_add]
          refine add_le_add ?_ (ih (fun x hx => hl' x (by simp [hx])))
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [show (n : ℝ)⁻¹ ^ 3 = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ ^ 2 by ring, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by
            rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hM_pos (hl' n (by simp))) 2)
            (by positivity)
      have := haux l (fun n hn => (hX_rng n (by rwa [← hl_coe, Multiset.mem_coe])).1)
      rwa [hsum_inv] at this
    have hfinal : p * (2 * π * |t|) ^ 3 * (mass X / M ^ 2) ≤ 200000 / Real.sqrt M := by
      have hpm : p * mass X = c := by rw [hp_def]; field_simp [show mass X ≠ 0 by linarith only [hX_mass]]
      have h1 : 2 * π * |t| ≤ 48 * Real.sqrt M := by
        have hpi : π < 4 := Real.pi_lt_four
        nlinarith only [hpi, ht, hτ6, abs_nonneg t]
      calc p * (2 * π * |t|) ^ 3 * (mass X / M ^ 2)
          = c * (2 * π * |t|) ^ 3 / M ^ 2 := by rw [← hpm]; ring
        _ ≤ 1 * (48 * Real.sqrt M) ^ 3 / M ^ 2 := by
            gcongr
        _ = 110592 * (Real.sqrt M ^ 2 * Real.sqrt M) / M ^ 2 := by ring
        _ = 110592 / Real.sqrt M := by
            rw [Real.sq_sqrt hM_pos.le,
              show M ^ 2 = M * (Real.sqrt M * Real.sqrt M) by rw [Real.mul_self_sqrt hM_pos.le]; ring]
            field_simp [hM_pos.ne', show Real.sqrt M ≠ 0 by positivity]
        _ ≤ 200000 / Real.sqrt M := by gcongr; norm_num
    linarith only [hsum_err, hsum_3, hfinal]

private lemma region1_lower_bound {N s : ℕ} {a M σ σ2 τ : ℝ} {ψ : ℝ → ℂ}
    (hs_ge4 : 4 ≤ s)
    (_ha_pos : 0 < a)
    (ha_def : a = ((N : ℝ) + 1)⁻¹ / (4 * (s : ℝ)))
    (hM_ge_big : (10 : ℝ) ^ 20 ≤ M)
    (hN_ge_M : M ≤ (N : ℝ))
    (hσ_pos : 0 < σ)
    (hσ_sq : σ ^ 2 = σ2)
    (hτ_def : τ = 2 / σ)
    (hτ6 : τ ≤ 6 * Real.sqrt M)
    (hψ_gauss : ∀ t : ℝ, |t| ≤ τ →
      ‖ψ t - (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ)‖ ≤ 200000 / Real.sqrt M)
    (hψg_int : MeasureTheory.Integrable (fun t : ℝ => (ψ t).re * sinc (2 * π * a * t) ^ (2 * s))) :
    (1 / (16 * σ)) - (1 / (100 * σ)) ≤ ∫ t in Set.Icc (-τ) τ, (ψ t).re * sinc (2 * π * a * t) ^ (2 * s) := by
  let g : ℝ → ℝ := fun t => sinc (2 * π * a * t) ^ (2 * s)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  have hM_pos : 0 < M := by linarith only [hM_ge_big]
  have hσ2_pos : 0 < σ2 := by rw [← hσ_sq]; positivity
  have hτ_pos : 0 < τ := by rw [hτ_def]; positivity
  have hsqM : (10 : ℝ) ^ 10 ≤ Real.sqrt M := by
    have := Real.sqrt_le_sqrt hM_ge_big
    rw [show (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hsinc_lo : ∀ t ∈ Set.Icc (-τ) τ, (1 / 2 : ℝ) ≤ g t := by
    intro t ht
    have habs : |t| ≤ τ := abs_le.mpr ht
    have harg_s : (s : ℝ) * (2 * π * a * t) ^ 2 ≤ 1 := by
      have hτ_le : τ ≤ 6 * Real.sqrt M := hτ6
      have ha_eq : 2 * π * a = π / (2 * (s : ℝ) * ((N : ℝ) + 1)) := by
        rw [ha_def]; field_simp; ring
      have hpi : π < 4 := Real.pi_lt_four
      have h1 : |2 * π * a * t| ≤ 12 / ((s : ℝ) * Real.sqrt M) := by
        rw [ha_eq, abs_mul, abs_of_pos (by positivity)]
        calc π / (2 * (s : ℝ) * ((N : ℝ) + 1)) * |t|
            ≤ 4 / (2 * (s : ℝ) * M) * (6 * Real.sqrt M) := by
              refine mul_le_mul ?_ (habs.trans hτ_le) (abs_nonneg _) (by positivity)
              gcongr; linarith only [hN_ge_M]
          _ = 24 * Real.sqrt M / (2 * (s : ℝ) * (Real.sqrt M * Real.sqrt M)) := by
              rw [Real.mul_self_sqrt hM_pos.le]; ring
          _ = 12 / ((s : ℝ) * Real.sqrt M) := by
              field_simp [show Real.sqrt M ≠ 0 by positivity, show (s : ℝ) ≠ 0 by positivity]; ring
      rw [← sq_abs]
      calc (s : ℝ) * |2 * π * a * t| ^ 2
          ≤ (s : ℝ) * (12 / ((s : ℝ) * Real.sqrt M)) ^ 2 := by gcongr
        _ = 144 / ((s : ℝ) * M) := by
            rw [div_pow, mul_pow, Real.sq_sqrt hM_pos.le]
            field_simp [show (s : ℝ) ≠ 0 by positivity, hM_pos.ne']; ring
        _ ≤ 1 := by
            have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
            rw [div_le_one (by positivity)]; nlinarith only [hs1, hM_ge_big]
    have h1 : 1 - (2 * π * a * t) ^ 2 / 6 ≤ sinc (2 * π * a * t) := sinc_ge_one_sub_sq
    have hnn : 0 ≤ 1 - (2 * π * a * t) ^ 2 / 6 := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
      nlinarith only [harg_s, hs1, sq_nonneg (2 * π * a * t)]
    have hbern : 1 - (2 * s : ℕ) * ((2 * π * a * t) ^ 2 / 6) ≤
        (1 - (2 * π * a * t) ^ 2 / 6) ^ (2 * s) := by
      have hstep := one_add_mul_le_pow (a := -((2 * π * a * t) ^ 2 / 6)) (by linarith only [hnn]) (2 * s)
      rwa [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hstep
    dsimp only [g]
    calc (1 / 2 : ℝ) ≤ 1 - (2 * s : ℕ) * ((2 * π * a * t) ^ 2 / 6) := by push_cast; linarith only [harg_s]
      _ ≤ (1 - (2 * π * a * t) ^ 2 / 6) ^ (2 * s) := hbern
      _ ≤ sinc (2 * π * a * t) ^ (2 * s) := pow_le_pow_left₀ hnn h1 (2 * s)
  have hlow : ∀ t ∈ Set.Icc (-τ) τ,
      Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t - 200000 / Real.sqrt M ≤ (ψ t).re * g t := by
    intro t ht
    have hdiff : |(ψ t).re - Real.exp (-2 * π ^ 2 * σ2 * t ^ 2)| ≤ 200000 / Real.sqrt M := by
      have := hψ_gauss t (abs_le.mpr ht)
      have hre := Complex.abs_re_le_norm (ψ t - (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at hre
      exact hre.trans this
    have hg1 : g t ≤ 1 := by
      dsimp only [g]; rw [show sinc (2 * π * a * t) ^ (2 * s) = |sinc (2 * π * a * t)| ^ (2 * s) by
        rw [pow_mul, pow_mul, sq_abs]]
      exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
    by_cases hpos : 0 ≤ Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) - (ψ t).re
    · linarith only [mul_le_mul (show Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) - (ψ t).re ≤ 200000 / Real.sqrt M by
        linarith only [(abs_le.mp hdiff).1]) hg1 (hg_nn t) (by positivity)]
    · have hnp : (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) - (ψ t).re) * g t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hpos]) (hg_nn t)
      have hnn_e : 0 ≤ 200000 / Real.sqrt M := by positivity
      linarith only [hnp, hnn_e]
  have hcore_sub : Set.Icc (-(1 / (2 * π * σ))) (1 / (2 * π * σ)) ⊆ Set.Icc (-τ) τ := fun t ht => by
    have hsub_τ : 1 / (2 * π * σ) ≤ τ := by
      rw [hτ_def]; rw [div_le_div_iff₀ (by positivity) hσ_pos]
      nlinarith only [Real.pi_gt_three, hσ_pos]
    exact ⟨by linarith only [ht.1, hsub_τ], by linarith only [ht.2, hsub_τ]⟩
  have hg_core : 1 / (16 * σ) ≤ ∫ t in Set.Icc (-τ) τ, Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t := by
    have hint_eg : MeasureTheory.IntegrableOn (fun t => Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t) (Set.Icc (-τ) τ) :=
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * π ^ 2 * σ2 * t ^ 2)).mul
        ((continuous_sinc.comp (continuous_const.mul continuous_id)).pow (2 * s))).integrableOn_Icc
    have h1 : ∫ t in Set.Icc (-(1 / (2 * π * σ))) (1 / (2 * π * σ)), Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t ≤
        ∫ t in Set.Icc (-τ) τ, Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t :=
      MeasureTheory.setIntegral_mono_set hint_eg
        (Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hg_nn t))
        (Filter.Eventually.of_forall hcore_sub)
    have h2 : ∫ _t in Set.Icc (-(1 / (2 * π * σ))) (1 / (2 * π * σ)), (1 / 4 : ℝ) ≤
        ∫ t in Set.Icc (-(1 / (2 * π * σ))) (1 / (2 * π * σ)), Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t := by
      refine MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hint_eg.mono_set hcore_sub) measurableSet_Icc fun t ht => ?_
      have hgt := hsinc_lo t (hcore_sub ht)
      have hsqt : t ^ 2 ≤ (1 / (2 * π * σ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) := by
        have : -(1 / 2 : ℝ) ≤ -2 * π ^ 2 * σ2 * t ^ 2 := by
          have heq : 2 * π ^ 2 * σ2 * (1 / (2 * π * σ)) ^ 2 = 1 / 2 := by
            rw [← hσ_sq]; field_simp [Real.pi_ne_zero, hσ_pos.ne']
          nlinarith only [hsqt, heq, mul_nonneg (sq_nonneg π) hσ2_pos.le]
        linarith only [this, Real.add_one_le_exp (-2 * π ^ 2 * σ2 * t ^ 2)]
      nlinarith only [hgt, hexp]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [show 0 < 1 / (2 * π * σ) by positivity])] at h2
    have hval : 1 / (16 * σ) ≤ (1 / (2 * π * σ) - -(1 / (2 * π * σ))) * (1 / 4) := by
      have hpi : π < 4 := Real.pi_lt_four
      rw [show (1 / (2 * π * σ) - -(1 / (2 * π * σ))) * (1 / 4) = 1 / (4 * π * σ) by field_simp; ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hpi, hσ_pos])
    linarith only [h1, h2, hval]
  have hint_eg : MeasureTheory.IntegrableOn (fun t => Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t) (Set.Icc (-τ) τ) :=
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * π ^ 2 * σ2 * t ^ 2)).mul
      ((continuous_sinc.comp (continuous_const.mul continuous_id)).pow (2 * s))).integrableOn_Icc
  have hint_c : MeasureTheory.IntegrableOn (fun _t : ℝ => 200000 / Real.sqrt M) (Set.Icc (-τ) τ) :=
    MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint_low : MeasureTheory.IntegrableOn
      (fun t => Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t - 200000 / Real.sqrt M) (Set.Icc (-τ) τ) :=
    hint_eg.sub hint_c
  have hstep := MeasureTheory.setIntegral_mono_on hint_low hψg_int.integrableOn measurableSet_Icc hlow
  rw [MeasureTheory.integral_sub hint_eg hint_c,
    MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hτ_pos])] at hstep
  have herr : (τ - -τ) * (200000 / Real.sqrt M) ≤ 1 / (100 * σ) := by
    rw [hτ_def, show (2 / σ - -(2 / σ)) * (200000 / Real.sqrt M) = (800000 / Real.sqrt M) / σ by ring,
      show 1 / (100 * σ) = (1 / 100 : ℝ) / σ by ring]
    exact div_le_div_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; linarith only [hsqM]) hσ_pos.le
  linarith only [hstep, hg_core, herr]

private lemma region2_upper_bound {s : ℕ} {a M p c σ σ2 τ : ℝ} {X : Multiset ℕ}
    (hM_pos : 0 < M)
    (hX_rng : ∀ n ∈ X, M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M)
    (hσ_pos : 0 < σ)
    (hσ_sq : σ ^ 2 = σ2)
    (hσ2_def : σ2 = p * (1 - p) * (X.toList.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum)
    (hτ_def : τ = 2 / σ)
    (hψ_norm_le : ∀ t : ℝ,
      ‖Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
          ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)‖ ≤
        Real.exp (-8 * p * (1 - p) * (X.toList.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum))
    (hψg_int : MeasureTheory.Integrable (fun t : ℝ =>
      (Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
      sinc (2 * π * a * t) ^ (2 * s))) :
    ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4},
      |(Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
        sinc (2 * π * a * t) ^ (2 * s)| ≤ 1 / (100 * σ) := by
  let l : List ℕ := X.toList
  have hl_coe : (l : Multiset ℕ) = X := Multiset.coe_toList X
  let V : ℝ := (l.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum
  let g : ℝ → ℝ := fun t => sinc (2 * π * a * t) ^ (2 * s)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  let ψ : ℝ → ℂ := fun t =>
    Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
      ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)
  have hτ_pos : 0 < τ := by rw [hτ_def]; positivity
  have hpt : ∀ t ∈ {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, |(ψ t).re * g t| ≤ Real.exp (-16 * σ * |t|) := by
    intro t ⟨ht1, ht2⟩
    have hdist_eq : (l.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum = t ^ 2 * V := by
      have haux : ∀ l' : List ℕ, (∀ n ∈ l', M ≤ (n : ℝ)) →
          (l'.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum =
            t ^ 2 * (l'.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons n l'' ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          have hn1 := hl' n (by simp)
          have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM_pos hn1
          have habs_le : |t * (n : ℝ)⁻¹| ≤ 1 / 4 := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
            have h1 := mul_le_mul ht2 (inv_anti₀ hM_pos hn1) (by positivity) (by positivity)
            have h2 : M / 4 * M⁻¹ = 1 / 4 := by field_simp
            linarith only [h1, h2]
          have hround0 : round (t * (n : ℝ)⁻¹) = 0 := by
            rw [round_eq_zero_iff]
            have h := abs_le.mp habs_le; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
          have hd : distInt (t * (n : ℝ)⁻¹) ^ 2 = t ^ 2 * (n : ℝ)⁻¹ ^ 2 := by
            rw [distInt, hround0, Int.cast_zero, sub_zero, sq_abs, mul_pow]
          rw [hd, ih (fun x hx => hl' x (by simp [hx]))]
      exact haux l (fun n hn => (hX_rng n (by rwa [← hl_coe, Multiset.mem_coe])).1)
    have hg1 : g t ≤ 1 := by
      dsimp only [g]; rw [show sinc (2 * π * a * t) ^ (2 * s) = |sinc (2 * π * a * t)| ^ (2 * s) by
        rw [pow_mul, pow_mul, sq_abs]]
      exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
    have hψ_bd : ‖ψ t‖ ≤ Real.exp (-16 * σ * |t|) := by
      refine (hψ_norm_le t).trans (Real.exp_le_exp.mpr ?_)
      rw [hdist_eq]
      have hσt : 2 ≤ σ * |t| := by rw [hτ_def] at ht1; rw [div_lt_iff₀ hσ_pos] at ht1; linarith
      have heq_s : -8 * p * (1 - p) * (t ^ 2 * V) = -8 * (σ * |t|) ^ 2 := by
        rw [hσ2_def] at hσ_sq; rw [mul_pow, hσ_sq, sq_abs]; ring
      rw [heq_s]; nlinarith only [hσt]
    rw [abs_mul, abs_of_nonneg (hg_nn t)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg1).trans ((Complex.abs_re_le_norm _).trans hψ_bd)
  have hexp_int : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-16 * σ * t)) (Set.Ioi τ) :=
    integrableOn_exp_mul_Ioi (a := -16 * σ) (by linarith only [hσ_pos]) τ
  have hexp_val : ∫ t in Set.Ioi τ, Real.exp (-16 * σ * t) = Real.exp (-32) / (16 * σ) := by
    rw [integral_exp_mul_Ioi (a := -16 * σ) (by linarith only [hσ_pos]) τ]
    have harg : -16 * σ * τ = -32 := by rw [hτ_def]; field_simp [hσ_pos.ne']; ring
    rw [harg]; ring
  have hset_sub : {t : ℝ | τ < |t| ∧ |t| ≤ M / 4} ⊆ Set.Ioi τ ∪ Set.Iio (-τ) := fun t ht => by
    rcases lt_abs.mp ht.1 with h | h
    · exact Or.inl h
    · exact Or.inr (by change t < -τ; linarith only [h])
  have hdisj : Disjoint (Set.Ioi τ) (Set.Iio (-τ)) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp at h1 h2; linarith only [h1, h2, hτ_pos]
  have hexp_abs_int : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-16 * σ * |t|)) (Set.Ioi τ ∪ Set.Iio (-τ)) := by
    refine MeasureTheory.IntegrableOn.union ?_ ?_
    · exact MeasureTheory.IntegrableOn.congr_fun hexp_int
        (fun t ht => by simp [abs_of_pos (hτ_pos.trans ht)]) measurableSet_Ioi
    · have hneg : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-16 * σ * |t|)) (Set.Iio (-τ)) := by
        have hind := ((MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hexp_int).comp_neg
        refine (MeasureTheory.integrable_indicator_iff measurableSet_Iio).mp (hind.congr (Filter.Eventually.of_forall fun t => ?_))
        simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]
        by_cases ht : t < -τ
        · rw [if_pos (by linarith), if_pos ht, abs_of_neg (by linarith)]
        · rw [if_neg (by linarith), if_neg ht]
      exact hneg
  have hIio_eq : ∫ t in Set.Iio (-τ), Real.exp (-16 * σ * |t|) = ∫ t in Set.Ioi τ, Real.exp (-16 * σ * t) := by
    have hcomp := MeasureTheory.integral_neg_eq_self
      (μ := MeasureTheory.volume) (fun t => (Set.Ioi τ).indicator (fun t => Real.exp (-16 * σ * t)) t)
    have h1 : (fun t : ℝ => (Set.Ioi τ).indicator (fun t => Real.exp (-16 * σ * t)) (-t)) =
        (Set.Iio (-τ)).indicator (fun t => Real.exp (-16 * σ * |t|)) := by
      ext t; simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]
      by_cases ht : t < -τ
      · rw [if_pos (by linarith), if_pos ht, abs_of_neg (by linarith)]
      · rw [if_neg (by linarith), if_neg ht]
    rw [h1, MeasureTheory.integral_indicator measurableSet_Iio,
      MeasureTheory.integral_indicator measurableSet_Ioi] at hcomp
    exact hcomp
  have hstep1 : ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, |(ψ t).re * g t| ≤
      ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, Real.exp (-16 * σ * |t|) :=
    MeasureTheory.setIntegral_mono_on hψg_int.norm.integrableOn (hexp_abs_int.mono_set hset_sub)
      (isOpen_lt continuous_const continuous_abs |>.measurableSet.inter
        (isClosed_le continuous_abs continuous_const |>.measurableSet)) hpt
  have hstep2 : ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, Real.exp (-16 * σ * |t|) ≤
      ∫ t in Set.Ioi τ ∪ Set.Iio (-τ), Real.exp (-16 * σ * |t|) :=
    MeasureTheory.setIntegral_mono_set hexp_abs_int
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hset_sub)
  rw [MeasureTheory.setIntegral_union hdisj measurableSet_Iio
      (hexp_abs_int.mono_set Set.subset_union_left)
      (hexp_abs_int.mono_set Set.subset_union_right),
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => by rw [abs_of_pos (hτ_pos.trans ht)]),
    hIio_eq, hexp_val] at hstep2
  have hexp32 : Real.exp (-32) ≤ 1 / 100 := by
    have h1 : (100 : ℝ) ≤ Real.exp 32 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 32) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      norm_num at this; linarith only [this]
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
  calc ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, |(ψ t).re * g t|
      ≤ 2 * (Real.exp (-32) / (16 * σ)) := by linarith only [hstep1, hstep2]
    _ = Real.exp (-32) / (8 * σ) := by ring
    _ ≤ (1 / 100) / (8 * σ) := div_le_div_of_nonneg_right hexp32 (by positivity)
    _ ≤ 1 / (100 * σ) := by
        rw [show (1 / 100 : ℝ) / (8 * σ) = 1 / (800 * σ) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hσ_pos])

private lemma region3_upper_bound {N s : ℕ} {a M p c σ T : ℝ} {X : Multiset ℕ}
    (hM_ge_big : (10 : ℝ) ^ 20 ≤ M)
    (hN_ge_M : M ≤ (N : ℝ))
    (hX_mass : 2 ≤ mass X)
    (hc_lo : (1 / 2 : ℝ) ≤ c)
    (hp_pos : 0 < p)
    (hp_le_half : p ≤ 1 / 2)
    (hp_def : p = c / mass X)
    (hT_pos : 0 < T)
    (hT_le_sq : 2 * T ≤ ((N : ℝ) + 1) ^ 2)
    (_hσ_pos : 0 < σ)
    (hinv_σ : 1 ≤ 1 / σ)
    (hminor : ∀ t : ℝ, M / 4 < |t| → |t| ≤ T →
      4 * mass X * Real.log ((N : ℝ) + 1) ≤ (X.toList.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum)
    (hψ_norm_le : ∀ t : ℝ,
      ‖Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
          ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)‖ ≤
        Real.exp (-8 * p * (1 - p) * (X.toList.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum))
    (hψg_int : MeasureTheory.Integrable (fun t : ℝ =>
      (Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
      sinc (2 * π * a * t) ^ (2 * s))) :
    ∫ t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T},
      |(Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
        sinc (2 * π * a * t) ^ (2 * s)| ≤ 1 / (100 * σ) := by
  let logN : ℝ := Real.log ((N : ℝ) + 1)
  let l : List ℕ := X.toList
  let g : ℝ → ℝ := fun t => sinc (2 * π * a * t) ^ (2 * s)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  let ψ : ℝ → ℂ := fun t =>
    Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
      ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)
  have hpt : ∀ t ∈ {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, |(ψ t).re * g t| ≤ ((N : ℝ) + 1) ^ (-8 : ℝ) := by
    intro t ⟨ht1, ht2⟩
    have hm := hminor t ht1 ht2
    have hp1p : (4 * mass X)⁻¹ ≤ p * (1 - p) := by
      have : p / 2 ≤ p * (1 - p) := by nlinarith only [hp_pos, hp_le_half]
      have h2 : p / 2 = c / (2 * mass X) := by rw [hp_def]; ring
      rw [h2] at this
      calc (4 * mass X)⁻¹ = (1 / 2 : ℝ) / (2 * mass X) := by field_simp; ring
        _ ≤ c / (2 * mass X) := div_le_div_of_nonneg_right hc_lo (by positivity)
        _ ≤ p * (1 - p) := this
    have hψ_bd : ‖ψ t‖ ≤ ((N : ℝ) + 1) ^ (-8 : ℝ) := by
      refine (hψ_norm_le t).trans ?_
      rw [show ((N : ℝ) + 1) ^ (-8 : ℝ) = Real.exp (-8 * logN) by
        rw [Real.rpow_def_of_pos (by positivity)]; dsimp only [logN]; ring_nf]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 8 * (4 * mass X)⁻¹ * (4 * mass X * logN) ≤
          8 * p * (1 - p) * (l.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum :=
        mul_le_mul (by linarith only [hp1p]) hm
          (mul_nonneg (by linarith only [hX_mass]) (Real.log_nonneg (by linarith only [hM_ge_big, hN_ge_M])))
          (by nlinarith only [hp_pos, hp_le_half])
      have h2 : 8 * (4 * mass X)⁻¹ * (4 * mass X * logN) = 8 * logN := by
        field_simp [show mass X ≠ 0 by linarith only [hX_mass]]
      linarith only [h1, h2]
    have hg1 : g t ≤ 1 := by
      dsimp only [g]; rw [show sinc (2 * π * a * t) ^ (2 * s) = |sinc (2 * π * a * t)| ^ (2 * s) by
        rw [pow_mul, pow_mul, sq_abs]]
      exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
    rw [abs_mul, abs_of_nonneg (hg_nn t)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg1).trans ((Complex.abs_re_le_norm _).trans hψ_bd)
  have hsub : {t : ℝ | M / 4 < |t| ∧ |t| ≤ T} ⊆ Set.Icc (-T) T := fun t ht => abs_le.mp ht.2
  have hmeas_bd : ∫ t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, |(ψ t).re * g t| ≤
      2 * T * ((N : ℝ) + 1) ^ (-8 : ℝ) := by
    have hconst_int : MeasureTheory.IntegrableOn (fun _t : ℝ => ((N : ℝ) + 1) ^ (-8 : ℝ)) (Set.Icc (-T) T) :=
      MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have h1 : ∫ t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, |(ψ t).re * g t| ≤
        ∫ _t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, ((N : ℝ) + 1) ^ (-8 : ℝ) :=
      MeasureTheory.setIntegral_mono_on hψg_int.norm.integrableOn (hconst_int.mono_set hsub)
        ((isOpen_lt continuous_const continuous_abs).measurableSet.inter
          (isClosed_le continuous_abs continuous_const).measurableSet) hpt
    have h2 : ∫ _t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, ((N : ℝ) + 1) ^ (-8 : ℝ) ≤
        ∫ _t in Set.Icc (-T) T, ((N : ℝ) + 1) ^ (-8 : ℝ) :=
      MeasureTheory.setIntegral_mono_set hconst_int
        (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hsub)
    have h2val : ∫ _t in Set.Icc (-T) T, ((N : ℝ) + 1) ^ (-8 : ℝ) =
        2 * T * ((N : ℝ) + 1) ^ (-8 : ℝ) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hT_pos])]
      ring
    linarith only [h1, h2, h2val]
  have htiny : 2 * T * ((N : ℝ) + 1) ^ (-8 : ℝ) ≤ 1 / 100 := by
    have h1 : 2 * T * ((N : ℝ) + 1) ^ (-8 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 1) ^ (-8 : ℝ) :=
      mul_le_mul_of_nonneg_right hT_le_sq (by positivity)
    have h2 : ((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 1) ^ (-8 : ℝ) = (((N : ℝ) + 1) ^ 6)⁻¹ := by
      rw [← Real.rpow_natCast ((N : ℝ) + 1) 2, ← Real.rpow_add (by positivity),
        Nat.cast_ofNat, show (2 : ℝ) + -8 = -((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [h2] at h1
    have hN100 : (100 : ℝ) ≤ ((N : ℝ) + 1) ^ 6 := by
      have h100 : (100 : ℝ) ≤ (N : ℝ) + 1 := by linarith only [hN_ge_M, hM_ge_big]
      exact h100.trans (le_self_pow₀ (by linarith only [h100]) (by norm_num))
    rw [one_div]
    exact h1.trans (inv_anti₀ (by norm_num) hN100)
  calc ∫ t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, |(ψ t).re * g t|
      ≤ 1 / 100 := hmeas_bd.trans htiny
    _ ≤ (1 / 100) * (1 / σ) := by nlinarith only [hinv_σ]
    _ = 1 / (100 * σ) := by ring

private lemma region4_upper_bound {N s : ℕ} {a p c σ T : ℝ} {X : Multiset ℕ}
    (hs_ge4 : 4 ≤ s)
    (hs_def : s = ⌈Real.log ((N : ℝ) + 1)⌉₊ + 4)
    (hlogN_pos : 0 < Real.log ((N : ℝ) + 1))
    (ha_pos : 0 < a)
    (ha_def : a = ((N : ℝ) + 1)⁻¹ / (4 * (s : ℝ)))
    (hT_def : T = 4 / (2 * π * a))
    (_hσ_pos : 0 < σ)
    (hinv_σ : 1 ≤ 1 / σ)
    (hψ_norm_le1 : ∀ t : ℝ,
      ‖Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
          ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)‖ ≤ 1)
    (hg_int : MeasureTheory.Integrable (fun t : ℝ => sinc (2 * π * a * t) ^ (2 * s)))
    (hψg_int : MeasureTheory.Integrable (fun t : ℝ =>
      (Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
      sinc (2 * π * a * t) ^ (2 * s))) :
    ∫ t in {t : ℝ | T < |t|},
      |(Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
        sinc (2 * π * a * t) ^ (2 * s)| ≤ 1 / (100 * σ) := by
  let g : ℝ → ℝ := fun t => sinc (2 * π * a * t) ^ (2 * s)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  let ψ : ℝ → ℂ := fun t =>
    Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
      ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)
  have h1 : ∫ t in {t : ℝ | T < |t|}, |(ψ t).re * g t| ≤ ∫ t in {t : ℝ | T < |t|}, g t := by
    refine MeasureTheory.setIntegral_mono_on hψg_int.norm.integrableOn hg_int.integrableOn
      (isOpen_lt continuous_const continuous_abs).measurableSet fun t _ => ?_
    rw [abs_mul, abs_of_nonneg (hg_nn t)]
    exact mul_le_of_le_one_left (hg_nn t) ((Complex.abs_re_le_norm _).trans (hψ_norm_le1 t))
  have h2 : ∫ t in {t : ℝ | T < |t|}, g t ≤ (1 / (π * a)) * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
    rw [hT_def]; exact sinc_pow_tail_le ha_pos (by omega : 1 ≤ s)
  have hbd : (1 / (π * a)) * ((4 : ℝ) ^ (2 * s - 1))⁻¹ ≤ 1 / 100 := by
    have ha_eq : 1 / (π * a) = 4 * (s : ℝ) * ((N : ℝ) + 1) / π := by
      rw [ha_def]; field_simp [Real.pi_ne_zero]
    rw [ha_eq]
    have h1 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * s - 8) := by
      rw [← Real.exp_log (show 0 < (N : ℝ) + 1 by positivity), ← Real.rpow_natCast (2 : ℝ),
        Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.mpr ?_
      have hs_e : Real.log ((N : ℝ) + 1) ≤ (s : ℝ) - 4 := by
        have hcl := Nat.le_ceil (Real.log ((N : ℝ) + 1))
        rw [hs_def]; push_cast; linarith only [hcl]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      push_cast [Nat.cast_sub (by omega : 8 ≤ 2 * s)]
      nlinarith only [hs_e, hlog2, hlogN_pos]
    have h2 : (4 : ℝ) ^ (2 * s - 1) = (2 : ℝ) ^ (2 * s - 8) * (2 : ℝ) ^ (2 * s - 8) * 16384 := by
      rw [show 2 * s - 1 = (2 * s - 8) + 7 by omega,
        pow_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; norm_num
    have h3 : (s : ℝ) * 400 ≤ (2 : ℝ) ^ (2 * s - 8) * 16384 := by
      have hlt : (s : ℝ) - 4 ≤ (2 : ℝ) ^ (2 * s - 8) := by
        exact_mod_cast ((Nat.lt_two_pow_self (n := s - 4)).le.trans
          (Nat.pow_le_pow_right (by norm_num) (by omega : s - 4 ≤ 2 * s - 8)))
      have hpos2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s - 8) := one_le_pow₀ (by norm_num)
      nlinarith only [hlt, hpos2]
    have hprod : 400 * (s : ℝ) * ((N : ℝ) + 1) ≤ π * (4 : ℝ) ^ (2 * s - 1) := by
      have hpi : (3 : ℝ) < π := Real.pi_gt_three
      rw [h2]
      have hm := mul_le_mul h1 h3 (by positivity) (by positivity)
      have hW : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * s - 8) * (2 : ℝ) ^ (2 * s - 8) * 16384 := by positivity
      have hprod_le : 400 * (s : ℝ) * ((N : ℝ) + 1) ≤
          (2 : ℝ) ^ (2 * s - 8) * (2 : ℝ) ^ (2 * s - 8) * 16384 := by
        linarith only [hm]
      nlinarith only [hprod_le, hpi, hW]
    rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hprod]
  calc ∫ t in {t : ℝ | T < |t|}, |(ψ t).re * g t|
      ≤ 1 / 100 := (h1.trans h2).trans hbd
    _ ≤ (1 / 100) * (1 / σ) := by nlinarith only [hinv_σ]
    _ = 1 / (100 * σ) := by ring

private lemma fourier_integral_pos {f : ℝ → ℝ} {τ M4 T σ : ℝ}
    (hτ_le_M4 : τ ≤ M4)
    (hM4_le_T : M4 ≤ T)
    (hσ_pos : 0 < σ)
    (hf_int : MeasureTheory.Integrable f)
    (hR1 : 1 / (16 * σ) - 1 / (100 * σ) ≤ ∫ t in Set.Icc (-τ) τ, f t)
    (hR2 : ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M4}, |f t| ≤ 1 / (100 * σ))
    (hR3 : ∫ t in {t : ℝ | M4 < |t| ∧ |t| ≤ T}, |f t| ≤ 1 / (100 * σ))
    (hR4 : ∫ t in {t : ℝ | T < |t|}, |f t| ≤ 1 / (100 * σ)) :
    0 < ∫ t : ℝ, f t := by
  let A1 : Set ℝ := Set.Icc (-τ) τ
  let A2 : Set ℝ := {t : ℝ | τ < |t| ∧ |t| ≤ M4}
  let A3 : Set ℝ := {t : ℝ | M4 < |t| ∧ |t| ≤ T}
  let A4 : Set ℝ := {t : ℝ | T < |t|}
  have hm2 : MeasurableSet A2 := (isOpen_lt continuous_const continuous_abs).measurableSet.inter
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hm3 : MeasurableSet A3 := (isOpen_lt continuous_const continuous_abs).measurableSet.inter
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hm4 : MeasurableSet A4 := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hcov : Set.univ = ((A1 ∪ A2) ∪ A3) ∪ A4 := by
    ext t; simp only [Set.mem_univ, Set.mem_union, A1, A2, A3, A4, Set.mem_Icc, Set.mem_ofPred_eq, true_iff]
    by_cases h1 : |t| ≤ τ
    · exact Or.inl (Or.inl (Or.inl (abs_le.mp h1)))
    · by_cases h2 : |t| ≤ M4
      · exact Or.inl (Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩))
      · by_cases h3 : |t| ≤ T
        · exact Or.inl (Or.inr ⟨lt_of_not_ge h2, h3⟩)
        · exact Or.inr (lt_of_not_ge h3)
  have hd12 : Disjoint A1 A2 := Set.disjoint_left.mpr fun t h1 h2 => by
    linarith only [abs_le.mpr h1, h2.1]
  have hd123 : Disjoint (A1 ∪ A2) A3 := Set.disjoint_left.mpr fun t h1 h3 => by
    rcases h1 with h | h
    · linarith only [abs_le.mpr h, hτ_le_M4, h3.1]
    · linarith only [h.2, h3.1]
  have hd1234 : Disjoint ((A1 ∪ A2) ∪ A3) A4 := Set.disjoint_left.mpr fun t h1 h4 => by
    change T < |t| at h4
    rcases h1 with (h | h) | h
    · linarith only [abs_le.mpr (show -τ ≤ t ∧ t ≤ τ from h), hτ_le_M4, hM4_le_T, h4]
    · linarith only [(show τ < |t| ∧ |t| ≤ M4 from h).2, hM4_le_T, h4]
    · linarith only [(show M4 < |t| ∧ |t| ≤ T from h).2, h4]
  have htotal : ∫ t : ℝ, f t =
      (((∫ t in A1, f t) + (∫ t in A2, f t)) + (∫ t in A3, f t)) + (∫ t in A4, f t) := by
    rw [← MeasureTheory.setIntegral_univ, hcov,
      MeasureTheory.setIntegral_union hd1234 hm4 hf_int.integrableOn hf_int.integrableOn,
      MeasureTheory.setIntegral_union hd123 hm3 hf_int.integrableOn hf_int.integrableOn,
      MeasureTheory.setIntegral_union hd12 hm2 hf_int.integrableOn hf_int.integrableOn]
  have h1 : 1 / (16 * σ) - 1 / (100 * σ) ≤ ∫ t in A1, f t := hR1
  have hneg2 : -(1 / (100 * σ)) ≤ ∫ t in A2, f t :=
    (abs_le.mp ((MeasureTheory.abs_integral_le_integral_abs).trans hR2)).1
  have hneg3 : -(1 / (100 * σ)) ≤ ∫ t in A3, f t :=
    (abs_le.mp ((MeasureTheory.abs_integral_le_integral_abs).trans hR3)).1
  have hneg4 : -(1 / (100 * σ)) ≤ ∫ t in A4, f t :=
    (abs_le.mp ((MeasureTheory.abs_integral_le_integral_abs).trans hR4)).1
  have hnet : 0 < 1 / (16 * σ) - 4 / (100 * σ) := by
    have hpos : 0 < 1 / σ := by positivity
    have heq : 1 / (16 * σ) - 4 / (100 * σ) = (1 / 16 - 4 / 100) * (1 / σ) := by ring
    rw [heq]; positivity
  have hsum4 : 1 / (16 * σ) - 4 / (100 * σ) =
      (1 / (16 * σ) - 1 / (100 * σ)) - 1 / (100 * σ) - 1 / (100 * σ) - 1 / (100 * σ) := by ring
  linarith only [htotal, h1, hneg2, hneg3, hneg4, hnet, hsum4]

section

open Finset Real

private def topP (a : ℕ) := a.primeFactors.sup id

private lemma top_mem {a : ℕ} (ha : 2 ≤ a) : topP a ∈ a.primeFactors := by
  have h : a.primeFactors.Nonempty :=
    ⟨a.minFac, Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩⟩
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup a.primeFactors h id
  unfold topP
  rw [he]
  exact hp

private lemma top_bounds {a : ℕ} (ha : 2 ≤ a) :
    2 ≤ a.minFac ∧ a.minFac ≤ topP a ∧ 1/2 ≤ log (topP a) := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (top_mem ha)
  exact ⟨(Nat.minFac_prime (by omega : a ≠ 1)).two_le,
    Nat.minFac_le_of_dvd hp.two_le hd,
    le_trans (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
      (log_le_log (by norm_num) (by exact_mod_cast hp.two_le))⟩

private lemma pf_log {q : ℕ} (hq : 0 < q) {s : Finset ℕ} (hs : s ⊆ q.primeFactors) :
    ∑ p ∈ s, log p ≤ log q := by
  have pos : ∀ p ∈ q.primeFactors, (0 : ℝ) < p :=
    fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  calc
    _ ≤ ∑ p ∈ q.primeFactors, log p :=
      sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p
    _ = log (∏ p ∈ q.primeFactors, (p : ℝ)) :=
      (log_prod fun p hp => (pos p hp).ne').symm
    _ ≤ log q := log_le_log (prod_pos pos)
      (by rw [← Nat.cast_prod]
          exact Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)))

-- Count the multiples of each prime up to the largest prime in the set.
private lemma prime_log_sum (s : Finset ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ log p ≤ x) :
    ∑ p ∈ s, log p * (p : ℝ)⁻¹ ≤ 2 * x := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simpa using (show 0 ≤ 2 * x by positivity)
  let m := s.max' h
  have hm := hs m (max'_mem s h)
  have hm0 := hm.1.pos
  let F := fun p j : ℕ => if p ∣ j then log p else 0
  have col : ∀ p ∈ s, (m : ℝ) * (log p * (p : ℝ)⁻¹) ≤
      2 * ∑ j ∈ Icc 1 m, F p j := by
    intro p hp
    have hp0 := (hs p hp).1.pos
    have hpM : p ≤ m := le_max' s p hp
    let k := m / p
    have hk : 1 ≤ k := Nat.div_pos hpM hp0
    have hmk : m ≤ 2 * k * p := by
      have h1 := Nat.mod_add_div m p
      have h2 := Nat.mod_lt m hp0
      have h3 : p ≤ p * k := Nat.le_mul_of_pos_right p hk
      dsimp [k] at h3 ⊢
      nlinarith
    have hsub : (Icc 1 k).image (p * ·) ⊆ Icc 1 m := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨Nat.mul_pos hp0 hi1, (Nat.mul_le_mul_left p hi2).trans
        (Nat.mul_div_le m p)⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (f := F p) hsub (fun j _ _ => by unfold F; split <;> positivity)) (by norm_num : (0:ℝ) ≤ 2))
    rw [sum_image (fun i _ j _ he => Nat.eq_of_mul_eq_mul_left hp0 he)]
    simp only [F, dvd_mul_right, if_true, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    have hm' : (m:ℝ) ≤ 2 * (k:ℝ) * p := by exact_mod_cast hmk
    calc
      _ ≤ 2 * (k:ℝ) * p * (log p * (p:ℝ)⁻¹) := by gcongr
      _ = _ := by field_simp
  have row : ∀ j ∈ Icc 1 m, ∑ p ∈ s, F p j ≤ x := by
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    unfold F
    rw [← sum_filter]
    refine (pf_log (q := j) hj1 ?_).trans ((log_le_log (by positivity)
      (Nat.cast_le.mpr hj2)).trans hm.2)
    intro p hp
    obtain ⟨hps,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hps).1,hd,by omega⟩
  have H := sum_le_sum col
  rw [← mul_sum, ← mul_sum, sum_comm (s := s)] at H
  have J := sum_le_sum row
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at J
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  linarith only [H,J]

private noncomputable def smoothSet (N : ℕ) (s : Finset ℕ) :=
  (Icc 1 N).filter fun a => a.primeFactors ⊆ s

-- Finite Euler product bound. Removing one copy of p maps its multiples
-- injectively back into the same smooth set.
private lemma smooth_sum (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ a ∈ smoothSet N s, (a:ℝ)⁻¹ ≤ exp (2 * ∑ p ∈ s, (p:ℝ)⁻¹) := by
  induction s using Finset.induction_on with
  | empty =>
    have sub : smoothSet N ∅ ⊆ {1} := by
      intro a ha
      obtain ⟨ha,hf⟩ := mem_filter.mp ha
      have := (mem_Icc.mp ha).1
      rw [mem_singleton]
      by_contra hh
      exact notMem_empty _ (hf (top_mem (by omega : 2 ≤ a)))
    simpa using (sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => (a:ℝ)⁻¹)
      sub (fun _ _ _ => by positivity))
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self _ _)
    have hp0 := hpr.pos
    let T := smoothSet N (insert p s)
    let f := fun a : ℕ => (a:ℝ)⁻¹
    let A := ∑ a ∈ T, f a
    let E := exp (2 * ∑ q ∈ s, (q:ℝ)⁻¹)
    have hno : ∑ a ∈ T.filter (fun a => ¬ p ∣ a), f a ≤ E := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold f; positivity))
        (ih fun q hq => hs q (mem_insert_of_mem hq))
      intro a ha
      obtain ⟨ht,hnd⟩ := mem_filter.mp ha
      obtain ⟨ha,hf⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨ha,fun q hq => ?_⟩
      rcases mem_insert.mp (hf hq) with rfl | h
      · exact (hnd (Nat.mem_primeFactors.mp hq).2.1).elim
      · exact h
    have hyes : ∑ a ∈ T.filter (p ∣ ·), f a ≤ (p:ℝ)⁻¹ * A := by
      have sub : T.filter (p ∣ ·) ⊆ T.image (p * ·) := by
        intro a ha
        obtain ⟨ht,k,rfl⟩ := mem_filter.mp ha
        obtain ⟨ha,hf⟩ := mem_filter.mp ht
        obtain ⟨h1,h2⟩ := mem_Icc.mp ha
        have hk : 0 < k := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h1)
        refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr
          ⟨hk,(Nat.le_mul_of_pos_left k hp0).trans h2⟩,fun q hq => hf ?_⟩,rfl⟩
        obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
        exact Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_of_dvd_right hd _,by omega⟩
      refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold f; positivity)).trans_eq ?_
      rw [sum_image (fun i _ j _ he => Nat.eq_of_mul_eq_mul_left hp0 he)]
      unfold A
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by simp only [f,Nat.cast_mul,mul_inv_rev,mul_comm]
    have hA : A ≤ (p:ℝ)⁻¹ * A + E := by
      have h := add_le_add hyes hno
      rwa [sum_filter_add_sum_filter_not] at h
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hi : (p:ℝ)⁻¹ ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
    have hn : 0 ≤ A := by unfold A; exact sum_nonneg fun _ _ => by unfold f; positivity
    have he : 0 < E := exp_pos _
    have hlin : A ≤ (1 + 2 * (p:ℝ)⁻¹) * E := by
      have hle : A ≤ 2 * E := by nlinarith only [hA, hi, hn]
      nlinarith only [hA, mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p))]
    rw [sum_insert hp, mul_add, exp_add]
    have h_exp : 1 + 2 * (p:ℝ)⁻¹ ≤ exp (2 * (p:ℝ)⁻¹) := by
      linarith [add_one_le_exp (2 * (p:ℝ)⁻¹)]
    exact hlin.trans (mul_le_mul_of_nonneg_right h_exp he.le)

private lemma band_smooth (s : Finset ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hs : ∀ a ∈ s, 2 ≤ a ∧ log (topP a) ≤ 2*x ∧ y ≤ log a.minFac) :
    ∑ a ∈ s, (a:ℝ)⁻¹ ≤ exp (if y = 0 then 40 + x/2 else 8*x/y) := by
  let P := s.biUnion Nat.primeFactors
  have hP : ∀ p ∈ P, Nat.Prime p ∧ log p ≤ 2*x ∧ y ≤ log p := by
    intro p hp
    obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hp
    obtain ⟨h2,ht,hl⟩ := hs a ha
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hpa
    have ht' : p ≤ topP a := Finset.le_sup (f := id) hpa
    have hm := (top_bounds h2).1
    have hp0 := hpr.pos
    exact ⟨hpr,(log_le_log (by positivity) (Nat.cast_le.mpr ht')).trans ht,
      hl.trans (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hpr.two_le hd)))⟩
  have sub : s ⊆ smoothSet (s.sup id) P := by
    intro a ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hs a ha).1,
      Finset.le_sup (f := id) ha⟩,fun p hp => mem_biUnion.mpr ⟨a,ha,hp⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    ((smooth_sum _ P (fun p hp => (hP p hp).1)).trans (exp_le_exp.mpr ?_))
  have H := prime_log_sum P (2*x) (by positivity) fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩
  split
  · have h : ∑ p ∈ P, (p:ℝ)⁻¹ ≤
        ∑ p ∈ P, ((if (p:ℝ) ≤ exp 16 then (p:ℝ)⁻¹ else 0) +
          1/16 * (log p * (p:ℝ)⁻¹)) := by
      apply sum_le_sum
      intro p hp
      split
      · exact le_add_of_nonneg_right (by positivity)
      · rename_i h
        have h0 := (hP p hp).1.pos
        have hl : 16 ≤ log p := by
          rw [← Real.exp_le_exp, exp_log (by positivity)]
          exact le_of_not_ge h
        nlinarith only [mul_le_mul_of_nonneg_right hl (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p))]
    rw [sum_add_distrib, ← sum_filter, ← mul_sum] at h
    have hsmall : ∑ p ∈ P.filter (fun p : ℕ => (p:ℝ) ≤ exp 16), (p:ℝ)⁻¹ ≤ 1 + log (exp 16) := by
      have H' := harmonic_floor_le_one_add_log (exp 16) (one_le_exp_iff.mpr (by norm_num))
      rw [harmonic_sum] at H'
      refine le_trans (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) ?_ ?_) H'
      · intro p hp
        obtain ⟨hp,hpe⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(hP p hp).1.pos,Nat.le_floor hpe⟩
      · intro p _ _; exact inv_nonneg.mpr (Nat.cast_nonneg p)
    rw [log_exp] at hsmall
    have hH16 : (1 / 16 : ℝ) * (∑ p ∈ P, log p * (p:ℝ)⁻¹) ≤ x / 4 := by
      have := mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 1 / 16)
      linarith only [this]
    have h2 : (∑ p ∈ P.filter (fun p : ℕ => (p:ℝ) ≤ exp 16), (p:ℝ)⁻¹) +
        (1 / 16 : ℝ) * (∑ p ∈ P, log p * (p:ℝ)⁻¹) ≤ 17 + x / 4 := by
      have := add_le_add hsmall hH16
      linarith only [this]
    have hmain : ∑ p ∈ P, (p:ℝ)⁻¹ ≤ 17 + x / 4 := h.trans h2
    calc (2 : ℝ) * ∑ p ∈ P, (p:ℝ)⁻¹ ≤ 2 * (17 + x / 4) := by linarith only [hmain]
      _ = 34 + x / 2 := by ring
      _ ≤ 40 + x / 2 := by linarith
  · rename_i hne
    have h : y * ∑ p ∈ P, (p:ℝ)⁻¹ ≤ ∑ p ∈ P, log p * (p:ℝ)⁻¹ := by
      rw [mul_sum]
      exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hP p hp).2.2 (by positivity)
    rw [le_div_iff₀ (lt_of_le_of_ne hy (Ne.symm hne))]
    linarith only [H,h]

private noncomputable def fee (a : ℕ) : ℝ :=
  (a.minFac:ℝ) / log (topP a) * (2 / ((a:ℝ) * topP a))

private lemma band_fee (s : Finset ℕ) {x : ℝ} (hx : 0 < x)
    (hs : ∀ a ∈ s, 2 ≤ a ∧ x ≤ log (topP a) ∧ log (topP a) ≤ 2*x) :
    ∑ a ∈ s, fee a ≤ 4 * exp 40 / x := by
  let Q := fun a : ℕ => x/2 ≤ log a.minFac
  have aux (t : Finset ℕ) (ht : t ⊆ s) (r : ℝ) (hr : 0 ≤ r)
      (hm : ∀ a ∈ t, (a.minFac:ℝ) ≤ r * topP a)
      (hts : r * (∑ a ∈ t, (a:ℝ)⁻¹) ≤ exp 40) :
      ∑ a ∈ t, fee a ≤ 2 * exp 40 / x := by
    calc
      _ ≤ ∑ a ∈ t, 2 / x * (r * (a:ℝ)⁻¹) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨ha2,hl,_⟩ := hs a (ht ha)
        obtain ⟨h1,h2,_⟩ := top_bounds ha2
        have hp : 0 < topP a := by omega
        unfold fee
        calc
          _ ≤ r * topP a / x * (2 / ((a:ℝ) * topP a)) := by
            have := hm a ha
            gcongr
          _ = _ := by field_simp
      _ = 2 / x * (r * ∑ a ∈ t, (a:ℝ)⁻¹) := by rw [← mul_sum,← mul_sum]
      _ ≤ 2 / x * exp 40 := by gcongr
      _ = _ := by ring
  have H₁ : ∑ a ∈ s.filter Q, fee a ≤ 2 * exp 40 / x := by
    apply aux _ (filter_subset _ _) 1 zero_le_one
    · intro a ha
      rw [one_mul]
      exact Nat.cast_le.mpr (top_bounds (hs a (mem_filter.mp ha).1).1).2.1
    · rw [one_mul]
      have H := band_smooth (s.filter Q) hx (by positivity : 0 ≤ x/2) fun a ha =>
        ⟨(hs a (mem_filter.mp ha).1).1,(hs a (mem_filter.mp ha).1).2.2,(mem_filter.mp ha).2⟩
      rw [if_neg (by positivity : x/2 ≠ 0)] at H
      exact H.trans (exp_le_exp.mpr (by rw [div_le_iff₀ (by positivity)]; linarith))
  have H₂ : ∑ a ∈ s.filter (fun a => ¬ Q a), fee a ≤ 2 * exp 40 / x := by
    apply aux _ (filter_subset _ _) (exp (-(x/2))) (exp_pos _).le
    · intro a ha
      obtain ⟨ha,hq⟩ := mem_filter.mp ha
      obtain ⟨h1,h2,_⟩ := top_bounds (hs a ha).1
      have hp : 0 < topP a := by omega
      have hlog : log a.minFac ≤ -(x/2) + log (topP a) := by
        unfold Q at hq
        linarith [(hs a ha).2.1]
      have H := exp_le_exp.mpr hlog
      rwa [exp_add, exp_log (by positivity), exp_log (by positivity)] at H
    · have H := band_smooth (s.filter (fun a => ¬ Q a)) hx le_rfl fun a ha =>
        ⟨(hs a (mem_filter.mp ha).1).1,(hs a (mem_filter.mp ha).1).2.2,
          log_natCast_nonneg _⟩
      rw [if_pos rfl] at H
      refine (mul_le_mul_of_nonneg_left H (exp_pos _).le).trans_eq ?_
      rw [← exp_add]; congr 1; ring
  rw [← sum_filter_add_sum_filter_not s Q]
  calc ∑ a ∈ s.filter Q, fee a + ∑ a ∈ s.filter (fun a => ¬ Q a), fee a
      ≤ (2 * exp 40 / x) + (2 * exp 40 / x) := add_le_add H₁ H₂
    _ = 4 * exp 40 / x := by ring

private lemma total_fee (s : Finset ℕ) (hs : ∀ a ∈ s, 2 ≤ a) :
    ∑ a ∈ s, fee a ≤ 16 * exp 40 := by
  have aux (j : ℕ) (t : Finset ℕ)
      (ht : ∀ a ∈ t, 2 ≤ a ∧ log (topP a) ≤ (2:ℝ)^j) :
      ∑ a ∈ t, fee a ≤ 16 * exp 40 - 8 * exp 40 / (2:ℝ)^j := by
    induction j generalizing t with
    | zero =>
      have H := band_fee t (by norm_num : (0:ℝ) < 1/2) fun a ha =>
        ⟨(ht a ha).1,(top_bounds (ht a ha).1).2.2,by convert (ht a ha).2 using 1; norm_num⟩
      norm_num at H ⊢; linarith
    | succ j ih =>
      let Q := fun a => log (topP a) ≤ (2:ℝ)^j
      have A := ih (t.filter Q) fun a ha =>
        ⟨(ht a (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
      have B := band_fee (t.filter (fun a => ¬ Q a)) (by positivity : (0:ℝ) < 2^j)
        fun a ha => ⟨(ht a (mem_filter.mp ha).1).1, le_of_not_ge (mem_filter.mp ha).2,
          by rw [← pow_succ']; exact (ht a (mem_filter.mp ha).1).2⟩
      rw [← sum_filter_add_sum_filter_not t Q,pow_succ]
      refine (add_le_add A B).trans_eq ?_
      ring
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((s.sup id : ℕ) : ℝ) (by norm_num : (1:ℝ) < 2)
  refine (aux j s (fun a ha => ⟨hs a ha,?_⟩)).trans (sub_le_self _ (by positivity))
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (top_mem (hs a ha))
  have hp0 := hp.pos
  have h : (topP a:ℝ) ≤ ↑(s.sup id) := Nat.cast_le.mpr
    ((Nat.le_of_dvd (by have := hs a ha; omega) hd).trans (Finset.le_sup (f := id) ha))
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < topP a by positivity)]

private lemma window_logs (s : Finset ℕ) (p k : ℕ → ℕ) {a R : ℕ} {t L : ℝ}
    (ha : 0 < a) (hL : 0 < L)
    (hs : ∀ n ∈ s, n = a * p n ∧ Nat.Prime (p n) ∧ p n ∣ k n ∧
      0 < k n ∧ log (k n) ≤ 2*L ∧ |(a:ℝ) * k n - t| ≤ R) :
    ∑ n ∈ s, log (p n) ≤ (1 + 2 * (R:ℝ) / a) * (2 * L) := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · rw [sum_empty]; positivity
  let K := s.image k
  have hK : K.Nonempty := h.image _
  have hpoint (b : ℕ) (hb : b ∈ K) :
      0 < b ∧ log b ≤ 2*L ∧ |(a:ℝ) * b - t| ≤ R := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
    exact (hs n hn).2.2.2
  have hcard : (K.card:ℝ) ≤ 1 + 2 * (R:ℝ) / a := by
    let i := K.min' hK
    let j := K.max' hK
    have hi : i ∈ K := min'_mem _ _
    have hj : j ∈ K := max'_mem _ _
    have hsub : K ⊆ Icc i j := fun b hb =>
      mem_Icc.mpr ⟨min'_le _ _ hb,le_max' _ _ hb⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hij : i ≤ j := le_max' _ _ hi
    have hh : (K.card:ℝ) + i ≤ (j:ℝ) + 1 := by exact_mod_cast (by omega : K.card + i ≤ j + 1)
    have hdiff : (j:ℝ) - i ≤ 2 * (R:ℝ) / a := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [(abs_le.mp (hpoint i hi).2.2).1,(abs_le.mp (hpoint j hj).2.2).2]
    linarith
  rw [← sum_fiberwise_of_maps_to (s := s) (t := K) (g := k) (fun n hn => mem_image_of_mem k hn)]
  calc
    _ ≤ ∑ _b ∈ K, 2*L := by
      apply sum_le_sum
      intro b hb
      have inj : Set.InjOn p ↑(s.filter fun n => k n = b) := by
        intro n hn m hm he
        rw [(hs n (mem_filter.mp hn).1).1,(hs m (mem_filter.mp hm).1).1,he]
      rw [← sum_image (f := fun z : ℕ => log z) inj]
      refine (pf_log (hpoint b hb).1 ?_).trans (hpoint b hb).2.1
      intro q hq
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
      obtain ⟨hn,hk⟩ := mem_filter.mp hn
      exact Nat.mem_primeFactors.mpr ⟨(hs n hn).2.1,hk ▸ (hs n hn).2.2.1,(hpoint b hb).1.ne'⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

private noncomputable def tailFee (M : ℝ) (a : ℕ) :=
  (a.minFac:ℝ) / log (topP a) * min (2 / ((a:ℝ) * topP a)) M⁻¹

private noncomputable def reserve (N : ℕ) (M : ℝ) :=
  ∑ a ∈ Icc 2 N, tailFee M a

private lemma reserve_nn (N : ℕ) (M : ℝ) (h : 0 < M) : 0 ≤ reserve N M :=
  sum_nonneg fun _ _ => by unfold tailFee; positivity

private lemma reserve_start (N : ℕ) : reserve N 1 ≤ 16 * exp 40 := by
  refine le_trans (sum_le_sum ?_) (total_fee (Icc 2 N) fun a ha => (mem_Icc.mp ha).1)
  intro a ha
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

private lemma tail_step {M : ℝ} (hM : 0 < M) (a : ℕ) :
    0 ≤ tailFee M a - tailFee (2*M) a := by
  unfold tailFee
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (inv_anti₀ hM (by linarith))) (by positivity))

private lemma reserve_step (N : ℕ) {M : ℝ} (hM : 0 < M) :
    0 ≤ reserve N M - reserve N (2*M) := by
  unfold reserve
  rw [← sum_sub_distrib]
  exact sum_nonneg fun a _ => tail_step hM a

-- Bound each cofactor fiber. The contribution from its first multiple
-- is paid for by the decrease of tailFee.
private lemma fiber_mass (s : Finset ℕ) (p k c : ℕ → ℕ) {a R : ℕ} {t L M u : ℝ}
    (ha : 2 ≤ a) (hL : 0 < L) (hu : 1 ≤ u) (hM : M = u^3)
    (hs : ∀ n ∈ s, n = a * p n ∧ Nat.Prime (p n) ∧ p n ∣ k n ∧
      0 < k n ∧ log (k n) ≤ 2*L ∧ |(a:ℝ) * k n - t| ≤ R)
    (hr : ∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) < 2*M ∧ topP a ≤ p n ∧ c n ≤ a.minFac ∧
      (c n:ℝ) ≤ 2*u) :
    ∑ n ∈ s, (c n:ℝ) * (n:ℝ)⁻¹ ≤
      4*L * (tailFee M a - tailFee (2*M) a) +
      (160 * L * R * u / (M * (1 + log (2*M)))) * (a:ℝ)⁻¹ := by
  have hu0 : 0 < u := by linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ hu
  have hl := log_nonneg (show 1 ≤ 2*M by linarith)
  have ha0 : 0 < a := by omega
  obtain ⟨hmin,hmp,hlog⟩ := top_bounds ha
  have hp : 0 < topP a := by omega
  have hlog0 : 0 < log (topP a) := by linarith
  let d := min (a.minFac:ℝ) (2*u)
  have hd : 0 < d := by unfold d; positivity
  have hRatio : d / log (topP a) ≤ 40 * u / (1 + log (2*M)) := by
    have hd2 : d ≤ 2*u := min_le_right _ _
    have hdp : d ≤ topP a := (min_le_left _ _).trans (Nat.cast_le.mpr hmp)
    have he := log_le_sub_one_of_pos (div_pos hu0 hd)
    rw [log_div hu0.ne' hd.ne', le_sub_iff_add_le, le_div_iff₀ hd] at he
    have hlogd := log_le_log hd hdp
    have hl2 : log (2*M) = log 2 + 3 * log u := by
      rw [hM,log_mul (by norm_num) (by positivity),log_pow]; norm_num
    rw [div_le_div_iff₀ hlog0 (by positivity), hl2]
    linarith only [he, mul_le_mul_of_nonneg_right hlogd hd.le,
      mul_le_mul_of_nonneg_right hd2 hlog0.le,
      mul_le_mul_of_nonneg_left hlog hu0.le,
      mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9]) hd.le,
      hd2,hd]
  rcases s.eq_empty_or_nonempty with rfl | ⟨b,hb⟩
  · rw [sum_empty]
    exact add_nonneg (mul_nonneg (by positivity) (tail_step hM0 a)) (by positivity)
  have hap : (a:ℝ) * topP a ≤ 2*M := by
    obtain ⟨_,hn,hp',_⟩ := hr b hb
    refine le_trans ?_ hn.le
    exact_mod_cast (Nat.mul_le_mul_left a hp').trans_eq (hs b hb).1.symm
  have htail : tailFee M a - tailFee (2*M) a =
      (a.minFac:ℝ) / log (topP a) / (2*M) := by
    have h1 : M⁻¹ ≤ 2 / ((a:ℝ)*topP a) := by
      rw [← one_div, div_le_div_iff₀ hM0 (by positivity),one_mul]
      exact hap
    have h2 := (inv_anti₀ hM0 (show M ≤ 2*M by linarith)).trans h1
    unfold tailFee
    rw [min_eq_right h1,min_eq_right h2]
    ring
  have B := window_logs s p k ha0 hL hs
  calc
    _ ≤ ∑ n ∈ s, d / log (topP a) / M * log (p n) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnM,_,hp',hc,hc'⟩ := hr n hn
      have hnd : (c n:ℝ) ≤ d := le_min (Nat.cast_le.mpr hc) hc'
      have hpl := log_le_log (by positivity : (0:ℝ) < topP a) (Nat.cast_le.mpr hp')
      calc
        _ ≤ d * M⁻¹ := mul_le_mul hnd (inv_anti₀ hM0 hnM) (by positivity) hd.le
        _ = d / log (topP a) / M * log (topP a) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hpl (by positivity)
    _ ≤ d / log (topP a) / M * ((1 + 2 * (R:ℝ) / a) * (2*L)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left B (by positivity)
    _ = 4*L * (d / log (topP a) / (2*M)) +
        (4 * L * R / M * (d / log (topP a))) * (a:ℝ)⁻¹ := by ring
    _ ≤ 4*L * ((a.minFac:ℝ) / log (topP a) / (2*M)) +
        (4 * L * R / M * (40*u / (1 + log (2*M)))) * (a:ℝ)⁻¹ := by
      have hd' : d ≤ a.minFac := min_le_left _ _
      exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hd' hlog0.le) (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio (by positivity)) (by positivity))
    _ = _ := by
      rw [htail]
      have hlogpos : 0 < 1 + log (2*M) := by linarith
      field_simp [hL.ne', hM0.ne', ha0.ne', hlogpos.ne']
      ring

private lemma window_mass {N R : ℕ} {B : Multiset ℕ} {M u t L : ℝ}
    (hL : 0 < L) (hu : 1 ≤ u) (hM : M = u^3)
    (hr : ∀ n ∈ B, M ≤ (n:ℝ) ∧ (n:ℝ) < 2*M)
    (hm : ∀ n ∈ B, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N)
    (hc : ∀ n ∈ B, ∀ p : ℕ, Nat.Prime p → p ∣ n → B.count n < p)
    (hu' : ∀ n ∈ B, (B.count n:ℝ) ≤ 2*u)
    (hw : ∀ n ∈ B, ∃ q : ℕ, 0 < q ∧ log q ≤ 2*L ∧ |(q:ℝ) - t| ≤ R ∧ n ∣ q) :
    mass B ≤ 4*L * (reserve N M - reserve N (2*M)) + 160 * L * R * u / M := by
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ hu
  have hM0 : 0 < M := by linarith
  have hl := log_nonneg (show 1 ≤ 2*M by linarith)
  let s := B.toFinset
  let p := topP
  let A : Finset ℕ := (Icc 2 N).filter fun a => (a:ℝ) ≤ 2*M
  have dec : ∀ n ∈ s, ∃ a k : ℕ,
      a ∈ A ∧ (n = a * p n ∧ Nat.Prime (p n) ∧ p n ∣ k ∧
      0 < k ∧ log k ≤ 2*L ∧ |(a:ℝ) * k - t| ≤ R) ∧
      M ≤ (n:ℝ) ∧ (n:ℝ) < 2*M ∧ topP a ≤ p n ∧ B.count n ≤ a.minFac ∧
      (B.count n:ℝ) ≤ 2*u := by
    intro n hn
    have hnB := Multiset.mem_toFinset.mp hn
    obtain ⟨hn2,hnp,hnN⟩ := hm n hnB
    obtain ⟨h1,h2⟩ := hr n hnB
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (top_mem hn2)
    obtain ⟨a,he⟩ := hd
    have he' : n = a * p n := he.trans (mul_comm _ _)
    have ha : 2 ≤ a := by
      by_contra! hh
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · simp at he; omega
      · rw [mul_one] at he; exact hnp (he.symm ▸ hp)
    have han : a ∣ n := ⟨p n,he'⟩
    have hale := Nat.le_of_dvd (by omega : 0 < n) han
    have haA : a ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,hale.trans hnN⟩,
      (Nat.cast_le.mpr hale).trans h2.le⟩
    have htop : topP a ≤ p n := by
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (top_mem ha)
      have hmem : topP a ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,hd.trans han,by omega⟩
      exact Finset.le_sup (f := id) hmem
    have hca := hc n hnB a.minFac (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd a).trans han)
    obtain ⟨q,hq,hlog,ht,b,hb⟩ := hw n hnB
    have hq' : q = a * (p n * b) := by
      calc q = n * b := hb
        _ = (a * p n) * b := congrArg (· * b) he'
        _ = a * (p n * b) := mul_assoc a (p n) b
    have hk : 0 < p n * b := Nat.pos_of_ne_zero (by intro hz; rw [hq',hz,mul_zero] at hq; omega)
    have hle : p n * b ≤ q := by rw [hq']; exact Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨a,p n*b,haA,⟨he',hp,dvd_mul_right _ _,hk,
      (log_le_log (by positivity) (Nat.cast_le.mpr hle)).trans hlog,?_⟩,
      h1,h2,htop,hca.le,hu' n hnB⟩
    rw [hq',Nat.cast_mul] at ht
    exact ht
  choose! a k H using dec
  let z := 160 * L * R * u / (M * (1 + log (2*M)))
  have hz : 0 ≤ z := by unfold z; positivity
  have hb : ∑ b ∈ A, (b:ℝ)⁻¹ ≤ 1 + log (2*M) := by
    have H' := harmonic_floor_le_one_add_log (2*M) (by linarith)
    rw [harmonic_sum] at H'
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))) H'
    intro b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hb).1,Nat.le_floor hb'⟩
  rw [mass_eq_sum_count, ← sum_fiberwise_of_maps_to (g := a) (s := s) (t := A)
    (fun n hn => (H n hn).1)]
  calc
    _ ≤ ∑ b ∈ A, (4*L * (tailFee M b - tailFee (2*M) b) + z * (b:ℝ)⁻¹) := by
      apply sum_le_sum
      intro b hb
      refine fiber_mass _ p k (fun n => B.count n) (t := t) (R := R)
        (mem_Icc.mp (mem_filter.mp hb).1).1 hL hu hM ?_ ?_
      · intro n hn
        obtain ⟨hn,he⟩ := mem_filter.mp hn
        rw [← he]
        exact (H n hn).2.1
      · intro n hn
        obtain ⟨hn,he⟩ := mem_filter.mp hn
        rw [← he]
        exact (H n hn).2.2
    _ ≤ 4*L * (reserve N M - reserve N (2*M)) + z * (1 + log (2*M)) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      unfold reserve
      rw [← sum_sub_distrib]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun b _ _ => tail_step hM0 b))
        (by positivity)) (mul_le_mul_of_nonneg_left hb hz)
    _ = _ := by unfold z; field_simp

end

private lemma minor_arc_sum_ge {N : ℕ} {X : Multiset ℕ} {M T t : ℝ}
    (v : ℝ) (hv : 1 ≤ v) (heq : M = v^6)
    (_hD : (10:ℝ)^30 * budget N ≤ v^2)
    (hmem : ∀ n ∈ X, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N)
    (hcnt : ∀ n ∈ X, ∀ p : ℕ, Nat.Prime p → p ∣ n → X.count n < p)
    (hcap : ∀ n ∈ X, (X.count n:ℝ) ≤ 2*v^2)
    (hlarge : 2 * (4 * budget N * (reserve N M - reserve N (2*M)) +
      1000 * budget N * (Real.sqrt ((10:ℝ)^30 * budget N) / v)) < mass X)
    (hlogN_ge : 148 ≤ Real.log ((N : ℝ) + 1))
    (hM_ge_big : (10 : ℝ) ^ 20 ≤ M)
    (hM_ge_logN : 10000 * Real.log ((N : ℝ) + 1) ≤ M)
    (hT_le_sq : 2 * T ≤ ((N : ℝ) + 1) ^ 2)
    (hM4_le_T : M / 4 ≤ T)
    (hX_rng : ∀ n ∈ X, M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M)
    (_hX_mass : 2 ≤ mass X)
    (ht_lo : M / 4 < |t|) (ht_hi : |t| ≤ T) :
    4 * mass X * Real.log ((N : ℝ) + 1) ≤
      (X.toList.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum := by
  let logN : ℝ := Real.log ((N : ℝ) + 1)
  let l : List ℕ := X.toList
  have hl_coe : (l : Multiset ℕ) = X := Multiset.coe_toList X
  have hlogN_pos : 0 < logN := by linarith only [hlogN_ge]
  have hM_pos : 0 < M := by linarith only [hM_ge_big]
  have hT_pos : 0 < T := by linarith only [hM_pos, hM4_le_T]
  by_contra hlt
  push Not at hlt
  let bad : Multiset ℕ := X.filter fun n => distInt (t * (n : ℝ)⁻¹) ^ 2 < 8 * logN * (n : ℝ)⁻¹
  let good : Multiset ℕ := X.filter fun n => ¬ distInt (t * (n : ℝ)⁻¹) ^ 2 < 8 * logN * (n : ℝ)⁻¹
  have hsum_split : mass bad + mass good = mass X := by
    rw [← mass_add]; unfold bad good; rw [Multiset.filter_add_not]
  have hgood_le : mass good ≤ mass X / 2 := by
    have h1 : ∀ l' : List ℕ,
        8 * logN * mass (Multiset.ofList (l'.filter fun n : ℕ => ¬ distInt (t * (n : ℝ)⁻¹) ^ 2 < 8 * logN * (n : ℝ)⁻¹)) ≤
          (l'.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum := by
      intro l'
      induction l' with
      | nil => simp [mass]
      | cons n l'' ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h : ¬ distInt (t * (n : ℝ)⁻¹) ^ 2 < 8 * logN * (n : ℝ)⁻¹
        · rw [if_pos (decide_eq_true h)]
          have hge : 8 * logN * (n : ℝ)⁻¹ ≤ distInt (t * (n : ℝ)⁻¹) ^ 2 := le_of_not_gt h
          have hmc : mass (Multiset.ofList (n :: l''.filter fun k : ℕ =>
              decide (¬ distInt (t * (k : ℝ)⁻¹) ^ 2 < 8 * logN * (k : ℝ)⁻¹))) =
              (n : ℝ)⁻¹ + mass (Multiset.ofList (l''.filter fun k : ℕ =>
                decide (¬ distInt (t * (k : ℝ)⁻¹) ^ 2 < 8 * logN * (k : ℝ)⁻¹))) := by
            change mass (n ::ₘ Multiset.ofList _) = _; exact mass_cons n _
          rw [hmc]; linarith only [ih, hge]
        · rw [if_neg (by simpa using h)]
          linarith only [ih, sq_nonneg (distInt (t * (n : ℝ)⁻¹))]
    have h2 := h1 l
    have hfilt : Multiset.ofList (l.filter fun n : ℕ => ¬ distInt (t * (n : ℝ)⁻¹) ^ 2 < 8 * logN * (n : ℝ)⁻¹) = good := by
      change Multiset.ofList (l.filter _) = X.filter _
      rw [← Multiset.filter_coe, hl_coe]
    rw [hfilt] at h2
    nlinarith only [h2, hlt, hlogN_pos]
  let t₀ : ℤ := round |t|
  let R : ℕ := ⌊3 * Real.sqrt (2 * M * logN) + 1⌋₊
  have hR_le : (R : ℝ) ≤ 3 * Real.sqrt (2 * M * logN) + 1 := Nat.floor_le (by positivity)
  have hR_lt_M8 : (R : ℝ) + 1 < M / 4 := by
    have hsq : (3 * Real.sqrt (2 * M * logN)) ^ 2 < (M / 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hM_ge_logN, hM_ge_big, hlogN_pos]
    have h1 : 3 * Real.sqrt (2 * M * logN) < M / 8 := by
      nlinarith only [hsq, Real.sqrt_nonneg (2 * M * logN), hM_pos]
    linarith only [hR_le, h1, hM_ge_big]
  have hval_bounds : ∀ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      1 ≤ (t₀ - r).toNat ∧ (t₀ - r).toNat ≤ ⌊2 * T⌋₊ := by
    intro r hr
    have hr_b := Finset.mem_Icc.mp hr
    have hr_r : -(R : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (R : ℝ) :=
      ⟨by exact_mod_cast hr_b.1, by exact_mod_cast hr_b.2⟩
    have ht0_ge : |t| - 1 / 2 ≤ (t₀ : ℝ) := by
      linarith only [(abs_le.mp (abs_sub_round |t|)).2]
    have ht0_le : (t₀ : ℝ) ≤ |t| + 1 / 2 := by
      linarith only [(abs_le.mp (abs_sub_round |t|)).1]
    have hgt0_r : (0 : ℝ) < (t₀ - r : ℝ) := by
      linarith only [ht0_ge, hr_r.2, ht_lo, hR_lt_M8]
    have hgt0_z : (0 : ℤ) < t₀ - r := by exact_mod_cast hgt0_r
    have hval_le : (t₀ - r : ℝ) ≤ 2 * T := by
      linarith only [ht0_le, hr_r.1, ht_hi, hR_lt_M8, hM4_le_T]
    have htoNat : ((t₀ - r).toNat : ℝ) = (t₀ - r : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hgt0_z.le
    exact ⟨by omega, Nat.le_floor (htoNat ▸ hval_le)⟩
  have hbad_dvd : ∀ n ∈ bad, ∃ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      1 ≤ (t₀ - r).toNat ∧ (t₀ - r).toNat ≤ ⌊2 * T⌋₊ ∧ n ∣ (t₀ - r).toNat := by
    intro n hn
    obtain ⟨hnX, hdist_sq⟩ := Multiset.mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := hX_rng n hnX
    have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM_pos hn1
    have hdist_eq : distInt (|t| * (n : ℝ)⁻¹) = distInt (t * (n : ℝ)⁻¹) := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_mul]
        unfold distInt
        rw [abs_sub_round_eq_min, abs_sub_round_eq_min]
        by_cases hz : Int.fract (t * (n : ℝ)⁻¹) = 0
        · rw [Int.fract_neg_eq_zero.mpr hz, hz]
        · rw [Int.fract_neg hz, min_comm]; congr 1; ring
    have hdist_lt : distInt (|t| * (n : ℝ)⁻¹) ≤ 3 * Real.sqrt (logN * (n : ℝ)⁻¹) := by
      rw [hdist_eq]
      have h1 : distInt (t * (n : ℝ)⁻¹) ^ 2 ≤ (3 * Real.sqrt (logN * (n : ℝ)⁻¹)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith only [hdist_sq, mul_nonneg hlogN_pos.le (inv_nonneg.mpr hn_pos.le)]
      nlinarith only [h1, (distInt_bounds (t * (n : ℝ)⁻¹)).1, Real.sqrt_nonneg (logN * (n : ℝ)⁻¹)]
    let k : ℤ := round (|t| * (n : ℝ)⁻¹)
    let r : ℤ := t₀ - k * (n : ℤ)
    have hr_abs : |(r : ℝ)| ≤ (R : ℝ) := by
      have h1 : |(|t| - (k : ℝ) * (n : ℝ))| = (n : ℝ) * distInt (|t| * (n : ℝ)⁻¹) := by
        rw [distInt, ← abs_of_pos hn_pos, ← abs_mul]
        congr 1
        rw [abs_of_pos hn_pos]
        change |t| - (k : ℝ) * (n : ℝ) = (n : ℝ) * (|t| * (n : ℝ)⁻¹ - (k : ℝ))
        field_simp [hn_pos.ne']
      have h2 : |(|t| - (k : ℝ) * (n : ℝ))| ≤ 3 * Real.sqrt (2 * M * logN) := by
        rw [h1]
        calc (n : ℝ) * distInt (|t| * (n : ℝ)⁻¹)
            ≤ (n : ℝ) * (3 * Real.sqrt (logN * (n : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left hdist_lt hn_pos.le
          _ = 3 * (Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (logN * (n : ℝ)⁻¹)) := by
              rw [Real.sqrt_sq hn_pos.le]; ring
          _ = 3 * Real.sqrt ((n : ℝ) ^ 2 * (logN * (n : ℝ)⁻¹)) := by
              rw [← Real.sqrt_mul (by positivity)]
          _ = 3 * Real.sqrt ((n : ℝ) * logN) := by
              congr 2; field_simp [hn_pos.ne']
          _ ≤ 3 * Real.sqrt (2 * M * logN) :=
              mul_le_mul_of_nonneg_left
                (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn2.le hlogN_pos.le)) (by norm_num)
      have h3 : |((t₀ : ℝ) - |t|)| ≤ 1 / 2 := by
        rw [abs_sub_comm]; exact abs_sub_round |t|
      have h4 : |(r : ℝ)| ≤ 3 * Real.sqrt (2 * M * logN) + 1 / 2 := by
        have heq : (r : ℝ) = ((t₀ : ℝ) - |t|) + (|t| - (k : ℝ) * (n : ℝ)) := by
          dsimp only [r]; push_cast; ring
        rw [heq]; exact (abs_add_le _ _).trans (by linarith only [h2, h3])
      have hnat_eq : (r.natAbs : ℝ) = |(r : ℝ)| := by
        have hz : ((r.natAbs : ℕ) : ℤ) = |r| := Int.natCast_natAbs r
        rw [← Int.cast_abs (R := ℝ), ← hz, Int.cast_natCast]
      have hr_nat : r.natAbs ≤ R := Nat.le_floor (by linarith only [hnat_eq, h4])
      rw [← hnat_eq]; exact_mod_cast hr_nat
    have hr_mem : r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
      rw [Finset.mem_Icc]
      have hr := abs_le.mp hr_abs
      exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
    obtain ⟨hb1, hb2⟩ := hval_bounds r hr_mem
    refine ⟨r, hr_mem, hb1, hb2, ?_⟩
    have hdvd_z : (n : ℤ) ∣ (t₀ - r) := ⟨k, by dsimp only [r]; ring⟩
    have hnn : 0 ≤ t₀ - r := by omega
    have : (n : ℤ) ∣ ((t₀ - r).toNat : ℤ) := by rwa [Int.toNat_of_nonneg hnn]
    exact_mod_cast this

  let L := budget N
  let D := (10:ℝ)^30 * L
  have hL1 : 1 ≤ L := budget_ge _
  have hL : 0 < L := by linarith
  have hLD : L ≤ D := by unfold D; linarith
  have hlogL : logN ≤ L := log_add_one_le_budget N
  have hD1 : 1 ≤ D := hL1.trans hLD
  have hv0 : 0 < v := by linarith
  have hsub : bad ≤ X := Multiset.filter_le _ _
  have hw : ∀ n ∈ bad, ∃ q : ℕ, 0 < q ∧ Real.log q ≤ 2*L ∧
      |(q:ℝ) - (t₀:ℝ)| ≤ R ∧ n ∣ q := by
    intro n hn
    obtain ⟨r,hr,h1,h2,hd⟩ := hbad_dvd n hn
    refine ⟨(t₀ - r).toNat,h1,?_,?_,hd⟩
    · have hq : ((t₀ - r).toNat : ℝ) ≤ ((N:ℝ) + 1)^2 :=
        ((Nat.le_floor_iff (show 0 ≤ 2*T by positivity)).mp h2).trans hT_le_sq
      have H := Real.log_le_log (by positivity) hq
      rw [Real.log_pow] at H
      norm_num at H
      unfold logN at hlogL
      linarith only [H,hlogL]
    · have he : ((t₀ - r).toNat : ℝ) = (t₀:ℝ) - r := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ t₀ - r)
      rw [he,sub_right_comm,sub_self,zero_sub,abs_neg,abs_le]
      obtain ⟨hr1,hr2⟩ := Finset.mem_Icc.mp hr
      exact ⟨by exact_mod_cast hr1,by exact_mod_cast hr2⟩
  have H := window_mass (B := bad) (N := N) (M := M) (u := v^2) hL (one_le_pow₀ hv)
    (by rw [heq]; ring) (fun n hn => hX_rng n (Multiset.mem_of_le hsub hn))
    (fun n hn => hmem n (Multiset.mem_of_le hsub hn))
    (fun n hn p hp hd => (Multiset.count_le_of_le n hsub).trans_lt
      (hcnt n (Multiset.mem_of_le hsub hn) p hp hd))
    (fun n hn => (Nat.cast_le.mpr (Multiset.count_le_of_le n hsub)).trans
      (hcap n (Multiset.mem_of_le hsub hn))) hw
  have hr : (R:ℝ) ≤ 6 * v^3 * Real.sqrt D := by
    have hroot : Real.sqrt (2 * M * logN) ≤ 3/2 * v^3 * Real.sqrt D := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity),heq]
      have h := mul_le_mul_of_nonneg_left (hlogL.trans hLD) (pow_nonneg hv0.le 6)
      nlinarith only [h,mul_nonneg (pow_nonneg hv0.le 6) (show 0 ≤ D by linarith)]
    have h1 : 1 ≤ v^3 * Real.sqrt D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hv)
      (by simpa using Real.sqrt_le_sqrt hD1)
    linarith only [h1,hroot,hR_le]
  have herr : 160 * L * R * v^2 / M ≤ 1000 * L * (Real.sqrt D / v) := by
    calc
      _ ≤ 160 * L * (6*v^3*Real.sqrt D) * v^2 / M := by gcongr
      _ = 960 * L * (Real.sqrt D / v) := by rw [heq]; field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  change 2 * (4 * L * (reserve N M - reserve N (2*M)) +
    1000 * L * (Real.sqrt D / v)) < mass X at hlarge
  linarith only [hlarge,hgood_le,hsum_split,H,herr]

private lemma fourier_dyadic_solves {N : ℕ} {X : Multiset ℕ} {M : ℝ}
    (v : ℝ) (hv : 1 ≤ v) (heq : M = v^6)
    (hD : (10:ℝ)^30 * budget N ≤ v^2)
    (hmem : ∀ n ∈ X, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N)
    (hcnt : ∀ n ∈ X, ∀ p : ℕ, Nat.Prime p → p ∣ n → X.count n < p)
    (hcap : ∀ n ∈ X, (X.count n:ℝ) ≤ 2*v^2)
    (hlarge : 2 * (4 * budget N * (reserve N M - reserve N (2*M)) +
      1000 * budget N * (Real.sqrt ((10:ℝ)^30 * budget N) / v)) < mass X)
    (hlogN_ge : 148 ≤ Real.log ((N : ℝ) + 1))
    (hM_ge_big : (10 : ℝ) ^ 20 ≤ M)
    (hM_ge_logN : 10000 * Real.log ((N : ℝ) + 1) ≤ M)
    (hX_rng : ∀ n ∈ X, M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M)
    (hX_leN : ∀ n ∈ X, n ≤ N)
    (hX_mass : 2 ≤ mass X) :
    ∃ S ≤ X, 1 - ((N : ℝ) + 1)⁻¹ < mass S ∧ mass S ≤ 1 := by
  let δ : ℝ := ((N : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  let logN : ℝ := Real.log ((N : ℝ) + 1)
  have hlogN_pos : 0 < logN := by linarith only [hlogN_ge]
  have hM_pos : 0 < M := by linarith
  have hN_ge_M : M ≤ (N : ℝ) := by
    have hm_pos : 0 < mass X := by linarith
    obtain ⟨n, hn⟩ : ∃ n, n ∈ X := by
      by_contra! hall; have : X = 0 := Multiset.eq_zero_of_forall_notMem hall
      simp [this, mass] at hm_pos
    exact (hX_rng n hn).1.trans (by exact_mod_cast hX_leN n hn)
  -- Setup B-spline parameters: s = ⌈logN⌉₊ + 4, a = δ / (4 * s), c = 1 - δ / 2, p = c / mass X.
  let s : ℕ := ⌈logN⌉₊ + 4
  have hs_ge4 : 4 ≤ s := by dsimp only [s]; omega
  have hs_le : (s : ℝ) ≤ logN + 5 := by
    dsimp only [s]; push_cast
    linarith [Nat.ceil_lt_add_one hlogN_pos.le]
  let a : ℝ := δ / (4 * (s : ℝ))
  have ha_pos : 0 < a := by positivity
  let c : ℝ := 1 - δ / 2
  have hc_lo : (1 / 2 : ℝ) ≤ c := by
    dsimp only [c, δ]
    have : ((N : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  let p : ℝ := c / mass X
  have hp_pos : 0 < p := by positivity
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp only [p]; rw [div_le_iff₀ (by linarith)]; linarith
  have hp_le1 : p ≤ 1 := by linarith
  let T : ℝ := 4 / (2 * π * a)
  have hT_pos : 0 < T := by positivity
  have hT_eq : T = 8 * (s : ℝ) * ((N : ℝ) + 1) / π := by
    dsimp only [T, a, δ]
    field_simp [Real.pi_ne_zero]
    ring
  have hT_le_sq : 2 * T ≤ ((N : ℝ) + 1) ^ 2 := by
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have h1 : 2 * T ≤ 6 * (logN + 5) * ((N : ℝ) + 1) := by
      rw [hT_eq]
      have h1 : 16 * (s : ℝ) * ((N : ℝ) + 1) / π ≤ 6 * (s : ℝ) * ((N : ℝ) + 1) := by
        rw [div_le_iff₀ Real.pi_pos]
        nlinarith only [hpi, mul_nonneg (Nat.cast_nonneg s) (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)]
      rw [show 2 * (8 * (s : ℝ) * ((N : ℝ) + 1) / π) = 16 * (s : ℝ) * ((N : ℝ) + 1) / π by ring]
      nlinarith only [h1, mul_nonneg (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity) (sub_nonneg.mpr hs_le)]
    have h2 : 6 * (logN + 5) ≤ (N : ℝ) + 1 := by
      have h3 : Real.exp logN = (N : ℝ) + 1 := Real.exp_log (by positivity)
      rw [← h3]
      have h4 := Real.sum_le_exp_of_nonneg hlogN_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h4
      nlinarith
    nlinarith
  -- Variance σ^2 = p * (1 - p) * ∑_{n ∈ X} n⁻².
  let l : List ℕ := X.toList
  have hl_coe : (l : Multiset ℕ) = X := Multiset.coe_toList X
  have hsum_inv : (l.map fun n : ℕ => (n : ℝ)⁻¹).sum = mass X := by
    change ((l : Multiset ℕ).map fun n : ℕ => (n : ℝ)⁻¹).sum = mass X
    rw [hl_coe]; rfl
  let V : ℝ := (l.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum
  have hV_bounds : mass X / (2 * M) ≤ V ∧ V ≤ mass X / M := by
    have haux : ∀ l' : List ℕ, (∀ n ∈ l', M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M) →
        (l'.map fun n : ℕ => (n : ℝ)⁻¹).sum / (2 * M) ≤ (l'.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum ∧
        (l'.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum ≤ (l'.map fun n : ℕ => (n : ℝ)⁻¹).sum / M := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons n l'' ih =>
        obtain ⟨hn1, hn2⟩ := hl' n (by simp)
        obtain ⟨i1, i2⟩ := ih (fun k hk => hl' k (by simp [hk]))
        simp only [List.map_cons, List.sum_cons, add_div]
        have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM_pos hn1
        have hlo : (n : ℝ)⁻¹ / (2 * M) ≤ (n : ℝ)⁻¹ ^ 2 := by
          rw [sq, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hn_pos hn2.le) (by positivity)
        have hhi : (n : ℝ)⁻¹ ^ 2 ≤ (n : ℝ)⁻¹ / M := by
          rw [sq, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hM_pos hn1) (by positivity)
        constructor <;> linarith
    have := haux l (fun n hn => hX_rng n (by rwa [← hl_coe, Multiset.mem_coe]))
    rwa [hsum_inv] at this
  let σ2 : ℝ := p * (1 - p) * V
  have hσ2_lo : (8 * M)⁻¹ ≤ σ2 := by
    have hp1p : p / 2 ≤ p * (1 - p) := by nlinarith
    have h1 : (p / 2) * (mass X / (2 * M)) ≤ σ2 :=
      mul_le_mul hp1p hV_bounds.1 (by positivity) (by positivity)
    have h2 : (p / 2) * (mass X / (2 * M)) = c / (4 * M) := by
      dsimp only [p]; field_simp [show mass X ≠ 0 by linarith]; ring
    rw [h2] at h1
    calc (8 * M)⁻¹ = (1 / 2 : ℝ) / (4 * M) := by field_simp; ring
      _ ≤ c / (4 * M) := div_le_div_of_nonneg_right hc_lo (by positivity)
      _ ≤ σ2 := h1
  have hσ2_hi : σ2 ≤ M⁻¹ := by
    have h1 : σ2 ≤ p * (mass X / M) :=
      mul_le_mul (by nlinarith : p * (1 - p) ≤ p) hV_bounds.2 (by
        exact (by positivity : (0 : ℝ) ≤ mass X / (2 * M)).trans hV_bounds.1) hp_pos.le
    have h2 : p * (mass X / M) = c / M := by
      dsimp only [p]; field_simp [show mass X ≠ 0 by linarith]
    rw [h2] at h1
    exact h1.trans (by rw [← one_div]; exact div_le_div_of_nonneg_right hc_lt1.le hM_pos.le)
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (by positivity) hσ2_lo
  let σ : ℝ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt hσ2_pos.le
  have hσ_lo : (Real.sqrt (8 * M))⁻¹ ≤ σ := by
    rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hσ2_lo
  have hσ_hi : σ ≤ (Real.sqrt M)⁻¹ := by
    rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hσ2_hi
  have hM4_le_T : M / 4 ≤ T := by
    have hpi : π < 4 := Real.pi_lt_four
    have h1 : (N : ℝ) + 1 ≤ T := by
      rw [hT_eq, le_div_iff₀ Real.pi_pos]
      have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge4
      nlinarith only [hpi, hs4, show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity]
    linarith only [h1, hN_ge_M]
  have hminor : ∀ t : ℝ, M / 4 < |t| → |t| ≤ T →
      4 * mass X * logN ≤ (l.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum := fun t ht1 ht2 =>
    minor_arc_sum_ge v hv heq hD hmem hcnt hcap hlarge hlogN_ge hM_ge_big
      hM_ge_logN hT_le_sq hM4_le_T hX_rng hX_mass ht1 ht2
  -- Now evaluate bernSum p (bump a (2*s - 1) (· - c)) l via Fourier inversion!
  let g : ℝ → ℝ := fun t => sinc (2 * π * a * t) ^ (2 * s)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  have hg_int : MeasureTheory.Integrable g := by
    have := (sinc_pow_integrable ha_pos (by omega : 2 ≤ 2 * s)).re
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [g]; rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have hE_eq : bernSum p (fun u => bump a (2 * s - 1) (u - c)) l =
      ∫ t : ℝ, (Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re * g t := by
    have hfun : (fun u : ℝ => bump a (2 * s - 1) (u - c)) =
        (fun u : ℝ => ∫ t : ℝ, Real.cos (2 * π * t * (u + 0 - c)) * g t) := by
      ext u; rw [add_zero, bump_eq_integral_sinc ha_pos (by omega) (u - c)]
    rw [hfun, bernSum_cos_integral p c g hg_int l 0, zero_sub]
  -- Define ψ(t) = exp(-2π i t c) * ∏_{n ∈ l} (1 - p + p exp(2π i t / n)).
  let ψ : ℝ → ℂ := fun t =>
    Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
      ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)
  have hψ_cont : Continuous ψ := by
    dsimp only [ψ]
    have hP : ∀ l' : List ℕ, Continuous (fun t : ℝ =>
        (l'.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod) := by
      intro l'
      induction l' with
      | nil => simpa using continuous_const
      | cons k l'' ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (by fun_prop : Continuous fun t : ℝ =>
          (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)).mul ih
    exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (↑(2 * π * t * (-c)) * Complex.I)).mul (hP l)
  have hψ_norm_le : ∀ t : ℝ, ‖ψ t‖ ≤ Real.exp (-8 * p * (1 - p) * (l.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum) := by
    intro t
    dsimp only [ψ]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have haux : ∀ l' : List ℕ,
        ‖(l'.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod‖ ≤
          Real.exp (-8 * p * (1 - p) * (l'.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum) := by
      intro l'
      induction l' with
      | nil => simp
      | cons n l'' ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul, mul_add, Real.exp_add]
        refine mul_le_mul ?_ ih (norm_nonneg _) (Real.exp_pos _).le
        have := elem_norm_le (x := t * (n : ℝ)⁻¹) hp_pos.le hp_le1
        rwa [show (2 : ℂ) * ↑π * ↑(t * (n : ℝ)⁻¹) * Complex.I =
            ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I by push_cast; ring] at this
    exact haux l
  have hψ_norm_le1 : ∀ t : ℝ, ‖ψ t‖ ≤ 1 := fun t =>
    (hψ_norm_le t).trans (Real.exp_le_one_iff.mpr (by
      have hnn : 0 ≤ (l.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum :=
        List.sum_nonneg fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity
      have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp_pos.le (sub_nonneg.mpr hp_le1)
      nlinarith only [hp1p, hnn]))
  have hψg_int : MeasureTheory.Integrable (fun t : ℝ => (ψ t).re * g t) := by
    refine hg_int.mono' ((Complex.continuous_re.comp hψ_cont).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hg_nn t)]
    exact mul_le_of_le_one_left (hg_nn t) ((Complex.abs_re_le_norm _).trans (hψ_norm_le1 t))
  -- Split ℝ into 4 regions: |t| ≤ 2/σ, 2/σ < |t| ≤ M/4, M/4 < |t| ≤ T, T < |t|.
  let τ : ℝ := 2 / σ
  have hτ_pos : 0 < τ := by positivity
  have hsqM : (10 : ℝ) ^ 10 ≤ Real.sqrt M := by
    have := Real.sqrt_le_sqrt hM_ge_big
    rw [show (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hτ6 : τ ≤ 6 * Real.sqrt M := by
    dsimp only [τ]; rw [div_le_iff₀ hσ_pos]
    have h8r : Real.sqrt 8 ≤ 3 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
    have h8 : Real.sqrt (8 * M) ≤ 3 * Real.sqrt M := by
      rw [Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right h8r (Real.sqrt_nonneg M)
    have hinv : (3 * Real.sqrt M)⁻¹ ≤ (Real.sqrt (8 * M))⁻¹ := inv_anti₀ (by positivity) h8
    have h2 : 6 * Real.sqrt M * (3 * Real.sqrt M)⁻¹ = 2 := by
      field_simp [show Real.sqrt M ≠ 0 by positivity]; ring
    linarith only [h2, mul_le_mul_of_nonneg_left (hinv.trans hσ_lo) (show 0 ≤ 6 * Real.sqrt M by positivity)]
  have hτ_le_M4 : τ ≤ M / 4 := by
    have hM_eq : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hM_pos.le).symm
    nlinarith only [hτ6, hsqM, hM_eq]
  have hinv_σ : 1 ≤ 1 / σ := by
    rw [le_div_iff₀ hσ_pos]
    have h1 : (Real.sqrt M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hsqM])
    linarith only [hσ_hi, h1]
  -- Region 1: |t| ≤ τ (Gaussian approximation!).
  have hψ_gauss : ∀ t : ℝ, |t| ≤ τ →
      ‖ψ t - (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ)‖ ≤ 200000 / Real.sqrt M := fun t ht =>
    psi_gauss_err hM_ge_big hX_rng hX_mass hc_lt1 rfl hp_pos hp_le1 hτ6 ht
  have hR1 : (1 / (16 * σ)) - (1 / (100 * σ)) ≤ ∫ t in Set.Icc (-τ) τ, (ψ t).re * g t :=
    region1_lower_bound hs_ge4 ha_pos rfl hM_ge_big hN_ge_M hσ_pos hσ_sq rfl hτ6 hψ_gauss hψg_int
  -- Region 2: τ < |t| ≤ M / 4 (exponential Gaussian decay!).
  have hR2 : ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, |(ψ t).re * g t| ≤ 1 / (100 * σ) :=
    region2_upper_bound hM_pos hX_rng hσ_pos hσ_sq rfl rfl hψ_norm_le hψg_int
  -- Region 3: M / 4 < |t| ≤ T (minor arc via hminor!).
  have hR3 : ∫ t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, |(ψ t).re * g t| ≤ 1 / (100 * σ) :=
    region3_upper_bound hM_ge_big hN_ge_M hX_mass hc_lo hp_pos hp_le_half rfl
      hT_pos hT_le_sq hσ_pos hinv_σ hminor hψ_norm_le hψg_int
  -- Region 4: T < |t| (B-spline Fourier tail!).
  have hR4 : ∫ t in {t : ℝ | T < |t|}, |(ψ t).re * g t| ≤ 1 / (100 * σ) :=
    region4_upper_bound hs_ge4 rfl hlogN_pos ha_pos rfl rfl hσ_pos hinv_σ hψ_norm_le1 hg_int hψg_int
  -- Combine all 4 regions: E[bump a (2s-1) (m S - c)] > 0!
  have hE_pos : 0 < bernSum p (fun u => bump a (2 * s - 1) (u - c)) l := by
    rw [hE_eq]
    exact fourier_integral_pos hτ_le_M4 hM4_le_T hσ_pos hψg_int hR1 hR2 hR3 hR4
  obtain ⟨S, hSl, hSpos⟩ := bernSum_exists_pos hp_pos.le hp_le1 l _ hE_pos
  have hSX : S ≤ X := hSl.trans_eq hl_coe
  have hsupp : |mass S - c| ≤ ((2 * s - 1 + 1 : ℕ) : ℝ) * a := by
    by_contra hgt
    push Not at hgt
    exact hSpos.ne' (bump_zero_of_gt (2 * s - 1) hgt)
  have hrad : ((2 * s - 1 + 1 : ℕ) : ℝ) * a = δ / 2 := by
    have : 2 * s - 1 + 1 = 2 * s := by omega
    rw [this]; dsimp only [a]; push_cast
    field_simp [show (s : ℝ) ≠ 0 by positivity]; ring
  rw [hrad, abs_le] at hsupp
  refine ⟨S, hSX, ?_, ?_⟩
  · -- Wait: strictly < if bump a (2s-1) (mass S - c) > 0 since bump is continuous!
    by_contra hle; push Not at hle
    have hlim : mass S - c = -(δ / 2) := by
      dsimp only [c, δ] at hsupp hle ⊢; linarith only [hsupp.1, hle]
    have hcont : Continuous (bump a (2 * s - 1)) := by
      obtain ⟨k, hk⟩ : ∃ k, 2 * s - 1 = k + 1 := ⟨2 * s - 2, by omega⟩
      rw [hk]; exact bump_continuous_of_succ ha_pos k
    have hzero : bump a (2 * s - 1) (-(δ / 2)) = 0 := by
      have htend : Filter.Tendsto (fun n : ℕ => -(δ / 2) - ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (-(δ / 2))) := by
        simpa only [sub_zero, one_div] using
          (tendsto_const_nhds (x := -(δ / 2))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := (hcont.continuousAt (x := -(δ / 2))).tendsto.comp htend
      have hfeq : (bump a (2 * s - 1) ∘ fun n : ℕ => -(δ / 2) - ((n : ℝ) + 1)⁻¹) = fun _ => 0 := by
        ext n; apply bump_zero_of_gt
        have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        rw [hrad, abs_of_neg (by linarith only [hδ_pos, hinv_pos])]
        linarith only [hinv_pos]
      rw [hfeq] at hcomp
      exact tendsto_nhds_unique hcomp tendsto_const_nhds
    rw [hlim, hzero] at hSpos
    linarith only [hSpos]
  · dsimp only [c] at hsupp; linarith only [hsupp.2]

open Finset Real

private noncomputable def cutoff (N : ℕ) := (10:ℝ)^30 * budget N

private noncomputable def credit (N : ℕ) (M v : ℝ) :=
  8 * budget N * reserve N M +
  24000 * budget N * min 1 (Real.sqrt (cutoff N) / v) +
  40 * (2 * cutoff N - min (2 * cutoff N) (v^2))

private lemma credit_nn (N : ℕ) {M v : ℝ} (hM : 0 < M) (hv : 1 ≤ v) :
    0 ≤ credit N M v := by
  have hl : 0 < budget N := zero_lt_one.trans_le (budget_ge _)
  have hr := reserve_nn N M hM
  unfold credit
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr (min_le_left _ _)))

private lemma small_block {X : Multiset ℕ} {M v : ℝ}
    (hM : 0 < M) (hr : ∀ n ∈ X, M ≤ (n:ℝ) ∧ (n:ℝ) < 2*M)
    (hcap : ∀ n ∈ X, (X.count n:ℝ) ≤ 2*v^2) :
    mass X ≤ 4*v^2 := by
  have hsub : X.toFinset ⊆ Icc 1 ⌊2*M⌋₊ := by
    intro n hn
    obtain ⟨h1,h2⟩ := hr n (Multiset.mem_toFinset.mp hn)
    have h : 0 < n := by exact_mod_cast (hM.trans_le h1)
    exact mem_Icc.mpr ⟨h,Nat.le_floor h2.le⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hc' := (Nat.cast_le.mpr hc : (X.toFinset.card:ℝ) ≤ ↑⌊2*M⌋₊).trans
    (Nat.floor_le (by positivity))
  rw [mass_eq_sum_count]
  calc
    _ ≤ ∑ _n ∈ X.toFinset, 2*v^2 * M⁻¹ := by
      apply sum_le_sum
      intro n hn
      have h := Multiset.mem_toFinset.mp hn
      exact mul_le_mul (hcap n h) (inv_anti₀ hM (hr n h).1) (by positivity) (by positivity)
    _ ≤ 2*M * (2*v^2 * M⁻¹) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by field_simp; ring

private lemma big_parameters {M v : ℝ} {N : ℕ} (hv : 1 ≤ v) (he : M = v^6)
    (hD : cutoff N ≤ v^2) (hN : M ≤ N) :
    148 ≤ Real.log ((N:ℝ)+1) ∧ (10:ℝ)^20 ≤ M ∧
    10000 * Real.log ((N:ℝ)+1) ≤ M := by
  have hL := budget_ge N
  unfold cutoff at hD
  have hv2 : (10:ℝ)^30 ≤ v^2 := by linarith
  have h90 : (10:ℝ)^90 ≤ M := by
    rw [he,show (90:ℕ) = 30*3 by norm_num, pow_mul,show (6:ℕ) = 2*3 by norm_num,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hv2 _
  have hN_big : (10:ℝ)^90 ≤ (N:ℝ)+1 := by linarith
  have h2 := Real.log_le_log (by positivity) hN_big
  rw [Real.log_pow] at h2
  have hlog10 : (2:ℝ) ≤ Real.log 10 := by
    have h : Real.exp 2 ≤ 10 := by
      calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
        _ ≤ 10 := by norm_num
    have H := Real.log_le_log (Real.exp_pos 2) h
    rwa [Real.log_exp] at H
  norm_num at h2
  have h6 : v^2 ≤ M := by rw [he]; exact pow_le_pow_right₀ hv (by decide)
  exact ⟨by linarith, by linarith, by linarith [log_add_one_le_budget N]⟩

private lemma block_bound {N : ℕ} {X : Multiset ℕ} {M v w : ℝ}
    (hv : 1 ≤ v) (he : M = v^6) (hw : 11*v ≤ 10*w)
    (hr : ∀ n ∈ X, M ≤ (n:ℝ) ∧ (n:ℝ) < 2*M)
    (hm : ∀ n ∈ X, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N)
    (hs : ∀ n ∈ X, ¬ semi n)
    (hc : ∀ n ∈ X, ∀ p : ℕ, Nat.Prime p → p ∣ n → X.count n < p)
    (hmiss : ¬ ∃ S ≤ X, 1 - ((N:ℝ)+1)⁻¹ < mass S ∧ mass S ≤ 1) :
    mass X ≤ 2 + (credit N M v - credit N (2*M) w) := by
  let L := budget N
  let D := cutoff N
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  have hM : 0 < M := by rw [he]; positivity
  have hL : 0 < L := zero_lt_one.trans_le (budget_ge _)
  have hD0 : 0 < D := by unfold D cutoff; exact mul_pos (by norm_num) hL
  have hvw : v ≤ w := by linarith
  have hcap : ∀ n ∈ X, (X.count n:ℝ) ≤ 2*v^2 := by
    intro n hn
    obtain ⟨h2,hp,_⟩ := hm n hn
    have hm' := minFac_cube_le_of_not_semi h2 hp (hs n hn)
    have hle := (hc n hn n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)).le
    have ha : (X.count n:ℝ)^3 ≤ n := by exact_mod_cast (Nat.pow_le_pow_left hle 3).trans hm'
    by_contra! ht
    have hb := pow_lt_pow_left₀ ht (by positivity) (by decide : (3:ℕ) ≠ 0)
    nlinarith only [ha,hb,(hr n hn).2,he,hM]
  have hres := mul_nonneg hL.le (reserve_step N hM)
  have hsmall : min (2*D) (v^2) ≤ min (2*D) (w^2) :=
    min_le_min le_rfl (pow_le_pow_left₀ hv0.le hvw 2)
  have hhigh : L * min 1 (Real.sqrt D / w) ≤ L * min 1 (Real.sqrt D / v) :=
    mul_le_mul_of_nonneg_left (min_le_min le_rfl
      (div_le_div_of_nonneg_left (by positivity) hv0 hvw)) hL.le
  unfold credit
  by_cases hD : D ≤ v^2
  · have hmass : mass X ≤ 2 + 2 * (4 * L * (reserve N M - reserve N (2*M)) +
        1000 * L * (Real.sqrt D / v)) := by
      by_contra! h
      have hn : 0 ≤ 4 * L * (reserve N M - reserve N (2*M)) +
          1000 * L * (Real.sqrt D / v) :=
        add_nonneg (mul_nonneg (by positivity) (reserve_step N hM)) (by positivity)
      have hx : 2 ≤ mass X := by linarith
      obtain ⟨n,hn'⟩ : ∃ n, n ∈ X := by
        by_contra! hall
        rw [Multiset.eq_zero_of_forall_notMem hall,mass_zero] at hx
        norm_num at hx
      have hN : M ≤ N := (hr n hn').1.trans (Nat.cast_le.mpr (hm n hn').2.2)
      obtain ⟨h1,h2,h3⟩ := big_parameters hv he hD hN
      apply hmiss
      exact fourier_dyadic_solves v hv he hD hm hc hcap (by
        change 2 * (4 * L * (reserve N M - reserve N (2*M)) +
          1000 * L * (Real.sqrt D / v)) < mass X
        linarith only [h]) h1 h2 h3 hr (fun n hn => (hm n hn).2.2) hx
    have hroot : Real.sqrt D ≤ v := by
      simpa only [Real.sqrt_sq hv0.le] using Real.sqrt_le_sqrt hD
    have h1 : min 1 (Real.sqrt D / v) = Real.sqrt D / v :=
      min_eq_right ((div_le_one hv0).mpr hroot)
    have h2 : 11 * (Real.sqrt D / w) ≤ 10 * (Real.sqrt D / v) := by
      rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hw0 hv0]
      linarith only [mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg D)]
    have h3 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (Real.sqrt D / w))
        (by norm_num : (0:ℝ) ≤ 11)).trans h2) hL.le
    have h4 := congrArg (L * ·) h1
    have h5 : 0 ≤ L * (Real.sqrt D / v) := by positivity
    dsimp only [D,L] at hmass h3 h4 h5 hsmall
    linarith only [hmass,h3,h4,h5,hsmall]
  · have hlow : v^2 * (6/5) ≤ min (2*D) (w^2) := by
      refine le_min (by linarith) ?_
      have H := pow_le_pow_left₀ (by positivity) hw 2
      nlinarith only [H,sq_nonneg v]
    have hlow' := min_le_right (2*D) (v^2)
    have hmass := small_block hM hr hcap
    dsimp only [D,L] at hres hhigh hlow hlow'
    linarith only [hmass,hres,hhigh,hlow,hlow',sq_nonneg v]

private lemma finish312 : OMA.R_Erdos312_erdos_312_R3_H2_R1.H2 := by
  let A := (10:ℝ)^34 + 128 * exp 40
  refine ⟨A,by unfold A; linarith [exp_pos 40],?_⟩
  intro N C
  dsimp only
  intro hmem hns hcnt _ hm
  change ∀ n ∈ C, ¬ semi n at hns
  change A * budget N < mass C at hm
  change ∃ S ≤ C, 1 - ((N:ℝ)+1)⁻¹ < mass S ∧ mass S ≤ 1
  by_contra hmiss
  let J := Finset.range (Nat.log 2 N + 1)
  have hL := budget_ge N
  have hL0 : 0 < budget N := by linarith
  have hN : 0 < N := by
    by_contra! h
    have h0 : C = 0 := Multiset.eq_zero_of_forall_notMem fun n hn => by
      obtain ⟨h1,_,h2⟩ := hmem n hn
      omega
    rw [h0,mass_zero] at hm
    exact (not_lt_of_ge (by unfold A; positivity : 0 ≤ A * budget N)) hm
  have hJ : (J.card:ℝ) ≤ 3 * budget N := by
    have hp : (2:ℝ)^Nat.log 2 N ≤ (N:ℝ) + 1 :=
      le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hN.ne' : (2:ℝ)^Nat.log 2 N ≤ N)
        (by linarith)
    have H := (log_le_log (by positivity) hp).trans (log_add_one_le_budget N)
    rw [Real.log_pow] at H
    have H' := mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
      (Nat.cast_nonneg (Nat.log 2 N) : (0:ℝ) ≤ Nat.log 2 N)
    unfold J
    rw [card_range,Nat.cast_add,Nat.cast_one]
    linarith
  have hcover : mass C ≤ ∑ j ∈ J, mass (C.filter fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) := by
    have haux : ∀ X : Multiset ℕ, (∀ n ∈ X, 2 ≤ n ∧ n ≤ N) →
        mass X ≤ ∑ j ∈ J, mass (X.filter fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) := by
      intro X hX
      induction X using Multiset.induction_on with
      | empty => simp [mass]
      | cons n X' ih =>
        obtain ⟨hn2, hnN⟩ := hX n (by simp)
        have hih := ih (fun k hk => hX k (by simp [hk]))
        let j₀ := Nat.log 2 n
        have hj₀_mem : j₀ ∈ J := by
          rw [Finset.mem_range]
          have := Nat.log_mono_right (b := 2) hnN; omega
        have hj₀_lo : 2 ^ j₀ ≤ n := Nat.pow_log_le_self 2 (by omega)
        have hj₀_hi : n < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        rw [mass_cons]
        have hsum_step : ∑ j ∈ J, mass (X'.filter fun k => 2 ^ j ≤ k ∧ k < 2 ^ (j + 1)) + (n : ℝ)⁻¹ ≤
            ∑ j ∈ J, mass ((n ::ₘ X').filter fun k => 2 ^ j ≤ k ∧ k < 2 ^ (j + 1)) := by
          rw [← Finset.add_sum_erase _ _ hj₀_mem, ← Finset.add_sum_erase (s := J) _ hj₀_mem]
          have hhead : mass ((n ::ₘ X').filter fun k => 2 ^ j₀ ≤ k ∧ k < 2 ^ (j₀ + 1)) =
              (n : ℝ)⁻¹ + mass (X'.filter fun k => 2 ^ j₀ ≤ k ∧ k < 2 ^ (j₀ + 1)) := by
            rw [Multiset.filter_cons_of_pos _ ⟨hj₀_lo, hj₀_hi⟩, mass_cons]
          have hrest : ∑ j ∈ J.erase j₀, mass (X'.filter fun k => 2 ^ j ≤ k ∧ k < 2 ^ (j + 1)) ≤
              ∑ j ∈ J.erase j₀, mass ((n ::ₘ X').filter fun k => 2 ^ j ≤ k ∧ k < 2 ^ (j + 1)) :=
            Finset.sum_le_sum fun j _ => mass_mono (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _))
          linarith
        linarith
    exact haux C fun n hn => ⟨(hmem n hn).1,(hmem n hn).2.2⟩

  let v := fun j : ℕ => ((2:ℝ)^j) ^ (((6:ℕ):ℝ)⁻¹)
  have hv (j : ℕ) : 1 ≤ v j := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have he (j : ℕ) : (2:ℝ)^j = (v j)^6 :=
    (Real.rpow_inv_natCast_pow (by positivity) (by decide : (6:ℕ) ≠ 0)).symm
  have hw (j : ℕ) : 11*v j ≤ 10*v (j+1) := by
    by_contra! hh
    have hpos := hv (j+1)
    have H := pow_lt_pow_left₀ hh (by positivity) (by decide : (6:ℕ) ≠ 0)
    rw [mul_pow,mul_pow,← he,← he] at H
    rw [show (2:ℝ)^(j+1) = 2 * 2^j by rw [pow_succ]; ring] at H
    norm_num at H
    nlinarith only [H, show (0:ℝ) < 2^j by positivity]
  let F := fun j : ℕ => credit N (2^j) (v j)
  have hstep (j : ℕ) (_hj : j ∈ J) :
      mass (C.filter fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) ≤ 2 + (F j - F (j+1)) := by
    let X := C.filter fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)
    have hsub : X ≤ C := Multiset.filter_le _ _
    have hr : ∀ n ∈ X, (2:ℝ)^j ≤ n ∧ (n:ℝ) < 2*2^j := by
      intro n hn
      obtain ⟨_,h1,h2⟩ := Multiset.mem_filter.mp hn
      rw [pow_succ'] at h2
      exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
    unfold F
    rw [show (2:ℝ)^(j+1) = 2*2^j by rw [pow_succ']]
    refine block_bound (hv j) (he j) (hw j) hr
      (fun n hn => hmem n (Multiset.mem_of_le hsub hn))
      (fun n hn => hns n (Multiset.mem_of_le hsub hn))
      (fun n hn p hp hd => (Multiset.count_le_of_le n hsub).trans_lt
        (hcnt n (Multiset.mem_of_le hsub hn) p hp hd)) ?_
    rintro ⟨S,hS,h⟩
    exact hmiss ⟨S,hS.trans hsub,h⟩
  have H := hcover.trans (sum_le_sum hstep)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show
      (∑ j ∈ J, (F j - F (j+1))) = F 0 - F (Nat.log 2 N + 1) from
        Finset.sum_range_sub' F _] at H
  have hlast : 0 ≤ F (Nat.log 2 N + 1) := credit_nn N (by positivity) (hv _)
  have hfirst : F 0 ≤ 8 * budget N * (16 * exp 40) +
      24000 * budget N + 80 * cutoff N := by
    unfold F credit
    rw [pow_zero]
    have h1 := mul_le_mul_of_nonneg_left (reserve_start N) (show 0 ≤ 8 * budget N by positivity)
    have h2 := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (Real.sqrt (cutoff N) / v 0))
      (show 0 ≤ 24000 * budget N by positivity)
    have h3 : 0 ≤ min (2 * cutoff N) (v 0 ^ 2) := by unfold cutoff; positivity
    have h4 : 40 * (2 * cutoff N - min (2 * cutoff N) (v 0 ^ 2)) ≤ 80 * cutoff N := by
      nlinarith only [h3]
    have h2' : 24000 * budget N * min 1 (Real.sqrt (cutoff N) / v 0) ≤ 24000 * budget N := by
      simpa using h2
    have hsum := add_le_add (add_le_add h1 h2') h4
    simpa [add_assoc] using hsum
  unfold cutoff at hfirst
  unfold A at hm
  linarith only [H,hJ,hlast,hfirst,hm,hL]

end

end E312Window

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R3_H2_R1.H2 := by
  exact E312Window.finish312
