import OMAStatements.S_mo_391329
import Mathlib

namespace OMA.W245c
open OMA.S_mo_391329

lemma split (g : ℤ → ℂ) (hg : Summable g) :
    ∑' j, g j = ∑' j, g (2 * j) + ∑' j, g (2 * j + 1) := by
  have hc : (Set.range (fun j : ℤ => 2 * j))ᶜ = Set.range (fun j : ℤ => 2 * j + 1) := by
    ext n
    simp only [Set.mem_compl_iff, Set.mem_range, not_exists]
    constructor
    · intro h; refine ⟨n / 2, ?_⟩; have := h (n / 2); omega
    · rintro ⟨k, rfl⟩ j; omega
  rw [← Summable.tsum_add_tsum_compl (s := Set.range (fun j : ℤ => 2 * j))
    (hg.subtype _) (hg.subtype _)]
  rw [hc, tsum_range g (fun a b h => by simp at h; omega),
    tsum_range g (fun a b h => by simp at h; omega)]

lemma phase_add_int (x : ℝ) (k : ℤ) : phase (x + k * (2 * Real.pi)) = phase x := by
  unfold phase
  push_cast
  rw [add_mul,mul_assoc,Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma phase_sub_pi (x : ℝ) : phase (x - Real.pi) = -phase x := by
  simp [phase,sub_mul,Complex.exp_sub,Complex.exp_pi_mul_I,div_neg]

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase; exact Complex.norm_exp_ofReal_mul_I x

lemma summ_term (f : ℤ → ℂ) (hf : Summable (fun j => ‖f j‖)) (θ : ℝ) :
    Summable (fun j => term f j θ) := by
  apply Summable.of_norm
  refine hf.congr (fun j => ?_)
  simp [term, norm_phase]

lemma int_one (m j : ℤ) :
    ∫ θ in (0 : ℝ)..(4 * Real.pi), phase ((m : ℝ) / 2 * θ) * phase (-(j : ℝ) / 2 * θ) =
      if j = m then ((4 * Real.pi : ℝ) : ℂ) else 0 := by
  have hpt : ∀ θ : ℝ, phase ((m : ℝ) / 2 * θ) * phase (-(j : ℝ) / 2 * θ) =
      Complex.exp ((((m - j : ℤ) : ℂ) / 2 * Complex.I) * θ) := by
    intro θ
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hpt]
  split_ifs with h
  · subst h; simp
  · have hne : (((m - j : ℤ) : ℂ) / 2 * Complex.I) ≠ 0 := by
      have : (m : ℂ) - j ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast Ne.symm h
      push_cast
      simp [this, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hne]
    rw [show (((m - j : ℤ) : ℂ) / 2 * Complex.I) * ((4 * Real.pi : ℝ) : ℂ) =
        ((m - j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp

end OMA.W245c

open OMA.W245c OMA.S_mo_391329 in
theorem OMA.solution : type_of% @OMA.S_mo_391329.main := by
  intro f hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    exact split _ (summ_term f hf θ)
  · intro θ
    unfold transform
    congr 1; ext j
    unfold term
    rw [show -(j : ℝ) / 2 * (θ + 4 * Real.pi) = -(j : ℝ) / 2 * θ + ((-j : ℤ) : ℝ) * (2 * Real.pi)
      by push_cast; ring, phase_add_int]
  · intro θ
    unfold evenPart
    congr 1; ext j
    unfold term
    rw [show -(((2 * j : ℤ)) : ℝ) / 2 * (θ + 2 * Real.pi) =
      -((2 * j : ℤ) : ℝ) / 2 * θ + ((-j : ℤ) : ℝ) * (2 * Real.pi)
      by push_cast; ring, phase_add_int]
  · intro θ
    unfold oddPart
    rw [← tsum_neg]
    congr 1; ext j
    unfold term
    rw [show -(((2 * j + 1 : ℤ)) : ℝ) / 2 * (θ + 2 * Real.pi) =
      (-((2 * j + 1 : ℤ) : ℝ) / 2 * θ + ((-j : ℤ) : ℝ) * (2 * Real.pi)) - Real.pi
      by push_cast; ring, phase_sub_pi, phase_add_int]
    ring
  · intro m
    let F : ℤ → C(ℝ, ℂ) := fun j =>
      ⟨fun θ => phase ((m : ℝ) / 2 * θ) * phase (-(j : ℝ) / 2 * θ) * f j, by
        unfold phase; fun_prop⟩
    have hF : ∀ j θ, F j θ = phase ((m : ℝ) / 2 * θ) * phase (-(j : ℝ) / 2 * θ) * f j :=
      fun _ _ => rfl
    have hsum : Summable fun j : ℤ =>
        ‖(F j).restrict (⟨Set.uIcc 0 (4 * Real.pi), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hf
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun x => ?_)
      simp [hF, norm_phase]
    have hint : ∫ θ in (0 : ℝ)..(4 * Real.pi), phase ((m : ℝ) / 2 * θ) * transform f θ =
        ∫ θ in (0 : ℝ)..(4 * Real.pi), ∑' j, F j θ := by
      congr 1; ext θ
      unfold transform term
      rw [← tsum_mul_left]
      congr 1; ext j
      rw [hF]; ring
    rw [hint, ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum]
    have : ∀ j, ∫ θ in (0 : ℝ)..(4 * Real.pi), F j θ =
        if j = m then ((4 * Real.pi : ℝ) : ℂ) * f j else 0 := by
      intro j
      simp_rw [hF]
      rw [intervalIntegral.integral_mul_const, int_one]
      split_ifs <;> simp
    simp_rw [this]
    rw [tsum_ite_eq]
    have : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      have := Real.pi_pos; exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
    field_simp
