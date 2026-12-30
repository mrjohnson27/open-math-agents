import OMAStatements.S_mo_359303
import Mathlib

/-!
Disproof for mo-359303. Take `φ x = max x 0`, `F x = 1 / (1 + x^2)` with derivative `D`.

* Sign `≥` fails for `u = F`, `v = 0`: the pairing is `-∫ D^2 < 0`.
* Sign `≤` fails for `u = F ≥ 0` and `v x = 3 F x - 3 F (x / 9) ≤ 0`: then `φ ∘ u = u`,
  `φ ∘ v = 0`, and the pairing is `∫ (2 D^2 - (1/3) D(x) D(x/9)) ≥ ∫ D^2 > 0`, using
  `(1/3) a b ≤ a^2 / 2 + b^2 / 18` and `∫ D(x/9)^2 = 9 ∫ D^2`.
-/

namespace OMA.P359303

open MeasureTheory OMA.S_mo_359303

noncomputable def F (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

noncomputable def D (x : ℝ) : ℝ := -(2 * x) / (1 + x ^ 2) ^ 2

theorem hasDeriv_F (x : ℝ) : HasDerivAt F (D x) x := by
  have h : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  exact h.inv (by positivity)

theorem cont_F : Continuous F := continuous_iff_continuousAt.mpr fun x => (hasDeriv_F x).continuousAt

theorem cont_D : Continuous D := by unfold D; fun_prop (disch := intro x; positivity)

theorem F_pos (x : ℝ) : 0 < F x := by unfold F; positivity

theorem F_le_one (x : ℝ) : F x ≤ 1 := by
  unfold F
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])

theorem int_F2 : Integrable (fun x => F x ^ 2) := by
  refine integrable_inv_one_add_sq.mono' (cont_F.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h0 := F_pos x
  have h1 := F_le_one x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  show F x ^ 2 ≤ F x
  nlinarith

theorem int_D2 : Integrable (fun x => D x ^ 2) := by
  refine (integrable_inv_one_add_sq.const_mul 4).mono' (cont_D.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  unfold D
  field_simp
  nlinarith [sq_nonneg x,sq_nonneg (x^2),pow_nonneg (sq_nonneg x) 3]

theorem mem_F : MemLp F 2 volume :=
  (memLp_two_iff_integrable_sq cont_F.aestronglyMeasurable).2 int_F2

theorem mem_D : MemLp D 2 volume :=
  (memLp_two_iff_integrable_sq cont_D.aestronglyMeasurable).2 int_D2

theorem cont_Fs : Continuous (fun x : ℝ => F (x / 9)) := cont_F.comp (by fun_prop)

theorem cont_Ds : Continuous (fun x : ℝ => D (x / 9)) := cont_D.comp (by fun_prop)

theorem mem_Fs : MemLp (fun x : ℝ => F (x / 9)) 2 volume :=
  (memLp_two_iff_integrable_sq cont_Fs.aestronglyMeasurable).2
    (int_F2.comp_div (by norm_num : (9 : ℝ) ≠ 0))

theorem mem_Ds : MemLp (fun x : ℝ => D (x / 9)) 2 volume :=
  (memLp_two_iff_integrable_sq cont_Ds.aestronglyMeasurable).2
    (int_D2.comp_div (by norm_num : (9 : ℝ) ≠ 0))

theorem inH1_of {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hf2 : MemLp f 2 volume) (hg2 : MemLp g 2 volume) : InH1 f g :=
  ⟨hf2, hg2, fun a b =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hg.intervalIntegrable _ _)).symm⟩

theorem inH1_zero : InH1 (fun _ => 0) (fun _ => 0) :=
  ⟨MemLp.zero, MemLp.zero, fun a b => by simp⟩

theorem inH1_F : InH1 F D := inH1_of hasDeriv_F cont_D mem_F mem_D

/-- The second function `v` and its derivative. -/
noncomputable def V (x : ℝ) : ℝ := 3 * F x - 3 * F (x / 9)

noncomputable def V' (x : ℝ) : ℝ := 3 * D x - 1 / 3 * D (x / 9)

theorem hasDeriv_V (x : ℝ) : HasDerivAt V (V' x) x := by
  have h1 : HasDerivAt (fun y : ℝ => F (y / 9)) (D (x / 9) * (1 / 9)) x := by
    have := (hasDeriv_F (x / 9)).comp x ((hasDerivAt_id x).div_const 9)
    simpa [Function.comp_def] using this
  exact HasDerivAt.congr_deriv (((hasDeriv_F x).const_mul 3).sub (h1.const_mul 3)) (by unfold V'; ring)

theorem mem_V : MemLp V 2 volume := (mem_F.const_mul 3).sub (mem_Fs.const_mul 3)

theorem mem_V' : MemLp V' 2 volume := (mem_D.const_mul 3).sub (mem_Ds.const_mul (1 / 3))

theorem cont_V' : Continuous V' := by
  unfold V'
  exact (cont_D.const_mul 3 |>.sub (cont_Ds.const_mul (1 / 3)) : _)

theorem inH1_V : InH1 V V' := inH1_of hasDeriv_V cont_V' mem_V mem_V'

theorem V_nonpos (x : ℝ) : V x ≤ 0 := by
  have h : F x ≤ F (x / 9) := by
    unfold F
    apply inv_anti₀ (by positivity)
    nlinarith [sq_nonneg x]
  unfold V
  linarith

/-- The function `φ`. -/
noncomputable def phi (x : ℝ) : ℝ := max x 0

theorem phi_F : phi ∘ F = F := by
  funext x
  exact max_eq_left (F_pos x).le

theorem phi_V : phi ∘ V = fun _ => 0 := by
  funext x
  exact max_eq_right (V_nonpos x)

theorem phi_zero : phi ∘ (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext x
  simp [phi]

theorem I_pos : 0 < ∫ x, D x ^ 2 :=
  integral_pos_of_integrable_nonneg_nonzero (x := 1) (cont_D.pow 2) int_D2
    (fun x => sq_nonneg _) (by norm_num [D])

theorem pairing_first : pairing D (fun _ => 0) D (fun _ => 0) < 0 := by
  simpa [pairing,sq] using I_pos

theorem pairing_second : 0 < pairing D (fun _ => 0) D V' := by
  have g := MemLp.integrable_mul mem_D (mem_D.sub mem_V')
  have a := int_D2.const_mul (-(3/2))
  have b := (int_D2.comp_div (by norm_num : (9:ℝ) ≠ 0)).const_mul (1/18)
  have h := integral_mono g (a.add b) (by
    intro x
    change D x * (D x - V' x) ≤ -(3/2)*D x^2 + 1/18*D (x/9)^2
    unfold V'
    nlinarith [sq_nonneg (D x - D (x/9)/3)])
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply] at h
  rw [integral_add a b,integral_const_mul,integral_const_mul,
    Measure.integral_comp_div (fun x => D x^2) (9:ℝ)] at h
  simp [pairing]
  norm_num at h
  linarith [I_pos]

end OMA.P359303

open OMA.P359303 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359303.main) := by
  intro h
  have hphi : Monotone phi := fun a b hab => max_le_max hab le_rfl
  have hlip : ∃ K, LipschitzWith K phi :=
    ⟨1, LipschitzWith.of_dist_le_mul fun a b => by
      simp only [phi, NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_max_sub_max_le_abs a b 0⟩
  have h0 : phi 0 = 0 := by simp [phi]
  rcases h phi hphi hlip h0 with h1 | h2
  · have := h1 F D (fun _ => 0) (fun _ => 0) D (fun _ => 0)
      inH1_F inH1_zero
      (by rw [phi_F]; exact inH1_F)
      (by rw [phi_zero]; exact inH1_zero)
    linarith [pairing_first]
  · have := h2 F D V V' D
      (fun _ => 0) inH1_F inH1_V
      (by rw [phi_F]; exact inH1_F)
      (by rw [phi_V]; exact inH1_zero)
    linarith [pairing_second]
