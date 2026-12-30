import OMAStatements.S_mo_463096

open OMA.S_mo_463096

namespace OMA.P_mo_463096

lemma bound (a b c d : ℝ)
    (h : a * (2 + b^2 + c^2 + d^2 + b^2*c^2*d^2) = 2*(b+c+d)) :
    a^2 ≤ 3/2 := by
  have hh := congrArg (fun z : ℝ => a*z) h
  have hp : 0 ≤ a^2*b^2*c^2*d^2 := by positivity
  nlinarith only [hh, hp, sq_nonneg (a*b-1), sq_nonneg (a*c-1), sq_nonneg (a*d-1)]

lemma same (a b c d : ℝ)
    (ha : a^2 ≤ 3/2) (hb : b^2 ≤ 3/2) (hc : c^2 ≤ 3/2) (hd : d^2 ≤ 3/2)
    (h : a * (2 + b^2 + c^2 + d^2 + b^2*c^2*d^2) = 2*(b+c+d))
    (h' : b * (2 + a^2 + c^2 + d^2 + a^2*c^2*d^2) = 2*(a+c+d)) :
    a = b := by
  have hab : a*b ≤ 3/2 := by nlinarith only [ha, hb, sq_nonneg (a-b)]
  have hcd : c^2*d^2 ≤ c^2+d^2 := by
    nlinarith only [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hd),
      mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hc), sq_nonneg c, sq_nonneg d]
  have hk : 0 < 4+c^2+d^2-a*b*(1+c^2*d^2) := by
    have hp := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1+c^2*d^2 by positivity)
    nlinarith only [hp, hcd, hc, hd]
  have he : (a-b)*(4+c^2+d^2-a*b*(1+c^2*d^2)) = 0 := by
    linear_combination h - h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hk.ne')

end OMA.P_mo_463096

open OMA.P_mo_463096

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_463096.main := by
  intro x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    have root {x : ℝ} (h : 0 < x) : ∃ a : ℝ, 0 < a ∧ a^2=x :=
      ⟨_, Real.sqrt_pos.mpr h,Real.sq_sqrt h.le⟩
    obtain ⟨a,ha,rfl⟩ := root hx₁
    obtain ⟨b,hb,rfl⟩ := root hx₂
    obtain ⟨c,hc,rfl⟩ := root hx₃
    obtain ⟨d,hd,rfl⟩ := root hx₄
    simp only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le, Real.sqrt_sq hb.le,
      Real.sqrt_sq hc.le, Real.sqrt_sq hd.le] at h1 h2 h3 h4
    have hA : a * (2+b^2+c^2+d^2+b^2*c^2*d^2) = 2*(b+c+d) := by
      field_simp [ha.ne'] at h1
      linarith only [h1]
    have hB : b * (2+a^2+c^2+d^2+a^2*c^2*d^2) = 2*(a+c+d) := by
      field_simp [hb.ne'] at h2
      linarith only [h2]
    have hC : c * (2+a^2+b^2+d^2+a^2*b^2*d^2) = 2*(a+b+d) := by
      field_simp [hc.ne'] at h3
      linarith only [h3]
    have hD : d * (2+a^2+b^2+c^2+a^2*b^2*c^2) = 2*(a+b+c) := by
      field_simp [hd.ne'] at h4
      linarith only [h4]
    have ba := bound a b c d hA
    have bb := bound b a c d hB
    have bc := bound c a b d hC
    have bd := bound d a b c hD
    have eab := same a b c d ba bb bc bd hA hB
    have eac := same a c b d ba bc bb bd (by linear_combination hA) hC
    have ead := same a d b c ba bd bb bc (by linear_combination hA) hD
    subst b
    subst c
    subst d
    have hfac : a*(a^2-1)*(a^4+a^2+4) = 0 := by
      linear_combination hA
    have hp : 0 < a^4+a^2+4 := by positivity
    have h : a^2-1 = 0 := by
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hp.ne')).resolve_left ha.ne'
    have ha1 : a^2 = 1 := by linarith only [h]
    exact ⟨ha1,ha1,ha1,ha1⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num
