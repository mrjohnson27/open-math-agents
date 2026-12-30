import OMAReductions.R_mo_347614_R1_H3_R1
import Mathlib

/-!
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
Explicit transition between the two twists. All formulas are rational in K.
-/

theorem OMA.solution : OMA.R_mo_347614_R1_H3_R1.H3 := by
  intro K _ _ a c x z v hz hv
  let U := a*x^3
  let V := a*(x*(1+v))^3
  have h : U * (v^3+v) = 1 := hv
  have he : (2:K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 2)
  have hv0 : v ≠ 0 := by
    intro e;rw [e] at h;simp at h
  have hm : v*V = v+1 := by
    change v*(a*(x*(1+v))^3) = _
    calc
      _ = (v+1) * (a*x^3*(v^3+v)) := by grind
      _ = v+1 := by rw [hv,mul_one]
  have hU : U * v * (v+1)^2 = 1 := by
    rw [show U * v * (v+1)^2 = U * (v^3+v) by grind,h]
  have hV : V ≠ 0 := by
    intro e
    have hzero : v+1=0 := by rw [e,mul_zero] at hm; exact hm.symm
    simp [hzero] at hU
  have hVV : v*(V+1) = 1 := by rw [mul_add,hm,mul_one]; grind
  have rel : U*V^2 = (V+1)^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hv0)
    calc
      _ = U*v*(v*V)^2 := by ring
      _ = 1 := by rw [hm,hU]
      _ = _ := by rw [← mul_pow,hVV,one_pow]
  refine ⟨x*(1+v),z+1/V,?_,hV,rel⟩
  change (z+1/V)^2+(z+1/V)+(c+1)=V
  have hc : z^2+z+c = U := hz
  have hd : U + (1/V)^2 + 1/V + 1 = V := by
    field_simp
    grind
  grind
