import OMAReductions.R_mo_347614_R1_H3_R1
import Mathlib

/-!
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
The norm of r+s*t is n=r^2+r*s+U*s^2. Cubing gives norm one.
Multiplying r+s*t by n normalizes its norm, and n*s is its trace.
-/

theorem OMA.solution : OMA.R_mo_347614_R1_H3_R1.H2 := by
  intro K _ _ U r s hA hB
  let A := r^3 + r*s^2*U + s^3*U
  let B := r^2*s + r*s^2 + s^3*(1+U)
  let n := r^2+r*s+U*s^2
  change U*A = U at hA
  change U*B = 1 at hB
  have hU : U ≠ 0 := left_ne_zero_of_mul_eq_one hB
  have h1 : A = 1 := mul_left_cancel₀ hU (hA.trans (mul_one U).symm)
  have he : n^3 = A^2 + A*B + U*B^2 := by
    unfold n A B
    grind
  have hn : n^3 = 1 := by
    rw [he,h1,pow_two B,← mul_assoc U B B,hB]
    grind
  refine ⟨n*s,?_⟩
  rw [mul_pow,hn]
  change U*(1*s^3+(r^2+r*s+U*s^2)*s) = 1
  apply Eq.trans _ hB
  unfold B
  ring
