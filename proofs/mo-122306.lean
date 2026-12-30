import OMAStatements.S_mo_122306
import Mathlib

-- Credit: @t1c1
-- Source: https://mathoverflow.net/questions/122306
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9291f4709d7d9fbc872a60b690e595c9ac98f9a9/proofs/mo-122306.lean

/- The binary centres give lower bounds for the squared distances,
one quarter per changed bit. Summing the cosine inequality over all ordered
pairs, including the diagonal correction, gives (8 − d)n ≤ 8. -/

open OMA.S_mo_122306 Finset Real
theorem OMA.solution : type_of% @OMA.S_mo_122306.main := by
  let w (j i : ℕ) := ([0, 15, 58, 53, 108, 99, 86, 89].getD j 0).testBit i
  have V d n (h : ∀ j k : Fin n, j ≠ k →
      4 ≤ ∑ i : Fin d, if w j i = w k i then 0 else 1)
      (e : ∀ m, 8 * m ≤ d * m + 8 → m ≤ n) : IsGreatest {n | Fits d n} n := by
    constructor
    · let p (j : Fin n) (i : Fin d) : ℝ := if w j i then 1 / 2 else 0
      have G j k (g : j ≠ k) : Sep (p j) (p k) := fun m ↦ by
        have D := h j k g
        rify at D
        rw [← mul_le_mul_iff_right₀ four_pos, mul_one, mul_sum]
        refine D.trans (sum_le_sum fun i _ ↦ ?_)
        have a := Int.le_self_sq (m i)
        have b := Int.le_self_sq (-m i)
        rify at a b
        simp [p]
        split_ifs <;> norm_num <;> grind
      exact ⟨univ.image p, by
        rw [card_image_of_injective _ fun j k e ↦ by_contra fun h ↦ by
          have := G j k h 0
          norm_num [e] at this, card_fin], by simp; exact fun j k h ↦ G j k (by grind)⟩
    rintro _ ⟨S, rfl, H⟩
    apply e
    have C := univ.sum_nonneg fun i _ ↦ show
        0 ≤ ∑ x ∈ S, ∑ y ∈ S, cos (2 * π * (x i - y i)) from by
      simp [mul_sub, cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul, ← sq]
      positivity
    have K (t : ℝ) : 8 * (t - round t) ^ 2 ≤ 1 - cos (2 * π * t) := by
      have := cos_le_one_sub_mul_cos_sq (x := 2 * π * t - round t * (2 * π))
        (by rw [abs_le]; constructor <;> nlinarith [pi_pos, abs_le.mp (abs_sub_round t)])
      rw [cos_sub_int_mul_two_pi] at this
      field_simp at this
      grind
    have := S.sum_le_sum fun x h ↦ S.sum_le_sum fun y g ↦ show
        (8 : ℝ) ≤ ∑ i, (1 - cos (2 * π * (x i - y i))) + if x = y then 8 else 0 from by
      split_ifs with e
      · simp [e]
      · have := H x h y g e fun i ↦ round (x i - y i)
        have := univ.sum_le_sum fun i _ ↦ K (x i - y i)
        rw [← mul_sum] at this
        linarith
    simp_rw [sum_comm (s := univ)] at C
    simp [sum_add_distrib] at this
    by_contra! h
    rify at h
    nlinarith [show (0 : ℝ) ≤ d * #S by positivity]
  refine ⟨V _ _ ?_ ?_, V _ _ ?_ ?_, V _ _ ?_ ?_⟩ <;> first | decide | omega
