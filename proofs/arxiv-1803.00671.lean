import OMAStatements.S_arxiv_1803_00671

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/- On the lower half of the interval, use rescaled power maps. The upper
half is fixed and determines the exponent, which is thus invariant. -/
namespace OMA.P_arxiv_1803_00671

noncomputable def F (l x : ℝ) := ((min (2*x) 1)^l + max 1 (2*x)-1)/2
noncomputable def lam (y : ℝ) := max 1 (2*y)
lemma lam_pos (y : ℝ) : 0 < lam y := one_pos.trans_le (le_max_left _ _)

lemma low {x : ℝ} (h : x ≤ 1/2) (l : ℝ) : F l x = (2*x)^l/2 := by
  simp [F,min_eq_left (show 2*x ≤ 1 by linarith),max_eq_left (show 2*x ≤ 1 by linarith)]

lemma high {x : ℝ} (h : 1/2 ≤ x) (l : ℝ) : F l x = x := by
  rw [F,min_eq_right (by linarith),max_eq_right (by linarith),Real.one_rpow]
  ring

lemma small {x l : ℝ} (hl : 0 < l) (h0 : 0 ≤ x) (h : x ≤ 1/2) :
    F l x ∈ Set.Icc (0:ℝ) (1/2) := by
  rw [low h]
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (Real.rpow_le_one (by positivity) (by linarith) hl.le) (by norm_num)⟩

lemma F_mem {l x : ℝ} (hl : 0 < l) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    F l x ∈ Set.Icc (0:ℝ) 1 := by
  rcases le_total x (1/2) with h | h
  · exact Set.Icc_subset_Icc_right (by norm_num) (small hl hx.1 h)
  · rwa [high h]

lemma lam_F {l y : ℝ} (hl : 0 < l) (h0 : 0 ≤ y) : lam (F l y) = lam y := by
  rcases le_total y (1/2) with h | h
  · have := (small hl h0 h).2
    rw [lam,lam,max_eq_left (by linarith),max_eq_left (by linarith)]
  · rw [high h]

lemma F_comp {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ x) :
    F a (F b x) = F (a*b) x := by
  rcases le_total x (1/2) with h | h
  · rw [low (small hb h0 h).2,low h,low h,mul_div_cancel₀ _ two_ne_zero,
      ← Real.rpow_mul (by positivity),mul_comm b a]
  · rw [high h,high h,high h]

lemma F_one (x : ℝ) : F 1 x = x := by
  unfold F
  rw [Real.rpow_one,max_comm,min_add_max]
  ring

lemma F_self (x : ℝ) : F (lam x) x = x := by
  rcases le_total x (1/2) with h | h
  · rw [lam,max_eq_left (by linarith),F_one]
  · exact high h _

abbrev I01 := Set.Icc (0 : ℝ) 1

noncomputable def op (x y : I01) : I01 := ⟨F (lam y.1) x.1, F_mem (lam_pos _) x.2⟩

noncomputable def opInv (x y : I01) : I01 :=
  ⟨F (1 / lam y.1) x.1, F_mem (by have := lam_pos y.1; positivity) x.2⟩

lemma cont_op : Continuous (fun p : I01 × I01 => op p.1 p.2) := by
  apply Continuous.subtype_mk
  unfold F lam
  apply Continuous.div_const
  apply Continuous.sub _ continuous_const
  apply Continuous.add
  · apply Continuous.rpow
    · fun_prop
    · fun_prop
    · exact fun p => Or.inr (lam_pos p.2.1)
  · fun_prop

end OMA.P_arxiv_1803_00671

open OMA.P_arxiv_1803_00671 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1803_00671.main) := by
  intro h
  have hq : OMA.S_arxiv_1803_00671.IsTopologicalQuandle op := by
    refine ⟨cont_op, ?_, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      exact F_self x.1
    · intro y
      rw [isHomeomorph_iff_continuous_bijective]
      refine ⟨cont_op.comp (Continuous.prodMk_left y), ?_⟩
      rw [Function.bijective_iff_has_inverse]
      have hl := lam_pos y.1
      refine ⟨fun x => opInv x y, ?_, ?_⟩
      · intro x
        apply Subtype.ext
        change F (1 / lam y.1) (F (lam y.1) x.1) = x.1
        rw [F_comp (by positivity) hl x.2.1, one_div_mul_cancel hl.ne', F_one]
      · intro x
        apply Subtype.ext
        change F (lam y.1) (F (1 / lam y.1) x.1) = x.1
        rw [F_comp hl (by positivity) x.2.1, mul_one_div_cancel hl.ne', F_one]
    · intro x y z
      apply Subtype.ext
      change F (lam z.1) (F (lam y.1) x.1) = F (lam (F (lam z.1) y.1)) (F (lam z.1) x.1)
      rw [lam_F (lam_pos _) y.2.1, F_comp (lam_pos _) (lam_pos _) x.2.1,
        F_comp (lam_pos _) (lam_pos _) x.2.1, mul_comm]
  have e := h op hq ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩
  have e2 := congrArg Subtype.val e
  change F (lam 1) (1 / 4) = 1 / 4 at e2
  rw [low (by norm_num),lam] at e2
  norm_num [Real.rpow_two] at e2
