import OMAStatements.S_mo_438057

section

open Set OMA.S_mo_438057

private theorem profile_monotone {c : ℝ} (hc : 0 < c) :
    MonotoneOn (profile c) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hdiff : profile c y - profile c x =
      c * (y - x) * (c * (x + y) + 2 * x * y) /
        (2 * (c + 2 * x) * (c + 2 * y)) := by
    unfold profile
    field_simp; ring
  have := sub_nonneg.mpr hxy
  rw [← sub_nonneg,hdiff]
  positivity

private theorem profile_convex {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Ici 0) (profile c) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change profile c (a * x + b * y) ≤ a * profile c x + b * profile c y
  have hdiff : a * profile c x + b * profile c y - profile c (a * x + b * y) =
      c ^ 3 * a * b * (x - y) ^ 2 /
        (2 * (c + 2 * x) * (c + 2 * y) * (c + 2 * (a * x + b * y))) := by
    unfold profile
    field_simp
    rw [show b=1-a by linarith]
    ring
  rw [← sub_nonneg,hdiff]
  positivity

theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hA hVzero hVconv hVlower
  refine ⟨?_, ?_⟩
  · refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    refine le_trans ?_ ((profile_convex hc).2 (norm_nonneg (A x)) (norm_nonneg (A y)) ha hb hab)
    apply profile_monotone hc (norm_nonneg _)
      (add_nonneg (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _)))
    rw [map_add,map_smul,map_smul]
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,smul_eq_mul] using
      norm_add_le (a • A x) (b • A y)
  · intro y
    let r : ℝ := ‖A y‖
    let t : ℝ := c / (c + r)
    have hr : 0 ≤ r := norm_nonneg _
    have hd : 0 < c + r := by linarith
    have ht : 0 < t := div_pos hc hd
    have ht1 : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    have hVscale : V (t • y) ≤ t * V y := by
      have hJ := hVconv.2 (Set.mem_univ y) (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n)))
        ht.le (sub_nonneg.mpr ht1) (show t + (1 - t) = 1 by ring)
      simpa [hVzero, smul_eq_mul] using hJ
    have hTaylor : (t * r) ^ 2 / 2 - (t * ‖y‖) ^ 3 / 6 ≤ V (t • y) := by
      simpa [r, norm_smul, Real.norm_eq_abs, abs_of_pos ht] using hVlower (t • y)
    refine le_of_mul_le_mul_left (le_trans ?_ (hTaylor.trans hVscale)) ht
    have h : c * ‖y‖^3 ≤ r^3 := hA y
    dsimp [t,profile]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ c+2*r by positivity),
      show 0 ≤ c*r^3 by positivity,show 0 ≤ r^4 by positivity]

end
