import OMAStatements.S_mo_220137

open MeasureTheory Set OMA.S_mo_220137

namespace OMADisproof220137

/-- The distortion: identity up to `1/2`, then `3/4` below `1`, then `1`. -/
noncomputable def F (v : ℝ) : ℝ := if v ≤ 1/2 then v else if v < 1 then 3/4 else 1

lemma vol_unit : volume (Icc (0:ℝ) 1) = 1 := by
  simp [Real.volume_Icc]

lemma adm_fin {A : Set ℝ} (hA : Adm A) : volume A ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [vol_unit]; exact ENNReal.one_ne_top) (measure_mono hA.2)

lemma adm_le_one {A : Set ℝ} (hA : Adm A) : (volume A).toReal ≤ 1 := by
  have := ENNReal.toReal_mono (by rw [vol_unit]; exact ENNReal.one_ne_top) (measure_mono hA.2)
  rwa [vol_unit, ENNReal.toReal_one] at this

end OMADisproof220137

open OMADisproof220137 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220137.main) := by
  intro h
  have mono : Monotone F := by intro x y h; unfold F; split_ifs <;> linarith
  have g : Additive (volume.real : Set ℝ → ℝ) := fun _ _ ha hb hd =>
    measureReal_union hd hb.1 (adm_fin ha) (adm_fin hb)
  have mid : ∀ A B C, Adm A → Adm B → Adm C → A ⊆ B → B ⊆ C →
      F (volume.real (C \ B)) = F (volume.real (B \ A)) →
      volume.real B = (volume.real C + volume.real A)/2 := by
    intro A B C hA hB hC hAB hBC hf
    rw [measureReal_sdiff hBC hB.1 (adm_fin hC),measureReal_sdiff hAB hA.1 (adm_fin hB)] at hf
    have : volume.real C ≤ 1 := adm_le_one hC
    have : 0 ≤ volume.real A := measureReal_nonneg
    unfold F at hf
    split_ifs at hf <;> linarith
  obtain ⟨ν,hν,φ,hφ,hf⟩ := h (fun A => F (volume.real A))
    (by intro A _ hz; simp [measureReal_def,hz,F])
    (fun _ _ _ hb h => mono (measureReal_mono h (adm_fin hb)))
    (by norm_num [measureReal_def,vol_unit,F])
    ⟨volume.real,g,(by intro A _ ha; unfold F at ha; split_ifs at ha <;> linarith),
      (by intro A ha he; have : volume.real A ≤ 1 := adm_le_one ha
          unfold F at he; split_ifs at he <;> linarith),mid⟩
  have hA : Adm (Icc (0:ℝ) (6/10)) :=
    ⟨measurableSet_Icc, Icc_subset_Icc le_rfl (by norm_num)⟩
  have hD : Adm (Ioc (6/10:ℝ) (7/10)) :=
    ⟨measurableSet_Ioc, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hE : Adm (∅ : Set ℝ) := ⟨MeasurableSet.empty, empty_subset _⟩
  have hAD : Adm (Icc (0:ℝ) (6/10) ∪ Ioc (6/10) (7/10)) :=
    ⟨hA.1.union hD.1,union_subset hA.2 hD.2⟩
  have disj : Disjoint (Icc (0:ℝ) (6/10)) (Ioc (6/10:ℝ) (7/10)) :=
    Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.2, h2.1]
  have hd := hν _ _ hA hD disj
  have he := hν ∅ ∅ hE hE (disjoint_empty _)
  rw [union_self] at he
  have e : ν (Icc (0:ℝ) (6/10) ∪ Ioc (6/10) (7/10)) = ν (Icc (0:ℝ) (6/10)) := by
    apply hφ.injective
    rw [← hf _ hAD,← hf _ hA,Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)]
    norm_num [measureReal_def,Real.volume_Icc,F]
  have ez : ν (Ioc (6/10:ℝ) (7/10)) = ν ∅ := by linarith
  have hz := hf _ hD
  rw [ez,← hf _ hE] at hz
  norm_num [measureReal_def,Real.volume_Ioc,F] at hz
