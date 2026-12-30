import OMAStatements.S_mo_504132
import Mathlib

open Set Filter Metric in
open scoped Topology ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_504132.main := by
  constructor
  · intro X Y ι _ _ l A S f hS hf hK hA y
    simp only [infEDist_closure]
    rw [tendsto_order]
    constructor
    · intro a' ha'
      obtain ⟨r, har, hrD⟩ := exists_between ha'
      have hr : r ≠ ∞ := ne_top_of_lt hrD
      have hKc := hK y r hr
      have key : ∀ᶠ i in l, ∀ x ∈ f ⁻¹' closedEBall y r, x ∉ A i := by
        refine hKc.induction_on (p := fun s => ∀ᶠ i in l, ∀ x ∈ s, x ∉ A i) ?_ ?_ ?_ ?_
        · exact Filter.Eventually.of_forall (fun i x hx => hx.elim)
        · intro s t hst ht
          exact ht.mono (fun i hi x hx => hi x (hst hx))
        · intro s t hs ht
          filter_upwards [hs, ht] with i h1 h2 x hx
          rcases hx with hx | hx
          · exact h1 x hx
          · exact h2 x hx
        · intro x hx
          have hxS : x ∉ S := by
            intro hxS
            have h1 : infEDist y (f '' S) ≤ edist y (f x) :=
              infEDist_le_edist_of_mem (mem_image_of_mem f hxS)
            have h2 : edist (f x) y ≤ r := hx
            rw [edist_comm] at h2
            exact absurd (lt_of_le_of_lt (h1.trans h2) hrD) (lt_irrefl _)
          have hpos : 0 < infEDist x S := by
            rw [← hS.closure_eq] at hxS
            exact (infEDist_pos_iff_notMem_closure).2 hxS
          obtain ⟨ε, hε0, hεδ⟩ := exists_between hpos
          refine ⟨eball x ε, mem_nhdsWithin_of_mem_nhds (eball_mem_nhds x hε0), ?_⟩
          have hev := (tendsto_order.1 (hA x)).1 ε hεδ
          filter_upwards [hev] with i hi z hz hzA
          have : infEDist x (A i) ≤ edist x z := infEDist_le_edist_of_mem hzA
          have hz' : edist x z < ε := mem_eball'.1 hz
          exact absurd (lt_of_le_of_lt this hz') (not_lt.2 hi.le)
      filter_upwards [key] with i hi
      refine lt_of_lt_of_le har ?_
      rw [le_infEDist]
      rintro _ ⟨x, hxA, rfl⟩
      by_contra hcon
      replace hcon := lt_of_not_ge hcon
      apply hi x _ hxA
      show edist (f x) y ≤ r
      rw [edist_comm]; exact hcon.le
    · intro a' ha'
      obtain ⟨_, ⟨s, hsS, rfl⟩, hs⟩ := infEDist_lt_iff.1 ha'
      have hopen : IsOpen (f ⁻¹' eball y a') := (isOpen_eball).preimage hf
      have hsmem : s ∈ f ⁻¹' eball y a' := mem_eball'.2 hs
      obtain ⟨ε, hε0, hεsub⟩ := EMetric.isOpen_iff.1 hopen s hsmem
      have h0 : infEDist s S = 0 := infEDist_zero_of_mem hsS
      have hev := (tendsto_order.1 (hA s)).2 ε (by rw [h0]; exact hε0)
      filter_upwards [hev] with i hi
      obtain ⟨z, hzA, hz⟩ := infEDist_lt_iff.1 hi
      have hz2 : f z ∈ eball y a' := hεsub (mem_eball'.2 hz)
      exact lt_of_le_of_lt (infEDist_le_edist_of_mem (mem_image_of_mem f hzA)) (mem_eball'.1 hz2)
  · refine ⟨fun _ => 0, fun n => {(n : ℝ)}, ∅, continuous_const, fun n => isClosed_singleton,
      isClosed_empty, ?_, ?_⟩
    · intro x
      simp only [infEDist_singleton, infEDist_empty]
      have h1 : Tendsto (fun n : ℕ => |x - (n : ℝ)|) atTop atTop := by
        have h2 : Tendsto (fun n : ℕ => (n : ℝ) - x) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        refine tendsto_atTop_mono (fun n => ?_) h2
        rw [abs_sub_comm]; exact le_abs_self _
      have h3 := ENNReal.tendsto_ofReal_atTop.comp h1
      refine h3.congr (fun n => ?_)
      simp [edist_dist, Real.dist_eq]
    · intro h
      have := h 0
      have hS : (fun _ : ℝ => (0 : ℝ)) '' (∅ : Set ℝ) = ∅ := image_empty _
      have hA : ∀ n : ℕ, (fun _ : ℝ => (0 : ℝ)) '' {(n : ℝ)} = {0} := fun n => image_singleton
      simp only [hS, hA, closure_empty, closure_singleton, infEDist_singleton, infEDist_empty,
        edist_self] at this
      exact ENNReal.zero_ne_top (tendsto_nhds_unique tendsto_const_nhds this)
