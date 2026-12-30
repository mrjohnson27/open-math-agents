import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Extend a chosen independent set by the greedy Caro–Wei construction. -/
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G _ a hAlpha T S hT hDis hCross
  let d (T : Finset V) (x : V) := #(T.filter (G.Adj x))
  let w (T : Finset V) (x : V) : ℚ := 1 / (1 + d T x)
  have greedy (T : Finset V) :
      ∃ I : Finset V, I ⊆ T ∧ G.IsIndepSet I ∧ (∑ x ∈ T, w T x) ≤ #I := by
    refine T.strongInductionOn ?_
    intro T ih
    by_cases hT : T.Nonempty
    · obtain ⟨v, hv, hMin⟩ := T.exists_min_image (d T) hT
      let B := insert v (T.filter (G.Adj v))
      let R := T \ B
      have hB : B ⊆ T := insert_subset hv (filter_subset _ _)
      have hvB : v ∈ B := mem_insert_self _ _
      have hR : R ⊂ T :=
        Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun eq =>
          (mem_sdiff.mp (eq.symm ▸ hv : v ∈ R)).2 hvB⟩
      obtain ⟨I, hIR, hi, hWeight⟩ := ih R hR
      have hvI : v ∉ I := fun h => (mem_sdiff.mp (hIR h)).2 hvB
      have hvAdj (x : V) (hx : x ∈ I) : ¬ G.Adj v x := by
        intro h
        obtain ⟨hxT, hxB⟩ := mem_sdiff.mp (hIR hx)
        exact hxB (mem_insert_of_mem (mem_filter.mpr ⟨hxT, h⟩))
      have hNew : G.IsIndepSet (↑(insert v I) : Set V) := by
        intro x hx y hy hne hadj
        change x ∈ insert v I at hx
        change y ∈ insert v I at hy
        rcases mem_insert.mp hx with hxv | hxI
        · rcases mem_insert.mp hy with hyv | hyI
          · exact hne (hxv.trans hyv.symm)
          · rw [hxv] at hadj
            exact hvAdj _ hyI hadj
        · rcases mem_insert.mp hy with hyv | hyI
          · rw [hyv] at hadj
            exact hvAdj _ hxI hadj.symm
          · exact hi hxI hyI hne hadj
      have hCard : #B = d T v + 1 := by
        apply card_insert_of_notMem
        exact fun h => G.irrefl (mem_filter.mp h).2
      have hBound : (∑ x ∈ B, w T x) ≤ 1 := by
        calc
          (∑ x ∈ B, w T x) ≤ ∑ _x ∈ B, w T v := by
            apply sum_le_sum
            intro x hx
            have h : (d T v : ℚ) ≤ d T x := by exact_mod_cast hMin x (hB hx)
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = 1 := by
            rw [sum_const, nsmul_eq_mul, hCard]
            unfold w
            push_cast
            have hPos : (0 : ℚ) < 1 + d T v := by positivity
            field_simp
            ring
      have hRemain : (∑ x ∈ R, w T x) ≤ ∑ x ∈ R, w R x := by
        apply sum_le_sum
        intro x _
        have h : (d R x : ℚ) ≤ d T x := by
          exact_mod_cast card_le_card (filter_subset_filter _ (sdiff_subset : R ⊆ T))
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      refine ⟨insert v I, insert_subset hv (hIR.trans sdiff_subset), hNew, ?_⟩
      rw [card_insert_of_notMem hvI, Nat.cast_add, Nat.cast_one]
      have hSplit : (∑ x ∈ R, w T x) + (∑ x ∈ B, w T x) = ∑ x ∈ T, w T x :=
        sum_sdiff hB
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hT]
      exact ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨I, hIS, hi, hWeight⟩ := greedy S
  have hTI : Disjoint T I := hDis.mono_right hIS
  have hUnion : G.IsIndepSet (↑(T ∪ I) : Set V) := by
    intro x hx y hy hne hadj
    change x ∈ T ∪ I at hx
    change y ∈ T ∪ I at hy
    rcases mem_union.mp hx with hxT | hxI
    · rcases mem_union.mp hy with hyT | hyI
      · exact hT hxT hyT hne hadj
      · exact hCross x hxT y (hIS hyI) hadj
    · rcases mem_union.mp hy with hyT | hyI
      · exact hCross y hyT x (hIS hxI) hadj.symm
      · exact hi hxI hyI hne hadj
  have hCard : #(T ∪ I) ≤ a := Set.ncard_coe_finset (T ∪ I) ▸ hAlpha _ hUnion
  rw [card_union_of_disjoint hTI] at hCard
  have hBound : (#T : ℚ) + #I ≤ a := by exact_mod_cast hCard
  exact (add_le_add_right hWeight _).trans hBound
