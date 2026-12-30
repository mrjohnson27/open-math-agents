import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the integer independence witnesses of the reserve blocks. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G _ a
  dsimp only
  intro hMatch T U C hTU hT hU hBlocks hPair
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
  have combine (D : Finset (Finset V)) (hD : (↑D : Set (Finset V)).Pairwise
      (fun X Y => Disjoint X Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬G.Adj x y)) :
      ∃ I : Finset V, I ⊆ D.biUnion id ∧ G.IsIndepSet I ∧
        (∑ S ∈ D, ⌈∑ x ∈ S, w S x⌉₊) ≤ #I := by
    induction D using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp, by simp⟩
    | @insert S D hSD ih =>
      obtain ⟨P, hPS, hP, hPW⟩ := greedy S
      obtain ⟨Q, hQD, hQ, hQW⟩ := ih
        (hD.mono fun _ hR => mem_insert_of_mem hR)
      have separate (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ Q) :
          x ≠ y ∧ ¬G.Adj x y := by
        obtain ⟨R, hR, hyR⟩ := mem_biUnion.mp (hQD hy)
        have hne : S ≠ R := fun h => hSD (h ▸ hR)
        obtain ⟨hDis, hCross⟩ := hD (mem_insert_self S D) (mem_insert_of_mem hR) hne
        refine ⟨?_, hCross x (hPS hx) y hyR⟩
        rintro rfl
        exact (disjoint_left.mp hDis (hPS hx)) hyR
      have hPQ : Disjoint P Q := disjoint_left.mpr fun x hx hy =>
        (separate x hx x hy).1 rfl
      refine ⟨P ∪ Q, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact mem_biUnion.mpr ⟨S, mem_insert_self S D, hPS hx⟩
        · obtain ⟨R, hR, hxR⟩ := mem_biUnion.mp (hQD hx)
          exact mem_biUnion.mpr ⟨R, mem_insert_of_mem hR, hxR⟩
      · intro x hx y hy hne hAdj
        rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact hP hx hy hne hAdj
        · exact (separate x hx y hy).2 hAdj
        · exact (separate y hy x hx).2 hAdj.symm
        · exact hQ hx hy hne hAdj
      · rw [sum_insert hSD, card_union_of_disjoint hPQ]
        exact Nat.add_le_add (Nat.ceil_le.mpr hPW) hQW
  obtain ⟨I, hIC, hI, hIW⟩ := combine C hPair
  have hDis : Disjoint (T ∪ U) I := disjoint_left.mpr fun x hx hxI => by
    obtain ⟨S, hS, hxS⟩ := mem_biUnion.mp (hIC hxI)
    exact (disjoint_left.mp (hBlocks S hS).1 hx) hxS
  have hCross (x : V) (hx : x ∈ T ∪ U) (y : V) (hy : y ∈ I) : ¬G.Adj x y := by
    obtain ⟨S, hS, hyS⟩ := mem_biUnion.mp (hIC hy)
    exact (hBlocks S hS).2 x hx y hyS
  obtain ⟨P, hPT, hBound, hEmbedding⟩ := hMatch T U I hTU hT hU ⟨hDis, hCross⟩
  have hWeight : (∑ x ∈ I, (1 : ℚ) / (1 + #(I.filter (G.Adj x)))) = #I := by
    calc
      _ = ∑ _x ∈ I, (1 : ℚ) := by
        apply sum_congr rfl
        intro x hx
        have hEmpty : I.filter (G.Adj x) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨hyI, hAdj⟩ := mem_filter.mp hy
          exact hI hx hyI hAdj.ne hAdj
        simp [hEmpty]
      _ = #I := by simp
  rw [hWeight] at hBound
  have hNat : #T + #U + #I ≤ a + #P := by exact_mod_cast hBound
  exact ⟨P, hPT, (Nat.add_le_add_left hIW _).trans hNat, hEmbedding⟩
