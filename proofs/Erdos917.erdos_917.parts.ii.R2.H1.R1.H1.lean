import OMAReductions.R_Erdos917_erdos_917_parts_ii_R2_H1_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R2_H1_R1.H1 := by
  intro n G S v hv
  let E (T : Finset (Fin n)) := G.edgeSet ∩ {e | ∀ w ∈ e, w ∈ T}
  let N := (↑(S.filter (G.Adj v)) : Set (Fin n))
  have split : E S = E (S.erase v) ∪ (Sym2.mkEmbedding v) '' N := by
    ext e
    constructor
    · rintro ⟨he, hs⟩
      by_cases h : v ∈ e
      · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp h
        exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨hs w (by simp), he⟩, rfl⟩
      · exact Or.inl ⟨he, fun w hw => Finset.mem_erase.mpr
          ⟨fun eq => h (eq ▸ hw), hs w hw⟩⟩
    · rintro (⟨he, hs⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨he, fun x hx => Finset.mem_of_mem_erase (hs x hx)⟩
      · obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
        refine ⟨hadj, ?_⟩
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hv
        · exact hwS
  have disj : Disjoint (E (S.erase v)) ((Sym2.mkEmbedding v) '' N) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨w, _, rfl⟩
    exact Finset.notMem_erase v S (h.2 v (by simp))
  change ((E S).ncard : ℝ) = _
  rw [split, Set.ncard_union_eq disj, Set.ncard_image_of_injective _ (Sym2.mkEmbedding v).injective,
    Nat.cast_add]
  unfold N
  rw [Set.ncard_coe_finset]
