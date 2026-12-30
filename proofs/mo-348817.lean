import OMAStatements.S_mo_348817

open OMA.S_mo_348817 Set

private lemma part2 (X : Type*) (t : TopologicalSpace X)
    (huniv : @IsCompact X t univ)
    (hchar : ∀ A : Set X, @IsCompact X t A → A.Finite ∨ A = univ) :
    ∀ A : Set X, @IsCompact X t A := by
  letI : TopologicalSpace X := t
  have hopen_cofinite : ∀ U : Set X, IsOpen U → U.Nonempty → Uᶜ.Finite := by
    intro U hU hUne
    have hcomp : IsCompact Uᶜ := huniv.of_isClosed_subset hU.isClosed_compl (subset_univ _)
    rcases hchar Uᶜ hcomp with hfin | hall
    · exact hfin
    · exfalso
      obtain ⟨x, hx⟩ := hUne
      have : x ∈ Uᶜ := hall.symm ▸ mem_univ x
      exact this hx
  intro A
  rw [isCompact_iff_finite_subcover]
  intro ι U hUopen hAcov
  by_cases hAempty : A = ∅
  · subst hAempty
    exact ⟨∅, by simp⟩
  · obtain ⟨x₀, hx₀A⟩ := nonempty_iff_ne_empty.mpr hAempty
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hAcov hx₀A)
    have hcofin : (U i₀)ᶜ.Finite := hopen_cofinite (U i₀) (hUopen i₀) ⟨x₀, hi₀⟩
    have hdiff_fin : (A \ U i₀).Finite := hcofin.subset (fun _ hx => hx.2)
    classical
    obtain ⟨F,hF⟩ := hdiff_fin.isCompact.elim_finite_subcover U hUopen
      (fun _ hx => hAcov hx.1)
    refine ⟨insert i₀ F, fun x hx => ?_⟩
    by_cases hu : x ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨_,Finset.mem_insert_self _ _,hu⟩
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hF ⟨hx,hu⟩)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_insert_of_mem hi,h⟩

set_option maxHeartbeats 3600000 in
theorem OMA.solution : type_of% @OMA.S_mo_348817.main := by
  refine ⟨?_,part2,?_,?_⟩
  · intro X K huniv
    constructor
    · rintro ⟨t, ht⟩
      letI : TopologicalSpace X := t
      let C : Set (Set X) := {U : Set X | IsClosed U}
      have huniv_comp : IsCompact (univ : Set X) := (ht univ).mpr huniv
      refine ⟨C, ?_, ?_, ?_⟩
      · intro U hU
        exact (ht U).mp (huniv_comp.of_isClosed_subset hU (subset_univ U))
      · refine ⟨isClosed_empty, isClosed_univ, fun U hU V hV => hU.union hV, fun D hD => ?_⟩
        exact isClosed_sInter fun U hU => hD hU
      · intro A
        rw [← ht A]
        constructor
        · intro hA D hD hempty
          have h := hA.elim_finite_subfamily_closed (fun U : D => (U : Set X))
            (fun U => hD U.2) (by
              have : (⋂ U : D, (U : Set X)) = ⋂₀ D := by
                ext x; simp [mem_sInter]
              rw [this]; exact hempty)
          obtain ⟨tF, htF⟩ := h
          classical
          refine ⟨tF.image Subtype.val, ?_, ?_⟩
          · intro U hU
            obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU
            exact V.2
          · have : ⋂₀ (↑(tF.image Subtype.val) : Set (Set X)) = ⋂ i ∈ tF, (i : Set X) := by
              ext x; simp [mem_sInter]
            rw [this]
            exact htF
        · intro hfw
          rw [isCompact_iff_finite_subfamily_closed]
          intro ι Z hZc hempty
          let D : Set (Set X) := range Z
          have hD : D ⊆ C := by
            rintro _ ⟨i, rfl⟩
            exact hZc i
          have hAinter : A ∩ ⋂₀ D = ∅ := by
            have : ⋂₀ D = ⋂ i, Z i := by ext x; simp [D, mem_sInter]
            rw [this]; exact hempty
          obtain ⟨F, hFD, hFA⟩ := hfw D hD hAinter
          classical
          have hpick : ∀ U ∈ F, ∃ i : ι, Z i = U := fun U hU => hFD hU
          let tF : Finset ι := F.attach.image fun U => Classical.choose (hpick U.1 U.2)
          refine ⟨tF, ?_⟩
          have hsub : (⋂ i ∈ tF, Z i) ⊆ ⋂₀ (↑F : Set (Set X)) := by
            intro x hx
            rw [mem_sInter]
            intro U hUF
            have hi : Classical.choose (hpick U hUF) ∈ tF :=
              Finset.mem_image.mpr ⟨⟨U, hUF⟩, Finset.mem_attach _ _, rfl⟩
            have hx' := mem_iInter₂.mp hx _ hi
            rwa [Classical.choose_spec (hpick U hUF)] at hx'
          exact eq_empty_of_subset_empty (hFA ▸ inter_subset_inter_right A hsub)
    · rintro ⟨C, _, ⟨hC_empty, hC_univ, hC_union, hC_sInter⟩, hK⟩
      let t : TopologicalSpace X :=
        { IsOpen := fun U => Uᶜ ∈ C
          isOpen_univ := by simpa using hC_empty
          isOpen_inter := fun U V hU hV => by
            rw [compl_inter]
            exact hC_union _ hU _ hV
          isOpen_sUnion := fun S hS => by
            rw [compl_sUnion]
            apply hC_sInter
            rintro _ ⟨U, hU, rfl⟩
            exact hS U hU }
      refine ⟨t, fun A => ?_⟩
      letI : TopologicalSpace X := t
      have hclosed_iff : ∀ U : Set X, IsClosed U ↔ U ∈ C := by
        intro U
        rw [← isOpen_compl_iff]
        change Uᶜᶜ ∈ C ↔ U ∈ C
        rw [compl_compl]
      rw [hK A]
      constructor
      · intro hA D hD hempty
        have h := hA.elim_finite_subfamily_closed (fun U : D => (U : Set X))
          (fun U => (hclosed_iff U.1).mpr (hD U.2)) (by
            have : (⋂ U : D, (U : Set X)) = ⋂₀ D := by ext x; simp [mem_sInter]
            rw [this]; exact hempty)
        obtain ⟨tF, htF⟩ := h
        classical
        refine ⟨tF.image Subtype.val, ?_, ?_⟩
        · intro U hU
          obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU
          exact V.2
        · have : ⋂₀ (↑(tF.image Subtype.val) : Set (Set X)) = ⋂ i ∈ tF, (i : Set X) := by
            ext x; simp [mem_sInter]
          rw [this]
          exact htF
      · intro hfw
        rw [isCompact_iff_finite_subfamily_closed]
        intro ι Z hZc hempty
        let D : Set (Set X) := range Z
        have hD : D ⊆ C := by
          rintro _ ⟨i, rfl⟩
          exact (hclosed_iff (Z i)).mp (hZc i)
        have hAinter : A ∩ ⋂₀ D = ∅ := by
          have : ⋂₀ D = ⋂ i, Z i := by ext x; simp [D, mem_sInter]
          rw [this]; exact hempty
        obtain ⟨F, hFD, hFA⟩ := hfw D hD hAinter
        classical
        have hpick : ∀ U ∈ F, ∃ i : ι, Z i = U := fun U hU => hFD hU
        let tF : Finset ι := F.attach.image fun U => Classical.choose (hpick U.1 U.2)
        refine ⟨tF, ?_⟩
        have hsub : (⋂ i ∈ tF, Z i) ⊆ ⋂₀ (↑F : Set (Set X)) := by
          intro x hx
          rw [mem_sInter]
          intro U hUF
          have hi : Classical.choose (hpick U hUF) ∈ tF :=
            Finset.mem_image.mpr ⟨⟨U, hUF⟩, Finset.mem_attach _ _, rfl⟩
          have hx' := mem_iInter₂.mp hx _ hi
          rwa [Classical.choose_spec (hpick U hUF)] at hx'
        exact eq_empty_of_subset_empty (hFA ▸ inter_subset_inter_right A hsub)
  · rintro ⟨t, ht⟩
    have huniv : @IsCompact ℕ t univ := (ht univ).mpr (Or.inr rfl)
    have hall := part2 ℕ t huniv (fun A hA => (ht A).mp hA)
    let E : Set ℕ := {n : ℕ | Even n}
    have hE := (ht E).mp (hall E)
    rcases hE with hfin | hunivE
    · have hinf : E.Infinite := by
        refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k)
          (fun a b h => by dsimp only at h; omega) (fun k => ⟨k, by omega⟩)
      exact hinf hfin
    · have h1 : (1 : ℕ) ∈ E := hunivE.symm ▸ mem_univ 1
      rcases h1 with ⟨k, hk⟩
      omega
  · intro X t
    letI : TopologicalSpace X := t
    let t' : TopologicalSpace (Option X) :=
      { IsOpen := fun U => U = univ ∨ (none ∉ U ∧ IsOpen (Option.some ⁻¹' U))
        isOpen_univ := Or.inl rfl
        isOpen_inter := fun U V hU hV => by
          rcases hU with rfl | ⟨hUn, hUo⟩
          · simpa using hV
          · rcases hV with rfl | ⟨hVn, hVo⟩
            · simpa using Or.inr ⟨hUn, hUo⟩
            · exact Or.inr ⟨fun h => hUn h.1, hUo.inter hVo⟩
        isOpen_sUnion := fun S hS => by
          by_cases hunivS : univ ∈ S
          · left
            exact eq_univ_of_univ_subset (subset_sUnion_of_mem hunivS)
          · right
            refine ⟨?_, ?_⟩
            · rintro ⟨U, hUS, hnoneU⟩
              rcases hS U hUS with rfl | ⟨hUn, _⟩
              · exact hunivS hUS
              · exact hUn hnoneU
            · rw [preimage_sUnion]
              refine isOpen_biUnion fun U hUS => ?_
              rcases hS U hUS with rfl | ⟨_, hUo⟩
              · exact absurd hUS hunivS
              · exact hUo }
    refine ⟨t',fun A => ?_⟩
    letI : TopologicalSpace (Option X) := t'
    by_cases hn : none ∈ A
    · refine iff_of_true ?_ (Or.inl hn)
      rw [isCompact_iff_finite_subcover]
      intro ι U hu hc
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hn)
      have e : U i = univ := (hu i).resolve_right (fun h => h.1 hi)
      exact ⟨{i},by simp [e]⟩
    have he : Topology.IsOpenEmbedding (Option.some : X → Option X) := by
      refine .of_continuous_injective_isOpenMap (continuous_def.2 ?_) (Option.some_injective X) ?_
      · intro U hU
        rcases hU with rfl|h
        · simp
        · exact h.2
      · intro U hU
        right
        exact ⟨by simp,by rwa [preimage_image_eq _ (Option.some_injective X)]⟩
    have e : Option.some '' (Option.some ⁻¹' A) = A := by
      ext x
      cases x <;> simp [hn]
    rw [or_iff_right hn,he.isEmbedding.isCompact_iff,e]
