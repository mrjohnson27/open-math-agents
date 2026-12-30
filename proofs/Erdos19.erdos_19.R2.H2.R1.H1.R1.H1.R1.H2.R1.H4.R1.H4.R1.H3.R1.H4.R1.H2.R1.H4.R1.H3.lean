import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1

/-! Proof of H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3 (Univ12 with two degree-1 vertices). -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1


namespace E19K7Core

open E19NineStar

abbrev Pt := Fin 12
abbrev Blk := Finset Pt
abbrev Spc := Finset Blk
abbrev Col7 := Fin 7

abbrev TriplesLocal (M : Spc) : Spc := M.filter fun a => 3 ≤ a.card
abbrev PairsLocal (M : Spc) : Spc := M.filter fun a => a.card = 2

lemma pair_other {e : Blk} (h2 : e.card = 2) {x : Pt} (hx : x ∈ e) :
    ∃ y : Pt, y ≠ x ∧ e = {x, y} := by
  have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hx, h2]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hy' : y ∈ e.erase x := hy ▸ mem_singleton_self y
  refine ⟨y, (mem_erase.mp hy').1, ?_⟩
  ext v
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hv
    by_cases hvx : v = x
    · exact Or.inl hvx
    · right
      have : v ∈ e.erase x := mem_erase.mpr ⟨hvx, hv⟩
      rw [hy] at this
      exact mem_singleton.mp this
  · rintro (rfl | rfl)
    · exact hx
    · exact (mem_erase.mp hy').2

lemma pair_comm (u v : Pt) : ({u, v} : Blk) = {v, u} := by
  ext w; simp [or_comm]

lemma triples_complete {T : Spc} (hT : Packing T) :
    TriplesLocal (complete T) = T := by
  ext a
  simp only [TriplesLocal, complete, mem_filter, mem_union]
  constructor
  · rintro ⟨ha | ha, h3⟩
    · exact ha
    · have h2 := (mem_powersetCard.mp ha.1).2
      omega
  · intro ha
    exact ⟨Or.inl ha, by rw [Packing.size hT a ha]⟩

lemma mem_pairs_complete {T : Spc} (hT : Packing T) {u v : Pt} (huv : u ≠ v) :
    ({u, v} : Blk) ∈ PairsLocal (complete T) ↔ ∀ t ∈ T, ¬ (u ∈ t ∧ v ∈ t) := by
  simp only [PairsLocal, complete, mem_filter, mem_union]
  constructor
  · rintro ⟨hTmem | ⟨_, hmiss⟩, _⟩
    · have := Packing.size hT {u, v} hTmem
      rw [card_pair huv] at this
      omega
    · intro t ht ⟨hut, hvt⟩
      have hsubt : ({u, v} : Blk) ⊆ t := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      exact hmiss t ht hsubt
  · intro hmiss
    refine ⟨Or.inr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair huv⟩, ?_⟩, card_pair huv⟩
    intro t ht hsub
    exact hmiss t ht ⟨hsub (mem_insert_self u {v}), hsub (mem_insert_of_mem (mem_singleton_self v))⟩

lemma complete_size {T : Spc} (hT : Packing T) : ∀ a ∈ complete T, 2 ≤ a.card := by
  intro a ha
  rcases mem_union.mp ha with haT | haP
  · rw [Packing.size hT a haT]; omega
  · rw [(mem_powersetCard.mp (mem_filter.mp haP).1).2]

lemma complete_upper {T : Spc} (hT : Packing T) : ∀ a ∈ complete T, a.card ≤ 3 := by
  intro a ha
  rcases mem_union.mp ha with haT | haP
  · rw [Packing.size hT a haT]
  · rw [(mem_powersetCard.mp (mem_filter.mp haP).1).2]; omega

lemma complete_linear {T : Spc} (hT : Packing T) :
    ∀ a ∈ complete T, ∀ b ∈ complete T, a ≠ b → (a ∩ b).card ≤ 1 := by
  intro a ha b hb hne
  rcases mem_union.mp ha with haT | haP <;> rcases mem_union.mp hb with hbT | hbP
  · exact Packing.linear hT a haT b hbT hne
  · obtain ⟨hp1, hmiss⟩ := mem_filter.mp hbP
    have hcard : b.card = 2 := (mem_powersetCard.mp hp1).2
    by_contra! h2
    have heq : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hmiss a haT (heq ▸ inter_subset_left)
  · obtain ⟨hp1, hmiss⟩ := mem_filter.mp haP
    have hcard : a.card = 2 := (mem_powersetCard.mp hp1).2
    by_contra! h2
    have heq : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hmiss b hbT (heq ▸ inter_subset_right)
  · have hca : a.card = 2 := (mem_powersetCard.mp (mem_filter.mp haP).1).2
    have hcb : b.card = 2 := (mem_powersetCard.mp (mem_filter.mp hbP).1).2
    by_contra! h2
    have h1 : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2' : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (h1.symm.trans h2')

lemma complete_cover {T : Spc} :
    ∀ u v : Pt, u ≠ v → ∃ a ∈ complete T, u ∈ a ∧ v ∈ a := by
  intro u v huv
  by_cases hex : ∃ t ∈ T, ({u, v} : Blk) ⊆ t
  · obtain ⟨t, ht, hsub⟩ := hex
    exact ⟨t, mem_union_left _ ht, hsub (by simp), hsub (by simp)⟩
  · push Not at hex
    refine ⟨{u, v}, mem_union_right _ (mem_filter.mpr ⟨?_, hex⟩), by simp, by simp⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair huv⟩

lemma pair_deg_complete {T : Spc} (hT : Packing T) (v : Pt) :
    d (PairsLocal (complete T)) v + 2 * d T v = 11 := by
  have h := pair_degree_eq (complete_size hT) (complete_linear hT) complete_cover (complete_upper hT) v
  have ht : TriplesLocal (complete T) = T := triples_complete hT
  simpa only [PairsLocal, TriplesLocal, ht] using h

/-- Compatibility of a 7-color matching family `N : Col7 → Spc` with a proper 7-coloring `c` of `T`. -/
structure Compat7 (T : Spc) (c : ↑T → Col7) (N : Col7 → Spc) : Prop where
  sub : ∀ i, N i ⊆ PairsLocal (complete T)
  match_ : ∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b
  avoid : ∀ A : ↑T, ∀ e ∈ N (c A), Disjoint A.1 e
  disj : ∀ i j, i ≠ j → Disjoint (N i) (N j)

abbrev usedEdges (N : Col7 → Spc) : Spc := (univ : Finset Col7).biUnion N
abbrev degN (N : Col7 → Spc) (v : Pt) : ℕ := d (usedEdges N) v

/-- Bridge from `Compat7` with `degN N x ≥ 4` and `∀ y, d T y = 2 → degN N y ≥ 3`
to `SaturatedRecovery T` (using the star-forest theorem on `B₇ ⊆ {x} ∪ H`). -/
theorem recovery_of_compat7 {T : Spc} (hT : Packing T) {x : Pt} (hx : d T x = 1)
    (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Col7} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Col7 → Spc} (hN : Compat7 T c N)
    (hdx : 4 ≤ degN N x) (hdR : ∀ y : Pt, d T y = 2 → 3 ≤ degN N y) :
    SaturatedRecovery T := by
  have htrip : TriplesLocal (complete T) = T := triples_complete hT
  have htrip_mem : ∀ a, a ∈ TriplesLocal (complete T) → a ∈ T := fun a ha => htrip ▸ ha
  let c' : ↑(TriplesLocal (complete T)) → Col7 := fun A => c ⟨A.1, htrip_mem A.1 A.2⟩
  have hc' : ∀ A B : ↑(TriplesLocal (complete T)), A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B := by
    intro A B hne hmeet
    exact hc ⟨A.1, htrip_mem A.1 A.2⟩ ⟨B.1, htrip_mem B.1 B.2⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
  let P := PairsLocal (complete T)
  let U := usedEdges N
  let E := P \ U
  have hU_sub : U ⊆ P := fun e he => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact hN.sub i hi
  have hsplit : ∀ v : Pt, d E v + degN N v = d P v := fun v => by
    have hsub : U.filter (fun e => v ∈ e) ⊆ P.filter (fun e => v ∈ e) :=
      filter_subset_filter _ hU_sub
    have h := card_sdiff_add_card_eq_card hsub
    have heq : (P.filter fun e => v ∈ e) \ (U.filter fun e => v ∈ e) = E.filter (fun e => v ∈ e) := by
      ext e; simp only [E, mem_sdiff, mem_filter]; tauto
    rw [heq] at h
    exact h
  have hdE_le5 : ∀ v : Pt, d E v ≤ 5 := by
    intro v
    have hsp := hsplit v
    have hpd := pair_deg_complete hT v
    change d P v + 2 * d T v = 11 at hpd
    by_cases hvx : v = x
    · subst hvx; omega
    · have hge1 := Packing.full hT v
      have hne1 : d T v ≠ 1 := fun h => hvx (huniq v h)
      by_cases hv2 : d T v = 2
      · have := hdR v hv2; omega
      · omega
  have hdE_R_lt5 : ∀ v : Pt, d T v = 2 → d E v ≤ 4 := by
    intro v hv2
    have hsp := hsplit v
    have hpd := pair_deg_complete hT v
    change d P v + 2 * d T v = 11 at hpd
    have := hdR v hv2
    omega
  refine ⟨7, by decide, c', N, hc', hN.sub, hN.match_, ?_, hN.disj, ?_, ?_⟩
  · intro A e he
    exact hN.avoid ⟨A.1, htrip_mem A.1 A.2⟩ e he
  · intro v
    change d E v ≤ 12 - 7
    have := hdE_le5 v; omega
  · intro W hW hWne
    -- Every hard edge inside W ⊆ B₇ must contain x!
    have hhard_has_x : ∀ e ∈ E,
        2 + ∑ v ∈ e, d T v ≤ 7 → e ⊆ W → x ∈ e := by
      intro e heE hhard heW
      have heP : e ∈ P := (mem_sdiff.mp heE).1
      have he2 : e.card = 2 := (mem_filter.mp heP).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < e.card)
      obtain ⟨v, hvu, heq⟩ := pair_other he2 hu
      by_contra hxe
      have hux : u ≠ x := fun h => hxe (heq ▸ by simp [h])
      have hvx : v ≠ x := fun h => hxe (heq ▸ by simp [h])
      have huW : u ∈ W := heW (heq ▸ by simp)
      have hvW : v ∈ W := heW (heq ▸ by simp)
      have hu5 : d E u = 5 := (mem_filter.mp (hW huW)).2
      have hv5 : d E v = 5 := (mem_filter.mp (hW hvW)).2
      have hdu_ge3 : 3 ≤ d T u := by
        have h1 := Packing.full hT u
        have hne1 : d T u ≠ 1 := fun h => hux (huniq u h)
        have hne2 : d T u ≠ 2 := fun h => by have := hdE_R_lt5 u h; omega
        omega
      have hdv_ge3 : 3 ≤ d T v := by
        have h1 := Packing.full hT v
        have hne1 : d T v ≠ 1 := fun h => hvx (huniq v h)
        have hne2 : d T v ≠ 2 := fun h => by have := hdE_R_lt5 v h; omega
        omega
      rw [heq, sum_pair hvu.symm] at hhard
      omega
    by_cases hW1 : W.card ≤ 1
    · obtain ⟨w, hw⟩ := hWne
      refine ⟨w, hw, ?_⟩
      have hsub : (E.filter fun e => w ∈ e ∧ e ⊆ W ∧ 2 + ∑ v ∈ e, d T v ≤ 7) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heE, _, heW, _⟩ := mem_filter.mp he
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
        have := card_le_card heW
        omega
      change (E.filter fun e => w ∈ e ∧ e ⊆ W ∧ 2 + ∑ v ∈ e, d T v ≤ 7).card ≤ 1
      rw [hsub]; simp
    · have hne_ex : (W.erase x).Nonempty := by
        rw [← card_pos]
        by_cases hxW : x ∈ W
        · rw [card_erase_of_mem hxW]; omega
        · rw [erase_eq_of_notMem hxW]; omega
      obtain ⟨w, hw_ex⟩ := hne_ex
      have hwx : w ≠ x := (mem_erase.mp hw_ex).1
      have hwW : w ∈ W := (mem_erase.mp hw_ex).2
      refine ⟨w, hwW, ?_⟩
      have hsub : (E.filter fun e => w ∈ e ∧ e ⊆ W ∧ 2 + ∑ v ∈ e, d T v ≤ 7) ⊆ {{w, x}} := by
        intro e he
        obtain ⟨heE, hwe, heW, hhard⟩ := mem_filter.mp he
        have hxe := hhard_has_x e heE hhard heW
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
        have hsub2 : ({w, x} : Blk) ⊆ e := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have heq : ({w, x} : Blk) = e := eq_of_subset_of_card_le hsub2 (by rw [card_pair hwx, he2])
        exact mem_singleton.mpr heq.symm
      change (E.filter fun e => w ∈ e ∧ e ⊆ W ∧ 2 + ∑ v ∈ e, d T v ≤ 7).card ≤ 1
      exact (card_le_card hsub).trans (by simp)

/-- Defect-`d` Hall marriage theorem: if `∀ S ⊆ F, S.card + t ≤ F.card + (S.biUnion A).card`,
then there is a `t`-subset `K ⊆ F` and an injection `f : ι → α` on `K` with `f i ∈ A i`. -/
theorem hall_defect {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Inhabited α]
    (F : Finset ι) (A : ι → Finset α) (t : ℕ) (ht : t ≤ F.card)
    (hhall : ∀ S ⊆ F, S.card + t ≤ F.card + (S.biUnion A).card) :
    ∃ (K : Finset ι), K ⊆ F ∧ K.card = t ∧
      ∃ f : ι → α, Set.InjOn f (K : Set ι) ∧ ∀ i ∈ K, f i ∈ A i := by
  let d := F.card - t
  let A' : ↑F → Finset (α ⊕ Fin d) := fun i =>
    (A i.1).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr
  have hcond : ∀ s : Finset ↑F, s.card ≤ (s.biUnion A').card := by
    intro s
    let S : Finset ι := s.image Subtype.val
    have hSF : S ⊆ F := fun i hi => by obtain ⟨a, _, rfl⟩ := mem_image.mp hi; exact a.2
    have hScard : S.card = s.card := card_image_of_injective _ Subtype.val_injective
    by_cases hse : s = ∅
    · subst hse; simp
    · have hsne : s.Nonempty := nonempty_iff_ne_empty.mpr hse
      have heq : s.biUnion A' =
          (S.biUnion A).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr := by
        ext z
        simp only [mem_biUnion, A', S, mem_union, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, his, ⟨a, ha, rfl⟩ | ⟨k, rfl⟩⟩
          · exact Or.inl ⟨a, ⟨i.1, ⟨i, his, rfl⟩, ha⟩, rfl⟩
          · exact Or.inr ⟨k, rfl⟩
        · rintro (⟨a, ⟨j, ⟨i, his, rfl⟩, ha⟩, rfl⟩ | ⟨k, rfl⟩)
          · exact ⟨i, his, Or.inl ⟨a, ha, rfl⟩⟩
          · obtain ⟨i, his⟩ := hsne
            exact ⟨i, his, Or.inr ⟨k, rfl⟩⟩
      rw [heq, card_union_of_disjoint]
      · rw [card_image_of_injective _ Sum.inl_injective,
          card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
        have := hhall S hSF
        omega
      · rw [disjoint_left]
        intro z hz1 hz2
        obtain ⟨a, _, rfl⟩ := mem_image.mp hz1
        obtain ⟨k, _, h⟩ := mem_image.mp hz2
        exact Sum.inl_ne_inr h.symm
  obtain ⟨g, hginj, hgam⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective A').mp hcond
  let K0 : Finset ↑F := univ.filter fun i => (g i).isLeft
  let K1 : Finset ↑F := univ.filter fun i => ¬ (g i).isLeft
  have hK1_le : K1.card ≤ d := by
    have hsub : K1.image g ⊆ (univ : Finset (Fin d)).image Sum.inr := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hnl := (mem_filter.mp hi).2
      cases hg : g i with
      | inl a => rw [hg] at hnl; simp at hnl
      | inr k => exact mem_image.mpr ⟨k, mem_univ _, rfl⟩
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ hginj, card_image_of_injective _ Sum.inr_injective,
      card_univ, Fintype.card_fin] at h1
    exact h1
  have hK0_ge : t ≤ K0.card := by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset ↑F)) (p := fun i => (g i).isLeft)
    change K0.card + K1.card = (univ : Finset ↑F).card at hsp
    rw [card_univ, Fintype.card_coe] at hsp
    omega
  obtain ⟨K', hK'K0, hK't⟩ := exists_subset_card_eq hK0_ge
  let K : Finset ι := K'.image Subtype.val
  have hKF : K ⊆ F := fun i hi => by obtain ⟨a, _, rfl⟩ := mem_image.mp hi; exact a.2
  have hKt : K.card = t := by rw [card_image_of_injective _ Subtype.val_injective, hK't]
  let f : ι → α := fun i =>
    if hi : i ∈ F then match g ⟨i, hi⟩ with | Sum.inl a => a | Sum.inr _ => default else default
  have hgl : ∀ i (hi : i ∈ K), g ⟨i, hKF hi⟩ = Sum.inl (f i) := fun i hi => by
    obtain ⟨a, haK', haeq⟩ := mem_image.mp hi
    have ha_eq : a = ⟨i, hKF hi⟩ := Subtype.ext haeq
    have hl : (g ⟨i, hKF hi⟩).isLeft := ha_eq ▸ (mem_filter.mp (hK'K0 haK')).2
    dsimp only [f]
    rw [dif_pos (hKF hi)]
    cases hg : g ⟨i, hKF hi⟩ with
    | inl v => simp
    | inr k => rw [hg] at hl; simp at hl
  refine ⟨K, hKF, hKt, f, ?_, ?_⟩
  · intro i hi j hj heq
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    have hgi : g ⟨i, hKF hi'⟩ = g ⟨j, hKF hj'⟩ := by rw [hgl i hi', hgl j hj', heq]
    exact congrArg Subtype.val (hginj hgi)
  · intro i hi
    have hmem : Sum.inl (f i) ∈ A' ⟨i, hKF hi⟩ := hgl i hi ▸ hgam ⟨i, hKF hi⟩
    rcases mem_union.mp hmem with h1 | h2
    · obtain ⟨a, ha, heq⟩ := mem_image.mp h1
      exact Sum.inl.inj heq ▸ ha
    · obtain ⟨k, _, heq⟩ := mem_image.mp h2
      exact absurd heq (Sum.inl_ne_inr.symm)

/-- Triples of color `i`. -/
abbrev colClass {T : Spc} (c : ↑T → Col7) (i : Col7) : Spc :=
  (T.attach.filter fun A => c A = i).image Subtype.val

/-- Vertices covered by triples of color `i`. -/
abbrev covV {T : Spc} (c : ↑T → Col7) (i : Col7) : Blk :=
  (colClass c i).biUnion id

/-- Vertices uncovered by triples of color `i`. -/
abbrev uncV {T : Spc} (c : ↑T → Col7) (i : Col7) : Blk :=
  univ \ covV c i

/-- Pair-neighbors of `v` in `complete T`. -/
abbrev pNbr (T : Spc) (v : Pt) : Blk :=
  univ.filter fun w => w ≠ v ∧ ∀ t ∈ T, ¬ (v ∈ t ∧ w ∈ t)

/-- Free colors of `v` under `c`. -/
abbrev freeC {T : Spc} (c : ↑T → Col7) (v : Pt) : Finset Col7 :=
  univ.filter fun i => v ∈ uncV c i

lemma mem_colClass {T : Spc} {c : ↑T → Col7} {i : Col7} {t : Blk} :
    t ∈ colClass c i ↔ ∃ h : t ∈ T, c ⟨t, h⟩ = i := by
  simp only [colClass, mem_image, mem_filter, mem_attach, true_and]
  constructor
  · rintro ⟨⟨a, ha⟩, hci, rfl⟩; exact ⟨ha, hci⟩
  · rintro ⟨ht, hci⟩; exact ⟨⟨t, ht⟩, hci, rfl⟩

lemma card_colClass {T : Spc} (c : ↑T → Col7) (i : Col7) :
    (colClass c i).card = (T.attach.filter fun A => c A = i).card :=
  card_image_of_injective _ Subtype.val_injective

lemma mem_covV {T : Spc} {c : ↑T → Col7} {i : Col7} {v : Pt} :
    v ∈ covV c i ↔ ∃ A : ↑T, c A = i ∧ v ∈ A.1 := by
  simp only [covV, mem_biUnion, id_eq, mem_colClass]
  constructor
  · rintro ⟨t, ⟨ht, hci⟩, hvt⟩; exact ⟨⟨t, ht⟩, hci, hvt⟩
  · rintro ⟨⟨t, ht⟩, hci, hvt⟩; exact ⟨t, ⟨ht, hci⟩, hvt⟩

lemma mem_uncV {T : Spc} {c : ↑T → Col7} {i : Col7} {v : Pt} :
    v ∈ uncV c i ↔ ∀ A : ↑T, c A = i → v ∉ A.1 := by
  simp [uncV, mem_sdiff]

lemma card_covV_le {T : Spc} (hT : Packing T) (c : ↑T → Col7) (i : Col7) :
    (covV c i).card ≤ 3 * (colClass c i).card := by
  calc
    (covV c i).card ≤ ∑ t ∈ colClass c i, t.card := card_biUnion_le
    _ = ∑ _t ∈ colClass c i, 3 := sum_congr rfl fun t ht =>
          Packing.size hT t (mem_colClass.mp ht).1
    _ = 3 * (colClass c i).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma card_uncV_ge6 {T : Spc} (hT : Packing T) {c : ↑T → Col7} {i : Col7}
    (h2 : (colClass c i).card ≤ 2) : 6 ≤ (uncV c i).card := by
  have h1 := card_covV_le hT c i
  rw [uncV, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

lemma card_uncV_ge9 {T : Spc} (hT : Packing T) {c : ↑T → Col7} {i : Col7}
    (h1 : (colClass c i).card ≤ 1) : 9 ≤ (uncV c i).card := by
  have h := card_covV_le hT c i
  rw [uncV, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

/-- Linearity bound: for any `i ≠ j` with `|colClass c i| ≤ 2` and `|colClass c j| ≤ 2`,
`|covV c i ∩ covV c j| ≤ 4`, hence `8 ≤ |uncV c i ∪ uncV c j|`. -/
lemma card_uncV_union2_ge8 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {i j : Col7} (hij : i ≠ j)
    (hi : (colClass c i).card ≤ 2) (hj : (colClass c j).card ≤ 2) :
    8 ≤ (uncV c i ∪ uncV c j).card := by
  have hinter : (covV c i ∩ covV c j).card ≤ 4 := by
    have hsub : covV c i ∩ covV c j ⊆
        (colClass c i ×ˢ colClass c j).biUnion fun p => p.1 ∩ p.2 := by
      intro v hv
      obtain ⟨hvi, hvj⟩ := mem_inter.mp hv
      obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hvi
      obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hvj
      exact mem_biUnion.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, mem_inter.mpr ⟨hva, hvb⟩⟩
    calc
      (covV c i ∩ covV c j).card
          ≤ ((colClass c i ×ˢ colClass c j).biUnion fun p => p.1 ∩ p.2).card := card_le_card hsub
      _ ≤ ∑ p ∈ colClass c i ×ˢ colClass c j, (p.1 ∩ p.2).card := card_biUnion_le
      _ ≤ ∑ _p ∈ colClass c i ×ˢ colClass c j, 1 := by
            apply sum_le_sum
            intro p hp
            obtain ⟨h1, h2⟩ := mem_product.mp hp
            obtain ⟨haT, hca⟩ := mem_colClass.mp h1
            obtain ⟨hbT, hcb⟩ := mem_colClass.mp h2
            have hab : p.1 ≠ p.2 := by
              intro heq
              have hsubeq : (⟨p.1, haT⟩ : ↑T) = ⟨p.2, hbT⟩ := Subtype.ext heq
              exact hij (hca.symm.trans ((congrArg c hsubeq).trans hcb))
            exact Packing.linear hT p.1 haT p.2 hbT hab
      _ = (colClass c i).card * (colClass c j).card := by
            rw [sum_const, smul_eq_mul, mul_one, card_product]
      _ ≤ 2 * 2 := Nat.mul_le_mul hi hj
  have hcomp : univ \ (covV c i ∩ covV c j) = uncV c i ∪ uncV c j := by
    ext v; simp only [uncV, mem_sdiff, mem_univ, true_and, mem_inter, mem_union]; tauto
  rw [← hcomp, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

/-- Linearity bound for 4 distinct paired colors: at most 2 vertices are covered in all 4 colors,
so `10 ≤ |(C.biUnion (uncV c))|`. -/
lemma card_uncV_union4_ge10 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {C : Finset Col7} (hC4 : C.card = 4) (hpair : ∀ i ∈ C, (colClass c i).card ≤ 2) :
    10 ≤ (C.biUnion (uncV c)).card := by
  let W : Blk := univ.filter fun v => ∀ i ∈ C, v ∈ covV c i
  have hcomp : univ \ W = C.biUnion (uncV c) := by
    ext v
    simp only [W, uncV, mem_sdiff, mem_univ, true_and, mem_filter, mem_biUnion]
    push Not
    rfl
  suffices hW2 : W.card ≤ 2 by
    rw [← hcomp, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  by_contra! hW3
  obtain ⟨S, hSW, hS3⟩ := exists_subset_card_eq hW3
  -- For each color i ∈ C, ≤ 2 triples cover all 3 points of S, so by pigeonhole some triple in colClass c i
  -- contains ≥ 2 points of S, yielding an injective map C → S.powersetCard 2 (card 3), impossible since 4 > 3!
  have hex : ∀ i ∈ C, ∃ p ∈ S.powersetCard 2, ∃ t ∈ colClass c i, p ⊆ t := by
    intro i hi
    have hcovS : S ⊆ (colClass c i).biUnion fun t => t ∩ S := by
      intro v hv
      have hvi : v ∈ covV c i := (mem_filter.mp (hSW hv)).2 i hi
      obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hvi
      exact mem_biUnion.mpr ⟨t, ht, mem_inter.mpr ⟨hvt, hv⟩⟩
    have hsum : 3 ≤ ∑ t ∈ colClass c i, (t ∩ S).card := by
      have h3 : S.card = 3 := hS3
      rw [← h3]
      exact (card_le_card hcovS).trans card_biUnion_le
    have hgt1 : ∃ t ∈ colClass c i, 2 ≤ (t ∩ S).card := by
      by_contra! hall
      have hle : ∑ t ∈ colClass c i, (t ∩ S).card ≤ ∑ _t ∈ colClass c i, 1 :=
        sum_le_sum fun t ht => Nat.le_of_lt_succ (hall t ht)
      rw [sum_const, smul_eq_mul, mul_one] at hle
      have := hpair i hi
      omega
    obtain ⟨t, ht, h2⟩ := hgt1
    obtain ⟨p, hp, hp2⟩ := exists_subset_card_eq h2
    exact ⟨p, mem_powersetCard.mpr ⟨hp.trans inter_subset_right, hp2⟩, t, ht, hp.trans inter_subset_left⟩
  choose f hfP ht ht_col hsub using hex
  have hinj : Set.InjOn (fun i => if hi : i ∈ C then f i hi else ∅) (C : Set Col7) := by
    intro i hi j hj heq
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    simp only [dif_pos hi', dif_pos hj'] at heq
    by_contra hij
    obtain ⟨haT, hca⟩ := mem_colClass.mp (ht_col i hi')
    obtain ⟨hbT, hcb⟩ := mem_colClass.mp (ht_col j hj')
    have hne : ht i hi' ≠ ht j hj' := by
      intro heqt
      exact hij (hca.symm.trans ((congrArg c (Subtype.ext heqt)).trans hcb))
    have hp_sub : f i hi' ⊆ ht i hi' ∩ ht j hj' :=
      subset_inter (hsub i hi') (heq ▸ hsub j hj')
    have h2 : 2 ≤ (ht i hi' ∩ ht j hj').card := by
      have := card_le_card hp_sub
      rwa [(mem_powersetCard.mp (hfP i hi')).2] at this
    have := Packing.linear hT (ht i hi') haT (ht j hj') hbT hne
    omega
  have hsubP : C.image (fun i => if hi : i ∈ C then f i hi else ∅) ⊆ S.powersetCard 2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    rw [dif_pos hi]
    exact hfP i hi
  have hc := card_le_card hsubP
  rw [card_image_of_injOn hinj, card_powersetCard, hS3, hC4] at hc
  norm_num at hc

lemma card_freeC {T : Spc} {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) (v : Pt) :
    (freeC c v).card + d T v = 7 := by
  have hcov_card : (univ.filter fun i : Col7 => v ∈ covV c i).card = d T v := by
    have heq : (univ.filter fun i : Col7 => v ∈ covV c i) =
        (T.attach.filter fun A => v ∈ A.1).image c := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_covV, mem_image, mem_attach]
      constructor
      · rintro ⟨A, rfl, hv⟩; exact ⟨A, hv, rfl⟩
      · rintro ⟨A, hv, rfl⟩; exact ⟨A, rfl, hv⟩
    rw [heq, card_image_of_injOn]
    · have h1 : (T.attach.filter fun A => v ∈ A.1).card = ((T.attach.filter fun A => v ∈ A.1).image Subtype.val).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
      rw [h1]
      congr 1; ext t
      simp only [mem_image, mem_filter, mem_attach, true_and]
      exact ⟨by rintro ⟨⟨a, ha⟩, hva, rfl⟩; exact ⟨ha, hva⟩, fun ⟨ht, hvt⟩ => ⟨⟨t, ht⟩, hvt, rfl⟩⟩
    · intro A hA B hB heqc
      have hA' := (mem_filter.mp (Finset.mem_coe.mp hA)).2
      have hB' := (mem_filter.mp (Finset.mem_coe.mp hB)).2
      by_contra hne
      exact hc A B hne ⟨v, mem_inter.mpr ⟨hA', hB'⟩⟩ heqc
  have hsp := card_filter_add_card_filter_not (s := (univ : Finset Col7)) (p := fun i => v ∈ uncV c i)
  have hnot : (univ.filter fun i : Col7 => ¬ v ∈ uncV c i) = univ.filter fun i : Col7 => v ∈ covV c i := by
    ext i; simp [uncV]
  rw [hnot, hcov_card, card_univ, Fintype.card_fin] at hsp
  exact hsp

lemma card_pNbr {T : Spc} (hT : Packing T) (v : Pt) :
    (pNbr T v).card + 2 * d T v = 11 := by
  have heq : (pNbr T v).card = d (PairsLocal (complete T)) v := by
    let f : Pt → Blk := fun w => {v, w}
    have hinj : Set.InjOn f (pNbr T v : Set Pt) := by
      intro w1 hw1 w2 hw2 hfeq
      have h1 : w1 ≠ v := (mem_filter.mp (Finset.mem_coe.mp hw1)).2.1
      have h2 : w2 ≠ v := (mem_filter.mp (Finset.mem_coe.mp hw2)).2.1
      have hfeq' : ({v, w1} : Blk) = {v, w2} := hfeq
      have hmem : w1 ∈ ({v, w2} : Blk) := hfeq' ▸ mem_insert_of_mem (mem_singleton_self w1)
      rcases mem_insert.mp hmem with h | h
      · exact (h1 h).elim
      · exact mem_singleton.mp h
    have himg : (pNbr T v).image f = (PairsLocal (complete T)).filter fun e => v ∈ e := by
      ext e
      simp only [mem_image, mem_filter, pNbr, mem_univ, true_and, f]
      constructor
      · rintro ⟨w, ⟨hwv, hmiss⟩, rfl⟩
        have hP := (mem_pairs_complete hT hwv.symm).mpr hmiss
        exact ⟨mem_filter.mp hP, mem_insert_self v {w}⟩
      · rintro ⟨heP, hve⟩
        have heP' : e ∈ PairsLocal (complete T) := mem_filter.mpr heP
        obtain ⟨w, hwv, rfl⟩ := pair_other heP.2 hve
        exact ⟨w, ⟨hwv, (mem_pairs_complete hT hwv.symm).mp heP'⟩, rfl⟩
    rw [← card_image_of_injOn hinj, himg]
  rw [heq]
  exact pair_deg_complete hT v

/-- Empty `Compat7`. -/
lemma compat7_empty {T : Spc} (c : ↑T → Col7) : Compat7 T c (fun _ => ∅) :=
  ⟨fun _ => empty_subset _, fun _ _ ha => (notMem_empty _ ha).elim,
   fun _ _ he => (notMem_empty _ he).elim, fun _ _ _ => disjoint_empty_left _⟩

/-- Vertices already matched in color `i` of `N`. -/
abbrev usedV (N : Col7 → Spc) (i : Col7) : Blk := (N i).biUnion id

/-- Insert one edge `{u, v}` into color `i` of `N`. -/
def addEdge (N : Col7 → Spc) (i : Col7) (u v : Pt) : Col7 → Spc :=
  fun j => if j = i then insert ({u, v} : Blk) (N i) else N j

lemma compat7_addEdge {T : Spc} (hT : Packing T) {c : ↑T → Col7} {N : Col7 → Spc}
    (hN : Compat7 T c N) {i : Col7} {u v : Pt}
    (huv : u ≠ v) (hp : v ∈ pNbr T u)
    (huU : u ∈ uncV c i) (hvU : v ∈ uncV c i)
    (huM : u ∉ usedV N i) (hvM : v ∉ usedV N i)
    (hnew : ({u, v} : Blk) ∉ usedEdges N) :
    Compat7 T c (addEdge N i u v) := by
  have heP : ({u, v} : Blk) ∈ PairsLocal (complete T) :=
    (mem_pairs_complete hT huv).mpr (mem_filter.mp hp).2.2
  have hdisj_Ni : ∀ b ∈ N i, Disjoint ({u, v} : Blk) b := by
    intro b hb
    rw [disjoint_left]
    intro w hw hwb
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact huM (mem_biUnion.mpr ⟨b, hb, hwb⟩)
    · exact hvM (mem_biUnion.mpr ⟨b, hb, hwb⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [addEdge]
    split_ifs with hji
    · exact insert_subset heP (hN.sub i)
    · exact hN.sub j
  · intro j a ha b hb hab
    dsimp only [addEdge] at ha hb
    split_ifs at ha hb with hji
    · rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hdisj_Ni b hb'
      · exact (hdisj_Ni a ha').symm
      · exact hN.match_ i a ha' b hb' hab
    · exact hN.match_ j a ha b hb hab
  · intro A e he
    dsimp only [addEdge] at he
    split_ifs at he with hci
    · rcases mem_insert.mp he with rfl | he'
      · rw [disjoint_right]
        intro w hw hwA
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_uncV.mp huU A hci hwA
        · exact mem_uncV.mp hvU A hci hwA
      · exact hN.avoid A e (hci.symm ▸ he')
    · exact hN.avoid A e he
  · intro j1 j2 hne
    dsimp only [addEdge]
    split_ifs with h1 h2 h3
    · exact (hne (h1.trans h2.symm)).elim
    · rw [disjoint_insert_left]
      exact ⟨fun h => hnew (mem_biUnion.mpr ⟨j2, mem_univ _, h⟩), hN.disj i j2 (h1 ▸ hne)⟩
    · rw [disjoint_insert_right]
      exact ⟨fun h => hnew (mem_biUnion.mpr ⟨j1, mem_univ _, h⟩), hN.disj j1 i (by intro heq; exact hne (heq.trans h3.symm))⟩
    · exact hN.disj j1 j2 hne

lemma usedEdges_addEdge (N : Col7 → Spc) (i : Col7) (u v : Pt) :
    usedEdges (addEdge N i u v) = insert ({u, v} : Blk) (usedEdges N) := by
  ext e
  simp only [usedEdges, addEdge, mem_biUnion, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with hji
    · rcases mem_insert.mp hj with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr ⟨i, h'⟩
    · exact Or.inr ⟨j, hj⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨i, by simp⟩
    · refine ⟨j, ?_⟩
      split_ifs with hji
      · exact mem_insert_of_mem (hji ▸ hj)
      · exact hj

lemma degN_addEdge_le (N : Col7 → Spc) (i : Col7) (u v w : Pt) :
    degN N w ≤ degN (addEdge N i u v) w := by
  unfold degN d
  rw [usedEdges_addEdge]
  exact card_le_card (filter_subset_filter _ (subset_insert _ _))

lemma degN_addEdge_inc (N : Col7 → Spc) (i : Col7) {u v : Pt}
    (hnew : ({u, v} : Blk) ∉ usedEdges N) :
    degN (addEdge N i u v) u = degN N u + 1 ∧ degN (addEdge N i u v) v = degN N v + 1 := by
  constructor <;> {
    unfold degN d
    rw [usedEdges_addEdge, filter_insert]
    simp only [mem_insert, mem_singleton, true_or, or_true, ↓reduceIte]
    rw [card_insert_of_notMem (fun h => hnew (mem_filter.mp h).1)]
  }

/-- Insert a star `{{u, f i} | i ∈ K}` into `N` across colors `K`. -/
def addStar (N : Col7 → Spc) (u : Pt) (K : Finset Col7) (f : Col7 → Pt) : Col7 → Spc :=
  fun i => if i ∈ K then insert ({u, f i} : Blk) (N i) else N i

lemma compat7_addStar {T : Spc} (hT : Packing T) {c : ↑T → Col7} {N : Col7 → Spc}
    (hN : Compat7 T c N) {u : Pt} {K : Finset Col7} {f : Col7 → Pt}
    (hinj : Set.InjOn f (K : Set Col7))
    (hp : ∀ i ∈ K, f i ∈ pNbr T u)
    (huU : ∀ i ∈ K, u ∈ uncV c i) (hfU : ∀ i ∈ K, f i ∈ uncV c i)
    (huM : ∀ i ∈ K, u ∉ usedV N i) (hfM : ∀ i ∈ K, f i ∉ usedV N i)
    (hnew : ∀ i ∈ K, ({u, f i} : Blk) ∉ usedEdges N) :
    Compat7 T c (addStar N u K f) := by
  have hfne : ∀ i ∈ K, u ≠ f i := fun i hi => (mem_filter.mp (hp i hi)).2.1.symm
  have heP : ∀ i ∈ K, ({u, f i} : Blk) ∈ PairsLocal (complete T) := fun i hi =>
    (mem_pairs_complete hT (hfne i hi)).mpr (mem_filter.mp (hp i hi)).2.2
  have hdisj_Ni : ∀ i ∈ K, ∀ b ∈ N i, Disjoint ({u, f i} : Blk) b := by
    intro i hi b hb
    rw [disjoint_left]
    intro w hw hwb
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact huM i hi (mem_biUnion.mpr ⟨b, hb, hwb⟩)
    · exact hfM i hi (mem_biUnion.mpr ⟨b, hb, hwb⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [addStar]
    split_ifs with hi
    · exact insert_subset (heP i hi) (hN.sub i)
    · exact hN.sub i
  · intro i a ha b hb hab
    dsimp only [addStar] at ha hb
    split_ifs at ha hb with hi
    · rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hdisj_Ni i hi b hb'
      · exact (hdisj_Ni i hi a ha').symm
      · exact hN.match_ i a ha' b hb' hab
    · exact hN.match_ i a ha b hb hab
  · intro A e he
    dsimp only [addStar] at he
    split_ifs at he with hi
    · rcases mem_insert.mp he with rfl | he'
      · rw [disjoint_right]
        intro w hw hwA
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_uncV.mp (huU (c A) hi) A rfl hwA
        · exact mem_uncV.mp (hfU (c A) hi) A rfl hwA
      · exact hN.avoid A e he'
    · exact hN.avoid A e he
  · intro i j hij
    dsimp only [addStar]
    split_ifs with hi hj hj2
    · rw [disjoint_insert_left, disjoint_insert_right]
      refine ⟨?_, ?_, hN.disj i j hij⟩
      · intro h
        rcases mem_insert.mp h with heq | hmem
        · have hfi : f i ∈ ({u, f j} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hfi with he1 | he2
          · exact hfne i hi he1.symm
          · exact hij (hinj hi hj (mem_singleton.mp he2))
        · exact hnew i hi (mem_biUnion.mpr ⟨j, mem_univ _, hmem⟩)
      · exact fun h => hnew j hj (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
    · rw [disjoint_insert_left]
      exact ⟨fun h => hnew i hi (mem_biUnion.mpr ⟨j, mem_univ _, h⟩), hN.disj i j hij⟩
    · rw [disjoint_insert_right]
      exact ⟨fun h => hnew j hj2 (mem_biUnion.mpr ⟨i, mem_univ _, h⟩), hN.disj i j hij⟩
    · exact hN.disj i j hij

lemma degN_addStar_le (N : Col7 → Spc) (u : Pt) (K : Finset Col7) (f : Col7 → Pt) (w : Pt) :
    degN N w ≤ degN (addStar N u K f) w := by
  unfold degN d
  apply card_le_card
  apply filter_subset_filter
  intro e he
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
  refine mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
  dsimp only [addStar]
  split_ifs
  · exact mem_insert_of_mem hi
  · exact hi

lemma degN_addStar_u (N : Col7 → Spc) {u : Pt} {K : Finset Col7} {f : Col7 → Pt}
    (hinj : Set.InjOn f (K : Set Col7))
    (hfne : ∀ i ∈ K, u ≠ f i)
    (hnew : ∀ i ∈ K, ({u, f i} : Blk) ∉ usedEdges N) :
    degN (addStar N u K f) u = degN N u + K.card := by
  have heq : (usedEdges (addStar N u K f)).filter (fun e => u ∈ e) =
      (usedEdges N).filter (fun e => u ∈ e) ∪ K.image (fun i => ({u, f i} : Blk)) := by
    ext e
    simp only [usedEdges, addStar, mem_filter, mem_biUnion, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro ⟨⟨i, hi⟩, hue⟩
      split_ifs at hi with hiK
      · rcases mem_insert.mp hi with rfl | hi'
        · exact Or.inr ⟨i, hiK, rfl⟩
        · exact Or.inl ⟨⟨i, hi'⟩, hue⟩
      · exact Or.inl ⟨⟨i, hi⟩, hue⟩
    · rintro (⟨⟨i, hi⟩, hue⟩ | ⟨i, hiK, rfl⟩)
      · refine ⟨⟨i, ?_⟩, hue⟩
        split_ifs
        · exact mem_insert_of_mem hi
        · exact hi
      · exact ⟨⟨i, by simp [hiK]⟩, by simp⟩
  unfold degN d
  rw [heq, card_union_of_disjoint]
  · rw [card_image_of_injOn]
    intro i hi j hj heq2
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    have heq2' : ({u, f i} : Blk) = {u, f j} := heq2
    have hfi : f i ∈ ({u, f j} : Blk) := heq2' ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp hfi with h1 | h2
    · exact (hfne i hi' h1.symm).elim
    · exact hinj hi hj (mem_singleton.mp h2)
  · rw [disjoint_right]
    intro e he hmem
    obtain ⟨i, hiK, rfl⟩ := mem_image.mp he
    exact hnew i hiK (mem_filter.mp hmem).1

/-- Universal Step 4 Hall lemma for `x` in `F ⊆ freeC c x` (paired colors):
if `F.card = 6 - r2` (`1 ≤ r2 ≤ 3`), `B` is the excluded set of size `3 + r2` (`x ∈ B`),
and `used : Col7 → Blk` has `∑ i ∈ F, (used i).card ≤ 5 - r2`,
then `x` has a `(4 - r2)`-edge matching in `F` to `(uncV c i \ B) \ used i`. -/
theorem step4_hall_x {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {F : Finset Col7} {r2 : ℕ} (hr2_lo : 1 ≤ r2) (hr2_hi : r2 ≤ 3)
    (hFcard : F.card = 6 - r2)
    (hpair : ∀ i ∈ F, (colClass c i).card ≤ 2)
    {B : Blk} (hBcard : B.card ≤ 3 + r2)
    (used : Col7 → Blk) (hE : ∑ i ∈ F, (used i).card ≤ 5 - r2) :
    ∃ (K : Finset Col7), K ⊆ F ∧ K.card = 4 - r2 ∧
      ∃ f : Col7 → Pt, Set.InjOn f (K : Set Col7) ∧
        ∀ i ∈ K, f i ∈ (uncV c i \ B) \ used i := by
  let A : Col7 → Blk := fun i => (uncV c i \ B) \ used i
  apply hall_defect F A (4 - r2) (by omega)
  intro S hSF
  by_cases hS2 : S.card ≤ 2
  · omega
  by_contra! hbad
  -- Let U_A := S.biUnion A; we have U_A.card + 2 < S.card (since F.card - (4 - r2) = 2)
  have hA_le : (S.biUnion A).card + 3 ≤ S.card := by omega
  have hS_le : S.card ≤ 5 := by have := card_le_card hSF; omega
  have hES : ∑ i ∈ S, (used i).card ≤ 5 - r2 :=
    (sum_le_sum_of_subset hSF).trans hE
  by_cases hS3 : S.card = 3
  · -- S.card = 3, U_A = ∅, so for every i ∈ S, uncV c i \ B ⊆ used i
    have hA0 : S.biUnion A = ∅ := card_eq_zero.mp (by omega)
    have hsub_u : ∀ i ∈ S, uncV c i \ B ⊆ used i := by
      intro i hi v hv
      by_contra hvu
      have hvA : v ∈ S.biUnion A := mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hv, hvu⟩⟩
      rw [hA0] at hvA; exact notMem_empty v hvA
    -- For every pair i ≠ j in S: |(uncV c i ∪ uncV c j) \ B| ≥ 8 - (3 + r2) = 5 - r2
    have hpair_sum : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        5 - r2 ≤ (used i).card + (used j).card := by
      intro i hi j hj hij
      have h8 := card_uncV_union2_ge8 hT hij (hpair i (hSF hi)) (hpair j (hSF hj))
      have hsub : (uncV c i ∪ uncV c j) \ B ⊆ used i ∪ used j := by
        intro v hv
        obtain ⟨huv, hvB⟩ := mem_sdiff.mp hv
        rcases mem_union.mp huv with h1 | h2
        · exact mem_union_left _ (hsub_u i hi (mem_sdiff.mpr ⟨h1, hvB⟩))
        · exact mem_union_right _ (hsub_u j hj (mem_sdiff.mpr ⟨h2, hvB⟩))
      have h1 : 8 - (3 + r2) ≤ ((uncV c i ∪ uncV c j) \ B).card := by
        have := card_sdiff_add_card_inter (uncV c i ∪ uncV c j) B
        have := card_le_card (inter_subset_right : (uncV c i ∪ uncV c j) ∩ B ⊆ B)
        omega
      have h2 := (card_le_card hsub).trans (card_union_le _ _)
      omega
    obtain ⟨i1, i2, i3, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
    have hsum_eq : ∑ i ∈ S, (used i).card = (used i1).card + (used i2).card + (used i3).card := by
      rw [hSeq, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]; omega
    have p12 := hpair_sum i1 (hSeq ▸ by simp) i2 (hSeq ▸ by simp) h12
    have p13 := hpair_sum i1 (hSeq ▸ by simp) i3 (hSeq ▸ by simp) h13
    have p23 := hpair_sum i2 (hSeq ▸ by simp) i3 (hSeq ▸ by simp) h23
    omega
  by_cases hS4 : S.card = 4
  · -- S.card = 4: |(S.biUnion (uncV c)) \ B| ≥ 10 - (3 + r2) = 7 - r2,
    -- while (S.biUnion (uncV c)) \ B ⊆ S.biUnion A ∪ S.biUnion used has card ≤ 1 + (5 - r2) = 6 - r2!
    have h10 := card_uncV_union4_ge10 hT hS4 (fun i hi => hpair i (hSF hi))
    have hsub : (S.biUnion (uncV c)) \ B ⊆ S.biUnion A ∪ S.biUnion used := by
      intro v hv
      obtain ⟨hvu, hvB⟩ := mem_sdiff.mp hv
      obtain ⟨i, hiS, hvi⟩ := mem_biUnion.mp hvu
      by_cases hvu' : v ∈ used i
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hiS, hvu'⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hiS, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvi, hvB⟩, hvu'⟩⟩)
    have h1 : 10 - (3 + r2) ≤ ((S.biUnion (uncV c)) \ B).card := by
      have := card_sdiff_add_card_inter (S.biUnion (uncV c)) B
      have := card_le_card (inter_subset_right : (S.biUnion (uncV c)) ∩ B ⊆ B)
      omega
    have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    omega
  · -- S.card = 5 (forces r2 = 1, hES ≤ 4): drop a color i* with used i* ≠ ∅ (or any color if all empty)!
    have hS5 : S.card = 5 := by omega
    have hr2_1 : r2 = 1 := by have := card_le_card hSF; omega
    have hex_S' : ∃ S' ⊆ S, S'.card = 4 ∧ ∑ i ∈ S', (used i).card ≤ 3 := by
      by_cases hall0 : ∀ i ∈ S, (used i).card = 0
      · obtain ⟨i0, hi0⟩ := card_pos.mp (by omega : 0 < S.card)
        refine ⟨S.erase i0, erase_subset _ _, by rw [card_erase_of_mem hi0, hS5], ?_⟩
        rw [sum_eq_zero fun i hi => hall0 i (mem_of_mem_erase hi)]; omega
      · push Not at hall0
        obtain ⟨i0, hi0, hpos⟩ := hall0
        refine ⟨S.erase i0, erase_subset _ _, by rw [card_erase_of_mem hi0, hS5], ?_⟩
        have := add_sum_erase S (fun i => (used i).card) hi0
        omega
    obtain ⟨S', hS'S, hS'4, hES'⟩ := hex_S'
    have h10 := card_uncV_union4_ge10 hT hS'4 (fun i hi => hpair i (hSF (hS'S hi)))
    have hsub : (S'.biUnion (uncV c)) \ B ⊆ S.biUnion A ∪ S'.biUnion used := by
      intro v hv
      obtain ⟨hvu, hvB⟩ := mem_sdiff.mp hv
      obtain ⟨i, hiS', hvi⟩ := mem_biUnion.mp hvu
      by_cases hvu' : v ∈ used i
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hiS', hvu'⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hS'S hiS', mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvi, hvB⟩, hvu'⟩⟩)
    have h1 : 10 - (3 + r2) ≤ ((S'.biUnion (uncV c)) \ B).card := by
      have := card_sdiff_add_card_inter (S'.biUnion (uncV c)) B
      have := card_le_card (inter_subset_right : (S'.biUnion (uncV c)) ∩ B ⊆ B)
      omega
    have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    omega

end E19K7Core


namespace E19M14Color

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block

private abbrev deg (S : Space) (v : Point) : ℕ := (S.filter fun a => v ∈ a).card
private abbrev Linear (K : Space) : Prop := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1

private lemma pair_eq_block {K : Space} (hlin : Linear K) {u v : Point} (huv : u ≠ v)
    {a b : Block} (ha : a ∈ K) (hb : b ∈ K) (hua : u ∈ a) (hva : v ∈ a)
    (hub : u ∈ b) (hvb : v ∈ b) : a = b := by
  by_contra hne
  have hsub : ({u, v} : Block) ⊆ a ∩ b := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.mpr ⟨hua, hub⟩
    · exact mem_inter.mpr ⟨hva, hvb⟩
  have h2 := card_le_card hsub
  rw [card_pair huv] at h2
  have := hlin a ha b hb hne
  omega

private lemma block_inter_deg_eq {K : Space} (hlin : Linear K) {b : Block} (hb : b ∈ K) :
    ((K.erase b).filter fun a => (b ∩ a).Nonempty).card =
      ∑ v ∈ b, ((K.filter fun a => v ∈ a).card - 1) := by
  let S (v : Point) : Space := (K.erase b).filter fun a => v ∈ a
  have hpw : (b : Set Point).PairwiseDisjoint S := by
    intro u hu v hv huv
    change Disjoint (S u) (S v)
    rw [disjoint_left]
    intro a hau hav
    obtain ⟨haE, hua⟩ := mem_filter.mp hau
    obtain ⟨_, hva⟩ := mem_filter.mp hav
    obtain ⟨hne, haK⟩ := mem_erase.mp haE
    exact hne (pair_eq_block hlin huv haK hb hua hva hu hv)
  have hunion : b.biUnion S = (K.erase b).filter fun a => (b ∩ a).Nonempty := by
    ext a
    simp only [S, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨v, hvb, haE, hva⟩
      exact ⟨haE, v, mem_inter.mpr ⟨hvb, hva⟩⟩
    · rintro ⟨haE, v, hv⟩
      obtain ⟨hvb, hva⟩ := mem_inter.mp hv
      exact ⟨v, hvb, haE, hva⟩
  rw [← hunion, card_biUnion hpw]
  refine sum_congr rfl fun v hv => ?_
  have heq : S v = (K.filter fun a => v ∈ a).erase b := by
    ext a; simp only [S, mem_filter, mem_erase]; tauto
  rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hb, hv⟩)]


private lemma sum_choose_two_triples_le {K : Space} (hlin : Linear K) (U : Block) :
    ∑ a ∈ K, (a ∩ U).card.choose 2 ≤ U.card.choose 2 := by
  let KU := K.filter fun a => 2 ≤ (a ∩ U).card
  have hpw : (KU : Set Block).PairwiseDisjoint (fun a => (a ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint ((a ∩ U).powersetCard 2) ((b ∩ U).powersetCard 2)
    rw [disjoint_left]; intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp2
    have h2 : 2 ≤ (a ∩ b).card := hp2c ▸ card_le_card
      (subset_inter (hpa.trans inter_subset_left) (hpb.trans inter_subset_left))
    have := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  have hsub : KU.biUnion (fun a => (a ∩ U).powersetCard 2) ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hpa
    exact mem_powersetCard.mpr ⟨h1.trans inter_subset_right, h2⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hpw, card_powersetCard] at hcard
  have hsum : ∑ a ∈ K, (a ∩ U).card.choose 2 = ∑ a ∈ KU, ((a ∩ U).powersetCard 2).card := by
    calc ∑ a ∈ K, (a ∩ U).card.choose 2
        = ∑ a ∈ K, if 2 ≤ (a ∩ U).card then (a ∩ U).card.choose 2 else 0 := by
          refine sum_congr rfl fun a _ => ?_
          split_ifs with h
          · rfl
          · have : (a ∩ U).card < 2 := by omega
            interval_cases (a ∩ U).card <;> decide
      _ = ∑ a ∈ KU, (a ∩ U).card.choose 2 := (sum_filter _ _).symm
      _ = ∑ a ∈ KU, ((a ∩ U).powersetCard 2).card :=
          sum_congr rfl fun a _ => (card_powersetCard 2 _).symm
  rw [hsum]; exact hcard


private def disjGraph (H : Space) : SimpleGraph ↑H where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma disjGraph_adj {H : Space} (A B : ↑H) :
    (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1 := Iff.rfl

private def gauxAdj (K : Space) (d : ℕ) : ↑K ⊕ Fin d → ↑K ⊕ Fin d → Prop
  | Sum.inl A, Sum.inl B => (disjGraph K).Adj A B
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr i, Sum.inr j => i ≠ j

set_option maxHeartbeats 1200000 in
private lemma paired_coloring_of_no_violator (K : Space) (k : ℕ) (hK : K.card ≤ 2 * k)
    (hntv : ∀ H : Space, H ⊆ K → H.card + (disjGraph H).oddComponents.ncard ≤ 2 * k) :
    ∃ c3 : ↑K → Fin k,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin k, (K.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  let d := 2 * k - K.card
  let W := ↑K ⊕ Fin d
  let Gaux : SimpleGraph W :=
    { Adj := gauxAdj K d
      symm := ⟨fun u v h => by
        rcases u with A | i <;> rcases v with B | j <;> dsimp only [gauxAdj] at h ⊢
        all_goals first
          | (rw [disjGraph_adj] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩)
          | exact h.symm⟩
      loopless := ⟨fun u h => by
        rcases u with A | i <;> dsimp only [gauxAdj] at h
        · exact (disjGraph K).loopless.irrefl A h
        · exact h rfl⟩ }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hex_apex : ∃ j : Fin d, Sum.inr j ∉ U
    · obtain ⟨j0, hj0⟩ := hex_apex
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr j0, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hj0⟩⟩
      have hadj_all : ∀ w : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, w ≠ w0 → GU.Adj w w0 := by
        intro w hne
        refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨by simp, w.2.2, by simp, w0.2.2, ?_⟩)
        change gauxAdj K d w.1 (Sum.inr j0)
        cases hw : w.1 with
        | inl A => simp only [gauxAdj]
        | inr i =>
          simp only [gauxAdj]
          intro heq; apply hne; apply Subtype.ext; rw [hw, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro C _
        rw [Set.mem_singleton_iff]
        obtain ⟨w, hwC⟩ := C.nonempty_supp
        have hC_eq : C = GU.connectedComponentMk w :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C w).mp hwC).symm
        rw [hC_eq]
        by_cases hww0 : w = w0
        · rw [hww0]
        · exact SimpleGraph.ConnectedComponent.sound
            ⟨SimpleGraph.Walk.cons (hadj_all w hww0) SimpleGraph.Walk.nil⟩
      have hle1 : GU.oddComponents.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub_comp (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
          refine ⟨k, by omega⟩
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := fun ho =>
          Nat.not_odd_iff_even.mpr heven_verts ((SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho)
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
        omega
      · exact hle1.trans (Nat.pos_of_ne_zero hU0)
    · push Not at hex_apex
      let S : Finset ↑K := Finset.univ.filter fun x => Sum.inl x ∈ U
      let H : Space := K \ S.image Subtype.val
      have hH_sub : H ⊆ K := Finset.sdiff_subset
      have hU_card : U.ncard = S.card + d := by
        have hU_eq : U = ((S.image Sum.inl ∪ Finset.univ.image Sum.inr : Finset W) : Set W) := by
          ext w
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          rcases w with x | j
          · constructor
            · intro hx; exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            · rintro (⟨y, hy, heq⟩ | ⟨j, heq⟩)
              · cases heq; exact (Finset.mem_filter.mp hy).2
              · cases heq
          · constructor
            · intro _; exact Or.inr ⟨j, rfl⟩
            · rintro (⟨y, _, heq⟩ | ⟨j', _⟩)
              · cases heq
              · exact hex_apex j
        have hdisj : Disjoint (S.image Sum.inl : Finset W) (Finset.univ.image Sum.inr : Finset W) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          cases heq
        rw [hU_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have hH_card : H.card + S.card = K.card := by
        have hsub : S.image Subtype.val ⊆ K := fun b hb => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Subtype.val_injective]
        have : S.card ≤ K.card := by
          have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
        omega
      have hV_notU : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, x.1 ∉ U := fun x => x.2.2
      let eFun : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → ↑H := fun x =>
        match hw : x.1 with
        | Sum.inl A => ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, fun himg => by
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
            have hy' : y = A := Subtype.ext hyx
            exact hV_notU x (hw ▸ hy' ▸ (Finset.mem_filter.mp hy).2)⟩⟩
        | Sum.inr j => False.elim (hV_notU x (hw ▸ hex_apex j))
      let eInv : ↑H → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun ⟨b, hb⟩ =>
        ⟨Sum.inl ⟨b, (Finset.mem_sdiff.mp hb).1⟩, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          refine ⟨trivial, fun hU => (Finset.mem_sdiff.mp hb).2 ?_⟩
          exact Finset.mem_image.mpr ⟨⟨b, (Finset.mem_sdiff.mp hb).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, rfl⟩⟩
      have heFun_inl : ∀ (A : ↑K) (hx : Sum.inl A ∈ ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
          (eFun ⟨Sum.inl A, hx⟩).1 = A.1 := fun _ _ => rfl
      let iso : GU ≃g disjGraph H :=
        { toFun := eFun
          invFun := eInv
          left_inv := fun x => by
            rcases x with ⟨w, hw⟩; rcases w with A | j
            · rfl
            · exact False.elim (hV_notU ⟨Sum.inr j, hw⟩ (hex_apex j))
          right_inv := fun ⟨b, hb⟩ => rfl
          map_rel_iff' := by
            intro x y
            rcases x with ⟨A1 | j1, hx⟩
            · rcases y with ⟨A2 | j2, hy⟩
              · change (disjGraph H).Adj (eFun ⟨Sum.inl A1, hx⟩) (eFun ⟨Sum.inl A2, hy⟩) ↔
                    GU.Adj ⟨Sum.inl A1, hx⟩ ⟨Sum.inl A2, hy⟩
                rw [disjGraph_adj]
                constructor
                · rintro ⟨hne, hdisj⟩
                  refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                    ⟨by simp, hV_notU ⟨Sum.inl A1, hx⟩, by simp, hV_notU ⟨Sum.inl A2, hy⟩, ?_⟩)
                  change Gaux.Adj (Sum.inl A1) (Sum.inl A2)
                  dsimp only [Gaux, gauxAdj]; rw [disjGraph_adj]
                  refine ⟨fun h => hne (Subtype.ext ?_), ?_⟩
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact congrArg Subtype.val h
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy] at hdisj; exact hdisj
                · intro hadj
                  have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj (Sum.inl A1) (Sum.inl A2) := hadj
                  have hgadj : Gaux.Adj (Sum.inl A1) (Sum.inl A2) :=
                    (SimpleGraph.Subgraph.deleteVerts_adj.mp hsub_adj).2.2.2.2
                  dsimp only [Gaux, gauxAdj] at hgadj; rw [disjGraph_adj] at hgadj
                  refine ⟨fun h => hgadj.1 (Subtype.ext ?_), ?_⟩
                  · have hval := congrArg Subtype.val h
                    rwa [heFun_inl A1 hx, heFun_inl A2 hy] at hval
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact hgadj.2
              · exact False.elim (hV_notU ⟨Sum.inr j2, hy⟩ (hex_apex j2))
            · exact False.elim (hV_notU ⟨Sum.inr j1, hx⟩ (hex_apex j1)) }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent ≃ (disjGraph H).ConnectedComponent := iso.connectedComponentEquiv
        have hf_card : ∀ C : GU.ConnectedComponent, Fintype.card C.supp = Fintype.card (f C).supp := by
          intro C
          refine Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨iso x, by
                change (disjGraph H).connectedComponentMk (iso x) = f C
                have hx' : GU.connectedComponentMk x = C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx
                rw [← hx']; rfl⟩
              invFun := fun ⟨y, hy⟩ => ⟨iso.symm y, by
                have hy' : (disjGraph H).connectedComponentMk y = f C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff (f C) y).mp hy
                change GU.connectedComponentMk (iso.symm y) = C
                apply f.injective
                have : f (GU.connectedComponentMk (iso.symm y)) =
                    (disjGraph H).connectedComponentMk (iso (iso.symm y)) := rfl
                rw [this, iso.apply_symm_apply, hy']⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (iso.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (iso.apply_symm_apply y) }
        have h1 : GU.oddComponents.ncard = ∑ C : GU.ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : GU.oddComponents =
              ((Finset.univ.filter (fun C : GU.ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset GU.ConnectedComponent) : Set GU.ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        have h2 : (disjGraph H).oddComponents.ncard =
            ∑ C : (disjGraph H).ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : (disjGraph H).oddComponents =
              ((Finset.univ.filter (fun C : (disjGraph H).ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset (disjGraph H).ConnectedComponent) : Set (disjGraph H).ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        rw [h1, h2]
        exact Fintype.sum_equiv f _ _ fun C => by rw [hf_card C]
      have hntvH := hntv H hH_sub
      rw [hodd_eq, hU_card]
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : W) : W := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
    have h' := hpart_adj v; rw [h] at h'; exact Gaux.loopless.irrefl v (M.adj_sub h')
  let eq2k : W ≃ Fin (2 * k) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  let reps : Finset W := Finset.univ.filter fun v => eq2k v < eq2k (partner v)
  let nonreps : Finset W := Finset.univ.filter fun v => eq2k (partner v) < eq2k v
  have hreps_disj : Disjoint reps nonreps := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hreps_union : reps ∪ nonreps = Finset.univ := by
    ext v; simp only [reps, nonreps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hne : eq2k v ≠ eq2k (partner v) := fun h => hpart_ne v (eq2k.injective h).symm
      omega
  have hbij : reps.card = nonreps.card := by
    refine Finset.card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hpart_inv]; exact hlt
    · intro v1 _ v2 _ h; have := congrArg partner h; rwa [hpart_inv, hpart_inv] at this
    · intro w hw
      have hlt := (Finset.mem_filter.mp hw).2
      refine ⟨partner w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpart_inv]⟩, hpart_inv w⟩
  have hreps_k : reps.card = k := by
    have hsum := Finset.card_union_of_disjoint hreps_disj
    rw [hreps_union, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  let eReps : reps ≃ Fin k := Finset.equivFinOfCardEq hreps_k
  let rep (v : W) : W := if eq2k v < eq2k (partner v) then v else partner v
  have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
    dsimp [rep]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]
      have hne : eq2k v ≠ eq2k (partner v) := fun h => hpart_ne v (eq2k.injective h).symm
      omega
  have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
    dsimp [rep] at heq
    split_ifs at heq with hu hv
    · exact Or.inl heq
    · right; rw [heq, hpart_inv v]
    · right; exact heq
    · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
  let c3 : ↑K → Fin k := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
  refine ⟨c3, ?_, ?_⟩
  · intro A B hAB hinter heq
    have hrep : rep (Sum.inl A) = rep (Sum.inl B) := by
      have := congrArg eReps.symm heq
      simp only [c3, Equiv.symm_apply_apply, Subtype.mk.injEq] at this
      exact this
    rcases hrep_eq _ _ hrep with h | h
    · exact hAB (Sum.inl.inj h)
    · have hadj : Gaux.Adj (Sum.inl A) (Sum.inl B) := M.adj_sub (h ▸ hpart_adj (Sum.inl A))
      dsimp only [Gaux, gauxAdj] at hadj
      have hdisj : Disjoint A.1 B.1 := ((disjGraph_adj A B).mp hadj).2
      exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj) hinter
  · intro γ
    let r : W := (eReps.symm γ).1
    have hsub : (K.attach.filter fun A => c3 A = γ).image (fun A : ↑K => (Sum.inl A : W)) ⊆ {r, partner r} := by
      intro w hw
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hw
      have hc : c3 A = γ := (Finset.mem_filter.mp hA).2
      have hrep_r : rep (Sum.inl A) = r := by
        have := congrArg (fun x => x.1) (congrArg eReps.symm hc)
        simpa [c3, r] using this
      have hrep_rr : rep r = r := by
        dsimp [rep]
        have hr_mem : r ∈ reps := (eReps.symm γ).2
        rw [if_pos (Finset.mem_filter.mp hr_mem).2]
      rcases hrep_eq r (Sum.inl A) (hrep_rr.trans hrep_r.symm) with h | h
      · rw [← h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)
    rw [← Finset.card_image_of_injective (K.attach.filter fun A => c3 A = γ)
      (Sum.inl_injective : Function.Injective (Sum.inl : ↑K → W))]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two


private lemma six_pts_le_four_triples {K : Space} (h3 : ∀ a ∈ K, a.card = 3)
    (hlin : Linear K) {U : Block} (hU : U.card ≤ 6) (hsub : K.biUnion id ⊆ U) :
    K.card ≤ 4 := by
  have hdeg2 : ∀ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 := by
    intro v hv
    let Sv := K.filter fun a => v ∈ a
    have hpw : (Sv : Set Block).PairwiseDisjoint (fun a => a.erase v) := by
      intro a ha b hb hab; change Disjoint (a.erase v) (b.erase v)
      rw [disjoint_left]; intro w hwa hwb
      exact hab (pair_eq_block hlin (mem_erase.mp hwa).1 (mem_filter.mp ha).1 (mem_filter.mp hb).1
        (mem_erase.mp hwa).2 (mem_filter.mp ha).2 (mem_erase.mp hwb).2 (mem_filter.mp hb).2)
    have hbi : Sv.biUnion (fun a => a.erase v) ⊆ U.erase v := by
      intro w hw; obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwa).1, hsub (mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_erase.mp hwa).2⟩)⟩
    have h2s : 2 * Sv.card ≤ (U.erase v).card := by
      calc 2 * Sv.card = ∑ _a ∈ Sv, 2 := by simp [mul_comm]
        _ = ∑ a ∈ Sv, (a.erase v).card := sum_congr rfl fun a ha => by
            rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
        _ = (Sv.biUnion fun a => a.erase v).card := (card_biUnion hpw).symm
        _ ≤ (U.erase v).card := card_le_card hbi
    rw [card_erase_of_mem hv] at h2s; change Sv.card ≤ 2; omega
  have hsum : ∑ v ∈ U, (K.filter fun a => v ∈ a).card = 3 * K.card := by
    simp only [card_filter]; rw [sum_comm]
    calc ∑ a ∈ K, ∑ v ∈ U, (if v ∈ a then 1 else 0)
        = ∑ a ∈ K, a.card := sum_congr rfl fun a ha => by
            rw [← card_filter]
            have heq : U.filter (fun v => v ∈ a) = a := by
              ext v; simp only [mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hsub (mem_biUnion.mpr ⟨a, ha, h⟩), h⟩⟩
            rw [heq]
      _ = ∑ _a ∈ K, 3 := sum_congr rfl fun a ha => h3 a ha
      _ = 3 * K.card := by simp [mul_comm]
  have hle : ∑ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 * U.card := by
    calc _ ≤ ∑ _v ∈ U, 2 := sum_le_sum hdeg2
      _ = 2 * U.card := by simp [mul_comm]
  omega

private lemma two_disjoint_of_comp_gt_one {H : Space}
    (C : (disjGraph H).ConnectedComponent)
    (hgt : 1 < ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val).card) :
    ∃ a ∈ (univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val,
      ∃ b ∈ (univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val,
        Disjoint a b := by
  have hc_card : Fintype.card C.supp =
      ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val).card := by
    rw [card_image_of_injective _ Subtype.val_injective]
    refine (card_bij (fun x hx => ⟨x, (mem_filter.mp hx).2⟩) ?_ ?_ ?_).symm
    · intro _ _; exact mem_univ _
    · intro x1 _ x2 _ h; exact Subtype.mk.inj h
    · intro ⟨x, hx⟩ _; exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have : Nontrivial C.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := C.nonempty_supp
  obtain ⟨b, hab⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
  change (disjGraph H).Adj a b.1 at hab
  exact ⟨a.1, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩,
    b.1.1, mem_image.mpr ⟨b.1, mem_filter.mpr ⟨mem_univ _, b.2⟩, rfl⟩,
    ((disjGraph_adj a b.1).mp hab).2⟩

set_option maxHeartbeats 1200000 in

private lemma two_non_singleton_comps_14 {H C₁ C₂ : Space}
    (hH14 : H.card = 14) (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hC1sub : C₁ ⊆ H) (hC2sub : C₂ ⊆ H) (hdisj : Disjoint C₁ C₂)
    (hC1ge : 5 ≤ C₁.card) (hC2ge : 5 ≤ C₂.card) (hsum14 : C₁.card + C₂.card = 14)
    (hC1odd : Odd C₁.card)
    (hmeet : ∀ a ∈ C₁, ∀ b ∈ C₂, (a ∩ b).Nonempty)
    (hdisj1 : ∃ a ∈ C₁, ∃ b ∈ C₁, Disjoint a b)
    (hdisj2 : ∃ a ∈ C₂, ∃ b ∈ C₂, Disjoint a b) : False := by
  have hcase : (C₁.card = 7 ∧ C₂.card = 7) ∨ (C₁.card = 5 ∧ C₂.card = 9) ∨ (C₁.card = 9 ∧ C₂.card = 5) := by
    obtain ⟨k, hk⟩ := hC1odd; omega
  have h59 : ∀ (A B : Space), A ⊆ H → B ⊆ H → Disjoint A B → A.card = 5 → B.card = 9 →
      (∀ x ∈ A, ∀ y ∈ B, (x ∩ y).Nonempty) → (∃ a ∈ A, ∃ b ∈ A, Disjoint a b) → False := by
    intro A B hAsub hBsub hABdisj hA5 hB9 hABmeet ⟨a, haA, b, hbA, habDisj⟩
    have ha3 : a.card = 3 := h3 a (hAsub haA)
    have hb3 : b.card = 3 := h3 b (hAsub hbA)
    have habNe : a ≠ b := fun h => by
      subst h; have := disjoint_self.mp habDisj; rw [this] at ha3; simp at ha3
    have ht_inter (t : Block) (htB : t ∈ B) : (t ∩ a).card = 1 ∧ (t ∩ b).card = 1 := by
      have hne_a : t ≠ a := fun h => disjoint_left.mp hABdisj (h ▸ haA) htB
      have hne_b : t ≠ b := fun h => disjoint_left.mp hABdisj (h ▸ hbA) htB
      have h1a : 1 ≤ (t ∩ a).card := card_pos.mpr (by rw [inter_comm]; exact hABmeet a haA t htB)
      have h1b : 1 ≤ (t ∩ b).card := card_pos.mpr (by rw [inter_comm]; exact hABmeet b hbA t htB)
      have hle_a := hlin t (hBsub htB) a (hAsub haA) hne_a
      have hle_b := hlin t (hBsub htB) b (hAsub hbA) hne_b
      omega
    -- Every pair (x, y) ∈ a × b lies in a unique t ∈ B
    let fB : B → a ×ˢ b := fun t =>
      let hx := card_eq_one.mp (ht_inter t.1 t.2).1
      let hy := card_eq_one.mp (ht_inter t.1 t.2).2
      ⟨(hx.choose, hy.choose), mem_product.mpr
        ⟨(mem_inter.mp (hx.choose_spec ▸ mem_singleton_self _)).2,
         (mem_inter.mp (hy.choose_spec ▸ mem_singleton_self _)).2⟩⟩
    have hfB_mem (t : B) : (fB t).1.1 ∈ t.1 ∧ (fB t).1.2 ∈ t.1 := by
      dsimp only [fB]
      have hx := (card_eq_one.mp (ht_inter t.1 t.2).1).choose_spec
      have hy := (card_eq_one.mp (ht_inter t.1 t.2).2).choose_spec
      exact ⟨(mem_inter.mp (hx ▸ mem_singleton_self _)).1,
             (mem_inter.mp (hy ▸ mem_singleton_self _)).1⟩
    have hfB_ne (t : B) : (fB t).1.1 ≠ (fB t).1.2 := fun heq =>
      disjoint_left.mp habDisj (mem_product.mp (fB t).2).1 (heq ▸ (mem_product.mp (fB t).2).2)
    have hfB_inj : Function.Injective fB := by
      intro t1 t2 heq
      apply Subtype.ext
      have hp := congrArg Subtype.val heq
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      exact pair_eq_block hlin (hfB_ne t1) (hBsub t1.2) (hBsub t2.2)
        (hfB_mem t1).1 (hfB_mem t1).2 (h1 ▸ (hfB_mem t2).1) (h2 ▸ (hfB_mem t2).2)
    have hbij : Function.Bijective fB :=
      (Fintype.bijective_iff_injective_and_card fB).mpr
        ⟨hfB_inj, by simp only [Fintype.card_coe, card_product, hB9, ha3, hb3]⟩
    have hcovAB : ∀ x ∈ a, ∀ y ∈ b, ∃ t ∈ B, x ∈ t ∧ y ∈ t := by
      intro x hx y hy
      obtain ⟨t, ht⟩ := hbij.2 ⟨(x, y), mem_product.mpr ⟨hx, hy⟩⟩
      have h1 : (fB t).1.1 = x := congrArg (fun p : ↑(a ×ˢ b) => p.1.1) ht
      have h2 : (fB t).1.2 = y := congrArg (fun p : ↑(a ×ˢ b) => p.1.2) ht
      exact ⟨t.1, t.2, h1 ▸ (hfB_mem t).1, h2 ▸ (hfB_mem t).2⟩
    have hdeg_le3 (w : Point) (hw : w ∉ a) (hwb : w ∉ b) :
        (B.filter fun t => w ∈ t).card ≤ 3 := by
      let S := B.filter fun t => w ∈ t
      have hpick : ∀ t ∈ S, ∃ x ∈ a, x ∈ t := fun t ht => by
        obtain ⟨x, hx⟩ := hABmeet a haA t (mem_filter.mp ht).1
        exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
      choose g hg using hpick
      let fn : S → a := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ w := fun h => hw (h ▸ (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
      simpa [ha3] using Fintype.card_le_of_injective fn hinj
    have hdeg_avoid (w : Point) (hw : w ∉ a) (hwb : w ∉ b) (x : Point) (hx : x ∈ a) :
        (B.filter fun t => w ∈ t ∧ x ∉ t).card ≤ 2 := by
      let S := B.filter fun t => w ∈ t ∧ x ∉ t
      have hpick : ∀ t ∈ S, ∃ y ∈ a.erase x, y ∈ t := fun t ht => by
        obtain ⟨y, hy⟩ := hABmeet a haA t (mem_filter.mp ht).1
        have hya := (mem_inter.mp hy).1; have hyt := (mem_inter.mp hy).2
        exact ⟨y, mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ hyt), hya⟩, hyt⟩
      choose g hg using hpick
      let fn : S → ↑(a.erase x) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ w := fun h => hw (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
      have hle := Fintype.card_le_of_injective fn hinj
      simp only [Fintype.card_coe, card_erase_of_mem hx, ha3] at hle
      exact hle
    have hdeg_avoid_b (w : Point) (hw : w ∉ a) (hwb : w ∉ b) (y : Point) (hy : y ∈ b) :
        (B.filter fun t => w ∈ t ∧ y ∉ t).card ≤ 2 := by
      let S := B.filter fun t => w ∈ t ∧ y ∉ t
      have hpick : ∀ t ∈ S, ∃ z ∈ b.erase y, z ∈ t := fun t ht => by
        obtain ⟨z, hz⟩ := hABmeet b hbA t (mem_filter.mp ht).1
        have hzb := (mem_inter.mp hz).1; have hzt := (mem_inter.mp hz).2
        exact ⟨z, mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ hzt), hzb⟩, hzt⟩
      choose g hg using hpick
      let fn : S → ↑(b.erase y) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ w := fun h => hwb (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
      have hle := Fintype.card_le_of_injective fn hinj
      simp only [Fintype.card_coe, card_erase_of_mem hy, hb3] at hle
      exact hle
    have hdeg_a (x : Point) (hx : x ∈ a) : (B.filter fun t => x ∈ t).card ≤ 3 := by
      let S := B.filter fun t => x ∈ t
      have hpick : ∀ t ∈ S, ∃ y ∈ b, y ∈ t := fun t ht => by
        obtain ⟨y, hy⟩ := hABmeet b hbA t (mem_filter.mp ht).1
        exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
      choose g hg using hpick
      let fn : S → b := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ x := fun h => disjoint_left.mp habDisj hx (h ▸ (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
      simpa [hb3] using Fintype.card_le_of_injective fn hinj
    have hdeg_b (y : Point) (hy : y ∈ b) : (B.filter fun t => y ∈ t).card ≤ 3 := by
      let S := B.filter fun t => y ∈ t
      have hpick : ∀ t ∈ S, ∃ x ∈ a, x ∈ t := fun t ht => by
        obtain ⟨x, hx⟩ := hABmeet a haA t (mem_filter.mp ht).1
        exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
      choose g hg using hpick
      let fn : S → a := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ y := fun h => disjoint_left.mp habDisj (hg t1.1 t1.2).1 (h ▸ hy)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
      simpa [ha3] using Fintype.card_le_of_injective fn hinj
    -- Every u ∈ A \ {a, b} is disjoint from a ∪ b
    have hdisj_ab (u : Block) (hu : u ∈ A \ {a, b}) : Disjoint u (a ∪ b) := by
      obtain ⟨huA, hunot⟩ := mem_sdiff.mp hu
      have hua_ne : u ≠ a := fun h => hunot (by simp [h])
      have hub_ne : u ≠ b := fun h => hunot (by simp [h])
      have hnot_both : ¬ ((u ∩ a).Nonempty ∧ (u ∩ b).Nonempty) := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        obtain ⟨t, htB, hxt, hyt⟩ := hcovAB x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
        have hxy : x ≠ y := fun h => disjoint_left.mp habDisj (mem_inter.mp hx).2 (h ▸ (mem_inter.mp hy).2)
        have hut := pair_eq_block hlin hxy (hAsub huA) (hBsub htB)
          (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxt hyt
        exact disjoint_left.mp hABdisj huA (hut ▸ htB)
      rw [disjoint_left]
      intro z hzu hzab
      rcases mem_union.mp hzab with hza | hzb
      · have hub_emp : Disjoint u b := by
          rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
          exact fun hb => hnot_both ⟨⟨z, mem_inter.mpr ⟨hzu, hza⟩⟩, hb⟩
        have hua1 : (u ∩ a).card = 1 := by
          have h1 : 1 ≤ (u ∩ a).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzu, hza⟩⟩
          have hle := hlin u (hAsub huA) a (hAsub haA) hua_ne
          omega
        have hu_sdiff : (u.erase z).card = 2 := by rw [card_erase_of_mem hzu, h3 u (hAsub huA)]
        have hsubB : B ⊆ (B.filter fun t => z ∈ t) ∪
            (u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t) := by
          intro t htB
          by_cases hzt : z ∈ t
          · exact mem_union_left _ (mem_filter.mpr ⟨htB, hzt⟩)
          · obtain ⟨w, hw⟩ := hABmeet u huA t htB
            obtain ⟨hwu, hwt⟩ := mem_inter.mp hw
            have hwz : w ≠ z := fun h => hzt (h ▸ hwt)
            exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hwz, hwu⟩, mem_filter.mpr ⟨htB, hwt, hzt⟩⟩)
        have hcardB := (card_le_card hsubB).trans (card_union_le _ _)
        have hbi : ((u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t)).card ≤ 4 := by
          refine card_biUnion_le.trans ?_
          calc ∑ w ∈ u.erase z, (B.filter fun t => w ∈ t ∧ z ∉ t).card
              ≤ ∑ _w ∈ u.erase z, 2 := sum_le_sum fun w hw => by
                obtain ⟨hwz, hwu⟩ := mem_erase.mp hw
                have hwa : w ∉ a := fun h => by
                  have hsub2 : ({z, w} : Block) ⊆ u ∩ a :=
                    insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hzu, hza⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hwu, h⟩)⟩
                  have := card_le_card hsub2; rw [card_pair hwz.symm, hua1] at this; omega
                exact hdeg_avoid w hwa (disjoint_left.mp hub_emp hwu) z hza
            _ = 4 := by simp [hu_sdiff]
        have := hdeg_a z hza
        rw [hB9] at hcardB; omega
      · have hua_emp : Disjoint u a := by
          rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
          exact fun ha => hnot_both ⟨ha, ⟨z, mem_inter.mpr ⟨hzu, hzb⟩⟩⟩
        have hub1 : (u ∩ b).card = 1 := by
          have h1 : 1 ≤ (u ∩ b).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzu, hzb⟩⟩
          have hle := hlin u (hAsub huA) b (hAsub hbA) hub_ne
          omega
        have hu_sdiff : (u.erase z).card = 2 := by rw [card_erase_of_mem hzu, h3 u (hAsub huA)]
        have hsubB : B ⊆ (B.filter fun t => z ∈ t) ∪
            (u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t) := by
          intro t htB
          by_cases hzt : z ∈ t
          · exact mem_union_left _ (mem_filter.mpr ⟨htB, hzt⟩)
          · obtain ⟨w, hw⟩ := hABmeet u huA t htB
            obtain ⟨hwu, hwt⟩ := mem_inter.mp hw
            have hwz : w ≠ z := fun h => hzt (h ▸ hwt)
            exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hwz, hwu⟩, mem_filter.mpr ⟨htB, hwt, hzt⟩⟩)
        have hcardB := (card_le_card hsubB).trans (card_union_le _ _)
        have hbi : ((u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t)).card ≤ 4 := by
          refine card_biUnion_le.trans ?_
          calc ∑ w ∈ u.erase z, (B.filter fun t => w ∈ t ∧ z ∉ t).card
              ≤ ∑ _w ∈ u.erase z, 2 := sum_le_sum fun w hw => by
                obtain ⟨hwz, hwu⟩ := mem_erase.mp hw
                have hwb : w ∉ b := fun h => by
                  have hsub2 : ({z, w} : Block) ⊆ u ∩ b :=
                    insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hzu, hzb⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hwu, h⟩)⟩
                  have := card_le_card hsub2; rw [card_pair hwz.symm, hub1] at this; omega
                exact hdeg_avoid_b w (disjoint_left.mp hua_emp hwu) hwb z hzb
            _ = 4 := by simp [hu_sdiff]
        have := hdeg_b z hzb
        rw [hB9] at hcardB; omega
    -- Pick two distinct u₁, u₂ ∈ A \ {a, b}
    have hrem_card : (A \ {a, b}).card = 3 := by
      have hsub : ({a, b} : Space) ⊆ A := insert_subset_iff.mpr ⟨haA, singleton_subset_iff.mpr hbA⟩
      rw [card_sdiff_of_subset hsub, card_pair habNe, hA5]
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := one_lt_card.mp (by omega : 1 < (A \ {a, b}).card)
    have hd1 := hdisj_ab u₁ hu₁
    have hd2 := hdisj_ab u₂ hu₂
    -- Every t ∈ B has |t \ (a ∪ b)| = 1, and meets both u₁ and u₂ outside a ∪ b, so meets u₁ ∩ u₂!
    have hsubB : B ⊆ (u₁ ∩ u₂).biUnion (fun w => B.filter fun t => w ∈ t) := by
      intro t htB
      obtain ⟨w1, hw1⟩ := hABmeet u₁ (mem_sdiff.mp hu₁).1 t htB
      obtain ⟨w2, hw2⟩ := hABmeet u₂ (mem_sdiff.mp hu₂).1 t htB
      have hw1u1 := (mem_inter.mp hw1).1; have hw1t := (mem_inter.mp hw1).2
      have hw2u2 := (mem_inter.mp hw2).1; have hw2t := (mem_inter.mp hw2).2
      have hw1_not : w1 ∉ a ∪ b := disjoint_left.mp hd1 hw1u1
      have hw2_not : w2 ∉ a ∪ b := disjoint_left.mp hd2 hw2u2
      have hweq : w1 = w2 := by
        by_contra hne
        obtain ⟨x, hx⟩ := hABmeet a haA t htB
        obtain ⟨y, hy⟩ := hABmeet b hbA t htB
        have hxab : x ∈ a ∪ b := mem_union_left _ (mem_inter.mp hx).1
        have hyab : y ∈ a ∪ b := mem_union_right _ (mem_inter.mp hy).1
        have hxy : x ≠ y := fun h => disjoint_left.mp habDisj (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hy).1)
        have hsub4 : ({x, y, w1, w2} : Block) ⊆ t := by
          intro v hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact (mem_inter.mp hx).2
          · exact (mem_inter.mp hy).2
          · exact hw1t
          · exact hw2t
        have h4 : ({x, y, w1, w2} : Block).card = 4 := by
          simp [card_insert_of_notMem, hxy, hne,
            show x ≠ w1 from fun h => hw1_not (h ▸ hxab),
            show x ≠ w2 from fun h => hw2_not (h ▸ hxab),
            show y ≠ w1 from fun h => hw1_not (h ▸ hyab),
            show y ≠ w2 from fun h => hw2_not (h ▸ hyab)]
        have := card_le_card hsub4
        rw [h4, h3 t (hBsub htB)] at this; omega
      subst hweq
      exact mem_biUnion.mpr ⟨w1, mem_inter.mpr ⟨hw1u1, hw2u2⟩, mem_filter.mpr ⟨htB, hw1t⟩⟩
    have hcardB := (card_le_card hsubB).trans card_biUnion_le
    have hbi : ∑ w ∈ u₁ ∩ u₂, (B.filter fun t => w ∈ t).card ≤ 3 := by
      calc ∑ w ∈ u₁ ∩ u₂, (B.filter fun t => w ∈ t).card
          ≤ ∑ _w ∈ u₁ ∩ u₂, 3 := sum_le_sum fun w hw => by
            have hwnot : w ∉ a ∪ b := disjoint_left.mp hd1 (mem_inter.mp hw).1
            exact hdeg_le3 w (fun h => hwnot (mem_union_left _ h)) (fun h => hwnot (mem_union_right _ h))
        _ = (u₁ ∩ u₂).card * 3 := by simp
        _ ≤ 1 * 3 := Nat.mul_le_mul_right 3 (hlin u₁ (hAsub (mem_sdiff.mp hu₁).1) u₂ (hAsub (mem_sdiff.mp hu₂).1) hu12)
        _ = 3 := by decide
    rw [hB9] at hcardB; omega
  rcases hcase with ⟨h71, h72⟩ | ⟨h5, h9⟩ | ⟨h9, h5⟩
  · -- {7, 7}: 2 * 49 = 98 <= sum_{v in U} 2 * d1(v) * d2(v) <= 3 * 42 - 3 * |U| <= 96
    let U := H.biUnion id
    have hUge10 : 10 ≤ U.card := by
      by_contra! hU9
      have hp := sum_choose_two_triples_le hlin U
      have hsum : ∑ a ∈ H, (a ∩ U).card.choose 2 = 42 := by
        calc ∑ a ∈ H, (a ∩ U).card.choose 2
            = ∑ _a ∈ H, 3 := sum_congr rfl fun a ha => by
              have haU : a ⊆ U := fun x hx => mem_biUnion.mpr ⟨a, ha, hx⟩
              rw [inter_eq_left.mpr haU, h3 a ha]; rfl
          _ = 42 := by simp [hH14]
      rw [hsum] at hp
      have h36 : U.card.choose 2 ≤ 36 := by
        interval_cases h : U.card <;> decide
      omega
    have hdeg5 (v : Point) : deg H v ≤ 5 := by
      have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (h3 a ha).ge) hlin v
      change deg H v * 2 ≤ 11 at this; omega
    have hsplit_deg (v : Point) : deg C₁ v + deg C₂ v ≤ deg H v := by
      have hsub : (C₁.filter fun a => v ∈ a) ∪ (C₂.filter fun a => v ∈ a) ⊆ H.filter fun a => v ∈ a :=
        union_subset (filter_subset_filter _ hC1sub) (filter_subset_filter _ hC2sub)
      have hdj : Disjoint (C₁.filter fun a => v ∈ a) (C₂.filter fun a => v ∈ a) :=
        disjoint_left.mpr fun a h1 h2 => disjoint_left.mp hdisj (mem_filter.mp h1).1 (mem_filter.mp h2).1
      rw [← card_union_of_disjoint hdj]
      exact card_le_card hsub
    have hprod : C₁.card * C₂.card = ∑ v ∈ U, deg C₁ v * deg C₂ v := by
      have hpair : (C₁ ×ˢ C₂).card = ∑ v ∈ U, ((C₁.filter fun a => v ∈ a) ×ˢ (C₂.filter fun b => v ∈ b)).card := by
        have hpw : (U : Set Point).PairwiseDisjoint
            (fun v => (C₁.filter fun a => v ∈ a) ×ˢ (C₂.filter fun b => v ∈ b)) := by
          intro x _ y _ hxy
          change Disjoint _ _
          rw [disjoint_left]; intro ⟨a, b⟩ h1 h2
          obtain ⟨ha1, hb1⟩ := mem_product.mp h1
          obtain ⟨ha2, hb2⟩ := mem_product.mp h2
          have hab := pair_eq_block hlin hxy (hC1sub (mem_filter.mp ha1).1) (hC2sub (mem_filter.mp hb1).1)
            (mem_filter.mp ha1).2 (mem_filter.mp ha2).2 (mem_filter.mp hb1).2 (mem_filter.mp hb2).2
          exact disjoint_left.mp hdisj (mem_filter.mp ha1).1 (hab ▸ (mem_filter.mp hb1).1)
        have hunion : U.biUnion (fun v => (C₁.filter fun a => v ∈ a) ×ˢ (C₂.filter fun b => v ∈ b)) = C₁ ×ˢ C₂ := by
          ext ⟨a, b⟩
          simp only [mem_biUnion, mem_product, mem_filter]
          constructor
          · rintro ⟨_, _, ⟨ha, _⟩, ⟨hb, _⟩⟩; exact ⟨ha, hb⟩
          · rintro ⟨ha, hb⟩
            obtain ⟨v, hv⟩ := hmeet a ha b hb
            exact ⟨v, mem_biUnion.mpr ⟨a, hC1sub ha, (mem_inter.mp hv).1⟩,
              ⟨ha, (mem_inter.mp hv).1⟩, ⟨hb, (mem_inter.mp hv).2⟩⟩
        rw [← hunion, card_biUnion hpw]
      rw [card_product] at hpair
      simpa only [card_product, deg] using hpair
    have hpt (v : Point) (hv : v ∈ U) : 2 * (deg C₁ v * deg C₂ v) + 3 ≤ 3 * deg H v := by
      have hpos : 1 ≤ deg H v := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv
        exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩⟩
      have h5 := hdeg5 v
      have hs := hsplit_deg v
      have h1 : deg C₁ v ≤ 5 := by omega
      have h2 : deg C₂ v ≤ 5 := by omega
      interval_cases h1v : deg C₁ v <;> interval_cases h2v : deg C₂ v <;> omega
    have hsum_le := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, ← hprod, sum_const, smul_eq_mul, ← mul_sum] at hsum_le
    have hsumH : ∑ v ∈ U, deg H v = 3 * H.card := by
      have h1 : ∑ v ∈ U, deg H v = ∑ v : Point, deg H v := by
        refine sum_subset (subset_univ _) fun v _ hv => ?_
        apply card_eq_zero.mpr; rw [eq_empty_iff_forall_notMem]
        intro a ha; exact hv (mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
      rw [h1]
      have h2 : ∑ v : Point, deg H v = ∑ a ∈ H, a.card := by
        simp only [deg, card_filter]; rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_; rw [← card_filter]; congr 1; ext v; simp
      rw [h2]; calc ∑ a ∈ H, a.card = ∑ _a ∈ H, 3 := sum_congr rfl h3
        _ = 3 * H.card := by simp [mul_comm]
    rw [hsumH, h71, h72, hH14] at hsum_le
    omega
  · exact h59 C₁ C₂ hC1sub hC2sub hdisj h5 h9 hmeet hdisj1
  · exact h59 C₂ C₁ hC2sub hC1sub hdisj.symm h5 h9 (fun x hx y hy => by rw [inter_comm]; exact hmeet y hy x hx) hdisj2

set_option maxHeartbeats 1200000 in
private lemma no_tutte_violator_14_of_no_ag23 {T : Space}
    (hT14 : T.card ≤ 14) (h3T : ∀ a ∈ T, a.card = 3) (hlinT : Linear T)
    (hnoag : ∀ K ⊆ T, K.card = 12 → ¬ (K.biUnion id).card ≤ 9)
    (H : Space) (hHT : H ⊆ T) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 14 := by
  have h3 : ∀ a ∈ H, a.card = 3 := fun a ha => h3T a (hHT ha)
  have hlin : Linear H := fun a ha b hb => hlinT a (hHT ha) b (hHT hb)
  have hH14 : H.card ≤ 14 := (card_le_card hHT).trans hT14
  let G := disjGraph H
  let Comp := G.ConnectedComponent
  have hcard_split : ∑ C : Comp, Fintype.card C.supp = H.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ↑H))
      (t := (Finset.univ : Finset Comp)) (f := G.connectedComponentMk) (fun _ _ => Finset.mem_univ _)
    have hsum_eq : ∀ C : Comp,
        (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card = Fintype.card C.supp := by
      intro C
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h; exact Subtype.mk.inj h
      · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [Finset.card_univ, Fintype.card_coe] at hfib
    calc ∑ C : Comp, Fintype.card C.supp
        = ∑ C : Comp, (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card :=
          Finset.sum_congr rfl fun C _ => (hsum_eq C).symm
      _ = H.card := hfib.symm
  have hodd_split : G.oddComponents.ncard = ∑ C : Comp, if Odd (Fintype.card C.supp) then 1 else 0 := by
    have hset : G.oddComponents =
        ((Finset.univ.filter (fun C : Comp => Odd (Fintype.card C.supp)) : Finset Comp) : Set Comp) := by
      ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  have hG_eq : G.oddComponents.ncard = (disjGraph H).oddComponents.ncard := rfl
  by_cases hH7 : H.card ≤ 7
  · have hodd_le_H : G.oddComponents.ncard ≤ H.card := by
      rw [hodd_split, ← hcard_split]
      refine Finset.sum_le_sum fun C _ => ?_
      split_ifs with hodd
      · exact hodd.pos
      · exact Nat.zero_le _
    rw [← hG_eq]; omega
  by_contra hgt
  have heven : Even (H.card + G.oddComponents.ncard) := by
    rw [← hcard_split, hodd_split, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun n => Even n) (fun _ _ ha hb => ha.add hb) (⟨0, rfl⟩ : Even 0) ?_
    intro C _
    rcases Nat.even_or_odd (Fintype.card C.supp) with hev | hod
    · rw [if_neg (Nat.not_odd_iff_even.mpr hev), add_zero]; exact hev
    · rw [if_pos hod]; exact hod.add_odd odd_one
  have h16 : 16 ≤ H.card + G.oddComponents.ncard := by
    have h15 : 15 ≤ H.card + G.oddComponents.ncard := by rw [hG_eq]; omega
    rcases heven with ⟨m, hm⟩; omega
  let cFin (C : Comp) : Space :=
    (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).image Subtype.val
  have hcFin_card : ∀ C : Comp, (cFin C).card = Fintype.card C.supp := by
    intro C; rw [Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ h; exact Subtype.mk.inj h
    · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hcFin_sub : ∀ C : Comp, cFin C ⊆ H := fun C b hb => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
  have hcFin_disj : ∀ C1 C2 : Comp, C1 ≠ C2 → Disjoint (cFin C1) (cFin C2) := by
    intro C1 C2 hne; rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hb2
    have hxy : x = y := Subtype.ext heq.symm
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (hxy ▸ (Finset.mem_filter.mp hy).2))
  have hcFin_meet : ∀ C1 C2 : Comp, C1 ≠ C2 → ∀ a ∈ cFin C1, ∀ b ∈ cFin C2, (a ∩ b).Nonempty := by
    intro C1 C2 hne a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxC1 := (Finset.mem_filter.mp hx).2; have hyC2 := (Finset.mem_filter.mp hy).2
    have hxy_ne : x ≠ y := fun h => hne (hxC1 ▸ hyC2 ▸ h ▸ rfl)
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
    have hadj : G.Adj x y := (disjGraph_adj x y).mpr ⟨hxy_ne, hdisj⟩
    exact hne (hxC1.symm.trans ((SimpleGraph.ConnectedComponent.sound
      ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).trans hyC2))
  let oddComps := Finset.univ.filter fun C : Comp => Odd (cFin C).card
  have hodd_card : oddComps.card = G.oddComponents.ncard := by
    rw [hodd_split, Finset.card_filter]
    refine Finset.sum_congr rfl fun C _ => by rw [hcFin_card]
  have hdeg (v : Point) : (H.filter fun b => v ∈ b).card ≤ 5 := by
    have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (h3 a ha).ge) hlin v
    change (H.filter fun b => v ∈ b).card * 2 ≤ 11 at this; omega
  have hsingle (C : Comp) (hC : (cFin C).card = 1) (d : ℕ)
      (hd : ∀ v, (H.filter fun b => v ∈ b).card ≤ d) : H.card - 1 ≤ 3 * (d - 1) := by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (cFin C).card)
    have hbH := hcFin_sub C hb
    have hmeet : ∀ a ∈ H.erase b, (b ∩ a).Nonempty := by
      intro a ha
      let A : ↑H := ⟨a, mem_of_mem_erase ha⟩
      have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hne : C ≠ G.connectedComponentMk A := by
        intro heq
        have hsub : ({a, b} : Space) ⊆ cFin C := by
          rw [heq] at hb ⊢; exact insert_subset_iff.mpr ⟨haC, singleton_subset_iff.mpr hb⟩
        have := card_le_card hsub; rw [card_pair (mem_erase.mp ha).1, hC] at this; omega
      exact hcFin_meet C _ hne b hb a haC
    have heq : (H.erase b).filter (fun a => (b ∩ a).Nonempty) = H.erase b := filter_true_of_mem hmeet
    have hcount := block_inter_deg_eq hlin hbH
    rw [heq, card_erase_of_mem hbH] at hcount
    calc H.card - 1 = ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) := hcount
      _ ≤ ∑ _v ∈ b, (d - 1) := sum_le_sum fun v _ => Nat.sub_le_sub_right (hd v) 1
      _ = 3 * (d - 1) := by simp [h3 b hbH]
  have hlarge (d : ℕ) (hd : ∀ C ∈ oddComps, d ≤ (cFin C).card) : d * oddComps.card ≤ H.card := by
    calc d * oddComps.card = ∑ _C ∈ oddComps, d := by simp [mul_comm]
      _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum hd
      _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = H.card := by simpa only [hcFin_card] using hcard_split
  have hodd3 (C : Comp) (hC : C ∈ oddComps) (hn : (cFin C).card ≠ 1) : 3 ≤ (cFin C).card := by
    obtain ⟨i, hi⟩ := (mem_filter.mp hC).2; omega
  have houtside (C : Comp) (hn : 1 < (cFin C).card) : H.card - (cFin C).card ≤ 9 := by
    have : Nontrivial C.supp := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [hcFin_card] at hn)
    obtain ⟨a, ha⟩ := C.nonempty_supp
    obtain ⟨b, hab⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
    change G.Adj a b.1 at hab
    have hbound := E19Wave5.adj_card_mul_ge_outside H hlin C (A := ⟨a, ha⟩) (B := b) hab
    change H.card - Fintype.card C.supp ≤ a.1.card * b.1.1.card at hbound
    rw [← hcFin_card C, h3 a.1 a.2, h3 b.1.1 b.1.2] at hbound; exact hbound
  -- Case 1: H.card <= 12
  by_cases hH12 : H.card ≤ 12
  · have hncomp : 4 ≤ Fintype.card Comp := by
      have := card_le_card (subset_univ oddComps); rw [card_univ, hodd_card] at this; omega
    have hdeg3 (v : Point) : (H.filter fun b => v ∈ b).card ≤ 3 := by
      by_contra hv
      let star := H.filter fun b => v ∈ b
      have hstar (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) (S : Space) (hS : S ⊆ star)
          (hm : ∀ a ∈ S, (a ∩ B).Nonempty) : S.card ≤ (B ∩ S.biUnion id).card := by
        choose p hp using hm
        let f : S → ↑(B ∩ S.biUnion id) := fun a => ⟨p a.1 a.2, mem_inter.mpr
          ⟨(mem_inter.mp (hp a.1 a.2)).2, mem_biUnion.mpr ⟨a.1, a.2, (mem_inter.mp (hp a.1 a.2)).1⟩⟩⟩
        have hf : Function.Injective f := by
          intro a b hab; apply Subtype.ext
          have heq : p a.1 a.2 = p b.1 b.2 := congrArg Subtype.val hab
          have hva := (mem_filter.mp (hS a.2)).2; have hvb := (mem_filter.mp (hS b.2)).2
          have hpa := mem_inter.mp (hp a.1 a.2); have hpb := mem_inter.mp (hp b.1 b.2)
          exact pair_eq_block hlin (fun h : p a.1 a.2 = v => hvB (h ▸ hpa.2))
            (mem_filter.mp (hS a.2)).1 (mem_filter.mp (hS b.2)).1 hpa.1 hva (heq ▸ hpb.1) hvb
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
      have hhit (C : Comp) : ∃ a ∈ cFin C, v ∈ a := by
        by_contra hC
        obtain ⟨B, hB⟩ := C.nonempty_supp
        have hBC : B.1 ∈ cFin C := mem_image.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩, rfl⟩
        have hvB : v ∉ B.1 := fun h => hC ⟨_, hBC, h⟩
        have hm (a : Block) (ha : a ∈ star) : (a ∩ B.1).Nonempty := by
          let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
          have hAC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          exact hcFin_meet _ C (fun heq => hC ⟨a, heq ▸ hAC, (mem_filter.mp ha).2⟩) a hAC B.1 hBC
        have := (hstar B.1 B.2 hvB star (Subset.refl _) hm).trans (card_le_card inter_subset_left)
        rw [h3 B.1 B.2] at this; exact hv this
      have hcover (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) :
          Fintype.card Comp ≤ 4 ∧ (star \ cFin (G.connectedComponentMk (⟨B, hBH⟩ : ↑H))).card = 3 ∧
            B ⊆ (star \ cFin (G.connectedComponentMk (⟨B, hBH⟩ : ↑H))).biUnion id := by
        let C₀ : Comp := G.connectedComponentMk (⟨B, hBH⟩ : ↑H)
        have hBC : B ∈ cFin C₀ := mem_image.mpr ⟨⟨B, hBH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        let other := (univ : Finset Comp).erase C₀
        let S := star \ cFin C₀
        have chooseStar (C : other) : ∃ a ∈ S, a ∈ cFin C.1 := by
          obtain ⟨a, haC, hva⟩ := hhit C.1; have hn := (mem_erase.mp C.2).1
          exact ⟨a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hcFin_sub _ haC, hva⟩,
            fun ha₀ => disjoint_left.mp (hcFin_disj _ _ hn) haC ha₀⟩, haC⟩
        let f : other → S := fun C => ⟨(chooseStar C).choose, (chooseStar C).choose_spec.1⟩
        have hf : Function.Injective f := by
          intro C D heq; apply Subtype.ext; by_contra hn
          have he : (chooseStar C).choose = (chooseStar D).choose := congrArg Subtype.val heq
          exact disjoint_left.mp (hcFin_disj _ _ hn) (chooseStar C).choose_spec.2 (he ▸ (chooseStar D).choose_spec.2)
        have hother : other.card ≤ S.card := by simpa using Fintype.card_le_of_injective f hf
        have hother_card : other.card = Fintype.card Comp - 1 := by
          change ((univ : Finset Comp).erase C₀).card = _; rw [card_erase_of_mem (mem_univ C₀), card_univ]
        have hm (a : Block) (ha : a ∈ S) : (a ∩ B).Nonempty := by
          obtain ⟨haS, ha₀⟩ := mem_sdiff.mp ha
          let A : ↑H := ⟨a, (mem_filter.mp haS).1⟩
          have hAC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          exact hcFin_meet _ _ (fun h : G.connectedComponentMk A = C₀ => ha₀ (h ▸ hAC)) a hAC B hBC
        have hS := hstar B hBH hvB S sdiff_subset hm
        have hsub : B ∩ S.biUnion id ⊆ B := inter_subset_left
        have hcap := card_le_card hsub
        rw [h3 B hBH] at hcap
        have hs_eq : B ∩ S.biUnion id = B := eq_of_subset_of_card_le hsub (by rw [h3 B hBH]; omega)
        exact ⟨by omega, by change S.card = 3; omega, fun p hp => (mem_inter.mp (hs_eq.symm ▸ hp)).2⟩
      obtain ⟨B₀, hB₀⟩ : (H \ star).Nonempty := by
        apply card_pos.mp
        have hc := card_sdiff_add_card_eq_card (show star ⊆ H from filter_subset _ _)
        have := hdeg v; change star.card ≤ 5 at this; omega
      obtain ⟨hB₀H, hB₀n⟩ := mem_sdiff.mp hB₀
      have hvB₀ : v ∉ B₀ := fun h => hB₀n (mem_filter.mpr ⟨hB₀H, h⟩)
      have hcomp4 := (hcover B₀ hB₀H hvB₀).1
      have hH12eq : H.card = 12 := by
        have hcard := card_le_card (subset_univ oddComps); rw [card_univ, hodd_card] at hcard; omega
      have hstar5 : star.card ≤ 5 := hdeg v
      by_cases hst4 : star.card = 4
      · -- All blocks of H lie inside star.biUnion id (size <= 9), contradicting no_12_on_9_inside_14!
        have hsubW : H.biUnion id ⊆ insert v (star.biUnion fun a => a.erase v) := by
          intro p hp
          by_cases hpv : p = v
          · exact mem_insert.mpr (Or.inl hpv)
          obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
          have hpa' : p ∈ star.biUnion id := by
            by_cases hva : v ∈ a
            · exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩, hpa⟩
            · have hsub' := (hcover a ha hva).2.2 hpa
              obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hsub'
              exact mem_biUnion.mpr ⟨b, (mem_sdiff.mp hb).1, hpb⟩
          obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hpa'
          exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨b, hb, mem_erase.mpr ⟨hpv, hpb⟩⟩))
        have hW9 : (insert v (star.biUnion fun a => a.erase v)).card ≤ 9 := by
          refine (card_insert_le _ _).trans ?_
          have hstar2 : (star.biUnion fun a => a.erase v).card ≤ 2 * star.card := by
            refine card_biUnion_le.trans ?_
            rw [mul_comm, ← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
          omega
        exact hnoag H hHT hH12eq ((card_le_card hsubW).trans hW9)
      · -- star.card = 5: every B ∈ H \ star sits in a comp C₀ with |star ∩ C₀| = 2,
        -- so ALL 7 blocks of H \ star live in ONE comp C₀ and inside the 6-set (star \ C₀).biUnion (erase v)!
        have hst5 : star.card = 5 := by change ¬ star.card ≤ 3 at hv; omega
        let C₀ : Comp := G.connectedComponentMk (⟨B₀, hB₀H⟩ : ↑H)
        let S₀ := star \ cFin C₀
        have hS₀3 : S₀.card = 3 := (hcover B₀ hB₀H hvB₀).2.1
        have hC₀_star : (star ∩ cFin C₀).card = 2 := by
          have := card_sdiff_add_card_inter star (cFin C₀); change S₀.card + _ = star.card at this; omega
        have hall_in_C₀ : ∀ B (hB : B ∈ H \ star), G.connectedComponentMk (⟨B, (mem_sdiff.mp hB).1⟩ : ↑H) = C₀ := by
          intro B hB
          obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
          have hvB : v ∉ B := fun h => hBn (mem_filter.mpr ⟨hBH, h⟩)
          let CB : Comp := G.connectedComponentMk (⟨B, hBH⟩ : ↑H)
          by_contra hne
          have hSB : (star \ cFin CB).card = 3 := (hcover B hBH hvB).2.1
          have hCB_star : (star ∩ cFin CB).card = 2 := by
            have := card_sdiff_add_card_inter star (cFin CB); omega
          have hsum_star : ∑ C : Comp, (star ∩ cFin C).card = star.card := by
            have hpw : ((univ : Finset Comp) : Set Comp).PairwiseDisjoint (fun C => star ∩ cFin C) := fun C1 _ C2 _ h12 =>
              disjoint_left.mpr fun a h1 h2 => disjoint_left.mp (hcFin_disj C1 C2 h12) (mem_inter.mp h1).2 (mem_inter.mp h2).2
            have hun : (univ : Finset Comp).biUnion (fun C => star ∩ cFin C) = star := by
              ext a; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
              constructor
              · rintro ⟨_, ha, _⟩; exact ha
              · intro ha; exact ⟨G.connectedComponentMk ⟨a, (mem_filter.mp ha).1⟩, ha,
                  mem_image.mpr ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
            calc ∑ C : Comp, (star ∩ cFin C).card
                = ((univ : Finset Comp).biUnion fun C => star ∩ cFin C).card := (card_biUnion hpw).symm
              _ = star.card := by rw [hun]
          have hge1 : ∀ C : Comp, 1 ≤ (star ∩ cFin C).card := fun C => by
            obtain ⟨a, haC, hva⟩ := hhit C
            exact card_pos.mpr ⟨a, mem_inter.mpr ⟨mem_filter.mpr ⟨hcFin_sub C haC, hva⟩, haC⟩⟩
          have h2others : ((univ : Finset Comp) \ {C₀, CB}).card = Fintype.card Comp - 2 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair (Ne.symm hne)]
          have hsum_ge : 2 + 2 + ((univ : Finset Comp) \ {C₀, CB}).card ≤ ∑ C : Comp, (star ∩ cFin C).card := by
            have hsplit : ∑ C : Comp, (star ∩ cFin C).card =
                (∑ C ∈ ({C₀, CB} : Finset Comp), (star ∩ cFin C).card) +
                ∑ C ∈ (univ : Finset Comp) \ {C₀, CB}, (star ∩ cFin C).card := by
              rw [← sum_union (disjoint_sdiff)]
              congr 1; ext C; simp
            rw [hsplit, sum_pair (Ne.symm hne), hC₀_star, hCB_star]
            have hrest : ((univ : Finset Comp) \ {C₀, CB}).card ≤
                ∑ C ∈ (univ : Finset Comp) \ {C₀, CB}, (star ∩ cFin C).card := by
              calc ((univ : Finset Comp) \ {C₀, CB}).card = ∑ _C ∈ (univ : Finset Comp) \ {C₀, CB}, 1 := by simp
                _ ≤ _ := sum_le_sum fun C _ => hge1 C
            omega
          omega
        let U₆ := S₀.biUnion fun a => a.erase v
        have hU₆_card : U₆.card ≤ 6 := by
          refine card_biUnion_le.trans (le_of_eq ?_)
          calc ∑ a ∈ S₀, (a.erase v).card = ∑ _a ∈ S₀, 2 := sum_congr rfl fun a ha => by
                have has := (mem_sdiff.mp ha).1
                rw [card_erase_of_mem (mem_filter.mp has).2, h3 a (mem_filter.mp has).1]
            _ = 6 := by simp [hS₀3]
        have hsubU₆ : (H \ star).biUnion id ⊆ U₆ := by
          intro p hp
          obtain ⟨B, hB, hpB⟩ := mem_biUnion.mp hp
          obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
          have hvB : v ∉ B := fun h => hBn (mem_filter.mpr ⟨hBH, h⟩)
          have hCeq : G.connectedComponentMk (⟨B, hBH⟩ : ↑H) = C₀ := hall_in_C₀ B hB
          have hpS := (hcover B hBH hvB).2.2 hpB
          rw [hCeq] at hpS
          obtain ⟨a, haS₀, hpa⟩ := mem_biUnion.mp hpS
          exact mem_biUnion.mpr ⟨a, haS₀, mem_erase.mpr ⟨fun h => hvB (h ▸ hpB), hpa⟩⟩
        have h7 : (H \ star).card = 7 := by
          rw [card_sdiff_of_subset (filter_subset _ _), hH12eq, hst5]
        have hle4 := six_pts_le_four_triples (fun a ha => h3 a (mem_sdiff.mp ha).1)
          (fun a ha b hb => hlin a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1) hU₆_card hsubU₆
        omega
    have h3odd := hlarge 3 fun C hC => hodd3 C hC (fun hn => by have := hsingle C hn 3 hdeg3; omega)
    by_cases h11 : H.card ≤ 11
    · omega
    have hH12eq : H.card = 12 := by omega
    have h5odd := hlarge 5 fun C hC => by
      have hthree := hodd3 C hC (fun hn => by have := hsingle C hn 3 hdeg3; omega)
      by_contra! hsmall
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (cFin C).card)
      have hbH := hcFin_sub C hb
      have hs : H \ cFin C ⊆ (H.erase b).filter (fun a => (b ∩ a).Nonempty) := by
        intro a ha; obtain ⟨haH, haC⟩ := mem_sdiff.mp ha
        let A : ↑H := ⟨a, haH⟩
        have hAmem : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => haC (h.symm ▸ hb), haH⟩,
          hcFin_meet _ _ (fun h => haC (by rw [h]; exact hAmem)) _ hb _ hAmem⟩
      have hcount := block_inter_deg_eq hlin hbH
      have hbound : ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) ≤ 6 := by
        calc _ ≤ ∑ _v ∈ b, 2 := sum_le_sum fun v _ => by have := hdeg3 v; omega
          _ = 6 := by simp [h3 b hbH]
      have hn := card_le_card hs; rw [hcount, card_sdiff_of_subset (hcFin_sub C)] at hn
      have := hn.trans hbound; omega
    omega
  -- Case 2: H.card = 13 or H.card = 14
  by_cases hH13 : H.card = 13
  · -- H.card = 13, oddComps.card >= 3!
    have hodd3ge : 3 ≤ oddComps.card := by omega
    have hnon_ge5 (C : Comp) (hC : C ∈ oddComps) (hn : (cFin C).card ≠ 1) : 5 ≤ (cFin C).card := by
      have h3c := hodd3 C hC hn
      have hout := houtside C (by omega)
      obtain ⟨k, hk⟩ := (mem_filter.mp hC).2
      omega
    -- At most 1 singleton component at H.card = 13!
    let singles := oddComps.filter fun C => (cFin C).card = 1
    have hsing_le1 : singles.card ≤ 1 := by
      by_contra! h2
      obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := one_lt_card.mp h2
      have h1_card : (cFin C₁).card = 1 := (mem_filter.mp hC₁).2
      have h2_card : (cFin C₂).card = 1 := (mem_filter.mp hC₂).2
      obtain ⟨b₁, hb₁⟩ := card_eq_one.mp h1_card
      obtain ⟨b₂, hb₂⟩ := card_eq_one.mp h2_card
      have hb₁C : b₁ ∈ cFin C₁ := hb₁ ▸ mem_singleton_self _
      have hb₂C : b₂ ∈ cFin C₂ := hb₂ ▸ mem_singleton_self _
      have hb₁H : b₁ ∈ H := hcFin_sub C₁ hb₁C
      have hb₂H : b₂ ∈ H := hcFin_sub C₂ hb₂C
      have hb12_ne : b₁ ≠ b₂ := fun h => disjoint_left.mp (hcFin_disj C₁ C₂ hne) hb₁C (h ▸ hb₂C)
      -- Every vertex of b₁ has deg_H = 5 (since b₁ meets all 12 other triples)
      have hb₁_deg5 (v : Point) (hv : v ∈ b₁) : (H.filter fun a => v ∈ a).card = 5 := by
        have hmeet : ∀ a ∈ H.erase b₁, (b₁ ∩ a).Nonempty := by
          intro a ha
          let A : ↑H := ⟨a, mem_of_mem_erase ha⟩
          have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          have hCne : C₁ ≠ G.connectedComponentMk A := fun h => by
            rw [← h, hb₁, mem_singleton] at haC; exact (mem_erase.mp ha).1 haC
          exact hcFin_meet C₁ _ hCne b₁ hb₁C a haC
        have hcnt := block_inter_deg_eq hlin hb₁H
        rw [filter_true_of_mem hmeet, card_erase_of_mem hb₁H, hH13] at hcnt
        by_contra hne5
        have hlt : (H.filter fun a => v ∈ a).card - 1 ≤ 3 := by have := hdeg v; omega
        have hsum_le : ∑ w ∈ b₁, ((H.filter fun a => w ∈ a).card - 1) ≤ 11 := by
          rw [← sum_erase_add _ _ hv]
          have hrest : ∑ w ∈ b₁.erase v, ((H.filter fun a => w ∈ a).card - 1) ≤ 8 := by
            calc _ ≤ ∑ _w ∈ b₁.erase v, 4 := sum_le_sum fun w _ => by have := hdeg w; omega
              _ = 8 := by rw [sum_const, card_erase_of_mem hv, h3 b₁ hb₁H]; decide
          omega
        omega
      -- Pick u ∈ b₁ \ b₂: u has 4 triples in H \ {b₁}, all ≠ b₂, each meeting b₂ \ {x} (size 2)!
      have hb12_inter : (b₁ ∩ b₂).card = 1 := by
        have h1 : 1 ≤ (b₁ ∩ b₂).card := card_pos.mpr (hcFin_meet C₁ C₂ hne b₁ hb₁C b₂ hb₂C)
        have hle := hlin b₁ hb₁H b₂ hb₂H hb12_ne; omega
      have hdiff_pos : 0 < (b₁ \ b₂).card := by
        have := card_sdiff_add_card_inter b₁ b₂; rw [h3 b₁ hb₁H, hb12_inter] at this; omega
      obtain ⟨u, hu⟩ := card_pos.mp hdiff_pos
      obtain ⟨hub₁, hunotb₂⟩ := mem_sdiff.mp hu
      let Su := (H.filter fun a => u ∈ a).erase b₁
      have hSu4 : Su.card = 4 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁H, hub₁⟩), hb₁_deg5 u hub₁]
      -- Every a ∈ Su is ≠ b₂ (since u ∉ b₂) and meets b₂ at a point of b₂ \ b₁ (size 2)!
      have hpick : ∀ a ∈ Su, ∃ w ∈ b₂ \ b₁, w ∈ a := by
        intro a ha
        obtain ⟨hab₁, haF⟩ := mem_erase.mp ha
        obtain ⟨haH, hua⟩ := mem_filter.mp haF
        have hab₂ : a ≠ b₂ := fun h => hunotb₂ (h ▸ hua)
        let A : ↑H := ⟨a, haH⟩
        have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hCne : C₂ ≠ G.connectedComponentMk A := fun h => by
          rw [← h, hb₂, mem_singleton] at haC; exact hab₂ haC
        obtain ⟨w, hw⟩ := hcFin_meet C₂ _ hCne b₂ hb₂C a haC
        obtain ⟨hwb₂, hwa⟩ := mem_inter.mp hw
        have hwnotb₁ : w ∉ b₁ := fun hwb₁ => by
          have hwu : w ≠ u := fun h => hunotb₂ (h ▸ hwb₂)
          exact hab₁ (pair_eq_block hlin hwu haH hb₁H hwa hua hwb₁ hub₁)
        exact ⟨w, mem_sdiff.mpr ⟨hwb₂, hwnotb₁⟩, hwa⟩
      choose g hg using hpick
      let fn : Su → ↑(b₂ \ b₁) := fun a => ⟨g a.1 a.2, (hg a.1 a.2).1⟩
      have hinj : Function.Injective fn := by
        intro a1 a2 heq; apply Subtype.ext
        have hge : g a1.1 a1.2 = g a2.1 a2.2 := congrArg Subtype.val heq
        have hne_u : g a1.1 a1.2 ≠ u := fun h => hunotb₂ (h ▸ (mem_sdiff.mp (hg a1.1 a1.2).1).1)
        exact pair_eq_block hlin hne_u (mem_filter.mp (mem_erase.mp a1.2).2).1
          (mem_filter.mp (mem_erase.mp a2.2).2).1
          (hg a1.1 a1.2).2 (mem_filter.mp (mem_erase.mp a1.2).2).2
          (hge ▸ (hg a2.1 a2.2).2) (mem_filter.mp (mem_erase.mp a2.2).2).2
      have hle := Fintype.card_le_of_injective fn hinj
      have hb2_diff : (b₂ \ b₁).card = 2 := by
        have := card_sdiff_add_card_inter b₂ b₁; rw [inter_comm, hb12_inter, h3 b₂ hb₂H] at this; omega
      simp only [Fintype.card_coe, hSu4, hb2_diff] at hle; omega
    -- Now singles.card <= 1, and every non-singleton odd comp has size >= 5!
    -- Since oddComps.card >= 3 and H.card = 13:
    -- singles.card = 1 and oddComps \ singles has 2 comps C₁, C₂ with sizes 5 and 7 (sum 12)!
    let nonSing := oddComps \ singles
    have hns_card : nonSing.card + singles.card = oddComps.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have hsum_odd : ∑ C ∈ oddComps, (cFin C).card ≤ 13 := by
      calc ∑ C ∈ oddComps, (cFin C).card ≤ ∑ C : Comp, (cFin C).card :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        _ = 13 := by simpa only [hcFin_card, hH13] using hcard_split
    have hns_ge5 : ∀ C ∈ nonSing, 5 ≤ (cFin C).card := fun C hC =>
      hnon_ge5 C (mem_sdiff.mp hC).1 (fun h => (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨(mem_sdiff.mp hC).1, h⟩))
    have hns_sum : 5 * nonSing.card ≤ ∑ C ∈ nonSing, (cFin C).card := by
      calc 5 * nonSing.card = ∑ _C ∈ nonSing, 5 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum hns_ge5
    have hns_le13 : ∑ C ∈ nonSing, (cFin C).card ≤ 13 :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.zero_le _).trans hsum_odd
    have hsing1 : singles.card = 1 := by omega
    have hns2 : nonSing.card = 2 := by omega
    obtain ⟨Cs, hCs⟩ := card_eq_one.mp hsing1
    obtain ⟨C₁, C₂, hC12, hns_eq⟩ := card_eq_two.mp hns2
    have hCs_mem : Cs ∈ singles := hCs ▸ mem_singleton_self _
    have hC1_mem : C₁ ∈ nonSing := hns_eq ▸ mem_insert_self _ _
    have hC2_mem : C₂ ∈ nonSing := hns_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hCs_ne_C1 : Cs ≠ C₁ := fun h => (mem_sdiff.mp hC1_mem).2 (h ▸ hCs_mem)
    have hCs_ne_C2 : Cs ≠ C₂ := fun h => (mem_sdiff.mp hC2_mem).2 (h ▸ hCs_mem)
    obtain ⟨b, hb⟩ := card_eq_one.mp (mem_filter.mp hCs_mem).2
    have hbC : b ∈ cFin Cs := hb ▸ mem_singleton_self _
    have hbH : b ∈ H := hcFin_sub Cs hbC
    have hsum12 : (cFin C₁).card + (cFin C₂).card ≤ 12 := by
      have hsub3 : ({Cs, C₁, C₂} : Finset Comp) ⊆ oddComps := by
        intro C hC; simp only [mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact (mem_filter.mp hCs_mem).1
        · exact (mem_sdiff.mp hC1_mem).1
        · exact (mem_sdiff.mp hC2_mem).1
      have hs3 := (sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ => Nat.zero_le _).trans hsum_odd
      rw [sum_insert (by simp [hCs_ne_C1, hCs_ne_C2]), sum_pair hC12, (mem_filter.mp hCs_mem).2] at hs3
      omega
    have hC1_ge5 := hns_ge5 C₁ hC1_mem
    have hC2_ge5 := hns_ge5 C₂ hC2_mem
    -- Wait: C₁ and C₂ are both odd and >= 5 and sum <= 12, so could be (5, 5) or (5, 7) or (7, 5)!
    -- Wait: if (5, 5), then 1 + 5 + 5 = 11, leaving an EVEN component of size 2 — impossible since houtside gives 13 - 2 = 11 <= 9!
    have hno_even : (cFin C₁).card + (cFin C₂).card = 12 := by
      by_contra hlt
      have hex : ∃ Ce : Comp, Ce ∉ ({Cs, C₁, C₂} : Finset Comp) := by
        by_contra! hall
        have hun : (univ : Finset Comp) = {Cs, C₁, C₂} := by ext C; simp [hall C]
        have htot : ∑ C : Comp, (cFin C).card = 13 := by simpa only [hcFin_card, hH13] using hcard_split
        rw [hun, sum_insert (by simp [hCs_ne_C1, hCs_ne_C2]), sum_pair hC12, (mem_filter.mp hCs_mem).2] at htot
        omega
      obtain ⟨Ce, hCe⟩ := hex
      have hCe_pos : 1 ≤ (cFin Ce).card := by
        rw [hcFin_card]; exact Fintype.card_pos_iff.mpr Ce.nonempty_supp.coe_sort
      have hCe_even : Even (cFin Ce).card := by
        by_contra hne
        have hodd : Ce ∈ oddComps := mem_filter.mpr ⟨mem_univ _, Nat.not_even_iff_odd.mp hne⟩
        have : oddComps = {Cs, C₁, C₂} := by
          ext C; simp only [mem_insert, mem_singleton]
          constructor
          · intro hC
            by_cases hsC : C ∈ singles
            · left; exact mem_singleton.mp (hCs ▸ hsC)
            · right
              have hmem : C ∈ nonSing := mem_sdiff.mpr ⟨hC, hsC⟩
              rw [hns_eq] at hmem; simpa [mem_insert, mem_singleton] using hmem
          · rintro (rfl | rfl | rfl)
            · exact (mem_filter.mp hCs_mem).1
            · exact (mem_sdiff.mp hC1_mem).1
            · exact (mem_sdiff.mp hC2_mem).1
        rw [this] at hodd; exact hCe hodd
      have hCe_ge2 : 2 ≤ (cFin Ce).card := by obtain ⟨k, hk⟩ := hCe_even; omega
      have hCe_out := houtside Ce (by omega)
      have hsub4 : ({Ce, Cs, C₁, C₂} : Finset Comp) ⊆ univ := subset_univ _
      have hs4 : ∑ C ∈ ({Ce, Cs, C₁, C₂} : Finset Comp), (cFin C).card ≤ 13 := by
        calc _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum_of_subset_of_nonneg hsub4 fun _ _ _ => Nat.zero_le _
          _ = 13 := by simpa only [hcFin_card, hH13] using hcard_split
      rw [sum_insert hCe, sum_insert (by simp [hCs_ne_C1, hCs_ne_C2]), sum_pair hC12, (mem_filter.mp hCs_mem).2] at hs4
      omega
    -- Now one of C₁, C₂ has size 7 and the other has size 5!
    -- Show: for ANY pair of non-singleton comps (A, B) with A != B, Cs != A, Cs != B: |B| <= 6!
    have hle6 (A B : Comp) (hAB : A ≠ B) (hCsA : Cs ≠ A) (hCsB : Cs ≠ B) (hAgt : 1 < (cFin A).card) :
        (cFin B).card ≤ 6 := by
      obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := two_disjoint_of_comp_gt_one A hAgt
      have hsubB : cFin B ⊆ b.biUnion (fun v => (cFin B).filter fun t => v ∈ t) := by
        intro t ht
        obtain ⟨v, hv⟩ := hcFin_meet Cs B hCsB b hbC t ht
        exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨ht, (mem_inter.mp hv).2⟩⟩
      have hdeg2 (v : Point) (hv : v ∈ b) : ((cFin B).filter fun t => v ∈ t).card ≤ 2 := by
        have hex_miss : ∃ a ∈ cFin A, v ∉ a := by
          by_cases hv1 : v ∈ a₁
          · exact ⟨a₂, ha₂, disjoint_left.mp ha12 hv1⟩
          · exact ⟨a₁, ha₁, hv1⟩
        obtain ⟨a, haA, hva⟩ := hex_miss
        have hab_inter : 1 ≤ (a ∩ b).card := card_pos.mpr (by rw [inter_comm]; exact hcFin_meet Cs A hCsA b hbC a haA)
        have ha_sdiff : (a \ b).card ≤ 2 := by
          have := card_sdiff_add_card_inter a b; rw [h3 a (hcFin_sub A haA)] at this; omega
        let S := (cFin B).filter fun t => v ∈ t
        have hpick : ∀ t ∈ S, ∃ w ∈ a \ b, w ∈ t := by
          intro t ht
          obtain ⟨htB, hvt⟩ := mem_filter.mp ht
          obtain ⟨w, hw⟩ := hcFin_meet A B hAB a haA t htB
          obtain ⟨hwa, hwt⟩ := mem_inter.mp hw
          have hwnotb : w ∉ b := fun hwb => by
            have hwv : w ≠ v := fun h => hva (h ▸ hwa)
            have ht_eq := pair_eq_block hlin hwv (hcFin_sub B htB) hbH hwt hvt hwb hv
            exact disjoint_left.mp (hcFin_disj Cs B hCsB) hbC (ht_eq ▸ htB)
          exact ⟨w, mem_sdiff.mpr ⟨hwa, hwnotb⟩, hwt⟩
        choose g hg using hpick
        let fn : S → ↑(a \ b) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
        have hinj : Function.Injective fn := by
          intro t1 t2 heq; apply Subtype.ext
          have hge : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
          have hwv : g t1.1 t1.2 ≠ v := fun h => hva (h ▸ (mem_sdiff.mp (hg t1.1 t1.2).1).1)
          exact pair_eq_block hlin hwv (hcFin_sub B (mem_filter.mp t1.2).1) (hcFin_sub B (mem_filter.mp t2.2).1)
            (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hge ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
        have hle := Fintype.card_le_of_injective fn hinj
        simp only [Fintype.card_coe] at hle
        exact hle.trans ha_sdiff
      calc (cFin B).card ≤ (b.biUnion fun v => (cFin B).filter fun t => v ∈ t).card := card_le_card hsubB
        _ ≤ ∑ v ∈ b, ((cFin B).filter fun t => v ∈ t).card := card_biUnion_le
        _ ≤ ∑ _v ∈ b, 2 := sum_le_sum hdeg2
        _ = 6 := by simp [h3 b hbH]
    have h1 := hle6 C₁ C₂ hC12 hCs_ne_C1 hCs_ne_C2 (by omega)
    have h2 := hle6 C₂ C₁ hC12.symm hCs_ne_C2 hCs_ne_C1 (by omega)
    obtain ⟨k1, hk1⟩ := (mem_filter.mp (mem_sdiff.mp hC1_mem).1).2
    omega
  -- Case 3: H.card = 14!
  have hH14eq : H.card = 14 := by omega
  have hodd2ge : 2 ≤ oddComps.card := by omega
  have hall_ge5 (C : Comp) : 5 ≤ (cFin C).card := by
    have hpos : 1 ≤ (cFin C).card := by rw [hcFin_card]; exact Fintype.card_pos_iff.mpr C.nonempty_supp.coe_sort
    have hne1 : (cFin C).card ≠ 1 := fun h1 => by have := hsingle C h1 5 hdeg; omega
    have hout := houtside C (by omega)
    omega
  have hcomp_le2 : Fintype.card Comp ≤ 2 := by
    have hsum : ∑ C : Comp, (cFin C).card = 14 := by simpa only [hcFin_card, hH14eq] using hcard_split
    have hge : 5 * Fintype.card Comp ≤ 14 := by
      calc 5 * Fintype.card Comp = ∑ _C : Comp, 5 := by simp [mul_comm]
        _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum fun C _ => hall_ge5 C
        _ = 14 := hsum
    omega
  have hodd2 : oddComps.card = 2 := by
    have := card_le_card (subset_univ oddComps); rw [card_univ] at this; omega
  obtain ⟨C₁, C₂, hC12, hodd_eq⟩ := card_eq_two.mp hodd2
  have huniv_eq : (univ : Finset Comp) = {C₁, C₂} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, card_pair hC12]; omega)).symm
  have hsum14 : (cFin C₁).card + (cFin C₂).card = 14 := by
    have hsum : ∑ C : Comp, (cFin C).card = 14 := by simpa only [hcFin_card, hH14eq] using hcard_split
    rw [huniv_eq, sum_pair hC12] at hsum; exact hsum
  have hC1_mem : C₁ ∈ oddComps := hodd_eq ▸ mem_insert_self _ _
  have hC1_gt : 1 < ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C₁).image Subtype.val).card := by
    change 1 < (cFin C₁).card; have := hall_ge5 C₁; omega
  have hC2_gt : 1 < ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C₂).image Subtype.val).card := by
    change 1 < (cFin C₂).card; have := hall_ge5 C₂; omega
  exact two_non_singleton_comps_14 hH14eq h3 hlin (hcFin_sub C₁) (hcFin_sub C₂)
    (hcFin_disj C₁ C₂ hC12) (hall_ge5 C₁) (hall_ge5 C₂) hsum14 (mem_filter.mp hC1_mem).2
    (hcFin_meet C₁ C₂ hC12)
    (two_disjoint_of_comp_gt_one C₁ hC1_gt)
    (two_disjoint_of_comp_gt_one C₂ hC2_gt)

lemma seven_coloring_or_ag23 {T : Space}
    (hT14 : T.card ≤ 14) (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T) :
    (∃ H ⊆ T, H.card = 12 ∧ (H.biUnion id).card ≤ 9) ∨
    ∃ c3 : ↑T → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 7, (T.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  by_cases hag : ∃ H ⊆ T, H.card = 12 ∧ (H.biUnion id).card ≤ 9
  · exact Or.inl hag
  · push Not at hag
    exact Or.inr (paired_coloring_of_no_violator T 7 (by omega) fun H hH =>
      no_tutte_violator_14_of_no_ag23 hT14 h3 hlin
        (fun K hKT hK12 h9 => absurd h9 (not_le.mpr (hag K hKT hK12))) H hH)



open E19NineStar in
theorem paired7_of_le14 {T : Space} (hT : Packing T) (hT14 : T.card ≤ 14)
    {x : Point} (huniq : ∀ y, d T y = 1 → y = x) :
    ∃ c3 : ↑T → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 7, (T.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  rcases seven_coloring_or_ag23 hT14 (Packing.size hT) (Packing.linear hT) with
    ⟨H, hHT, hH12, hW9⟩ | hc
  · exfalso
    let W := H.biUnion id
    have hW_le9 : W.card ≤ 9 := hW9
    have hout_ge3 : 3 ≤ (univ \ W).card := by
      rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin]; omega
    let HighOut := (univ \ W).filter fun v : Point => 2 ≤ d T v
    have hHighOut_ge2 : 2 ≤ HighOut.card := by
      let LowOut := (univ \ W).filter fun v : Point => d T v ≤ 1
      have hLow_le1 : LowOut.card ≤ 1 := by
        refine card_le_one.mpr fun u hu v hv => ?_
        have hu1 : d T u = 1 := le_antisymm (mem_filter.mp hu).2 (Packing.full hT u)
        have hv1 : d T v = 1 := le_antisymm (mem_filter.mp hv).2 (Packing.full hT v)
        exact (huniq u hu1).trans (huniq v hv1).symm
      have hpart : HighOut ∪ LowOut = univ \ W := by
        ext v; simp only [HighOut, LowOut, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hd : 2 ≤ d T v; exact Or.inl ⟨h, hd⟩; exact Or.inr ⟨h, by omega⟩
      have hdisj_hl : Disjoint HighOut LowOut := disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsum := card_union_of_disjoint hdisj_hl
      rw [hpart] at hsum; omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < HighOut.card)
    have huW : u ∉ W := (mem_sdiff.mp (mem_filter.mp hu).1).2
    have hvW : v ∉ W := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hsub_u : T.filter (fun a => u ∈ a) ⊆ T \ H := fun a ha =>
      mem_sdiff.mpr ⟨(mem_filter.mp ha).1, fun haH => huW (mem_biUnion.mpr ⟨a, haH, (mem_filter.mp ha).2⟩)⟩
    have hsub_v : T.filter (fun a => v ∈ a) ⊆ T \ H := fun a ha =>
      mem_sdiff.mpr ⟨(mem_filter.mp ha).1, fun haH => hvW (mem_biUnion.mpr ⟨a, haH, (mem_filter.mp ha).2⟩)⟩
    have hTH_le2 : (T \ H).card ≤ 2 := by rw [card_sdiff_of_subset hHT, hH12]; omega
    have hTH_eq2 : (T \ H).card = 2 := le_antisymm hTH_le2 ((mem_filter.mp hu).2.trans (card_le_card hsub_u))
    have heq_u : T.filter (fun a => u ∈ a) = T \ H :=
      eq_of_subset_of_card_le hsub_u (by rw [hTH_eq2]; exact (mem_filter.mp hu).2)
    have heq_v : T.filter (fun a => v ∈ a) = T \ H :=
      eq_of_subset_of_card_le hsub_v (by rw [hTH_eq2]; exact (mem_filter.mp hv).2)
    obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < (T \ H).card)
    have hu1 : u ∈ t1 := (Finset.mem_filter.mp (show t1 ∈ T.filter (fun a => u ∈ a) by rw [heq_u]; exact ht1)).2
    have hu2 : u ∈ t2 := (Finset.mem_filter.mp (show t2 ∈ T.filter (fun a => u ∈ a) by rw [heq_u]; exact ht2)).2
    have hv1 : v ∈ t1 := (Finset.mem_filter.mp (show t1 ∈ T.filter (fun a => v ∈ a) by rw [heq_v]; exact ht1)).2
    have hv2 : v ∈ t2 := (Finset.mem_filter.mp (show t2 ∈ T.filter (fun a => v ∈ a) by rw [heq_v]; exact ht2)).2
    have hsub2 : ({u, v} : Block) ⊆ t1 ∩ t2 := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hu1, hu2⟩
      · exact mem_inter.mpr ⟨hv1, hv2⟩
    have h2 := card_le_card hsub2; rw [card_pair huv] at h2
    have h1 := Packing.linear hT t1 (mem_sdiff.mp ht1).1 t2 (mem_sdiff.mp ht2).1 ht12
    omega
  · exact hc

end E19M14Color

namespace E19Ag23

open E19NineStar E19K7Core

/-- Helper: `SaturatedRecovery T` from a Compat7 matching where every hard tight edge contains a fixed vertex `v0`. -/
lemma recovery_of_hard_star {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Col7 → Spc} (hN : Compat7 T c N)
    (hdeg : ∀ v : Pt, d T v = 1 → 4 ≤ degN N v)
    (hdeg2 : ∀ v : Pt, d T v = 2 → 2 ≤ degN N v)
    (v0 : Pt)
    (hstar : ∀ u v : Pt, u ≠ v → v ∈ pNbr T u → ({u, v} : Blk) ∉ usedEdges N →
      d (PairsLocal (complete T) \ usedEdges N) u = 5 →
      d (PairsLocal (complete T) \ usedEdges N) v = 5 →
      d T u + d T v ≤ 5 → u = v0 ∨ v = v0) :
    SaturatedRecovery T := by
  have htrip : TriplesLocal (complete T) = T := triples_complete hT
  have htrip_mem : ∀ a, a ∈ TriplesLocal (complete T) → a ∈ T := fun a ha => htrip ▸ ha
  let c' : ↑(TriplesLocal (complete T)) → Col7 := fun A => c ⟨A.1, htrip_mem A.1 A.2⟩
  have hc' : ∀ A B : ↑(TriplesLocal (complete T)), A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B := fun A B hne hmeet =>
    hc ⟨A.1, htrip_mem A.1 A.2⟩ ⟨B.1, htrip_mem B.1 B.2⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
  let P := PairsLocal (complete T)
  let U := usedEdges N
  let E := P \ U
  have hU_sub : U ⊆ P := fun e he => by obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hN.sub i hi
  have hsplit : ∀ v : Pt, d E v + degN N v = d P v := fun v => by
    have h := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => v ∈ e) hU_sub)
    have heq : (P.filter fun e => v ∈ e) \ (U.filter fun e => v ∈ e) = E.filter (fun e => v ∈ e) := by
      ext e; simp only [E, mem_sdiff, mem_filter]; tauto
    rwa [heq] at h
  have hdE_le5 : ∀ v : Pt, d E v ≤ 5 := fun v => by
    have hsp := hsplit v
    have hpd := pair_deg_complete hT v
    change d P v + 2 * d T v = 11 at hpd
    have hfull := Packing.full hT v
    by_cases h1 : d T v = 1; have := hdeg v h1; omega
    by_cases h2 : d T v = 2; have := hdeg2 v h2; omega
    omega
  refine ⟨7, by decide, c', N, hc', hN.sub, hN.match_, fun A e he => hN.avoid ⟨A.1, htrip_mem A.1 A.2⟩ e he, hN.disj, ?_, ?_⟩
  · intro v; change d E v ≤ 12 - 7; have := hdE_le5 v; omega
  · intro B hB hBn
    change B ⊆ univ.filter (fun v => d E v = 5) at hB
    change ∃ v ∈ B, (E.filter fun e => v ∈ e ∧ e ⊆ B ∧ 2 + ∑ z ∈ e, d T z ≤ 7).card ≤ 1
    by_cases hB1 : B.card ≤ 1
    · obtain ⟨w, hwB⟩ := hBn
      refine ⟨w, hwB, ?_⟩
      have hemp : (E.filter fun e => w ∈ e ∧ e ⊆ B ∧ 2 + ∑ z ∈ e, d T z ≤ 7) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun e he => by
          obtain ⟨heE, _, heB, _⟩ := mem_filter.mp he
          have h2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
          have := card_le_card heB; omega
      rw [hemp, card_empty]; omega
    · have hge2 : 1 < B.card := by omega
      obtain ⟨w, hwB, hwv0⟩ : ∃ w ∈ B, w ≠ v0 := by
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hge2
        by_cases ha0 : a = v0
        · exact ⟨b, hb, fun h => hab (ha0.trans h.symm)⟩
        · exact ⟨a, ha, ha0⟩
      refine ⟨w, hwB, ?_⟩
      have hsub : (E.filter fun e => w ∈ e ∧ e ⊆ B ∧ 2 + ∑ z ∈ e, d T z ≤ 7) ⊆ {({w, v0} : Blk)} := by
        intro e he
        obtain ⟨heE, hwe, heB, hsum⟩ := mem_filter.mp he
        obtain ⟨heP, henU⟩ := mem_sdiff.mp heE
        have h2 : e.card = 2 := (mem_filter.mp heP).2
        obtain ⟨z, hzw, rfl⟩ := pair_other h2 hwe
        rw [sum_pair hzw.symm] at hsum
        have hw5 : d E w = 5 := (mem_filter.mp (hB hwB)).2
        have hz5 : d E z = 5 := (mem_filter.mp (hB (heB (by simp)))).2
        have hz_pn : z ∈ pNbr T w :=
          mem_filter.mpr ⟨mem_univ z, hzw, (mem_pairs_complete hT hzw.symm).mp heP⟩
        have hdisj := hstar w z hzw.symm hz_pn henU hw5 hz5 (by omega)
        rcases hdisj with hw0 | hz0
        · exact absurd hw0 hwv0
        · rw [hz0]; exact mem_singleton_self _
      exact (card_le_card hsub).trans (by simp)

end E19Ag23



namespace E19Leaf8H4Univ12

open E19NineStar E19K7Core E19Ag23

private lemma pick_from_sdiff {S F : Blk} (hlt : F.card < S.card) :
    ∃ w ∈ S, w ∉ F := by
  have hpos : 0 < (S \ F).card := by
    have := card_sdiff_add_card_inter S F
    have := card_le_card (inter_subset_right (s₁ := S) (s₂ := F))
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hpos
  exact ⟨w, (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩

private lemma deg_le_five {T : Spc} (hT : Packing T) (v : Pt) : d T v ≤ 5 := by
  have := pair_deg_complete hT v; omega

private lemma deg_star_cover {T : Spc} (hT : Packing T) {S : Spc} (hST : S ⊆ T) (v : Pt) :
    ((S.filter fun t => v ∈ t).biUnion fun t => t.erase v).card = 2 * d S v := by
  have hdisj : Set.PairwiseDisjoint (↑(S.filter fun t => v ∈ t) : Set Blk) (fun t => t.erase v) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro w hwa hwb
    have hwa' := mem_erase.mp hwa; have hwb' := mem_erase.mp hwb
    have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
    have hsub : ({v, w} : Blk) ⊆ a ∩ b := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_inter.mpr ⟨ha'.2, hb'.2⟩
      · exact mem_inter.mpr ⟨hwa'.2, hwb'.2⟩
    have h2 : ({v, w} : Blk).card = 2 := card_pair hwa'.1.symm
    have hlin := Packing.linear hT a (hST ha'.1) b (hST hb'.1) hab
    have := card_le_card hsub; omega
  rw [card_biUnion hdisj]
  calc ∑ t ∈ S.filter fun t => v ∈ t, (t.erase v).card
      = ∑ _t ∈ S.filter fun t => v ∈ t, 2 := sum_congr rfl fun t ht => by
        rw [card_erase_of_mem (mem_filter.mp ht).2, Packing.size hT t (hST (mem_filter.mp ht).1)]
    _ = 2 * d S v := by simp [d, mul_comm]

/-- Structural characterization of `Univ12` with two degree-1 vertices `x ≠ y`. -/
lemma univ12_structure {T : Spc} (hT : Packing T)
    {x y : Pt} (hyx : y ≠ x) (hx : d T x = 1) (hy : d T y = 1)
    (hT12 : T.card = 12) {b : Blk} (hb : b ∈ T) (hb_meet : ∀ a ∈ T, (b ∩ a).Nonempty) :
    ∃ (v1 v2 v3 z : Pt),
      v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
      b = {v1, v2, v3} ∧
      d T v1 = 5 ∧ d T v2 = 5 ∧ d T v3 = 4 ∧
      x ∉ b ∧ y ∉ b ∧ z ∉ b ∧ z ≠ x ∧ z ≠ y ∧ d T z = 2 ∧
      (∀ w : Pt, w ≠ x → w ≠ y → w ≠ z → 3 ≤ d T w) ∧
      (∀ w : Pt, w ∉ b → w ≠ x → w ≠ y → w ≠ z → d (T.erase b) w = 3) ∧
      d (T.erase b) v1 = 4 ∧ d (T.erase b) v2 = 4 ∧ d (T.erase b) v3 = 3 ∧
      ((∀ t ∈ T, ¬ (v1 ∈ t ∧ x ∈ t)) ∧ (∀ t ∈ T, ¬ (v2 ∈ t ∧ y ∈ t)) ∨
       (∀ t ∈ T, ¬ (v2 ∈ t ∧ x ∈ t)) ∧ (∀ t ∈ T, ¬ (v1 ∈ t ∧ y ∈ t))) ∧
      (∀ t ∈ T, ¬ (v3 ∈ t ∧ x ∈ t)) ∧ (∀ t ∈ T, ¬ (v3 ∈ t ∧ y ∈ t)) ∧
      (∀ t ∈ T, ¬ (v3 ∈ t ∧ z ∈ t)) ∧ (∀ t ∈ T, ¬ (x ∈ t ∧ y ∈ t)) := by
  have hb3 : b.card = 3 := Packing.size hT b hb
  obtain ⟨v1, hv1b⟩ := card_pos.mp (by omega : 0 < b.card)
  obtain ⟨v2, v3, hv23, hb_rem⟩ := card_eq_two.mp (by rw [card_erase_of_mem hv1b, hb3] : (b.erase v1).card = 2)
  have hv2_er : v2 ∈ b.erase v1 := hb_rem ▸ mem_insert_self v2 {v3}
  have hv3_er : v3 ∈ b.erase v1 := hb_rem ▸ mem_insert_of_mem (mem_singleton_self v3)
  have hv21 : v2 ≠ v1 := (mem_erase.mp hv2_er).1
  have hv31 : v3 ≠ v1 := (mem_erase.mp hv3_er).1
  have hv2b : v2 ∈ b := (mem_erase.mp hv2_er).2
  have hv3b : v3 ∈ b := (mem_erase.mp hv3_er).2
  have hb_eq : b = {v1, v2, v3} := by
    ext w; simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases h1 : w = v1; exact Or.inl h1
      have : w ∈ b.erase v1 := mem_erase.mpr ⟨h1, hw⟩
      rw [hb_rem] at this; exact Or.inr (by simpa using this)
    · rintro (rfl | rfl | rfl); exact hv1b; exact hv2b; exact hv3b
  let S := T.erase b
  have hST : S ⊆ T := erase_subset b T
  have hS11 : S.card = 11 := by rw [card_erase_of_mem hb, hT12]
  have hS_hit1 : ∀ a ∈ S, (a ∩ b).card = 1 := fun a ha => by
    have haT := mem_of_mem_erase ha
    have hab := (mem_erase.mp ha).1
    have hle := Packing.linear hT a haT b hb hab
    have hne := hb_meet a haT; rw [inter_comm] at hne
    have hpos := card_pos.mpr hne; omega
  -- S is partitioned into S1, S2, S3 (triples through v1, v2, v3)!
  let St : Pt → Spc := fun v => S.filter fun a => v ∈ a
  have hSt_disj : ∀ u w : Pt, u ∈ b → w ∈ b → u ≠ w → Disjoint (St u) (St w) := fun u w hu hw huw =>
    disjoint_left.mpr fun a hau haw => by
      have haS := (mem_filter.mp hau).1
      have hsub : ({u, w} : Blk) ⊆ a ∩ b := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp hau).2, hu⟩
        · exact mem_inter.mpr ⟨(mem_filter.mp haw).2, hw⟩
      have h2 : ({u, w} : Blk).card = 2 := card_pair huw
      have := card_le_card hsub; have := hS_hit1 a haS; omega
  have hS_part : St v1 ∪ St v2 ∪ St v3 = S := by
    ext a; simp only [St, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro haS
      obtain ⟨u, hu⟩ := hb_meet a (mem_of_mem_erase haS)
      obtain ⟨hub, hua⟩ := mem_inter.mp hu
      rw [hb_eq] at hub; simp only [mem_insert, mem_singleton] at hub
      rcases hub with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨haS, hua⟩)
      · exact Or.inl (Or.inr ⟨haS, hua⟩)
      · exact Or.inr ⟨haS, hua⟩
  have hdS_add : ∀ v ∈ b, d S v + 1 = d T v := fun v hv => by
    have heq : T.filter (fun t => v ∈ t) = insert b (S.filter fun t => v ∈ t) := by
      ext t; simp only [S, mem_filter, mem_insert, mem_erase]
      constructor
      · intro ⟨htT, hvt⟩; by_cases htb : t = b; exact Or.inl htb; exact Or.inr ⟨⟨htb, htT⟩, hvt⟩
      · rintro (rfl | ⟨⟨_, htT⟩, hvt⟩); exact ⟨hb, hv⟩; exact ⟨htT, hvt⟩
    change (S.filter fun t => v ∈ t).card + 1 = (T.filter fun t => v ∈ t).card
    rw [heq, card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)]
  have hdS_eq : ∀ v, v ∉ b → d S v = d T v := fun v hv => by
    have heq : T.filter (fun t => v ∈ t) = S.filter fun t => v ∈ t := by
      ext t; simp only [S, mem_filter, mem_erase]
      constructor
      · intro ⟨htT, hvt⟩; exact ⟨⟨fun htb => hv (htb ▸ hvt), htT⟩, hvt⟩
      · intro ⟨⟨_, htT⟩, hvt⟩; exact ⟨htT, hvt⟩
    change (S.filter fun t => v ∈ t).card = (T.filter fun t => v ∈ t).card; rw [heq]
  have hsum_b : d S v1 + d S v2 + d S v3 = 11 := by
    have h12 : Disjoint (St v1) (St v2) := hSt_disj v1 v2 hv1b hv2b hv21.symm
    have h123 : Disjoint (St v1 ∪ St v2) (St v3) :=
      disjoint_union_left.mpr ⟨hSt_disj v1 v3 hv1b hv3b hv31.symm, hSt_disj v2 v3 hv2b hv3b hv23⟩
    have hc := congrArg Finset.card hS_part
    rw [card_union_of_disjoint h123, card_union_of_disjoint h12, hS11] at hc
    exact hc
  have hd1_le : d S v1 ≤ 4 := by have := hdS_add v1 hv1b; have := deg_le_five hT v1; omega
  have hd2_le : d S v2 ≤ 4 := by have := hdS_add v2 hv2b; have := deg_le_five hT v2; omega
  have hd3_le : d S v3 ≤ 4 := by have := hdS_add v3 hv3b; have := deg_le_five hT v3; omega
  -- Helper given ordering (a1, a2, a3) of b with d S a1 = 4, d S a2 = 4, d S a3 = 3!
  have hord : ∀ (a1 a2 a3 : Pt), a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 → b = {a1, a2, a3} →
      d S a1 = 4 → d S a2 = 4 → d S a3 = 3 →
      ∃ (v1' v2' v3' z : Pt),
        v1' ≠ v2' ∧ v1' ≠ v3' ∧ v2' ≠ v3' ∧ b = {v1', v2', v3'} ∧
        d T v1' = 5 ∧ d T v2' = 5 ∧ d T v3' = 4 ∧
        x ∉ b ∧ y ∉ b ∧ z ∉ b ∧ z ≠ x ∧ z ≠ y ∧ d T z = 2 ∧
        (∀ w : Pt, w ≠ x → w ≠ y → w ≠ z → 3 ≤ d T w) ∧
        (∀ w : Pt, w ∉ b → w ≠ x → w ≠ y → w ≠ z → d S w = 3) ∧
        d S v1' = 4 ∧ d S v2' = 4 ∧ d S v3' = 3 ∧
        ((∀ t ∈ T, ¬ (v1' ∈ t ∧ x ∈ t)) ∧ (∀ t ∈ T, ¬ (v2' ∈ t ∧ y ∈ t)) ∨
         (∀ t ∈ T, ¬ (v2' ∈ t ∧ x ∈ t)) ∧ (∀ t ∈ T, ¬ (v1' ∈ t ∧ y ∈ t))) ∧
        (∀ t ∈ T, ¬ (v3' ∈ t ∧ x ∈ t)) ∧ (∀ t ∈ T, ¬ (v3' ∈ t ∧ y ∈ t)) ∧
        (∀ t ∈ T, ¬ (v3' ∈ t ∧ z ∈ t)) ∧ (∀ t ∈ T, ¬ (x ∈ t ∧ y ∈ t)) := by
    intro a1 a2 a3 h12 h13 h23 hbeq ha1 ha2 ha3
    have ha1b : a1 ∈ b := hbeq ▸ by simp
    have ha2b : a2 ∈ b := hbeq ▸ by simp
    have ha3b : a3 ∈ b := hbeq ▸ by simp
    have hda1 : d T a1 = 5 := by have := hdS_add a1 ha1b; omega
    have hda2 : d T a2 = 5 := by have := hdS_add a2 ha2b; omega
    have hda3 : d T a3 = 4 := by have := hdS_add a3 ha3b; omega
    have hx_nb : x ∉ b := fun h => by rw [hbeq] at h; simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl | rfl <;> omega
    have hy_nb : y ∉ b := fun h => by rw [hbeq] at h; simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl | rfl <;> omega
    let V9 := (univ : Blk) \ b
    have hV9_card : V9.card = 9 := by rw [card_sdiff_of_subset (subset_univ b), card_univ, Fintype.card_fin, hb3]
    let C : Pt → Blk := fun v => (St v).biUnion fun t => t.erase v
    have hC_sub : ∀ v ∈ b, C v ⊆ V9 := fun v hv w hw => by
      obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
      have hwt' := mem_erase.mp hwt
      refine mem_sdiff.mpr ⟨mem_univ w, fun hwb => ?_⟩
      have hsub : ({v, w} : Blk) ⊆ t ∩ b := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl; exact mem_inter.mpr ⟨(mem_filter.mp ht).2, hv⟩; exact mem_inter.mpr ⟨hwt'.2, hwb⟩
      have h2 := card_pair hwt'.1.symm; have := card_le_card hsub; have := hS_hit1 t (mem_filter.mp ht).1; omega
    have hC1 : (C a1).card = 8 := by rw [deg_star_cover hT hST a1, ha1]
    have hC2 : (C a2).card = 8 := by rw [deg_star_cover hT hST a2, ha2]
    have hC3 : (C a3).card = 6 := by rw [deg_star_cover hT hST a3, ha3]
    -- Count d S w for w ∈ V9!
    have hdS_w : ∀ w ∈ V9, d S w = (if w ∈ C a1 then 1 else 0) + (if w ∈ C a2 then 1 else 0) + (if w ∈ C a3 then 1 else 0) := by
      intro w hw
      have hwnb : w ∉ b := (mem_sdiff.mp hw).2
      have hpart_w : S.filter (fun t => w ∈ t) =
          (St a1).filter (fun t => w ∈ t) ∪ (St a2).filter (fun t => w ∈ t) ∪ (St a3).filter (fun t => w ∈ t) := by
        ext t; simp only [St, mem_filter, mem_union]
        constructor
        · intro ⟨htS, hwt⟩
          obtain ⟨u, hu⟩ := hb_meet t (mem_of_mem_erase htS)
          obtain ⟨hub, hut⟩ := mem_inter.mp hu
          rw [hbeq] at hub; simp only [mem_insert, mem_singleton] at hub
          rcases hub with rfl | rfl | rfl
          · exact Or.inl (Or.inl ⟨⟨htS, hut⟩, hwt⟩)
          · exact Or.inl (Or.inr ⟨⟨htS, hut⟩, hwt⟩)
          · exact Or.inr ⟨⟨htS, hut⟩, hwt⟩
        · rintro ((⟨⟨h, _⟩, hw'⟩ | ⟨⟨h, _⟩, hw'⟩) | ⟨⟨h, _⟩, hw'⟩) <;> exact ⟨h, hw'⟩
      have hdisj12 : Disjoint ((St a1).filter fun t => w ∈ t) ((St a2).filter fun t => w ∈ t) :=
        disjoint_filter_filter (hSt_disj a1 a2 ha1b ha2b h12)
      have hdisj123 : Disjoint ((St a1).filter (fun t => w ∈ t) ∪ (St a2).filter fun t => w ∈ t) ((St a3).filter fun t => w ∈ t) :=
        disjoint_union_left.mpr ⟨disjoint_filter_filter (hSt_disj a1 a3 ha1b ha3b h13), disjoint_filter_filter (hSt_disj a2 a3 ha2b ha3b h23)⟩
      have hcard_i : ∀ u ∈ b, ((St u).filter fun t => w ∈ t).card = if w ∈ C u then 1 else 0 := fun u hu => by
        by_cases hwu : w ∈ C u
        · rw [if_pos hwu]
          obtain ⟨t0, ht0, hwt0⟩ := mem_biUnion.mp hwu
          have hwt0' := mem_erase.mp hwt0
          have heq1 : (St u).filter (fun t => w ∈ t) = {t0} := by
            ext t; simp only [mem_filter, mem_singleton]
            constructor
            · intro ⟨ht, hwt⟩
              by_contra hne
              have hsub : ({u, w} : Blk) ⊆ t ∩ t0 := by
                intro q hq; simp only [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl; exact mem_inter.mpr ⟨(mem_filter.mp ht).2, (mem_filter.mp ht0).2⟩
                exact mem_inter.mpr ⟨hwt, hwt0'.2⟩
              have h2 := card_pair hwt0'.1.symm; have := card_le_card hsub
              have := Packing.linear hT t (hST (mem_filter.mp ht).1) t0 (hST (mem_filter.mp ht0).1) hne; omega
            · rintro rfl; exact ⟨ht0, hwt0'.2⟩
          rw [heq1, card_singleton]
        · rw [if_neg hwu]
          have hemp : (St u).filter (fun t => w ∈ t) = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
            obtain ⟨htS, hwt⟩ := mem_filter.mp ht
            exact hwu (mem_biUnion.mpr ⟨t, htS, mem_erase.mpr ⟨fun h => hwnb (h ▸ hu), hwt⟩⟩)
          rw [hemp, card_empty]
      change (S.filter fun t => w ∈ t).card = _
      rw [hpart_w, card_union_of_disjoint hdisj123, card_union_of_disjoint hdisj12,
        hcard_i a1 ha1b, hcard_i a2 ha2b, hcard_i a3 ha3b]
    -- Miss sets of C a1 (card 1), C a2 (card 1), C a3 (card 3)!
    obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (hC_sub a1 ha1b), hV9_card, hC1] : (V9 \ C a1).card = 1)
    obtain ⟨u2, hu2_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (hC_sub a2 ha2b), hV9_card, hC2] : (V9 \ C a2).card = 1)
    have hmiss1 : ∀ w ∈ V9, w ∉ C a1 ↔ w = u1 := fun w hw => by
      have : w ∈ V9 \ C a1 ↔ w = u1 := by rw [hu1_eq, mem_singleton]
      simpa [mem_sdiff, hw] using this
    have hmiss2 : ∀ w ∈ V9, w ∉ C a2 ↔ w = u2 := fun w hw => by
      have : w ∈ V9 \ C a2 ↔ w = u2 := by rw [hu2_eq, mem_singleton]
      simpa [mem_sdiff, hw] using this
    have hxV9 : x ∈ V9 := mem_sdiff.mpr ⟨mem_univ x, hx_nb⟩
    have hyV9 : y ∈ V9 := mem_sdiff.mpr ⟨mem_univ y, hy_nb⟩
    have hdxS : d S x = 1 := (hdS_eq x hx_nb).trans hx
    have hdyS : d S y = 1 := (hdS_eq y hy_nb).trans hy
    have hu12 : u1 ≠ u2 := by
      intro heq
      have hge2_ne : ∀ w ∈ V9, w ≠ u1 → 2 ≤ d S w := fun w hw hwu => by
        have hw1 : w ∈ C a1 := by by_contra h; exact hwu ((hmiss1 w hw).mp h)
        have hw2 : w ∈ C a2 := by by_contra h; exact hwu (heq.trans ((hmiss2 w hw).mp h).symm).symm
        rw [hdS_w w hw]; simp [hw1, hw2]
      have hxu1 : x = u1 := by by_contra h; have := hge2_ne x hxV9 h; omega
      have hyu1 : y = u1 := by by_contra h; have := hge2_ne y hyV9 h; omega
      exact hyx (hyu1.trans hxu1.symm)
    have hx_miss : (x = u1 ∨ x = u2) ∧ x ∉ C a3 := by
      have h := hdS_w x hxV9; rw [hdxS] at h
      by_cases h1 : x ∈ C a1 <;> by_cases h2 : x ∈ C a2 <;> by_cases h3 : x ∈ C a3 <;> simp [h1, h2, h3] at h
      · exact ⟨Or.inr ((hmiss2 x hxV9).mp h2), h3⟩
      · exact ⟨Or.inl ((hmiss1 x hxV9).mp h1), h3⟩
      · exact absurd (((hmiss1 x hxV9).mp h1).symm.trans ((hmiss2 x hxV9).mp h2)) hu12
    have hy_miss : (y = u1 ∨ y = u2) ∧ y ∉ C a3 := by
      have h := hdS_w y hyV9; rw [hdyS] at h
      by_cases h1 : y ∈ C a1 <;> by_cases h2 : y ∈ C a2 <;> by_cases h3 : y ∈ C a3 <;> simp [h1, h2, h3] at h
      · exact ⟨Or.inr ((hmiss2 y hyV9).mp h2), h3⟩
      · exact ⟨Or.inl ((hmiss1 y hyV9).mp h1), h3⟩
      · exact absurd (((hmiss1 y hyV9).mp h1).symm.trans ((hmiss2 y hyV9).mp h2)) hu12
    have hxy_u12 : (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u1) := by
      rcases hx_miss.1 with rfl | rfl <;> rcases hy_miss.1 with h | h
      · exact absurd h hyx
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, h⟩
      · exact absurd h hyx
    -- W3 = V9 \ C a3 has card 3 and contains x and y, so the 3rd element is z!
    let W3 := V9 \ C a3
    have hW3_card : W3.card = 3 := by rw [card_sdiff_of_subset (hC_sub a3 ha3b), hV9_card, hC3]
    have hxW3 : x ∈ W3 := mem_sdiff.mpr ⟨hxV9, hx_miss.2⟩
    have hyW3 : y ∈ W3 := mem_sdiff.mpr ⟨hyV9, hy_miss.2⟩
    obtain ⟨z, hz_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyW3⟩), card_erase_of_mem hxW3, hW3_card] : ((W3.erase x).erase y).card = 1)
    have hz_in : z ∈ (W3.erase x).erase y := hz_eq ▸ mem_singleton_self z
    have hzy : z ≠ y := (mem_erase.mp hz_in).1
    have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hz_in).2).1
    have hzW3 : z ∈ W3 := (mem_erase.mp (mem_erase.mp hz_in).2).2
    have hzV9 : z ∈ V9 := (mem_sdiff.mp hzW3).1
    have hz_nb : z ∉ b := (mem_sdiff.mp hzV9).2
    have hz_nC3 : z ∉ C a3 := (mem_sdiff.mp hzW3).2
    have hW3_eq : W3 = {x, y, z} := by
      ext w; simp only [mem_insert, mem_singleton]
      constructor
      · intro hw; by_cases h1 : w = x; exact Or.inl h1; by_cases h2 : w = y; exact Or.inr (Or.inl h2)
        have : w ∈ (W3.erase x).erase y := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hw⟩⟩
        rw [hz_eq] at this; exact Or.inr (Or.inr (mem_singleton.mp this))
      · rintro (rfl | rfl | rfl); exact hxW3; exact hyW3; exact hzW3
    have hz_in1 : z ∈ C a1 := by
      by_contra h; have hzu1 := (hmiss1 z hzV9).mp h
      rcases hxy_u12 with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hzx hzu1; exact hzy hzu1
    have hz_in2 : z ∈ C a2 := by
      by_contra h; have hzu2 := (hmiss2 z hzV9).mp h
      rcases hxy_u12 with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hzy hzu2; exact hzx hzu2
    have hdz : d T z = 2 := by
      rw [← hdS_eq z hz_nb, hdS_w z hzV9]; simp [hz_in1, hz_in2, hz_nC3]
    have hother_S3 : ∀ w : Pt, w ∉ b → w ≠ x → w ≠ y → w ≠ z → d S w = 3 := fun w hwnb hwx hwy hwz => by
      have hwV9 : w ∈ V9 := mem_sdiff.mpr ⟨mem_univ w, hwnb⟩
      have hw1 : w ∈ C a1 := by
        by_contra h; have hwu1 := (hmiss1 w hwV9).mp h
        rcases hxy_u12 with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hwx hwu1; exact hwy hwu1
      have hw2 : w ∈ C a2 := by
        by_contra h; have hwu2 := (hmiss2 w hwV9).mp h
        rcases hxy_u12 with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hwy hwu2; exact hwx hwu2
      have hw3 : w ∈ C a3 := by
        by_contra h; have hwW3 : w ∈ W3 := mem_sdiff.mpr ⟨hwV9, h⟩
        rw [hW3_eq] at hwW3; simp only [mem_insert, mem_singleton] at hwW3
        rcases hwW3 with rfl | rfl | rfl; exact hwx rfl; exact hwy rfl; exact hwz rfl
      rw [hdS_w w hwV9]; simp [hw1, hw2, hw3]
    have hother_ge3 : ∀ w : Pt, w ≠ x → w ≠ y → w ≠ z → 3 ≤ d T w := fun w hwx hwy hwz => by
      by_cases hwb : w ∈ b
      · rw [hbeq] at hwb; simp only [mem_insert, mem_singleton] at hwb; rcases hwb with rfl | rfl | rfl <;> omega
      · rw [← hdS_eq w hwb, hother_S3 w hwb hwx hwy hwz]
    have hno_pair : ∀ (u : Pt) (w : Pt), u ∈ b → w ∉ b → w ∉ C u → ∀ t ∈ T, ¬ (u ∈ t ∧ w ∈ t) :=
      fun u w hub hwnb hwnC t ht ⟨hut, hwt⟩ => by
        have htb : t ≠ b := fun h => hwnb (h ▸ hwt)
        exact hwnC (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_erase.mpr ⟨htb, ht⟩, hut⟩,
          mem_erase.mpr ⟨fun h => hwnb (h ▸ hub), hwt⟩⟩)
    have hno_xy : ∀ t ∈ T, ¬ (x ∈ t ∧ y ∈ t) := fun t ht ⟨hxt, hyt⟩ => by
      have htb : t ≠ b := fun h => hx_nb (h ▸ hxt)
      have htS : t ∈ S := mem_erase.mpr ⟨htb, ht⟩
      obtain ⟨u, hu⟩ := hb_meet t ht
      obtain ⟨hub, hut⟩ := mem_inter.mp hu
      rw [hbeq] at hub; simp only [mem_insert, mem_singleton] at hub
      rcases hub with hu | hu | hu <;> rw [hu] at hut
      · rcases hxy_u12 with ⟨hx1, _⟩ | ⟨_, hy1⟩
        · exact hno_pair a1 x ha1b hx_nb ((hmiss1 x hxV9).mpr hx1) t ht ⟨hut, hxt⟩
        · exact hno_pair a1 y ha1b hy_nb ((hmiss1 y hyV9).mpr hy1) t ht ⟨hut, hyt⟩
      · rcases hxy_u12 with ⟨_, hy2⟩ | ⟨hx2, _⟩
        · exact hno_pair a2 y ha2b hy_nb ((hmiss2 y hyV9).mpr hy2) t ht ⟨hut, hyt⟩
        · exact hno_pair a2 x ha2b hx_nb ((hmiss2 x hxV9).mpr hx2) t ht ⟨hut, hxt⟩
      · exact hno_pair a3 x ha3b hx_nb hx_miss.2 t ht ⟨hut, hxt⟩
    refine ⟨a1, a2, a3, z, h12, h13, h23, hbeq, hda1, hda2, hda3,
      hx_nb, hy_nb, hz_nb, hzx, hzy, hdz, hother_ge3, hother_S3, ha1, ha2, ha3, ?_,
      hno_pair a3 x ha3b hx_nb hx_miss.2, hno_pair a3 y ha3b hy_nb hy_miss.2,
      hno_pair a3 z ha3b hz_nb hz_nC3, hno_xy⟩
    rcases hxy_u12 with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
    · exact Or.inl ⟨hno_pair a1 x ha1b hx_nb ((hmiss1 x hxV9).mpr hx1),
        hno_pair a2 y ha2b hy_nb ((hmiss2 y hyV9).mpr hy2)⟩
    · exact Or.inr ⟨hno_pair a2 x ha2b hx_nb ((hmiss2 x hxV9).mpr hx2),
        hno_pair a1 y ha1b hy_nb ((hmiss1 y hyV9).mpr hy1)⟩
  by_cases h3 : d S v3 = 3
  · exact hord v1 v2 v3 hv21.symm hv31.symm hv23 hb_eq (by omega) (by omega) h3
  · by_cases h2 : d S v2 = 3
    · exact hord v1 v3 v2 hv31.symm hv21.symm hv23.symm
        (by rw [hb_eq]; ext w; simp [or_comm, or_left_comm]) (by omega) (by omega) h2
    · exact hord v2 v3 v1 hv23 hv21 hv31
        (by rw [hb_eq]; ext w; simp [or_comm, or_left_comm]) (by omega) (by omega) (by omega)

/-- Key 3-color lemma for `Univ12`: no 4 vertices of `V9 ∪ {v3}` can be covered in all 3 colors of `K ⊆ univ.erase cb`. -/
private lemma no_four_covered_3cols {T : Spc} (hT : Packing T)
    {b : Blk} (hb : b ∈ T) (hb_meet : ∀ a ∈ T, (b ∩ a).Nonempty)
    {v1 v2 v3 : Pt} (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) (hb_eq : b = {v1, v2, v3})
    {c : ↑T → Col7} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {K : Finset Col7} (hK3 : K.card = 3) (hK_ncb : c ⟨b, hb⟩ ∉ K)
    {P4 : Blk} (hP4_card : P4.card = 4) (hP4_sub : P4 ⊆ (univ \ b) ∪ {v3}) :
    ∃ w ∈ P4, ∃ i ∈ K, w ∈ uncV c i := by
  by_contra hall
  push Not at hall
  have hcov : ∀ w ∈ P4, ∀ i ∈ K, w ∈ covV c i := fun w hw i hi => by
    have := hall w hw i hi; simp only [uncV, mem_sdiff, mem_univ, true_and, not_not] at this; exact this
  let TK : Spc := K.biUnion (colClass c)
  have hTK_sub : TK ⊆ T.erase b := fun t ht => by
    obtain ⟨i, hiK, hti⟩ := mem_biUnion.mp ht
    obtain ⟨htT, hci⟩ := mem_colClass.mp hti
    refine mem_erase.mpr ⟨fun htb => ?_, htT⟩
    subst htb; exact hK_ncb (hci ▸ hiK)
  have hcol_disj : Set.PairwiseDisjoint (↑K : Set Col7) (colClass c) := fun i _ j _ hij =>
    disjoint_left.mpr fun t hti htj => hij ((mem_colClass.mp hti).2.symm.trans (mem_colClass.mp htj).2)
  have hTK_card_le : TK.card ≤ 6 := by
    rw [card_biUnion hcol_disj]
    calc ∑ i ∈ K, (colClass c i).card ≤ ∑ _i ∈ K, 2 := sum_le_sum fun i _ => hpair i
      _ = 6 := by rw [sum_const, hK3]; rfl
  have hTK_hit1 : ∀ t ∈ TK, (t ∩ b).card = 1 := fun t ht => by
    have htS := hTK_sub ht
    have hle := Packing.linear hT t (mem_of_mem_erase htS) b hb (mem_erase.mp htS).1
    have hne := hb_meet t (mem_of_mem_erase htS); rw [inter_comm] at hne
    have hpos := card_pos.mpr hne; omega
  have hTK_b_unique : ∀ t ∈ TK, ∃ v ∈ b, t ∩ b = {v} := fun t ht => by
    obtain ⟨v, hv⟩ := card_eq_one.mp (hTK_hit1 t ht)
    exact ⟨v, (mem_inter.mp (hv ▸ mem_singleton_self v)).2, hv⟩
  have hTK_V9 : ∀ t ∈ TK, (t ∩ (univ \ b)).card = 2 := fun t ht => by
    have htT := mem_of_mem_erase (hTK_sub ht)
    have h3 := Packing.size hT t htT
    have h1 := hTK_hit1 t ht
    have hsp : t ∩ (univ \ b) = t \ (t ∩ b) := by ext u; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [hsp, card_sdiff_of_subset inter_subset_left, h3, h1]
  have hd_P4 : ∀ w ∈ P4, 3 ≤ (TK.filter fun t => w ∈ t).card := fun w hw => by
    have hcard : (K.biUnion fun i => (colClass c i).filter fun t => w ∈ t).card ≤ (TK.filter fun t => w ∈ t).card :=
      card_le_card fun t ht => by
        obtain ⟨i, hiK, hti⟩ := mem_biUnion.mp ht
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hiK, (mem_filter.mp hti).1⟩, (mem_filter.mp hti).2⟩
    rw [card_biUnion (fun i hi j hj hij => disjoint_filter_filter (hcol_disj hi hj hij))] at hcard
    have hge1 : ∀ i ∈ K, 1 ≤ ((colClass c i).filter fun t => w ∈ t).card := fun i hi => by
      obtain ⟨A, hA, hwt⟩ := mem_covV.mp (hcov w hw i hi)
      exact card_pos.mpr ⟨A.1, mem_filter.mpr ⟨mem_colClass.mpr ⟨A.2, hA⟩, hwt⟩⟩
    have hsum : K.card ≤ ∑ i ∈ K, ((colClass c i).filter fun t => w ∈ t).card := by
      calc K.card = ∑ _i ∈ K, 1 := by simp
        _ ≤ _ := sum_le_sum hge1
    omega
  by_cases hv3 : v3 ∈ P4
  · -- Case 1: v3 ∈ P4!
    let P3 := P4.erase v3
    have hP3_card : P3.card = 3 := by rw [card_erase_of_mem hv3, hP4_card]
    have hP3_V9 : P3 ⊆ univ \ b := fun w hw => by
      have hw' := mem_erase.mp hw
      have hsub := hP4_sub hw'.2
      simp only [mem_union, mem_singleton] at hsub
      exact hsub.resolve_right hw'.1
    let TK3 := TK.filter fun t => v3 ∈ t
    let TK12 := TK \ TK3
    have hTK3_ge3 : 3 ≤ TK3.card := hd_P4 v3 hv3
    have hTK12_le3 : TK12.card ≤ 3 := by
      have := card_sdiff_add_card_eq_card (filter_subset (fun t => v3 ∈ t) TK)
      change TK12.card + TK3.card = TK.card at this; omega
    -- Each p ∈ P3 is in at most 1 triple of TK3 (linearity at {v3, p})!
    have hp_TK3_le1 : ∀ p ∈ P3, (TK3.filter fun t => p ∈ t).card ≤ 1 := fun p hp =>
      card_le_one.mpr fun t1 h1 t2 h2 => by
        by_contra hne
        have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
        have hp_nb : p ∉ b := (mem_sdiff.mp (hP3_V9 hp)).2
        have hv3b : v3 ∈ b := hb_eq ▸ by simp
        have hpv3 : p ≠ v3 := fun h => hp_nb (h ▸ hv3b)
        have hsub : ({v3, p} : Blk) ⊆ t1 ∩ t2 := fun u hu => by
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp h1'.1).2, (mem_filter.mp h2'.1).2⟩
          · exact mem_inter.mpr ⟨h1'.2, h2'.2⟩
        have h2c := card_pair hpv3.symm; have := card_le_card hsub
        have := Packing.linear hT t1 (mem_of_mem_erase (hTK_sub (mem_filter.mp h1'.1).1))
          t2 (mem_of_mem_erase (hTK_sub (mem_filter.mp h2'.1).1)) hne; omega
    have hp_TK12_ge2 : ∀ p ∈ P3, 2 ≤ (TK12.filter fun t => p ∈ t).card := fun p hp => by
      have hsp : TK.filter (fun t => p ∈ t) = TK12.filter (fun t => p ∈ t) ∪ TK3.filter (fun t => p ∈ t) := by
        ext t; simp only [TK12, TK3, mem_filter, mem_union, mem_sdiff]; tauto
      have hdisj : Disjoint (TK12.filter fun t => p ∈ t) (TK3.filter fun t => p ∈ t) :=
        disjoint_filter_filter disjoint_sdiff_self_left
      have htot := hd_P4 p (mem_of_mem_erase hp)
      rw [hsp, card_union_of_disjoint hdisj] at htot
      have := hp_TK3_le1 p hp; omega
    -- Double count incidences between TK12 and P3!
    have hdc_lo : 6 ≤ ∑ p ∈ P3, (TK12.filter fun t => p ∈ t).card := by
      calc 6 = ∑ _p ∈ P3, 2 := by rw [sum_const, hP3_card]; rfl
        _ ≤ _ := sum_le_sum hp_TK12_ge2
    have hdc_eq : ∑ p ∈ P3, (TK12.filter fun t => p ∈ t).card = ∑ t ∈ TK12, (t ∩ P3).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter]; congr 1; ext p; simp [mem_inter, mem_filter, and_comm]
    have ht_le2 : ∀ t ∈ TK12, (t ∩ P3).card ≤ 2 := fun t ht =>
      (card_le_card (inter_subset_inter_left hP3_V9)).trans (hTK_V9 t (mem_sdiff.mp ht).1).le
    have hdc_hi : ∑ t ∈ TK12, (t ∩ P3).card ≤ 2 * TK12.card := by
      calc ∑ t ∈ TK12, (t ∩ P3).card ≤ ∑ _t ∈ TK12, 2 := sum_le_sum ht_le2
        _ = 2 * TK12.card := by simp [mul_comm]
    have hTK12_3 : TK12.card = 3 := by omega
    have hall_eq2 : ∀ t ∈ TK12, (t ∩ P3).card = 2 := fun t ht => by
      by_contra hne2
      have hlt : (t ∩ P3).card ≤ 1 := by have := ht_le2 t ht; omega
      have hsum_er : ∑ s ∈ TK12.erase t, (s ∩ P3).card ≤ 2 * (TK12.erase t).card := by
        calc ∑ s ∈ TK12.erase t, (s ∩ P3).card ≤ ∑ _s ∈ TK12.erase t, 2 := sum_le_sum fun s hs => ht_le2 s (mem_of_mem_erase hs)
          _ = 2 * (TK12.erase t).card := by simp [mul_comm]
      have := add_sum_erase TK12 (fun s => (s ∩ P3).card) ht
      rw [card_erase_of_mem ht, hTK12_3] at hsum_er; omega
    -- Each t ∈ TK12 contains v1 or v2 (cannot contain v3), so by pigeonhole two share v1 or v2!
    let TK1 := TK12.filter fun t => v1 ∈ t
    let TK2 := TK12.filter fun t => v2 ∈ t
    have hcov12 : TK12 ⊆ TK1 ∪ TK2 := fun t ht => by
      obtain ⟨v, hvb, htb⟩ := hTK_b_unique t (mem_sdiff.mp ht).1
      have hvt : v ∈ t := (mem_inter.mp (htb ▸ mem_singleton_self v)).1
      rw [hb_eq] at hvb; simp only [mem_insert, mem_singleton] at hvb
      rcases hvb with rfl | rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, hvt⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, hvt⟩)
      · exact absurd (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, hvt⟩) (mem_sdiff.mp ht).2
    have hge2 : 2 ≤ TK1.card ∨ 2 ≤ TK2.card := by
      have := (card_le_card hcov12).trans (card_union_le TK1 TK2); omega
    have hcontra_star : ∀ v ∈ b, 2 ≤ (TK12.filter fun t => v ∈ t).card → False := fun v hvb h2 => by
      obtain ⟨t1, ht1, t2, ht2, hne⟩ := one_lt_card.mp (by omega : 1 < (TK12.filter fun t => v ∈ t).card)
      have ht1' := mem_filter.mp ht1; have ht2' := mem_filter.mp ht2
      have h12_inter : ((t1 ∩ P3) ∩ (t2 ∩ P3)).Nonempty := card_pos.mp (by
        have h1 := hall_eq2 t1 ht1'.1; have h2 := hall_eq2 t2 ht2'.1
        have hu := card_le_card (union_subset inter_subset_right inter_subset_right : (t1 ∩ P3) ∪ (t2 ∩ P3) ⊆ P3)
        have := card_union_add_card_inter (t1 ∩ P3) (t2 ∩ P3); omega)
      obtain ⟨p, hp⟩ := h12_inter
      have hp1 : p ∈ t1 := (mem_inter.mp (mem_inter.mp hp).1).1
      have hp2 : p ∈ t2 := (mem_inter.mp (mem_inter.mp hp).2).1
      have hpP3 : p ∈ P3 := (mem_inter.mp (mem_inter.mp hp).1).2
      have hpv : p ≠ v := fun h => (mem_sdiff.mp (hP3_V9 hpP3)).2 (h ▸ hvb)
      have hsub : ({v, p} : Blk) ⊆ t1 ∩ t2 := fun u hu => by
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl; exact mem_inter.mpr ⟨ht1'.2, ht2'.2⟩; exact mem_inter.mpr ⟨hp1, hp2⟩
      have h2c := card_pair hpv.symm; have := card_le_card hsub
      have := Packing.linear hT t1 (mem_of_mem_erase (hTK_sub (mem_sdiff.mp ht1'.1).1))
        t2 (mem_of_mem_erase (hTK_sub (mem_sdiff.mp ht2'.1).1)) hne; omega
    rcases hge2 with h1 | h2
    · exact hcontra_star v1 (hb_eq ▸ by simp) h1
    · exact hcontra_star v2 (hb_eq ▸ by simp) h2
  · -- Case 2: v3 ∉ P4, so P4 ⊆ V9!
    have hP4_V9 : P4 ⊆ univ \ b := fun w hw => by
      have hsub := hP4_sub hw; simp only [mem_union, mem_singleton] at hsub
      exact hsub.resolve_right fun h => hv3 (h ▸ hw)
    have hdc_lo : 12 ≤ ∑ p ∈ P4, (TK.filter fun t => p ∈ t).card := by
      calc 12 = ∑ _p ∈ P4, 3 := by rw [sum_const, hP4_card]; rfl
        _ ≤ _ := sum_le_sum hd_P4
    have hdc_eq : ∑ p ∈ P4, (TK.filter fun t => p ∈ t).card = ∑ t ∈ TK, (t ∩ P4).card := by
      simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter]; congr 1; ext p; simp [mem_inter, mem_filter, and_comm]
    have ht_le2 : ∀ t ∈ TK, (t ∩ P4).card ≤ 2 := fun t ht =>
      (card_le_card (inter_subset_inter_left hP4_V9)).trans (hTK_V9 t ht).le
    have hdc_hi : ∑ t ∈ TK, (t ∩ P4).card ≤ 2 * TK.card := by
      calc ∑ t ∈ TK, (t ∩ P4).card ≤ ∑ _t ∈ TK, 2 := sum_le_sum ht_le2
        _ = 2 * TK.card := by simp [mul_comm]
    have hTK_6 : TK.card = 6 := by omega
    have hall_eq2 : ∀ t ∈ TK, (t ∩ P4).card = 2 := fun t ht => by
      by_contra hne2
      have hlt : (t ∩ P4).card ≤ 1 := by have := ht_le2 t ht; omega
      have hsum_er : ∑ s ∈ TK.erase t, (s ∩ P4).card ≤ 2 * (TK.erase t).card := by
        calc ∑ s ∈ TK.erase t, (s ∩ P4).card ≤ ∑ _s ∈ TK.erase t, 2 := sum_le_sum fun s hs => ht_le2 s (mem_of_mem_erase hs)
          _ = 2 * (TK.erase t).card := by simp [mul_comm]
      have := add_sum_erase TK (fun s => (s ∩ P4).card) ht
      rw [card_erase_of_mem ht, hTK_6] at hsum_er; omega
    have hcol_eq2 : ∀ i ∈ K, (colClass c i).card = 2 := fun i hi => by
      by_contra hne2
      have hlt : (colClass c i).card ≤ 1 := by have := hpair i; omega
      have hsum : ∑ j ∈ K, (colClass c j).card = 6 := by rw [← card_biUnion hcol_disj]; exact hTK_6
      have hsum_er : ∑ j ∈ K.erase i, (colClass c j).card ≤ 2 * (K.erase i).card := by
        calc ∑ j ∈ K.erase i, (colClass c j).card ≤ ∑ _j ∈ K.erase i, 2 := sum_le_sum fun j _ => hpair j
          _ = 2 * (K.erase i).card := by simp [mul_comm]
      have := add_sum_erase K (fun j => (colClass c j).card) hi
      rw [card_erase_of_mem hi, hK3] at hsum_er; omega
    -- Extract the 3 colors i1, i2, i3 of K and pick p1 ∈ P4!
    obtain ⟨i1, hi1K⟩ := card_pos.mp (by omega : 0 < K.card)
    obtain ⟨i2, i3, hi23, hK_er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hi1K, hK3] : (K.erase i1).card = 2)
    have hi2_er : i2 ∈ K.erase i1 := hK_er ▸ mem_insert_self i2 {i3}
    have hi3_er : i3 ∈ K.erase i1 := hK_er ▸ mem_insert_of_mem (mem_singleton_self i3)
    have hi21 : i2 ≠ i1 := (mem_erase.mp hi2_er).1
    have hi31 : i3 ≠ i1 := (mem_erase.mp hi3_er).1
    have hi2K : i2 ∈ K := (mem_erase.mp hi2_er).2
    have hi3K : i3 ∈ K := (mem_erase.mp hi3_er).2
    obtain ⟨p1, hp1P4⟩ := card_pos.mp (by omega : 0 < P4.card)
    -- Helper: in each color i ∈ K, colClass c i = {t, t'} with p1 ∈ t, t ⊥ t', and t ∩ P4, t' ∩ P4 partition P4!
    have hsplit_col : ∀ i ∈ K, ∃ t t', t ∈ colClass c i ∧ t' ∈ colClass c i ∧ t ≠ t' ∧
        Disjoint t t' ∧ p1 ∈ t ∧ (t ∩ P4) ∪ (t' ∩ P4) = P4 := fun i hi => by
      obtain ⟨s1, s2, hs12, hci_eq⟩ := card_eq_two.mp (hcol_eq2 i hi)
      have hs1 : s1 ∈ colClass c i := hci_eq ▸ mem_insert_self s1 {s2}
      have hs2 : s2 ∈ colClass c i := hci_eq ▸ mem_insert_of_mem (mem_singleton_self s2)
      have hdisj : Disjoint s1 s2 := by
        by_contra hnd
        have hm1 := mem_colClass.mp hs1; have hm2 := mem_colClass.mp hs2
        exact hc ⟨s1, hm1.1⟩ ⟨s2, hm2.1⟩ (fun h => hs12 (Subtype.mk.inj h))
          (not_disjoint_iff_nonempty_inter.mp hnd) (hm1.2.trans hm2.2.symm)
      have hp1_cov := mem_covV.mp (hcov p1 hp1P4 i hi)
      have hpart : (s1 ∩ P4) ∪ (s2 ∩ P4) = P4 := eq_of_subset_of_card_le
        (union_subset inter_subset_right inter_subset_right)
        (by
          rw [card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left),
            hall_eq2 s1 (mem_biUnion.mpr ⟨i, hi, hs1⟩), hall_eq2 s2 (mem_biUnion.mpr ⟨i, hi, hs2⟩), hP4_card])
      obtain ⟨A, hA, hp1s⟩ := hp1_cov
      have hs : A.1 ∈ colClass c i := mem_colClass.mpr ⟨A.2, hA⟩
      rw [hci_eq] at hs; simp only [mem_insert, mem_singleton] at hs
      rcases hs with hs1' | hs2'
      · rw [hs1'] at hp1s; exact ⟨s1, s2, hs1, hs2, hs12, hdisj, hp1s, hpart⟩
      · rw [hs2'] at hp1s; exact ⟨s2, s1, hs2, hs1, hs12.symm, hdisj.symm, hp1s, by rw [union_comm]; exact hpart⟩
    obtain ⟨ta, ta', hta, hta', _, hda, hp1_ta, hpart_a⟩ := hsplit_col i1 hi1K
    obtain ⟨tc, tc', htc, htc', _, hdc, hp1_tc, hpart_c⟩ := hsplit_col i2 hi2K
    obtain ⟨te, te', hte, hte', _, hde, hp1_te, hpart_e⟩ := hsplit_col i3 hi3K
    have hta_TK : ta ∈ TK := mem_biUnion.mpr ⟨i1, hi1K, hta⟩
    have htc_TK : tc ∈ TK := mem_biUnion.mpr ⟨i2, hi2K, htc⟩
    have htc'_TK : tc' ∈ TK := mem_biUnion.mpr ⟨i2, hi2K, htc'⟩
    have hte_TK : te ∈ TK := mem_biUnion.mpr ⟨i3, hi3K, hte⟩
    have hte'_TK : te' ∈ TK := mem_biUnion.mpr ⟨i3, hi3K, hte'⟩
    -- Extract the second points p2 ∈ ta ∩ P4, p3 ∈ tc ∩ P4, p4 ∈ te ∩ P4!
    obtain ⟨p2, hp2_ne, hta_P4⟩ := pair_other (hall_eq2 ta hta_TK) (mem_inter.mpr ⟨hp1_ta, hp1P4⟩)
    obtain ⟨p3, hp3_ne, htc_P4⟩ := pair_other (hall_eq2 tc htc_TK) (mem_inter.mpr ⟨hp1_tc, hp1P4⟩)
    obtain ⟨p4, hp4_ne, hte_P4⟩ := pair_other (hall_eq2 te hte_TK) (mem_inter.mpr ⟨hp1_te, hp1P4⟩)
    have hp2_ta : p2 ∈ ta := (mem_inter.mp (hta_P4 ▸ (by simp : p2 ∈ ({p1, p2} : Blk)))).1
    have hp2_P4 : p2 ∈ P4 := (mem_inter.mp (hta_P4 ▸ (by simp : p2 ∈ ({p1, p2} : Blk)))).2
    have hp3_tc : p3 ∈ tc := (mem_inter.mp (htc_P4 ▸ (by simp : p3 ∈ ({p1, p3} : Blk)))).1
    have hp3_P4 : p3 ∈ P4 := (mem_inter.mp (htc_P4 ▸ (by simp : p3 ∈ ({p1, p3} : Blk)))).2
    have hp4_te : p4 ∈ te := (mem_inter.mp (hte_P4 ▸ (by simp : p4 ∈ ({p1, p4} : Blk)))).1
    have hp4_P4 : p4 ∈ P4 := (mem_inter.mp (hte_P4 ▸ (by simp : p4 ∈ ({p1, p4} : Blk)))).2
    -- Note ta, tc, te are in distinct colors i1, i2, i3, so pairwise distinct!
    have hta_tc : ta ≠ tc := fun h => hi21 ((mem_colClass.mp htc).2.symm.trans (h ▸ (mem_colClass.mp hta).2))
    have hta_te : ta ≠ te := fun h => hi31 ((mem_colClass.mp hte).2.symm.trans (h ▸ (mem_colClass.mp hta).2))
    have htc_te : tc ≠ te := fun h => hi23 ((mem_colClass.mp htc).2.symm.trans (h ▸ (mem_colClass.mp hte).2))
    have htc'_te : tc' ≠ te := fun h => hi23 ((mem_colClass.mp htc').2.symm.trans (h ▸ (mem_colClass.mp hte).2))
    have htc'_te' : tc' ≠ te' := fun h => hi23 ((mem_colClass.mp htc').2.symm.trans (h ▸ (mem_colClass.mp hte').2))
    have hta_tc' : ta ≠ tc' := fun h => hi21 ((mem_colClass.mp htc').2.symm.trans (h ▸ (mem_colClass.mp hta).2))
    have hta_te' : ta ≠ te' := fun h => hi31 ((mem_colClass.mp hte').2.symm.trans (h ▸ (mem_colClass.mp hta).2))
    -- By linearity at p1, p2 ≠ p3, p2 ≠ p4, p3 ≠ p4!
    have hlin_pt : ∀ s1 s2 : Blk, s1 ∈ TK → s2 ∈ TK → s1 ≠ s2 → ∀ u w : Pt, u ≠ w → u ∈ s1 → u ∈ s2 → w ∈ s1 → w ∈ s2 → False :=
      fun s1 s2 h1 h2 hne u w huw hu1 hu2 hw1 hw2 => by
        have hsub : ({u, w} : Blk) ⊆ s1 ∩ s2 := fun q hq => by
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl; exact mem_inter.mpr ⟨hu1, hu2⟩; exact mem_inter.mpr ⟨hw1, hw2⟩
        have h2c := card_pair huw; have := card_le_card hsub
        have := Packing.linear hT s1 (mem_of_mem_erase (hTK_sub h1)) s2 (mem_of_mem_erase (hTK_sub h2)) hne; omega
    have hp23 : p2 ≠ p3 := fun h => hlin_pt ta tc hta_TK htc_TK hta_tc p1 p2 hp2_ne.symm hp1_ta hp1_tc hp2_ta (h ▸ hp3_tc)
    have hp24 : p2 ≠ p4 := fun h => hlin_pt ta te hta_TK hte_TK hta_te p1 p2 hp2_ne.symm hp1_ta hp1_te hp2_ta (h ▸ hp4_te)
    have hp34 : p3 ≠ p4 := fun h => hlin_pt tc te htc_TK hte_TK htc_te p1 p3 hp3_ne.symm hp1_tc hp1_te hp3_tc (h ▸ hp4_te)
    -- Therefore p2 ∈ tc', p4 ∈ tc', p2 ∈ te'!
    have hp2_tc' : p2 ∈ tc' := by
      have : p2 ∈ (tc ∩ P4) ∪ (tc' ∩ P4) := hpart_c.symm ▸ hp2_P4
      rcases mem_union.mp this with h | h
      · rw [htc_P4] at h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h; exact absurd h hp2_ne; exact absurd h hp23
      · exact (mem_inter.mp h).1
    have hp4_tc' : p4 ∈ tc' := by
      have : p4 ∈ (tc ∩ P4) ∪ (tc' ∩ P4) := hpart_c.symm ▸ hp4_P4
      rcases mem_union.mp this with h | h
      · rw [htc_P4] at h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h; exact absurd h hp4_ne; exact absurd h.symm hp34
      · exact (mem_inter.mp h).1
    have hp2_te' : p2 ∈ te' := by
      have : p2 ∈ (te ∩ P4) ∪ (te' ∩ P4) := hpart_e.symm ▸ hp2_P4
      rcases mem_union.mp this with h | h
      · rw [hte_P4] at h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h; exact absurd h hp2_ne; exact absurd h hp24
      · exact (mem_inter.mp h).1
    -- Extract b-vertices va ∈ ta, vc ∈ tc, ve ∈ te, vd ∈ tc', vf ∈ te'!
    obtain ⟨va, hva_b, hva_eq⟩ := hTK_b_unique ta hta_TK
    obtain ⟨vc, hvc_b, hvc_eq⟩ := hTK_b_unique tc htc_TK
    obtain ⟨ve, hve_b, hve_eq⟩ := hTK_b_unique te hte_TK
    obtain ⟨vd, hvd_b, hvd_eq⟩ := hTK_b_unique tc' htc'_TK
    obtain ⟨vf, hvf_b, hvf_eq⟩ := hTK_b_unique te' hte'_TK
    have hva_ta : va ∈ ta := (mem_inter.mp (hva_eq ▸ mem_singleton_self va)).1
    have hvc_tc : vc ∈ tc := (mem_inter.mp (hvc_eq ▸ mem_singleton_self vc)).1
    have hve_te : ve ∈ te := (mem_inter.mp (hve_eq ▸ mem_singleton_self ve)).1
    have hvd_tc' : vd ∈ tc' := (mem_inter.mp (hvd_eq ▸ mem_singleton_self vd)).1
    have hvf_te' : vf ∈ te' := (mem_inter.mp (hvf_eq ▸ mem_singleton_self vf)).1
    -- At p1: va, vc, ve are pairwise distinct elements of b (card 3), so b = {va, vc, ve}!
    have hp_nb : ∀ p ∈ P4, ∀ v ∈ b, p ≠ v := fun p hp v hv h => (mem_sdiff.mp (hP4_V9 hp)).2 (h ▸ hv)
    have hvac : va ≠ vc := fun h => hlin_pt ta tc hta_TK htc_TK hta_tc p1 va (hp_nb p1 hp1P4 va hva_b) hp1_ta hp1_tc hva_ta (h ▸ hvc_tc)
    have hvae : va ≠ ve := fun h => hlin_pt ta te hta_TK hte_TK hta_te p1 va (hp_nb p1 hp1P4 va hva_b) hp1_ta hp1_te hva_ta (h ▸ hve_te)
    have hvce : vc ≠ ve := fun h => hlin_pt tc te htc_TK hte_TK htc_te p1 vc (hp_nb p1 hp1P4 vc hvc_b) hp1_tc hp1_te hvc_tc (h ▸ hve_te)
    have hb_vace : b = {va, vc, ve} := (eq_of_subset_of_card_le
      (fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl; exact hva_b; exact hvc_b; exact hve_b)
      (by rw [Packing.size hT b hb, card_insert_of_notMem (by simp [hvac, hvae]), card_insert_of_notMem (by simp [hvce]), card_singleton])).symm
    -- At p2: vd ≠ va (ta vs tc') and vd ≠ vc (tc ⊥ tc') => vd = ve!
    have hvd_va : vd ≠ va := fun h => hlin_pt ta tc' hta_TK htc'_TK hta_tc' p2 va (hp_nb p2 hp2_P4 va hva_b) hp2_ta hp2_tc' hva_ta (h ▸ hvd_tc')
    have hvd_vc : vd ≠ vc := fun h => disjoint_left.mp hdc hvc_tc (h ▸ hvd_tc')
    have hvd_ve : vd = ve := by
      rw [hb_vace] at hvd_b; simp only [mem_insert, mem_singleton] at hvd_b
      rcases hvd_b with h | h | h; exact absurd h hvd_va; exact absurd h hvd_vc; exact h
    -- Now at p4: both tc' and te contain ve and p4 -> CONTRADICTION!
    exact hlin_pt tc' te htc'_TK hte_TK htc'_te p4 ve (hp_nb p4 hp4_P4 ve hve_b) hp4_tc' hp4_te (hvd_ve ▸ hvd_tc') hve_te

private lemma univ12_finish_star {T : Spc} (hT : Packing T)
    {x y z : Pt} (hx : d T x = 1) (hy : d T y = 1) (hdz : d T z = 2)
    (hother_ge3 : ∀ w : Pt, w ≠ x → w ≠ y → w ≠ z → 3 ≤ d T w)
    {c : ↑T → Col7} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {Nf : Col7 → Spc} (hNf : Compat7 T c Nf)
    (hdz_Nf : 3 ≤ degN Nf z) (hdy_Nf : 5 ≤ degN Nf y) (hdx_Nf : 4 ≤ degN Nf x) :
    SaturatedRecovery T := by
  let P := PairsLocal (complete T)
  let E := P \ usedEdges Nf
  have hsplit : ∀ v : Pt, d E v + degN Nf v = d P v := fun v => by
    have hU : usedEdges Nf ⊆ P := fun e he => by obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hNf.sub i hi
    have h := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => v ∈ e) hU)
    have heq : (P.filter fun e => v ∈ e) \ (usedEdges Nf |>.filter fun e => v ∈ e) = E.filter (fun e => v ∈ e) := by
      ext e; simp only [E, mem_sdiff, mem_filter]; tauto
    rwa [heq] at h
  have hdE_y : d E y ≤ 4 := by have := hsplit y; have := pair_deg_complete hT y; change d P y + 2 * d T y = 11 at this; omega
  have hdE_z : d E z ≤ 4 := by have := hsplit z; have := pair_deg_complete hT z; change d P z + 2 * d T z = 11 at this; omega
  refine recovery_of_hard_star hT hc hNf ?_ ?_ x ?_
  · intro v hv1
    by_cases h1 : v = x; subst h1; exact hdx_Nf
    by_cases h2 : v = y; subst h2; omega
    by_cases h3 : v = z; subst h3; omega
    have := hother_ge3 v h1 h2 h3; omega
  · intro v hv2
    by_cases h1 : v = x; subst h1; omega
    by_cases h2 : v = y; subst h2; omega
    by_cases h3 : v = z; subst h3; omega
    have := hother_ge3 v h1 h2 h3; omega
  · intro a b' _ _ _ ha5 hb5 hsum
    change d E a = 5 at ha5; change d E b' = 5 at hb5
    by_contra hnot; push Not at hnot
    have ha3 : 3 ≤ d T a := hother_ge3 a hnot.1 (fun h => by subst h; omega) (fun h => by subst h; omega)
    have hb3 : 3 ≤ d T b' := hother_ge3 b' hnot.2 (fun h => by subst h; omega) (fun h => by subst h; omega)
    omega

set_option maxHeartbeats 800000 in
/-- Main solver for `Univ12` given a `PairedSeven` coloring `c`. -/
theorem solve_univ12_of_paired7 {T : Spc} (hT : Packing T)
    {x y : Pt} (hyx : y ≠ x) (hx : d T x = 1) (hy : d T y = 1)
    (hT12 : T.card = 12) {b : Blk} (hb : b ∈ T) (hb_meet : ∀ a ∈ T, (b ∩ a).Nonempty)
    {c : ↑T → Col7} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2) :
    SaturatedRecovery T := by
  obtain ⟨v1, v2, v3, z, h12, h13, h23, hb_eq, hdv1, hdv2, hdv3,
    hx_nb, hy_nb, hz_nb, hzx, hzy, hdz, hother_ge3, hother_S3, hdSv1, hdSv2, hdSv3,
    hxy_star, hno_v3x, hno_v3y, hno_v3z, hno_xy⟩ :=
    univ12_structure hT hyx hx hy hT12 hb hb_meet
  -- WLOG swap v1, v2 so that x misses v1 and y misses v2 (no: let's match our notation:
  -- v1 misses x, v2 misses y? Wait: if v1 misses x and v2 misses y, then x is in v2's star and y is in v1's star!)
  have hmain : ∀ (u1 u2 : Pt), u1 ≠ u2 → u1 ≠ v3 → u2 ≠ v3 → b = {u1, u2, v3} →
      d (T.erase b) u1 = 4 → d (T.erase b) u2 = 4 →
      (∀ t ∈ T, ¬ (u1 ∈ t ∧ x ∈ t)) → (∀ t ∈ T, ¬ (u2 ∈ t ∧ y ∈ t)) → SaturatedRecovery T := by
    intro u1 u2 hu12 hu13 hu23 hbeq hdu1S hdu2S hno_u1x hno_u2y
    let S := T.erase b
    let cb : Col7 := c ⟨b, hb⟩
    let C6 : Finset Col7 := univ.erase cb
    have hC6_card : C6.card = 6 := by rw [card_erase_of_mem (mem_univ cb), card_univ, Fintype.card_fin]
    have hcol_cb : colClass c cb = {b} := by
      ext t; simp only [mem_colClass, mem_singleton]
      constructor
      · intro ⟨htT, hct⟩
        by_contra hne
        exact hc ⟨t, htT⟩ ⟨b, hb⟩ (fun h => hne (Subtype.mk.inj h))
          (by rw [inter_comm]; exact hb_meet t htT) hct
      · rintro rfl; exact ⟨hb, rfl⟩
    have hcov_cb : covV c cb = b := by simp [covV, hcol_cb]
    have hunc_cb : uncV c cb = univ \ b := by simp [uncV, hcov_cb]
    have hcb_free : ∀ w, w ∉ b → cb ∈ freeC c w := fun w hw =>
      mem_filter.mpr ⟨mem_univ cb, by rw [hunc_cb]; exact mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩
    -- Free colors in C6 for x (5), y (5), z (4)
    let Sx : Finset Col7 := (freeC c x).erase cb
    let Sy : Finset Col7 := (freeC c y).erase cb
    let Sz : Finset Col7 := (freeC c z).erase cb
    have hSx_sub : Sx ⊆ C6 := erase_subset_erase cb (subset_univ _)
    have hSy_sub : Sy ⊆ C6 := erase_subset_erase cb (subset_univ _)
    have hSz_sub : Sz ⊆ C6 := erase_subset_erase cb (subset_univ _)
    have hSx5 : Sx.card = 5 := by have := card_freeC hc x; rw [card_erase_of_mem (hcb_free x hx_nb)]; omega
    have hSy5 : Sy.card = 5 := by have := card_freeC hc y; rw [card_erase_of_mem (hcb_free y hy_nb)]; omega
    have hSz4 : Sz.card = 4 := by have := card_freeC hc z; rw [card_erase_of_mem (hcb_free z hz_nb)]; omega
    -- Target sets avoiding {x, y, z}:
    let Wx : Blk := (pNbr T x) \ {x, y, z}
    let Wy : Blk := (pNbr T y) \ {x, y, z}
    let Wz : Blk := (pNbr T z) \ {x, y, z}
    have hpNbr_x9 : (pNbr T x).card = 9 := by have := card_pNbr hT x; omega
    have hpNbr_y9 : (pNbr T y).card = 9 := by have := card_pNbr hT y; omega
    have hpNbr_z7 : (pNbr T z).card = 7 := by have := card_pNbr hT z; omega
    have hx_np : x ∉ pNbr T x := fun h => (mem_filter.mp h).2.1 rfl
    have hy_np : y ∉ pNbr T y := fun h => (mem_filter.mp h).2.1 rfl
    have hz_np : z ∉ pNbr T z := fun h => (mem_filter.mp h).2.1 rfl
    have hWx_ge7 : 7 ≤ Wx.card := by
      have hsub : pNbr T x ∩ {x, y, z} ⊆ {y, z} := fun w hw => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hw; simp only [mem_insert, mem_singleton] at h2 ⊢
        rcases h2 with rfl | h | h; exact absurd h1 hx_np; exact Or.inl h; exact Or.inr h
      have := card_sdiff_add_card_inter (pNbr T x) {x, y, z}
      have := (card_le_card hsub).trans (card_insert_le y {z}); rw [card_singleton] at this; dsimp only [Wx]; omega
    have hWy_ge7 : 7 ≤ Wy.card := by
      have hsub : pNbr T y ∩ {x, y, z} ⊆ {x, z} := fun w hw => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hw; simp only [mem_insert, mem_singleton] at h2 ⊢
        rcases h2 with h | rfl | h; exact Or.inl h; exact absurd h1 hy_np; exact Or.inr h
      have := card_sdiff_add_card_inter (pNbr T y) {x, y, z}
      have := (card_le_card hsub).trans (card_insert_le x {z}); rw [card_singleton] at this; dsimp only [Wy]; omega
    have hWz_ge5 : 5 ≤ Wz.card := by
      have hsub : pNbr T z ∩ {x, y, z} ⊆ {x, y} := fun w hw => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hw; simp only [mem_insert, mem_singleton] at h2 ⊢
        rcases h2 with h | h | rfl; exact Or.inl h; exact Or.inr h; exact absurd h1 hz_np
      have := card_sdiff_add_card_inter (pNbr T z) {x, y, z}
      have := (card_le_card hsub).trans (card_insert_le x {y}); rw [card_singleton] at this; dsimp only [Wz]; omega
    -- Notice u2 ∉ Wx (since x is in u2's star!), u1 ∉ Wy (y is in u1's star!), u1, u2 ∉ Wz!
    have hu1_in_x : ∃ t ∈ S, u1 ∈ t ∧ y ∈ t := by
      -- Since d S y = 1 and y misses u2 and v3, y's unique triple must contain u1!
      have hdSy : d S y = 1 := by
        have heq : T.filter (fun t => y ∈ t) = S.filter (fun t => y ∈ t) := by
          ext t; simp only [S, mem_filter, mem_erase]; constructor
          · intro ⟨ht, hyt⟩; exact ⟨⟨fun htb => hy_nb (htb ▸ hyt), ht⟩, hyt⟩
          · intro ⟨⟨_, ht⟩, hyt⟩; exact ⟨ht, hyt⟩
        change (S.filter fun t => y ∈ t).card = 1; rw [← heq]; exact hy
      have hdSy' : (S.filter fun t => y ∈ t).card = 1 := hdSy
      obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (S.filter fun t => y ∈ t).card)
      obtain ⟨htS, hyt⟩ := mem_filter.mp ht
      obtain ⟨u, hu⟩ := hb_meet t (mem_of_mem_erase htS)
      obtain ⟨hub, hut⟩ := mem_inter.mp hu
      rw [hbeq] at hub; simp only [mem_insert, mem_singleton] at hub
      rcases hub with rfl | rfl | rfl
      · exact ⟨t, htS, hut, hyt⟩
      · exact absurd ⟨hut, hyt⟩ (hno_u2y t (mem_of_mem_erase htS))
      · exact absurd ⟨hut, hyt⟩ (hno_v3y t (mem_of_mem_erase htS))
    have hu2_in_x : ∃ t ∈ S, u2 ∈ t ∧ x ∈ t := by
      have hdSx : d S x = 1 := by
        have heq : T.filter (fun t => x ∈ t) = S.filter (fun t => x ∈ t) := by
          ext t; simp only [S, mem_filter, mem_erase]; constructor
          · intro ⟨ht, hxt⟩; exact ⟨⟨fun htb => hx_nb (htb ▸ hxt), ht⟩, hxt⟩
          · intro ⟨⟨_, ht⟩, hxt⟩; exact ⟨ht, hxt⟩
        change (S.filter fun t => x ∈ t).card = 1; rw [← heq]; exact hx
      have hdSx' : (S.filter fun t => x ∈ t).card = 1 := hdSx
      obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (S.filter fun t => x ∈ t).card)
      obtain ⟨htS, hxt⟩ := mem_filter.mp ht
      obtain ⟨u, hu⟩ := hb_meet t (mem_of_mem_erase htS)
      obtain ⟨hub, hut⟩ := mem_inter.mp hu
      rw [hbeq] at hub; simp only [mem_insert, mem_singleton] at hub
      rcases hub with rfl | rfl | rfl
      · exact absurd ⟨hut, hxt⟩ (hno_u1x t (mem_of_mem_erase htS))
      · exact ⟨t, htS, hut, hxt⟩
      · exact absurd ⟨hut, hxt⟩ (hno_v3x t (mem_of_mem_erase htS))
    have hz_in_u12 : (∃ t ∈ S, u1 ∈ t ∧ z ∈ t) ∧ (∃ t ∈ S, u2 ∈ t ∧ z ∈ t) := by
      have hdSz : d S z = 2 := by
        have heq : T.filter (fun t => z ∈ t) = S.filter (fun t => z ∈ t) := by
          ext t; simp only [S, mem_filter, mem_erase]; constructor
          · intro ⟨ht, hzt⟩; exact ⟨⟨fun htb => hz_nb (htb ▸ hzt), ht⟩, hzt⟩
          · intro ⟨⟨_, ht⟩, hzt⟩; exact ⟨ht, hzt⟩
        change (S.filter fun t => z ∈ t).card = 2; rw [← heq]; exact hdz
      obtain ⟨ta, tb, hab, htab⟩ := card_eq_two.mp hdSz
      have hta' := mem_filter.mp (htab.symm ▸ mem_insert_self ta {tb} : ta ∈ S.filter fun t => z ∈ t)
      have htb' := mem_filter.mp (htab.symm ▸ mem_insert_of_mem (mem_singleton_self tb) : tb ∈ S.filter fun t => z ∈ t)
      have hhit : ∀ t ∈ S, z ∈ t → u1 ∈ t ∨ u2 ∈ t := fun t htS hzt => by
        obtain ⟨u, hu⟩ := hb_meet t (mem_of_mem_erase htS)
        obtain ⟨hub, hut⟩ := mem_inter.mp hu
        rw [hbeq] at hub; simp only [mem_insert, mem_singleton] at hub
        rcases hub with rfl | rfl | rfl; exact Or.inl hut; exact Or.inr hut
        exact absurd ⟨hut, hzt⟩ (hno_v3z t (mem_of_mem_erase htS))
      have hnot_same : ∀ u ∈ b, ¬ (u ∈ ta ∧ u ∈ tb) := fun u hub ⟨h1, h2⟩ => by
        have huz : u ≠ z := fun h => hz_nb (h ▸ hub)
        have hsub : ({u, z} : Blk) ⊆ ta ∩ tb := fun q hq => by
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl; exact mem_inter.mpr ⟨h1, h2⟩; exact mem_inter.mpr ⟨hta'.2, htb'.2⟩
        have h2c := card_pair huz; have := card_le_card hsub
        have := Packing.linear hT ta (mem_of_mem_erase hta'.1) tb (mem_of_mem_erase htb'.1) hab; omega
      rcases hhit ta hta'.1 hta'.2 with ha1 | ha2 <;> rcases hhit tb htb'.1 htb'.2 with hb1 | hb2
      · exact absurd ⟨ha1, hb1⟩ (hnot_same u1 (hbeq ▸ by simp))
      · exact ⟨⟨ta, hta'.1, ha1, hta'.2⟩, ⟨tb, htb'.1, hb2, htb'.2⟩⟩
      · exact ⟨⟨tb, htb'.1, hb1, htb'.2⟩, ⟨ta, hta'.1, ha2, hta'.2⟩⟩
      · exact absurd ⟨ha2, hb2⟩ (hnot_same u2 (hbeq ▸ by simp))
    have hu2_nWx : u2 ∉ Wx := fun h => by
      obtain ⟨t, htS, hu2t, hxt⟩ := hu2_in_x
      exact (mem_filter.mp (mem_sdiff.mp h).1).2.2 t (mem_of_mem_erase htS) ⟨hxt, hu2t⟩
    have hu1_nWz : u1 ∉ Wz := fun h => by
      obtain ⟨t, htS, hu1t, hzt⟩ := hz_in_u12.1
      exact (mem_filter.mp (mem_sdiff.mp h).1).2.2 t (mem_of_mem_erase htS) ⟨hzt, hu1t⟩
    have hu2_nWz : u2 ∉ Wz := fun h => by
      obtain ⟨t, htS, hu2t, hzt⟩ := hz_in_u12.2
      exact (mem_filter.mp (mem_sdiff.mp h).1).2.2 t (mem_of_mem_erase htS) ⟨hzt, hu2t⟩
    have hWz_sub : Wz ⊆ (univ \ b) ∪ {v3} := fun w hw => by
      by_cases hwb : w ∈ b
      · rw [hbeq] at hwb; simp only [mem_insert, mem_singleton] at hwb
        rcases hwb with h | h | h
        · exact absurd (h ▸ hw) hu1_nWz
        · exact absurd (h ▸ hw) hu2_nWz
        · exact mem_union_right _ (h ▸ mem_singleton_self v3)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ w, hwb⟩)
    -- Step 1: Pick c0 ∈ Sx ∩ Sy ∩ Sz and wz0 ∈ uncV c c0 ∩ Wz, add {x, y} and {z, wz0} in c0!
    let Sxyz := Sx ∩ Sy ∩ Sz
    have hSxyz_ge2 : 2 ≤ Sxyz.card := by
      have h1 : 4 ≤ (Sx ∩ Sy).card := by
        have := card_union_add_card_inter Sx Sy
        have := card_le_card (union_subset hSx_sub hSy_sub); omega
      have h2 := card_union_add_card_inter (Sx ∩ Sy) Sz
      have := card_le_card (union_subset ((inter_subset_left (s₁ := Sx) (s₂ := Sy)).trans hSx_sub) hSz_sub); change 2 ≤ ((Sx ∩ Sy) ∩ Sz).card; omega
    obtain ⟨c_a, hc_a, c_b, hc_b, hcab⟩ := one_lt_card.mp (by omega : 1 < Sxyz.card)
    have hunc2 := card_uncV_union2_ge8 hT hcab (hpair c_a) (hpair c_b)
    have hstep1 : (uncV c c_a ∩ Wz).Nonempty ∨ (uncV c c_b ∩ Wz).Nonempty := by
      by_contra hnot
      have h1 : ¬ (uncV c c_a ∩ Wz).Nonempty := fun h => hnot (Or.inl h)
      have h2 : ¬ (uncV c c_b ∩ Wz).Nonempty := fun h => hnot (Or.inr h)
      have hdisj : Disjoint (uncV c c_a ∪ uncV c c_b) Wz :=
        disjoint_union_left.mpr ⟨disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h1),
          disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h2)⟩
      have := card_union_of_disjoint hdisj
      have hle := card_le_card (subset_univ ((uncV c c_a ∪ uncV c c_b) ∪ Wz))
      rw [card_univ, Fintype.card_fin] at hle; omega
    obtain ⟨c0, hc0_Sxyz, wz0, hwz0_unc, hwz0_Wz⟩ : ∃ c0 ∈ Sxyz, ∃ wz0 ∈ uncV c c0, wz0 ∈ Wz := by
      rcases hstep1 with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact ⟨c_a, hc_a, w, (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩
      · exact ⟨c_b, hc_b, w, (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩
    have hc0_Sx : c0 ∈ Sx := (mem_inter.mp (mem_inter.mp hc0_Sxyz).1).1
    have hc0_Sy : c0 ∈ Sy := (mem_inter.mp (mem_inter.mp hc0_Sxyz).1).2
    have hc0_Sz : c0 ∈ Sz := (mem_inter.mp hc0_Sxyz).2
    have hx_c0 : x ∈ uncV c c0 := (mem_filter.mp (mem_of_mem_erase hc0_Sx)).2
    have hy_c0 : y ∈ uncV c c0 := (mem_filter.mp (mem_of_mem_erase hc0_Sy)).2
    have hz_c0 : z ∈ uncV c c0 := (mem_filter.mp (mem_of_mem_erase hc0_Sz)).2
    have hwz0_ne : wz0 ≠ x ∧ wz0 ≠ y ∧ wz0 ≠ z := by
      have h := (mem_sdiff.mp hwz0_Wz).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
    have hxy_P : ({x, y} : Blk) ∈ PairsLocal (complete T) := (mem_pairs_complete hT hyx.symm).mpr hno_xy
    have hzw0_P : ({z, wz0} : Blk) ∈ PairsLocal (complete T) :=
      (mem_pairs_complete hT hwz0_ne.2.2.symm).mpr (mem_filter.mp (mem_sdiff.mp hwz0_Wz).1).2.2
    let N0 : Col7 → Spc := fun _ => ∅
    have hN0 : Compat7 T c N0 := compat7_empty c
    let N1a := addEdge N0 c0 x y
    have hN1a : Compat7 T c N1a := compat7_addEdge hT hN0 hyx.symm
      (mem_filter.mpr ⟨mem_univ y, hyx, hno_xy⟩) hx_c0 hy_c0 (by simp [N0, usedV]) (by simp [N0, usedV]) (by simp [N0, usedEdges])
    let N1 := addEdge N1a c0 z wz0
    have hN1 : Compat7 T c N1 := compat7_addEdge hT hN1a hwz0_ne.2.2.symm
      (mem_sdiff.mp hwz0_Wz).1 hz_c0 hwz0_unc
      (by simp [N1a, addEdge, N0, usedV, hzx, hzy])
      (by simp [N1a, addEdge, N0, usedV, hwz0_ne.1, hwz0_ne.2.1])
      (by
        simp only [N1a, addEdge, N0, usedEdges, mem_biUnion, mem_univ, true_and, not_exists]
        intro j; split_ifs <;> simp only [mem_insert, notMem_empty, or_false]
        · intro heq
          have : z ∈ ({x, y} : Blk) := heq ▸ mem_insert_self z {wz0}
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hzx h; exact hzy h
        · exact id)
    -- Step 2: Pick c1 ∈ Sz.erase c0 and wz1 ∈ uncV c c1 ∩ (Wz.erase wz0) via no_four_covered_3cols!
    have hWz_er_ge4 : 4 ≤ (Wz.erase wz0).card := by rw [card_erase_of_mem hwz0_Wz]; omega
    obtain ⟨P4z, hP4z_sub, hP4z_card⟩ := exists_subset_card_eq hWz_er_ge4
    have hSz_er3 : (Sz.erase c0).card = 3 := by rw [card_erase_of_mem hc0_Sz, hSz4]
    have hSz_er_ncb : cb ∉ Sz.erase c0 := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
    obtain ⟨wz1, hwz1_P4, c1, hc1_Sz_er, hwz1_unc⟩ := no_four_covered_3cols hT hb hb_meet hu12 hu13 hu23 hbeq
      hc hpair hSz_er3 hSz_er_ncb hP4z_card (hP4z_sub.trans ((erase_subset _ _).trans hWz_sub))
    have hc1_nc0 : c1 ≠ c0 := (mem_erase.mp hc1_Sz_er).1
    have hc1_Sz : c1 ∈ Sz := mem_of_mem_erase hc1_Sz_er
    have hz_c1 : z ∈ uncV c c1 := (mem_filter.mp (mem_of_mem_erase hc1_Sz)).2
    have hwz1_er : wz1 ∈ Wz.erase wz0 := hP4z_sub hwz1_P4
    have hwz1_nwz0 : wz1 ≠ wz0 := (mem_erase.mp hwz1_er).1
    have hwz1_Wz : wz1 ∈ Wz := mem_of_mem_erase hwz1_er
    have hwz1_ne : wz1 ≠ x ∧ wz1 ≠ y ∧ wz1 ≠ z := by
      have h := (mem_sdiff.mp hwz1_Wz).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
    let N2 := addEdge N1 c1 z wz1
    have hN1_empty_of_ne : ∀ j, j ≠ c0 → N1 j = ∅ := fun j hj => by
      simp [N1, N1a, addEdge, N0, hj]
    have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hwz1_ne.2.2.symm
      (mem_sdiff.mp hwz1_Wz).1 hz_c1 hwz1_unc
      (by simp [usedV, hN1_empty_of_ne c1 hc1_nc0])
      (by simp [usedV, hN1_empty_of_ne c1 hc1_nc0])
      (by
        simp only [usedEdges, mem_biUnion, mem_univ, true_and, not_exists]
        intro j hj
        by_cases hj0 : j = c0
        · subst hj0; dsimp only [N1, N1a, addEdge, N0] at hj; simp only [↓reduceIte, mem_insert, notMem_empty, or_false] at hj
          rcases hj with heq | heq
          · have : wz1 ∈ ({z, wz0} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self wz1)
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hwz1_ne.2.2 h; exact hwz1_nwz0 h
          · have : z ∈ ({x, y} : Blk) := heq ▸ mem_insert_self z {wz1}
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hzx h; exact hzy h
        · rw [hN1_empty_of_ne j hj0] at hj; exact notMem_empty _ hj)
    have hN2_usedV_sub : ∀ j, j ≠ c0 → usedV N2 j ⊆ if j = c1 then {z, wz1} else ∅ := fun j hj0 => by
      by_cases hj1 : j = c1
      · rw [if_pos hj1]; simp [hj1, N2, addEdge, usedV, hN1_empty_of_ne c1 hc1_nc0]
      · simp [hj1, N2, addEdge, usedV, hN1_empty_of_ne j hj0]
    -- Step 3: Match y in 3 of the 4 colors of Fy := Sy.erase c0 into Wy!
    let Fy := Sy.erase c0
    have hFy4 : Fy.card = 4 := by rw [card_erase_of_mem hc0_Sy, hSy5]
    let Ay : Col7 → Blk := fun i => (uncV c i \ usedV N2 i) ∩ Wy
    have hHall_y : ∀ K ⊆ Fy, K.card ≤ (K.biUnion Ay).card + 1 := by
      intro K hKFy
      by_cases hK1 : K.card ≤ 1
      · omega
      have hK_ge2 : 2 ≤ K.card := by omega
      have hK_le4 : K.card ≤ 4 := (card_le_card hKFy).trans hFy4.le
      have hBy_le5 : (univ \ Wy).card ≤ 5 := by
        rw [card_sdiff_of_subset (subset_univ Wy), card_univ, Fintype.card_fin]; omega
      -- Any w ∈ (K.biUnion uncV c) \ (univ \ Wy) that is NOT in K.biUnion Ay must equal wz1 (the ONLY vertex of Wy used in Fy)!
      have hcov_y : (K.biUnion (uncV c)) \ (univ \ Wy) ⊆ K.biUnion Ay ∪ {wz1} := fun w hw => by
        obtain ⟨hwu, hwnB⟩ := mem_sdiff.mp hw
        have hwWy : w ∈ Wy := by by_contra h; exact hwnB (mem_sdiff.mpr ⟨mem_univ w, h⟩)
        obtain ⟨i, hiK, hwi⟩ := mem_biUnion.mp hwu
        by_cases hw_used : w ∈ usedV N2 i
        · have hi0 : i ≠ c0 := (mem_erase.mp (hKFy hiK)).1
          have hsub := hN2_usedV_sub i hi0 hw_used
          by_cases hi1 : i = c1
          · rw [if_pos hi1] at hsub; simp only [mem_insert, mem_singleton] at hsub
            rcases hsub with h | h
            · exact absurd (h ▸ (by simp : z ∈ ({x, y, z} : Blk))) (mem_sdiff.mp hwWy).2
            · exact mem_union_right _ (h ▸ mem_singleton_self wz1)
          · rw [if_neg hi1] at hsub; exact absurd hsub (notMem_empty w)
        · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hiK, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hwi, hw_used⟩, hwWy⟩⟩)
      have hstep : (K.biUnion (uncV c)).card - 5 ≤ (K.biUnion Ay).card + 1 := by
        have h1 := card_sdiff_add_card_inter (K.biUnion (uncV c)) (univ \ Wy)
        have h2 := card_le_card (inter_subset_right (s₁ := K.biUnion (uncV c)) (s₂ := univ \ Wy))
        have h3 := (card_le_card hcov_y).trans (card_union_le (K.biUnion Ay) {wz1})
        rw [card_singleton] at h3
        omega
      by_cases hK4 : K.card = 4
      · have h10 := card_uncV_union4_ge10 hT hK4 (fun i _ => hpair i); omega
      · obtain ⟨i1, hi1, i2, hi2, hne⟩ := one_lt_card.mp (by omega : 1 < K.card)
        have h8 := card_uncV_union2_ge8 hT hne (hpair i1) (hpair i2)
        have hsub2 : uncV c i1 ∪ uncV c i2 ⊆ K.biUnion (uncV c) :=
          union_subset (subset_biUnion_of_mem (uncV c) hi1) (subset_biUnion_of_mem (uncV c) hi2)
        have := card_le_card hsub2; omega
    obtain ⟨Ky3, hKy_sub, hKy3_card, fy, hfy_inj, hfy_mem⟩ :=
      hall_defect Fy Ay 3 (by omega) (fun K hK => by have := hHall_y K hK; omega)
    have hKy3_sub : Ky3 ⊆ Ky3 := Subset.rfl
    let N3 := addStar N2 y Ky3 fy
    have hN3 : Compat7 T c N3 := compat7_addStar hT hN2 hfy_inj
      (fun i hi => (mem_sdiff.mp (mem_inter.mp (hfy_mem i hi)).2).1)
      (fun i hi => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (hKy_sub hi)))).2)
      (fun i hi => (mem_sdiff.mp (mem_inter.mp (hfy_mem i hi)).1).1)
      (fun i hi => by
        have hi0 : i ≠ c0 := (mem_erase.mp (hKy_sub hi)).1
        intro hyu
        have hsub := hN2_usedV_sub i hi0 hyu
        by_cases hi1 : i = c1
        · rw [if_pos hi1] at hsub; simp only [mem_insert, mem_singleton] at hsub
          rcases hsub with h | h; exact hzy h.symm; exact hwz1_ne.2.1 h.symm
        · rw [if_neg hi1] at hsub; exact notMem_empty y hsub)
      (fun i hi => (mem_sdiff.mp (mem_inter.mp (hfy_mem i hi)).1).2)
      (fun i hi => by
        have hfyW := (mem_inter.mp (hfy_mem i hi)).2
        have hfy_ne : fy i ≠ x ∧ fy i ≠ y ∧ fy i ≠ z := by
          have h := (mem_sdiff.mp hfyW).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
        simp only [usedEdges, mem_biUnion, mem_univ, true_and, not_exists]
        intro j hj
        by_cases hj0 : j = c0
        · rw [hj0] at hj; dsimp only [N2, N1, N1a, addEdge, N0] at hj
          rw [if_neg hc1_nc0.symm] at hj; simp only [↓reduceIte, mem_insert, notMem_empty, or_false] at hj
          rcases hj with heq | heq
          · have : y ∈ ({z, wz0} : Blk) := heq ▸ mem_insert_self y {fy i}
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hzy h.symm; exact hwz0_ne.2.1 h.symm
          · have : fy i ∈ ({x, y} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self (fy i))
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hfy_ne.1 h; exact hfy_ne.2.1 h
        · by_cases hj1 : j = c1
          · rw [hj1] at hj; dsimp only [N2, addEdge] at hj; rw [if_pos rfl, hN1_empty_of_ne c1 hc1_nc0] at hj
            simp only [mem_insert, notMem_empty, or_false] at hj
            have : y ∈ ({z, wz1} : Blk) := hj ▸ mem_insert_self y {fy i}
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hzy h.symm; exact hwz1_ne.2.1 h.symm
          · dsimp only [N2, addEdge] at hj; rw [if_neg hj1, hN1_empty_of_ne j hj0] at hj; exact notMem_empty _ hj)
    -- Step 4: Match x in 2 of the 4 colors of Fx := Sx.erase c0 into Wx!
    let Fx := Sx.erase c0
    have hFx4 : Fx.card = 4 := by rw [card_erase_of_mem hc0_Sx, hSx5]
    let Ax : Col7 → Blk := fun i => (uncV c i \ usedV N3 i) ∩ Wx
    -- Bound ∑_{i ∈ K} |(usedV N3 i) ∩ Wx| ≤ 4 for any K ⊆ Fx!
    have hused_N3_sub : ∀ i ∈ Fx, usedV N3 i ∩ Wx ⊆ (if i = c1 then {wz1} else ∅) ∪ (if i ∈ Ky3 then {fy i} else ∅) := fun i hi w hw => by
      have hi0 : i ≠ c0 := (mem_erase.mp hi).1
      obtain ⟨hwu, hwWx⟩ := mem_inter.mp hw
      have hw_nxyz : w ≠ x ∧ w ≠ y ∧ w ≠ z := by
        have h := (mem_sdiff.mp hwWx).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
      obtain ⟨e, heN3, hwe⟩ := mem_biUnion.mp hwu
      dsimp only [N3, addStar] at heN3
      by_cases hiK : i ∈ Ky3
      · rw [if_pos hiK] at heN3
        rcases mem_insert.mp heN3 with rfl | heN2
        · dsimp only [id] at hwe; simp only [mem_insert, mem_singleton] at hwe
          rcases hwe with rfl | rfl; exact absurd rfl hw_nxyz.2.1
          exact mem_union_right _ (by rw [if_pos hiK]; exact mem_singleton_self _)
        · have hsub := hN2_usedV_sub i hi0 (mem_biUnion.mpr ⟨e, heN2, hwe⟩)
          by_cases hi1 : i = c1
          · rw [if_pos hi1] at hsub; simp only [mem_insert, mem_singleton] at hsub
            rcases hsub with rfl | rfl; exact absurd rfl hw_nxyz.2.2
            exact mem_union_left _ (by rw [if_pos hi1]; exact mem_singleton_self _)
          · rw [if_neg hi1] at hsub; exact absurd hsub (notMem_empty w)
      · rw [if_neg hiK] at heN3
        have hsub := hN2_usedV_sub i hi0 (mem_biUnion.mpr ⟨e, heN3, hwe⟩)
        by_cases hi1 : i = c1
        · rw [if_pos hi1] at hsub; simp only [mem_insert, mem_singleton] at hsub
          rcases hsub with rfl | rfl; exact absurd rfl hw_nxyz.2.2
          exact mem_union_left _ (by rw [if_pos hi1]; exact mem_singleton_self _)
        · rw [if_neg hi1] at hsub; exact absurd hsub (notMem_empty w)
    have hsum_used_N3 : ∀ K ⊆ Fx, ∑ i ∈ K, (usedV N3 i ∩ Wx).card ≤ 4 := fun K hKFx => by
      calc ∑ i ∈ K, (usedV N3 i ∩ Wx).card
          ≤ ∑ i ∈ K, ((if i = c1 then 1 else 0) + (if i ∈ Ky3 then 1 else 0)) := sum_le_sum fun i hi => by
            have h1 := (card_le_card (hused_N3_sub i (hKFx hi))).trans (card_union_le _ _)
            by_cases hc1i : i = c1 <;> by_cases hKi : i ∈ Ky3
            · rw [if_pos hc1i, if_pos hKi] at h1 ⊢; rw [card_singleton, card_singleton] at h1; omega
            · rw [if_pos hc1i, if_neg hKi] at h1 ⊢; rw [card_singleton, card_empty] at h1; omega
            · rw [if_neg hc1i, if_pos hKi] at h1 ⊢; rw [card_empty, card_singleton] at h1; omega
            · rw [if_neg hc1i, if_neg hKi] at h1 ⊢; rw [card_empty] at h1; omega
        _ = (∑ i ∈ K, if i = c1 then 1 else 0) + (∑ i ∈ K, if i ∈ Ky3 then 1 else 0) := sum_add_distrib
        _ ≤ 1 + 3 := by
            have h1 : (∑ i ∈ K, if i = c1 then 1 else 0) ≤ 1 := by
              rw [← card_filter]; exact card_le_one.mpr fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
            have h2 : (∑ i ∈ K, if i ∈ Ky3 then 1 else 0) ≤ 3 := by
              rw [← card_filter]; exact (card_le_card fun a ha => (mem_filter.mp ha).2).trans hKy3_card.le
            omega
        _ = 4 := rfl
    have hHall_x : ∀ K ⊆ Fx, K.card ≤ (K.biUnion Ax).card + 2 := by
      intro K hKFx
      by_cases hK2 : K.card ≤ 2
      · omega
      have hK_le4 : K.card ≤ 4 := (card_le_card hKFx).trans hFx4.le
      let Bad : Blk := Wx \ K.biUnion Ax
      have hBad_sub : Bad ⊆ Wx := sdiff_subset
      have hBad_eq : Bad.card + (K.biUnion Ax).card = Wx.card := by
        have hsub : K.biUnion Ax ⊆ Wx := fun w hw => by obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw; exact (mem_inter.mp hwi).2
        exact card_sdiff_add_card_eq_card hsub
      -- Every w ∈ Bad is in covV c i ∪ usedV N3 i for EVERY i ∈ K!
      have hBad_block : ∀ w ∈ Bad, ∀ i ∈ K, w ∈ covV c i ∨ w ∈ usedV N3 i := fun w hw i hi => by
        obtain ⟨hwWx, hwnA⟩ := mem_sdiff.mp hw
        by_cases hwc : w ∈ covV c i
        · exact Or.inl hwc
        · right; by_contra hwu
          exact hwnA (mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwc⟩, hwu⟩, hwWx⟩⟩)
      have hdc_Bad : K.card * Bad.card ≤ ∑ i ∈ K, (covV c i ∩ Bad).card + ∑ i ∈ K, (usedV N3 i ∩ Wx).card := by
        have h1 : K.card * Bad.card = ∑ i ∈ K, Bad.card := by simp
        rw [h1, ← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        have hsub : Bad ⊆ (covV c i ∩ Bad) ∪ (usedV N3 i ∩ Wx) := fun w hw => by
          rcases hBad_block w hw i hi with hc' | hu'
          · exact mem_union_left _ (mem_inter.mpr ⟨hc', hw⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hu', hBad_sub hw⟩)
        exact (card_le_card hsub).trans (card_union_le _ _)
      have hused4 := hsum_used_N3 K hKFx
      by_cases hK4 : K.card = 4
      · -- |K| = 4: ∑_{i ∈ K} |covV c i ∩ Bad| ≤ ∑_{w ∈ Bad} d S w ≤ 3 * Bad.card + 1!
        have hK_ncb : cb ∉ K := fun h => (mem_erase.mp (mem_of_mem_erase (hKFx h))).1 rfl
        have hcov_deg : ∑ i ∈ K, (covV c i ∩ Bad).card ≤ ∑ w ∈ Bad, d S w := by
          have hswap : ∑ i ∈ K, (covV c i ∩ Bad).card = ∑ w ∈ Bad, (K.filter fun i => w ∈ covV c i).card := by
            simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]
            refine sum_congr rfl fun w _ => ?_
            rw [← sum_filter]; congr 1; ext i; simp [mem_inter, mem_filter, and_comm]
          rw [hswap]
          refine sum_le_sum fun w _ => ?_
          -- Each color i ∈ K with w ∈ covV c i gives a triple of S containing w (distinct across colors)!
          have hcard : (K.biUnion fun i => (colClass c i).filter fun t => w ∈ t).card ≤ d S w := by
            refine card_le_card fun t ht => ?_
            obtain ⟨i, hiK, hti⟩ := mem_biUnion.mp ht
            obtain ⟨htc, hwt⟩ := mem_filter.mp hti
            obtain ⟨htT, hci⟩ := mem_colClass.mp htc
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun htb => by subst htb; have hcb_i : cb = i := hci; exact hK_ncb (hcb_i ▸ hiK), htT⟩, hwt⟩
          have hdisj : Set.PairwiseDisjoint (↑K : Set Col7) (fun i => (colClass c i).filter fun t => w ∈ t) :=
            fun i _ j _ hij => disjoint_filter_filter (disjoint_left.mpr fun t h1 h2 =>
              hij ((mem_colClass.mp h1).2.symm.trans (mem_colClass.mp h2).2))
          rw [card_biUnion hdisj] at hcard
          have hle_filt : (K.filter fun i => w ∈ covV c i).card ≤ ∑ i ∈ K, ((colClass c i).filter fun t => w ∈ t).card := by
            calc (K.filter fun i => w ∈ covV c i).card
                = ∑ _i ∈ K.filter (fun i => w ∈ covV c i), 1 := by simp
              _ ≤ ∑ i ∈ K.filter (fun i => w ∈ covV c i), ((colClass c i).filter fun t => w ∈ t).card := sum_le_sum fun i hi => by
                  obtain ⟨A, hA, hwt⟩ := mem_covV.mp (mem_filter.mp hi).2
                  exact card_pos.mpr ⟨A.1, mem_filter.mpr ⟨mem_colClass.mpr ⟨A.2, hA⟩, hwt⟩⟩
              _ ≤ ∑ i ∈ K, ((colClass c i).filter fun t => w ∈ t).card := sum_le_sum_of_subset (filter_subset _ K)
          omega
        have hdeg_Bad : ∑ w ∈ Bad, d S w ≤ 3 * Bad.card + 1 := by
          have h1 : ∀ w ∈ Bad, d S w ≤ 3 + if w = u1 then 1 else 0 := fun w hw => by
            have hwWx := hBad_sub hw
            have hw_nxyz : w ≠ x ∧ w ≠ y ∧ w ≠ z := by
              have h := (mem_sdiff.mp hwWx).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
            by_cases hwb : w ∈ b
            · rw [hbeq] at hwb; simp only [mem_insert, mem_singleton] at hwb
              rcases hwb with hw1 | hw2 | hw3
              · rw [hw1, hdu1S]; simp
              · exact absurd (hw2 ▸ hwWx) hu2_nWx
              · rw [hw3, hdSv3]; simp [hu13.symm]
            · have := hother_S3 w hwb hw_nxyz.1 hw_nxyz.2.1 hw_nxyz.2.2; change d (T.erase b) w ≤ _; omega
          calc ∑ w ∈ Bad, d S w ≤ ∑ w ∈ Bad, (3 + if w = u1 then 1 else 0) := sum_le_sum h1
            _ = (∑ _w ∈ Bad, 3) + (∑ w ∈ Bad, if w = u1 then 1 else 0) := sum_add_distrib
            _ ≤ 3 * Bad.card + 1 := by
                have h2 : (∑ w ∈ Bad, if w = u1 then 1 else 0) ≤ 1 := by
                  rw [← card_filter]; exact card_le_one.mpr fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
                simp only [sum_const, smul_eq_mul]; omega
        rw [hK4] at hdc_Bad; omega
      · -- |K| = 3: need (K.biUnion Ax).card ≥ 1, i.e., Bad.card < Wx.card!
        have hK3 : K.card = 3 := by omega
        by_contra hlt1
        have hA0 : (K.biUnion Ax).card = 0 := by omega
        have hBad_eq_Wx : Bad.card = Wx.card := by omega
        -- Count ∑_{i ∈ K} |covV c i ∩ Wx| ≤ ∑_{t ∈ TK} |t ∩ Wx|!
        let TK : Spc := K.biUnion (colClass c)
        have hK_ncb : cb ∉ K := fun h => (mem_erase.mp (mem_of_mem_erase (hKFx h))).1 rfl
        have hTK_sub : TK ⊆ S := fun t ht => by
          obtain ⟨i, hiK, hti⟩ := mem_biUnion.mp ht
          obtain ⟨htT, hci⟩ := mem_colClass.mp hti
          exact mem_erase.mpr ⟨fun htb => by subst htb; have hcb_i : cb = i := hci; exact hK_ncb (hcb_i ▸ hiK), htT⟩
        have hcol_disj : Set.PairwiseDisjoint (↑K : Set Col7) (colClass c) := fun i _ j _ hij =>
          disjoint_left.mpr fun t h1 h2 => hij ((mem_colClass.mp h1).2.symm.trans (mem_colClass.mp h2).2)
        have hTK_le6 : TK.card ≤ 6 := by
          rw [card_biUnion hcol_disj]
          calc ∑ i ∈ K, (colClass c i).card ≤ ∑ _i ∈ K, 2 := sum_le_sum fun i _ => hpair i
            _ = 6 := by rw [sum_const, hK3]; rfl
        have hcov_TK : ∑ i ∈ K, (covV c i ∩ Bad).card ≤ ∑ t ∈ TK, (t ∩ Wx).card := by
          have h1 : ∀ i ∈ K, (covV c i ∩ Bad).card ≤ ∑ t ∈ colClass c i, (t ∩ Wx).card := fun i _ => by
            have hsub : covV c i ∩ Bad ⊆ (colClass c i).biUnion fun t => t ∩ Wx := fun w hw => by
              obtain ⟨hwc, hwb⟩ := mem_inter.mp hw
              obtain ⟨A, hA, hwt⟩ := mem_covV.mp hwc
              exact mem_biUnion.mpr ⟨A.1, mem_colClass.mpr ⟨A.2, hA⟩, mem_inter.mpr ⟨hwt, hBad_sub hwb⟩⟩
            exact (card_le_card hsub).trans card_biUnion_le
          calc ∑ i ∈ K, (covV c i ∩ Bad).card ≤ ∑ i ∈ K, ∑ t ∈ colClass c i, (t ∩ Wx).card := sum_le_sum h1
            _ = ∑ t ∈ TK, (t ∩ Wx).card := (sum_biUnion hcol_disj).symm
        -- Count how many triples t ∈ S satisfy t ⊆ Wx (so |t ∩ Wx| = 3)!
        let Full : Spc := S.filter fun t => t ⊆ Wx
        have hsum_TK : ∑ t ∈ TK, (t ∩ Wx).card ≤ 2 * TK.card + (TK ∩ Full).card := by
          calc ∑ t ∈ TK, (t ∩ Wx).card ≤ ∑ t ∈ TK, (2 + if t ∈ Full then 1 else 0) := sum_le_sum fun t ht => by
                have ht3 := Packing.size hT t (mem_of_mem_erase (hTK_sub ht))
                by_cases htf : t ∈ Full
                · rw [if_pos htf]; have := card_le_card (inter_subset_left (s₁ := t) (s₂ := Wx)); omega
                · rw [if_neg htf]
                  have hlt : (t ∩ Wx).card < 3 := by
                    by_contra hge
                    have heq : t ∩ Wx = t := eq_of_subset_of_card_le inter_subset_left (by omega)
                    exact htf (mem_filter.mpr ⟨hTK_sub ht, heq ▸ inter_subset_right⟩)
                  omega
            _ = (∑ _t ∈ TK, 2) + (∑ t ∈ TK, if t ∈ Full then 1 else 0) := sum_add_distrib
            _ = 2 * TK.card + (TK ∩ Full).card := by
                rw [sum_const, smul_eq_mul, mul_comm, ← card_filter, filter_mem_eq_inter]
        -- Bound Full.card! Every t ∈ Full misses u2 (so t ∈ S1 ∪ S3)!
        -- In S1 (card 4), ty (containing y) and tz (containing z) are NOT in Full!
        -- Wait: could ty = tz? Only if {u1, y, z} ∈ S1 (in which case z ∉ pNbr y, unrelated to Wx; still only 1 triple of S1 is excluded if ty=tz? Wait: NO, if ty = tz = {u1, y, z}, then z ∈ S1 with y, so 3 triples of S1 miss y,z! WAIT A SECOND!)
        -- CHECK THAT! If {u1, y, z} ∈ S1, then S1 has 3 triples missing {y, z}, AND {u2, x, b1} ∈ S2 has b1 ∈ R6 (since z is in S2 with someone else, or b1 = z? If b1 = z then |Wx| = 8!)
        -- So let's bound Full.card cleanly in BOTH cases:
        -- Case A: |Wx| ≥ 8! Then 3 * |Wx| ≥ 24, while Full ⊆ S1 ∪ S3 has Full.card ≤ (4 - 1) + 3 = 6 -> 2*6 + 6 + 4 = 22 < 24!!
        --   OH!! EVEN SIMPLER!! If |Wx| ≥ 8: 3 * |Wx| ≥ 24, while ∑ |t ∩ Wx| ≤ 3 * 6 = 18 and 18 + 4 = 22 < 24!! ONE LINE!!
        -- Case B: |Wx| = 7! Then z ∈ pNbr T x, so x's unique triple tx = {u2, x, b1} has b1 ≠ z, so b1 ∈ R6 (and b1 ∉ Wx)!
        --   Now count triples of S1 and S3 that contain {y, z, b1}:
        --   * In S1 (card 4): y is in 1 triple, b1 is in 1 triple (since b1 ∈ R6 has d S b1 = 3, 1 in each of S1, S2, S3!).
        --     Could y and b1 be in the SAME triple of S1 ({u1, y, b1})? Then z is in a DIFFERENT triple of S1!
        --     In ALL cases, at least TWO distinct triples of S1 contain a vertex of {y, z, b1} (since {y, z, b1} has 3 vertices, and each triple of S1 has only 2 vertices in V9!)!!
        --     WHOA!! THAT'S SO CLEAN!! 3 vertices {y, z, b1} in V9 CANNOT fit in 1 triple of S1 (which has only 2 vertices in V9!)!
        --     So AT LEAST 2 triples of S1 miss Full => |Full ∩ S1| ≤ 4 - 2 = 2!!
        --   * In S3 (card 3): b1 ∈ R6 is in 1 triple of S3, which is NOT in Full => |Full ∩ S3| ≤ 3 - 1 = 2!!
        --   * In S2: ALL contain u2 ∉ Wx => |Full ∩ S2| = 0!!
        --   * TOTAL: Full.card ≤ 2 + 2 = 4!!
        --   * THEREFORE ∑ |t ∩ Wx| ≤ 2 * 6 + 4 = 16, and 16 + 4 = 20 < 21 = 3 * 7!!
        by_cases hWx8 : 8 ≤ Wx.card
        · have h18 : ∑ t ∈ TK, (t ∩ Wx).card ≤ 18 := by
            have := card_le_card (inter_subset_left (s₁ := TK) (s₂ := Full)); omega
          rw [hK3, hBad_eq_Wx] at hdc_Bad; omega
        · have hWx7 : Wx.card = 7 := by omega
          -- Obtain x's unique triple tx = {u2, x, b1} and show b1 ∈ R6, b1 ∉ Wx!
          obtain ⟨tx, htxS, hu2_tx, hx_tx⟩ := hu2_in_x
          have htx_card : tx.card = 3 := Packing.size hT tx (mem_of_mem_erase htxS)
          have hu2x : u2 ≠ x := fun h => hx_nb (h ▸ hbeq ▸ by simp)
          obtain ⟨b1, hb1_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hu2x.symm, hx_tx⟩), card_erase_of_mem hu2_tx, htx_card] : ((tx.erase u2).erase x).card = 1)
          have hb1_in : b1 ∈ (tx.erase u2).erase x := hb1_eq ▸ mem_singleton_self b1
          have hb1_nx : b1 ≠ x := (mem_erase.mp hb1_in).1
          have hb1_nu2 : b1 ≠ u2 := (mem_erase.mp (mem_erase.mp hb1_in).2).1
          have hb1_tx : b1 ∈ tx := (mem_erase.mp (mem_erase.mp hb1_in).2).2
          have hb1_nb : b1 ∉ b := fun h => by
            have hsub : ({u2, b1} : Blk) ⊆ tx ∩ b := fun q hq => by
              simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl; exact mem_inter.mpr ⟨hu2_tx, hbeq ▸ by simp⟩; exact mem_inter.mpr ⟨hb1_tx, h⟩
            have h2 := card_pair hb1_nu2.symm; have := card_le_card hsub
            have := Packing.linear hT tx (mem_of_mem_erase htxS) b hb (mem_erase.mp htxS).1; omega
          have hb1_ny : b1 ≠ y := fun h => hno_xy tx (mem_of_mem_erase htxS) ⟨hx_tx, h ▸ hb1_tx⟩
          have hb1_nWx : b1 ∉ Wx := fun h => (mem_filter.mp (mem_sdiff.mp h).1).2.2 tx (mem_of_mem_erase htxS) ⟨hx_tx, hb1_tx⟩
          have hb1_nz : b1 ≠ z := by
            intro h
            have hz_np : z ∉ pNbr T x := fun hz' => (mem_filter.mp hz').2.2 tx (mem_of_mem_erase htxS) ⟨hx_tx, h ▸ hb1_tx⟩
            have hsub : pNbr T x ∩ {x, y, z} ⊆ {y} := fun w hw => by
              obtain ⟨h1, h2⟩ := mem_inter.mp hw; simp only [mem_insert, mem_singleton] at h2 ⊢
              rcases h2 with rfl | rfl | rfl; exact absurd h1 hx_np; rfl; exact absurd h1 hz_np
            have := card_sdiff_add_card_inter (pNbr T x) {x, y, z}
            have := card_le_card hsub; rw [card_singleton] at this; dsimp only [Wx] at hWx7; omega
          -- Now bound Full.card ≤ 4: Full ⊆ (S1 \ {hits of y,z,b1}) ∪ (S3 \ {hit of b1})!
          let S1 := S.filter fun t => u1 ∈ t
          let S3 := S.filter fun t => v3 ∈ t
          have hFull_sub : Full ⊆ (S1.filter fun t => t ⊆ Wx) ∪ (S3.filter fun t => t ⊆ Wx) := fun t ht => by
            obtain ⟨htS, htW⟩ := mem_filter.mp ht
            obtain ⟨u, hu⟩ := hb_meet t (mem_of_mem_erase htS)
            obtain ⟨hub, hut⟩ := mem_inter.mp hu
            rw [hbeq] at hub; simp only [mem_insert, mem_singleton] at hub
            rcases hub with rfl | rfl | rfl
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨htS, hut⟩, htW⟩)
            · exact absurd (htW hut) hu2_nWx
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨htS, hut⟩, htW⟩)
          -- At least 2 triples in S1 miss Full (since {y, z, b1} all lie in S1's cover, and 1 triple covers only 2 of them)!
          have hS1_miss : 2 ≤ (S1.filter fun t => ¬ t ⊆ Wx).card := by
            let B1 := S1.filter fun t => ¬ t ⊆ Wx
            by_contra hlt2
            have hle1 : B1.card ≤ 1 := by change (S1.filter fun t => ¬ t ⊆ Wx).card ≤ 1; omega
            -- Each of y, z, b1 is in SOME triple of S1!
            have hinS1 : ∀ w : Pt, w ∈ ({y, z, b1} : Blk) → ∃ t ∈ B1, w ∈ t := fun w hw => by
              simp only [mem_insert, mem_singleton] at hw
              have hwnW : w ∉ Wx := by
                rcases hw with rfl | rfl | rfl
                · intro h; exact (mem_sdiff.mp h).2 (by simp)
                · intro h; exact (mem_sdiff.mp h).2 (by simp)
                · exact hb1_nWx
              have hex : ∃ t ∈ S1, w ∈ t := by
                rcases hw with hw' | hw' | hw' <;> rw [hw']
                · obtain ⟨t, htS, hu1t, hyt⟩ := hu1_in_x; exact ⟨t, mem_filter.mpr ⟨htS, hu1t⟩, hyt⟩
                · obtain ⟨t, htS, hu1t, hzt⟩ := hz_in_u12.1; exact ⟨t, mem_filter.mpr ⟨htS, hu1t⟩, hzt⟩
                · -- b1 ∈ R6 has d S b1 = 3, and at most 1 in each of S1, S2, S3 -> must be in S1!
                  have hd3 := hother_S3 b1 hb1_nb hb1_nx hb1_ny hb1_nz
                  by_contra hno1; push Not at hno1
                  have hsub23 : S.filter (fun t => b1 ∈ t) ⊆ (S.filter fun t => u2 ∈ t ∧ b1 ∈ t) ∪ (S.filter fun t => v3 ∈ t ∧ b1 ∈ t) := fun t ht => by
                    obtain ⟨htS, hbt⟩ := mem_filter.mp ht
                    obtain ⟨u, hu⟩ := hb_meet t (mem_of_mem_erase htS)
                    obtain ⟨hub, hut⟩ := mem_inter.mp hu
                    rw [hbeq] at hub; simp only [mem_insert, mem_singleton] at hub
                    rcases hub with rfl | rfl | rfl
                    · exact absurd hbt (hno1 t (mem_filter.mpr ⟨htS, hut⟩))
                    · exact mem_union_left _ (mem_filter.mpr ⟨htS, hut, hbt⟩)
                    · exact mem_union_right _ (mem_filter.mpr ⟨htS, hut, hbt⟩)
                  have hle_star : ∀ u ∈ b, (S.filter fun t => u ∈ t ∧ b1 ∈ t).card ≤ 1 := fun u hub =>
                    card_le_one.mpr fun t1 h1 t2 h2 => by
                      by_contra hne
                      have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
                      have hub1 : u ≠ b1 := fun h => hb1_nb (h ▸ hub)
                      have hsub : ({u, b1} : Blk) ⊆ t1 ∩ t2 := fun q hq => by
                        simp only [mem_insert, mem_singleton] at hq
                        rcases hq with rfl | rfl; exact mem_inter.mpr ⟨h1'.2.1, h2'.2.1⟩; exact mem_inter.mpr ⟨h1'.2.2, h2'.2.2⟩
                      have h2c := card_pair hub1; have := card_le_card hsub
                      have := Packing.linear hT t1 (mem_of_mem_erase h1'.1) t2 (mem_of_mem_erase h2'.1) hne; omega
                  have hle2 := (card_le_card hsub23).trans ((card_union_le _ _).trans
                    (Nat.add_le_add (hle_star u2 (hbeq ▸ by simp)) (hle_star v3 (hbeq ▸ by simp))))
                  change (S.filter fun t => b1 ∈ t).card = 3 at hd3; omega
              obtain ⟨t, htS1, hwt⟩ := hex
              exact ⟨t, mem_filter.mpr ⟨htS1, fun hsub => hwnW (hsub hwt)⟩, hwt⟩
            obtain ⟨t1, ht1B, hyt1⟩ := hinS1 y (by simp)
            obtain ⟨t2, ht2B, hzt2⟩ := hinS1 z (by simp)
            obtain ⟨t3, ht3B, hb1t3⟩ := hinS1 b1 (by simp)
            have heq12 : t1 = t2 := card_le_one.mp hle1 t1 ht1B t2 ht2B
            have heq13 : t1 = t3 := card_le_one.mp hle1 t1 ht1B t3 ht3B
            have hu1_t1 : u1 ∈ t1 := (mem_filter.mp (mem_filter.mp ht1B).1).2
            have hsub4 : ({u1, y, z, b1} : Blk) ⊆ t1 := fun q hq => by
              simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl | rfl | rfl
              · exact hu1_t1
              · exact hyt1
              · exact heq12 ▸ hzt2
              · exact heq13 ▸ hb1t3
            have hu1y : u1 ≠ y := fun h => hy_nb (h ▸ hbeq ▸ by simp)
            have hu1z : u1 ≠ z := fun h => hz_nb (h ▸ hbeq ▸ by simp)
            have hu1b1 : u1 ≠ b1 := fun h => hb1_nb (h ▸ hbeq ▸ by simp)
            have h4 : ({u1, y, z, b1} : Blk).card = 4 := by
              rw [card_insert_of_notMem (by simp [hu1y, hu1z, hu1b1]),
                card_insert_of_notMem (by simp [hzy.symm, hb1_ny.symm]),
                card_insert_of_notMem (by simp [hb1_nz.symm]), card_singleton]
            have := card_le_card hsub4
            have := Packing.size hT t1 (mem_of_mem_erase (mem_filter.mp (mem_filter.mp ht1B).1).1); omega
          -- At least 1 triple in S3 contains b1, hence misses Full!
          have hS3_miss : 1 ≤ (S3.filter fun t => ¬ t ⊆ Wx).card := by
            have hd3 := hother_S3 b1 hb1_nb hb1_nx hb1_ny hb1_nz
            have hex3 : ∃ t ∈ S3, b1 ∈ t := by
              by_contra hno3; push Not at hno3
              have hsub12 : S.filter (fun t => b1 ∈ t) ⊆ (S.filter fun t => u1 ∈ t ∧ b1 ∈ t) ∪ (S.filter fun t => u2 ∈ t ∧ b1 ∈ t) := fun t ht => by
                obtain ⟨htS, hbt⟩ := mem_filter.mp ht
                obtain ⟨u, hu⟩ := hb_meet t (mem_of_mem_erase htS)
                obtain ⟨hub, hut⟩ := mem_inter.mp hu
                rw [hbeq] at hub; simp only [mem_insert, mem_singleton] at hub
                rcases hub with rfl | rfl | rfl
                · exact mem_union_left _ (mem_filter.mpr ⟨htS, hut, hbt⟩)
                · exact mem_union_right _ (mem_filter.mpr ⟨htS, hut, hbt⟩)
                · exact absurd hbt (hno3 t (mem_filter.mpr ⟨htS, hut⟩))
              have hle_star : ∀ u ∈ b, (S.filter fun t => u ∈ t ∧ b1 ∈ t).card ≤ 1 := fun u hub =>
                card_le_one.mpr fun t1 h1 t2 h2 => by
                  by_contra hne
                  have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
                  have hub1 : u ≠ b1 := fun h => hb1_nb (h ▸ hub)
                  have hsub : ({u, b1} : Blk) ⊆ t1 ∩ t2 := fun q hq => by
                    simp only [mem_insert, mem_singleton] at hq
                    rcases hq with rfl | rfl; exact mem_inter.mpr ⟨h1'.2.1, h2'.2.1⟩; exact mem_inter.mpr ⟨h1'.2.2, h2'.2.2⟩
                  have h2c := card_pair hub1; have := card_le_card hsub
                  have := Packing.linear hT t1 (mem_of_mem_erase h1'.1) t2 (mem_of_mem_erase h2'.1) hne; omega
              have hle2 := (card_le_card hsub12).trans ((card_union_le _ _).trans
                (Nat.add_le_add (hle_star u1 (hbeq ▸ by simp)) (hle_star u2 (hbeq ▸ by simp))))
              change (S.filter fun t => b1 ∈ t).card = 3 at hd3; omega
            obtain ⟨t, htS3, hbt⟩ := hex3
            exact card_pos.mpr ⟨t, mem_filter.mpr ⟨htS3, fun hsub => hb1_nWx (hsub hbt)⟩⟩
          have hS1_f : (S1.filter fun t => t ⊆ Wx).card ≤ 2 := by
            have := card_filter_add_card_filter_not (s := S1) (p := fun t => t ⊆ Wx)
            have hS1_4 : S1.card = 4 := hdu1S
            omega
          have hS3_f : (S3.filter fun t => t ⊆ Wx).card ≤ 2 := by
            have := card_filter_add_card_filter_not (s := S3) (p := fun t => t ⊆ Wx)
            have hS3_3 : S3.card = 3 := hdSv3
            omega
          have hFull_le4 : Full.card ≤ 4 := (card_le_card hFull_sub).trans ((card_union_le _ _).trans (by omega))
          have hTKF_le4 : (TK ∩ Full).card ≤ 4 := (card_le_card inter_subset_right).trans hFull_le4
          rw [hK3, hBad_eq_Wx, hWx7] at hdc_Bad; omega
    obtain ⟨Kx2, hKx_sub, hKx2_card, fx, hfx_inj, hfx_mem⟩ :=
      hall_defect Fx Ax 2 (by omega) (fun K hK => by have := hHall_x K hK; omega)
    have hKx2_sub : Kx2 ⊆ Kx2 := Subset.rfl
    let N4 := addStar N3 x Kx2 fx
    have hN3_usedV_nx : ∀ i ∈ Fx, x ∉ usedV N3 i := fun i hi hxu => by
      have hi0 : i ≠ c0 := (mem_erase.mp hi).1
      obtain ⟨e, heN3, hxe⟩ := mem_biUnion.mp hxu
      dsimp only [N3, addStar] at heN3
      by_cases hiK : i ∈ Ky3
      · rw [if_pos hiK] at heN3
        rcases mem_insert.mp heN3 with rfl | heN2
        · dsimp only [id] at hxe; simp only [mem_insert, mem_singleton] at hxe
          rcases hxe with h | h; exact hyx h.symm
          exact (mem_sdiff.mp (mem_inter.mp (hfy_mem i hiK)).2).2 (h ▸ (by simp : x ∈ ({x, y, z} : Blk)))
        · have hsub := hN2_usedV_sub i hi0 (mem_biUnion.mpr ⟨e, heN2, hxe⟩)
          by_cases hi1 : i = c1
          · rw [if_pos hi1] at hsub; simp only [mem_insert, mem_singleton] at hsub
            rcases hsub with h | h; exact hzx h.symm; exact hwz1_ne.1 h.symm
          · rw [if_neg hi1] at hsub; exact notMem_empty x hsub
      · rw [if_neg hiK] at heN3
        have hsub := hN2_usedV_sub i hi0 (mem_biUnion.mpr ⟨e, heN3, hxe⟩)
        by_cases hi1 : i = c1
        · rw [if_pos hi1] at hsub; simp only [mem_insert, mem_singleton] at hsub
          rcases hsub with h | h; exact hzx h.symm; exact hwz1_ne.1 h.symm
        · rw [if_neg hi1] at hsub; exact notMem_empty x hsub
    have hN4 : Compat7 T c N4 := compat7_addStar hT hN3 hfx_inj
      (fun i hi => (mem_sdiff.mp (mem_inter.mp (hfx_mem i hi)).2).1)
      (fun i hi => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (hKx_sub hi)))).2)
      (fun i hi => (mem_sdiff.mp (mem_inter.mp (hfx_mem i hi)).1).1)
      (fun i hi => hN3_usedV_nx i (hKx_sub hi))
      (fun i hi => (mem_sdiff.mp (mem_inter.mp (hfx_mem i hi)).1).2)
      (fun i hi => by
        have hfxW := (mem_inter.mp (hfx_mem i hi)).2
        have hfx_ne : fx i ≠ x ∧ fx i ≠ y ∧ fx i ≠ z := by
          have h := (mem_sdiff.mp hfxW).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
        simp only [usedEdges, mem_biUnion, mem_univ, true_and, not_exists]
        intro j hj
        by_cases hj0 : j = c0
        · rw [hj0] at hj
          have hc0_nKy : c0 ∉ Ky3 := fun h => (mem_erase.mp (hKy_sub h)).1 rfl
          dsimp only [N3, addStar, N2, N1, N1a, addEdge, N0] at hj
          rw [if_neg hc0_nKy, if_neg hc1_nc0.symm] at hj
          simp only [↓reduceIte, mem_insert, notMem_empty, or_false] at hj
          rcases hj with heq | heq
          · have : x ∈ ({z, wz0} : Blk) := heq ▸ mem_insert_self x {fx i}
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hzx h.symm; exact hwz0_ne.1 h.symm
          · have : fx i ∈ ({x, y} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self (fx i))
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hfx_ne.1 h; exact hfx_ne.2.1 h
        · have hnotx : x ∉ usedV N3 j := by
            intro hxu
            by_cases hjFx : j ∈ Fx
            · exact hN3_usedV_nx j hjFx hxu
            · obtain ⟨e, heN3, hxe⟩ := mem_biUnion.mp hxu
              dsimp only [N3, addStar] at heN3
              by_cases hjK : j ∈ Ky3
              · rw [if_pos hjK] at heN3
                rcases mem_insert.mp heN3 with rfl | heN2
                · dsimp only [id] at hxe; simp only [mem_insert, mem_singleton] at hxe
                  rcases hxe with h | h; exact hyx h.symm
                  exact (mem_sdiff.mp (mem_inter.mp (hfy_mem j hjK)).2).2 (h ▸ (by simp : x ∈ ({x, y, z} : Blk)))
                · have hsub := hN2_usedV_sub j hj0 (mem_biUnion.mpr ⟨e, heN2, hxe⟩)
                  by_cases hj1 : j = c1
                  · rw [if_pos hj1] at hsub; simp only [mem_insert, mem_singleton] at hsub
                    rcases hsub with h | h; exact hzx h.symm; exact hwz1_ne.1 h.symm
                  · rw [if_neg hj1] at hsub; exact notMem_empty x hsub
              · rw [if_neg hjK] at heN3
                have hsub := hN2_usedV_sub j hj0 (mem_biUnion.mpr ⟨e, heN3, hxe⟩)
                by_cases hj1 : j = c1
                · rw [if_pos hj1] at hsub; simp only [mem_insert, mem_singleton] at hsub
                  rcases hsub with h | h; exact hzx h.symm; exact hwz1_ne.1 h.symm
                · rw [if_neg hj1] at hsub; exact notMem_empty x hsub
          exact hnotx (mem_biUnion.mpr ⟨{x, fx i}, hj, mem_insert_self x _⟩))
    -- Step 5: Color cb (uncV c cb = V9 = univ \ b)! Add {z, wz2}, {y, wy2}, {x, wx2} into R6!
    let R6 : Blk := (univ \ b) \ {x, y, z}
    have hcb_empty : N4 cb = ∅ := by
      have hcb_nKx : cb ∉ Kx2 := fun h => (mem_erase.mp (mem_of_mem_erase (hKx_sub (hKx2_sub h)))).1 rfl
      have hcb_nKy : cb ∉ Ky3 := fun h => (mem_erase.mp (mem_of_mem_erase (hKy_sub (hKy3_sub h)))).1 rfl
      have hcb_nc1 : cb ≠ c1 := fun h => (mem_erase.mp (h ▸ hc1_Sz)).1 rfl
      have hcb_nc0 : cb ≠ c0 := fun h => (mem_erase.mp (h ▸ hc0_Sz)).1 rfl
      simp [N4, N3, addStar, N2, N1, N1a, addEdge, N0, hcb_nKx, hcb_nKy, hcb_nc1, hcb_nc0]
    have hWzR6 : 4 ≤ (Wz ∩ R6).card := by
      have hsub : Wz \ (Wz ∩ R6) ⊆ {v3} := fun w hw => by
        obtain ⟨hwW, hwn⟩ := mem_sdiff.mp hw
        have h1 := hWz_sub hwW; simp only [mem_union, mem_singleton] at h1
        rcases h1 with hV9 | hwv3
        · exfalso; exact hwn (mem_inter.mpr ⟨hwW, mem_sdiff.mpr ⟨hV9, (mem_sdiff.mp hwW).2⟩⟩)
        · exact hwv3 ▸ mem_singleton_self v3
      have := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := Wz) (s₂ := R6))
      have := card_le_card hsub; rw [card_singleton] at this; omega
    have hWyR6 : 5 ≤ (Wy ∩ R6).card := by
      have hsub : Wy \ (Wy ∩ R6) ⊆ {u2, v3} := fun w hw => by
        obtain ⟨hwW, hwn⟩ := mem_sdiff.mp hw
        by_cases hwb : w ∈ b
        · rw [hbeq] at hwb; simp only [mem_insert, mem_singleton] at hwb
          rcases hwb with hw1 | hw2 | hw3
          · exfalso; obtain ⟨t, htS, hu1t, hyt⟩ := hu1_in_x
            exact (mem_filter.mp (mem_sdiff.mp (hw1 ▸ hwW)).1).2.2 t (mem_of_mem_erase htS) ⟨hyt, hu1t⟩
          · rw [hw2]; exact mem_insert_self u2 {v3}
          · rw [hw3]; exact mem_insert_of_mem (mem_singleton_self v3)
        · exfalso; exact hwn (mem_inter.mpr ⟨hwW, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwb⟩, (mem_sdiff.mp hwW).2⟩⟩)
      have := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := Wy) (s₂ := R6))
      have := (card_le_card hsub).trans (card_insert_le u2 {v3}); rw [card_singleton] at this; omega
    have hWxR6 : 5 ≤ (Wx ∩ R6).card := by
      have hsub : Wx \ (Wx ∩ R6) ⊆ {u1, v3} := fun w hw => by
        obtain ⟨hwW, hwn⟩ := mem_sdiff.mp hw
        by_cases hwb : w ∈ b
        · rw [hbeq] at hwb; simp only [mem_insert, mem_singleton] at hwb
          rcases hwb with hw1 | hw2 | hw3
          · rw [hw1]; exact mem_insert_self u1 {v3}
          · exact absurd (hw2 ▸ hwW) hu2_nWx
          · rw [hw3]; exact mem_insert_of_mem (mem_singleton_self v3)
        · exfalso; exact hwn (mem_inter.mpr ⟨hwW, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwb⟩, (mem_sdiff.mp hwW).2⟩⟩)
      have := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := Wx) (s₂ := R6))
      have := (card_le_card hsub).trans (card_insert_le u1 {v3}); rw [card_singleton] at this; omega
    -- Pick wz2, wy2, wx2 in R6 avoiding all previously used partners!
    obtain ⟨wz2, hwz2_in, hwz2_nF⟩ := pick_from_sdiff (S := Wz ∩ R6) (F := {wz0, wz1})
      (by have := card_insert_le wz0 {wz1}; rw [card_singleton] at this; omega)
    have hwz2_Wz : wz2 ∈ Wz := (mem_inter.mp hwz2_in).1
    have hwz2_R6 : wz2 ∈ R6 := (mem_inter.mp hwz2_in).2
    have hwz2_nw0 : wz2 ≠ wz0 := fun h => hwz2_nF (by simp [h])
    have hwz2_nw1 : wz2 ≠ wz1 := fun h => hwz2_nF (by simp [h])
    have hwz2_ne : wz2 ≠ x ∧ wz2 ≠ y ∧ wz2 ≠ z := by
      have h := (mem_sdiff.mp hwz2_Wz).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
    obtain ⟨wy2, hwy2_in, hwy2_nF⟩ := pick_from_sdiff (S := Wy ∩ R6) (F := insert wz2 (Ky3.image fy))
      (by have := card_insert_le wz2 (Ky3.image fy); have := card_image_le (f := fy) (s := Ky3); omega)
    have hwy2_Wy : wy2 ∈ Wy := (mem_inter.mp hwy2_in).1
    have hwy2_R6 : wy2 ∈ R6 := (mem_inter.mp hwy2_in).2
    have hwy2_nwz2 : wy2 ≠ wz2 := fun h => hwy2_nF (by simp [h])
    have hwy2_nfy : ∀ i ∈ Ky3, wy2 ≠ fy i := fun i hi h => hwy2_nF (mem_insert_of_mem (mem_image.mpr ⟨i, hi, h.symm⟩))
    have hwy2_ne : wy2 ≠ x ∧ wy2 ≠ y ∧ wy2 ≠ z := by
      have h := (mem_sdiff.mp hwy2_Wy).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
    obtain ⟨wx2, hwx2_in, hwx2_nF⟩ := pick_from_sdiff (S := Wx ∩ R6) (F := insert wz2 (insert wy2 (Kx2.image fx)))
      (by have := card_insert_le wz2 (insert wy2 (Kx2.image fx)); have := card_insert_le wy2 (Kx2.image fx); have := card_image_le (f := fx) (s := Kx2); omega)
    have hwx2_Wx : wx2 ∈ Wx := (mem_inter.mp hwx2_in).1
    have hwx2_R6 : wx2 ∈ R6 := (mem_inter.mp hwx2_in).2
    have hwx2_nwz2 : wx2 ≠ wz2 := fun h => hwx2_nF (by simp [h])
    have hwx2_nwy2 : wx2 ≠ wy2 := fun h => hwx2_nF (by simp [h])
    have hwx2_nfx : ∀ i ∈ Kx2, wx2 ≠ fx i := fun i hi h => hwx2_nF (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i, hi, h.symm⟩)))
    have hwx2_ne : wx2 ≠ x ∧ wx2 ≠ y ∧ wx2 ≠ z := by
      have h := (mem_sdiff.mp hwx2_Wx).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
    -- Helper: prove {z, wz2}, {y, wy2}, {x, wx2} are not in usedEdges N4!
    have hN4_edge_ne : ∀ (u w : Pt), u ∈ ({x, y, z} : Blk) → w ∉ ({x, y, z} : Blk) →
        (u = z → w ≠ wz0 ∧ w ≠ wz1) →
        (u = y → ∀ i ∈ Ky3, w ≠ fy i) →
        (u = x → ∀ i ∈ Kx2, w ≠ fx i) →
        ({u, w} : Blk) ∉ usedEdges N4 := fun u w hu hw hfz hfy hfx hmem => by
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hmem
      have hne_pair : ∀ (a b : Pt), a ∈ ({x, y, z} : Blk) → b ∉ ({x, y, z} : Blk) →
          ({u, w} : Blk) = {a, b} → u = a ∧ w = b := fun a b ha hb heq => by
        have h1 : u ∈ ({a, b} : Blk) := heq ▸ mem_insert_self u {w}
        have h2 : w ∈ ({a, b} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
        simp only [mem_insert, mem_singleton] at h1 h2
        exact ⟨h1.resolve_right fun h => hb (h ▸ hu), h2.resolve_left fun h => hw (h ▸ ha)⟩
      have hne_xy : ({u, w} : Blk) ≠ {x, y} := fun heq => by
        have : w ∈ ({x, y} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> exact hw (by simp)
      dsimp only [N4, addStar] at hj
      by_cases hjx : j ∈ Kx2
      · rw [if_pos hjx] at hj
        rcases mem_insert.mp hj with heq | hj3
        · obtain ⟨rfl, rfl⟩ := hne_pair x (fx j) (by simp) (mem_sdiff.mp (mem_inter.mp (hfx_mem j (hKx2_sub hjx))).2).2 heq
          exact hfx rfl j hjx rfl
        · dsimp only [N3, addStar] at hj3
          by_cases hjy : j ∈ Ky3
          · rw [if_pos hjy] at hj3
            rcases mem_insert.mp hj3 with heq | hj2
            · obtain ⟨rfl, rfl⟩ := hne_pair y (fy j) (by simp) (mem_sdiff.mp (mem_inter.mp (hfy_mem j (hKy3_sub hjy))).2).2 heq
              exact hfy rfl j hjy rfl
            · by_cases hj1 : j = c1
              · rw [hj1] at hj2; dsimp only [N2, addEdge] at hj2; rw [if_pos rfl, hN1_empty_of_ne c1 hc1_nc0] at hj2
                simp only [mem_insert, notMem_empty, or_false] at hj2
                obtain ⟨rfl, rfl⟩ := hne_pair z wz1 (by simp) (mem_sdiff.mp hwz1_Wz).2 hj2
                exact (hfz rfl).2 rfl
              · have hj0 : j ≠ c0 := (mem_erase.mp (hKx_sub (hKx2_sub hjx))).1
                dsimp only [N2, addEdge] at hj2; rw [if_neg hj1, hN1_empty_of_ne j hj0] at hj2; exact notMem_empty _ hj2
          · rw [if_neg hjy] at hj3
            by_cases hj1 : j = c1
            · rw [hj1] at hj3; dsimp only [N2, addEdge] at hj3; rw [if_pos rfl, hN1_empty_of_ne c1 hc1_nc0] at hj3
              simp only [mem_insert, notMem_empty, or_false] at hj3
              obtain ⟨rfl, rfl⟩ := hne_pair z wz1 (by simp) (mem_sdiff.mp hwz1_Wz).2 hj3
              exact (hfz rfl).2 rfl
            · have hj0 : j ≠ c0 := (mem_erase.mp (hKx_sub (hKx2_sub hjx))).1
              dsimp only [N2, addEdge] at hj3; rw [if_neg hj1, hN1_empty_of_ne j hj0] at hj3; exact notMem_empty _ hj3
      · rw [if_neg hjx] at hj
        dsimp only [N3, addStar] at hj
        by_cases hjy : j ∈ Ky3
        · rw [if_pos hjy] at hj
          rcases mem_insert.mp hj with heq | hj2
          · obtain ⟨rfl, rfl⟩ := hne_pair y (fy j) (by simp) (mem_sdiff.mp (mem_inter.mp (hfy_mem j (hKy3_sub hjy))).2).2 heq
            exact hfy rfl j hjy rfl
          · by_cases hj1 : j = c1
            · rw [hj1] at hj2; dsimp only [N2, addEdge] at hj2; rw [if_pos rfl, hN1_empty_of_ne c1 hc1_nc0] at hj2
              simp only [mem_insert, notMem_empty, or_false] at hj2
              obtain ⟨rfl, rfl⟩ := hne_pair z wz1 (by simp) (mem_sdiff.mp hwz1_Wz).2 hj2
              exact (hfz rfl).2 rfl
            · have hj0 : j ≠ c0 := (mem_erase.mp (hKy_sub (hKy3_sub hjy))).1
              dsimp only [N2, addEdge] at hj2; rw [if_neg hj1, hN1_empty_of_ne j hj0] at hj2; exact notMem_empty _ hj2
        · rw [if_neg hjy] at hj
          by_cases hj1 : j = c1
          · rw [hj1] at hj; dsimp only [N2, addEdge] at hj; rw [if_pos rfl, hN1_empty_of_ne c1 hc1_nc0] at hj
            simp only [mem_insert, notMem_empty, or_false] at hj
            obtain ⟨rfl, rfl⟩ := hne_pair z wz1 (by simp) (mem_sdiff.mp hwz1_Wz).2 hj
            exact (hfz rfl).2 rfl
          · by_cases hj0 : j = c0
            · rw [hj0] at hj; dsimp only [N2, N1, N1a, addEdge, N0] at hj
              rw [if_neg hc1_nc0.symm] at hj; simp only [↓reduceIte, mem_insert, notMem_empty, or_false] at hj
              rcases hj with heq | heq
              · obtain ⟨rfl, rfl⟩ := hne_pair z wz0 (by simp) (mem_sdiff.mp hwz0_Wz).2 heq
                exact (hfz rfl).1 rfl
              · exact hne_xy heq
            · dsimp only [N2, addEdge] at hj; rw [if_neg hj1, hN1_empty_of_ne j hj0] at hj; exact notMem_empty _ hj
    let N5 := addEdge N4 cb z wz2
    have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hwz2_ne.2.2.symm (mem_sdiff.mp hwz2_Wz).1
      (by rw [hunc_cb]; exact mem_sdiff.mpr ⟨mem_univ z, hz_nb⟩)
      (by rw [hunc_cb]; exact (mem_sdiff.mp hwz2_R6).1)
      (by simp [usedV, hcb_empty]) (by simp [usedV, hcb_empty])
      (hN4_edge_ne z wz2 (by simp) (mem_sdiff.mp hwz2_Wz).2 (fun _ => ⟨hwz2_nw0, hwz2_nw1⟩) (fun h => absurd h hzy) (fun h => absurd h hzx))
    let N6 := addEdge N5 cb y wy2
    have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hwy2_ne.2.1.symm (mem_sdiff.mp hwy2_Wy).1
      (by rw [hunc_cb]; exact mem_sdiff.mpr ⟨mem_univ y, hy_nb⟩)
      (by rw [hunc_cb]; exact (mem_sdiff.mp hwy2_R6).1)
      (by simp [N5, addEdge, usedV, hcb_empty, hzy.symm, hwz2_ne.2.1.symm])
      (by simp [N5, addEdge, usedV, hcb_empty, hwy2_ne.2.2, hwy2_nwz2])
      (by
        rw [usedEdges_addEdge]; simp only [mem_insert, not_or]
        refine ⟨fun heq => ?_, hN4_edge_ne y wy2 (by simp) (mem_sdiff.mp hwy2_Wy).2
          (fun h => absurd h.symm hzy) (fun _ => hwy2_nfy) (fun h => absurd h hyx)⟩
        have : y ∈ ({z, wz2} : Blk) := heq ▸ mem_insert_self y {wy2}
        simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hzy h.symm; exact hwz2_ne.2.1 h.symm)
    let N7 := addEdge N6 cb x wx2
    have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6 hwx2_ne.1.symm (mem_sdiff.mp hwx2_Wx).1
      (by rw [hunc_cb]; exact mem_sdiff.mpr ⟨mem_univ x, hx_nb⟩)
      (by rw [hunc_cb]; exact (mem_sdiff.mp hwx2_R6).1)
      (by simp [N6, N5, addEdge, usedV, hcb_empty, hyx.symm, hwy2_ne.1.symm, hzx.symm, hwz2_ne.1.symm])
      (by simp [N6, N5, addEdge, usedV, hcb_empty, hwx2_ne.2.1, hwx2_nwy2, hwx2_ne.2.2, hwx2_nwz2])
      (by
        rw [usedEdges_addEdge, usedEdges_addEdge]; simp only [mem_insert, not_or]
        refine ⟨fun heq => ?_, fun heq => ?_, hN4_edge_ne x wx2 (by simp) (mem_sdiff.mp hwx2_Wx).2
          (fun h => absurd h.symm hzx) (fun h => absurd h.symm hyx) (fun _ => hwx2_nfx)⟩
        · have : x ∈ ({y, wy2} : Blk) := heq ▸ mem_insert_self x {wx2}
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hyx h.symm; exact hwy2_ne.1 h.symm
        · have : x ∈ ({z, wz2} : Blk) := heq ▸ mem_insert_self x {wx2}
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hzx h.symm; exact hwz2_ne.1 h.symm)
    -- Step 6: Compute degrees of x (≥ 4), y (≥ 5), z (≥ 3) in N7 and finish via recovery_of_hard_star!
    have hdeg_ge : ∀ (u : Pt) (Cs : Finset Col7), (∀ i ∈ Cs, ∃ e ∈ N7 i, u ∈ e) → Cs.card ≤ degN N7 u := fun u Cs hCs => by
      have hcard : (Cs.biUnion fun i => (N7 i).filter fun e => u ∈ e).card ≤ degN N7 u :=
        card_le_card fun e he => by
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, (mem_filter.mp hi).1⟩, (mem_filter.mp hi).2⟩
      rw [card_biUnion (fun i _ j _ hij => disjoint_filter_filter (hN7.disj i j hij))] at hcard
      have hsum : Cs.card ≤ ∑ i ∈ Cs, ((N7 i).filter fun e => u ∈ e).card := by
        calc Cs.card = ∑ _i ∈ Cs, 1 := by simp
          _ ≤ _ := sum_le_sum fun i hi => by obtain ⟨e, he, hue⟩ := hCs i hi; exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hue⟩⟩
      omega
    have hdz_N7 : 3 ≤ degN N7 z := by
      have hcb_nc0 : cb ≠ c0 := fun h => (mem_erase.mp (h ▸ hc0_Sz)).1 rfl
      have hcb_nc1 : cb ≠ c1 := fun h => (mem_erase.mp (h ▸ hc1_Sz)).1 rfl
      have h := hdeg_ge z {c0, c1, cb} fun i hi => by
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with hi0 | hi1 | hib
        · rw [hi0]; refine ⟨{z, wz0}, ?_, by simp⟩
          dsimp only [N7, N6, N5, addEdge, N4, N3, addStar, N2, N1, N1a, N0]
          rw [if_neg hcb_nc0.symm, if_neg hcb_nc0.symm, if_neg hcb_nc0.symm]
          have h1 : c0 ∉ Kx2 := fun h => (mem_erase.mp (hKx_sub h)).1 rfl
          have h2 : c0 ∉ Ky3 := fun h => (mem_erase.mp (hKy_sub h)).1 rfl
          rw [if_neg h1, if_neg h2, if_neg hc1_nc0.symm]; simp
        · rw [hi1]; refine ⟨{z, wz1}, ?_, by simp⟩
          dsimp only [N7, N6, N5, addEdge, N4, N3, addStar, N2]
          rw [if_neg hcb_nc1.symm, if_neg hcb_nc1.symm, if_neg hcb_nc1.symm]
          by_cases h1 : c1 ∈ Kx2 <;> by_cases h2 : c1 ∈ Ky3 <;> simp [h1, h2]
        · rw [hib]; refine ⟨{z, wz2}, ?_, by simp⟩
          dsimp only [N7, N6, N5, addEdge]; simp
      have hc3 : ({c0, c1, cb} : Finset Col7).card = 3 := by
        rw [card_insert_of_notMem (by simp [hc1_nc0.symm, hcb_nc0.symm]), card_insert_of_notMem (by simp [hcb_nc1.symm]), card_singleton]
      omega
    have hdy_N7 : 5 ≤ degN N7 y := by
      have hc0_nKy : c0 ∉ Ky3 := fun h => (mem_erase.mp (hKy_sub (hKy3_sub h))).1 rfl
      have hcb_nKy : cb ∉ Ky3 := fun h => (mem_erase.mp (mem_of_mem_erase (hKy_sub (hKy3_sub h)))).1 rfl
      have hcb_nc0 : cb ≠ c0 := fun h => (mem_erase.mp (h ▸ hc0_Sy)).1 rfl
      have h := hdeg_ge y (insert c0 (insert cb Ky3)) fun i hi => by
        simp only [mem_insert] at hi
        rcases hi with hi0 | hib | hiK
        · rw [hi0]; refine ⟨{x, y}, ?_, by simp⟩
          dsimp only [N7, N6, N5, addEdge, N4, N3, addStar, N2, N1, N1a, N0]
          rw [if_neg hcb_nc0.symm, if_neg hcb_nc0.symm, if_neg hcb_nc0.symm]
          have h1 : c0 ∉ Kx2 := fun h => (mem_erase.mp (hKx_sub h)).1 rfl
          rw [if_neg h1, if_neg hc0_nKy, if_neg hc1_nc0.symm]; simp
        · rw [hib]; refine ⟨{y, wy2}, ?_, by simp⟩
          dsimp only [N7, N6, addEdge]; simp
        · refine ⟨{y, fy i}, ?_, by simp⟩
          have hi_ncb : i ≠ cb := fun h => hcb_nKy (h ▸ hiK)
          dsimp only [N7, N6, N5, addEdge, N4, N3, addStar]
          rw [if_neg hi_ncb, if_neg hi_ncb, if_neg hi_ncb]
          split_ifs <;> simp [hiK]
      have hc5 : (insert c0 (insert cb Ky3)).card = 5 := by
        rw [card_insert_of_notMem (by simp [hcb_nc0.symm, hc0_nKy]), card_insert_of_notMem hcb_nKy, hKy3_card]
      omega
    have hdx_N7 : 4 ≤ degN N7 x := by
      have hc0_nKx : c0 ∉ Kx2 := fun h => (mem_erase.mp (hKx_sub (hKx2_sub h))).1 rfl
      have hcb_nKx : cb ∉ Kx2 := fun h => (mem_erase.mp (mem_of_mem_erase (hKx_sub (hKx2_sub h)))).1 rfl
      have hcb_nc0 : cb ≠ c0 := fun h => (mem_erase.mp (h ▸ hc0_Sx)).1 rfl
      have h := hdeg_ge x (insert c0 (insert cb Kx2)) fun i hi => by
        simp only [mem_insert] at hi
        rcases hi with hi0 | hib | hiK
        · rw [hi0]; refine ⟨{x, y}, ?_, by simp⟩
          dsimp only [N7, N6, N5, addEdge, N4, N3, addStar, N2, N1, N1a, N0]
          rw [if_neg hcb_nc0.symm, if_neg hcb_nc0.symm, if_neg hcb_nc0.symm]
          have h2 : c0 ∉ Ky3 := fun h => (mem_erase.mp (hKy_sub h)).1 rfl
          rw [if_neg hc0_nKx, if_neg h2, if_neg hc1_nc0.symm]; simp
        · rw [hib]; refine ⟨{x, wx2}, ?_, by simp⟩
          dsimp only [N7, addEdge]; simp
        · refine ⟨{x, fx i}, ?_, by simp⟩
          have hi_ncb : i ≠ cb := fun h => hcb_nKx (h ▸ hiK)
          dsimp only [N7, N6, N5, addEdge, N4, addStar]
          rw [if_neg hi_ncb, if_neg hi_ncb, if_neg hi_ncb, if_pos hiK]; simp
      have hc4 : (insert c0 (insert cb Kx2)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hcb_nc0.symm, hc0_nKx]), card_insert_of_notMem hcb_nKx, hKx2_card]
      omega
    exact univ12_finish_star hT hx hy hdz hother_ge3 hc hN7 hdz_N7 hdy_N7 hdx_N7
  rcases hxy_star with ⟨h1x, h2y⟩ | ⟨h2x, h1y⟩
  · exact hmain v1 v2 h12 h13 h23 hb_eq hdSv1 hdSv2 h1x h2y
  · exact hmain v2 v1 h12.symm h23 h13 (by rw [hb_eq]; ext w; simp [or_comm, or_left_comm]) hdSv2 hdSv1 h2x h1y

end E19Leaf8H4Univ12


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro T hT x y hyx hx hy h12 ⟨b, hb, hb_meet⟩
  have hcol := E19M14Color.seven_coloring_or_ag23 (by omega : T.card ≤ 14) (Packing.size hT) (Packing.linear hT)
  rcases hcol with ⟨H, hHT, hH12, hW9⟩ | ⟨c, hc, hpair_raw⟩
  · exfalso
    have hHeq : H = T := eq_of_subset_of_card_le hHT (by omega)
    rw [hHeq] at hW9
    have hcov : (univ : Finset (Fin 12)) ⊆ T.biUnion id := fun v _ => by
      have hpos : 0 < (T.filter fun t => v ∈ t).card := Packing.full hT v
      obtain ⟨t, ht⟩ := card_pos.mp hpos
      exact mem_biUnion.mpr ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
    have h12le := card_le_card hcov
    rw [card_univ, Fintype.card_fin] at h12le
    omega
  · have hpair : ∀ i : E19K7Core.Col7, (E19K7Core.colClass c i).card ≤ 2 := fun i => by
      have h := hpair_raw i
      have heq : (E19K7Core.colClass c i).card = (T.attach.filter fun A => c A = i).card := by
        unfold E19K7Core.colClass
        refine card_bij (fun t ht => ⟨t, (E19K7Core.mem_colClass.mp ht).1⟩) ?_ ?_ ?_
        · intro t ht; exact mem_filter.mpr ⟨mem_attach T _, (E19K7Core.mem_colClass.mp ht).2⟩
        · intro t1 _ t2 _ h; exact congrArg Subtype.val h
        · intro A hA; exact ⟨A.1, E19K7Core.mem_colClass.mpr ⟨A.2, (mem_filter.mp hA).2⟩, Subtype.ext rfl⟩
      omega
    exact E19Leaf8H4Univ12.solve_univ12_of_paired7 hT hyx hx hy h12 hb hb_meet hc hpair
