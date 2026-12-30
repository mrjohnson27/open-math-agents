import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1

/-! Proof of sub-leaf of H4.R1.H3.R1.H4.R1.H2.R1.H3.R1. -/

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


namespace E19M15Balanced

open E19NineStar E19K7Core

lemma mem_pNbr_x {T : Spc} {x : Pt} (hx : d T x = 1) {tx : Blk} (htxT : tx ∈ T) (hxtx : x ∈ tx)
    {v : Pt} (hv : v ∉ tx) : v ∈ pNbr T x := by
  have htx_uniq : ∀ t ∈ T, x ∈ t → t = tx := fun t ht hxt =>
    card_le_one.mp (le_of_eq hx) t (mem_filter.mpr ⟨ht, hxt⟩) tx (mem_filter.mpr ⟨htxT, hxtx⟩)
  refine mem_filter.mpr ⟨mem_univ _, fun h => hv (h ▸ hxtx), fun t ht ⟨hxt, hvt⟩ => ?_⟩
  exact hv (htx_uniq t ht hxt ▸ hvt)

lemma pNbr_symm {T : Spc} {u v : Pt} (h : v ∈ pNbr T u) : u ∈ pNbr T v := by
  obtain ⟨_, hvu, hmiss⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _, hvu.symm, fun t ht ⟨hvt, hut⟩ => hmiss t ht ⟨hut, hvt⟩⟩

lemma usedEdges_empty : usedEdges (fun _ => ∅) = ∅ := by
  ext e; simp [usedEdges]

lemma usedV_empty (j : Col7) : usedV (fun _ => ∅) j = ∅ := by
  ext w; simp [usedV]

lemma usedV_addEdge (N : Col7 → Spc) (i : Col7) (u v : Pt) (j : Col7) :
    usedV (addEdge N i u v) j = if j = i then insert u (insert v (usedV N j)) else usedV N j := by
  dsimp only [usedV, addEdge]
  split_ifs with hji
  · subst hji; ext w; simp only [mem_biUnion, id_eq, mem_insert]
    constructor
    · rintro ⟨a, rfl | ha, hwa⟩
      · rcases mem_insert.mp hwa with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (mem_singleton.mp h))
      · exact Or.inr (Or.inr ⟨a, ha, hwa⟩)
    · rintro (hw | hw | ⟨a, ha, hwa⟩)
      · exact ⟨{u, v}, Or.inl rfl, by simp [hw]⟩
      · exact ⟨{u, v}, Or.inl rfl, by simp [hw]⟩
      · exact ⟨a, Or.inr ha, hwa⟩
  · rfl

lemma usedV_addStar (N : Col7 → Spc) (u : Pt) (K : Finset Col7) (f : Col7 → Pt) (j : Col7) :
    usedV (addStar N u K f) j = if j ∈ K then insert u (insert (f j) (usedV N j)) else usedV N j := by
  dsimp only [usedV, addStar]
  split_ifs with hj
  · ext w; simp only [mem_biUnion, id_eq, mem_insert]
    constructor
    · rintro ⟨a, rfl | ha, hwa⟩
      · rcases mem_insert.mp hwa with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (mem_singleton.mp h))
      · exact Or.inr (Or.inr ⟨a, ha, hwa⟩)
    · rintro (hw | hw | ⟨a, ha, hwa⟩)
      · exact ⟨{u, f j}, Or.inl rfl, by simp [hw]⟩
      · exact ⟨{u, f j}, Or.inl rfl, by simp [hw]⟩
      · exact ⟨a, Or.inr ha, hwa⟩
  · rfl

lemma not_mem_usedEdges_of_not_usedV {N : Col7 → Spc} {u v : Pt}
    (h : ∀ j : Col7, ({u, v} : Blk) ∉ N j) : ({u, v} : Blk) ∉ usedEdges N := by
  intro hm
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hm
  exact h j hj

end E19M15Balanced


namespace E19M14Core

open E19NineStar E19K7Core E19M15Balanced

/-- A color class of size `≤ 2` covering a 5-element set `X` has a triple `A ⊆ X`
and a disjoint triple `B` with `B ∩ X = X \ A` (size 2). -/
lemma cover5_split {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (_hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {X : Blk} (hX : X.card = 5) {i : Col7} (hcov : X ⊆ covV c i) :
    ∃ A B : Blk, A ∈ colClass c i ∧ B ∈ colClass c i ∧ A ≠ B ∧
      A ⊆ X ∧ X \ A ⊆ B := by
  have hsub : X ⊆ (colClass c i).biUnion fun t => t ∩ X := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (hcov hv)
    exact mem_biUnion.mpr ⟨t, ht, mem_inter.mpr ⟨hvt, hv⟩⟩
  have hcard_le : 5 ≤ ∑ t ∈ colClass c i, (t ∩ X).card := by
    rw [← hX]
    exact (card_le_card hsub).trans card_biUnion_le
  have hle3 : ∀ t ∈ colClass c i, (t ∩ X).card ≤ 3 := fun t ht =>
    (card_le_card inter_subset_left).trans (Packing.size hT t (mem_colClass.mp ht).1).le
  have h2 : (colClass c i).card = 2 := by
    have hle := hpair i
    have hge : 2 ≤ (colClass c i).card := by
      by_contra hlt; push Not at hlt
      have hs : ∑ t ∈ colClass c i, (t ∩ X).card ≤ 3 * (colClass c i).card := by
        calc ∑ t ∈ colClass c i, (t ∩ X).card ≤ ∑ _t ∈ colClass c i, 3 := sum_le_sum hle3
          _ = 3 * (colClass c i).card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    omega
  obtain ⟨t1, t2, hne, hEq⟩ := card_eq_two.mp h2
  have ht1 : t1 ∈ colClass c i := by rw [hEq]; simp
  have ht2 : t2 ∈ colClass c i := by rw [hEq]; simp
  rw [hEq, sum_pair hne] at hcard_le
  have h1le := hle3 t1 ht1
  have h2le := hle3 t2 ht2
  have hcover_pair : ∀ v ∈ X, v ∈ t1 ∨ v ∈ t2 := fun v hv => by
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (hcov hv)
    rw [hEq] at ht
    rcases mem_insert.mp ht with rfl | ht'
    · exact Or.inl hvt
    · exact Or.inr ((mem_singleton.mp ht') ▸ hvt)
  by_cases h1 : (t1 ∩ X).card = 3
  · refine ⟨t1, t2, ht1, ht2, hne, ?_, ?_⟩
    · have hcard_t1 : t1.card = 3 := Packing.size hT t1 (mem_colClass.mp ht1).1
      have heq : t1 ∩ X = t1 := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact heq ▸ inter_subset_right
    · intro v hv
      obtain ⟨hvX, hv1⟩ := mem_sdiff.mp hv
      exact (hcover_pair v hvX).resolve_left hv1
  · have h2eq : (t2 ∩ X).card = 3 := by omega
    refine ⟨t2, t1, ht2, ht1, hne.symm, ?_, ?_⟩
    · have hcard_t2 : t2.card = 3 := Packing.size hT t2 (mem_colClass.mp ht2).1
      have heq : t2 ∩ X = t2 := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact heq ▸ inter_subset_right
    · intro v hv
      obtain ⟨hvX, hv2⟩ := mem_sdiff.mp hv
      exact (hcover_pair v hvX).resolve_right hv2

/-- At most one color class of size `≤ 2` can cover a 5-element set `X`. -/
lemma at_most_one_cover_5 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {X : Blk} (hX : X.card = 5) {i1 i2 : Col7} (hne : i1 ≠ i2)
    (h1 : X ⊆ covV c i1) (h2 : X ⊆ covV c i2) : False := by
  obtain ⟨A1, B1, hA1, hB1, _, hA1X, hB1sub⟩ := cover5_split hT hc hpair hX h1
  obtain ⟨A2, _, hA2, _, _, hA2X, _⟩ := cover5_split hT hc hpair hX h2
  have hA1T := (mem_colClass.mp hA1).1
  have hB1T := (mem_colClass.mp hB1).1
  have hA2T := (mem_colClass.mp hA2).1
  have hA12_ne : A1 ≠ A2 := fun h => hne ((mem_colClass.mp hA1).2.symm.trans (by subst h; exact (mem_colClass.mp hA2).2))
  have hB1A2_ne : B1 ≠ A2 := fun h => hne ((mem_colClass.mp hB1).2.symm.trans (by subst h; exact (mem_colClass.mp hA2).2))
  have hA1_3 := Packing.size hT A1 hA1T
  have hA2_3 := Packing.size hT A2 hA2T
  have hint_le1 := Packing.linear hT A1 hA1T A2 hA2T hA12_ne
  have hunion_le5 : (A1 ∪ A2).card ≤ 5 := hX ▸ card_le_card (union_subset hA1X hA2X)
  have hcard_u := card_union_add_card_inter A1 A2
  have hunion_eq : A1 ∪ A2 = X := eq_of_subset_of_card_le (union_subset hA1X hA2X) (by omega)
  have hXA1_sub_A2 : X \ A1 ⊆ A2 := fun v hv => by
    obtain ⟨hvX, hv1⟩ := mem_sdiff.mp hv
    rw [← hunion_eq] at hvX
    exact (mem_union.mp hvX).resolve_left hv1
  have hXA1_sub_inter : X \ A1 ⊆ B1 ∩ A2 := fun v hv => mem_inter.mpr ⟨hB1sub hv, hXA1_sub_A2 hv⟩
  have hcard2 : 2 ≤ (B1 ∩ A2).card := by
    have h := card_le_card hXA1_sub_inter
    rw [card_sdiff_of_subset hA1X, hX, hA1_3] at h
    exact h
  have hlin2 := Packing.linear hT B1 hB1T A2 hA2T hB1A2_ne
  omega

/-- If one color covers a 6-element set `X`, every other color intersects `X` in `≤ 4` vertices. -/
lemma no_eq6_and_ge5 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {X : Blk} (_hX : X.card = 6) {i1 i2 : Col7} (hne : i1 ≠ i2)
    (h1 : X ⊆ covV c i1) : (X ∩ covV c i2).card ≤ 4 := by
  by_contra hgt; push Not at hgt
  obtain ⟨Y, hYsub, hY5⟩ := exists_subset_card_eq (by omega : 5 ≤ (X ∩ covV c i2).card)
  exact at_most_one_cover_5 hT hc hpair hY5 hne
    ((hYsub.trans inter_subset_left).trans h1)
    (hYsub.trans inter_subset_right)

/-- Pair-counting cost bound for any `S ⊆ Fin 7` and vertex set `X`:
`2 * |S| * |X| ≤ 3 * ∑_{i ∈ S} |colClass c i| + |X|.choose 2 + 2 * ∑_{i ∈ S} |X \ covV c i|`. -/
lemma sum_miss_cost_bound {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (S : Finset Col7) (X : Blk) :
    2 * S.card * X.card ≤
      3 * (∑ i ∈ S, (colClass c i).card) + X.card.choose 2 +
        2 * (∑ i ∈ S, (X \ covV c i).card) := by
  have htri_ineq : ∀ n : ℕ, n ≤ 3 → 2 * n ≤ n.choose 2 + 3 := fun n hn => by
    interval_cases n <;> decide
  have hcol_ineq : ∀ i : Col7,
      2 * (X ∩ covV c i).card ≤
        (∑ t ∈ colClass c i, (t ∩ X).card.choose 2) + 3 * (colClass c i).card := fun i => by
    have hsub : X ∩ covV c i ⊆ (colClass c i).biUnion fun t => t ∩ X := by
      intro v hv
      obtain ⟨hvX, hvc⟩ := mem_inter.mp hv
      obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hvc
      exact mem_biUnion.mpr ⟨t, ht, mem_inter.mpr ⟨hvt, hvX⟩⟩
    have hbi : (X ∩ covV c i).card ≤ ∑ t ∈ colClass c i, (t ∩ X).card :=
      (card_le_card hsub).trans card_biUnion_le
    have hsum2 : ∑ t ∈ colClass c i, 2 * (t ∩ X).card ≤
        ∑ t ∈ colClass c i, ((t ∩ X).card.choose 2 + 3) :=
      sum_le_sum fun t ht =>
        htri_ineq _ ((card_le_card inter_subset_left).trans (Packing.size hT t (mem_colClass.mp ht).1).le)
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_comm _ 3] at hsum2
    omega
  have hsum_inter : ∑ i ∈ S, 2 * (X ∩ covV c i).card ≤
      (∑ i ∈ S, ∑ t ∈ colClass c i, (t ∩ X).card.choose 2) +
        3 * (∑ i ∈ S, (colClass c i).card) := by
    calc ∑ i ∈ S, 2 * (X ∩ covV c i).card
        ≤ ∑ i ∈ S, ((∑ t ∈ colClass c i, (t ∩ X).card.choose 2) + 3 * (colClass c i).card) :=
          sum_le_sum fun i _ => hcol_ineq i
      _ = (∑ i ∈ S, ∑ t ∈ colClass c i, (t ∩ X).card.choose 2) +
          3 * (∑ i ∈ S, (colClass c i).card) := by
          rw [sum_add_distrib, mul_sum]
  have hcost_le : (∑ i ∈ S, ∑ t ∈ colClass c i, (t ∩ X).card.choose 2) ≤ X.card.choose 2 := by
    have hdisj : (S : Set Col7).PairwiseDisjoint (fun i => colClass c i) := by
      intro i _ j _ hij
      change Disjoint (colClass c i) (colClass c j)
      rw [disjoint_left]
      intro t ht1 ht2
      exact hij ((mem_colClass.mp ht1).2.symm.trans (mem_colClass.mp ht2).2)
    have hsubT : S.biUnion (fun i => colClass c i) ⊆ T := fun t ht => by
      obtain ⟨i, _, hti⟩ := mem_biUnion.mp ht
      exact (mem_colClass.mp hti).1
    rw [← sum_biUnion hdisj]
    calc ∑ t ∈ S.biUnion (fun i => colClass c i), (t ∩ X).card.choose 2
        ≤ ∑ t ∈ T, (t ∩ X).card.choose 2 :=
          sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ => Nat.zero_le _
      _ ≤ X.card.choose 2 := E19H4R1Analytic.sum_choose_two_inter_le (Packing.linear hT) X
  have hsplit : ∑ i ∈ S, 2 * (X ∩ covV c i).card + 2 * (∑ i ∈ S, (X \ covV c i).card) =
      2 * S.card * X.card := by
    rw [mul_sum, ← sum_add_distrib]
    calc ∑ i ∈ S, (2 * (X ∩ covV c i).card + 2 * (X \ covV c i).card)
        = ∑ _i ∈ S, 2 * X.card := sum_congr rfl fun i _ => by
          have := card_sdiff_add_card_inter X (covV c i); omega
      _ = 2 * S.card * X.card := by rw [sum_const, smul_eq_mul]; ring
  omega

/-- Helper: `∑ i ∈ S, (colClass c i).card ≤ 2 * S.card` under `PairedSeven`. -/
lemma sum_colClass_le_two_mul {T : Spc} {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2) (S : Finset Col7) :
    ∑ i ∈ S, (colClass c i).card ≤ 2 * S.card := by
  calc ∑ i ∈ S, (colClass c i).card ≤ ∑ _i ∈ S, 2 := sum_le_sum fun i _ => hpair i
    _ = 2 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Helper: adding a star centered at `w ∉ U` increases `|(U ∩ usedV N i)|` by at most `1`
for `i ∈ K` and `0` otherwise. -/
lemma card_inter_usedV_addStar_le (N : Col7 → Spc) {w : Pt} {U : Blk} (hwU : w ∉ U)
    (K : Finset Col7) (f : Col7 → Pt) (i : Col7) :
    (U ∩ usedV (addStar N w K f) i).card ≤
      (U ∩ usedV N i).card + if i ∈ K then 1 else 0 := by
  rw [usedV_addStar]
  split_ifs with hi
  · have hsub : U ∩ insert w (insert (f i) (usedV N i)) ⊆ insert (f i) (U ∩ usedV N i) := by
      intro v hv
      obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvu with rfl | hvu'
      · exact absurd hvU hwU
      · rcases mem_insert.mp hvu' with rfl | hvu''
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hvU, hvu''⟩)
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · exact le_rfl

lemma sum_inter_usedV_addStar_le (N : Col7 → Spc) {w : Pt} {U : Blk} (hwU : w ∉ U)
    (K : Finset Col7) (f : Col7 → Pt) (F : Finset Col7) :
    ∑ i ∈ F, (U ∩ usedV (addStar N w K f) i).card ≤
      (∑ i ∈ F, (U ∩ usedV N i).card) + K.card := by
  calc ∑ i ∈ F, (U ∩ usedV (addStar N w K f) i).card
      ≤ ∑ i ∈ F, ((U ∩ usedV N i).card + if i ∈ K then 1 else 0) :=
        sum_le_sum fun i _ => card_inter_usedV_addStar_le N hwU K f i
    _ = (∑ i ∈ F, (U ∩ usedV N i).card) + (F.filter fun i : Col7 => i ∈ K).card := by
        rw [sum_add_distrib, sum_boole, Nat.cast_id]
    _ ≤ (∑ i ∈ F, (U ∩ usedV N i).card) + K.card := by
        have hle : (F.filter fun i : Col7 => i ∈ K).card ≤ K.card :=
          card_le_card fun i hi => (mem_filter.mp hi).2
        omega

lemma not_mem_usedEdges_of_not_in_usedV {N : Col7 → Spc} {u v : Pt}
    (h : ∀ j : Col7, u ∉ usedV N j) : ({u, v} : Blk) ∉ usedEdges N :=
  E19M15Balanced.not_mem_usedEdges_of_not_usedV fun j hj =>
    h j (mem_biUnion.mpr ⟨{u, v}, hj, by simp⟩)

lemma card_inter_usedV_addEdge_le_zero (N : Col7 → Spc) (j : Col7) {a b : Pt} {U : Blk}
    (haU : a ∉ U) (hbU : b ∉ U) (i : Col7) :
    U ∩ usedV (addEdge N j a b) i = U ∩ usedV N i := by
  rw [usedV_addEdge]
  split_ifs with h
  · ext v; simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hvU, rfl | rfl | hv⟩
      · exact absurd hvU haU
      · exact absurd hvU hbU
      · exact ⟨hvU, hv⟩
    · rintro ⟨hvU, hv⟩; exact ⟨hvU, Or.inr (Or.inr hv)⟩
  · rfl

lemma card_inter_usedV_addEdge_le_one (N : Col7 → Spc) (j : Col7) {a b : Pt} {U : Blk}
    (haU : a ∉ U) (i : Col7) :
    (U ∩ usedV (addEdge N j a b) i).card ≤
      (U ∩ usedV N i).card + if i = j then 1 else 0 := by
  rw [usedV_addEdge]
  split_ifs with h
  · have hsub : U ∩ insert a (insert b (usedV N i)) ⊆ insert b (U ∩ usedV N i) := by
      intro v hv
      obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvu with rfl | hvu'
      · exact absurd hvU haU
      · rcases mem_insert.mp hvu' with rfl | hvu''
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hvU, hvu''⟩)
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · exact le_rfl

lemma sum_inter_usedV_addEdge_le_one (N : Col7 → Spc) (j : Col7) {a b : Pt} {U : Blk}
    (haU : a ∉ U) (F : Finset Col7) :
    ∑ i ∈ F, (U ∩ usedV (addEdge N j a b) i).card ≤
      (∑ i ∈ F, (U ∩ usedV N i).card) + 1 := by
  calc ∑ i ∈ F, (U ∩ usedV (addEdge N j a b) i).card
      ≤ ∑ i ∈ F, ((U ∩ usedV N i).card + if i = j then 1 else 0) :=
        sum_le_sum fun i _ => card_inter_usedV_addEdge_le_one N j haU i
    _ = (∑ i ∈ F, (U ∩ usedV N i).card) + (F.filter fun i : Col7 => i = j).card := by
        rw [sum_add_distrib, sum_boole, Nat.cast_id]
    _ ≤ (∑ i ∈ F, (U ∩ usedV N i).card) + 1 := by
        gcongr
        exact card_le_one.mpr fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

/-- Key set-theoretic link: if `B = S.biUnion (fun i => (U \ covV c i) \ usedV N i)` and `X = U \ B`,
then for every `i ∈ S`, `X \ covV c i ⊆ U ∩ usedV N i`. -/
lemma sdiff_covV_sub_inter_usedV {T : Spc} {c : ↑T → Col7} {N : Col7 → Spc} {S : Finset Col7} {U : Blk}
    {i : Col7} (hi : i ∈ S) :
    (U \ (S.biUnion fun j => (U \ covV c j) \ usedV N j)) \ covV c i ⊆ U ∩ usedV N i := by
  intro v hv
  obtain ⟨hv1, hvnotC⟩ := mem_sdiff.mp hv
  obtain ⟨hvU, hvnotB⟩ := mem_sdiff.mp hv1
  refine mem_inter.mpr ⟨hvU, ?_⟩
  by_contra hvnotN
  exact hvnotB (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvU, hvnotC⟩, hvnotN⟩⟩)

/-- Generic Hall star extension wrapper (using `pNbr T u`). -/
lemma hall_star_of_miss {T : Spc} (hT : Packing T) {c : ↑T → Col7} {N : Col7 → Spc}
    (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk} {t : ℕ} (ht : t ≤ F.card)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N)
    (hNoBad : ∀ S ⊆ F, F.card - t < S.card →
      (S.biUnion fun i => (U \ covV c i) \ usedV N i).card < S.card - (F.card - t) → False) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = t ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + t ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  let A : Col7 → Blk := fun i => (U \ covV c i) \ usedV N i
  have hHall : ∀ S ⊆ F, S.card + t ≤ F.card + (S.biUnion A).card := fun S hSF => by
    by_contra hlt; push Not at hlt
    exact hNoBad S hSF (by omega) (by change (S.biUnion A).card < S.card - (F.card - t); omega)
  obtain ⟨K, hKF, hKt, f, hfinj, hfA⟩ := hall_defect F A t ht hHall
  have hfU : ∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i := fun i hi => by
    have hmem := hfA i hi
    obtain ⟨h1, hnotU⟩ := mem_sdiff.mp hmem
    obtain ⟨hU, hnotC⟩ := mem_sdiff.mp h1
    exact ⟨hU, mem_sdiff.mpr ⟨mem_univ _, hnotC⟩, hnotU⟩
  have hcompat : Compat7 T c (addStar N u K f) :=
    compat7_addStar hT hN hfinj
      (fun i hi => hU_sub (hfU i hi).1)
      (fun i hi => (hF_free i (hKF hi)).1)
      (fun i hi => (hfU i hi).2.1)
      (fun i hi => (hF_free i (hKF hi)).2)
      (fun i hi => (hfU i hi).2.2)
      (fun i hi => hU_new _ (hfU i hi).1)
  have hdeg_u : degN (addStar N u K f) u = degN N u + t := by
    rw [← hKt]
    exact degN_addStar_u N hfinj
      (fun i hi => (mem_filter.mp (hU_sub (hfU i hi).1)).2.1.symm)
      (fun i hi => hU_new _ (hfU i hi).1)
  exact ⟨K, f, hKF, hKt, hfU, hfinj, hcompat, hdeg_u, fun w => degN_addStar_le N u K f w⟩

lemma hall_star_5_3_1 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF3 : F.card = 3) (hU5 : 5 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 1)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 1 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 1 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hS3 : S.card = 3 := le_antisymm ((card_le_card hSF).trans hF3.le) (by omega)
  have hSeq : S = F := eq_of_subset_of_card_le hSF (by omega)
  have hBemp : (S.biUnion fun i => (U \ covV c i) \ usedV N i) = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨X, hXU, hX5⟩ := exists_subset_card_eq hU5
  set Z := F.filter fun i => (U ∩ usedV N i).card = 0
  have hZ_ge2 : 2 ≤ Z.card := by
    have hpos : (F \ Z).card ≤ ∑ i ∈ F \ Z, (U ∩ usedV N i).card := by
      calc (F \ Z).card = ∑ _i ∈ F \ Z, 1 := by simp
        _ ≤ ∑ i ∈ F \ Z, (U ∩ usedV N i).card := sum_le_sum fun i hi => by
            have hnz : (U ∩ usedV N i).card ≠ 0 := fun h0 =>
              (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, h0⟩)
            omega
    have hleM : ∑ i ∈ F \ Z, (U ∩ usedV N i).card ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.zero_le _).trans hM
    have hsplit : (F \ Z).card + Z.card = F.card :=
      card_sdiff_add_card_eq_card (filter_subset (fun i => (U ∩ usedV N i).card = 0) F)
    omega
  obtain ⟨i1, hi1, i2, hi2, h12⟩ := one_lt_card.mp (by omega : 1 < Z.card)
  have hcov : ∀ i ∈ Z, X ⊆ covV c i := fun i hi => by
    have hiS : i ∈ S := hSeq ▸ (mem_filter.mp hi).1
    have hsub := sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hiS
    rw [hBemp, sdiff_empty] at hsub
    have h0 : (U ∩ usedV N i).card = 0 := (mem_filter.mp hi).2
    have hemp : U \ covV c i = ∅ := card_eq_zero.mp (Nat.le_zero.mp ((card_le_card hsub).trans h0.le))
    intro v hv
    by_contra hnc
    have : v ∈ U \ covV c i := mem_sdiff.mpr ⟨hXU hv, hnc⟩
    rw [hemp] at this; exact notMem_empty _ this
  exact at_most_one_cover_5 hT hc hpair hX5 h12 (hcov i1 hi1) (hcov i2 hi2)

lemma hall_star_6_3_1 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF3 : F.card = 3) (hU6 : 6 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 2)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 1 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 1 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hS3 : S.card = 3 := le_antisymm ((card_le_card hSF).trans hF3.le) (by omega)
  have hSeq : S = F := eq_of_subset_of_card_le hSF (by omega)
  have hBemp : (S.biUnion fun i => (U \ covV c i) \ usedV N i) = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨X, hXU, hX6⟩ := exists_subset_card_eq hU6
  have hmiss_le : ∀ i ∈ F, (X \ covV c i).card ≤ (U ∩ usedV N i).card := fun i hi => by
    have hsub := sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) (hSeq ▸ hi)
    rw [hBemp, sdiff_empty] at hsub
    exact card_le_card ((sdiff_subset_sdiff hXU Subset.rfl).trans hsub)
  have hZ_ne : (F.filter fun i => (U ∩ usedV N i).card = 0).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hge3 : 3 ≤ ∑ i ∈ F, (U ∩ usedV N i).card := by
      calc 3 = ∑ _i ∈ F, 1 := by rw [sum_const, smul_eq_mul, hF3]
        _ ≤ ∑ i ∈ F, (U ∩ usedV N i).card := sum_le_sum fun i hi => by
            by_contra hlt
            have h0 : (U ∩ usedV N i).card = 0 := by omega
            have : i ∈ F.filter fun i => (U ∩ usedV N i).card = 0 := mem_filter.mpr ⟨hi, h0⟩
            rw [hemp] at this; exact notMem_empty _ this
    omega
  obtain ⟨i1, hi1f⟩ := hZ_ne
  obtain ⟨hi1F, hi10⟩ := mem_filter.mp hi1f
  have hi1_cov : X ⊆ covV c i1 := by
    have h0 : (X \ covV c i1).card = 0 := Nat.le_zero.mp ((hmiss_le i1 hi1F).trans hi10.le)
    intro v hv; by_contra hnc
    have : v ∈ X \ covV c i1 := mem_sdiff.mpr ⟨hv, hnc⟩
    rw [card_eq_zero.mp h0] at this; exact notMem_empty _ this
  have hge4 : 4 ≤ ∑ i ∈ F.erase i1, (U ∩ usedV N i).card := by
    calc 4 = ∑ _i ∈ F.erase i1, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi1F, hF3]
      _ ≤ ∑ i ∈ F.erase i1, (U ∩ usedV N i).card := sum_le_sum fun i hi => by
          have hne : i1 ≠ i := (mem_erase.mp hi).1.symm
          have hle4 := no_eq6_and_ge5 hT hc hpair hX6 hne hi1_cov
          have hsp := card_sdiff_add_card_inter X (covV c i)
          have hml := hmiss_le i (mem_of_mem_erase hi)
          omega
  have hle2 := (sum_le_sum_of_subset_of_nonneg (erase_subset i1 F) fun _ _ _ => Nat.zero_le _).trans hM
  omega

lemma hall_star_6_4_2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF4 : F.card = 4) (hU6 : 6 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 2)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 2 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 2 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hSle4 : S.card ≤ 4 := (card_le_card hSF).trans hF4.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  by_cases hS3 : S.card = 3
  · have hBemp : B = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨X, hXU, hX6⟩ := exists_subset_card_eq hU6
    have hmiss_le : ∀ i ∈ S, (X \ covV c i).card ≤ (U ∩ usedV N i).card := fun i hi => by
      have hsub := sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi
      rw [show (S.biUnion fun j => (U \ covV c j) \ usedV N j) = ∅ from hBemp, sdiff_empty] at hsub
      exact card_le_card ((sdiff_subset_sdiff hXU Subset.rfl).trans hsub)
    have hZ_ne : (S.filter fun i => (U ∩ usedV N i).card = 0).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have hge3 : 3 ≤ ∑ i ∈ S, (U ∩ usedV N i).card := by
        calc 3 = ∑ _i ∈ S, 1 := by rw [sum_const, smul_eq_mul, hS3]
          _ ≤ ∑ i ∈ S, (U ∩ usedV N i).card := sum_le_sum fun i hi => by
              by_contra hlt
              have h0 : (U ∩ usedV N i).card = 0 := by omega
              have : i ∈ S.filter fun i => (U ∩ usedV N i).card = 0 := mem_filter.mpr ⟨hi, h0⟩
              rw [hemp] at this; exact notMem_empty _ this
      omega
    obtain ⟨i1, hi1f⟩ := hZ_ne
    obtain ⟨hi1S, hi10⟩ := mem_filter.mp hi1f
    have hi1_cov : X ⊆ covV c i1 := by
      have h0 : (X \ covV c i1).card = 0 := Nat.le_zero.mp ((hmiss_le i1 hi1S).trans hi10.le)
      intro v hv; by_contra hnc
      have : v ∈ X \ covV c i1 := mem_sdiff.mpr ⟨hv, hnc⟩
      rw [card_eq_zero.mp h0] at this; exact notMem_empty _ this
    have hge4 : 4 ≤ ∑ i ∈ S.erase i1, (U ∩ usedV N i).card := by
      calc 4 = ∑ _i ∈ S.erase i1, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi1S, hS3]
        _ ≤ ∑ i ∈ S.erase i1, (U ∩ usedV N i).card := sum_le_sum fun i hi => by
            have hle4 := no_eq6_and_ge5 hT hc hpair hX6 (mem_erase.mp hi).1.symm hi1_cov
            have hsp := card_sdiff_add_card_inter X (covV c i)
            have hml := hmiss_le i (mem_of_mem_erase hi)
            omega
    have hle2 := (sum_le_sum_of_subset_of_nonneg (erase_subset i1 S) fun _ _ _ => Nat.zero_le _).trans hSM
    omega
  · have hS4 : S.card = 4 := by omega
    have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
    have hcost := sum_miss_cost_bound hT (c := c) S X
    have hsc := sum_colClass_le_two_mul hpair S
    have hsm : ∑ i ∈ S, (X \ covV c i).card ≤ 2 := by
      calc ∑ i ∈ S, (X \ covV c i).card
          ≤ ∑ i ∈ S, (U ∩ usedV N i).card := sum_le_sum fun i hi =>
            card_le_card ((sdiff_subset_sdiff hXsub Subset.rfl).trans
              (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))
        _ ≤ 2 := hSM
    rw [hS4, hX5] at hcost
    rw [hS4] at hsc
    have hch5 : Nat.choose 5 2 = 10 := by decide
    rw [hch5] at hcost
    omega

lemma hall_star_7_5_3 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF5 : F.card = 5) (hU7 : 7 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 2)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 3 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 3 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hSle5 : S.card ≤ 5 := (card_le_card hSF).trans hF5.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 2 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  by_cases hS3 : S.card = 3
  · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    have hge3 : 3 ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := by
      calc 3 = ∑ _i ∈ S, 1 := by rw [sum_const, smul_eq_mul, hS3]
        _ ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := sum_le_sum fun i _ => by
            have hsp := card_sdiff_add_card_inter (U \ B) (covV c i)
            have hc6 : ((U \ B) ∩ covV c i).card ≤ 6 :=
              (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
            omega
    have := hsm_le (U \ B) Subset.rfl; omega
  · by_cases hS4 : S.card = 4
    · have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsc := sum_colClass_le_two_mul hpair S
      have hsm := hsm_le X hXsub
      rw [hS4, hX6] at hcost; rw [hS4] at hsc
      have hch6 : Nat.choose 6 2 = 15 := by decide
      rw [hch6] at hcost; omega
    · have hS5 : S.card = 5 := by omega
      have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsc := sum_colClass_le_two_mul hpair S
      have hsm := hsm_le X hXsub
      rw [hS5, hX5] at hcost; rw [hS5] at hsc
      have hch5 : Nat.choose 5 2 = 10 := by decide
      rw [hch5] at hcost; omega

lemma hall_star_8_5_3 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF5 : F.card = 5) (hU8 : 8 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 5)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 3 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 3 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hSle5 : S.card ≤ 5 := (card_le_card hSF).trans hF5.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 5 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 5 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  by_cases hS3 : S.card = 3
  · have hUB8 : 8 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    have hge6 : 6 ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := by
      calc 6 = ∑ _i ∈ S, 2 := by rw [sum_const, smul_eq_mul, hS3]
        _ ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := sum_le_sum fun i _ => by
            have hsp := card_sdiff_add_card_inter (U \ B) (covV c i)
            have hc6 : ((U \ B) ∩ covV c i).card ≤ 6 :=
              (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
            omega
    have := hsm_le (U \ B) Subset.rfl; omega
  · by_cases hS4 : S.card = 4
    · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX7⟩ := exists_subset_card_eq hUB7
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsc := sum_colClass_le_two_mul hpair S
      have hsm := hsm_le X hXsub
      rw [hS4, hX7] at hcost; rw [hS4] at hsc
      have hch7 : Nat.choose 7 2 = 21 := by decide
      rw [hch7] at hcost; omega
    · have hS5 : S.card = 5 := by omega
      have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsc := sum_colClass_le_two_mul hpair S
      have hsm := hsm_le X hXsub
      rw [hS5, hX6] at hcost; rw [hS5] at hsc
      have hch6 : Nat.choose 6 2 = 15 := by decide
      rw [hch6] at hcost; omega

lemma hall_star_9_6_4 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF6 : F.card = 6) (hU9 : 9 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 6)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 4 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 4 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hSle6 : S.card ≤ 6 := (card_le_card hSF).trans hF6.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 6 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 6 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  by_cases hS3 : S.card = 3
  · have hUB9 : 9 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    have hge9 : 9 ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := by
      calc 9 = ∑ _i ∈ S, 3 := by rw [sum_const, smul_eq_mul, hS3]
        _ ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := sum_le_sum fun i _ => by
            have hsp := card_sdiff_add_card_inter (U \ B) (covV c i)
            have hc6 : ((U \ B) ∩ covV c i).card ≤ 6 :=
              (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
            omega
    have := hsm_le (U \ B) Subset.rfl; omega
  · by_cases hS4 : S.card = 4
    · have hUB8 : 8 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      have hge8 : 8 ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := by
        calc 8 = ∑ _i ∈ S, 2 := by rw [sum_const, smul_eq_mul, hS4]
          _ ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := sum_le_sum fun i _ => by
              have hsp := card_sdiff_add_card_inter (U \ B) (covV c i)
              have hc6 : ((U \ B) ∩ covV c i).card ≤ 6 :=
                (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
              omega
      have := hsm_le (U \ B) Subset.rfl; omega
    · by_cases hS5 : S.card = 5
      · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
        obtain ⟨X, hXsub, hX7⟩ := exists_subset_card_eq hUB7
        have hcost := sum_miss_cost_bound hT (c := c) S X
        have hsc := sum_colClass_le_two_mul hpair S
        have hsm := hsm_le X hXsub
        rw [hS5, hX7] at hcost; rw [hS5] at hsc
        have hch7 : Nat.choose 7 2 = 21 := by decide
        rw [hch7] at hcost; omega
      · have hS6 : S.card = 6 := by omega
        have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
        obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
        have hcost := sum_miss_cost_bound hT (c := c) S X
        have hsc := sum_colClass_le_two_mul hpair S
        have hsm := hsm_le X hXsub
        rw [hS6, hX6] at hcost; rw [hS6] at hsc
        have hch6 : Nat.choose 6 2 = 15 := by decide
        rw [hch6] at hcost; omega

/-- `hall_star_7_4_2`: pick 2 edges from 4 free colors into `|U| ≥ 7` with `M ≤ 4`. -/
lemma hall_star_7_4_2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF4 : F.card = 4) (hU7 : 7 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 4)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 2 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 2 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hSle4 : S.card ≤ 4 := (card_le_card hSF).trans hF4.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 4 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  by_cases hS3 : S.card = 3
  · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX7⟩ := exists_subset_card_eq hUB7
    have hsm := hsm_le X hXsub
    -- Every i in S has |(X \ covV c i)| >= 1, and at most one i in S has = 1 (else |covV i cap covV j| >= 5, violating card_uncV_union2_ge8)!
    have hge1 : ∀ i ∈ S, 1 ≤ (X \ covV c i).card := fun i _ => by
      have hsp := card_sdiff_add_card_inter X (covV c i)
      have hc6 : (X ∩ covV c i).card ≤ 6 :=
        (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
      omega
    have hnot_two_eq1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ ((X \ covV c i).card = 1 ∧ (X \ covV c j).card = 1) := by
      intro i _ j _ hij ⟨hi1, hj1⟩
      have hsp_i := card_sdiff_add_card_inter X (covV c i)
      have hsp_j := card_sdiff_add_card_inter X (covV c j)
      have hci6 : (X ∩ covV c i).card = 6 := by omega
      have hcj6 : (X ∩ covV c j).card = 6 := by omega
      have hu := card_union_add_card_inter (X ∩ covV c i) (X ∩ covV c j)
      have hule7 : ((X ∩ covV c i) ∪ (X ∩ covV c j)).card ≤ 7 :=
        (card_le_card (union_subset inter_subset_left inter_subset_left)).trans hX7.le
      have hint5 : 5 ≤ (covV c i ∩ covV c j).card := by
        have hsub : (X ∩ covV c i) ∩ (X ∩ covV c j) ⊆ covV c i ∩ covV c j := fun v hv =>
          mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2, (mem_inter.mp (mem_inter.mp hv).2).2⟩
        have := card_le_card hsub; omega
      have hunc8 := card_uncV_union2_ge8 hT hij (hpair i) (hpair j)
      have hdisj : Disjoint (uncV c i ∪ uncV c j) (covV c i ∩ covV c j) :=
        disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          have h1 := (mem_inter.mp hv).1; have h2 := (mem_inter.mp hv).2
          rcases mem_union.mp h1 with hni | hnj
          · exact (mem_sdiff.mp hni).2 (mem_inter.mp h2).1
          · exact (mem_sdiff.mp hnj).2 (mem_inter.mp h2).2)
      have hle12 : (uncV c i ∪ uncV c j).card + (covV c i ∩ covV c j).card ≤ 12 := by
        rw [← card_union_of_disjoint hdisj]
        exact (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
      omega
    obtain ⟨i1, i2, i3, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
    have hi1S : i1 ∈ S := by rw [hSeq]; simp
    have hi2S : i2 ∈ S := by rw [hSeq]; simp
    have hi3S : i3 ∈ S := by rw [hSeq]; simp
    have hsum_eq : ∑ i ∈ S, (X \ covV c i).card = (X \ covV c i1).card + (X \ covV c i2).card + (X \ covV c i3).card := by
      rw [hSeq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
    have g1 := hge1 i1 hi1S; have g2 := hge1 i2 hi2S; have g3 := hge1 i3 hi3S
    have n12 := hnot_two_eq1 i1 hi1S i2 hi2S h12
    have n13 := hnot_two_eq1 i1 hi1S i3 hi3S h13
    have n23 := hnot_two_eq1 i2 hi2S i3 hi3S h23
    omega
  · have hS4 : S.card = 4 := by omega
    have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
    have hcost := sum_miss_cost_bound hT (c := c) S X
    have hsc := sum_colClass_le_two_mul hpair S
    have hsm := hsm_le X hXsub
    rw [hS4, hX6] at hcost; rw [hS4] at hsc
    have hch6 : Nat.choose 6 2 = 15 := by decide
    rw [hch6] at hcost; omega

end E19M14Core


namespace E19M14Shared

open E19NineStar E19K7Core E19M15Balanced E19M14Core

lemma inter_card_ge_of_univ7 {A B : Finset Col7} :
    A.card + B.card ≤ 7 + (A ∩ B).card := by
  have hu := card_union_add_card_inter A B
  have hle : (A ∪ B).card ≤ 7 := (card_le_univ _).trans (by decide)
  omega

lemma pair_ne_of_not_eq {p q r s : Pt} (hpq : p ≠ q)
    (h : ¬ ((p = r ∧ q = s) ∨ (p = s ∧ q = r))) : ({p, q} : Blk) ≠ {r, s} := by
  intro heq
  have hp : p ∈ ({r, s} : Blk) := heq ▸ by simp
  have hq : q ∈ ({r, s} : Blk) := heq ▸ by simp
  rcases mem_insert.mp hp with rfl | hp'
  · rcases mem_insert.mp hq with h' | hq'
    · exact hpq h'.symm
    · exact h (Or.inl ⟨rfl, mem_singleton.mp hq'⟩)
  · have hps : p = s := mem_singleton.mp hp'
    rcases mem_insert.mp hq with rfl | hq'
    · exact h (Or.inr ⟨hps, rfl⟩)
    · exact hpq (hps.trans (mem_singleton.mp hq').symm)

lemma pair_ne_left_eq {p q s : Pt} (hpq : p ≠ q) (hqs : q ≠ s) (hps : p ≠ s) : ({p, q} : Blk) ≠ {p, s} :=
  pair_ne_of_not_eq hpq (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hqs h; exact hps h)

lemma pair_ne_right_eq {p q r : Pt} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : ({p, q} : Blk) ≠ {r, q} :=
  pair_ne_of_not_eq hpq (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hpr h; exact hqr h)

lemma not_mem_usedV_addEdge {N : Col7 → Spc} {j i : Col7} {a b v : Pt}
    (h1 : i = j → v ≠ a ∧ v ≠ b) (h2 : v ∉ usedV N i) :
    v ∉ usedV (addEdge N j a b) i := by
  rw [usedV_addEdge]
  split_ifs with hij
  · simp only [mem_insert, not_or]
    exact ⟨(h1 hij).1, (h1 hij).2, h2⟩
  · exact h2

lemma usedV_addEdge_sub {N : Col7 → Spc} {j : Col7} {a b : Pt} {W : Blk}
    (ha : a ∈ W) (hb : b ∈ W) (hN : ∀ i, usedV N i ⊆ W) (i : Col7) :
    usedV (addEdge N j a b) i ⊆ W := by
  intro v hv; rw [usedV_addEdge] at hv
  split_ifs at hv
  · simp only [mem_insert] at hv
    rcases hv with rfl | rfl | hvN
    · exact ha
    · exact hb
    · exact hN i hvN
  · exact hN i hv

lemma not_mem_usedEdges_addEdge {N : Col7 → Spc} {j : Col7} {a b u v : Pt}
    (hne : ({u, v} : Blk) ≠ {a, b}) (hN : ({u, v} : Blk) ∉ usedEdges N) :
    ({u, v} : Blk) ∉ usedEdges (addEdge N j a b) := by
  rw [usedEdges_addEdge, mem_insert, not_or]; exact ⟨hne, hN⟩

lemma not_mem_usedEdges_addEdge_of_not_mem {N : Col7 → Spc} {j : Col7} {a b u v : Pt}
    (hv : v ≠ a ∧ v ≠ b) (hN : ({u, v} : Blk) ∉ usedEdges N) :
    ({u, v} : Blk) ∉ usedEdges (addEdge N j a b) := by
  refine not_mem_usedEdges_addEdge (fun heq => ?_) hN
  have : v ∈ ({a, b} : Blk) := heq ▸ by simp
  rcases mem_insert.mp this with h | h; exact hv.1 h; exact hv.2 (mem_singleton.mp h)

lemma not_mem_usedEdges_addEdge_of_left_not_mem {N : Col7 → Spc} {j : Col7} {a b u v : Pt}
    (hu : u ≠ a ∧ u ≠ b) (hN : ({u, v} : Blk) ∉ usedEdges N) :
    ({u, v} : Blk) ∉ usedEdges (addEdge N j a b) := by
  refine not_mem_usedEdges_addEdge (fun heq => ?_) hN
  have : u ∈ ({a, b} : Blk) := heq ▸ by simp
  rcases mem_insert.mp this with h | h; exact hu.1 h; exact hu.2 (mem_singleton.mp h)

lemma degN_empty_zero (v : Pt) : degN (fun _ : Col7 => (∅ : Spc)) v = 0 := by
  simp [degN, usedEdges_empty, d]

lemma degN_addEdge_ge (N : Col7 → Spc) (j : Col7) (a b w : Pt) :
    degN N w ≤ degN (addEdge N j a b) w := by
  simp only [degN, d, usedEdges_addEdge]
  exact card_le_card (filter_subset_filter _ (subset_insert _ _))

lemma not_mem_usedV_empty (i : Col7) (v : Pt) : v ∉ usedV (fun _ : Col7 => (∅ : Spc)) i := by
  rw [usedV_empty]; simp

lemma not_mem_usedEdges_empty (e : Blk) : e ∉ usedEdges (fun _ : Col7 => (∅ : Spc)) := by
  rw [usedEdges_empty]; simp

lemma usedV_empty_sub (W : Blk) (i : Col7) : usedV (fun _ : Col7 => (∅ : Spc)) i ⊆ W := by
  rw [usedV_empty]; exact empty_subset _

/-- Helper: number of vertices in S0 not in pNbr T u is at most 2 * d T u - |A|. -/
lemma card_pNbr_inter_ge {T : Spc} (hT : Packing T) {u : Pt} {S0 A : Blk}
    (hdisj : Disjoint S0 A) (huS0 : u ∉ S0) (huA : u ∉ A)
    (hA_miss : ∀ w ∈ A, w ∉ pNbr T u) :
    S0.card + A.card ≤ (pNbr T u ∩ S0).card + 2 * d T u := by
  have hsub : (S0 \ pNbr T u) ∪ A ⊆ (univ.erase u) \ pNbr T u := by
    intro w hw
    rcases mem_union.mp hw with h1 | h2
    · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => huS0 (h ▸ (mem_sdiff.mp h1).1), mem_univ _⟩, (mem_sdiff.mp h1).2⟩
    · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => huA (h ▸ h2), mem_univ _⟩, hA_miss w h2⟩
  have hdisj' : Disjoint (S0 \ pNbr T u) A := disjoint_of_subset_left sdiff_subset hdisj
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj'] at hle
  have hpn : pNbr T u ⊆ univ.erase u := fun w hw => mem_erase.mpr ⟨(mem_filter.mp hw).2.1, mem_univ _⟩
  rw [card_sdiff_of_subset hpn, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle
  have hcard := card_pNbr hT u
  have hsp := card_sdiff_add_card_inter S0 (pNbr T u)
  rw [inter_comm] at hsp
  omega

end E19M14Shared


namespace E19Ag23

open E19NineStar E19K7Core E19M15Balanced E19M14Core E19M14Shared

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

/-- Helper: `SaturatedRecovery T` when at most 1 hard tight edge exists. -/
lemma recovery_of_hard_sub_single {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Col7 → Spc} (hN : Compat7 T c N)
    (hdeg : ∀ v : Pt, d T v = 1 → 4 ≤ degN N v)
    (hdeg2 : ∀ v : Pt, d T v = 2 → 2 ≤ degN N v)
    (a0 b0 : Pt)
    (huniq_e : ∀ u v : Pt, u ≠ v → v ∈ pNbr T u → ({u, v} : Blk) ∉ usedEdges N →
      d (PairsLocal (complete T) \ usedEdges N) u = 5 →
      d (PairsLocal (complete T) \ usedEdges N) v = 5 →
      d T u + d T v ≤ 5 → ({u, v} : Blk) = {a0, b0}) :
    SaturatedRecovery T := by
  refine recovery_of_hard_star hT hc hN hdeg hdeg2 a0 fun u v huv hvp hnu hu5 hv5 hsum => ?_
  have heq := huniq_e u v huv hvp hnu hu5 hv5 hsum
  have ha_in : a0 ∈ ({u, v} : Blk) := heq.symm ▸ (by simp)
  simp only [mem_insert, mem_singleton] at ha_in
  exact ha_in.imp Eq.symm Eq.symm

/-- `hall_star_8_5_4`: pick 4 edges from 5 free colors into `|U| ≥ 8` with `M = 0`. -/
lemma hall_star_8_5_4 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF5 : F.card = 5) (hU8 : 8 ≤ U.card)
    (hM0 : ∀ i ∈ F, Disjoint U (usedV N i))
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 4 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 4 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hS_le5 : S.card ≤ 5 := (card_le_card hSF).trans hF5.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by obtain ⟨_, _, h⟩ := mem_biUnion.mp hv; exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card = 0 :=
    sum_eq_zero fun i hi => by rw [disjoint_iff_inter_eq_empty.mp (hM0 i (hSF hi)), card_empty]
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card = 0 := fun X hX =>
    Nat.le_zero.mp (((sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM.le))
  by_cases hS2 : S.card = 2
  · have hUB8 : 8 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX8⟩ := exists_subset_card_eq hUB8
    obtain ⟨i1, i2, h12, hSeq⟩ := card_eq_two.mp hS2
    have hsm := hsm_le X hXsub
    rw [hSeq, sum_pair h12] at hsm
    have hX_cov1 : X ⊆ covV c i1 := fun v hv => by
      by_contra hnc; have : v ∈ X \ covV c i1 := mem_sdiff.mpr ⟨hv, hnc⟩
      have := card_pos.mpr ⟨v, this⟩; omega
    have hX_cov2 : X ⊆ covV c i2 := fun v hv => by
      by_contra hnc; have : v ∈ X \ covV c i2 := mem_sdiff.mpr ⟨hv, hnc⟩
      have := card_pos.mpr ⟨v, this⟩; omega
    have hle6 : (covV c i1).card ≤ 6 := (card_covV_le hT c i1).trans (by have := hpair i1; omega)
    have := card_le_card hX_cov1; omega
  · have hSc : S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
    rcases hSc with h3 | h4 | h5
    · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX7⟩ := exists_subset_card_eq hUB7
      have hsm := hsm_le X hXsub
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsum_le : ∑ i ∈ S, (colClass c i).card ≤ 2 * S.card :=
        (sum_le_sum fun i _ => hpair i).trans (by rw [sum_const, smul_eq_mul, mul_comm])
      rw [h3, hX7, hsm] at hcost; rw [h3] at hsum_le; change _ ≤ _ + 21 + _ at hcost; omega
    · have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
      have hsm := hsm_le X hXsub
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsum_le : ∑ i ∈ S, (colClass c i).card ≤ 2 * S.card :=
        (sum_le_sum fun i _ => hpair i).trans (by rw [sum_const, smul_eq_mul, mul_comm])
      rw [h4, hX6, hsm] at hcost; rw [h4] at hsum_le; change _ ≤ _ + 15 + _ at hcost; omega
    · have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
      have hsm := hsm_le X hXsub
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsum_le : ∑ i ∈ S, (colClass c i).card ≤ 2 * S.card :=
        (sum_le_sum fun i _ => hpair i).trans (by rw [sum_const, smul_eq_mul, mul_comm])
      rw [h5, hX5, hsm] at hcost; rw [h5] at hsum_le; change _ ≤ _ + 10 + _ at hcost; omega

/-- `hall_star_7_4_3`: pick 3 edges from 4 free colors into `|U| ≥ 7` with `M ≤ 1`. -/
lemma hall_star_7_4_3 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF4 : F.card = 4) (hU7 : 7 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 1)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 3 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 3 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hS_le4 : S.card ≤ 4 := (card_le_card hSF).trans hF4.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by obtain ⟨_, _, h⟩ := mem_biUnion.mp hv; exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 1 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  by_cases hS2 : S.card = 2
  · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX7⟩ := exists_subset_card_eq hUB7
    have hsm := hsm_le X hXsub
    have hge1 : ∀ i ∈ S, 1 ≤ (X \ covV c i).card := fun i _ => by
      have hsp := card_sdiff_add_card_inter X (covV c i)
      have hc6 : (X ∩ covV c i).card ≤ 6 := (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
      omega
    have h2 : 2 ≤ ∑ i ∈ S, (X \ covV c i).card :=
      (by rw [sum_const, smul_eq_mul, mul_one, hS2] : 2 = ∑ _i ∈ S, 1) ▸ sum_le_sum hge1
    omega
  · by_cases hS3 : S.card = 3
    · have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
      have hsm := hsm_le X hXsub
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsum_le : ∑ i ∈ S, (colClass c i).card ≤ 2 * S.card :=
        (sum_le_sum fun i _ => hpair i).trans (by rw [sum_const, smul_eq_mul, mul_comm])
      rw [hS3, hX6] at hcost; rw [hS3] at hsum_le; change _ ≤ _ + 15 + _ at hcost; omega
    · have hS4 : S.card = 4 := by omega
      have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
      have hsm := hsm_le X hXsub
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsum_le : ∑ i ∈ S, (colClass c i).card ≤ 2 * S.card :=
        (sum_le_sum fun i _ => hpair i).trans (by rw [sum_const, smul_eq_mul, mul_comm])
      rw [hS4, hX5] at hcost; rw [hS4] at hsum_le; change _ ≤ _ + 10 + _ at hcost; omega

/- Part 1: AG(2,3) / STS(9) solver for any `Packing T` with `T.card ≤ 14` -/

set_option maxHeartbeats 800000 in
lemma ag23_parallel_classes {T H : Spc} (hT : Packing T)
    (hHT : H ⊆ T) (hH12 : H.card = 12) (hW_le9 : (H.biUnion id).card ≤ 9) :
    (H.biUnion id).card = 9 ∧
    (∀ w ∈ H.biUnion id, (H.filter fun t => w ∈ t).card = 4) ∧
    (∀ a ∈ H.biUnion id, ∀ b ∈ H.biUnion id, a ≠ b → ∃ D ∈ H, a ∈ D ∧ b ∈ D) ∧
    ∃ P0 P1 P2 P3 : Spc,
      P0 ⊆ H ∧ P1 ⊆ H ∧ P2 ⊆ H ∧ P3 ⊆ H ∧
      P0.card = 3 ∧ P1.card = 3 ∧ P2.card = 3 ∧ P3.card = 3 ∧
      P0 ∪ P1 ∪ P2 ∪ P3 = H ∧
      (∀ t1 ∈ P0, ∀ t2 ∈ P0, t1 ≠ t2 → Disjoint t1 t2) ∧
      (∀ t1 ∈ P1, ∀ t2 ∈ P1, t1 ≠ t2 → Disjoint t1 t2) ∧
      (∀ t1 ∈ P2, ∀ t2 ∈ P2, t1 ≠ t2 → Disjoint t1 t2) ∧
      (∀ t1 ∈ P3, ∀ t2 ∈ P3, t1 ≠ t2 → Disjoint t1 t2) := by
  set W : Blk := H.biUnion id
  have hH3 : ∀ t ∈ H, t.card = 3 := fun t ht => Packing.size hT t (hHT ht)
  have hHlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    Packing.linear hT a (hHT ha) b (hHT hb)
  have hsubW : ∀ t ∈ H, t ⊆ W := fun t ht w hw => mem_biUnion.mpr ⟨t, ht, hw⟩
  -- Every w ∈ W has deg_H w <= 4 (since 2 * deg_H w <= W.card - 1 <= 8)
  have hdegH_le4 : ∀ w ∈ W, (H.filter fun t => w ∈ t).card ≤ 4 := fun w hw => by
    have hdisj : (↑(H.filter fun t => w ∈ t) : Set Blk).PairwiseDisjoint (fun t => t.erase w) := by
      intro a ha b hb hne
      rw [Function.onFun, disjoint_left]; intro z hza hzb
      have hzw := (mem_erase.mp hza).1
      have hsub : ({w, z} : Blk) ⊆ a ∩ b := insert_subset_iff.mpr
        ⟨mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩,
         singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩)⟩
      have hc := (card_le_card hsub).trans (hHlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      rw [card_pair hzw.symm] at hc; omega
    have hbi : (H.filter fun t => w ∈ t).biUnion (fun t => t.erase w) ⊆ W.erase w := fun z hz => by
      obtain ⟨t, ht, hzt⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨(mem_erase.mp hzt).1, hsubW t (mem_filter.mp ht).1 (mem_erase.mp hzt).2⟩
    have hc := card_le_card hbi
    rw [card_biUnion hdisj, card_erase_of_mem hw] at hc
    have hs2 : ∑ t ∈ H.filter fun t => w ∈ t, (t.erase w).card = 2 * (H.filter fun t => w ∈ t).card := by
      calc ∑ t ∈ H.filter fun t => w ∈ t, (t.erase w).card
          = ∑ _t ∈ H.filter fun t => w ∈ t, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2, hH3 t (mem_filter.mp ht).1]
        _ = 2 * (H.filter fun t => w ∈ t).card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsumH : ∑ w ∈ W, (H.filter fun t => w ∈ t).card = 36 := by
    calc ∑ w ∈ W, (H.filter fun t => w ∈ t).card
        = ∑ w ∈ W, ∑ t ∈ H, if w ∈ t then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
      _ = ∑ t ∈ H, ∑ w ∈ W, if w ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ H, t.card := sum_congr rfl fun t ht => by
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsubW t ht)]
      _ = 36 := by rw [sum_congr rfl hH3, sum_const, smul_eq_mul, hH12]
  have hsum_le : 36 ≤ 4 * W.card := by
    calc 36 = ∑ w ∈ W, (H.filter fun t => w ∈ t).card := hsumH.symm
      _ ≤ ∑ _w ∈ W, 4 := sum_le_sum hdegH_le4
      _ = 4 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hW9 : W.card = 9 := by omega
  have hdegH4 : ∀ w ∈ W, (H.filter fun t => w ∈ t).card = 4 := fun w hw => by
    by_contra hne
    have hlt : (H.filter fun t => w ∈ t).card < 4 := lt_of_le_of_ne (hdegH_le4 w hw) hne
    have hs := sum_lt_sum hdegH_le4 ⟨w, hw, hlt⟩
    rw [hsumH, sum_const, smul_eq_mul, hW9] at hs; omega
  -- Every pair in W is covered by H!
  have hW_cov : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∃ t ∈ H, u ∈ t ∧ v ∈ t := fun u hu v hv huv => by
    let Hu := H.filter fun t => u ∈ t
    have hdisj : (↑Hu : Set Blk).PairwiseDisjoint (fun t => t.erase u) := by
      intro a ha b hb hne
      rw [Function.onFun, disjoint_left]; intro z hza hzb
      have hzw := (mem_erase.mp hza).1
      have hsub : ({u, z} : Blk) ⊆ a ∩ b := insert_subset_iff.mpr
        ⟨mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩,
         singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩)⟩
      have hc := (card_le_card hsub).trans (hHlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      rw [card_pair hzw.symm] at hc; omega
    have hbi_sub : Hu.biUnion (fun t => t.erase u) ⊆ W.erase u := fun z hz => by
      obtain ⟨t, ht, hzt⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨(mem_erase.mp hzt).1, hsubW t (mem_filter.mp ht).1 (mem_erase.mp hzt).2⟩
    have hbi_card : (Hu.biUnion fun t => t.erase u).card = (W.erase u).card := by
      rw [card_biUnion hdisj, card_erase_of_mem hu, hW9]
      calc ∑ t ∈ Hu, (t.erase u).card = ∑ _t ∈ Hu, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2, hH3 t (mem_filter.mp ht).1]
        _ = 8 := by rw [sum_const, smul_eq_mul, hdegH4 u hu]
    have heq := eq_of_subset_of_card_le hbi_sub hbi_card.ge
    have hv_in : v ∈ Hu.biUnion fun t => t.erase u := by rw [heq]; exact mem_erase.mpr ⟨huv.symm, hv⟩
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv_in
    exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2, (mem_erase.mp hvt).2⟩
  -- Every t ∈ H has a unique parallel class P(t) of 3 pairwise disjoint triples in H covering W!
  have hpar : ∀ A ∈ H, ∃ B ∈ H, ∃ C ∈ H,
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      (∀ D ∈ H, Disjoint A D ↔ D = B ∨ D = C) := fun A hAH => by
    let DisjA := H.filter fun D => Disjoint A D
    let MeetA := (H.erase A).filter fun D => (A ∩ D).Nonempty
    have hdisj_dm : Disjoint DisjA MeetA := disjoint_left.mpr fun D h1 h2 =>
      (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2)) (mem_filter.mp h2).2
    have hunion_dm : DisjA ∪ MeetA = H.erase A := by
      ext D; simp only [DisjA, MeetA, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hDH, hdis⟩ | ⟨⟨hDA, hDH⟩, _⟩)
        · refine ⟨fun h => ?_, hDH⟩
          have he := disjoint_self.mp (h ▸ hdis); have h3 := hH3 A hAH; rw [he] at h3; simp at h3
        · exact ⟨hDA, hDH⟩
      · rintro ⟨hDA, hDH⟩
        by_cases hm : (A ∩ D).Nonempty
        · exact Or.inr ⟨⟨hDA, hDH⟩, hm⟩
        · exact Or.inl ⟨hDH, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm)⟩
    have hMeet_card : MeetA.card = 9 := by
      have hbi : MeetA = A.biUnion fun w => (H.filter fun D => w ∈ D).erase A := by
        ext D; simp only [MeetA, mem_filter, mem_erase, mem_biUnion]
        constructor
        · rintro ⟨⟨hDA, hDH⟩, ⟨w, hw⟩⟩
          exact ⟨w, (mem_inter.mp hw).1, hDA, hDH, (mem_inter.mp hw).2⟩
        · rintro ⟨w, hwA, hDA, hDH, hwD⟩
          exact ⟨⟨hDA, hDH⟩, ⟨w, mem_inter.mpr ⟨hwA, hwD⟩⟩⟩
      rw [hbi, card_biUnion]
      · calc ∑ w ∈ A, ((H.filter fun D => w ∈ D).erase A).card
            = ∑ _w ∈ A, 3 := sum_congr rfl fun w hw => by
                rw [card_erase_of_mem (mem_filter.mpr ⟨hAH, hw⟩), hdegH4 w (hsubW A hAH hw)]
          _ = 9 := by rw [sum_const, smul_eq_mul, hH3 A hAH]
      · intro w1 hw1 w2 hw2 hne
        rw [Function.onFun, disjoint_left]; intro D h1 h2
        have hDA := (mem_erase.mp h1).1
        have hDH := (mem_filter.mp (mem_erase.mp h1).2).1
        have hsub : ({w1, w2} : Blk) ⊆ A ∩ D := insert_subset_iff.mpr
          ⟨mem_inter.mpr ⟨hw1, (mem_filter.mp (mem_erase.mp h1).2).2⟩,
           singleton_subset_iff.mpr (mem_inter.mpr ⟨hw2, (mem_filter.mp (mem_erase.mp h2).2).2⟩)⟩
        have hc := (card_le_card hsub).trans (hHlin A hAH D hDH hDA.symm)
        rw [card_pair hne] at hc; omega
    have hDisjA2 : DisjA.card = 2 := by
      have hsum := card_union_of_disjoint hdisj_dm
      rw [hunion_dm, card_erase_of_mem hAH, hH12, hMeet_card] at hsum; omega
    obtain ⟨B, C, hBCne, hDisjA_eq⟩ := card_eq_two.mp hDisjA2
    have hB_in := mem_filter.mp (show B ∈ DisjA by rw [hDisjA_eq]; simp)
    have hC_in := mem_filter.mp (show C ∈ DisjA by rw [hDisjA_eq]; simp)
    have hdisjBC : Disjoint B C := by
      by_contra hnot
      obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hnot)
      have hBC_sub : B ∪ C ⊆ W \ A := fun q hq => by
        rcases mem_union.mp hq with hqB | hqC
        · exact mem_sdiff.mpr ⟨hsubW B hB_in.1 hqB, fun hqA => disjoint_left.mp hB_in.2 hqA hqB⟩
        · exact mem_sdiff.mpr ⟨hsubW C hC_in.1 hqC, fun hqA => disjoint_left.mp hC_in.2 hqA hqC⟩
      have hBC_card : (B ∪ C).card ≤ 5 := by
        have h1 := card_union_add_card_inter B C
        have h2 : 1 ≤ (B ∩ C).card := card_pos.mpr ⟨p, hp⟩
        rw [hH3 B hB_in.1, hH3 C hC_in.1] at h1; omega
      have hWA6 : (W \ A).card = 6 := by rw [card_sdiff_of_subset (hsubW A hAH), hW9, hH3 A hAH]
      obtain ⟨q, hq⟩ : ((W \ A) \ (B ∪ C)).Nonempty :=
        card_pos.mp (by rw [card_sdiff_of_subset hBC_sub, hWA6]; omega)
      obtain ⟨hqWA, hqnBC⟩ := mem_sdiff.mp hq
      obtain ⟨hqW, hqnA⟩ := mem_sdiff.mp hqWA
      -- Every triple of H through q must meet A (since q ∉ B ∪ C), giving 4 distinct points in A!
      let Hq := H.filter fun D => q ∈ D
      have hHq_meet : ∀ D ∈ Hq, (A ∩ D).Nonempty := fun D hD => by
        by_contra hemp
        have hdis : Disjoint A D := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hemp)
        have hD_in : D ∈ DisjA := mem_filter.mpr ⟨(mem_filter.mp hD).1, hdis⟩
        rw [hDisjA_eq] at hD_in; simp only [mem_insert, mem_singleton] at hD_in
        rcases hD_in with rfl | rfl
        · exact hqnBC (mem_union_left _ (mem_filter.mp hD).2)
        · exact hqnBC (mem_union_right _ (mem_filter.mp hD).2)
      have hle3 : Hq.card ≤ A.card := by
        refine card_le_card_of_injOn (fun D => if h : D ∈ Hq then Classical.choose (hHq_meet D h) else q) ?_ ?_
        · intro D hD; have hD' : D ∈ Hq := mem_coe.mp hD; simp only [dif_pos hD']
          exact mem_coe.mpr (mem_inter.mp (Classical.choose_spec (hHq_meet D hD'))).1
        · intro D1 h1 D2 h2 heq
          have h1' : D1 ∈ Hq := mem_coe.mp h1; have h2' : D2 ∈ Hq := mem_coe.mp h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          let r := Classical.choose (hHq_meet D1 h1')
          have hr1 := mem_inter.mp (Classical.choose_spec (hHq_meet D1 h1'))
          have hr2 := mem_inter.mp (Classical.choose_spec (hHq_meet D2 h2'))
          have hr2' : r ∈ D2 := by dsimp only [r]; rw [heq]; exact hr2.2
          have hrq : r ≠ q := fun h => hqnA (h ▸ hr1.1)
          by_contra hne
          have hsub : ({r, q} : Blk) ⊆ D1 ∩ D2 := insert_subset_iff.mpr
            ⟨mem_inter.mpr ⟨hr1.2, hr2'⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)⟩
          have hc := (card_le_card hsub).trans (hHlin D1 (mem_filter.mp h1').1 D2 (mem_filter.mp h2').1 hne)
          rw [card_pair hrq] at hc; omega
      rw [hdegH4 q hqW, hH3 A hAH] at hle3; omega
    refine ⟨B, hB_in.1, C, hC_in.1, hB_in.2, hC_in.2, hdisjBC, fun D hDH => ?_⟩
    have hiff : D ∈ DisjA ↔ D = B ∨ D = C := by rw [hDisjA_eq]; simp
    exact ⟨fun h => hiff.mp (mem_filter.mpr ⟨hDH, h⟩), fun h => (mem_filter.mp (hiff.mpr h)).2⟩
  -- Decompose H into 4 parallel classes P0, P1, P2, P3 of 3 pairwise disjoint triples each!
  obtain ⟨A0, hA0⟩ := card_pos.mp (by omega : 0 < H.card)
  obtain ⟨B0, hB0, C0, hC0, hAB0, hAC0, hBC0, hdis0⟩ := hpar A0 hA0
  let P0 : Spc := {A0, B0, C0}
  have hP0_sub : P0 ⊆ H := fun t ht => by simp only [P0, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl; exact hA0; exact hB0; exact hC0
  have hdisj_ne : ∀ a b : Blk, a ∈ H → Disjoint a b → a ≠ b := fun a b ha hdis heq => by
    have he := disjoint_self.mp (heq.symm ▸ hdis); have h3 := hH3 a ha; rw [he] at h3; simp at h3
  have hP0_card : P0.card = 3 := by
    rw [card_insert_of_notMem (by simp [hdisj_ne A0 B0 hA0 hAB0, hdisj_ne A0 C0 hA0 hAC0]),
      card_pair (hdisj_ne B0 C0 hB0 hBC0)]
  obtain ⟨A1, hA1s⟩ := card_pos.mp (by rw [card_sdiff_of_subset hP0_sub, hH12, hP0_card]; omega : 0 < (H \ P0).card)
  have hA1 := (mem_sdiff.mp hA1s).1
  obtain ⟨B1, hB1, C1, hC1, hAB1, hAC1, hBC1, hdis1⟩ := hpar A1 hA1
  let P1 : Spc := {A1, B1, C1}
  have hP1_sub : P1 ⊆ H := fun t ht => by simp only [P1, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl; exact hA1; exact hB1; exact hC1
  have hP1_card : P1.card = 3 := by
    rw [card_insert_of_notMem (by simp [hdisj_ne A1 B1 hA1 hAB1, hdisj_ne A1 C1 hA1 hAC1]),
      card_pair (hdisj_ne B1 C1 hB1 hBC1)]
  have hP01_disj : Disjoint P0 P1 := disjoint_left.mpr fun t ht0 ht1 => by
    -- If t ∈ P0 ∩ P1, then A1 is either t (contradicting A1 ∉ P0) or disjoint from t, hence in P0 (contradicting A1 ∉ P0)!
    have ht_disj_A1 : t = A1 ∨ Disjoint A1 t := by
      simp only [P1, mem_insert, mem_singleton] at ht1; rcases ht1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hAB1
      · exact Or.inr hAC1
    rcases ht_disj_A1 with rfl | hdis
    · exact (mem_sdiff.mp hA1s).2 ht0
    · -- t ∈ P0 and Disjoint A1 t => A1 is disjoint from t, and the parallel class of t is P0!
      have hpar_t : ∀ D ∈ H, Disjoint t D → D ∈ P0 := by
        simp only [P0, mem_insert, mem_singleton] at ht0
        rcases ht0 with ht0e | ht0e | ht0e
        · rw [ht0e]; intro D hDH hdt; rcases (hdis0 D hDH).mp hdt with rfl | rfl <;> simp [P0]
        · rw [ht0e]; intro D hDH hdt
          obtain ⟨E1, hE1, E2, hE2, _, _, _, hdisB⟩ := hpar B0 hB0
          have hA_in := (hdisB A0 hA0).mp hAB0.symm
          have hC_in := (hdisB C0 hC0).mp hBC0
          have hAC_ne := hdisj_ne A0 C0 hA0 hAC0
          rcases (hdisB D hDH).mp hdt with rfl | rfl
          · rcases hA_in with h1 | h1 <;> rcases hC_in with h2 | h2
            · exact absurd (h1.trans h2.symm) hAC_ne
            · rw [← h1]; simp [P0]
            · rw [← h2]; simp [P0]
            · exact absurd (h1.trans h2.symm) hAC_ne
          · rcases hA_in with h1 | h1 <;> rcases hC_in with h2 | h2
            · exact absurd (h1.trans h2.symm) hAC_ne
            · rw [← h2]; simp [P0]
            · rw [← h1]; simp [P0]
            · exact absurd (h1.trans h2.symm) hAC_ne
        · rw [ht0e]; intro D hDH hdt
          obtain ⟨E1, hE1, E2, hE2, _, _, _, hdisC⟩ := hpar C0 hC0
          have hA_in := (hdisC A0 hA0).mp hAC0.symm
          have hB_in := (hdisC B0 hB0).mp hBC0.symm
          have hAB_ne := hdisj_ne A0 B0 hA0 hAB0
          rcases (hdisC D hDH).mp hdt with rfl | rfl
          · rcases hA_in with h1 | h1 <;> rcases hB_in with h2 | h2
            · exact absurd (h1.trans h2.symm) hAB_ne
            · rw [← h1]; simp [P0]
            · rw [← h2]; simp [P0]
            · exact absurd (h1.trans h2.symm) hAB_ne
          · rcases hA_in with h1 | h1 <;> rcases hB_in with h2 | h2
            · exact absurd (h1.trans h2.symm) hAB_ne
            · rw [← h2]; simp [P0]
            · rw [← h1]; simp [P0]
            · exact absurd (h1.trans h2.symm) hAB_ne
      exact (mem_sdiff.mp hA1s).2 (hpar_t A1 hA1 hdis.symm)
  have hP01_card : (P0 ∪ P1).card = 6 := by rw [card_union_of_disjoint hP01_disj, hP0_card, hP1_card]
  obtain ⟨A2, hA2s⟩ := card_pos.mp (by rw [card_sdiff_of_subset (union_subset hP0_sub hP1_sub), hH12, hP01_card]; omega : 0 < (H \ (P0 ∪ P1)).card)
  have hA2 := (mem_sdiff.mp hA2s).1
  obtain ⟨B2, hB2, C2, hC2, hAB2, hAC2, hBC2, hdis2⟩ := hpar A2 hA2
  let P2 : Spc := {A2, B2, C2}
  have hP2_sub : P2 ⊆ H := fun t ht => by simp only [P2, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl; exact hA2; exact hB2; exact hC2
  have hP2_card : P2.card = 3 := by
    rw [card_insert_of_notMem (by simp [hdisj_ne A2 B2 hA2 hAB2, hdisj_ne A2 C2 hA2 hAC2]),
      card_pair (hdisj_ne B2 C2 hB2 hBC2)]
  have hdisj_class : ∀ (P Q : Spc) (a b c : Blk), a ∈ H → b ∈ H → c ∈ H →
      P = {a, b, c} → Disjoint a b → Disjoint a c → Disjoint b c →
      ∀ (a' b' c' : Blk), a' ∈ H → b' ∈ H → c' ∈ H →
      Q = {a', b', c'} → Disjoint a' b' → Disjoint a' c' → Disjoint b' c' →
      a' ∉ P → Disjoint P Q := fun P Q a b c ha hb hc hP hab hac hbc a' b' c' ha' hb' hc' hQ hab' hac' hbc' ha'n => by
    rw [disjoint_left]; intro t htP htQ
    have hpar_mem : ∀ x ∈ P, ∀ D ∈ H, Disjoint x D → D ∈ P := fun x hx D hDH hxd => by
      have hdisx : ∀ y ∈ P, y ≠ x → Disjoint x y := fun y hy hne => by
        rw [hP] at hx hy; simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hne
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hne
      have hxH : x ∈ H := by rw [hP] at hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl; exact ha; exact hb; exact hc
      obtain ⟨e1, _, e2, _, _, _, _, hdise⟩ := hpar x hxH
      have h2 := (card_erase_of_mem hx).trans (by rw [hP, card_insert_of_notMem (by simp [hdisj_ne a b ha hab, hdisj_ne a c ha hac]), card_pair (hdisj_ne b c hb hbc)])
      obtain ⟨y1, y2, hy12, hy_eq⟩ := card_eq_two.mp h2
      have hy1 := mem_erase.mp (show y1 ∈ P.erase x by rw [hy_eq]; simp)
      have hy2 := mem_erase.mp (show y2 ∈ P.erase x by rw [hy_eq]; simp)
      have hy1H : y1 ∈ H := by rw [hP] at hy1; simp only [mem_insert, mem_singleton] at hy1; rcases hy1.2 with rfl | rfl | rfl; exact ha; exact hb; exact hc
      have hy2H : y2 ∈ H := by rw [hP] at hy2; simp only [mem_insert, mem_singleton] at hy2; rcases hy2.2 with rfl | rfl | rfl; exact ha; exact hb; exact hc
      have he12_1 := (hdise y1 hy1H).mp (hdisx y1 hy1.2 hy1.1)
      have he12_2 := (hdise y2 hy2H).mp (hdisx y2 hy2.2 hy2.1)
      rcases (hdise D hDH).mp hxd with rfl | rfl
      · rcases he12_1 with h1 | h1 <;> rcases he12_2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hy12
        · exact h1 ▸ hy1.2
        · exact h2 ▸ hy2.2
        · exact absurd (h1.trans h2.symm) hy12
      · rcases he12_1 with h1 | h1 <;> rcases he12_2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hy12
        · exact h2 ▸ hy2.2
        · exact h1 ▸ hy1.2
        · exact absurd (h1.trans h2.symm) hy12
    rw [hQ] at htQ; simp only [mem_insert, mem_singleton] at htQ
    rcases htQ with hte | hte | hte
    · exact ha'n (hte ▸ htP)
    · exact ha'n (hpar_mem b' (hte ▸ htP) a' ha' hab'.symm)
    · exact ha'n (hpar_mem c' (hte ▸ htP) a' ha' hac'.symm)
  have hP02_disj : Disjoint P0 P2 := hdisj_class P0 P2 A0 B0 C0 hA0 hB0 hC0 rfl hAB0 hAC0 hBC0 A2 B2 C2 hA2 hB2 hC2 rfl hAB2 hAC2 hBC2 (fun h => (mem_sdiff.mp hA2s).2 (mem_union_left _ h))
  have hP12_disj : Disjoint P1 P2 := hdisj_class P1 P2 A1 B1 C1 hA1 hB1 hC1 rfl hAB1 hAC1 hBC1 A2 B2 C2 hA2 hB2 hC2 rfl hAB2 hAC2 hBC2 (fun h => (mem_sdiff.mp hA2s).2 (mem_union_right _ h))
  have hP012_card : (P0 ∪ P1 ∪ P2).card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hP02_disj, hP12_disj⟩), hP01_card, hP2_card]
  obtain ⟨A3, hA3s⟩ := card_pos.mp (by rw [card_sdiff_of_subset (union_subset (union_subset hP0_sub hP1_sub) hP2_sub), hH12, hP012_card]; omega : 0 < (H \ (P0 ∪ P1 ∪ P2)).card)
  have hA3 := (mem_sdiff.mp hA3s).1
  obtain ⟨B3, hB3, C3, hC3, hAB3, hAC3, hBC3, _⟩ := hpar A3 hA3
  let P3 : Spc := {A3, B3, C3}
  have hP3_sub : P3 ⊆ H := fun t ht => by simp only [P3, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl; exact hA3; exact hB3; exact hC3
  have hP3_card : P3.card = 3 := by
    rw [card_insert_of_notMem (by simp [hdisj_ne A3 B3 hA3 hAB3, hdisj_ne A3 C3 hA3 hAC3]),
      card_pair (hdisj_ne B3 C3 hB3 hBC3)]
  have hP03_disj : Disjoint P0 P3 := hdisj_class P0 P3 A0 B0 C0 hA0 hB0 hC0 rfl hAB0 hAC0 hBC0 A3 B3 C3 hA3 hB3 hC3 rfl hAB3 hAC3 hBC3 (fun h => (mem_sdiff.mp hA3s).2 (mem_union_left _ (mem_union_left _ h)))
  have hP13_disj : Disjoint P1 P3 := hdisj_class P1 P3 A1 B1 C1 hA1 hB1 hC1 rfl hAB1 hAC1 hBC1 A3 B3 C3 hA3 hB3 hC3 rfl hAB3 hAC3 hBC3 (fun h => (mem_sdiff.mp hA3s).2 (mem_union_left _ (mem_union_right _ h)))
  have hP23_disj : Disjoint P2 P3 := hdisj_class P2 P3 A2 B2 C2 hA2 hB2 hC2 rfl hAB2 hAC2 hBC2 A3 B3 C3 hA3 hB3 hC3 rfl hAB3 hAC3 hBC3 (fun h => (mem_sdiff.mp hA3s).2 (mem_union_right _ h))
  have hH_part : P0 ∪ P1 ∪ P2 ∪ P3 = H := eq_of_subset_of_card_le
    (union_subset (union_subset (union_subset hP0_sub hP1_sub) hP2_sub) hP3_sub)
    (by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hP03_disj, hP13_disj⟩, hP23_disj⟩), hP012_card, hP3_card, hH12])
  have hP_disj : ∀ (P : Spc) (a b c : Blk), P = {a, b, c} → Disjoint a b → Disjoint a c → Disjoint b c →
      ∀ t1 ∈ P, ∀ t2 ∈ P, t1 ≠ t2 → Disjoint t1 t2 := fun P a b c hP hab hac hbc t1 h1 t2 h2 hne => by
    rw [hP] at h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | exact hab | exact hac | exact hbc | exact hab.symm | exact hac.symm | exact hbc.symm
  exact ⟨hW9, hdegH4, hW_cov, P0, P1, P2, P3, hP0_sub, hP1_sub, hP2_sub, hP3_sub,
    hP0_card, hP1_card, hP2_card, hP3_card, hH_part,
    hP_disj P0 A0 B0 C0 rfl hAB0 hAC0 hBC0,
    hP_disj P1 A1 B1 C1 rfl hAB1 hAC1 hBC1,
    hP_disj P2 A2 B2 C2 rfl hAB2 hAC2 hBC2,
    hP_disj P3 A3 B3 C3 rfl hAB3 hAC3 hBC3⟩

set_option maxHeartbeats 1200000 in
theorem solve_ag23 {T H : Spc} (hT : Packing T) (hT14 : T.card ≤ 14)
    (hHT : H ⊆ T) (hH12 : H.card = 12) (hW_le9 : (H.biUnion id).card ≤ 9) :
    SaturatedRecovery T := by
  set W : Blk := H.biUnion id
  have hH3 : ∀ t ∈ H, t.card = 3 := fun t ht => Packing.size hT t (hHT ht)
  have hHlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    Packing.linear hT a (hHT ha) b (hHT hb)
  have hsubW : ∀ t ∈ H, t ⊆ W := fun t ht w hw => mem_biUnion.mpr ⟨t, ht, hw⟩
  obtain ⟨hW9, hdegH4, hW_cov, P0, P1, P2, P3, hP0_sub, hP1_sub, hP2_sub, hP3_sub,
    hP0_card, hP1_card, hP2_card, hP3_card, hH_part, hP0_disj, hP1_disj, hP2_disj, hP3_disj⟩ :=
    ag23_parallel_classes hT hHT hH12 hW_le9
  -- Helper: if T \ H is 1-colorable (size <= 1, or size 2 and disjoint), T is 5-colorable -> contradicts Packing.noFive!
  have hno5_of_1col : (∀ t1 ∈ T \ H, ∀ t2 ∈ T \ H, t1 ≠ t2 → Disjoint t1 t2) → False := fun hdis => by
    apply Packing.noFive hT
    refine ⟨fun t => if t.1 ∈ P0 then 0 else if t.1 ∈ P1 then 1 else if t.1 ∈ P2 then 2 else if t.1 ∈ P3 then 3 else 4, ?_⟩
    intro a b hab hinter heq
    have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hnd : ¬ Disjoint a.1 b.1 := fun hd => (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd)) hinter
    by_cases ha0 : a.1 ∈ P0 <;> by_cases hb0 : b.1 ∈ P0
    · exact hnd (hP0_disj a.1 ha0 b.1 hb0 hne)
    · simp only [if_pos ha0, if_neg hb0] at heq; split_ifs at heq <;> exact absurd heq (by decide)
    · simp only [if_neg ha0, if_pos hb0] at heq; split_ifs at heq <;> exact absurd heq (by decide)
    · simp only [if_neg ha0, if_neg hb0] at heq
      by_cases ha1 : a.1 ∈ P1 <;> by_cases hb1 : b.1 ∈ P1
      · exact hnd (hP1_disj a.1 ha1 b.1 hb1 hne)
      · simp only [if_pos ha1, if_neg hb1] at heq; split_ifs at heq <;> exact absurd heq (by decide)
      · simp only [if_neg ha1, if_pos hb1] at heq; split_ifs at heq <;> exact absurd heq (by decide)
      · simp only [if_neg ha1, if_neg hb1] at heq
        by_cases ha2 : a.1 ∈ P2 <;> by_cases hb2 : b.1 ∈ P2
        · exact hnd (hP2_disj a.1 ha2 b.1 hb2 hne)
        · simp only [if_pos ha2, if_neg hb2] at heq; split_ifs at heq <;> exact absurd heq (by decide)
        · simp only [if_neg ha2, if_pos hb2] at heq; split_ifs at heq <;> exact absurd heq (by decide)
        · simp only [if_neg ha2, if_neg hb2] at heq
          by_cases ha3 : a.1 ∈ P3 <;> by_cases hb3 : b.1 ∈ P3
          · exact hnd (hP3_disj a.1 ha3 b.1 hb3 hne)
          · simp only [if_pos ha3, if_neg hb3] at heq; exact absurd heq (by decide)
          · simp only [if_neg ha3, if_pos hb3] at heq; exact absurd heq (by decide)
          · have ha_out : a.1 ∈ T \ H := mem_sdiff.mpr ⟨a.2, fun h => by
              rw [← hH_part] at h; simp only [mem_union] at h
              rcases h with ((h | h) | h) | h; exact ha0 h; exact ha1 h; exact ha2 h; exact ha3 h⟩
            have hb_out : b.1 ∈ T \ H := mem_sdiff.mpr ⟨b.2, fun h => by
              rw [← hH_part] at h; simp only [mem_union] at h
              rcases h with ((h | h) | h) | h; exact hb0 h; exact hb1 h; exact hb2 h; exact hb3 h⟩
            exact hnd (hdis a.1 ha_out b.1 hb_out hne)
  -- Therefore (T \ H).card = 2, say {t1, t2}, and (t1 ∩ t2).Nonempty!
  have hTH_le2 : (T \ H).card ≤ 2 := by rw [card_sdiff_of_subset hHT, hH12]; omega
  have hTH_eq2 : (T \ H).card = 2 := by
    by_contra hne
    exact hno5_of_1col fun t1 h1 t2 h2 ht12 => absurd (card_le_one.mp (by omega : (T \ H).card ≤ 1) t1 h1 t2 h2) ht12
  obtain ⟨t1, t2, ht12, hTH_eq⟩ := card_eq_two.mp hTH_eq2
  have ht1s := mem_sdiff.mp (show t1 ∈ T \ H by rw [hTH_eq]; simp)
  have ht2s := mem_sdiff.mp (show t2 ∈ T \ H by rw [hTH_eq]; simp)
  have ht12_meet : (t1 ∩ t2).Nonempty := by
    by_contra hemp
    have hdis : Disjoint t1 t2 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hemp)
    exact hno5_of_1col fun a ha b hb hab => by
      rw [hTH_eq] at ha hb; simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hdis
      · exact hdis.symm
      · exact absurd rfl hab
  -- Every t ∈ T \ H meets W in <= 1 point (since H covers all pairs in W!)
  have hout_le1 : ∀ t ∈ T \ H, (t ∩ W).card ≤ 1 := fun t ht => by
    by_contra hgt; push Not at hgt
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hgt
    obtain ⟨D, hDH, haD, hbD⟩ := hW_cov a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 hab
    have hne : t ≠ D := fun h => (mem_sdiff.mp ht).2 (h ▸ hDH)
    have hsub : ({a, b} : Blk) ⊆ t ∩ D := insert_subset_iff.mpr
      ⟨mem_inter.mpr ⟨(mem_inter.mp ha).1, haD⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hb).1, hbD⟩)⟩
    have hc := (card_le_card hsub).trans (Packing.linear hT t (mem_sdiff.mp ht).1 D (hHT hDH) hne)
    rw [card_pair hab] at hc; omega
  -- So |t1 \ W| >= 2, |t2 \ W| >= 2 inside univ \ W (card 3), and they cover univ \ W (by Packing.full hT)!
  have hU3_card : (univ \ W).card = 3 := by rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW9]
  have ht1_out : 2 ≤ (t1 \ W).card := by
    have := card_sdiff_add_card_inter t1 W; have := hout_le1 t1 (by rw [hTH_eq]; simp); have := Packing.size hT t1 ht1s.1; omega
  have ht2_out : 2 ≤ (t2 \ W).card := by
    have := card_sdiff_add_card_inter t2 W; have := hout_le1 t2 (by rw [hTH_eq]; simp); have := Packing.size hT t2 ht2s.1; omega
  have ht1_sub_U : t1 \ W ⊆ univ \ W := fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩
  have ht2_sub_U : t2 \ W ⊆ univ \ W := fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩
  have hcov_U : univ \ W ⊆ (t1 \ W) ∪ (t2 \ W) := fun v hv => by
    obtain ⟨t, ht⟩ := card_pos.mp (Packing.full hT v)
    have htT := (mem_filter.mp ht).1; have hvt := (mem_filter.mp ht).2
    have htnH : t ∉ H := fun h => (mem_sdiff.mp hv).2 (hsubW t h hvt)
    have htTH : t ∈ T \ H := mem_sdiff.mpr ⟨htT, htnH⟩
    rw [hTH_eq] at htTH; simp only [mem_insert, mem_singleton] at htTH
    rcases htTH with rfl | rfl
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hvt, (mem_sdiff.mp hv).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hvt, (mem_sdiff.mp hv).2⟩)
  have hinter_out : ((t1 \ W) ∩ (t2 \ W)).card = 1 := by
    have hle1 : ((t1 \ W) ∩ (t2 \ W)).card ≤ 1 :=
      (card_le_card (fun v hv => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hv).1).1, (mem_sdiff.mp (mem_inter.mp hv).2).1⟩)).trans
        (Packing.linear hT t1 ht1s.1 t2 ht2s.1 ht12)
    have hu := card_union_add_card_inter (t1 \ W) (t2 \ W)
    have hule3 : ((t1 \ W) ∪ (t2 \ W)).card ≤ 3 := (card_le_card (union_subset ht1_sub_U ht2_sub_U)).trans hU3_card.le
    omega
  have ht1_out2 : (t1 \ W).card = 2 := by
    have hu := card_union_add_card_inter (t1 \ W) (t2 \ W)
    have hule3 : ((t1 \ W) ∪ (t2 \ W)).card ≤ 3 := (card_le_card (union_subset ht1_sub_U ht2_sub_U)).trans hU3_card.le
    omega
  have ht2_out2 : (t2 \ W).card = 2 := by
    have hu := card_union_add_card_inter (t1 \ W) (t2 \ W)
    have hule3 : ((t1 \ W) ∪ (t2 \ W)).card ≤ 3 := (card_le_card (union_subset ht1_sub_U ht2_sub_U)).trans hU3_card.le
    omega
  have ht1_in1 : (t1 ∩ W).card = 1 := by have := card_sdiff_add_card_inter t1 W; have := Packing.size hT t1 ht1s.1; omega
  have ht2_in1 : (t2 ∩ W).card = 1 := by have := card_sdiff_add_card_inter t2 W; have := Packing.size hT t2 ht2s.1; omega
  obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp hinter_out
  obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp ht1_in1
  obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp ht2_in1
  have hu0_1 : u0 ∈ t1 \ W := (mem_inter.mp (hu0_eq ▸ mem_singleton_self u0)).1
  have hu0_2 : u0 ∈ t2 \ W := (mem_inter.mp (hu0_eq ▸ mem_singleton_self u0)).2
  have hw1_in : w1 ∈ t1 ∧ w1 ∈ W := mem_inter.mp (hw1_eq ▸ mem_singleton_self w1)
  have hw2_in : w2 ∈ t2 ∧ w2 ∈ W := mem_inter.mp (hw2_eq ▸ mem_singleton_self w2)
  have h1_u1 : ((t1 \ W).erase u0).card = 1 := by rw [card_erase_of_mem hu0_1, ht1_out2]
  have h2_u2 : ((t2 \ W).erase u0).card = 1 := by rw [card_erase_of_mem hu0_2, ht2_out2]
  obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp h1_u1
  obtain ⟨u2, hu2_eq⟩ := card_eq_one.mp h2_u2
  have hu1_in : u1 ≠ u0 ∧ u1 ∈ t1 \ W := mem_erase.mp (hu1_eq ▸ mem_singleton_self u1)
  have hu2_in : u2 ≠ u0 ∧ u2 ∈ t2 \ W := mem_erase.mp (hu2_eq ▸ mem_singleton_self u2)
  have hu1_nt2 : u1 ∉ t2 := fun h => hu1_in.1 (mem_singleton.mp (hu0_eq ▸ mem_inter.mpr ⟨hu1_in.2, mem_sdiff.mpr ⟨h, (mem_sdiff.mp hu1_in.2).2⟩⟩))
  have hu2_nt1 : u2 ∉ t1 := fun h => hu2_in.1 (mem_singleton.mp (hu0_eq ▸ mem_inter.mpr ⟨mem_sdiff.mpr ⟨h, (mem_sdiff.mp hu2_in.2).2⟩, hu2_in.2⟩))
  have hu12 : u1 ≠ u2 := fun h => hu1_nt2 (h ▸ (mem_sdiff.mp hu2_in.2).1)
  have hu0W : u0 ∉ W := (mem_sdiff.mp hu0_1).2
  have hu1W : u1 ∉ W := (mem_sdiff.mp hu1_in.2).2
  have hu2W : u2 ∉ W := (mem_sdiff.mp hu2_in.2).2
  have ht1_eq : t1 = {w1, u0, u1} := (eq_of_subset_of_card_le (fun v hv => by
    simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl
    exact hw1_in.1; exact (mem_sdiff.mp hu0_1).1; exact (mem_sdiff.mp hu1_in.2).1)
    (by rw [card_insert_of_notMem (by simp [show w1 ≠ u0 from fun h => hu0W (h ▸ hw1_in.2), show w1 ≠ u1 from fun h => hu1W (h ▸ hw1_in.2)]),
      card_pair hu1_in.1.symm, Packing.size hT t1 ht1s.1])).symm
  have ht2_eq : t2 = {w2, u0, u2} := (eq_of_subset_of_card_le (fun v hv => by
    simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl
    exact hw2_in.1; exact (mem_sdiff.mp hu0_2).1; exact (mem_sdiff.mp hu2_in.2).1)
    (by rw [card_insert_of_notMem (by simp [show w2 ≠ u0 from fun h => hu0W (h ▸ hw2_in.2), show w2 ≠ u2 from fun h => hu2W (h ▸ hw2_in.2)]),
      card_pair hu2_in.1.symm, Packing.size hT t2 ht2s.1])).symm
  -- Degrees: d T w >= 4 for w ∈ W, d T u0 = 2, d T u1 = 1, d T u2 = 1!
  have hd_W : ∀ w ∈ W, 4 ≤ d T w := fun w hw => (hdegH4 w hw) ▸ card_le_card (filter_subset_filter _ hHT)
  have hT_split : T = H ∪ {t1, t2} := by rw [← hTH_eq, union_sdiff_of_subset hHT]
  have hd_u0 : d T u0 = 2 := by
    have heq : T.filter (fun t => u0 ∈ t) = {t1, t2} := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨htT, hu0t⟩
        have htnH : t ∉ H := fun h => hu0W (hsubW t h hu0t)
        have h := mem_sdiff.mpr ⟨htT, htnH⟩; rw [hTH_eq] at h; simpa using h
      · rintro (rfl | rfl)
        · exact ⟨ht1s.1, (mem_sdiff.mp hu0_1).1⟩
        · exact ⟨ht2s.1, (mem_sdiff.mp hu0_2).1⟩
    unfold d; rw [heq, card_pair ht12]
  have hd_u1 : d T u1 = 1 := by
    have heq : T.filter (fun t => u1 ∈ t) = {t1} := by
      ext t; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨htT, hu1t⟩
        have htnH : t ∉ H := fun h => hu1W (hsubW t h hu1t)
        have h := mem_sdiff.mpr ⟨htT, htnH⟩; rw [hTH_eq] at h; simp only [mem_insert, mem_singleton] at h
        exact h.resolve_right (fun he => hu1_nt2 (he ▸ hu1t))
      · rintro rfl; exact ⟨ht1s.1, (mem_sdiff.mp hu1_in.2).1⟩
    unfold d; rw [heq, card_singleton]
  have hd_u2 : d T u2 = 1 := by
    have heq : T.filter (fun t => u2 ∈ t) = {t2} := by
      ext t; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨htT, hu2t⟩
        have htnH : t ∉ H := fun h => hu2W (hsubW t h hu2t)
        have h := mem_sdiff.mpr ⟨htT, htnH⟩; rw [hTH_eq] at h; simp only [mem_insert, mem_singleton] at h
        exact h.resolve_left (fun he => hu2_nt1 (he ▸ hu2t))
      · rintro rfl; exact ⟨ht2s.1, (mem_sdiff.mp hu2_in.2).1⟩
    unfold d; rw [heq, card_singleton]
  -- Pick X1 ∈ P1 avoiding w1, X2 ∈ P2 avoiding w2, X3 ∈ P3!
  have hex_avoid : ∀ (P : Spc) (w : Pt), 2 ≤ P.card →
      (∀ t1 ∈ P, ∀ t2 ∈ P, t1 ≠ t2 → Disjoint t1 t2) →
      ∃ X ∈ P, w ∉ X := fun P w hP2 hdis => by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < P.card)
    by_cases hwa : w ∈ a
    · exact ⟨b, hb, fun hwb => disjoint_left.mp (hdis a ha b hb hab) hwa hwb⟩
    · exact ⟨a, ha, hwa⟩
  obtain ⟨X1, hX1P, hw1X1⟩ := hex_avoid P1 w1 (by omega) hP1_disj
  obtain ⟨X2, hX2P, hw2X2⟩ := hex_avoid P2 w2 (by omega) hP2_disj
  obtain ⟨X3, hX3P⟩ := card_pos.mp (by omega : 0 < P3.card)
  have hX1H : X1 ∈ H := hP1_sub hX1P
  have hX2H : X2 ∈ H := hP2_sub hX2P
  have hX3H : X3 ∈ H := hP3_sub hX3P
  have hX1_disj_t1 : Disjoint X1 t1 := disjoint_left.mpr fun v hvX hvt1 => by
    rw [ht1_eq] at hvt1; simp only [mem_insert, mem_singleton] at hvt1
    rcases hvt1 with rfl | rfl | rfl
    · exact hw1X1 hvX
    · exact hu0W (hsubW X1 hX1H hvX)
    · exact hu1W (hsubW X1 hX1H hvX)
  have hX2_disj_t2 : Disjoint X2 t2 := disjoint_left.mpr fun v hvX hvt2 => by
    rw [ht2_eq] at hvt2; simp only [mem_insert, mem_singleton] at hvt2
    rcases hvt2 with rfl | rfl | rfl
    · exact hw2X2 hvX
    · exact hu0W (hsubW X2 hX2H hvX)
    · exact hu2W (hsubW X2 hX2H hvX)
  -- Define the proper 7-coloring c7 : ↑T → Col7!
  -- col 0: P0
  -- col 1: P1.erase X1
  -- col 2: P2.erase X2
  -- col 3: P3.erase X3
  -- col 4: {X1, t1}
  -- col 5: {X2, t2}
  -- col 6: {X3}
  let c7 : ↑T → Col7 := fun t =>
    if t.1 ∈ P0 then 0
    else if t.1 ∈ P1.erase X1 then 1
    else if t.1 ∈ P2.erase X2 then 2
    else if t.1 ∈ P3.erase X3 then 3
    else if t.1 = X1 ∨ t.1 = t1 then 4
    else if t.1 = X2 ∨ t.1 = t2 then 5
    else 6
  have hc7 : ∀ a b : ↑T, a ≠ b → (a.1 ∩ b.1).Nonempty → c7 a ≠ c7 b := fun a b hab hinter heq => by
    have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hnd : ¬ Disjoint a.1 b.1 := fun hd => (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd)) hinter
    have hmem_T : ∀ x : ↑T, x.1 ∈ P0 ∨ x.1 ∈ P1.erase X1 ∨ x.1 ∈ P2.erase X2 ∨ x.1 ∈ P3.erase X3 ∨
        (x.1 = X1 ∨ x.1 = t1) ∨ (x.1 = X2 ∨ x.1 = t2) ∨ x.1 = X3 := fun x => by
      have hx : x.1 ∈ H ∪ {t1, t2} := hT_split ▸ x.2
      rcases mem_union.mp hx with hxH | hx12
      · rw [← hH_part] at hxH; simp only [mem_union] at hxH
        rcases hxH with ((h | h) | h) | h
        · exact Or.inl h
        · by_cases hx1 : x.1 = X1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hx1)))))
          exact Or.inr (Or.inl (mem_erase.mpr ⟨hx1, h⟩))
        · by_cases hx2 : x.1 = X2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hx2))))))
          exact Or.inr (Or.inr (Or.inl (mem_erase.mpr ⟨hx2, h⟩)))
        · by_cases hx3 : x.1 = X3; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx3)))))
          exact Or.inr (Or.inr (Or.inr (Or.inl (mem_erase.mpr ⟨hx3, h⟩))))
      · simp only [mem_insert, mem_singleton] at hx12
        rcases hx12 with h1 | h2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h1)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h2))))))
    have hval : ∀ x : ↑T,
        (c7 x = 0 → x.1 ∈ P0) ∧
        (c7 x = 1 → x.1 ∈ P1.erase X1) ∧
        (c7 x = 2 → x.1 ∈ P2.erase X2) ∧
        (c7 x = 3 → x.1 ∈ P3.erase X3) ∧
        (c7 x = 4 → x.1 = X1 ∨ x.1 = t1) ∧
        (c7 x = 5 → x.1 = X2 ∨ x.1 = t2) ∧
        (c7 x = 6 → x.1 = X3) := fun x => by
      dsimp only [c7]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; split_ifs at h with h0 <;> first | exact h0 | exact absurd h (by decide)
      · intro h; split_ifs at h with h0 h1 <;> first | exact h1 | exact absurd h (by decide)
      · intro h; split_ifs at h with h0 h1 h2 <;> first | exact h2 | exact absurd h (by decide)
      · intro h; split_ifs at h with h0 h1 h2 h3 <;> first | exact h3 | exact absurd h (by decide)
      · intro h; split_ifs at h with h0 h1 h2 h3 h4 <;> first | exact h4 | exact absurd h (by decide)
      · intro h; split_ifs at h with h0 h1 h2 h3 h4 h5 <;> first | exact h5 | exact absurd h (by decide)
      · intro h; split_ifs at h with h0 h1 h2 h3 h4 h5
        all_goals try exact absurd h (by decide)
        rcases hmem_T x with h' | h' | h' | h' | h' | h' | h'
        · exact absurd h' h0
        · exact absurd h' h1
        · exact absurd h' h2
        · exact absurd h' h3
        · exact absurd h' h4
        · exact absurd h' h5
        · exact h'
    have hca_cases : c7 a = 0 ∨ c7 a = 1 ∨ c7 a = 2 ∨ c7 a = 3 ∨ c7 a = 4 ∨ c7 a = 5 ∨ c7 a = 6 := by
      generalize c7 a = k; fin_cases k <;> simp
    rcases hca_cases with hca | hca | hca | hca | hca | hca | hca
    · have hcb : c7 b = 0 := heq.symm.trans hca
      exact hnd (hP0_disj a.1 ((hval a).1 hca) b.1 ((hval b).1 hcb) hne)
    · have hcb : c7 b = 1 := heq.symm.trans hca
      exact hnd (hP1_disj a.1 (mem_of_mem_erase ((hval a).2.1 hca)) b.1 (mem_of_mem_erase ((hval b).2.1 hcb)) hne)
    · have hcb : c7 b = 2 := heq.symm.trans hca
      exact hnd (hP2_disj a.1 (mem_of_mem_erase ((hval a).2.2.1 hca)) b.1 (mem_of_mem_erase ((hval b).2.2.1 hcb)) hne)
    · have hcb : c7 b = 3 := heq.symm.trans hca
      exact hnd (hP3_disj a.1 (mem_of_mem_erase ((hval a).2.2.2.1 hca)) b.1 (mem_of_mem_erase ((hval b).2.2.2.1 hcb)) hne)
    · have hcb : c7 b = 4 := heq.symm.trans hca
      rcases (hval a).2.2.2.2.1 hca with ha' | ha' <;> rcases (hval b).2.2.2.2.1 hcb with hb' | hb'
      · exact hne (ha'.trans hb'.symm)
      · exact hnd (ha' ▸ hb' ▸ hX1_disj_t1)
      · exact hnd (ha' ▸ hb' ▸ hX1_disj_t1.symm)
      · exact hne (ha'.trans hb'.symm)
    · have hcb : c7 b = 5 := heq.symm.trans hca
      rcases (hval a).2.2.2.2.2.1 hca with ha' | ha' <;> rcases (hval b).2.2.2.2.2.1 hcb with hb' | hb'
      · exact hne (ha'.trans hb'.symm)
      · exact hnd (ha' ▸ hb' ▸ hX2_disj_t2)
      · exact hnd (ha' ▸ hb' ▸ hX2_disj_t2.symm)
      · exact hne (ha'.trans hb'.symm)
    · have hcb : c7 b = 6 := heq.symm.trans hca
      exact hne (((hval a).2.2.2.2.2.2 hca).trans ((hval b).2.2.2.2.2.2 hcb).symm)
  -- Helper: which vertices are uncovered in each color!
  have hunc0 : ∀ v, v ∉ W → v ∈ uncV c7 0 := fun v hv => mem_uncV.mpr fun t hct hvt => by
    have ht0 : t.1 ∈ P0 := by
      dsimp only [c7] at hct; split_ifs at hct with h0 <;> first | exact h0 | exact absurd hct (by decide)
    exact hv (hsubW t.1 (hP0_sub ht0) hvt)
  have hunc1 : ∀ v, (v ∈ X1 ∨ v ∉ W) → v ∈ uncV c7 1 := fun v hv => mem_uncV.mpr fun t hct hvt => by
    have ht1 : t.1 ∈ P1.erase X1 := by
      dsimp only [c7] at hct; split_ifs at hct with h0 h1 <;> first | exact h1 | exact absurd hct (by decide)
    rcases hv with hvX | hvnW
    · exact disjoint_left.mp (hP1_disj X1 hX1P t.1 (mem_of_mem_erase ht1) (mem_erase.mp ht1).1.symm) hvX hvt
    · exact hvnW (hsubW t.1 (hP1_sub (mem_of_mem_erase ht1)) hvt)
  have hunc2 : ∀ v, (v ∈ X2 ∨ v ∉ W) → v ∈ uncV c7 2 := fun v hv => mem_uncV.mpr fun t hct hvt => by
    have ht2 : t.1 ∈ P2.erase X2 := by
      dsimp only [c7] at hct; split_ifs at hct with h0 h1 h2 <;> first | exact h2 | exact absurd hct (by decide)
    rcases hv with hvX | hvnW
    · exact disjoint_left.mp (hP2_disj X2 hX2P t.1 (mem_of_mem_erase ht2) (mem_erase.mp ht2).1.symm) hvX hvt
    · exact hvnW (hsubW t.1 (hP2_sub (mem_of_mem_erase ht2)) hvt)
  have hunc3 : ∀ v, (v ∈ X3 ∨ v ∉ W) → v ∈ uncV c7 3 := fun v hv => mem_uncV.mpr fun t hct hvt => by
    have ht3 : t.1 ∈ P3.erase X3 := by
      dsimp only [c7] at hct; split_ifs at hct with h0 h1 h2 h3 <;> first | exact h3 | exact absurd hct (by decide)
    rcases hv with hvX | hvnW
    · exact disjoint_left.mp (hP3_disj X3 hX3P t.1 (mem_of_mem_erase ht3) (mem_erase.mp ht3).1.symm) hvX hvt
    · exact hvnW (hsubW t.1 (hP3_sub (mem_of_mem_erase ht3)) hvt)
  have hunc4 : ∀ v, v ∉ X1 → v ∉ t1 → v ∈ uncV c7 4 := fun v hv1 hvt1 => mem_uncV.mpr fun t hct hvt => by
    have ht4 : t.1 = X1 ∨ t.1 = t1 := by
      dsimp only [c7] at hct; split_ifs at hct with h0 h1 h2 h3 h4 <;> first | exact h4 | exact absurd hct (by decide)
    rcases ht4 with h | h; exact hv1 (h ▸ hvt); exact hvt1 (h ▸ hvt)
  have hunc5 : ∀ v, v ∉ X2 → v ∉ t2 → v ∈ uncV c7 5 := fun v hv2 hvt2 => mem_uncV.mpr fun t hct hvt => by
    have ht5 : t.1 = X2 ∨ t.1 = t2 := by
      dsimp only [c7] at hct; split_ifs at hct with h0 h1 h2 h3 h4 h5 <;> first | exact h5 | exact absurd hct (by decide)
    rcases ht5 with h | h; exact hv2 (h ▸ hvt); exact hvt2 (h ▸ hvt)
  have hunc6 : ∀ v, v ∉ X3 → v ∈ uncV c7 6 := fun v hv3 => mem_uncV.mpr fun t hct hvt => by
    have hneq : t.1 ∉ P0 ∧ t.1 ∉ P1.erase X1 ∧ t.1 ∉ P2.erase X2 ∧ t.1 ∉ P3.erase X3 ∧ ¬(t.1 = X1 ∨ t.1 = t1) ∧ ¬(t.1 = X2 ∨ t.1 = t2) := by
      dsimp only [c7] at hct; split_ifs at hct with h0 h1 h2 h3 h4 h5
      all_goals try exact absurd hct (by decide)
      exact ⟨h0, h1, h2, h3, h4, h5⟩
    have htX3 : t.1 = X3 := by
      have ht : t.1 ∈ H ∪ {t1, t2} := hT_split ▸ t.2
      rcases mem_union.mp ht with htH | ht12
      · rw [← hH_part] at htH; simp only [mem_union] at htH
        rcases htH with ((h | h) | h) | h
        · exact absurd h hneq.1
        · by_cases hx : t.1 = X1; exact absurd (Or.inl hx) hneq.2.2.2.2.1; exact absurd (mem_erase.mpr ⟨hx, h⟩) hneq.2.1
        · by_cases hx : t.1 = X2; exact absurd (Or.inl hx) hneq.2.2.2.2.2; exact absurd (mem_erase.mpr ⟨hx, h⟩) hneq.2.2.1
        · by_cases hx : t.1 = X3; exact hx; exact absurd (mem_erase.mpr ⟨hx, h⟩) hneq.2.2.2.1
      · simp only [mem_insert, mem_singleton] at ht12
        rcases ht12 with h1 | h2; exact absurd (Or.inr h1) hneq.2.2.2.2.1; exact absurd (Or.inr h2) hneq.2.2.2.2.2
    exact hv3 (htX3 ▸ hvt)
  -- Pair-neighborhood facts for u0, u1, u2!
  have hp_u1_u2 : u2 ∈ pNbr T u1 := mem_filter.mpr ⟨mem_univ _, hu12.symm, fun t ht ⟨h1, h2⟩ => by
    have htnH : t ∉ H := fun h => hu1W (hsubW t h h1)
    have h := mem_sdiff.mpr ⟨ht, htnH⟩; rw [hTH_eq] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl; exact hu2_nt1 h2; exact hu1_nt2 h1⟩
  have hp_u1_W : ∀ w ∈ W, w ≠ w1 → w ∈ pNbr T u1 := fun w hw hww1 =>
    mem_filter.mpr ⟨mem_univ _, fun h => hu1W (h ▸ hw), fun t ht ⟨h1, h2⟩ => by
      have htnH : t ∉ H := fun h => hu1W (hsubW t h h1)
      have h := mem_sdiff.mpr ⟨ht, htnH⟩; rw [hTH_eq] at h; simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact hww1 (mem_singleton.mp (hw1_eq ▸ mem_inter.mpr ⟨h2, hw⟩))
      · exact hu1_nt2 h1⟩
  have hp_u2_W : ∀ w ∈ W, w ≠ w2 → w ∈ pNbr T u2 := fun w hw hww2 =>
    mem_filter.mpr ⟨mem_univ _, fun h => hu2W (h ▸ hw), fun t ht ⟨h1, h2⟩ => by
      have htnH : t ∉ H := fun h => hu2W (hsubW t h h1)
      have h := mem_sdiff.mpr ⟨ht, htnH⟩; rw [hTH_eq] at h; simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact hu2_nt1 h1
      · exact hww2 (mem_singleton.mp (hw2_eq ▸ mem_inter.mpr ⟨h2, hw⟩))⟩
  have hp_u0_W : ∀ w ∈ W, w ≠ w1 → w ≠ w2 → w ∈ pNbr T u0 := fun w hw hww1 hww2 =>
    mem_filter.mpr ⟨mem_univ _, fun h => hu0W (h ▸ hw), fun t ht ⟨h1, h2⟩ => by
      have htnH : t ∉ H := fun h => hu0W (hsubW t h h1)
      have h := mem_sdiff.mpr ⟨ht, htnH⟩; rw [hTH_eq] at h; simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact hww1 (mem_singleton.mp (hw1_eq ▸ mem_inter.mpr ⟨h2, hw⟩))
      · exact hww2 (mem_singleton.mp (hw2_eq ▸ mem_inter.mpr ⟨h2, hw⟩))⟩
  -- Pick the explicit vertices in W!
  have hX1_3 : X1.card = 3 := hH3 X1 hX1H
  have hX2_3 : X2.card = 3 := hH3 X2 hX2H
  have hX3_3 : X3.card = 3 := hH3 X3 hX3H
  -- Col 1 (X1): r1, q1, p1 distinct in X1, r1 != w2, q1 != w2 (all != w1 since w1 ∉ X1)
  have hX1_mw2 : 2 ≤ (X1.erase w2).card := by
    by_cases h : w2 ∈ X1; rw [card_erase_of_mem h, hX1_3]; rw [erase_eq_of_notMem h, hX1_3]; omega
  obtain ⟨r1, hr1_e⟩ := card_pos.mp (by omega : 0 < (X1.erase w2).card)
  have hr1_ne_w2 : r1 ≠ w2 := (mem_erase.mp hr1_e).1
  have hr1_X1 : r1 ∈ X1 := (mem_erase.mp hr1_e).2
  have hr1_ne_w1 : r1 ≠ w1 := fun h => hw1X1 (h ▸ hr1_X1)
  obtain ⟨q1, hq1_e⟩ := card_pos.mp (by rw [card_erase_of_mem hr1_e]; omega : 0 < ((X1.erase w2).erase r1).card)
  have hq1_ne_r1 : q1 ≠ r1 := (mem_erase.mp hq1_e).1
  have hq1_ne_w2 : q1 ≠ w2 := (mem_erase.mp (mem_erase.mp hq1_e).2).1
  have hq1_X1 : q1 ∈ X1 := (mem_erase.mp (mem_erase.mp hq1_e).2).2
  obtain ⟨p1, hp1_e⟩ := card_pos.mp (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hq1_ne_r1, hq1_X1⟩), card_erase_of_mem hr1_X1, hX1_3]; omega : 0 < ((X1.erase r1).erase q1).card)
  have hp1_ne_q1 : p1 ≠ q1 := (mem_erase.mp hp1_e).1
  have hp1_ne_r1 : p1 ≠ r1 := (mem_erase.mp (mem_erase.mp hp1_e).2).1
  have hp1_X1 : p1 ∈ X1 := (mem_erase.mp (mem_erase.mp hp1_e).2).2
  have hp1_ne_w1 : p1 ≠ w1 := fun h => hw1X1 (h ▸ hp1_X1)
  -- Col 2 (X2): r2 ∈ X2 \ {w1, r1}, q2 ∈ (X2.erase r2) \ {q1} (all != w2 since w2 ∉ X2)
  have hX2_r2 : 0 < (X2 \ {w1, r1}).card := by
    have h1 := card_sdiff_add_card_inter X2 {w1, r1}
    have h2 : (X2 ∩ {w1, r1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega
  obtain ⟨r2, hr2_s⟩ := card_pos.mp hX2_r2
  have hr2_X2 : r2 ∈ X2 := (mem_sdiff.mp hr2_s).1
  have hr2_ne_w1 : r2 ≠ w1 := fun h => (mem_sdiff.mp hr2_s).2 (by simp [h])
  have hr2_ne_r1 : r2 ≠ r1 := fun h => (mem_sdiff.mp hr2_s).2 (by simp [h])
  have hr2_ne_w2 : r2 ≠ w2 := fun h => hw2X2 (h ▸ hr2_X2)
  have hX2_q2 : 0 < ((X2.erase r2).erase q1).card := by
    have h1 : (X2.erase r2).card = 2 := by rw [card_erase_of_mem hr2_X2, hX2_3]
    by_cases h : q1 ∈ X2.erase r2; rw [card_erase_of_mem h, h1]; decide
    rw [erase_eq_of_notMem h, h1]; decide
  obtain ⟨q2, hq2_e⟩ := card_pos.mp hX2_q2
  have hq2_ne_q1 : q2 ≠ q1 := (mem_erase.mp hq2_e).1
  have hq2_ne_r2 : q2 ≠ r2 := (mem_erase.mp (mem_erase.mp hq2_e).2).1
  have hq2_X2 : q2 ∈ X2 := (mem_erase.mp (mem_erase.mp hq2_e).2).2
  have hq2_ne_w2 : q2 ≠ w2 := fun h => hw2X2 (h ▸ hq2_X2)
  -- Col 3 (X3): p2 ∈ X3 \ {w1, p1}
  have hX3_p2 : 0 < (X3 \ {w1, p1}).card := by
    have h1 := card_sdiff_add_card_inter X3 {w1, p1}
    have h2 : (X3 ∩ {w1, p1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega
  obtain ⟨p2, hp2_s⟩ := card_pos.mp hX3_p2
  have hp2_X3 : p2 ∈ X3 := (mem_sdiff.mp hp2_s).1
  have hp2_ne_w1 : p2 ≠ w1 := fun h => (mem_sdiff.mp hp2_s).2 (by simp [h])
  have hp2_ne_p1 : p2 ≠ p1 := fun h => (mem_sdiff.mp hp2_s).2 (by simp [h])
  -- Col 4 (W \ (X1 ∪ {w1}), card 5): q3 avoiding {w2, q2} (auto != q1 since q1 ∈ X1!)
  have hW4_card : (W \ (X1 ∪ {w1})).card = 5 := by
    have hsub : X1 ∪ {w1} ⊆ W := union_subset (hsubW X1 hX1H) (singleton_subset_iff.mpr hw1_in.2)
    rw [card_sdiff_of_subset hsub, card_union_of_disjoint (disjoint_singleton_right.mpr hw1X1), hW9, hX1_3, card_singleton]
  obtain ⟨q3, hq3_s⟩ := card_pos.mp (by
    have h1 := card_sdiff_add_card_inter (W \ (X1 ∪ {w1})) {w2, q2}
    have h2 : ((W \ (X1 ∪ {w1})) ∩ {w2, q2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((W \ (X1 ∪ {w1})) \ {w2, q2}).card)
  have hq3_W4 := mem_sdiff.mp (mem_sdiff.mp hq3_s).1
  have hq3_W : q3 ∈ W := hq3_W4.1
  have hq3_nX1 : q3 ∉ X1 := fun h => hq3_W4.2 (mem_union_left _ h)
  have hq3_ne_w1 : q3 ≠ w1 := fun h => hq3_W4.2 (mem_union_right _ (mem_singleton.mpr h))
  have hq3_ne_w2 : q3 ≠ w2 := fun h => (mem_sdiff.mp hq3_s).2 (by simp [h])
  have hq3_ne_q2 : q3 ≠ q2 := fun h => (mem_sdiff.mp hq3_s).2 (by simp [h])
  have hq3_ne_q1 : q3 ≠ q1 := fun h => hq3_nX1 (h ▸ hq1_X1)
  -- Col 5 (W \ (X2 ∪ {w2}), card 5): p3 avoiding {w1, p1, p2}
  have hW5_card : (W \ (X2 ∪ {w2})).card = 5 := by
    have hsub : X2 ∪ {w2} ⊆ W := union_subset (hsubW X2 hX2H) (singleton_subset_iff.mpr hw2_in.2)
    rw [card_sdiff_of_subset hsub, card_union_of_disjoint (disjoint_singleton_right.mpr hw2X2), hW9, hX2_3, card_singleton]
  obtain ⟨p3, hp3_s⟩ := card_pos.mp (by
    have h1 := card_sdiff_add_card_inter (W \ (X2 ∪ {w2})) {w1, p1, p2}
    have h2 : ((W \ (X2 ∪ {w2})) ∩ {w1, p1, p2}).card ≤ 3 :=
      (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (by have := card_le_two (a := p1) (b := p2); omega))
    omega : 0 < ((W \ (X2 ∪ {w2})) \ {w1, p1, p2}).card)
  have hp3_W5 := mem_sdiff.mp (mem_sdiff.mp hp3_s).1
  have hp3_W : p3 ∈ W := hp3_W5.1
  have hp3_nX2 : p3 ∉ X2 := fun h => hp3_W5.2 (mem_union_left _ h)
  have hp3_ne_w2 : p3 ≠ w2 := fun h => hp3_W5.2 (mem_union_right _ (mem_singleton.mpr h))
  have hp3_ne_w1 : p3 ≠ w1 := fun h => (mem_sdiff.mp hp3_s).2 (by simp [h])
  have hp3_ne_p1 : p3 ≠ p1 := fun h => (mem_sdiff.mp hp3_s).2 (by simp [h])
  have hp3_ne_p2 : p3 ≠ p2 := fun h => (mem_sdiff.mp hp3_s).2 (by simp [h])
  -- Col 6 (W \ X3, card 6): r3 avoiding {w1, w2, r1, r2}, p4 avoiding {r3, w1, p1, p3} (auto != p2 since p2 ∈ X3!)
  have hW6_card : (W \ X3).card = 6 := by rw [card_sdiff_of_subset (hsubW X3 hX3H), hW9, hX3_3]
  obtain ⟨r3, hr3_s⟩ := card_pos.mp (by
    have h1 := card_sdiff_add_card_inter (W \ X3) {w1, w2, r1, r2}
    have h2 : ((W \ X3) ∩ {w1, w2, r1, r2}).card ≤ 4 :=
      (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (by have := card_le_two (a := r1) (b := r2); omega)) 1))
    omega : 0 < ((W \ X3) \ {w1, w2, r1, r2}).card)
  have hr3_W6 := mem_sdiff.mp (mem_sdiff.mp hr3_s).1
  have hr3_W : r3 ∈ W := hr3_W6.1
  have hr3_nX3 : r3 ∉ X3 := hr3_W6.2
  have hr3_ne_w1 : r3 ≠ w1 := fun h => (mem_sdiff.mp hr3_s).2 (by simp [h])
  have hr3_ne_w2 : r3 ≠ w2 := fun h => (mem_sdiff.mp hr3_s).2 (by simp [h])
  have hr3_ne_r1 : r3 ≠ r1 := fun h => (mem_sdiff.mp hr3_s).2 (by simp [h])
  have hr3_ne_r2 : r3 ≠ r2 := fun h => (mem_sdiff.mp hr3_s).2 (by simp [h])
  obtain ⟨p4, hp4_s⟩ := card_pos.mp (by
    have h1 := card_sdiff_add_card_inter (W \ X3) {r3, w1, p1, p3}
    have h2 : ((W \ X3) ∩ {r3, w1, p1, p3}).card ≤ 4 :=
      (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (by have := card_le_two (a := p1) (b := p3); omega)) 1))
    omega : 0 < ((W \ X3) \ {r3, w1, p1, p3}).card)
  have hp4_W6 := mem_sdiff.mp (mem_sdiff.mp hp4_s).1
  have hp4_W : p4 ∈ W := hp4_W6.1
  have hp4_nX3 : p4 ∉ X3 := hp4_W6.2
  have hp4_ne_r3 : p4 ≠ r3 := fun h => (mem_sdiff.mp hp4_s).2 (by simp [h])
  have hp4_ne_w1 : p4 ≠ w1 := fun h => (mem_sdiff.mp hp4_s).2 (by simp [h])
  have hp4_ne_p1 : p4 ≠ p1 := fun h => (mem_sdiff.mp hp4_s).2 (by simp [h])
  have hp4_ne_p3 : p4 ≠ p3 := fun h => (mem_sdiff.mp hp4_s).2 (by simp [h])
  have hp4_ne_p2 : p4 ≠ p2 := fun h => hp4_nX3 (h ▸ hp2_X3)
  -- Define N11 directly by color (fast, zero nested addEdge simp churn!)
  have hW_ne_u : ∀ w ∈ W, w ≠ u0 ∧ w ≠ u1 ∧ w ≠ u2 := fun w hw =>
    ⟨fun h => hu0W (h ▸ hw), fun h => hu1W (h ▸ hw), fun h => hu2W (h ▸ hw)⟩
  have hpair_mem : ∀ a b : Pt, a ≠ b → b ∈ pNbr T a → ({a, b} : Blk) ∈ PairsLocal (complete T) :=
    fun a b hab hb => (mem_pairs_complete hT hab).mpr (mem_filter.mp hb).2.2
  have hp_disj_pair : ∀ a b c d : Pt, a ≠ c → a ≠ d → b ≠ c → b ≠ d → Disjoint ({a, b} : Blk) {c, d} :=
    fun a b c d hac had hbc hbd => disjoint_left.mpr fun z hz1 hz2 => by
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> first | exact hac rfl | exact had rfl | exact hbc rfl | exact hbd rfl
  have hq3_nt1 : q3 ∉ t1 := fun h => by
    rw [ht1_eq] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h
    · exact hq3_ne_w1 h
    · exact (hW_ne_u q3 hq3_W).1 h
    · exact (hW_ne_u q3 hq3_W).2.1 h
  have hp3_nt2 : p3 ∉ t2 := fun h => by
    rw [ht2_eq] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h
    · exact hp3_ne_w2 h
    · exact (hW_ne_u p3 hp3_W).1 h
    · exact (hW_ne_u p3 hp3_W).2.2 h
  have hr1_W := hsubW X1 hX1H hr1_X1
  have hq1_W := hsubW X1 hX1H hq1_X1
  have hp1_W := hsubW X1 hX1H hp1_X1
  have hr2_W := hsubW X2 hX2H hr2_X2
  have hq2_W := hsubW X2 hX2H hq2_X2
  have hp2_W := hsubW X3 hX3H hp2_X3
  let N11 : Col7 → Spc := fun i =>
    match i with
    | ⟨0, _⟩ => {({u1, u2} : Blk)}
    | ⟨1, _⟩ => {({u0, r1} : Blk), {u2, q1}, {u1, p1}}
    | ⟨2, _⟩ => {({u0, r2} : Blk), {u2, q2}}
    | ⟨3, _⟩ => {({u1, p2} : Blk)}
    | ⟨4, _⟩ => {({u2, q3} : Blk)}
    | ⟨5, _⟩ => {({u1, p3} : Blk)}
    | ⟨6, _⟩ => {({u0, r3} : Blk), {u1, p4}}
  have hN11_sub : ∀ i, N11 i ⊆ PairsLocal (complete T) := by
    intro i; fin_cases i <;> intro e he <;> simp only [N11, mem_insert, mem_singleton] at he
    · rcases he with rfl; exact hpair_mem u1 u2 hu12 hp_u1_u2
    · rcases he with rfl | rfl | rfl
      · exact hpair_mem u0 r1 (hW_ne_u r1 hr1_W).1.symm (hp_u0_W r1 hr1_W hr1_ne_w1 hr1_ne_w2)
      · exact hpair_mem u2 q1 (hW_ne_u q1 hq1_W).2.2.symm (hp_u2_W q1 hq1_W hq1_ne_w2)
      · exact hpair_mem u1 p1 (hW_ne_u p1 hp1_W).2.1.symm (hp_u1_W p1 hp1_W hp1_ne_w1)
    · rcases he with rfl | rfl
      · exact hpair_mem u0 r2 (hW_ne_u r2 hr2_W).1.symm (hp_u0_W r2 hr2_W hr2_ne_w1 hr2_ne_w2)
      · exact hpair_mem u2 q2 (hW_ne_u q2 hq2_W).2.2.symm (hp_u2_W q2 hq2_W hq2_ne_w2)
    · rcases he with rfl; exact hpair_mem u1 p2 (hW_ne_u p2 hp2_W).2.1.symm (hp_u1_W p2 hp2_W hp2_ne_w1)
    · rcases he with rfl; exact hpair_mem u2 q3 (hW_ne_u q3 hq3_W).2.2.symm (hp_u2_W q3 hq3_W hq3_ne_w2)
    · rcases he with rfl; exact hpair_mem u1 p3 (hW_ne_u p3 hp3_W).2.1.symm (hp_u1_W p3 hp3_W hp3_ne_w1)
    · rcases he with rfl | rfl
      · exact hpair_mem u0 r3 (hW_ne_u r3 hr3_W).1.symm (hp_u0_W r3 hr3_W hr3_ne_w1 hr3_ne_w2)
      · exact hpair_mem u1 p4 (hW_ne_u p4 hp4_W).2.1.symm (hp_u1_W p4 hp4_W hp4_ne_w1)
  have hN11_match : ∀ i, ∀ a ∈ N11 i, ∀ b ∈ N11 i, a ≠ b → Disjoint a b := by
    intro i; fin_cases i <;> intro a ha b hb hab <;> simp only [N11, mem_insert, mem_singleton] at ha hb
    · rcases ha with rfl; rcases hb with rfl; exact absurd rfl hab
    · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hp_disj_pair u0 r1 u2 q1 hu2_in.1.symm (hW_ne_u q1 hq1_W).1.symm (hW_ne_u r1 hr1_W).2.2 hq1_ne_r1.symm
      · exact hp_disj_pair u0 r1 u1 p1 hu1_in.1.symm (hW_ne_u p1 hp1_W).1.symm (hW_ne_u r1 hr1_W).2.1 hp1_ne_r1.symm
      · exact (hp_disj_pair u0 r1 u2 q1 hu2_in.1.symm (hW_ne_u q1 hq1_W).1.symm (hW_ne_u r1 hr1_W).2.2 hq1_ne_r1.symm).symm
      · exact absurd rfl hab
      · exact hp_disj_pair u2 q1 u1 p1 hu12.symm (hW_ne_u p1 hp1_W).2.2.symm (hW_ne_u q1 hq1_W).2.1 hp1_ne_q1.symm
      · exact (hp_disj_pair u0 r1 u1 p1 hu1_in.1.symm (hW_ne_u p1 hp1_W).1.symm (hW_ne_u r1 hr1_W).2.1 hp1_ne_r1.symm).symm
      · exact (hp_disj_pair u2 q1 u1 p1 hu12.symm (hW_ne_u p1 hp1_W).2.2.symm (hW_ne_u q1 hq1_W).2.1 hp1_ne_q1.symm).symm
      · exact absurd rfl hab
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hp_disj_pair u0 r2 u2 q2 hu2_in.1.symm (hW_ne_u q2 hq2_W).1.symm (hW_ne_u r2 hr2_W).2.2 hq2_ne_r2.symm
      · exact (hp_disj_pair u0 r2 u2 q2 hu2_in.1.symm (hW_ne_u q2 hq2_W).1.symm (hW_ne_u r2 hr2_W).2.2 hq2_ne_r2.symm).symm
      · exact absurd rfl hab
    · rcases ha with rfl; rcases hb with rfl; exact absurd rfl hab
    · rcases ha with rfl; rcases hb with rfl; exact absurd rfl hab
    · rcases ha with rfl; rcases hb with rfl; exact absurd rfl hab
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hp_disj_pair u0 r3 u1 p4 hu1_in.1.symm (hW_ne_u p4 hp4_W).1.symm (hW_ne_u r3 hr3_W).2.1 hp4_ne_r3.symm
      · exact (hp_disj_pair u0 r3 u1 p4 hu1_in.1.symm (hW_ne_u p4 hp4_W).1.symm (hW_ne_u r3 hr3_W).2.1 hp4_ne_r3.symm).symm
      · exact absurd rfl hab
  have hN11_avoid : ∀ A : ↑T, ∀ e ∈ N11 (c7 A), Disjoint A.1 e := fun A e he => by
    have hdisj_pair : ∀ a b, a ∈ uncV c7 (c7 A) → b ∈ uncV c7 (c7 A) → Disjoint A.1 ({a, b} : Blk) :=
      fun a b ha hb => disjoint_right.mpr fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_uncV.mp ha A rfl
        · exact mem_uncV.mp hb A rfl
    generalize hci : c7 A = ci at he
    have hA_unc : ∀ v, v ∈ uncV c7 ci → v ∈ uncV c7 (c7 A) := fun v hv => hci ▸ hv
    fin_cases ci <;> simp only [N11, mem_insert, mem_singleton] at he
    · rcases he with rfl; exact hdisj_pair _ _ (hA_unc _ (hunc0 u1 hu1W)) (hA_unc _ (hunc0 u2 hu2W))
    · rcases he with rfl | rfl | rfl
      · exact hdisj_pair _ _ (hA_unc _ (hunc1 u0 (Or.inr hu0W))) (hA_unc _ (hunc1 r1 (Or.inl hr1_X1)))
      · exact hdisj_pair _ _ (hA_unc _ (hunc1 u2 (Or.inr hu2W))) (hA_unc _ (hunc1 q1 (Or.inl hq1_X1)))
      · exact hdisj_pair _ _ (hA_unc _ (hunc1 u1 (Or.inr hu1W))) (hA_unc _ (hunc1 p1 (Or.inl hp1_X1)))
    · rcases he with rfl | rfl
      · exact hdisj_pair _ _ (hA_unc _ (hunc2 u0 (Or.inr hu0W))) (hA_unc _ (hunc2 r2 (Or.inl hr2_X2)))
      · exact hdisj_pair _ _ (hA_unc _ (hunc2 u2 (Or.inr hu2W))) (hA_unc _ (hunc2 q2 (Or.inl hq2_X2)))
    · rcases he with rfl
      exact hdisj_pair _ _ (hA_unc _ (hunc3 u1 (Or.inr hu1W))) (hA_unc _ (hunc3 p2 (Or.inl hp2_X3)))
    · rcases he with rfl
      exact hdisj_pair _ _ (hA_unc _ (hunc4 u2 (fun h => hu2W (hsubW X1 hX1H h)) hu2_nt1)) (hA_unc _ (hunc4 q3 hq3_nX1 hq3_nt1))
    · rcases he with rfl
      exact hdisj_pair _ _ (hA_unc _ (hunc5 u1 (fun h => hu1W (hsubW X2 hX2H h)) hu1_nt2)) (hA_unc _ (hunc5 p3 hp3_nX2 hp3_nt2))
    · rcases he with rfl | rfl
      · exact hdisj_pair _ _ (hA_unc _ (hunc6 u0 (fun h => hu0W (hsubW X3 hX3H h)))) (hA_unc _ (hunc6 r3 hr3_nX3))
      · exact hdisj_pair _ _ (hA_unc _ (hunc6 u1 (fun h => hu1W (hsubW X3 hX3H h)))) (hA_unc _ (hunc6 p4 hp4_nX3))
  have hN11_disj : ∀ i j, i ≠ j → Disjoint (N11 i) (N11 j) := by
    have hpe : ∀ u w1 w2, w1 ∈ W → w2 ∈ W → u ∉ W → w1 ≠ w2 → ({u, w1} : Blk) ≠ {u, w2} :=
      fun u w1 w2 h1 h2 hu h12 => pair_ne_left_eq (fun h => hu (h ▸ h1)) h12 (fun h => hu (h ▸ h2))
    have hpu : ∀ a b w1 w2, w1 ∈ W → w2 ∈ W → a ∉ W → b ∉ W → a ≠ b → ({a, w1} : Blk) ≠ {b, w2} :=
      fun a b w1 w2 _ h2 ha _ hab heq => by
        have ha_in : a ∈ ({b, w2} : Blk) := heq ▸ (by simp)
        simp only [mem_insert, mem_singleton] at ha_in
        rcases ha_in with rfl | rfl; exact hab rfl; exact ha h2
    have hp12 : ∀ a w, w ∈ W → a ∉ W → ({u1, u2} : Blk) ≠ {a, w} := fun a w hw _ heq => by
      have hw_in : w ∈ ({u1, u2} : Blk) := heq ▸ (by simp)
      simp only [mem_insert, mem_singleton] at hw_in
      rcases hw_in with rfl | rfl; exact hu1W hw; exact hu2W hw
    have hdisj_sym : ∀ i j : Col7, i.1 < j.1 → Disjoint (N11 i) (N11 j) := by
      intro i j hij
      rw [disjoint_left]; intro e hei hej
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp only [N11, mem_insert, mem_singleton] at hei hej
      · rcases hei with rfl; rcases hej with h | h | h
        · exact hp12 u0 r1 hr1_W hu0W h
        · exact hp12 u2 q1 hq1_W hu2W h
        · exact hp12 u1 p1 hp1_W hu1W h
      · rcases hei with rfl; rcases hej with h | h
        · exact hp12 u0 r2 hr2_W hu0W h
        · exact hp12 u2 q2 hq2_W hu2W h
      · rcases hei with rfl; exact hp12 u1 p2 hp2_W hu1W hej
      · rcases hei with rfl; exact hp12 u2 q3 hq3_W hu2W hej
      · rcases hei with rfl; exact hp12 u1 p3 hp3_W hu1W hej
      · rcases hei with rfl; rcases hej with h | h
        · exact hp12 u0 r3 hr3_W hu0W h
        · exact hp12 u1 p4 hp4_W hu1W h
      · rcases hei with rfl | rfl | rfl <;> rcases hej with h | h
        · exact hpe u0 r1 r2 hr1_W hr2_W hu0W hr2_ne_r1.symm h
        · exact hpu u0 u2 r1 q2 hr1_W hq2_W hu0W hu2W hu2_in.1.symm h
        · exact hpu u2 u0 q1 r2 hq1_W hr2_W hu2W hu0W hu2_in.1 h
        · exact hpe u2 q1 q2 hq1_W hq2_W hu2W hq2_ne_q1.symm h
        · exact hpu u1 u0 p1 r2 hp1_W hr2_W hu1W hu0W hu1_in.1 h
        · exact hpu u1 u2 p1 q2 hp1_W hq2_W hu1W hu2W hu12 h
      · rcases hei with rfl | rfl | rfl
        · exact hpu u0 u1 r1 p2 hr1_W hp2_W hu0W hu1W hu1_in.1.symm hej
        · exact hpu u2 u1 q1 p2 hq1_W hp2_W hu2W hu1W hu12.symm hej
        · exact hpe u1 p1 p2 hp1_W hp2_W hu1W hp2_ne_p1.symm hej
      · rcases hei with rfl | rfl | rfl
        · exact hpu u0 u2 r1 q3 hr1_W hq3_W hu0W hu2W hu2_in.1.symm hej
        · exact hpe u2 q1 q3 hq1_W hq3_W hu2W hq3_ne_q1.symm hej
        · exact hpu u1 u2 p1 q3 hp1_W hq3_W hu1W hu2W hu12 hej
      · rcases hei with rfl | rfl | rfl
        · exact hpu u0 u1 r1 p3 hr1_W hp3_W hu0W hu1W hu1_in.1.symm hej
        · exact hpu u2 u1 q1 p3 hq1_W hp3_W hu2W hu1W hu12.symm hej
        · exact hpe u1 p1 p3 hp1_W hp3_W hu1W hp3_ne_p1.symm hej
      · rcases hei with rfl | rfl | rfl <;> rcases hej with h | h
        · exact hpe u0 r1 r3 hr1_W hr3_W hu0W hr3_ne_r1.symm h
        · exact hpu u0 u1 r1 p4 hr1_W hp4_W hu0W hu1W hu1_in.1.symm h
        · exact hpu u2 u0 q1 r3 hq1_W hr3_W hu2W hu0W hu2_in.1 h
        · exact hpu u2 u1 q1 p4 hq1_W hp4_W hu2W hu1W hu12.symm h
        · exact hpu u1 u0 p1 r3 hp1_W hr3_W hu1W hu0W hu1_in.1 h
        · exact hpe u1 p1 p4 hp1_W hp4_W hu1W hp4_ne_p1.symm h
      · rcases hei with rfl | rfl
        · exact hpu u0 u1 r2 p2 hr2_W hp2_W hu0W hu1W hu1_in.1.symm hej
        · exact hpu u2 u1 q2 p2 hq2_W hp2_W hu2W hu1W hu12.symm hej
      · rcases hei with rfl | rfl
        · exact hpu u0 u2 r2 q3 hr2_W hq3_W hu0W hu2W hu2_in.1.symm hej
        · exact hpe u2 q2 q3 hq2_W hq3_W hu2W hq3_ne_q2.symm hej
      · rcases hei with rfl | rfl
        · exact hpu u0 u1 r2 p3 hr2_W hp3_W hu0W hu1W hu1_in.1.symm hej
        · exact hpu u2 u1 q2 p3 hq2_W hp3_W hu2W hu1W hu12.symm hej
      · rcases hei with rfl | rfl <;> rcases hej with h | h
        · exact hpe u0 r2 r3 hr2_W hr3_W hu0W hr3_ne_r2.symm h
        · exact hpu u0 u1 r2 p4 hr2_W hp4_W hu0W hu1W hu1_in.1.symm h
        · exact hpu u2 u0 q2 r3 hq2_W hr3_W hu2W hu0W hu2_in.1 h
        · exact hpu u2 u1 q2 p4 hq2_W hp4_W hu2W hu1W hu12.symm h
      · rcases hei with rfl; exact hpu u1 u2 p2 q3 hp2_W hq3_W hu1W hu2W hu12 hej
      · rcases hei with rfl; exact hpe u1 p2 p3 hp2_W hp3_W hu1W hp3_ne_p2.symm hej
      · rcases hei with rfl; rcases hej with h | h
        · exact hpu u1 u0 p2 r3 hp2_W hr3_W hu1W hu0W hu1_in.1 h
        · exact hpe u1 p2 p4 hp2_W hp4_W hu1W hp4_ne_p2.symm h
      · rcases hei with rfl; exact hpu u2 u1 q3 p3 hq3_W hp3_W hu2W hu1W hu12.symm hej
      · rcases hei with rfl; rcases hej with h | h
        · exact hpu u2 u0 q3 r3 hq3_W hr3_W hu2W hu0W hu2_in.1 h
        · exact hpu u2 u1 q3 p4 hq3_W hp4_W hu2W hu1W hu12.symm h
      · rcases hei with rfl; rcases hej with h | h
        · exact hpu u1 u0 p3 r3 hp3_W hr3_W hu1W hu0W hu1_in.1 h
        · exact hpe u1 p3 p4 hp3_W hp4_W hu1W hp4_ne_p3.symm h
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hdisj_sym i j hlt
    · exact (hdisj_sym j i hgt).symm
  have hN11 : Compat7 T c7 N11 := ⟨hN11_sub, hN11_match, hN11_avoid, hN11_disj⟩
  have hmem_used : ∀ (i : Col7) (e : Blk), e ∈ N11 i → e ∈ usedEdges N11 :=
    fun i e he => mem_biUnion.mpr ⟨i, mem_univ i, he⟩
  -- Check degrees of u0 (3), u1 (5), u2 (4) in N11!
  have hdeg_u0 : 3 ≤ degN N11 u0 := by
    have hsub : ({({u0, r1} : Blk), {u0, r2}, {u0, r3}} : Spc) ⊆ (usedEdges N11).filter fun e => u0 ∈ e := fun e he => by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hmem_used 1 _ (by simp [N11]), by simp⟩
      · exact mem_filter.mpr ⟨hmem_used 2 _ (by simp [N11]), by simp⟩
      · exact mem_filter.mpr ⟨hmem_used 6 _ (by simp [N11]), by simp⟩
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [pair_ne_left_eq (hW_ne_u r1 hr1_W).1.symm hr2_ne_r1.symm (hW_ne_u r2 hr2_W).1.symm,
      pair_ne_left_eq (hW_ne_u r1 hr1_W).1.symm hr3_ne_r1.symm (hW_ne_u r3 hr3_W).1.symm]),
      card_pair (pair_ne_left_eq (hW_ne_u r2 hr2_W).1.symm hr3_ne_r2.symm (hW_ne_u r3 hr3_W).1.symm)] at hc
    exact hc
  have hdeg_u1 : 5 ≤ degN N11 u1 := by
    have hsub : ({({u1, u2} : Blk), {u1, p1}, {u1, p2}, {u1, p3}, {u1, p4}} : Spc) ⊆ (usedEdges N11).filter fun e => u1 ∈ e := fun e he => by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hmem_used 0 _ (by simp [N11]), by simp⟩
      · exact mem_filter.mpr ⟨hmem_used 1 _ (by simp [N11]), by simp⟩
      · exact mem_filter.mpr ⟨hmem_used 3 _ (by simp [N11]), by simp⟩
      · exact mem_filter.mpr ⟨hmem_used 5 _ (by simp [N11]), by simp⟩
      · exact mem_filter.mpr ⟨hmem_used 6 _ (by simp [N11]), by simp⟩
    have hc := card_le_card hsub
    have hne : ∀ a b, a ≠ u1 → b ≠ u1 → a ≠ b → ({u1, a} : Blk) ≠ {u1, b} := fun a b ha hb hab =>
      pair_ne_left_eq ha.symm hab hb.symm
    rw [card_insert_of_notMem (by simp [hne u2 p1 hu12.symm (hW_ne_u p1 hp1_W).2.1 (hW_ne_u p1 hp1_W).2.2.symm,
        hne u2 p2 hu12.symm (hW_ne_u p2 hp2_W).2.1 (hW_ne_u p2 hp2_W).2.2.symm,
        hne u2 p3 hu12.symm (hW_ne_u p3 hp3_W).2.1 (hW_ne_u p3 hp3_W).2.2.symm,
        hne u2 p4 hu12.symm (hW_ne_u p4 hp4_W).2.1 (hW_ne_u p4 hp4_W).2.2.symm]),
      card_insert_of_notMem (by simp [hne p1 p2 (hW_ne_u p1 hp1_W).2.1 (hW_ne_u p2 hp2_W).2.1 hp2_ne_p1.symm,
        hne p1 p3 (hW_ne_u p1 hp1_W).2.1 (hW_ne_u p3 hp3_W).2.1 hp3_ne_p1.symm,
        hne p1 p4 (hW_ne_u p1 hp1_W).2.1 (hW_ne_u p4 hp4_W).2.1 hp4_ne_p1.symm]),
      card_insert_of_notMem (by simp [hne p2 p3 (hW_ne_u p2 hp2_W).2.1 (hW_ne_u p3 hp3_W).2.1 hp3_ne_p2.symm,
        hne p2 p4 (hW_ne_u p2 hp2_W).2.1 (hW_ne_u p4 hp4_W).2.1 hp4_ne_p2.symm]),
      card_pair (hne p3 p4 (hW_ne_u p3 hp3_W).2.1 (hW_ne_u p4 hp4_W).2.1 hp4_ne_p3.symm)] at hc
    exact hc
  have hdeg_u2 : 4 ≤ degN N11 u2 := by
    have hsub : ({({u1, u2} : Blk), {u2, q1}, {u2, q2}, {u2, q3}} : Spc) ⊆ (usedEdges N11).filter fun e => u2 ∈ e := fun e he => by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hmem_used 0 _ (by simp [N11]), by simp⟩
      · exact mem_filter.mpr ⟨hmem_used 1 _ (by simp [N11]), by simp⟩
      · exact mem_filter.mpr ⟨hmem_used 2 _ (by simp [N11]), by simp⟩
      · exact mem_filter.mpr ⟨hmem_used 4 _ (by simp [N11]), by simp⟩
    have hc := card_le_card hsub
    have hne : ∀ a b, a ≠ u2 → b ≠ u2 → a ≠ b → ({u2, a} : Blk) ≠ {u2, b} := fun a b ha hb hab =>
      pair_ne_left_eq ha.symm hab hb.symm
    have h12q : ∀ q, q ∈ W → ({u1, u2} : Blk) ≠ {u2, q} := fun q hq => by
      rw [E19K7Core.pair_comm u1 u2]; exact hne u1 q hu12 (hW_ne_u q hq).2.2 (hW_ne_u q hq).2.1.symm
    rw [card_insert_of_notMem (by simp [h12q q1 hq1_W, h12q q2 hq2_W, h12q q3 hq3_W]),
      card_insert_of_notMem (by simp [hne q1 q2 (hW_ne_u q1 hq1_W).2.2 (hW_ne_u q2 hq2_W).2.2 hq2_ne_q1.symm,
        hne q1 q3 (hW_ne_u q1 hq1_W).2.2 (hW_ne_u q3 hq3_W).2.2 hq3_ne_q1.symm]),
      card_pair (hne q2 q3 (hW_ne_u q2 hq2_W).2.2 (hW_ne_u q3 hq3_W).2.2 hq3_ne_q2.symm)] at hc
    exact hc
  -- Every vertex except u2 has dE <= 4, and u2 has dE <= 5 -> Tight E 5 ⊆ {u2} -> SaturatedRecovery T!
  have hmem_all : ∀ v : Pt, v ∈ W ∨ v = u0 ∨ v = u1 ∨ v = u2 := fun v => by
    by_cases hvW : v ∈ W; exact Or.inl hvW
    have hvU := hcov_U (mem_sdiff.mpr ⟨mem_univ v, hvW⟩)
    rcases mem_union.mp hvU with hv1 | hv2
    · by_cases h0 : v = u0; exact Or.inr (Or.inl h0)
      exact Or.inr (Or.inr (Or.inl (mem_singleton.mp (hu1_eq ▸ mem_erase.mpr ⟨h0, hv1⟩))))
    · by_cases h0 : v = u0; exact Or.inr (Or.inl h0)
      exact Or.inr (Or.inr (Or.inr (mem_singleton.mp (hu2_eq ▸ mem_erase.mpr ⟨h0, hv2⟩))))
  refine recovery_of_hard_star hT hc7 hN11 ?_ ?_ u2 ?_
  · intro v hv1
    rcases hmem_all v with hvW | rfl | rfl | rfl
    · have := hd_W v hvW; omega
    · omega
    · omega
    · exact hdeg_u2
  · intro v hv2
    rcases hmem_all v with hvW | rfl | rfl | rfl
    · have := hd_W v hvW; omega
    · omega
    · omega
    · omega
  · intro a b hab _ _ ha5 _ _
    have hU_sub : usedEdges N11 ⊆ PairsLocal (complete T) := fun e he => by
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hN11.sub i hi
    have hsplit : d (PairsLocal (complete T) \ usedEdges N11) a + degN N11 a = d (PairsLocal (complete T)) a := by
      have hsub := filter_subset_filter (fun e : Blk => a ∈ e) hU_sub
      have h := card_sdiff_add_card_eq_card hsub
      have heq : ((PairsLocal (complete T)).filter fun e => a ∈ e) \ ((usedEdges N11).filter fun e => a ∈ e) =
          (PairsLocal (complete T) \ usedEdges N11).filter fun e => a ∈ e := by
        ext e; simp only [mem_sdiff, mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, fun hu => h3 ⟨hu, h2⟩⟩, h2⟩,
          fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, fun ⟨hu, _⟩ => h3 hu⟩⟩
      rw [heq] at h; exact h
    have hpd := pair_deg_complete hT a
    rcases hmem_all a with haW | rfl | rfl | rfl
    · have := hd_W a haW; omega
    · omega
    · omega
    · exact Or.inl rfl


end E19Ag23

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro T hT _ _ _ _ _ h13 ⟨H, hHT, hH12, hHu9⟩
  exact E19Ag23.solve_ag23 hT (by omega) hHT hH12 hHu9
