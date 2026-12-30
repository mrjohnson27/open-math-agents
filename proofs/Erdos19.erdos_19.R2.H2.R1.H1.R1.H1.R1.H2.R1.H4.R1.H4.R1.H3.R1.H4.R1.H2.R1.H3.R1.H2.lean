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

/-- Proper list-edge-coloring of K4 with free-color sets of sizes (6, 5, 5, 5) in Fin 7. -/
lemma list_edge_color_K4 {Fx F1 F2 F3 : Finset Col7}
    (hFx : Fx.card = 6) (hF1 : F1.card = 5) (hF2 : F2.card = 5) (hF3 : F3.card = 5) :
    ∃ c12 c13 c23 cx1 cx2 cx3 : Col7,
      c12 ∈ F1 ∩ F2 ∧ c13 ∈ F1 ∩ F3 ∧ c23 ∈ F2 ∩ F3 ∧
      cx1 ∈ Fx ∩ F1 ∧ cx2 ∈ Fx ∩ F2 ∧ cx3 ∈ Fx ∩ F3 ∧
      cx1 ≠ cx2 ∧ cx1 ≠ cx3 ∧ cx2 ≠ cx3 ∧
      cx1 ≠ c12 ∧ cx1 ≠ c13 ∧ c12 ≠ c13 ∧
      cx2 ≠ c12 ∧ cx2 ≠ c23 ∧ c12 ≠ c23 ∧
      cx3 ≠ c13 ∧ cx3 ≠ c23 ∧ c13 ≠ c23 := by
  have h12 : 3 ≤ (F1 ∩ F2).card := by have := inter_card_ge_of_univ7 (A := F1) (B := F2); omega
  have h13 : 3 ≤ (F1 ∩ F3).card := by have := inter_card_ge_of_univ7 (A := F1) (B := F3); omega
  have h23 : 3 ≤ (F2 ∩ F3).card := by have := inter_card_ge_of_univ7 (A := F2) (B := F3); omega
  have hx1 : 4 ≤ (Fx ∩ F1).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := F1); omega
  have hx2 : 4 ≤ (Fx ∩ F2).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := F2); omega
  have hx3 : 4 ≤ (Fx ∩ F3).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := F3); omega
  have ha_ex : (univ \ Fx).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨a, ha⟩ := ha_ex
  have haFx : a ∉ Fx := (mem_sdiff.mp ha).2
  have hFx_eq : ∀ u : Col7, u ≠ a → u ∈ Fx := fun u hua => by
    by_contra hu
    have hsub : ({a, u} : Finset Col7) ⊆ univ \ Fx := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ha
      · exact mem_sdiff.mpr ⟨mem_univ _, hu⟩
    have h2 := card_le_card hsub; rw [card_pair hua.symm, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin] at h2
    omega
  -- Helper when a in Fi cap Fj (symmetrized by explicit branch)
  have solve_with_a : ∀ {A B C : Finset Col7},
      A.card = 5 → B.card = 5 → C.card = 5 → a ∈ A → a ∈ B →
      ∃ cab cac cbc cxa cxb cxc : Col7,
        cab ∈ A ∩ B ∧ cac ∈ A ∩ C ∧ cbc ∈ B ∩ C ∧
        cxa ∈ Fx ∩ A ∧ cxb ∈ Fx ∩ B ∧ cxc ∈ Fx ∩ C ∧
        cxa ≠ cxb ∧ cxa ≠ cxc ∧ cxb ≠ cxc ∧
        cxa ≠ cab ∧ cxa ≠ cac ∧ cab ≠ cac ∧
        cxb ≠ cab ∧ cxb ≠ cbc ∧ cab ≠ cbc ∧
        cxc ≠ cac ∧ cxc ≠ cbc ∧ cac ≠ cbc := by
    intro A B C hA hB hC haA haB
    have hAC : 3 ≤ (A ∩ C).card := by have := inter_card_ge_of_univ7 (A := A) (B := C); omega
    have hBC : 3 ≤ (B ∩ C).card := by have := inter_card_ge_of_univ7 (A := B) (B := C); omega
    have hxA : 4 ≤ (Fx ∩ A).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := A); omega
    have hxB : 4 ≤ (Fx ∩ B).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := B); omega
    have hxC : 4 ≤ (Fx ∩ C).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := C); omega
    obtain ⟨cac, hcac⟩ := card_pos.mp (by
      have := pred_card_le_card_erase (s := A ∩ C) (a := a); omega : 0 < ((A ∩ C).erase a).card)
    have hcac_ne : cac ≠ a := (mem_erase.mp hcac).1
    have hcac_in : cac ∈ A ∩ C := mem_of_mem_erase hcac
    obtain ⟨cbc, hcbc⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (B ∩ C) {a, cac}
      have h2 : ((B ∩ C) ∩ {a, cac}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((B ∩ C) \ {a, cac}).card)
    have hcbc_in : cbc ∈ B ∩ C := (mem_sdiff.mp hcbc).1
    have hcbc_ne_a : cbc ≠ a := fun h => (mem_sdiff.mp hcbc).2 (by simp [h])
    have hcbc_ne_ac : cbc ≠ cac := fun h => (mem_sdiff.mp hcbc).2 (by simp [h])
    obtain ⟨cxc, hcxc⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ C) {cac, cbc}
      have h2 : ((Fx ∩ C) ∩ {cac, cbc}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((Fx ∩ C) \ {cac, cbc}).card)
    have hcxc_in : cxc ∈ Fx ∩ C := (mem_sdiff.mp hcxc).1
    have hcxc_ne_ac : cxc ≠ cac := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    have hcxc_ne_bc : cxc ≠ cbc := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    obtain ⟨cxb, hcxb⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ B) {cbc, cxc}
      have h2 : ((Fx ∩ B) ∩ {cbc, cxc}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((Fx ∩ B) \ {cbc, cxc}).card)
    have hcxb_in : cxb ∈ Fx ∩ B := (mem_sdiff.mp hcxb).1
    have hcxb_ne_bc : cxb ≠ cbc := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
    have hcxb_ne_xc : cxb ≠ cxc := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
    have hcxb_ne_a : cxb ≠ a := fun h => haFx (h ▸ (mem_inter.mp hcxb_in).1)
    obtain ⟨cxa, hcxa⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ A) {cac, cxb, cxc}
      have h2 : ((Fx ∩ A) ∩ {cac, cxb, cxc}).card ≤ 3 :=
        (card_le_card inter_subset_right).trans (card_insert_le _ _ |>.trans (Nat.add_le_add_right card_le_two 1))
      omega : 0 < ((Fx ∩ A) \ {cac, cxb, cxc}).card)
    have hcxa_in : cxa ∈ Fx ∩ A := (mem_sdiff.mp hcxa).1
    have hcxa_ne_ac : cxa ≠ cac := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
    have hcxa_ne_xb : cxa ≠ cxb := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
    have hcxa_ne_xc : cxa ≠ cxc := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
    have hcxa_ne_a : cxa ≠ a := fun h => haFx (h ▸ (mem_inter.mp hcxa_in).1)
    exact ⟨a, cac, cbc, cxa, cxb, cxc, mem_inter.mpr ⟨haA, haB⟩, hcac_in, hcbc_in,
      hcxa_in, hcxb_in, hcxc_in, hcxa_ne_xb, hcxa_ne_xc, hcxb_ne_xc,
      hcxa_ne_a, hcxa_ne_ac, hcac_ne.symm, hcxb_ne_a, hcxb_ne_bc, hcbc_ne_a.symm,
      hcxc_ne_ac, hcxc_ne_bc, hcbc_ne_ac.symm⟩
  -- Helper when a not in B and a not in C
  have solve_without_a : ∀ {A B C : Finset Col7},
      A.card = 5 → B.card = 5 → C.card = 5 → a ∉ B → a ∉ C →
      ∃ cab cac cbc cxa cxb cxc : Col7,
        cab ∈ A ∩ B ∧ cac ∈ A ∩ C ∧ cbc ∈ B ∩ C ∧
        cxa ∈ Fx ∩ A ∧ cxb ∈ Fx ∩ B ∧ cxc ∈ Fx ∩ C ∧
        cxa ≠ cxb ∧ cxa ≠ cxc ∧ cxb ≠ cxc ∧
        cxa ≠ cab ∧ cxa ≠ cac ∧ cab ≠ cac ∧
        cxb ≠ cab ∧ cxb ≠ cbc ∧ cab ≠ cbc ∧
        cxc ≠ cac ∧ cxc ≠ cbc ∧ cac ≠ cbc := by
    intro A B C hA hB hC haB haC
    have hAB : 3 ≤ (A ∩ B).card := by have := inter_card_ge_of_univ7 (A := A) (B := B); omega
    have hAC : 3 ≤ (A ∩ C).card := by have := inter_card_ge_of_univ7 (A := A) (B := C); omega
    have hBC : 3 ≤ (B ∩ C).card := by have := inter_card_ge_of_univ7 (A := B) (B := C); omega
    have hxA : 4 ≤ (Fx ∩ A).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := A); omega
    have hBsub : B ⊆ Fx := fun u hu => hFx_eq u fun h => haB (h ▸ hu)
    have hCsub : C ⊆ Fx := fun u hu => hFx_eq u fun h => haC (h ▸ hu)
    have hxB : (Fx ∩ B).card = 5 := by rw [inter_eq_right.mpr hBsub, hB]
    have hxC : (Fx ∩ C).card = 5 := by rw [inter_eq_right.mpr hCsub, hC]
    obtain ⟨cab, hcab⟩ := card_pos.mp (by omega : 0 < (A ∩ B).card)
    obtain ⟨cac, hcac⟩ := card_pos.mp (by
      have := pred_card_le_card_erase (s := A ∩ C) (a := cab); omega : 0 < ((A ∩ C).erase cab).card)
    have hcac_ne : cac ≠ cab := (mem_erase.mp hcac).1
    have hcac_in : cac ∈ A ∩ C := mem_of_mem_erase hcac
    obtain ⟨cbc, hcbc⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (B ∩ C) {cab, cac}
      have h2 : ((B ∩ C) ∩ {cab, cac}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((B ∩ C) \ {cab, cac}).card)
    have hcbc_in : cbc ∈ B ∩ C := (mem_sdiff.mp hcbc).1
    have hcbc_ne_ab : cbc ≠ cab := fun h => (mem_sdiff.mp hcbc).2 (by simp [h])
    have hcbc_ne_ac : cbc ≠ cac := fun h => (mem_sdiff.mp hcbc).2 (by simp [h])
    obtain ⟨cxa, hcxa⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ A) {cab, cac}
      have h2 : ((Fx ∩ A) ∩ {cab, cac}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((Fx ∩ A) \ {cab, cac}).card)
    have hcxa_in : cxa ∈ Fx ∩ A := (mem_sdiff.mp hcxa).1
    have hcxa_ne_ab : cxa ≠ cab := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
    have hcxa_ne_ac : cxa ≠ cac := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
    obtain ⟨cxb, hcxb⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ B) {cab, cbc, cxa}
      have h2 : ((Fx ∩ B) ∩ {cab, cbc, cxa}).card ≤ 3 :=
        (card_le_card inter_subset_right).trans (card_insert_le _ _ |>.trans (Nat.add_le_add_right card_le_two 1))
      omega : 0 < ((Fx ∩ B) \ {cab, cbc, cxa}).card)
    have hcxb_in : cxb ∈ Fx ∩ B := (mem_sdiff.mp hcxb).1
    have hcxb_ne_ab : cxb ≠ cab := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
    have hcxb_ne_bc : cxb ≠ cbc := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
    have hcxb_ne_xa : cxb ≠ cxa := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
    obtain ⟨cxc, hcxc⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ C) {cac, cbc, cxa, cxb}
      have h4 : ({cac, cbc, cxa, cxb} : Finset Col7).card ≤ 4 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)) 1)
      have h2 : ((Fx ∩ C) ∩ {cac, cbc, cxa, cxb}).card ≤ 4 := (card_le_card inter_subset_right).trans h4
      omega : 0 < ((Fx ∩ C) \ {cac, cbc, cxa, cxb}).card)
    have hcxc_in : cxc ∈ Fx ∩ C := (mem_sdiff.mp hcxc).1
    have hcxc_ne_ac : cxc ≠ cac := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    have hcxc_ne_bc : cxc ≠ cbc := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    have hcxc_ne_xa : cxc ≠ cxa := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    have hcxc_ne_xb : cxc ≠ cxb := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    exact ⟨cab, cac, cbc, cxa, cxb, cxc, hcab, hcac_in, hcbc_in, hcxa_in, hcxb_in, hcxc_in,
      hcxb_ne_xa.symm, hcxc_ne_xa.symm, hcxc_ne_xb.symm, hcxa_ne_ab, hcxa_ne_ac, hcac_ne.symm,
      hcxb_ne_ab, hcxb_ne_bc, hcbc_ne_ab.symm, hcxc_ne_ac, hcxc_ne_bc, hcbc_ne_ac.symm⟩
  by_cases ha1 : a ∈ F1
  · by_cases ha2 : a ∈ F2
    · exact solve_with_a hF1 hF2 hF3 ha1 ha2
    · by_cases ha3 : a ∈ F3
      · obtain ⟨c13, c12, c32, cx1, cx3, cx2, h1, h2, h3, h4, h5, h6,
          h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := solve_with_a hF1 hF3 hF2 ha1 ha3
        exact ⟨c12, c13, c32, cx1, cx2, cx3, h2, h1, by rwa [inter_comm], h4, h6, h5,
          h8, h7, h9.symm, h11, h10, h12.symm, h16, h17, h18, h13, h14, h15⟩
      · exact solve_without_a hF1 hF2 hF3 ha2 ha3
  · by_cases ha2 : a ∈ F2
    · by_cases ha3 : a ∈ F3
      · obtain ⟨c23, c21, c31, cx2, cx3, cx1, h1, h2, h3, h4, h5, h6,
          h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := solve_with_a hF2 hF3 hF1 ha2 ha3
        exact ⟨c21, c31, c23, cx1, cx2, cx3, by rwa [inter_comm], by rwa [inter_comm], h1,
          h6, h4, h5, h8.symm, h9.symm, h7, h16, h17, h18, h11, h10, h12.symm, h14, h13, h15.symm⟩
      · obtain ⟨c21, c23, c13, cx2, cx1, cx3, h1, h2, h3, h4, h5, h6,
          h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := solve_without_a hF2 hF1 hF3 ha1 ha3
        exact ⟨c21, c13, c23, cx1, cx2, cx3, by rwa [inter_comm], h3, h2,
          h5, h4, h6, h7.symm, h9, h8, h13, h14, h15, h10, h11, h12, h17, h16, h18.symm⟩
    · exact solve_without_a hF3 hF1 hF2 ha1 ha2 |> fun ⟨c31, c32, c12, cx3, cx1, cx2,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ =>
      ⟨c12, c31, c32, cx1, cx2, cx3, h3, by rwa [inter_comm], by rwa [inter_comm],
        h5, h6, h4, h9, h7.symm, h8.symm, h14, h13, h15.symm, h17, h16, h18.symm, h10, h11, h12⟩

/-- Four sets of sizes >= (2, 3, 3, 3) have 4 distinct representatives unless the last 3 are equal of size 3 and contain the first. -/
lemma hall_star_6_3_2_zero {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF3 : F.card = 3) (hU6 : 6 ≤ U.card)
    (hM0 : ∑ i ∈ F, (U ∩ usedV N i).card = 0)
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
  have hSle3 : S.card ≤ 3 := (card_le_card hSF).trans hF3.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hMzero : ∀ i ∈ S, (U ∩ usedV N i).card = 0 := fun i hi => by
    have hle : (U ∩ usedV N i).card ≤ ∑ j ∈ F, (U ∩ usedV N j).card :=
      single_le_sum (f := fun j => (U ∩ usedV N j).card) (fun _ _ => Nat.zero_le _) (hSF hi)
    omega
  have hsub_cov : ∀ i ∈ S, U \ B ⊆ covV c i := fun i hi v hv => by
    have h1 := sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi
    by_contra hnc
    have hv' : v ∈ U ∩ usedV N i := h1 (mem_sdiff.mpr ⟨hv, hnc⟩)
    rw [card_eq_zero.mp (hMzero i hi)] at hv'
    exact notMem_empty _ hv'
  by_cases hS2 : S.card = 2
  · have hB0 : B = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨i1, i2, hne, hSeq⟩ := card_eq_two.mp hS2
    have hi1 : i1 ∈ S := by rw [hSeq]; simp
    have hi2 : i2 ∈ S := by rw [hSeq]; simp
    obtain ⟨X, hXU, hX6⟩ := exists_subset_card_eq hU6
    have hX1 : X ⊆ covV c i1 := fun v hv => hsub_cov i1 hi1 (by rw [hB0, sdiff_empty]; exact hXU hv)
    have hX2 : X ⊆ covV c i2 := fun v hv => hsub_cov i2 hi2 (by rw [hB0, sdiff_empty]; exact hXU hv)
    have hle4 := no_eq6_and_ge5 hT hc hpair hX6 hne hX1
    have h6 : (X ∩ covV c i2).card = 6 := by rw [inter_eq_left.mpr hX2, hX6]
    omega
  · have hS3 : S.card = 3 := by omega
    have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
    obtain ⟨i1, i2, _, hne, _, _, hSeq⟩ := card_eq_three.mp hS3
    have hi1 : i1 ∈ S := by rw [hSeq]; simp
    have hi2 : i2 ∈ S := by rw [hSeq]; simp
    exact at_most_one_cover_5 hT hc hpair hX5 hne (hXsub.trans (hsub_cov i1 hi1)) (hXsub.trans (hsub_cov i2 hi2))

/-- Three vertices with |F_m| = 3, |U_m| = 5 and not all U_m equal have 3 distinct (color, vertex) misses. -/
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

end E19Ag23


namespace E19Leaf8_14

open E19NineStar E19K7Core E19M15Balanced E19M14Core E19M14Shared E19Ag23

/- Part 2: Complete proof for |T| = 14, |H| <= 12 with two degree-1 vertices x ≠ y -/


lemma mem_freeC_iff {T : Spc} {c : ↑T → Col7} {v : Pt} {i : Col7} :
    i ∈ freeC c v ↔ v ∈ uncV c i := by
  simp [freeC]

lemma nmuv_ne {N : Col7 → Spc} {j i : Col7} {a b v : Pt} (h : i ≠ j) (h2 : v ∉ usedV N i) :
    v ∉ usedV (addEdge N j a b) i :=
  not_mem_usedV_addEdge (fun heq => absurd heq h) h2

lemma pne3 {p q r s : Pt} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : ({p, q} : Blk) ≠ {r, s} :=
  pair_ne_of_not_eq hpq (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hpr h; exact hqr h)

lemma pNbr_symm {T : Spc} {x y : Pt} (h : y ∈ pNbr T x) : x ∈ pNbr T y := by
  obtain ⟨_, hyx, hmiss⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ x, hyx.symm, fun t ht ⟨hyt, hxt⟩ => hmiss t ht ⟨hxt, hyt⟩⟩

lemma mem_pNbr_x {T : Spc} {x : Pt} (hx : d T x = 1) {tx : Blk} (htxT : tx ∈ T) (hxtx : x ∈ tx)
    {z : Pt} (hzntx : z ∉ tx) : z ∈ pNbr T x := by
  have hzx : z ≠ x := fun h => hzntx (h ▸ hxtx)
  refine mem_filter.mpr ⟨mem_univ z, hzx, fun t ht ⟨hxt, hzt⟩ => ?_⟩
  have htx_eq : T.filter (fun s => x ∈ s) = {tx} := by
    obtain ⟨a, ha⟩ := card_eq_one.mp hx
    have htx_in : tx ∈ T.filter (fun s => x ∈ s) := mem_filter.mpr ⟨htxT, hxtx⟩
    rw [ha] at htx_in; rw [ha, mem_singleton.mp htx_in]
  have ht_in : t ∈ T.filter (fun s => x ∈ s) := mem_filter.mpr ⟨ht, hxt⟩
  rw [htx_eq, mem_singleton] at ht_in
  exact hzntx (ht_in ▸ hzt)

lemma usedV_addStar_sub (N : Col7 → Spc) (u : Pt) (K : Finset Col7) (f : Col7 → Pt) (i : Col7) :
    usedV (addStar N u K f) i ⊆ usedV N i ∪ (if i ∈ K then ({u, f i} : Blk) else ∅) := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
  dsimp only [addStar] at he
  split_ifs at he with hiK
  · rcases mem_insert.mp he with rfl | he'
    · exact mem_union_right _ (by rw [if_pos hiK]; exact hve)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨e, he', hve⟩)
  · exact mem_union_left _ (mem_biUnion.mpr ⟨e, he, hve⟩)

lemma usedEdges_addStar_sub (N : Col7 → Spc) (u : Pt) (K : Finset Col7) (f : Col7 → Pt) :
    usedEdges (addStar N u K f) ⊆ usedEdges N ∪ K.image (fun j => ({u, f j} : Blk)) := by
  intro e he
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
  dsimp only [addStar] at hi
  split_ifs at hi with hiK
  · rcases mem_insert.mp hi with rfl | hi'
    · exact mem_union_right _ (mem_image.mpr ⟨i, hiK, rfl⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, hi'⟩)
  · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)

lemma usedEdges_addStar_sup (N : Col7 → Spc) (u : Pt) (K : Finset Col7) (f : Col7 → Pt) :
    usedEdges N ⊆ usedEdges (addStar N u K f) := by
  intro e he
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
  refine mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
  dsimp only [addStar]; split_ifs
  · exact mem_insert_of_mem hi
  · exact hi

lemma degN_addEdge (N : Col7 → Spc) (i : Col7) (u v : Pt) {w : Pt}
    (hnew : ({u, v} : Blk) ∉ usedEdges N) :
    degN (addEdge N i u v) w = degN N w + (if w = u ∨ w = v then 1 else 0) := by
  unfold degN d
  rw [usedEdges_addEdge, filter_insert]
  by_cases h : w = u ∨ w = v
  · have hm : w ∈ ({u, v} : Blk) := by simp [h]
    rw [if_pos hm, if_pos h, card_insert_of_notMem (fun hm' => hnew (mem_filter.mp hm').1)]
  · have hm : w ∉ ({u, v} : Blk) := by simp [h]
    rw [if_neg hm, if_neg h, Nat.add_zero]

lemma degE_eq {T : Spc} (hT : Packing T) {c : ↑T → Col7} {N : Col7 → Spc}
    (hN : Compat7 T c N) (v : Pt) :
    d (PairsLocal (complete T) \ usedEdges N) v + degN N v + 2 * d T v = 11 := by
  have hU_sub : usedEdges N ⊆ PairsLocal (complete T) := fun e he => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hN.sub i hi
  have hsub := filter_subset_filter (fun e : Blk => v ∈ e) hU_sub
  have h := card_sdiff_add_card_eq_card hsub
  have heq : ((PairsLocal (complete T)).filter fun e => v ∈ e) \ ((usedEdges N).filter fun e => v ∈ e) =
      (PairsLocal (complete T) \ usedEdges N).filter fun e => v ∈ e := by
    ext e; simp only [mem_sdiff, mem_filter]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, fun hu => h3 ⟨hu, h2⟩⟩, h2⟩,
      fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, fun ⟨hu, _⟩ => h3 hu⟩⟩
  rw [heq] at h
  have hpd := pair_deg_complete hT v
  change d (PairsLocal (complete T) \ usedEdges N) v + degN N v = d (PairsLocal (complete T)) v at h
  omega

set_option maxHeartbeats 600000 in
lemma solve_p7_L0 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {x y : Pt} (hyx : y ≠ x) (hx : d T x = 1) (hy : d T y = 1)
    (hypx : y ∈ pNbr T x)
    (hL0 : (((univ.erase x).erase y).filter fun z => d T z ≤ 2).card = 0) :
    SaturatedRecovery T := by
  have hxpy : x ∈ pNbr T y := pNbr_symm hypx
  let V10 : Blk := (univ.erase x).erase y
  set L10 := V10.filter fun z => d T z ≤ 2
  have hFx_card : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFy_card : (freeC c y).card = 6 := by have := card_freeC hc y; omega
  have hN0 : Compat7 T c (fun _ : Col7 => (∅ : Spc)) :=
    ⟨fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
     fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _⟩
  let N0 : Col7 → Spc := fun _ => ∅
  obtain ⟨c0, hc0⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c y); omega : 0 < (freeC c x ∩ freeC c y).card)
  have hc0x := (mem_inter.mp hc0).1; have hc0y := (mem_inter.mp hc0).2
  let N1 := addEdge N0 c0 x y
  have hN1 : Compat7 T c N1 := compat7_addEdge hT hN0 hyx.symm hypx
    (mem_freeC_iff.mp hc0x) (mem_freeC_iff.mp hc0y) (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) (not_mem_usedEdges_empty _)
  let Fx := (freeC c x).erase c0
  let Ux := (pNbr T x).erase y
  have hUx8 : 8 ≤ Ux.card := by rw [card_erase_of_mem hypx]; have := card_pNbr hT x; omega
  obtain ⟨Kx, fx, hKxF, hKx4, hfxU, hfx_inj, hN2, hdeg2, hdeg2_le⟩ :=
    hall_star_8_5_4 hT hpair hN1 (by rw [card_erase_of_mem hc0x, hFx_card]) hUx8
      (fun i hi => disjoint_left.mpr fun v hvU hvN => by
        have hne : i ≠ c0 := (mem_erase.mp hi).1
        exact nmuv_ne hne (not_mem_usedV_empty i v) hvN)
      (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase hi), nmuv_ne (mem_erase.mp hi).1 (not_mem_usedV_empty i x)⟩)
      (fun v hv => mem_of_mem_erase hv)
      (fun v hv => not_mem_usedEdges_addEdge (pair_ne_left_eq (mem_filter.mp (mem_of_mem_erase hv)).2.1.symm (mem_erase.mp hv).1 hyx.symm) (not_mem_usedEdges_empty _))
  set N2 := addStar N1 x Kx fx
  change Compat7 T c N2 at hN2
  let Fy := (freeC c y).erase c0
  let Uy := (pNbr T y).erase x
  have hUy8 : 8 ≤ Uy.card := by rw [card_erase_of_mem hxpy]; have := card_pNbr hT y; omega
  have hMy : ∑ i ∈ Fy, (Uy ∩ usedV N2 i).card ≤ 5 := by
    have hle1 : ∀ i ∈ Fy, (Uy ∩ usedV N2 i).card ≤ if i ∈ Kx then 1 else 0 := fun i hi => by
      have hne : i ≠ c0 := (mem_erase.mp hi).1
      split_ifs with hiK
      · have hsub : Uy ∩ usedV N2 i ⊆ {fx i} := fun v hv => by
          obtain ⟨hvU, hvN⟩ := mem_inter.mp hv
          have h1 := usedV_addStar_sub N1 x Kx fx i hvN
          rcases mem_union.mp h1 with hvN1 | hvxf
          · exact absurd hvN1 (nmuv_ne hne (not_mem_usedV_empty i v))
          · rw [if_pos hiK] at hvxf; simp only [mem_insert, mem_singleton] at hvxf
            rcases hvxf with rfl | rfl
            · exact absurd rfl (mem_erase.mp hvU).1
            · exact mem_singleton_self _
        exact (card_le_card hsub).trans (by simp)
      · have hemp : Uy ∩ usedV N2 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          obtain ⟨_, hvN⟩ := mem_inter.mp hv
          rcases mem_union.mp (usedV_addStar_sub N1 x Kx fx i hvN) with hvN1 | hvxf
          · exact nmuv_ne hne (not_mem_usedV_empty i v) hvN1
          · rw [if_neg hiK] at hvxf; exact notMem_empty v hvxf
        rw [hemp, card_empty]
    calc ∑ i ∈ Fy, (Uy ∩ usedV N2 i).card
        ≤ ∑ i ∈ Fy, (if i ∈ Kx then 1 else 0) := sum_le_sum hle1
      _ = (Fy ∩ Kx).card := by rw [← card_filter, filter_mem_eq_inter]
      _ ≤ Kx.card := card_le_card inter_subset_right
      _ ≤ 5 := by omega
  obtain ⟨Ky, fy, hKyF, hKy3, hfyU, hfy_inj, hN3, hdeg3, hdeg3_le⟩ :=
    hall_star_8_5_3 hT hpair hN2 (by rw [card_erase_of_mem hc0y, hFy_card]) hUy8 hMy
      (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase hi), fun hyN2 => by
        rcases mem_union.mp (usedV_addStar_sub N1 x Kx fx i hyN2) with hyN1 | hyxf
        · exact nmuv_ne (mem_erase.mp hi).1 (not_mem_usedV_empty i y) hyN1
        · split_ifs at hyxf with hiK
          · simp only [mem_insert, mem_singleton] at hyxf
            rcases hyxf with h' | h'; exact hyx h'; exact (mem_erase.mp (hfxU i hiK).1).1 h'.symm
          · exact notMem_empty y hyxf⟩)
      (fun v hv => mem_of_mem_erase hv)
      (fun v hv hyN2 => by
        have hvx : v ≠ x := (mem_erase.mp hv).1
        have hvy : v ≠ y := (mem_filter.mp (mem_of_mem_erase hv)).2.1
        rcases mem_union.mp (usedEdges_addStar_sub N1 x Kx fx hyN2) with h1 | h2
        · exact not_mem_usedEdges_addEdge (pne3 hvy.symm hyx hvx) (not_mem_usedEdges_empty _) h1
        · obtain ⟨j, hj, heq⟩ := mem_image.mp h2
          have hx_in : x ∈ ({y, v} : Blk) := heq ▸ (by simp)
          simp only [mem_insert, mem_singleton] at hx_in
          exact hx_in.elim hyx.symm hvx.symm)
  set N3 := addStar N2 y Ky fy
  change Compat7 T c N3 at hN3
  have hdx5 : 5 ≤ degN N3 x := by
    have h1 : degN N1 x = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx.symm]
    have h2 := hdeg2_le x; have h3 := hdeg3_le x; omega
  have hdy4 : 4 ≤ degN N3 y := by
    have h1 : degN N1 y = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx]
    have h2 := hdeg2_le y; have h3 := hdeg3_le y; omega
  have hge3 : ∀ v, v ≠ x → v ≠ y → 3 ≤ d T v := fun v hvx hvy => by
    by_contra hlt; push Not at hlt
    have hvL : v ∈ L10 := mem_filter.mpr ⟨mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, mem_univ v⟩⟩, by omega⟩
    rw [card_eq_zero.mp hL0] at hvL; exact notMem_empty v hvL
  refine recovery_of_hard_star hT hc hN3 ?_ ?_ y ?_
  · intro v hv1
    by_cases hvx : v = x; exact hvx ▸ (by omega)
    by_cases hvy : v = y; exact hvy ▸ hdy4
    have := hge3 v hvx hvy; omega
  · intro v hv2
    by_cases hvx : v = x; subst hvx; omega
    by_cases hvy : v = y; subst hvy; omega
    have := hge3 v hvx hvy; omega
  · intro a b hab _ _ ha5 hb5 hsum
    by_cases hax : a = x
    · subst hax; have := degE_eq hT hN3 a; omega
    by_cases hbx : b = x
    · subst hbx; have := degE_eq hT hN3 b; omega
    by_cases hay : a = y; exact Or.inl hay
    by_cases hby : b = y; exact Or.inr hby
    have := hge3 a hax hay; have := hge3 b hbx hby; omega
end E19Leaf8_14



namespace E19Leaf8_13_Part1

open E19NineStar E19K7Core E19M15Balanced E19M14Core E19M14Shared E19Ag23 E19Leaf8_14

/-- `hall_star_9_6_5_zero`: pick 5 edges from 6 free colors into `|U| ≥ 9` with `M = 0`. -/
lemma hall_star_9_6_5_zero {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF6 : F.card = 6) (hU9 : 9 ≤ U.card)
    (hM0 : ∀ i ∈ F, Disjoint U (usedV N i))
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 5 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 5 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hS_le6 : S.card ≤ 6 := (card_le_card hSF).trans hF6.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv; exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card = 0 :=
    sum_eq_zero fun i hi => by rw [disjoint_iff_inter_eq_empty.mp (hM0 i (hSF hi)), card_empty]
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card = 0 := fun X hX =>
    Nat.le_zero.mp ((sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM.le)
  have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
  obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
  obtain ⟨i1, hi1, i2, hi2, h12⟩ := one_lt_card.mp (by omega : 1 < S.card)
  have hsm := hsm_le X hXsub
  have hcov : ∀ i ∈ S, X ⊆ covV c i := fun i hi v hv => by
    by_contra hnc
    have hpos : 0 < (X \ covV c i).card := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hv, hnc⟩⟩
    have hle : (X \ covV c i).card ≤ ∑ j ∈ S, (X \ covV c j).card :=
      single_le_sum (f := fun j => (X \ covV c j).card) (fun _ _ => Nat.zero_le _) hi
    omega
  exact at_most_one_cover_5 hT hc hpair hX5 h12 (hcov i1 hi1) (hcov i2 hi2)

/-- `hall_star_8_5_4_le2`: pick 4 edges from 5 free colors into `|U| ≥ 8` with `M ≤ 2`. -/
lemma hall_star_8_5_4_le2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF5 : F.card = 5) (hU8 : 8 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 2)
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
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv; exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 2 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  have hsum_col : ∑ i ∈ S, (colClass c i).card ≤ 2 * S.card :=
    (sum_le_sum fun i _ => hpair i).trans (by rw [sum_const, smul_eq_mul, mul_comm])
  by_cases hS2 : S.card = 2
  · have hUB8 : 8 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX8⟩ := exists_subset_card_eq hUB8
    have hsm := hsm_le X hXsub
    have hge2 : ∀ i ∈ S, 2 ≤ (X \ covV c i).card := fun i _ => by
      have hsp := card_sdiff_add_card_inter X (covV c i)
      have hc6 : (X ∩ covV c i).card ≤ 6 := (card_le_card inter_subset_right).trans
        ((card_covV_le hT c i).trans (by have := hpair i; omega))
      omega
    have h4 : 4 ≤ ∑ i ∈ S, (X \ covV c i).card :=
      (by rw [sum_const, smul_eq_mul, hS2] : 4 = ∑ _i ∈ S, 2) ▸ sum_le_sum hge2
    omega
  · by_cases hS3 : S.card = 3
    · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX7⟩ := exists_subset_card_eq hUB7
      have hsm := hsm_le X hXsub
      have hge1 : ∀ i ∈ S, 1 ≤ (X \ covV c i).card := fun i _ => by
        have hsp := card_sdiff_add_card_inter X (covV c i)
        have hc6 : (X ∩ covV c i).card ≤ 6 := (card_le_card inter_subset_right).trans
          ((card_covV_le hT c i).trans (by have := hpair i; omega))
        omega
      have h3 : 3 ≤ ∑ i ∈ S, (X \ covV c i).card :=
        (by rw [sum_const, smul_eq_mul, mul_one, hS3] : 3 = ∑ _i ∈ S, 1) ▸ sum_le_sum hge1
      omega
    · by_cases hS4 : S.card = 4
      · have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
        obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
        have hsm := hsm_le X hXsub
        have hcost := sum_miss_cost_bound hT (c := c) S X
        rw [hS4, hX6] at hcost; rw [hS4] at hsum_col; change _ ≤ _ + 15 + _ at hcost; omega
      · have hS5 : S.card = 5 := by omega
        have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
        obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
        have hsm := hsm_le X hXsub
        have hcost := sum_miss_cost_bound hT (c := c) S X
        rw [hS5, hX5] at hcost; rw [hS5] at hsum_col; change _ ≤ _ + 10 + _ at hcost; omega

/-- `hall_star_6_3_2_le1`: pick 2 edges from 3 free colors into `|U| ≥ 6` with `M ≤ 1`. -/
lemma hall_star_6_3_2_le1 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF3 : F.card = 3) (hU6 : 6 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 1)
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
  have hS_le3 : S.card ≤ 3 := (card_le_card hSF).trans hF3.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv; exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 1 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  by_cases hS2 : S.card = 2
  · have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
    obtain ⟨i1, i2, h12, hSeq⟩ := card_eq_two.mp hS2
    have hsm := hsm_le X hXsub
    rw [hSeq, sum_pair h12] at hsm
    by_cases hm1 : (X \ covV c i1).card = 0
    · have hcov1 : X ⊆ covV c i1 := fun v hv => by
        by_contra hnc; have := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hv, hnc⟩⟩; omega
      have hle4 := no_eq6_and_ge5 hT hc hpair hX6 h12 hcov1
      have hsp := card_sdiff_add_card_inter X (covV c i2)
      omega
    · have hm2 : (X \ covV c i2).card = 0 := by omega
      have hcov2 : X ⊆ covV c i2 := fun v hv => by
        by_contra hnc; have := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hv, hnc⟩⟩; omega
      have hle4 := no_eq6_and_ge5 hT hc hpair hX6 h12.symm hcov2
      have hsp := card_sdiff_add_card_inter X (covV c i1)
      omega
  · have hS3 : S.card = 3 := by omega
    have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
    obtain ⟨i1, i2, i3, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
    have hsm := hsm_le X hXsub
    rw [hSeq, sum_insert (by simp [h12, h13]), sum_pair h23] at hsm
    have h0 : ∀ i, (X \ covV c i).card = 0 → X ⊆ covV c i := fun i hi v hv => by
      by_contra hnc; have := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hv, hnc⟩⟩; omega
    by_cases m1 : (X \ covV c i1).card = 0
    · by_cases m2 : (X \ covV c i2).card = 0
      · exact at_most_one_cover_5 hT hc hpair hX5 h12 (h0 i1 m1) (h0 i2 m2)
      · have m3 : (X \ covV c i3).card = 0 := by omega
        exact at_most_one_cover_5 hT hc hpair hX5 h13 (h0 i1 m1) (h0 i3 m3)
    · have m2 : (X \ covV c i2).card = 0 := by omega
      have m3 : (X \ covV c i3).card = 0 := by omega
      exact at_most_one_cover_5 hT hc hpair hX5 h23 (h0 i2 m2) (h0 i3 m3)

/-- `hall_star_7_5_2_le2`: pick 2 edges from 5 free colors into `|U| ≥ 7` with `M ≤ 2`. -/
lemma hall_star_7_5_2_le2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF5 : F.card = 5) (hU7 : 7 ≤ U.card)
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
  obtain ⟨K, f, hKF, hK3, hfU, hinj, hN', _, _⟩ :=
    hall_star_7_5_3 hT hpair hN hF5 hU7 hM hF_free hU_sub hU_new
  obtain ⟨K2, hK2K, hK2_card⟩ := exists_subset_card_eq (by omega : 2 ≤ K.card)
  have hfU2 : ∀ i ∈ K2, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i := fun i hi => hfU i (hK2K hi)
  have hinj2 : Set.InjOn f (K2 : Set Col7) := hinj.mono (coe_subset.mpr hK2K)
  have hN2 : Compat7 T c (addStar N u K2 f) :=
    compat7_addStar hT hN hinj2 (fun i hi => hU_sub (hfU2 i hi).1)
      (fun i hi => (hF_free i (hKF (hK2K hi))).1) (fun i hi => (hfU2 i hi).2.1)
      (fun i hi => (hF_free i (hKF (hK2K hi))).2) (fun i hi => (hfU2 i hi).2.2)
      (fun i hi => hU_new (f i) (hfU2 i hi).1)
  have hdu : degN (addStar N u K2 f) u = degN N u + 2 := by
    rw [degN_addStar_u N hinj2 (fun i hi => (mem_filter.mp (hU_sub (hfU2 i hi).1)).2.1.symm)
      (fun i hi => hU_new (f i) (hfU2 i hi).1), hK2_card]
  exact ⟨K2, f, hK2K.trans hKF, hK2_card, hfU2, hinj2, hN2, hdu, degN_addStar_le N u K2 f⟩

/-- Pair-counting inside `V := univ \ L`:
for `H0 = T.filter (fun t => t ⊆ V)`, `A1 = T.filter (fun t => (t ∩ L).card = 1)`,
`A2 = T.filter (fun t => 2 ≤ (t ∩ L).card)`:
1. `H0.card + A1.card + A2.card = T.card`,
2. `A1.card + 2 * A2.card ≤ ∑ v ∈ L, d T v`,
3. `3 * H0.card + A1.card ≤ V.card.choose 2`,
4. `3 * H0.card ≤ V.card * ((V.card - 1) / 2)`. -/
lemma pair_count_outside_L {T : Spc} (hT : Packing T) (L : Blk) :
    let V := univ \ L
    let H0 := T.filter fun t => t ⊆ V
    let A1 := T.filter fun t => (t ∩ L).card = 1
    let A2 := T.filter fun t => 2 ≤ (t ∩ L).card
    H0.card + A1.card + A2.card = T.card ∧
    A1.card + 2 * A2.card ≤ ∑ v ∈ L, d T v ∧
    3 * H0.card + A1.card ≤ V.card.choose 2 ∧
    3 * H0.card ≤ V.card * ((V.card - 1) / 2) := by
  intro V H0 A1 A2
  have hH0_iff : ∀ t ∈ T, t ⊆ V ↔ (t ∩ L).card = 0 := fun t _ => by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, disjoint_left]
    exact ⟨fun hsub v hvt hvL => (mem_sdiff.mp (hsub hvt)).2 hvL,
      fun hdisj v hvt => mem_sdiff.mpr ⟨mem_univ v, hdisj hvt⟩⟩
  have hpart : H0 ∪ A1 ∪ A2 = T := by
    ext t; simp only [H0, A1, A2, mem_union, mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro ht
      have := hH0_iff t ht
      by_cases h0 : (t ∩ L).card = 0
      · exact Or.inl (Or.inl ⟨ht, this.mpr h0⟩)
      · by_cases h1 : (t ∩ L).card = 1
        · exact Or.inl (Or.inr ⟨ht, h1⟩)
        · exact Or.inr ⟨ht, by omega⟩
  have hd01 : Disjoint H0 A1 := disjoint_left.mpr fun t h0 h1 => by
    have := (hH0_iff t (mem_filter.mp h0).1).mp (mem_filter.mp h0).2
    have := (mem_filter.mp h1).2; omega
  have hd02 : Disjoint H0 A2 := disjoint_left.mpr fun t h0 h2 => by
    have := (hH0_iff t (mem_filter.mp h0).1).mp (mem_filter.mp h0).2
    have := (mem_filter.mp h2).2; omega
  have hd12 : Disjoint A1 A2 := disjoint_left.mpr fun t h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have h1 : H0.card + A1.card + A2.card = T.card := by
    rw [← hpart, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩),
      card_union_of_disjoint hd01]
  have hsumL : ∑ v ∈ L, d T v = ∑ t ∈ T, (t ∩ L).card := by
    calc ∑ v ∈ L, d T v
        = ∑ v ∈ L, ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
      _ = ∑ t ∈ T, ∑ v ∈ L, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ T, (t ∩ L).card := sum_congr rfl fun t _ => by
            rw [← card_filter, show (L.filter fun v => v ∈ t) = t ∩ L by ext v; simp [and_comm]]
  have h2 : A1.card + 2 * A2.card ≤ ∑ v ∈ L, d T v := by
    rw [hsumL, ← hpart, sum_union (disjoint_union_left.mpr ⟨hd02, hd12⟩), sum_union hd01]
    have ha1 : A1.card = ∑ t ∈ A1, (t ∩ L).card := by
      rw [sum_congr rfl fun t ht => (mem_filter.mp ht).2, sum_const, smul_eq_mul, mul_one]
    have ha2 : 2 * A2.card ≤ ∑ t ∈ A2, (t ∩ L).card := by
      calc 2 * A2.card = ∑ _t ∈ A2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ A2, (t ∩ L).card := sum_le_sum fun t ht => (mem_filter.mp ht).2
    calc A1.card + 2 * A2.card
        ≤ (∑ t ∈ A1, (t ∩ L).card) + ∑ t ∈ A2, (t ∩ L).card := Nat.add_le_add ha1.le ha2
      _ ≤ (∑ t ∈ H0, (t ∩ L).card) + (∑ t ∈ A1, (t ∩ L).card) + ∑ t ∈ A2, (t ∩ L).card := by
            exact Nat.add_le_add_right (Nat.le_add_left _ _) _
  have h3 : 3 * H0.card + A1.card ≤ V.card.choose 2 := by
    have hch := E19H4R1Analytic.sum_choose_two_inter_le (Packing.linear hT) V
    have hsub : H0 ∪ A1 ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => Nat.zero_le ((t ∩ V).card.choose 2))
    rw [sum_union hd01] at hle
    have hh0 : ∑ t ∈ H0, (t ∩ V).card.choose 2 = 3 * H0.card := by
      calc ∑ t ∈ H0, (t ∩ V).card.choose 2
          = ∑ _t ∈ H0, 3 := sum_congr rfl fun t ht => by
              rw [inter_eq_left.mpr (mem_filter.mp ht).2, Packing.size hT t (mem_filter.mp ht).1]; rfl
        _ = 3 * H0.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have ha1 : ∑ t ∈ A1, (t ∩ V).card.choose 2 = A1.card := by
      calc ∑ t ∈ A1, (t ∩ V).card.choose 2
          = ∑ _t ∈ A1, 1 := sum_congr rfl fun t ht => by
              have ht3 := Packing.size hT t (mem_filter.mp ht).1
              have htl1 := (mem_filter.mp ht).2
              have hsp : (t ∩ V).card + (t ∩ L).card = t.card := by
                have heq : (t ∩ V) ∪ (t ∩ L) = t := by
                  ext v; simp only [V, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
                have hd : Disjoint (t ∩ V) (t ∩ L) := disjoint_left.mpr fun v h1 h2 =>
                  (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
                rw [← card_union_of_disjoint hd, heq]
              have htv2 : (t ∩ V).card = 2 := by omega
              rw [htv2]; rfl
        _ = A1.card := by rw [sum_const, smul_eq_mul, mul_one]
    rw [hh0, ha1] at hle
    exact hle.trans hch
  have h4 : 3 * H0.card ≤ V.card * ((V.card - 1) / 2) := by
    have hdeg_le : ∀ v ∈ V, d H0 v ≤ (V.card - 1) / 2 := fun v hv => by
      have hdisj : (↑(H0.filter fun t => v ∈ t) : Set Blk).PairwiseDisjoint (fun t => t.erase v) := by
        intro a ha b hb hne
        rw [Function.onFun, disjoint_left]; intro z hza hzb
        have hzv := (mem_erase.mp hza).1
        have hsub : ({v, z} : Blk) ⊆ a ∩ b := insert_subset_iff.mpr
          ⟨mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩,
           singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩)⟩
        have hc := (card_le_card hsub).trans
          (Packing.linear hT a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
        rw [card_pair hzv.symm] at hc; omega
      have hbi : (H0.filter fun t => v ∈ t).biUnion (fun t => t.erase v) ⊆ V.erase v := fun z hz => by
        obtain ⟨t, ht, hzt⟩ := mem_biUnion.mp hz
        exact mem_erase.mpr ⟨(mem_erase.mp hzt).1, (mem_filter.mp (mem_filter.mp ht).1).2 (mem_erase.mp hzt).2⟩
      have hc := card_le_card hbi
      rw [card_biUnion hdisj, card_erase_of_mem hv] at hc
      have hs2 : ∑ t ∈ H0.filter fun t => v ∈ t, (t.erase v).card = 2 * d H0 v := by
        calc ∑ t ∈ H0.filter fun t => v ∈ t, (t.erase v).card
            = ∑ _t ∈ H0.filter fun t => v ∈ t, 2 := sum_congr rfl fun t ht => by
                rw [card_erase_of_mem (mem_filter.mp ht).2, Packing.size hT t (mem_filter.mp (mem_filter.mp ht).1).1]
          _ = 2 * d H0 v := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [hs2] at hc
      have h2le : 2 * d H0 v ≤ V.card - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
    have hsum : ∑ v ∈ V, d H0 v = 3 * H0.card := by
      calc ∑ v ∈ V, d H0 v
          = ∑ v ∈ V, ∑ t ∈ H0, if v ∈ t then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ t ∈ H0, ∑ v ∈ V, if v ∈ t then 1 else 0 := sum_comm
        _ = ∑ t ∈ H0, t.card := sum_congr rfl fun t ht => by
              rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_filter.mp ht).2]
        _ = 3 * H0.card := by
              rw [sum_congr rfl fun t ht => Packing.size hT t (mem_filter.mp ht).1, sum_const, smul_eq_mul, mul_comm]
    calc 3 * H0.card = ∑ v ∈ V, d H0 v := hsum.symm
      _ ≤ ∑ _v ∈ V, ((V.card - 1) / 2) := sum_le_sum hdeg_le
      _ = V.card * ((V.card - 1) / 2) := by rw [sum_const, smul_eq_mul]
  exact ⟨h1, h2, h3, h4⟩

/-- Exact count of uncovered pairs inside `V = univ \ L` plus bound on `S3 = {v ∈ V | d T v = 3}`.
When `|L| = 3` (`|V| = 9`), `2 * S3.card ≤ 2 * (36 - (3 * H0.card + A1.card))`, and if
`36 - (3 * H0.card + A1.card) ≤ 2` then `S3.card ≤ 1`; if `36 - (3 * H0.card + A1.card) = 3`
and `2 ≤ S3.card`, then any two distinct `w1, w2 ∈ S3` satisfy `w2 ∈ pNbr T w1`! -/
lemma unc_pairs_V_card {T : Spc} (hT : Packing T) (L : Blk) :
    let V := univ \ L
    let H0 := T.filter fun t => t ⊆ V
    let A1 := T.filter fun t => (t ∩ L).card = 1
    let PV := (PairsLocal (complete T)).filter fun e => e ⊆ V
    PV.card + (3 * H0.card + A1.card) = V.card.choose 2 := by
  intro V H0 A1 PV
  -- Every 2-subset of V is either in PV or contained in a unique triple of H0 ∪ A1!
  have hsub_P2 : PV ⊆ V.powersetCard 2 := fun e he => by
    obtain ⟨heP, heV⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨heV, (mem_filter.mp heP).2⟩
  have hcov_eq : V.powersetCard 2 \ PV = (H0 ∪ A1).biUnion fun t => (t ∩ V).powersetCard 2 := by
    ext e
    simp only [mem_sdiff, mem_powersetCard, mem_biUnion, mem_union, PV, H0, A1, mem_filter]
    constructor
    · rintro ⟨⟨heV, he2⟩, hnotP⟩
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
      have hnot_pair : ({u, v} : Blk) ∉ PairsLocal (complete T) := fun h => hnotP ⟨mem_filter.mp h, heV⟩
      have hex : ∃ t ∈ T, u ∈ t ∧ v ∈ t := by
        by_contra hall; push Not at hall
        exact hnot_pair ((mem_pairs_complete hT huv).mpr fun t ht ⟨hu, hv⟩ => hall t ht hu hv)
      obtain ⟨t, htT, hut, hvt⟩ := hex
      have huV : u ∈ V := heV (by simp)
      have hvV : v ∈ V := heV (by simp)
      have h2le : 2 ≤ (t ∩ V).card := by
        have hsub : ({u, v} : Blk) ⊆ t ∩ V := insert_subset_iff.mpr
          ⟨mem_inter.mpr ⟨hut, huV⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hvt, hvV⟩)⟩
        simpa [card_pair huv] using card_le_card hsub
      have ht3 := Packing.size hT t htT
      have hsp : (t ∩ V).card + (t ∩ L).card = t.card := by
        have heq : (t ∩ V) ∪ (t ∩ L) = t := by
          ext w; simp only [V, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
        have hd : Disjoint (t ∩ V) (t ∩ L) := disjoint_left.mpr fun w h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        rw [← card_union_of_disjoint hd, heq]
      refine ⟨t, ?_, fun w hw => ?_, card_pair huv⟩
      · by_cases htl0 : (t ∩ L).card = 0
        · left; refine ⟨htT, fun w hw => mem_sdiff.mpr ⟨mem_univ w, fun hwL => ?_⟩⟩
          have := card_pos.mpr ⟨w, mem_inter.mpr ⟨hw, hwL⟩⟩; omega
        · right; exact ⟨htT, by omega⟩
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl; exact mem_inter.mpr ⟨hut, huV⟩; exact mem_inter.mpr ⟨hvt, hvV⟩
    · rintro ⟨t, ⟨htT, _⟩ | ⟨htT, _⟩, hesub, he2⟩
      · refine ⟨⟨hesub.trans inter_subset_right, he2⟩, fun ⟨heP, _⟩ => ?_⟩
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
        exact (mem_pairs_complete hT huv).mp (mem_filter.mpr heP) t htT
          ⟨(mem_inter.mp (hesub (by simp))).1, (mem_inter.mp (hesub (by simp))).1⟩
      · refine ⟨⟨hesub.trans inter_subset_right, he2⟩, fun ⟨heP, _⟩ => ?_⟩
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
        exact (mem_pairs_complete hT huv).mp (mem_filter.mpr heP) t htT
          ⟨(mem_inter.mp (hesub (by simp))).1, (mem_inter.mp (hesub (by simp))).1⟩
  have hdisj_bi : (↑(H0 ∪ A1) : Set Blk).PairwiseDisjoint fun t => (t ∩ V).powersetCard 2 := by
    intro a ha b hb hne
    rw [Function.onFun, disjoint_left]; intro e hea heb
    have haT : a ∈ T := by
      rcases mem_union.mp (Finset.mem_coe.mp ha) with h | h <;> exact (mem_filter.mp h).1
    have hbT : b ∈ T := by
      rcases mem_union.mp (Finset.mem_coe.mp hb) with h | h <;> exact (mem_filter.mp h).1
    have hsub : e ⊆ a ∩ b := fun w hw =>
      mem_inter.mpr ⟨(mem_inter.mp ((mem_powersetCard.mp hea).1 hw)).1,
        (mem_inter.mp ((mem_powersetCard.mp heb).1 hw)).1⟩
    have hc := (card_le_card hsub).trans (Packing.linear hT a haT b hbT hne)
    rw [(mem_powersetCard.mp hea).2] at hc; omega
  have hd01 : Disjoint H0 A1 := disjoint_left.mpr fun t h0 h1 => by
    have htl := (mem_filter.mp h1).2
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (t ∩ L).card)
    exact (mem_sdiff.mp ((mem_filter.mp h0).2 (mem_inter.mp hw).1)).2 (mem_inter.mp hw).2
  have hbi_card : ((H0 ∪ A1).biUnion fun t => (t ∩ V).powersetCard 2).card = 3 * H0.card + A1.card := by
    rw [card_biUnion hdisj_bi, sum_union hd01]
    have hh0 : ∑ t ∈ H0, ((t ∩ V).powersetCard 2).card = 3 * H0.card := by
      calc ∑ t ∈ H0, ((t ∩ V).powersetCard 2).card
          = ∑ _t ∈ H0, 3 := sum_congr rfl fun t ht => by
              rw [card_powersetCard, inter_eq_left.mpr (mem_filter.mp ht).2,
                Packing.size hT t (mem_filter.mp ht).1]; rfl
        _ = 3 * H0.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have ha1 : ∑ t ∈ A1, ((t ∩ V).powersetCard 2).card = A1.card := by
      calc ∑ t ∈ A1, ((t ∩ V).powersetCard 2).card
          = ∑ _t ∈ A1, 1 := sum_congr rfl fun t ht => by
              have ht3 := Packing.size hT t (mem_filter.mp ht).1
              have htl1 := (mem_filter.mp ht).2
              have hsp : (t ∩ V).card + (t ∩ L).card = t.card := by
                have heq : (t ∩ V) ∪ (t ∩ L) = t := by
                  ext w; simp only [V, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
                have hd : Disjoint (t ∩ V) (t ∩ L) := disjoint_left.mpr fun w h1 h2 =>
                  (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
                rw [← card_union_of_disjoint hd, heq]
              rw [card_powersetCard, show (t ∩ V).card = 2 by omega]; rfl
        _ = A1.card := by rw [sum_const, smul_eq_mul, mul_one]
    rw [hh0, ha1]
  have hsp := card_sdiff_add_card_eq_card hsub_P2
  rw [hcov_eq, hbi_card, card_powersetCard] at hsp
  omega

/-- If `PV = Pairs[V]` has `≤ 2` edges (with `|L| = 3`), then at most 1 vertex `v ∈ V` has `d T v = 3`.
If `PV` has `= 3` edges and `w1 ≠ w2 ∈ V` both have `d T = 3`, then `w2 ∈ pNbr T w1` and `|S3| ≤ 3`! -/
lemma S3_of_PV_le3 {T : Spc} (hT : Packing T) {L : Blk} (hL3 : L.card = 3) :
    let V := univ \ L
    let PV := (PairsLocal (complete T)).filter fun e => e ⊆ V
    let S3 := V.filter fun v => d T v = 3
    (∀ v ∈ S3, 2 ≤ d PV v) ∧
    (PV.card ≤ 2 → S3.card ≤ 1) ∧
    (PV.card ≤ 3 → S3.card ≤ 3 ∧ ∀ w1 ∈ S3, ∀ w2 ∈ S3, w1 ≠ w2 → w2 ∈ pNbr T w1) := by
  intro V PV S3
  have hdPV : ∀ v ∈ S3, 2 ≤ d PV v := fun v hv => by
    have hvV : v ∈ V := (mem_filter.mp hv).1
    have hv3 : d T v = 3 := (mem_filter.mp hv).2
    have hp5 : (pNbr T v).card = 5 := by have := card_pNbr hT v; omega
    have hsub : pNbr T v \ L ⊆ PV.biUnion fun e => if v ∈ e then e.erase v else ∅ := fun w hw => by
      obtain ⟨hwp, hwnL⟩ := mem_sdiff.mp hw
      have hwv : w ≠ v := (mem_filter.mp hwp).2.1
      have heP : ({v, w} : Blk) ∈ PairsLocal (complete T) :=
        (mem_pairs_complete hT hwv.symm).mpr (mem_filter.mp hwp).2.2
      have hePV : ({v, w} : Blk) ∈ PV := mem_filter.mpr ⟨heP, insert_subset_iff.mpr
        ⟨hvV, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ w, hwnL⟩)⟩⟩
      exact mem_biUnion.mpr ⟨{v, w}, hePV, by simp [hwv]⟩
    have hcard_p : (pNbr T v \ L).card ≤ d PV v := by
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h2 : ∑ e ∈ PV, (if v ∈ e then e.erase v else ∅).card = d PV v := by
        rw [show d PV v = ∑ e ∈ PV, if v ∈ e then 1 else 0 from card_filter ..]
        refine sum_congr rfl fun e he => ?_
        split_ifs with hve
        · rw [card_erase_of_mem hve, (mem_filter.mp (mem_filter.mp he).1).2]
        · simp
      omega
    have hsp := card_sdiff_add_card_inter (pNbr T v) L
    have hle3 : (pNbr T v ∩ L).card ≤ 3 := (card_le_card inter_subset_right).trans hL3.le
    omega
  have hpair_edge : ∀ w1 ∈ S3, ∀ w2 ∈ S3, w1 ≠ w2 → PV.card ≤ 3 → ({w1, w2} : Blk) ∈ PV := fun w1 h1 w2 h2 h12 hPV3 => by
    by_contra hnot
    have hdisj : Disjoint (PV.filter fun e => w1 ∈ e) (PV.filter fun e => w2 ∈ e) :=
      disjoint_left.mpr fun e he1 he2 => by
        have he2c : e.card = 2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp he1).1).1).2
        have hsub : ({w1, w2} : Blk) ⊆ e := insert_subset_iff.mpr
          ⟨(mem_filter.mp he1).2, singleton_subset_iff.mpr (mem_filter.mp he2).2⟩
        have heq : e = {w1, w2} := (eq_of_subset_of_card_le hsub (by rw [card_pair h12, he2c])).symm
        exact hnot (heq ▸ (mem_filter.mp he1).1)
    have hu := card_union_of_disjoint hdisj
    have hle : ((PV.filter fun e => w1 ∈ e) ∪ (PV.filter fun e => w2 ∈ e)).card ≤ PV.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have d1 := hdPV w1 h1; have d2 := hdPV w2 h2
    change _ = d PV w1 + d PV w2 at hu; omega
  have hsum_deg : ∑ v ∈ S3, d PV v ≤ 2 * PV.card := by
    calc ∑ v ∈ S3, d PV v
        = ∑ v ∈ S3, ∑ e ∈ PV, if v ∈ e then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
      _ = ∑ e ∈ PV, ∑ v ∈ S3, if v ∈ e then 1 else 0 := sum_comm
      _ ≤ ∑ e ∈ PV, e.card := sum_le_sum fun e _ => by
            rw [← card_filter]; exact card_le_card (fun v hv => (mem_filter.mp hv).2)
      _ = 2 * PV.card := by
            rw [sum_congr rfl fun e he => (mem_filter.mp (mem_filter.mp he).1).2, sum_const, smul_eq_mul, mul_comm]
  refine ⟨hdPV, ?_, ?_⟩
  · intro hPV2
    by_contra hgt; push Not at hgt
    obtain ⟨w1, h1, w2, h2, h12⟩ := one_lt_card.mp hgt
    have he12 := hpair_edge w1 h1 w2 h2 h12 (by omega)
    have hu_sub : (PV.filter fun e => w1 ∈ e) ∪ (PV.filter fun e => w2 ∈ e) ⊆ PV :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hint : (PV.filter fun e => w1 ∈ e) ∩ (PV.filter fun e => w2 ∈ e) = {({w1, w2} : Blk)} := by
      ext e; simp only [mem_inter, mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨hePV, h1e⟩, ⟨_, h2e⟩⟩
        have he2c : e.card = 2 := (mem_filter.mp (mem_filter.mp hePV).1).2
        exact (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨h1e, singleton_subset_iff.mpr h2e⟩)
          (by rw [card_pair h12, he2c])).symm
      · rintro rfl; exact ⟨⟨he12, by simp⟩, ⟨he12, by simp⟩⟩
    have hu := card_union_add_card_inter (PV.filter fun e => w1 ∈ e) (PV.filter fun e => w2 ∈ e)
    rw [hint, card_singleton] at hu
    have hle := card_le_card hu_sub
    have d1 := hdPV w1 h1; have d2 := hdPV w2 h2
    change _ + _ = d PV w1 + d PV w2 at hu; omega
  · intro hPV3
    refine ⟨?_, fun w1 h1 w2 h2 h12 => ?_⟩
    · have h2 : 2 * S3.card ≤ ∑ v ∈ S3, d PV v := by
        calc 2 * S3.card = ∑ _v ∈ S3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ S3, d PV v := sum_le_sum hdPV
      omega
    · have he12 := hpair_edge w1 h1 w2 h2 h12 hPV3
      exact mem_filter.mpr ⟨mem_univ w2, h12.symm, (mem_pairs_complete hT h12).mp (mem_filter.mp he12).1⟩

/-- Case `|L| = 2` (`(2, 0)`) at `|T| = 13` (handles both `tx ≠ ty` and `tx = ty`). -/
lemma solve_13_L2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {x y : Pt} (hyx : y ≠ x) (hx : d T x = 1) (hy : d T y = 1)
    (hge3 : ∀ v, v ≠ x → v ≠ y → 3 ≤ d T v) :
    SaturatedRecovery T := by
  by_cases hypx : y ∈ pNbr T x
  · have hL0 : (((univ.erase x).erase y).filter fun z => d T z ≤ 2).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      have h1 := (mem_filter.mp hz).1; have h2 := (mem_filter.mp hz).2
      have hzy := (mem_erase.mp h1).1; have hzx := (mem_erase.mp (mem_erase.mp h1).2).1
      have := hge3 z hzx hzy; omega
    exact solve_p7_L0 hT hc hpair hyx hx hy hypx hL0
  · -- tx = ty, so y ∉ pNbr T x and x ∉ pNbr T y!
    have hxpy : x ∉ pNbr T y := fun h => hypx (E19Leaf8_14.pNbr_symm h)
    have hFx6 : (freeC c x).card = 6 := by have := card_freeC hc x; omega
    have hFy6 : (freeC c y).card = 6 := by have := card_freeC hc y; omega
    have hUx9 : 9 ≤ (pNbr T x).card := by have := card_pNbr hT x; omega
    have hUy9 : 9 ≤ (pNbr T y).card := by have := card_pNbr hT y; omega
    let N0 : Col7 → Spc := fun _ => ∅
    have hN0 : Compat7 T c N0 := compat7_empty c
    obtain ⟨Kx, fx, hKxF, hKx5, hfxU, _, hN1, hdeg1, hdeg1_le⟩ :=
      hall_star_9_6_5_zero hT hc hpair hN0 hFx6 hUx9
        (fun i _ => by rw [usedV_empty]; exact disjoint_empty_right _)
        (fun i hi => ⟨mem_freeC_iff.mp hi, not_mem_usedV_empty i x⟩)
        Subset.rfl (fun v _ => not_mem_usedEdges_empty _)
    set N1 := addStar N0 x Kx fx
    have hMy : ∑ i ∈ freeC c y, (pNbr T y ∩ usedV N1 i).card ≤ 6 := by
      have hle : ∀ i ∈ freeC c y, (pNbr T y ∩ usedV N1 i).card ≤ if i ∈ Kx then 1 else 0 := fun i _ => by
        split_ifs with hiK
        · have hsub : pNbr T y ∩ usedV N1 i ⊆ {fx i} := fun v hv => by
            obtain ⟨hvU, hv1⟩ := mem_inter.mp hv
            rcases mem_union.mp (usedV_addStar_sub N0 x Kx fx i hv1) with hv0 | hvxf
            · exact absurd hv0 (not_mem_usedV_empty i v)
            · rw [if_pos hiK] at hvxf; simp only [mem_insert, mem_singleton] at hvxf
              rcases hvxf with rfl | rfl
              · exact absurd hvU hxpy
              · exact mem_singleton_self _
          exact (card_le_card hsub).trans (by simp)
        · have hemp : pNbr T y ∩ usedV N1 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            rcases mem_union.mp (usedV_addStar_sub N0 x Kx fx i (mem_inter.mp hv).2) with hv0 | hvxf
            · exact not_mem_usedV_empty i v hv0
            · rw [if_neg hiK] at hvxf; exact notMem_empty v hvxf
          rw [hemp, card_empty]
      calc ∑ i ∈ freeC c y, (pNbr T y ∩ usedV N1 i).card
          ≤ ∑ i ∈ freeC c y, (if i ∈ Kx then 1 else 0) := sum_le_sum hle
        _ = (freeC c y ∩ Kx).card := by rw [← card_filter, filter_mem_eq_inter]
        _ ≤ Kx.card := card_le_card inter_subset_right
        _ ≤ 6 := by omega
    obtain ⟨Ky, fy, _, hKy4, _, _, hN2, hdeg2, hdeg2_le⟩ :=
      hall_star_9_6_4 hT hpair hN1 hFy6 hUy9 hMy
        (fun i hi => ⟨mem_freeC_iff.mp hi, fun hy1 => by
          rcases mem_union.mp (usedV_addStar_sub N0 x Kx fx i hy1) with hy0 | hyxf
          · exact not_mem_usedV_empty i y hy0
          · split_ifs at hyxf with hiK
            · simp only [mem_insert, mem_singleton] at hyxf
              rcases hyxf with h' | h'; exact hyx h'; exact hypx (h' ▸ (hfxU i hiK).1)
            · exact notMem_empty y hyxf⟩)
        Subset.rfl
        (fun v hv hy1 => by
          rcases mem_union.mp (usedEdges_addStar_sub N0 x Kx fx hy1) with h0 | h1
          · exact not_mem_usedEdges_empty _ h0
          · obtain ⟨j, _, heq⟩ := mem_image.mp h1
            have hx_in : x ∈ ({y, v} : Blk) := heq ▸ (by simp)
            simp only [mem_insert, mem_singleton] at hx_in
            exact hx_in.elim hyx.symm (fun h => hxpy (h ▸ hv)))
    set N2 := addStar N1 y Ky fy
    have hdx5 : 5 ≤ degN N2 x := by
      have h0 : degN N0 x = 0 := degN_empty_zero x
      have := hdeg2_le x; omega
    have hdy4 : 4 ≤ degN N2 y := by
      have := hdeg1_le y; omega
    refine recovery_of_hard_star hT hc hN2 ?_ ?_ y ?_
    · intro v hv1
      by_cases h1 : v = x; exact h1 ▸ (by omega)
      by_cases h2 : v = y; exact h2 ▸ hdy4
      have := hge3 v h1 h2; omega
    · intro v hv2
      by_cases h1 : v = x; subst h1; omega
      by_cases h2 : v = y; subst h2; omega
      have := hge3 v h1 h2; omega
    · intro a b hab _ _ ha5 hb5 hsum
      by_cases hax : a = x
      · subst hax; have := degE_eq hT hN2 a; omega
      by_cases hbx : b = x
      · subst hbx; have := degE_eq hT hN2 b; omega
      by_cases hay : a = y; exact Or.inl hay
      by_cases hby : b = y; exact Or.inr hby
      have := hge3 a hax hay; have := hge3 b hbx hby; omega

end E19Leaf8_13_Part1

namespace E19Leaf8_13_Part2

open E19NineStar E19K7Core E19M15Balanced E19M14Core E19M14Shared E19Ag23 E19Leaf8_14 E19Leaf8_13_Part1

set_option maxHeartbeats 800000 in
/-- Build a compatible matching `N` on a subset of the 6 pairs of `{x, y, z1, z2}` from a proper
edge coloring of `K4`, keeping only edges in `PairsLocal (complete T)`. -/
lemma k4_sub_matching {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {x y z1 z2 : Pt} (hxy : x ≠ y) (hxz1 : x ≠ z1) (hxz2 : x ≠ z2)
    (hyz1 : y ≠ z1) (hyz2 : y ≠ z2) (hz12 : z1 ≠ z2)
    (hx : d T x = 1) (hy : d T y = 1) (hz1 : d T z1 = 2) (hz2 : d T z2 = 2) :
    ∃ N : Col7 → Spc, Compat7 T c N ∧
      (∀ i, usedV N i ⊆ ({x, y, z1, z2} : Blk)) ∧
      (∀ u ∈ ({x, y, z1, z2} : Blk), ∀ v ∈ ({x, y, z1, z2} : Blk),
        v ∈ pNbr T u → ({u, v} : Blk) ∈ usedEdges N) ∧
      (∀ u ∈ ({x, y, z1, z2} : Blk),
        degN N u = (pNbr T u ∩ ({x, y, z1, z2} : Blk)).card) ∧
      (∀ u ∈ ({x, y, z1, z2} : Blk),
        ((freeC c u).filter fun i => u ∉ usedV N i).card + degN N u = (freeC c u).card) ∧
      (∀ e ∈ usedEdges N, e ⊆ ({x, y, z1, z2} : Blk)) := by
  have hFx : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFy6 : (freeC c y).card = 6 := by have := card_freeC hc y; omega
  have hFz1 : (freeC c z1).card = 5 := by have := card_freeC hc z1; omega
  have hFz2 : (freeC c z2).card = 5 := by have := card_freeC hc z2; omega
  obtain ⟨Fy5, hFy5_sub, hFy5_card⟩ := exists_subset_card_eq (by omega : 5 ≤ (freeC c y).card)
  obtain ⟨c12, c13, c23, cx1, cx2, cx3, hc12, hc13, hc23, hcx1, hcx2, hcx3,
    hx12, hx13, hx23, hx1_12, hx1_13, h12_13, hx2_12, hx2_23, h12_23, hx3_13, hx3_23, h13_23⟩ :=
    list_edge_color_K4 hFx hFy5_card hFz1 hFz2
  -- Map: 1 -> y, 2 -> z1, 3 -> z2, x -> x!
  -- Edges: {x,y}:cx1, {x,z1}:cx2, {x,z2}:cx3, {y,z1}:c12, {y,z2}:c13, {z1,z2}:c23
  set L : Blk := {x, y, z1, z2}
  let optEdge (a b : Pt) (col : Col7) (N : Col7 → Spc) : Col7 → Spc :=
    if b ∈ pNbr T a then addEdge N col a b else N
  have hopt_compat : ∀ (N : Col7 → Spc) (hN : Compat7 T c N) (a b : Pt) (col : Col7),
      a ≠ b → col ∈ freeC c a → col ∈ freeC c b →
      a ∉ usedV N col → b ∉ usedV N col → ({a, b} : Blk) ∉ usedEdges N →
      Compat7 T c (optEdge a b col N) := fun N hN a b col hab hca hcb haN hbN hnew => by
    dsimp only [optEdge]; split_ifs with hp
    · exact compat7_addEdge hT hN hab hp (mem_freeC_iff.mp hca) (mem_freeC_iff.mp hcb) haN hbN hnew
    · exact hN
  have hopt_usedV : ∀ (N : Col7 → Spc) (a b : Pt) (col i : Col7),
      usedV (optEdge a b col N) i ⊆ usedV N i ∪ (if i = col then ({a, b} : Blk) else ∅) := fun N a b col i v hv => by
    dsimp only [optEdge] at hv; split_ifs at hv with hp
    · rw [usedV_addEdge] at hv; split_ifs at hv with hic
      · simp only [mem_insert] at hv; rcases hv with rfl | rfl | hvN
        · exact mem_union_right _ (by rw [if_pos hic]; simp)
        · exact mem_union_right _ (by rw [if_pos hic]; simp)
        · exact mem_union_left _ hvN
      · exact mem_union_left _ hv
    · exact mem_union_left _ hv
  have hopt_usedE : ∀ (N : Col7 → Spc) (a b : Pt) (col : Col7),
      usedEdges (optEdge a b col N) = if b ∈ pNbr T a then insert ({a, b} : Blk) (usedEdges N) else usedEdges N := by
    intro N a b col; dsimp only [optEdge]; split_ifs with hp
    · exact usedEdges_addEdge N col a b
    · rfl
  let N0 : Col7 → Spc := fun _ => ∅
  have hN0 : Compat7 T c N0 := compat7_empty c
  let N1 := optEdge x y cx1 N0
  have hN1 : Compat7 T c N1 := hopt_compat N0 hN0 x y cx1 hxy (mem_inter.mp hcx1).1 (hFy5_sub (mem_inter.mp hcx1).2)
    (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) (not_mem_usedEdges_empty _)
  let N2 := optEdge x z1 cx2 N1
  have hN2 : Compat7 T c N2 := hopt_compat N1 hN1 x z1 cx2 hxz1 (mem_inter.mp hcx2).1 (mem_inter.mp hcx2).2
    (fun h => by rcases mem_union.mp (hopt_usedV N0 x y cx1 cx2 h) with h0 | h1; exact not_mem_usedV_empty _ _ h0; rw [if_neg hx12.symm] at h1; exact notMem_empty _ h1)
    (fun h => by rcases mem_union.mp (hopt_usedV N0 x y cx1 cx2 h) with h0 | h1; exact not_mem_usedV_empty _ _ h0; rw [if_neg hx12.symm] at h1; exact notMem_empty _ h1)
    (fun h => by rw [hopt_usedE] at h; split_ifs at h; rcases mem_insert.mp h with heq | h0; exact pair_ne_left_eq hxz1 hyz1.symm hxy heq; exact not_mem_usedEdges_empty _ h0; exact not_mem_usedEdges_empty _ h)
  let N3 := optEdge x z2 cx3 N2
  have hN3 : Compat7 T c N3 := hopt_compat N2 hN2 x z2 cx3 hxz2 (mem_inter.mp hcx3).1 (mem_inter.mp hcx3).2
    (fun h => by
      rcases mem_union.mp (hopt_usedV N1 x z1 cx2 cx3 h) with h1 | h2
      · rcases mem_union.mp (hopt_usedV N0 x y cx1 cx3 h1) with h0 | h1'
        · exact not_mem_usedV_empty _ _ h0
        · rw [if_neg hx13.symm] at h1'; exact notMem_empty _ h1'
      · rw [if_neg hx23.symm] at h2; exact notMem_empty _ h2)
    (fun h => by
      rcases mem_union.mp (hopt_usedV N1 x z1 cx2 cx3 h) with h1 | h2
      · rcases mem_union.mp (hopt_usedV N0 x y cx1 cx3 h1) with h0 | h1'
        · exact not_mem_usedV_empty _ _ h0
        · rw [if_neg hx13.symm] at h1'; exact notMem_empty _ h1'
      · rw [if_neg hx23.symm] at h2; exact notMem_empty _ h2)
    (fun h => by
      rw [hopt_usedE] at h; split_ifs at h with h2
      · rcases mem_insert.mp h with heq | h'
        · exact pair_ne_left_eq hxz2 hz12.symm hxz1 heq
        · rw [hopt_usedE] at h'; split_ifs at h'
          · rcases mem_insert.mp h' with heq | h0; exact pair_ne_left_eq hxz2 hyz2.symm hxy heq; exact not_mem_usedEdges_empty _ h0
          · exact not_mem_usedEdges_empty _ h'
      · rw [hopt_usedE] at h; split_ifs at h
        · rcases mem_insert.mp h with heq | h0; exact pair_ne_left_eq hxz2 hyz2.symm hxy heq; exact not_mem_usedEdges_empty _ h0
        · exact not_mem_usedEdges_empty _ h)
  -- Helper: check u ∉ usedV N3 col when col ∈ {c12, c13, c23} and u ∈ {y, z1, z2}
  have hnot_N3 : ∀ (col : Col7) (u : Pt), u ≠ x → (col = cx1 → u ≠ y) → (col = cx2 → u ≠ z1) → (col = cx3 → u ≠ z2) →
      u ∉ usedV N3 col := fun col u hux h1 h2 h3 hu => by
    rcases mem_union.mp (hopt_usedV N2 x z2 cx3 col hu) with h' | h''
    · rcases mem_union.mp (hopt_usedV N1 x z1 cx2 col h') with h''1 | h''2
      · rcases mem_union.mp (hopt_usedV N0 x y cx1 col h''1) with h0 | h''3
        · exact not_mem_usedV_empty _ _ h0
        · split_ifs at h''3 with heq
          · simp only [mem_insert, mem_singleton] at h''3; rcases h''3 with rfl | rfl; exact hux rfl; exact h1 heq rfl
          · exact notMem_empty _ h''3
      · split_ifs at h''2 with heq
        · simp only [mem_insert, mem_singleton] at h''2; rcases h''2 with rfl | rfl; exact hux rfl; exact h2 heq rfl
        · exact notMem_empty _ h''2
    · split_ifs at h'' with heq
      · simp only [mem_insert, mem_singleton] at h''; rcases h'' with rfl | rfl; exact hux rfl; exact h3 heq rfl
      · exact notMem_empty _ h''
  have hnot_E3 : ∀ (a b : Pt), a ≠ x → b ≠ x → ({a, b} : Blk) ∉ usedEdges N3 := fun a b hax hbx he => by
    have hsub : ∀ e ∈ usedEdges N3, x ∈ e := fun e h => by
      rw [hopt_usedE] at h; split_ifs at h
      · rcases mem_insert.mp h with rfl | h; simp
        rw [hopt_usedE] at h; split_ifs at h
        · rcases mem_insert.mp h with rfl | h; simp
          rw [hopt_usedE] at h; split_ifs at h
          · rcases mem_insert.mp h with rfl | h; simp; exact absurd h (not_mem_usedEdges_empty _)
          · exact absurd h (not_mem_usedEdges_empty _)
        · rw [hopt_usedE] at h; split_ifs at h
          · rcases mem_insert.mp h with rfl | h; simp; exact absurd h (not_mem_usedEdges_empty _)
          · exact absurd h (not_mem_usedEdges_empty _)
      · rw [hopt_usedE] at h; split_ifs at h
        · rcases mem_insert.mp h with rfl | h; simp
          rw [hopt_usedE] at h; split_ifs at h
          · rcases mem_insert.mp h with rfl | h; simp; exact absurd h (not_mem_usedEdges_empty _)
          · exact absurd h (not_mem_usedEdges_empty _)
        · rw [hopt_usedE] at h; split_ifs at h
          · rcases mem_insert.mp h with rfl | h; simp; exact absurd h (not_mem_usedEdges_empty _)
          · exact absurd h (not_mem_usedEdges_empty _)
    have hx_in := hsub {a, b} he
    simp only [mem_insert, mem_singleton] at hx_in
    exact hx_in.elim hax.symm hbx.symm
  let N4 := optEdge y z1 c12 N3
  have hN4 : Compat7 T c N4 := hopt_compat N3 hN3 y z1 c12 hyz1 (hFy5_sub (mem_inter.mp hc12).1) (mem_inter.mp hc12).2
    (hnot_N3 c12 y hxy.symm (fun h => absurd h.symm hx1_12) (fun _ => hyz1) (fun _ => hyz2))
    (hnot_N3 c12 z1 hxz1.symm (fun _ => hyz1.symm) (fun h => absurd h.symm hx2_12) (fun _ => hz12))
    (hnot_E3 y z1 hxy.symm hxz1.symm)
  let N5 := optEdge y z2 c13 N4
  have hN5 : Compat7 T c N5 := hopt_compat N4 hN4 y z2 c13 hyz2 (hFy5_sub (mem_inter.mp hc13).1) (mem_inter.mp hc13).2
    (fun h => by
      rcases mem_union.mp (hopt_usedV N3 y z1 c12 c13 h) with h3 | h4
      · exact hnot_N3 c13 y hxy.symm (fun h => absurd h.symm hx1_13) (fun _ => hyz1) (fun _ => hyz2) h3
      · rw [if_neg h12_13.symm] at h4; exact notMem_empty _ h4)
    (fun h => by
      rcases mem_union.mp (hopt_usedV N3 y z1 c12 c13 h) with h3 | h4
      · exact hnot_N3 c13 z2 hxz2.symm (fun _ => hyz2.symm) (fun _ => hz12.symm) (fun h => absurd h.symm hx3_13) h3
      · rw [if_neg h12_13.symm] at h4; exact notMem_empty _ h4)
    (fun h => by
      rw [hopt_usedE] at h; split_ifs at h
      · rcases mem_insert.mp h with heq | h3
        · exact pair_ne_left_eq hyz2 hz12.symm hyz1 heq
        · exact hnot_E3 y z2 hxy.symm hxz2.symm h3
      · exact hnot_E3 y z2 hxy.symm hxz2.symm h)
  let N6 := optEdge z1 z2 c23 N5
  have hN6 : Compat7 T c N6 := hopt_compat N5 hN5 z1 z2 c23 hz12 (mem_inter.mp hc23).1 (mem_inter.mp hc23).2
    (fun h => by
      rcases mem_union.mp (hopt_usedV N4 y z2 c13 c23 h) with h4 | h5
      · rcases mem_union.mp (hopt_usedV N3 y z1 c12 c23 h4) with h3 | h4'
        · exact hnot_N3 c23 z1 hxz1.symm (fun _ => hyz1.symm) (fun h => absurd h.symm hx2_23) (fun _ => hz12) h3
        · rw [if_neg h12_23.symm] at h4'; exact notMem_empty _ h4'
      · rw [if_neg h13_23.symm] at h5; exact notMem_empty _ h5)
    (fun h => by
      rcases mem_union.mp (hopt_usedV N4 y z2 c13 c23 h) with h4 | h5
      · rcases mem_union.mp (hopt_usedV N3 y z1 c12 c23 h4) with h3 | h4'
        · exact hnot_N3 c23 z2 hxz2.symm (fun _ => hyz2.symm) (fun _ => hz12.symm) (fun h => absurd h.symm hx3_23) h3
        · rw [if_neg h12_23.symm] at h4'; exact notMem_empty _ h4'
      · rw [if_neg h13_23.symm] at h5; exact notMem_empty _ h5)
    (fun h => by
      rw [hopt_usedE] at h; split_ifs at h
      · rcases mem_insert.mp h with heq | h4
        · exact pair_ne_right_eq hz12 hyz1.symm hyz2.symm heq
        · rw [hopt_usedE] at h4; split_ifs at h4
          · rcases mem_insert.mp h4 with heq | h3
            · exact pair_ne_of_not_eq hz12 (by rintro (⟨h1, _⟩ | ⟨_, h1⟩); exact hyz1.symm h1; exact hyz2.symm h1) heq
            · exact hnot_E3 z1 z2 hxz1.symm hxz2.symm h3
          · exact hnot_E3 z1 z2 hxz1.symm hxz2.symm h4
      · rw [hopt_usedE] at h; split_ifs at h
        · rcases mem_insert.mp h with heq | h3
          · exact pair_ne_of_not_eq hz12 (by rintro (⟨h1, _⟩ | ⟨_, h1⟩); exact hyz1.symm h1; exact hyz2.symm h1) heq
          · exact hnot_E3 z1 z2 hxz1.symm hxz2.symm h3
        · exact hnot_E3 z1 z2 hxz1.symm hxz2.symm h)
  -- Exact characterization of usedEdges N6!
  have hmem_opt : ∀ (N : Col7 → Spc) (a b : Pt) (col : Col7) (e : Blk),
      e ∈ usedEdges (optEdge a b col N) ↔ (e = {a, b} ∧ b ∈ pNbr T a) ∨ e ∈ usedEdges N := fun N a b col e => by
    rw [hopt_usedE]; split_ifs with hp
    · rw [mem_insert]; exact ⟨fun h => h.imp (fun heq => ⟨heq, hp⟩) id, fun h => h.imp And.left id⟩
    · exact ⟨Or.inr, fun h => h.elim (fun ⟨_, h'⟩ => absurd h' hp) id⟩
  have hE6_iff : ∀ e : Blk, e ∈ usedEdges N6 ↔
      (e = {x, y} ∧ y ∈ pNbr T x) ∨ (e = {x, z1} ∧ z1 ∈ pNbr T x) ∨ (e = {x, z2} ∧ z2 ∈ pNbr T x) ∨
      (e = {y, z1} ∧ z1 ∈ pNbr T y) ∨ (e = {y, z2} ∧ z2 ∈ pNbr T y) ∨ (e = {z1, z2} ∧ z2 ∈ pNbr T z1) := by
    intro e
    dsimp only [N6, N5, N4, N3, N2, N1]
    rw [hmem_opt, hmem_opt, hmem_opt, hmem_opt, hmem_opt, hmem_opt]
    simp only [N0, usedEdges_empty, notMem_empty, or_false]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rintro (h | h | h | h | h | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  have hE6_subL : ∀ e ∈ usedEdges N6, e ⊆ L := fun e he => by
    rcases (hE6_iff e).mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      (intro w hw; simp only [L, mem_insert, mem_singleton] at hw ⊢; tauto)
  have hV6_subL : ∀ i, usedV N6 i ⊆ L := fun i v hv => by
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
    exact hE6_subL e (mem_biUnion.mpr ⟨i, mem_univ i, he⟩) hve
  have hE6_cov : ∀ u ∈ L, ∀ v ∈ L, v ∈ pNbr T u → ({u, v} : Blk) ∈ usedEdges N6 := fun u hu v hv hvp => by
    have huv : u ≠ v := (mem_filter.mp hvp).2.1.symm
    simp only [L, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl huv
    all_goals rw [hE6_iff]
    · exact Or.inl ⟨rfl, hvp⟩
    · exact Or.inr (Or.inl ⟨rfl, hvp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hvp⟩))
    · exact Or.inl ⟨E19K7Core.pair_comm _ _, E19Leaf8_14.pNbr_symm hvp⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hvp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hvp⟩))))
    · exact Or.inr (Or.inl ⟨E19K7Core.pair_comm _ _, E19Leaf8_14.pNbr_symm hvp⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨E19K7Core.pair_comm _ _, E19Leaf8_14.pNbr_symm hvp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hvp⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨E19K7Core.pair_comm _ _, E19Leaf8_14.pNbr_symm hvp⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨E19K7Core.pair_comm _ _, E19Leaf8_14.pNbr_symm hvp⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨E19K7Core.pair_comm _ _, E19Leaf8_14.pNbr_symm hvp⟩))))
  have hdeg_eq : ∀ u ∈ L, degN N6 u = (pNbr T u ∩ L).card := fun u hu => by
    unfold degN d
    have hcard2 : ∀ e ∈ (usedEdges N6).filter (fun e => u ∈ e), e.card = 2 := fun e he => by
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp he).1
      exact (mem_filter.mp (hN6.sub i hi)).2
    refine card_bij (fun e he => Classical.choose (pair_other (hcard2 e he) (mem_filter.mp he).2)) ?_ ?_ ?_
    · intro e he
      have hspec := Classical.choose_spec (pair_other (hcard2 e he) (mem_filter.mp he).2)
      set v := Classical.choose (pair_other (hcard2 e he) (mem_filter.mp he).2)
      have hv_in : v ∈ e := hspec.2 ▸ (by simp)
      have heP : e ∈ PairsLocal (complete T) := by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp he).1; exact hN6.sub i hi
      have hvp : v ∈ pNbr T u := mem_filter.mpr ⟨mem_univ v, hspec.1,
        (mem_pairs_complete hT hspec.1.symm).mp (hspec.2 ▸ heP)⟩
      exact mem_inter.mpr ⟨hvp, hE6_subL e (mem_filter.mp he).1 hv_in⟩
    · intro e1 he1 e2 he2 heq
      have hs1 := Classical.choose_spec (pair_other (hcard2 e1 he1) (mem_filter.mp he1).2)
      have hs2 := Classical.choose_spec (pair_other (hcard2 e2 he2) (mem_filter.mp he2).2)
      exact hs1.2.trans ((congrArg (fun v => ({u, v} : Blk)) heq).trans hs2.2.symm)
    · intro v hv
      obtain ⟨hvp, hvL⟩ := mem_inter.mp hv
      have huv : v ≠ u := (mem_filter.mp hvp).2.1
      have he_mem : ({u, v} : Blk) ∈ (usedEdges N6).filter fun e => u ∈ e :=
        mem_filter.mpr ⟨hE6_cov u hu v hvL hvp, by simp⟩
      refine ⟨{u, v}, he_mem, ?_⟩
      have hs := Classical.choose_spec (pair_other (hcard2 {u, v} he_mem) (mem_filter.mp he_mem).2)
      set w := Classical.choose (pair_other (hcard2 {u, v} he_mem) (mem_filter.mp he_mem).2)
      have hin : w ∈ ({u, v} : Blk) := hs.2.symm ▸ (by simp : w ∈ ({u, w} : Blk))
      simp only [mem_insert, mem_singleton] at hin
      exact hin.resolve_left hs.1
  have hfree_eq : ∀ u ∈ L, ((freeC c u).filter fun i => u ∉ usedV N6 i).card + degN N6 u = (freeC c u).card := fun u _ => by
    have hsub_u : (univ.filter fun i : Col7 => u ∈ usedV N6 i) ⊆ freeC c u := fun i hi => by
      obtain ⟨e, he, hue⟩ := mem_biUnion.mp (mem_filter.mp hi).2
      refine mem_freeC_iff.mpr (mem_uncV.mpr fun A hA huA => ?_)
      exact disjoint_left.mp (hN6.avoid A e (hA.symm ▸ he)) huA hue
    have hcard_u : (univ.filter fun i : Col7 => u ∈ usedV N6 i).card = degN N6 u := by
      unfold degN d
      refine card_bij (fun i hi => Classical.choose (mem_biUnion.mp (mem_filter.mp hi).2)) ?_ ?_ ?_
      · intro i hi
        have hs := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp hi).2)
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hs.1⟩, hs.2⟩
      · intro i1 h1 i2 h2 heq
        have hs1 := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp h1).2)
        have hs2 := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp h2).2)
        by_contra hne
        exact disjoint_left.mp (hN6.disj i1 i2 hne) hs1.1 (heq ▸ hs2.1)
      · intro e he
        obtain ⟨heU, hue⟩ := mem_filter.mp he
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp heU
        have him : i ∈ univ.filter fun j : Col7 => u ∈ usedV N6 j :=
          mem_filter.mpr ⟨mem_univ i, mem_biUnion.mpr ⟨e, hi, hue⟩⟩
        refine ⟨i, him, ?_⟩
        have hs := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp him).2)
        by_contra hne
        exact disjoint_left.mp (hN6.match_ i _ hs.1 e hi hne) hs.2 hue
    have hsp := card_sdiff_add_card_eq_card hsub_u
    have heq : freeC c u \ (univ.filter fun i : Col7 => u ∈ usedV N6 i) = (freeC c u).filter fun i => u ∉ usedV N6 i := by
      ext i; simp only [mem_sdiff, mem_filter, mem_univ, true_and]
    rw [heq, hcard_u] at hsp; exact hsp
  exact ⟨N6, hN6, hV6_subL, hE6_cov, hdeg_eq, hfree_eq, hE6_subL⟩

set_option maxHeartbeats 800000 in
/-- Helper: one `hall_star` step from `u ∈ L` into `U = pNbr T u \ L` with `F = freeC_unused u`,
tracking `M` bounded by sum of previous stars! -/
lemma solve_13_L4 {T : Spc} (hT : Packing T) (h13 : T.card = 13) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {x y z1 z2 : Pt} (hxy : x ≠ y) (hxz1 : x ≠ z1) (hxz2 : x ≠ z2)
    (hyz1 : y ≠ z1) (hyz2 : y ≠ z2) (hz12 : z1 ≠ z2)
    (hx : d T x = 1) (hy : d T y = 1) (hz1 : d T z1 = 2) (hz2 : d T z2 = 2)
    (hge3 : ∀ v, v ≠ x → v ≠ y → v ≠ z1 → v ≠ z2 → 3 ≤ d T v) :
    SaturatedRecovery T := by
  set L : Blk := {x, y, z1, z2}
  have hL4 : L.card = 4 := by
    rw [card_insert_of_notMem (by simp [hxy, hxz1, hxz2]),
      card_insert_of_notMem (by simp [hyz1, hyz2]), card_pair hz12]
  have hV8 : (univ \ L).card = 8 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hL4]
  obtain ⟨hsum13, hA12, h3H, hH_le⟩ := pair_count_outside_L hT L
  have hsumL6 : ∑ v ∈ L, d T v = 6 := by
    rw [sum_insert (by simp [hxy, hxz1, hxz2]), sum_insert (by simp [hyz1, hyz2]), sum_pair hz12]; omega
  rw [h13] at hsum13; rw [hsumL6] at hA12; rw [hV8] at h3H hH_le
  change 3 * _ + _ ≤ 28 at h3H; change 3 * _ ≤ 24 at hH_le
  obtain ⟨NL, hNL, hVL, hEL_cov, hdegL, hfreeL, hEL_sub⟩ :=
    k4_sub_matching hT hc hxy hxz1 hxz2 hyz1 hyz2 hz12 hx hy hz1 hz2
  have hnot_E_NL : ∀ u ∈ L, ∀ v ∉ L, ({u, v} : Blk) ∉ usedEdges NL := fun u _ v hvL h =>
    hvL (hEL_sub {u, v} h (by simp))
  have hM_NL : ∀ (U : Blk), Disjoint U L → ∀ i : Col7, (U ∩ usedV NL i).card = 0 := fun U hdisj i =>
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv =>
      disjoint_left.mp hdisj (mem_inter.mp hv).1 (hVL i (mem_inter.mp hv).2))
  have hU_card : ∀ u ∈ L, (pNbr T u \ L).card + degN NL u = 11 - 2 * d T u := fun u hu => by
    have hsp := card_sdiff_add_card_inter (pNbr T u) L
    have hp := card_pNbr hT u
    have hdl := hdegL u hu
    change degN NL u = (pNbr T u ∩ L).card at hdl; omega
  have hFx_free : ∀ u ∈ L, ((freeC c u).filter fun i => u ∉ usedV NL i).card + degN NL u = 7 - d T u := fun u hu => by
    have h1 := hfreeL u hu; have h2 := card_freeC hc u; omega
  have hdisj_U : ∀ u, Disjoint (pNbr T u \ L) L := fun u => disjoint_sdiff_self_left
  -- Two cases: A2 = 0 (K4!) or A2 = 1 (H0 = 8, A1 = 4 -> PV = 0 -> S3 = ∅!)
  set A2 := T.filter fun t => 2 ≤ (t ∩ L).card
  by_cases hA2_0 : A2.card = 0
  · -- Pairs[L] = K4: degN NL u = 3 for all u ∈ L!
    have hall_p : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → v ∈ pNbr T u := fun u hu v hv huv => by
      refine mem_filter.mpr ⟨mem_univ v, huv.symm, fun t ht ⟨hut, hvt⟩ => ?_⟩
      have h2 : 2 ≤ (t ∩ L).card := by
        have hsub : ({u, v} : Blk) ⊆ t ∩ L := insert_subset_iff.mpr
          ⟨mem_inter.mpr ⟨hut, hu⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hvt, hv⟩)⟩
        simpa [card_pair huv] using card_le_card hsub
      have htA2 : t ∈ A2 := mem_filter.mpr ⟨ht, h2⟩
      rw [card_eq_zero.mp hA2_0] at htA2; exact notMem_empty t htA2
    have hdeg3 : ∀ u ∈ L, degN NL u = 3 := fun u hu => by
      rw [hdegL u hu]
      have heq : pNbr T u ∩ L = L.erase u := by
        ext v; simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨hp, hv⟩ => ⟨(mem_filter.mp hp).2.1, hv⟩, fun ⟨hvu, hv⟩ => ⟨hall_p u hu v hv hvu.symm, hv⟩⟩
      rw [heq, card_erase_of_mem hu, hL4]
    -- x gets 2 via hall_star_6_3_2_zero (M=0), y gets 1 via hall_star_6_3_1 (M<=2)!
    set Fx := (freeC c x).filter fun i => x ∉ usedV NL i
    set Ux := pNbr T x \ L
    have hFx3 : Fx.card = 3 := by
      have h1 := hFx_free x (by simp [L]); change Fx.card + degN NL x = 7 - d T x at h1
      have h2 := hdeg3 x (by simp [L]); omega
    have hUx6 : 6 ≤ Ux.card := by
      have h1 := hU_card x (by simp [L]); change Ux.card + degN NL x = 11 - 2 * d T x at h1
      have h2 := hdeg3 x (by simp [L]); omega
    obtain ⟨Kx, fx, hKxF, hKx2, hfxU, _, hN1, hdeg1, hdeg1_le⟩ :=
      hall_star_6_3_2_zero hT hc hpair hNL hFx3 hUx6
        (sum_eq_zero fun i _ => hM_NL Ux (hdisj_U x) i)
        (fun i hi => ⟨mem_freeC_iff.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩)
        sdiff_subset (fun v hv => hnot_E_NL x (by simp [L]) v (mem_sdiff.mp hv).2)
    set N1 := addStar NL x Kx fx
    set Fy := (freeC c y).filter fun i => y ∉ usedV NL i
    set Uy := pNbr T y \ L
    have hFy3 : Fy.card = 3 := by
      have h1 := hFx_free y (by simp [L]); change Fy.card + degN NL y = 7 - d T y at h1
      have h2 := hdeg3 y (by simp [L]); omega
    have hUy6 : 6 ≤ Uy.card := by
      have h1 := hU_card y (by simp [L]); change Uy.card + degN NL y = 11 - 2 * d T y at h1
      have h2 := hdeg3 y (by simp [L]); omega
    have hMy : ∑ i ∈ Fy, (Uy ∩ usedV N1 i).card ≤ 2 := by
      have hle : ∀ i ∈ Fy, (Uy ∩ usedV N1 i).card ≤ if i ∈ Kx then 1 else 0 := fun i _ => by
        split_ifs with hiK
        · have hsub : Uy ∩ usedV N1 i ⊆ {fx i} := fun v hv => by
            obtain ⟨hvU, hv1⟩ := mem_inter.mp hv
            rcases mem_union.mp (usedV_addStar_sub NL x Kx fx i hv1) with hv0 | hvxf
            · exact absurd (hVL i hv0) (mem_sdiff.mp hvU).2
            · rw [if_pos hiK] at hvxf; simp only [mem_insert, mem_singleton] at hvxf
              rcases hvxf with rfl | rfl
              · exact absurd (by simp [L]) (mem_sdiff.mp hvU).2
              · exact mem_singleton_self _
          exact (card_le_card hsub).trans (by simp)
        · have hemp : Uy ∩ usedV N1 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            rcases mem_union.mp (usedV_addStar_sub NL x Kx fx i (mem_inter.mp hv).2) with hv0 | hvxf
            · exact (mem_sdiff.mp (mem_inter.mp hv).1).2 (hVL i hv0)
            · rw [if_neg hiK] at hvxf; exact notMem_empty v hvxf
          rw [hemp, card_empty]
      calc ∑ i ∈ Fy, (Uy ∩ usedV N1 i).card ≤ ∑ i ∈ Fy, (if i ∈ Kx then 1 else 0) := sum_le_sum hle
        _ = (Fy ∩ Kx).card := by rw [← card_filter, filter_mem_eq_inter]
        _ ≤ Kx.card := card_le_card inter_subset_right
        _ ≤ 2 := by omega
    obtain ⟨Ky, fy, _, hKy1, _, _, hN2, hdeg2, hdeg2_le⟩ :=
      hall_star_6_3_1 hT hc hpair hN1 hFy3 hUy6 hMy
        (fun i hi => ⟨mem_freeC_iff.mp (mem_filter.mp hi).1, fun hy1 => by
          rcases mem_union.mp (usedV_addStar_sub NL x Kx fx i hy1) with hy0 | hyxf
          · exact (mem_filter.mp hi).2 hy0
          · split_ifs at hyxf with hiK
            · simp only [mem_insert, mem_singleton] at hyxf
              rcases hyxf with h' | h'; exact hxy h'.symm; exact (mem_sdiff.mp (hfxU i hiK).1).2 (h' ▸ (by simp [L]))
            · exact notMem_empty y hyxf⟩)
        sdiff_subset
        (fun v hv hy1 => by
          rcases mem_union.mp (usedEdges_addStar_sub NL x Kx fx hy1) with h0 | h1
          · exact hnot_E_NL y (by simp [L]) v (mem_sdiff.mp hv).2 h0
          · obtain ⟨j, _, heq⟩ := mem_image.mp h1
            have hx_in : x ∈ ({y, v} : Blk) := heq ▸ (by simp)
            simp only [mem_insert, mem_singleton] at hx_in
            exact hx_in.elim hxy (fun h => (mem_sdiff.mp hv).2 (h ▸ (by simp [L]))))
    set N2 := addStar N1 y Ky fy
    have hdx5 : 5 ≤ degN N2 x := by have := hdeg3 x (by simp [L]); have := hdeg2_le x; omega
    have hdy4 : 4 ≤ degN N2 y := by have := hdeg3 y (by simp [L]); have := hdeg1_le y; omega
    have hdz1 : 3 ≤ degN N2 z1 := by have := hdeg3 z1 (by simp [L]); have := hdeg1_le z1; have := hdeg2_le z1; omega
    have hdz2 : 3 ≤ degN N2 z2 := by have := hdeg3 z2 (by simp [L]); have := hdeg1_le z2; have := hdeg2_le z2; omega
    refine recovery_of_hard_star hT hc hN2 ?_ ?_ y ?_
    · intro v hv1
      by_cases h1 : v = x; exact h1 ▸ (by omega)
      by_cases h2 : v = y; exact h2 ▸ hdy4
      by_cases h3 : v = z1; subst h3; omega
      by_cases h4 : v = z2; subst h4; omega
      have := hge3 v h1 h2 h3 h4; omega
    · intro v hv2
      by_cases h1 : v = x; subst h1; omega
      by_cases h2 : v = y; subst h2; omega
      by_cases h3 : v = z1; exact h3 ▸ (by omega)
      by_cases h4 : v = z2; exact h4 ▸ (by omega)
      have := hge3 v h1 h2 h3 h4; omega
    · intro a b hab _ _ ha5 hb5 hsum
      have hna : a ≠ x ∧ a ≠ z1 ∧ a ≠ z2 := ⟨fun h => by subst h; have := degE_eq hT hN2 a; omega,
        fun h => by subst h; have := degE_eq hT hN2 a; omega,
        fun h => by subst h; have := degE_eq hT hN2 a; omega⟩
      have hnb : b ≠ x ∧ b ≠ z1 ∧ b ≠ z2 := ⟨fun h => by subst h; have := degE_eq hT hN2 b; omega,
        fun h => by subst h; have := degE_eq hT hN2 b; omega,
        fun h => by subst h; have := degE_eq hT hN2 b; omega⟩
      by_cases hay : a = y; exact Or.inl hay
      by_cases hby : b = y; exact Or.inr hby
      have := hge3 a hna.1 hay hna.2.1 hna.2.2; have := hge3 b hnb.1 hby hnb.2.1 hnb.2.2; omega
  · -- A2.card = 1 -> H0 = 8, A1 = 4 -> PV = 0 -> EVERY v ∉ L has d T v >= 4 (NEVER TIGHT!)
    have hA2_1 : A2.card = 1 := by omega
    have hPV0 : ((PairsLocal (complete T)).filter fun e => e ⊆ univ \ L).card = 0 := by
      have h := unc_pairs_V_card hT L
      dsimp only at h
      rw [hV8] at h; change _ + (3 * _ + _) = 28 at h; omega
    have hge4 : ∀ v, v ∉ L → 4 ≤ d T v := fun v hvL => by
      have hsub : pNbr T v ⊆ L := fun w hw => by
        by_contra hwL
        have hwv : w ≠ v := (mem_filter.mp hw).2.1
        have heP : ({v, w} : Blk) ∈ PairsLocal (complete T) :=
          (mem_pairs_complete hT hwv.symm).mpr (mem_filter.mp hw).2.2
        have hePV : ({v, w} : Blk) ∈ (PairsLocal (complete T)).filter fun e => e ⊆ univ \ L :=
          mem_filter.mpr ⟨heP, insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvL⟩,
            singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ w, hwL⟩)⟩⟩
        rw [card_eq_zero.mp hPV0] at hePV; exact notMem_empty _ hePV
      have hp := card_pNbr hT v; have hle := (card_le_card hsub).trans hL4.le; omega
    -- Helper: once N extends NL with degN >= 4 on x, y and degN >= 2 on z1, z2, S3 = ∅ -> SaturatedRecovery T!
    have finish : ∀ (N : Col7 → Spc), Compat7 T c N → usedEdges NL ⊆ usedEdges N →
        4 ≤ degN N x → 4 ≤ degN N y → 2 ≤ degN N z1 → 2 ≤ degN N z2 → SaturatedRecovery T :=
      fun N hN hsup hdx hdy hdz1 hdz2 => by
        refine recovery_of_hard_star hT hc hN ?_ ?_ x ?_
        · intro v hv1
          by_cases h1 : v = x; exact h1 ▸ hdx
          by_cases h2 : v = y; exact h2 ▸ hdy
          by_cases h3 : v = z1; subst h3; omega
          by_cases h4 : v = z2; subst h4; omega
          have := hge4 v (by simp [L, h1, h2, h3, h4]); omega
        · intro v hv2
          by_cases h1 : v = x; subst h1; omega
          by_cases h2 : v = y; subst h2; omega
          by_cases h3 : v = z1; exact h3 ▸ hdz1
          by_cases h4 : v = z2; exact h4 ▸ hdz2
          have := hge4 v (by simp [L, h1, h2, h3, h4]); omega
        · intro a b hab hbp hnu ha5 hb5 _
          have haL : a ∈ L := by by_contra h; have := hge4 a h; have := degE_eq hT hN a; omega
          have hbL : b ∈ L := by by_contra h; have := hge4 b h; have := degE_eq hT hN b; omega
          exact absurd (hsup (hEL_cov a haL b hbL hbp)) hnu
    -- Helper: reusable 1-step star addition from u ∈ L into U = pNbr T u \ L!
    -- Even better: characterize degN NL u from the unique triple t0 ∈ A2!
    obtain ⟨t0, ht0_eq⟩ := card_eq_one.mp hA2_1
    have ht0_in := mem_filter.mp (show t0 ∈ A2 by rw [ht0_eq]; simp)
    have hdeg_of_t0 : ∀ u ∈ L, degN NL u = 3 - (if u ∈ t0 then (t0 ∩ L).card - 1 else 0) := fun u hu => by
      rw [hdegL u hu]
      have heq : pNbr T u ∩ L = if u ∈ t0 then L \ t0 else L.erase u := by
        ext v; split_ifs with hut0
        · simp only [mem_inter, mem_sdiff]
          constructor
          · rintro ⟨hvp, hvL⟩
            exact ⟨hvL, fun hvt0 => (mem_filter.mp hvp).2.2 t0 ht0_in.1 ⟨hut0, hvt0⟩⟩
          · rintro ⟨hvL, hvnt0⟩
            have hvu : v ≠ u := fun h => hvnt0 (h ▸ hut0)
            refine ⟨mem_filter.mpr ⟨mem_univ v, hvu, fun t ht ⟨hut, hvt⟩ => ?_⟩, hvL⟩
            have h2 : 2 ≤ (t ∩ L).card := by
              have hsub : ({u, v} : Blk) ⊆ t ∩ L := insert_subset_iff.mpr
                ⟨mem_inter.mpr ⟨hut, hu⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hvt, hvL⟩)⟩
              simpa [card_pair hvu.symm] using card_le_card hsub
            have htA2 : t ∈ A2 := mem_filter.mpr ⟨ht, h2⟩
            rw [ht0_eq, mem_singleton] at htA2; exact hvnt0 (htA2 ▸ hvt)
        · simp only [mem_inter, mem_erase]
          constructor
          · rintro ⟨hvp, hvL⟩; exact ⟨(mem_filter.mp hvp).2.1, hvL⟩
          · rintro ⟨hvu, hvL⟩
            refine ⟨mem_filter.mpr ⟨mem_univ v, hvu, fun t ht ⟨hut, hvt⟩ => ?_⟩, hvL⟩
            have h2 : 2 ≤ (t ∩ L).card := by
              have hsub : ({u, v} : Blk) ⊆ t ∩ L := insert_subset_iff.mpr
                ⟨mem_inter.mpr ⟨hut, hu⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hvt, hvL⟩)⟩
              simpa [card_pair hvu.symm] using card_le_card hsub
            have htA2 : t ∈ A2 := mem_filter.mpr ⟨ht, h2⟩
            rw [ht0_eq, mem_singleton] at htA2; exact hut0 (htA2 ▸ hut)
      rw [heq]; split_ifs with hut0
      · have hsp := card_sdiff_add_card_inter L t0
        rw [inter_comm, hL4] at hsp
        have hpos : 0 < (t0 ∩ L).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨hut0, hu⟩⟩
        omega
      · rw [card_erase_of_mem hu, hL4]
    have ht0L_le3 : (t0 ∩ L).card ≤ 3 := (card_le_card inter_subset_left).trans (Packing.size hT t0 ht0_in.1).le
    have ht0L_ge2 : 2 ≤ (t0 ∩ L).card := ht0_in.2
    -- Reusable step lemma: given N built from NL + stars of total size m (all outside L, centered at S_done ⊆ L),
    -- add t edges at u ∈ L \ S_done!
    have step_star : ∀ (N : Col7 → Spc) (hN : Compat7 T c N) (S_done : Blk) (m : ℕ),
        (∀ w ∈ L \ S_done, ∀ i : Col7, w ∈ usedV N i → w ∈ usedV NL i) →
        (∀ w ∈ L \ S_done, ∀ v ∉ L, ({w, v} : Blk) ∉ usedEdges N) →
        (∀ (U : Blk), Disjoint U L → ∑ i : Col7, (U ∩ usedV N i).card ≤ m) →
        ∀ u ∈ L \ S_done, ∀ t : ℕ,
        ((t = 1 ∧ 6 ≤ (pNbr T u \ L).card ∧ 3 ≤ ((freeC c u).filter fun i => u ∉ usedV NL i).card ∧ m ≤ 2) ∨
         (t = 2 ∧ 7 ≤ (pNbr T u \ L).card ∧ 4 ≤ ((freeC c u).filter fun i => u ∉ usedV NL i).card ∧ m ≤ 4) ∨
         (t = 3 ∧ 8 ≤ (pNbr T u \ L).card ∧ 5 ≤ ((freeC c u).filter fun i => u ∉ usedV NL i).card ∧ m ≤ 5)) →
        ∃ (N' : Col7 → Spc), Compat7 T c N' ∧ usedEdges N ⊆ usedEdges N' ∧
          degN N' u = degN N u + t ∧ (∀ w, degN N w ≤ degN N' w) ∧
          (∀ w ∈ L \ insert u S_done, ∀ i : Col7, w ∈ usedV N' i → w ∈ usedV NL i) ∧
          (∀ w ∈ L \ insert u S_done, ∀ v ∉ L, ({w, v} : Blk) ∉ usedEdges N') ∧
          (∀ (U : Blk), Disjoint U L → ∑ i : Col7, (U ∩ usedV N' i).card ≤ m + t) := by
      intro N hN S_done m hV_pres hE_pres hM_all u hu t hcase
      have huL : u ∈ L := (mem_sdiff.mp hu).1
      let Fu_all := (freeC c u).filter fun i => u ∉ usedV NL i
      let Uu := pNbr T u \ L
      have hfree_u : ∀ i ∈ Fu_all, u ∈ uncV c i ∧ u ∉ usedV N i := fun i hi =>
        ⟨mem_freeC_iff.mp (mem_filter.mp hi).1, fun h => (mem_filter.mp hi).2 (hV_pres u hu i h)⟩
      have hnew_u : ∀ v ∈ Uu, ({u, v} : Blk) ∉ usedEdges N := fun v hv => hE_pres u hu v (mem_sdiff.mp hv).2
      have hM_sub : ∀ (F : Finset Col7), ∑ i ∈ F, (Uu ∩ usedV N i).card ≤ m := fun F =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun _ _ _ => Nat.zero_le _)).trans (hM_all Uu (hdisj_U u))
      have hwrap : ∀ (K : Finset Col7) (f : Col7 → Pt), K.card = t →
          (∀ i ∈ K, f i ∈ Uu) → Compat7 T c (addStar N u K f) →
          degN (addStar N u K f) u = degN N u + t → (∀ w, degN N w ≤ degN (addStar N u K f) w) →
          ∃ N', Compat7 T c N' ∧ usedEdges N ⊆ usedEdges N' ∧ degN N' u = degN N u + t ∧
            (∀ w, degN N w ≤ degN N' w) ∧
            (∀ w ∈ L \ insert u S_done, ∀ i : Col7, w ∈ usedV N' i → w ∈ usedV NL i) ∧
            (∀ w ∈ L \ insert u S_done, ∀ v ∉ L, ({w, v} : Blk) ∉ usedEdges N') ∧
            (∀ U : Blk, Disjoint U L → ∑ i : Col7, (U ∩ usedV N' i).card ≤ m + t) := by
        intro K f hKt hfU hN' hdu hdle
        refine ⟨addStar N u K f, hN', usedEdges_addStar_sup N u K f, hdu, hdle, ?_, ?_, ?_⟩
        · intro w hw i hwi
          have hwu : w ≠ u := fun h => (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inl h))
          have hwS : w ∈ L \ S_done := mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1, fun h => (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inr h))⟩
          rcases mem_union.mp (usedV_addStar_sub N u K f i hwi) with h1 | h2
          · exact hV_pres w hwS i h1
          · split_ifs at h2 with hiK
            · simp only [mem_insert, mem_singleton] at h2
              rcases h2 with rfl | rfl; exact absurd rfl hwu; exact absurd (mem_sdiff.mp hw).1 (mem_sdiff.mp (hfU i hiK)).2
            · exact absurd h2 (notMem_empty _)
        · intro w hw v hvL he
          have hwu : w ≠ u := fun h => (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inl h))
          have hwS : w ∈ L \ S_done := mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1, fun h => (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inr h))⟩
          rcases mem_union.mp (usedEdges_addStar_sub N u K f he) with h1 | h2
          · exact hE_pres w hwS v hvL h1
          · obtain ⟨j, _, heq⟩ := mem_image.mp h2
            have hu_in : u ∈ ({w, v} : Blk) := heq ▸ (by simp)
            simp only [mem_insert, mem_singleton] at hu_in
            exact hu_in.elim hwu.symm (fun h => hvL (h ▸ huL))
        · intro U hUdisj
          have hle : ∀ i : Col7, (U ∩ usedV (addStar N u K f) i).card ≤
              (U ∩ usedV N i).card + (if i ∈ K then 1 else 0) := fun i => by
            have hsub : U ∩ usedV (addStar N u K f) i ⊆ (U ∩ usedV N i) ∪ (if i ∈ K then {f i} else ∅) := fun v hv => by
              obtain ⟨hvU, hv'⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N u K f i hv') with h1 | h2
              · exact mem_union_left _ (mem_inter.mpr ⟨hvU, h1⟩)
              · split_ifs at h2 with hiK
                · simp only [mem_insert, mem_singleton] at h2
                  rcases h2 with rfl | rfl
                  · exact absurd huL (disjoint_left.mp hUdisj hvU)
                  · exact mem_union_right _ (by rw [if_pos hiK]; exact mem_singleton_self _)
                · exact absurd h2 (notMem_empty _)
            refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
            split_ifs <;> simp
          calc ∑ i : Col7, (U ∩ usedV (addStar N u K f) i).card
              ≤ ∑ i : Col7, ((U ∩ usedV N i).card + (if i ∈ K then 1 else 0)) := sum_le_sum fun i _ => hle i
            _ = (∑ i : Col7, (U ∩ usedV N i).card) + K.card := by
                  rw [sum_add_distrib, ← card_filter, filter_mem_eq_inter, univ_inter]
            _ ≤ m + t := Nat.add_le_add (hM_all U hUdisj) hKt.le
      rcases hcase with ⟨rfl, hU6, hF3, hm2⟩ | ⟨rfl, hU7, hF4, hm4⟩ | ⟨rfl, hU8, hF5, hm5⟩
      · obtain ⟨F, hFF, hF3'⟩ := exists_subset_card_eq hF3
        obtain ⟨K, f, _, hK1, hfU, _, hN', hdu, hdle⟩ :=
          hall_star_6_3_1 hT hc hpair hN hF3' hU6 ((hM_sub F).trans hm2)
            (fun i hi => hfree_u i (hFF hi)) sdiff_subset hnew_u
        exact hwrap K f hK1 (fun i hi => (hfU i hi).1) hN' hdu hdle
      · obtain ⟨F, hFF, hF4'⟩ := exists_subset_card_eq hF4
        obtain ⟨K, f, _, hK2, hfU, _, hN', hdu, hdle⟩ :=
          hall_star_7_4_2 hT hpair hN hF4' hU7 ((hM_sub F).trans hm4)
            (fun i hi => hfree_u i (hFF hi)) sdiff_subset hnew_u
        exact hwrap K f hK2 (fun i hi => (hfU i hi).1) hN' hdu hdle
      · obtain ⟨F, hFF, hF5'⟩ := exists_subset_card_eq hF5
        obtain ⟨K, f, _, hK3, hfU, _, hN', hdu, hdle⟩ :=
          hall_star_8_5_3 hT hpair hN hF5' hU8 ((hM_sub F).trans hm5)
            (fun i hi => hfree_u i (hFF hi)) sdiff_subset hnew_u
        exact hwrap K f hK3 (fun i hi => (hfU i hi).1) hN' hdu hdle
    -- Now dispatch on |(t0 ∩ L)| ∈ {2, 3}!
    have hV_init : ∀ w ∈ L \ ∅, ∀ i : Col7, w ∈ usedV NL i → w ∈ usedV NL i := fun _ _ _ h => h
    have hE_init : ∀ w ∈ L \ ∅, ∀ v ∉ L, ({w, v} : Blk) ∉ usedEdges NL := fun w hw => hnot_E_NL w (mem_sdiff.mp hw).1
    have hM_init : ∀ U : Blk, Disjoint U L → ∑ i : Col7, (U ∩ usedV NL i).card ≤ 0 := fun U hU => by
      rw [sum_eq_zero fun i _ => hM_NL U hU i]
    by_cases ht02 : (t0 ∩ L).card = 2
    · -- Every u ∈ L has degN NL u ∈ {2, 3}, so z1, z2 ALREADY have degN >= 2!
      have hdz1_2 : 2 ≤ degN NL z1 := by have := hdeg_of_t0 z1 (by simp [L]); split_ifs at this <;> omega
      have hdz2_2 : 2 ≤ degN NL z2 := by have := hdeg_of_t0 z2 (by simp [L]); split_ifs at this <;> omega
      have hdx_ge2 : 2 ≤ degN NL x := by have := hdeg_of_t0 x (by simp [L]); split_ifs at this <;> omega
      have hdy_ge2 : 2 ≤ degN NL y := by have := hdeg_of_t0 y (by simp [L]); split_ifs at this <;> omega
      have hdx_le3 : degN NL x ≤ 3 := by have := hdeg_of_t0 x (by simp [L]); split_ifs at this <;> omega
      have hdy_le3 : degN NL y ≤ 3 := by have := hdeg_of_t0 y (by simp [L]); split_ifs at this <;> omega
      -- Step 1: x gets (4 - degN NL x) ∈ {1, 2} (M = 0)
      have hstep_x : ((4 - degN NL x = 1 ∧ 6 ≤ (pNbr T x \ L).card ∧ 3 ≤ ((freeC c x).filter fun i => x ∉ usedV NL i).card ∧ 0 ≤ 2) ∨
          (4 - degN NL x = 2 ∧ 7 ≤ (pNbr T x \ L).card ∧ 4 ≤ ((freeC c x).filter fun i => x ∉ usedV NL i).card ∧ 0 ≤ 4) ∨
          (4 - degN NL x = 3 ∧ 8 ≤ (pNbr T x \ L).card ∧ 5 ≤ ((freeC c x).filter fun i => x ∉ usedV NL i).card ∧ 0 ≤ 5)) := by
        have := hU_card x (by simp [L]); have := hFx_free x (by simp [L])
        by_cases h3 : degN NL x = 3
        · left; omega
        · right; left; omega
      obtain ⟨N1, hN1, hsup1, hdx1, hle1, hV1, hE1, hM1⟩ :=
        step_star NL hNL ∅ 0 hV_init hE_init hM_init x (by simp [L]) (4 - degN NL x) hstep_x
      -- Step 2: y gets (4 - degN NL y) ∈ {1, 2} (M <= 4 - degN NL x <= 2!)
      have hstep_y : ((4 - degN NL y = 1 ∧ 6 ≤ (pNbr T y \ L).card ∧ 3 ≤ ((freeC c y).filter fun i => y ∉ usedV NL i).card ∧ 0 + (4 - degN NL x) ≤ 2) ∨
          (4 - degN NL y = 2 ∧ 7 ≤ (pNbr T y \ L).card ∧ 4 ≤ ((freeC c y).filter fun i => y ∉ usedV NL i).card ∧ 0 + (4 - degN NL x) ≤ 4) ∨
          (4 - degN NL y = 3 ∧ 8 ≤ (pNbr T y \ L).card ∧ 5 ≤ ((freeC c y).filter fun i => y ∉ usedV NL i).card ∧ 0 + (4 - degN NL x) ≤ 5)) := by
        have := hU_card y (by simp [L]); have := hFx_free y (by simp [L])
        by_cases h3 : degN NL y = 3
        · left; omega
        · right; left; omega
      obtain ⟨N2, hN2, hsup2, hdy2, hle2, _, _, _⟩ :=
        step_star N1 hN1 {x} (0 + (4 - degN NL x)) hV1 hE1 hM1 y (by simp [L, hxy.symm]) (4 - degN NL y) hstep_y
      exact finish N2 hN2 (hsup1.trans hsup2) (by have := hle2 x; omega)
        (by have := hle1 y; omega) (hdz1_2.trans ((hle1 z1).trans (hle2 z1)))
        (hdz2_2.trans ((hle1 z2).trans (hle2 z2)))
    · -- |(t0 ∩ L)| = 3: exactly 1 vertex of L is NOT in t0!
      have ht03 : (t0 ∩ L).card = 3 := by omega
      have hdeg1_or_3 : ∀ u ∈ L, degN NL u = if u ∈ t0 then 1 else 3 := fun u hu => by
        rw [hdeg_of_t0 u hu, ht03]; split_ifs <;> rfl
      -- Exactly 1 vertex of L is outside t0, so either (z1 ∉ t0 ∨ z2 ∉ t0) or (x ∉ t0 ∨ y ∉ t0)!
      have hnot_all : ¬ (x ∈ t0 ∧ y ∈ t0 ∧ z1 ∈ t0 ∧ z2 ∈ t0) := fun ⟨h1, h2, h3, h4⟩ => by
        have hsub : L ⊆ t0 ∩ L := fun w hw => by
          simp only [L, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by simp [L]⟩
        have := card_le_card hsub; omega
      by_cases hx_out : x ∉ t0
      · -- x ∉ t0 -> y, z1, z2 ∈ t0! degN NL = (3, 1, 1, 1)!
        -- Order: x (+1, M=0), z1 (+1, M<=1), z2 (+1, M<=2), y (+3, M<=3<=5)!
        have hdx3 : degN NL x = 3 := by rw [hdeg1_or_3 x (by simp [L]), if_neg hx_out]
        have hsub3 : ({y, z1, z2} : Blk) = t0 ∩ L := eq_of_subset_of_card_le
          (fun w hw => by
            have hwL : w ∈ L := by simp only [L, mem_insert, mem_singleton] at hw ⊢; tauto
            have hwt : w ∈ t0 := by
              by_contra hnt
              have hsub2 : t0 ∩ L ⊆ (L.erase x).erase w := fun v hv =>
                mem_erase.mpr ⟨fun h => hnt (h ▸ (mem_inter.mp hv).1),
                  mem_erase.mpr ⟨fun h => hx_out (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩⟩
              have hwx : w ≠ x := by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact hxy.symm; exact hxz1.symm; exact hxz2.symm
              have hc := card_le_card hsub2
              rw [card_erase_of_mem (mem_erase.mpr ⟨hwx, hwL⟩), card_erase_of_mem (by simp [L]), hL4] at hc; omega
            exact mem_inter.mpr ⟨hwt, hwL⟩)
          (by rw [ht03, card_insert_of_notMem (by simp [hyz1, hyz2]), card_pair hz12])
        have hy_t : y ∈ t0 := (mem_inter.mp (hsub3 ▸ (by simp : y ∈ ({y, z1, z2} : Blk)))).1
        have hz1_t : z1 ∈ t0 := (mem_inter.mp (hsub3 ▸ (by simp : z1 ∈ ({y, z1, z2} : Blk)))).1
        have hz2_t : z2 ∈ t0 := (mem_inter.mp (hsub3 ▸ (by simp : z2 ∈ ({y, z1, z2} : Blk)))).1
        have hdy1 : degN NL y = 1 := by rw [hdeg1_or_3 y (by simp [L]), if_pos hy_t]
        have hdz1_1 : degN NL z1 = 1 := by rw [hdeg1_or_3 z1 (by simp [L]), if_pos hz1_t]
        have hdz2_1 : degN NL z2 = 1 := by rw [hdeg1_or_3 z2 (by simp [L]), if_pos hz2_t]
        obtain ⟨N1, hN1, hsup1, hdx1, hle1, hV1, hE1, hM1⟩ :=
          step_star NL hNL ∅ 0 hV_init hE_init hM_init x (by simp [L]) 1
            (Or.inl ⟨rfl, by have := hU_card x (by simp [L]); omega, by have := hFx_free x (by simp [L]); omega, by omega⟩)
        obtain ⟨N2, hN2, hsup2, hdz1_2, hle2, hV2, hE2, hM2⟩ :=
          step_star N1 hN1 {x} 1 hV1 hE1 hM1 z1 (by simp [L, hxz1.symm]) 1
            (Or.inl ⟨rfl, by have := hU_card z1 (by simp [L]); omega, by have := hFx_free z1 (by simp [L]); omega, by omega⟩)
        obtain ⟨N3, hN3, hsup3, hdz2_2, hle3, hV3, hE3, hM3⟩ :=
          step_star N2 hN2 {z1, x} 2 hV2 hE2 hM2 z2 (by simp [L, hxz2.symm, hz12.symm]) 1
            (Or.inl ⟨rfl, by have := hU_card z2 (by simp [L]); omega, by have := hFx_free z2 (by simp [L]); omega, by omega⟩)
        obtain ⟨N4, hN4, hsup4, hdy4, hle4, _, _, _⟩ :=
          step_star N3 hN3 {z2, z1, x} 3 hV3 hE3 hM3 y (by simp [L, hxy.symm, hyz1, hyz2]) 3
            (Or.inr (Or.inr ⟨rfl, by have := hU_card y (by simp [L]); omega, by have := hFx_free y (by simp [L]); omega, by omega⟩))
        exact finish N4 hN4 (hsup1.trans (hsup2.trans (hsup3.trans hsup4)))
          (by have := hle2 x; have := hle3 x; have := hle4 x; omega)
          (by have := hle1 y; have := hle2 y; have := hle3 y; omega)
          (by have := hle1 z1; have := hle3 z1; have := hle4 z1; omega)
          (by have := hle1 z2; have := hle2 z2; have := hle4 z2; omega)
      · push Not at hx_out
        by_cases hy_out : y ∉ t0
        · -- y ∉ t0 -> x, z1, z2 ∈ t0! Symmetric to hx_out!
          have hdy3 : degN NL y = 3 := by rw [hdeg1_or_3 y (by simp [L]), if_neg hy_out]
          have hsub3 : ({x, z1, z2} : Blk) = t0 ∩ L := eq_of_subset_of_card_le
            (fun w hw => by
              have hwL : w ∈ L := by simp only [L, mem_insert, mem_singleton] at hw ⊢; tauto
              have hwt : w ∈ t0 := by
                by_contra hnt
                have hsub2 : t0 ∩ L ⊆ (L.erase y).erase w := fun v hv =>
                  mem_erase.mpr ⟨fun h => hnt (h ▸ (mem_inter.mp hv).1),
                    mem_erase.mpr ⟨fun h => hy_out (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩⟩
                have hwy : w ≠ y := by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact hxy; exact hyz1.symm; exact hyz2.symm
                have hc := card_le_card hsub2
                rw [card_erase_of_mem (mem_erase.mpr ⟨hwy, hwL⟩), card_erase_of_mem (by simp [L]), hL4] at hc; omega
              exact mem_inter.mpr ⟨hwt, hwL⟩)
            (by rw [ht03, card_insert_of_notMem (by simp [hxz1, hxz2]), card_pair hz12])
          have hz1_t : z1 ∈ t0 := (mem_inter.mp (hsub3 ▸ (by simp : z1 ∈ ({x, z1, z2} : Blk)))).1
          have hz2_t : z2 ∈ t0 := (mem_inter.mp (hsub3 ▸ (by simp : z2 ∈ ({x, z1, z2} : Blk)))).1
          have hdx1 : degN NL x = 1 := by rw [hdeg1_or_3 x (by simp [L]), if_pos hx_out]
          have hdz1_1 : degN NL z1 = 1 := by rw [hdeg1_or_3 z1 (by simp [L]), if_pos hz1_t]
          have hdz2_1 : degN NL z2 = 1 := by rw [hdeg1_or_3 z2 (by simp [L]), if_pos hz2_t]
          obtain ⟨N1, hN1, hsup1, hdy1, hle1, hV1, hE1, hM1⟩ :=
            step_star NL hNL ∅ 0 hV_init hE_init hM_init y (by simp [L]) 1
              (Or.inl ⟨rfl, by have := hU_card y (by simp [L]); omega, by have := hFx_free y (by simp [L]); omega, by omega⟩)
          obtain ⟨N2, hN2, hsup2, hdz1_2, hle2, hV2, hE2, hM2⟩ :=
            step_star N1 hN1 {y} 1 hV1 hE1 hM1 z1 (by simp [L, hyz1.symm]) 1
              (Or.inl ⟨rfl, by have := hU_card z1 (by simp [L]); omega, by have := hFx_free z1 (by simp [L]); omega, by omega⟩)
          obtain ⟨N3, hN3, hsup3, hdz2_2, hle3, hV3, hE3, hM3⟩ :=
            step_star N2 hN2 {z1, y} 2 hV2 hE2 hM2 z2 (by simp [L, hyz2.symm, hz12.symm]) 1
              (Or.inl ⟨rfl, by have := hU_card z2 (by simp [L]); omega, by have := hFx_free z2 (by simp [L]); omega, by omega⟩)
          obtain ⟨N4, hN4, hsup4, hdx4, hle4, _, _, _⟩ :=
            step_star N3 hN3 {z2, z1, y} 3 hV3 hE3 hM3 x (by simp [L, hxy, hxz1, hxz2]) 3
              (Or.inr (Or.inr ⟨rfl, by have := hU_card x (by simp [L]); omega, by have := hFx_free x (by simp [L]); omega, by omega⟩))
          exact finish N4 hN4 (hsup1.trans (hsup2.trans (hsup3.trans hsup4)))
            (by have := hle1 x; have := hle2 x; have := hle3 x; omega)
            (by have := hle2 y; have := hle3 y; have := hle4 y; omega)
            (by have := hle1 z1; have := hle3 z1; have := hle4 z1; omega)
            (by have := hle1 z2; have := hle2 z2; have := hle4 z2; omega)
        · push Not at hy_out
          -- Both x, y ∈ t0! So exactly 1 of z1, z2 is in t0 and the other is out (degN NL = 3)!
          have hdx1 : degN NL x = 1 := by rw [hdeg1_or_3 x (by simp [L]), if_pos hx_out]
          have hdy1 : degN NL y = 1 := by rw [hdeg1_or_3 y (by simp [L]), if_pos hy_out]
          by_cases hz1_t : z1 ∈ t0
          · have hz2_out : z2 ∉ t0 := fun h => hnot_all ⟨hx_out, hy_out, hz1_t, h⟩
            have hdz1_1 : degN NL z1 = 1 := by rw [hdeg1_or_3 z1 (by simp [L]), if_pos hz1_t]
            have hdz2_3 : degN NL z2 = 3 := by rw [hdeg1_or_3 z2 (by simp [L]), if_neg hz2_out]
            -- Order: z1 (+1, M=0), x (+3, M<=1<=5), y (+3, M<=4<=5)!
            obtain ⟨N1, hN1, hsup1, hdz1_2, hle1, hV1, hE1, hM1⟩ :=
              step_star NL hNL ∅ 0 hV_init hE_init hM_init z1 (by simp [L]) 1
                (Or.inl ⟨rfl, by have := hU_card z1 (by simp [L]); omega, by have := hFx_free z1 (by simp [L]); omega, by omega⟩)
            obtain ⟨N2, hN2, hsup2, hdx4, hle2, hV2, hE2, hM2⟩ :=
              step_star N1 hN1 {z1} 1 hV1 hE1 hM1 x (by simp [L, hxz1]) 3
                (Or.inr (Or.inr ⟨rfl, by have := hU_card x (by simp [L]); omega, by have := hFx_free x (by simp [L]); omega, by omega⟩))
            obtain ⟨N3, hN3, hsup3, hdy4, hle3, _, _, _⟩ :=
              step_star N2 hN2 {x, z1} 4 hV2 hE2 hM2 y (by simp [L, hxy.symm, hyz1]) 3
                (Or.inr (Or.inr ⟨rfl, by have := hU_card y (by simp [L]); omega, by have := hFx_free y (by simp [L]); omega, by omega⟩))
            exact finish N3 hN3 (hsup1.trans (hsup2.trans hsup3))
              (by have := hle1 x; have := hle3 x; omega)
              (by have := hle1 y; have := hle2 y; omega)
              (by have := hle2 z1; have := hle3 z1; omega)
              (by have := hle1 z2; have := hle2 z2; have := hle3 z2; omega)
          · have hz2_t : z2 ∈ t0 := by
              by_contra hnt
              have hsub2 : t0 ∩ L ⊆ ({x, y} : Blk) := fun v hv => by
                have hvL := (mem_inter.mp hv).2; simp only [L, mem_insert, mem_singleton] at hvL
                rcases hvL with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd (mem_inter.mp hv).1 hz1_t
                · exact absurd (mem_inter.mp hv).1 hnt
              have := (card_le_card hsub2).trans card_le_two; omega
            have hdz1_3 : degN NL z1 = 3 := by rw [hdeg1_or_3 z1 (by simp [L]), if_neg hz1_t]
            have hdz2_1 : degN NL z2 = 1 := by rw [hdeg1_or_3 z2 (by simp [L]), if_pos hz2_t]
            obtain ⟨N1, hN1, hsup1, hdz2_2, hle1, hV1, hE1, hM1⟩ :=
              step_star NL hNL ∅ 0 hV_init hE_init hM_init z2 (by simp [L]) 1
                (Or.inl ⟨rfl, by have := hU_card z2 (by simp [L]); omega, by have := hFx_free z2 (by simp [L]); omega, by omega⟩)
            obtain ⟨N2, hN2, hsup2, hdx4, hle2, hV2, hE2, hM2⟩ :=
              step_star N1 hN1 {z2} 1 hV1 hE1 hM1 x (by simp [L, hxz2]) 3
                (Or.inr (Or.inr ⟨rfl, by have := hU_card x (by simp [L]); omega, by have := hFx_free x (by simp [L]); omega, by omega⟩))
            obtain ⟨N3, hN3, hsup3, hdy4, hle3, _, _, _⟩ :=
              step_star N2 hN2 {x, z2} 4 hV2 hE2 hM2 y (by simp [L, hxy.symm, hyz2]) 3
                (Or.inr (Or.inr ⟨rfl, by have := hU_card y (by simp [L]); omega, by have := hFx_free y (by simp [L]); omega, by omega⟩))
            exact finish N3 hN3 (hsup1.trans (hsup2.trans hsup3))
              (by have := hle1 x; have := hle3 x; omega)
              (by have := hle1 y; have := hle2 y; omega)
              (by have := hle1 z1; have := hle2 z1; have := hle3 z1; omega)
              (by have := hle2 z2; have := hle3 z2; omega)

end E19Leaf8_13_Part2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro T hT x y hyx hx hy h13 hag hLne3
  have hcol := E19M14Color.seven_coloring_or_ag23 (by omega : T.card ≤ 14) (Packing.size hT) (Packing.linear hT)
  rcases hcol with hag' | ⟨c, hc, hpair_raw⟩
  · exact absurd hag' hag
  · have hpair : ∀ i : E19K7Core.Col7, (E19K7Core.colClass c i).card ≤ 2 := fun i => by
      have h := hpair_raw i
      have heq : (E19K7Core.colClass c i).card = (T.attach.filter fun A => c A = i).card := by
        unfold E19K7Core.colClass
        refine card_bij (fun t ht => ⟨t, (E19K7Core.mem_colClass.mp ht).1⟩) ?_ ?_ ?_
        · intro t ht; exact mem_filter.mpr ⟨mem_attach T _, (E19K7Core.mem_colClass.mp ht).2⟩
        · intro t1 _ t2 _ h; exact congrArg Subtype.val h
        · intro A hA; exact ⟨A.1, E19K7Core.mem_colClass.mpr ⟨A.2, (mem_filter.mp hA).2⟩, Subtype.ext rfl⟩
      omega
    set L := univ.filter fun v : Fin 12 => d T v ≤ 2
    have hxL : x ∈ L := mem_filter.mpr ⟨mem_univ x, by omega⟩
    have hyL : y ∈ L := mem_filter.mpr ⟨mem_univ y, by omega⟩
    have hL_ge2 : 2 ≤ L.card := by
      simpa [card_pair hyx.symm] using card_le_card (insert_subset_iff.mpr ⟨hxL, singleton_subset_iff.mpr hyL⟩)
    have hL_le4 : L.card ≤ 4 := by
      by_contra hgt; push Not at hgt
      have hsub3 : 3 ≤ ((L.erase x).erase y).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyL⟩), card_erase_of_mem hxL]; omega
      obtain ⟨S3, hS3sub, hS3card⟩ := exists_subset_card_eq hsub3
      set L5 := insert x (insert y S3)
      have hx_not : x ∉ insert y S3 := fun h => by
        rcases mem_insert.mp h with rfl | hS; exact hyx rfl; exact (mem_erase.mp (mem_erase.mp (hS3sub hS)).2).1 rfl
      have hy_not : y ∉ S3 := fun h => (mem_erase.mp (hS3sub h)).1 rfl
      have hL5_card : L5.card = 5 := by rw [card_insert_of_notMem hx_not, card_insert_of_notMem hy_not, hS3card]
      have hV7 : (univ \ L5).card = 7 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hL5_card]
      have hsumL5 : ∑ v ∈ L5, d T v ≤ 8 := by
        rw [sum_insert hx_not, sum_insert hy_not, hx, hy]
        have hle : ∑ v ∈ S3, d T v ≤ 6 := by
          calc ∑ v ∈ S3, d T v ≤ ∑ _v ∈ S3, 2 := sum_le_sum fun v hv => (mem_filter.mp (mem_erase.mp (mem_erase.mp (hS3sub hv)).2).2).2
            _ = 6 := by rw [sum_const, smul_eq_mul, hS3card]
        exact (Nat.add_le_add_left (Nat.add_le_add_left hle 1) 1)
      obtain ⟨hsum13, hA12, h3H, _⟩ := E19Leaf8_13_Part1.pair_count_outside_L hT L5
      have hA12' := hA12.trans hsumL5
      rw [h13] at hsum13; rw [hV7] at h3H; change 3 * _ + _ ≤ 21 at h3H
      omega
    have hge3_of_notL : ∀ v, v ∉ L → 3 ≤ d T v := fun v hv => by
      by_contra hlt; push Not at hlt; exact hv (mem_filter.mpr ⟨mem_univ v, by omega⟩)
    by_cases hL2 : L.card = 2
    · have hLeq : L = {x, y} := (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hxL, singleton_subset_iff.mpr hyL⟩) (by rw [card_pair hyx.symm, hL2])).symm
      exact E19Leaf8_13_Part1.solve_13_L2 hT hc hpair hyx hx hy fun v h1 h2 => hge3_of_notL v (by rw [hLeq]; simp [h1, h2])
    · have hL4 : L.card = 4 := by omega
      have h2 : ((L.erase x).erase y).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyL⟩), card_erase_of_mem hxL, hL4]
      obtain ⟨z1, z2, hz12, hz_eq⟩ := card_eq_two.mp h2
      have hz1_in : z1 ∈ (L.erase x).erase y := by rw [hz_eq]; simp
      have hz2_in : z2 ∈ (L.erase x).erase y := by rw [hz_eq]; simp
      have hz1y : z1 ≠ y := (mem_erase.mp hz1_in).1
      have hz1x : z1 ≠ x := (mem_erase.mp (mem_erase.mp hz1_in).2).1
      have hz1L : z1 ∈ L := (mem_erase.mp (mem_erase.mp hz1_in).2).2
      have hz2y : z2 ≠ y := (mem_erase.mp hz2_in).1
      have hz2x : z2 ≠ x := (mem_erase.mp (mem_erase.mp hz2_in).2).1
      have hz2L : z2 ∈ L := (mem_erase.mp (mem_erase.mp hz2_in).2).2
      have hLeq : L = {x, y, z1, z2} := (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hxL, insert_subset_iff.mpr ⟨hyL, insert_subset_iff.mpr ⟨hz1L, singleton_subset_iff.mpr hz2L⟩⟩⟩)
        (by rw [card_insert_of_notMem (by simp [hyx.symm, hz1x.symm, hz2x.symm]),
                card_insert_of_notMem (by simp [hz1y.symm, hz2y.symm]), card_pair hz12, hL4])).symm
      have hge3 : ∀ v, v ≠ x → v ≠ y → v ≠ z1 → v ≠ z2 → 3 ≤ d T v := fun v h1 h2 h3 h4 =>
        hge3_of_notL v (by rw [hLeq]; simp [h1, h2, h3, h4])
      have hsum_ge6 : 6 ≤ ∑ v ∈ L, d T v := by
        by_contra hlt; push Not at hlt
        obtain ⟨hsum13, hA12, h3H, hH_le⟩ := E19Leaf8_13_Part1.pair_count_outside_L hT L
        have hA12' := hA12.trans (Nat.le_of_lt_succ hlt)
        have hV8 : (univ \ L).card = 8 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hL4]
        rw [h13] at hsum13; rw [hV8] at h3H hH_le
        change 3 * _ + _ ≤ 28 at h3H; change 3 * _ ≤ 24 at hH_le
        omega
      have hsum_eq : ∑ v ∈ L, d T v = 2 + d T z1 + d T z2 := by
        rw [hLeq, sum_insert (by simp [hyx.symm, hz1x.symm, hz2x.symm]),
            sum_insert (by simp [hz1y.symm, hz2y.symm]), sum_pair hz12, hx, hy]; omega
      have hz1_le2 : d T z1 ≤ 2 := (mem_filter.mp hz1L).2
      have hz2_le2 : d T z2 ≤ 2 := (mem_filter.mp hz2L).2
      exact E19Leaf8_13_Part2.solve_13_L4 hT h13 hc hpair hyx.symm hz1x.symm hz2x.symm hz1y.symm hz2y.symm hz12
        hx hy (by omega) (by omega) hge3
