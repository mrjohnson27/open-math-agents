import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-! Standalone proof of Leaf 8 H2 (two degree-1 vertices at |T| = 14, |H| <= 12). -/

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

namespace E19M14ColorLocal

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


open private d Packing Packing.size Packing.linear Packing.full from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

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

end E19M14ColorLocal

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

set_option maxHeartbeats 800000 in
lemma solve_p7_L1_d1 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {x y z : Pt} (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y)
    (hx : d T x = 1) (hy : d T y = 1) (hz1 : d T z = 1)
    (hypx : y ∈ pNbr T x) (tx ty : Blk)
    (htx_eq : T.filter (fun t => x ∈ t) = {tx})
    (hty_eq : T.filter (fun t => y ∈ t) = {ty})
    (htx_in : tx ∈ T ∧ x ∈ tx) (hty_in : ty ∈ T ∧ y ∈ ty)
    (htx_ty : tx ≠ ty)
    (hT_eq_H : ∀ w ∈ (univ.erase x).erase y, d T w = d (T.filter fun t => x ∉ t ∧ y ∉ t) w + (if w ∈ tx then 1 else 0) + (if w ∈ ty then 1 else 0))
    (hH_leT : ∀ w, d (T.filter fun t => x ∉ t ∧ y ∉ t) w ≤ d T w)
    (hS3_bound : (((univ.erase x).erase y).filter fun w => d T w = 3).card + (4 - d (T.filter fun t => x ∉ t ∧ y ∉ t) z) ≤ 4)
    (hge3 : ∀ v, v ≠ x → v ≠ y → v ≠ z → 3 ≤ d T v) :
    SaturatedRecovery T := by
  have hxpy : x ∈ pNbr T y := pNbr_symm hypx
  set H := T.filter fun t => x ∉ t ∧ y ∉ t
  let V10 : Blk := (univ.erase x).erase y
  set S3 := V10.filter fun w => d T w = 3
  have hzV : z ∈ V10 := mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩
  have hFx_card : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFy_card : (freeC c y).card = 6 := by have := card_freeC hc y; omega
  have hN0 : Compat7 T c (fun _ : Col7 => (∅ : Spc)) :=
    ⟨fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
     fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _⟩
  let N0 : Col7 → Spc := fun _ => ∅
  have hFz_card : (freeC c z).card = 6 := by have := card_freeC hc z; omega
  have hS3_le1 : S3.card ≤ 1 := by have := hH_leT z; omega
  by_cases hzx_p : z ∈ pNbr T x
  · by_cases hzy_p : z ∈ pNbr T y
    · -- {x, y, z} is K_3 in Pairs! Absorb {x, y}, {x, z}, {y, z}, then 2 edges each for x, y, z via hall_star_7_4_2!
      obtain ⟨c1, hc1⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c y); omega : 0 < (freeC c x ∩ freeC c y).card)
      obtain ⟨c2, hc2⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z); have := card_erase_le (s := freeC c x ∩ freeC c z) (a := c1); by_cases h : c1 ∈ freeC c x ∩ freeC c z <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega : 0 < ((freeC c x ∩ freeC c z).erase c1).card)
      obtain ⟨c3, hc3⟩ := card_pos.mp (by
        have h5 := inter_card_ge_of_univ7 (A := freeC c y) (B := freeC c z)
        have h1 := card_sdiff_add_card_inter (freeC c y ∩ freeC c z) {c1, c2}
        have h2 : ((freeC c y ∩ freeC c z) ∩ {c1, c2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
        omega : 0 < ((freeC c y ∩ freeC c z) \ {c1, c2}).card)
      have hc1x := (mem_inter.mp hc1).1; have hc1y := (mem_inter.mp hc1).2
      have hc21 : c2 ≠ c1 := (mem_erase.mp hc2).1
      have hc2x := (mem_inter.mp (mem_erase.mp hc2).2).1; have hc2z := (mem_inter.mp (mem_erase.mp hc2).2).2
      have hc3y := (mem_inter.mp (mem_sdiff.mp hc3).1).1; have hc3z := (mem_inter.mp (mem_sdiff.mp hc3).1).2
      have hc31 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
      have hc32 : c3 ≠ c2 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
      let N1 := addEdge N0 c1 x y
      have hN1 : Compat7 T c N1 := compat7_addEdge hT hN0 hyx.symm hypx (mem_freeC_iff.mp hc1x) (mem_freeC_iff.mp hc1y) (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) (not_mem_usedEdges_empty _)
      let N2 := addEdge N1 c2 x z
      have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hzx.symm hzx_p (mem_freeC_iff.mp hc2x) (mem_freeC_iff.mp hc2z)
        (nmuv_ne hc21 (not_mem_usedV_empty _ _)) (nmuv_ne hc21 (not_mem_usedV_empty _ _))
        (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))
      let N3 := addEdge N2 c3 y z
      have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hzy.symm hzy_p (mem_freeC_iff.mp hc3y) (mem_freeC_iff.mp hc3z)
        (nmuv_ne hc32 (nmuv_ne hc31 (not_mem_usedV_empty _ _)))
        (nmuv_ne hc32 (nmuv_ne hc31 (not_mem_usedV_empty _ _)))
        (not_mem_usedEdges_addEdge (pair_ne_right_eq hzy.symm hyx hzx)
          (not_mem_usedEdges_addEdge (pne3 hzy.symm hyx hzx) (not_mem_usedEdges_empty _)))
      -- Now usedV N3 i ⊆ {x, y, z} for all i!
      have hN3_sub : ∀ i, usedV N3 i ⊆ {x, y, z} :=
        usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _ )))
      have hN3_ed : ∀ a b, a ≠ x → a ≠ y → a ≠ z → ({b, a} : Blk) ∉ usedEdges N3 := fun a b hax hay haz =>
        not_mem_usedEdges_addEdge_of_not_mem (by simp [hay, haz])
          (not_mem_usedEdges_addEdge_of_not_mem (by simp [hax, haz])
            (not_mem_usedEdges_addEdge_of_not_mem (by simp [hax, hay]) (not_mem_usedEdges_empty _)))
      let Ux := ((pNbr T x).erase y).erase z
      have hUx7 : 7 ≤ Ux.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hzy, hzx_p⟩), card_erase_of_mem hypx]; have := card_pNbr hT x; omega
      let Fx := ((freeC c x).erase c1).erase c2
      have hFx4 : Fx.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc21, hc2x⟩), card_erase_of_mem hc1x, hFx_card]
      have hMx0 : ∑ i ∈ Fx, (Ux ∩ usedV N3 i).card ≤ 4 := by
        have h0 : ∀ i ∈ Fx, (Ux ∩ usedV N3 i).card = 0 := fun i _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          have h1 := (mem_inter.mp hv).1; have h2 := hN3_sub i (mem_inter.mp hv).2
          simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl
          · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase h1))).2.1 rfl
          · exact (mem_erase.mp (mem_of_mem_erase h1)).1 rfl
          · exact (mem_erase.mp h1).1 rfl)
        rw [sum_eq_zero h0]; omega
      obtain ⟨Kx, fx, hKxF, hKx2, hfxU, hfx_inj, hN4, hdeg4, hdeg4_le⟩ :=
        hall_star_7_4_2 hT hpair hN3 hFx4 hUx7 hMx0
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase hi)), fun hx3 => by
            have hi2 : i ≠ c2 := (mem_erase.mp hi).1
            have hi1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi)).1
            by_cases hi3 : i = c3
            · subst hi3; simp [N3, N2, N1, N0, usedV_addEdge, usedV_empty, hc32, hc31, hyx.symm, hzx.symm] at hx3
            · exact nmuv_ne hi3 (nmuv_ne hi2 (nmuv_ne hi1 (not_mem_usedV_empty i x))) hx3⟩)
          (fun v hv => mem_of_mem_erase (mem_of_mem_erase hv))
          (fun v hv => hN3_ed v x (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.1 (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1)
      set N4 := addStar N3 x Kx fx; change Compat7 T c N4 at hN4
      let Uy := ((pNbr T y).erase x).erase z
      have hUy7 : 7 ≤ Uy.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hzx, hzy_p⟩), card_erase_of_mem hxpy]; have := card_pNbr hT y; omega
      let Fy := ((freeC c y).erase c1).erase c3
      have hFy4 : Fy.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc31, hc3y⟩), card_erase_of_mem hc1y, hFy_card]
      have hMy : ∑ i ∈ Fy, (Uy ∩ usedV N4 i).card ≤ 4 := by
        have hle1 : ∀ i ∈ Fy, (Uy ∩ usedV N4 i).card ≤ if i ∈ Kx then 1 else 0 := fun i _ => by
          split_ifs with hiK
          · have hsub : Uy ∩ usedV N4 i ⊆ {fx i} := fun v hv => by
              obtain ⟨hvU, hv4⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N3 x Kx fx i hv4) with hv3 | hvxf
              · have h2 := hN3_sub i hv3; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact absurd rfl (mem_erase.mp (mem_of_mem_erase hvU)).1
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).2.1
                · exact absurd rfl (mem_erase.mp hvU).1
              · rw [if_pos hiK] at hvxf; simp only [mem_insert, mem_singleton] at hvxf
                rcases hvxf with rfl | rfl
                · exact absurd rfl (mem_erase.mp (mem_of_mem_erase hvU)).1
                · exact mem_singleton_self _
            exact (card_le_card hsub).trans (by simp)
          · have hemp : Uy ∩ usedV N4 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨hvU, hv4⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N3 x Kx fx i hv4) with hv3 | hvxf
              · have h2 := hN3_sub i hv3; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact (mem_erase.mp (mem_of_mem_erase hvU)).1 rfl
                · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).2.1 rfl
                · exact (mem_erase.mp hvU).1 rfl
              · rw [if_neg hiK] at hvxf; exact notMem_empty v hvxf
            rw [hemp, card_empty]
        calc ∑ i ∈ Fy, (Uy ∩ usedV N4 i).card ≤ ∑ i ∈ Fy, (if i ∈ Kx then 1 else 0) := sum_le_sum hle1
          _ = (Fy ∩ Kx).card := by rw [← card_filter, filter_mem_eq_inter]
          _ ≤ Kx.card := card_le_card inter_subset_right
          _ ≤ 4 := by omega
      obtain ⟨Ky, fy, hKyF, hKy2, hfyU, hfy_inj, hN5, hdeg5, hdeg5_le⟩ :=
        hall_star_7_4_2 hT hpair hN4 hFy4 hUy7 hMy
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase hi)), fun hy4 => by
            have hi3 : i ≠ c3 := (mem_erase.mp hi).1
            have hi1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi)).1
            rcases mem_union.mp (usedV_addStar_sub N3 x Kx fx i hy4) with hy3 | hyxf
            · by_cases hi2 : i = c2
              · subst hi2; simp [N3, N2, N1, N0, usedV_addEdge, usedV_empty, hi3, hi1, hyx, hzy.symm] at hy3
              · exact nmuv_ne hi3 (nmuv_ne hi2 (nmuv_ne hi1 (not_mem_usedV_empty i y))) hy3
            · split_ifs at hyxf with hiK
              · simp only [mem_insert, mem_singleton] at hyxf
                rcases hyxf with h' | h'; exact hyx h'; exact (mem_erase.mp (mem_of_mem_erase (hfxU i hiK).1)).1 h'.symm
              · exact notMem_empty y hyxf⟩)
          (fun v hv => mem_of_mem_erase (mem_of_mem_erase hv))
          (fun v hv hy4 => by
            rcases mem_union.mp (usedEdges_addStar_sub N3 x Kx fx hy4) with h3 | h4
            · exact hN3_ed v y (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.1 (mem_erase.mp hv).1 h3
            · obtain ⟨j, _, heq⟩ := mem_image.mp h4
              have hx_in : x ∈ ({y, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hx_in
              exact hx_in.elim hyx.symm (mem_erase.mp (mem_of_mem_erase hv)).1.symm)
      set N5 := addStar N4 y Ky fy; change Compat7 T c N5 at hN5
      let Uz := ((pNbr T z).erase x).erase y
      have hUz7 : 7 ≤ Uz.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, pNbr_symm hzy_p⟩), card_erase_of_mem (pNbr_symm hzx_p)]; have := card_pNbr hT z; omega
      let Fz := ((freeC c z).erase c2).erase c3
      have hFz4 : Fz.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc32, hc3z⟩), card_erase_of_mem hc2z, hFz_card]
      have hMz : ∑ i ∈ Fz, (Uz ∩ usedV N5 i).card ≤ 4 := by
        have hle : ∀ i ∈ Fz, (Uz ∩ usedV N5 i).card ≤ (if i ∈ Kx then 1 else 0) + (if i ∈ Ky then 1 else 0) := fun i _ => by
          have hsub : Uz ∩ usedV N5 i ⊆ (if i ∈ Kx then {fx i} else ∅) ∪ (if i ∈ Ky then {fy i} else ∅) := fun v hv => by
            obtain ⟨hvU, hv5⟩ := mem_inter.mp hv
            rcases mem_union.mp (usedV_addStar_sub N4 y Ky fy i hv5) with hv4 | hvyf
            · rcases mem_union.mp (usedV_addStar_sub N3 x Kx fx i hv4) with hv3 | hvxf
              · have h2 := hN3_sub i hv3; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact absurd rfl (mem_erase.mp (mem_of_mem_erase hvU)).1
                · exact absurd rfl (mem_erase.mp hvU).1
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).2.1
              · split_ifs at hvxf with hiK
                · simp only [mem_insert, mem_singleton] at hvxf
                  rcases hvxf with rfl | rfl
                  · exact absurd rfl (mem_erase.mp (mem_of_mem_erase hvU)).1
                  · exact mem_union_left _ (by simp [hiK])
                · exact absurd hvxf (notMem_empty _)
            · split_ifs at hvyf with hiK
              · simp only [mem_insert, mem_singleton] at hvyf
                rcases hvyf with rfl | rfl
                · exact absurd rfl (mem_erase.mp hvU).1
                · exact mem_union_right _ (by simp [hiK])
              · exact absurd hvyf (notMem_empty _)
          refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
          · split_ifs <;> simp
          · split_ifs <;> simp
        calc ∑ i ∈ Fz, (Uz ∩ usedV N5 i).card
            ≤ ∑ i ∈ Fz, ((if i ∈ Kx then 1 else 0) + (if i ∈ Ky then 1 else 0)) := sum_le_sum hle
          _ = (Fz ∩ Kx).card + (Fz ∩ Ky).card := by rw [sum_add_distrib, ← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter]
          _ ≤ Kx.card + Ky.card := Nat.add_le_add (card_le_card inter_subset_right) (card_le_card inter_subset_right)
          _ ≤ 4 := by omega
      obtain ⟨Kz, fz, hKzF, hKz2, hfzU, hfz_inj, hN6, hdeg6, hdeg6_le⟩ :=
        hall_star_7_4_2 hT hpair hN5 hFz4 hUz7 hMz
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase hi)), fun hz5 => by
            have hi3 : i ≠ c3 := (mem_erase.mp hi).1
            have hi2 : i ≠ c2 := (mem_erase.mp (mem_of_mem_erase hi)).1
            rcases mem_union.mp (usedV_addStar_sub N4 y Ky fy i hz5) with hz4 | hzyf
            · rcases mem_union.mp (usedV_addStar_sub N3 x Kx fx i hz4) with hz3 | hzxf
              · by_cases hi1 : i = c1
                · subst hi1; simp [N3, N2, N1, N0, usedV_addEdge, usedV_empty, hi3, hi2, hzx, hzy] at hz3
                · exact nmuv_ne hi3 (nmuv_ne hi2 (nmuv_ne hi1 (not_mem_usedV_empty i z))) hz3
              · split_ifs at hzxf with hiK
                · simp only [mem_insert, mem_singleton] at hzxf
                  rcases hzxf with h' | h'; exact hzx h'; exact (mem_erase.mp (hfxU i hiK).1).1 h'.symm
                · exact notMem_empty z hzxf
            · split_ifs at hzyf with hiK
              · simp only [mem_insert, mem_singleton] at hzyf
                rcases hzyf with h' | h'; exact hzy h'; exact (mem_erase.mp (hfyU i hiK).1).1 h'.symm
              · exact notMem_empty z hzyf⟩)
          (fun v hv => mem_of_mem_erase (mem_of_mem_erase hv))
          (fun v hv hz5 => by
            rcases mem_union.mp (usedEdges_addStar_sub N4 y Ky fy hz5) with h4 | h5
            · rcases mem_union.mp (usedEdges_addStar_sub N3 x Kx fx h4) with h3 | h4'
              · exact hN3_ed v z (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1 (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.1 h3
              · obtain ⟨j, _, heq⟩ := mem_image.mp h4'
                have hx_in : x ∈ ({z, v} : Blk) := heq ▸ (by simp)
                simp only [mem_insert, mem_singleton] at hx_in
                exact hx_in.elim hzx.symm (mem_erase.mp (mem_of_mem_erase hv)).1.symm
            · obtain ⟨j, _, heq⟩ := mem_image.mp h5
              have hy_in : y ∈ ({z, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hy_in
              exact hy_in.elim hzy.symm (mem_erase.mp hv).1.symm)
      set N6 := addStar N5 z Kz fz; change Compat7 T c N6 at hN6
      -- Degrees: x, y, z all have degN >= 4! And {x,y}, {x,z}, {y,z} ∈ usedEdges N6! And S3.card <= 1!
      have hdx4 : 4 ≤ degN N6 x := by
        have h1 : degN N1 x = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx.symm]
        have h2 : degN N2 x = 2 := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))]; simp [N1, N0, degN_addEdge, degN_empty_zero, hyx, hyx.symm]
        have h3 : 2 ≤ degN N3 x := (le_of_eq h2.symm).trans (degN_addEdge_ge _ _ _ _ _)
        have := hdeg4_le x; have := hdeg5_le x; have := hdeg6_le x; omega
      have hdy4 : 4 ≤ degN N6 y := by
        have h1 : degN N1 y = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx]
        have h2 : 1 ≤ degN N2 y := (le_of_eq h1.symm).trans (degN_addEdge_ge _ _ _ _ _)
        have h3 : 2 ≤ degN N3 y := by
          dsimp only [N3]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_right_eq hzy.symm hyx hzx) (not_mem_usedEdges_addEdge (pne3 hzy.symm hyx hzx) (not_mem_usedEdges_empty _)))]; simp only [true_or, or_true, ↓reduceIte]; exact Nat.add_le_add_right h2 1
        have := hdeg4_le y; have := hdeg5_le y; have := hdeg6_le y; omega
      have hdz4 : 4 ≤ degN N6 z := by
        have h2 : 1 ≤ degN N2 z := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))]; simp
        have h3 : 2 ≤ degN N3 z := by
          dsimp only [N3]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_right_eq hzy.symm hyx hzx) (not_mem_usedEdges_addEdge (pne3 hzy.symm hyx hzx) (not_mem_usedEdges_empty _)))]; simp only [true_or, or_true, ↓reduceIte]; exact Nat.add_le_add_right h2 1
        have := hdeg4_le z; have := hdeg5_le z; have := hdeg6_le z; omega
      have h3_used : ({x, y} : Blk) ∈ usedEdges N6 ∧ ({x, z} : Blk) ∈ usedEdges N6 ∧ ({y, z} : Blk) ∈ usedEdges N6 := by
        have hsub : usedEdges N3 ⊆ usedEdges N6 := fun e he =>
          usedEdges_addStar_sup N5 z Kz fz (usedEdges_addStar_sup N4 y Ky fy (usedEdges_addStar_sup N3 x Kx fx he))
        refine ⟨hsub ?_, hsub ?_, hsub ?_⟩ <;> simp [N3, N2, N1, N0, usedEdges_addEdge]
      -- Pick w0 (the unique element of S3 if nonempty, else x)
      let w0 : Pt := if h : S3.Nonempty then Classical.choose h else x
      have hS3_eq : ∀ v ∈ S3, v = w0 := fun v hv => by
        have hne : S3.Nonempty := ⟨v, hv⟩
        dsimp only [w0]; rw [dif_pos hne]
        exact card_le_one.mp hS3_le1 v hv (Classical.choose hne) (Classical.choose_spec hne)
      refine recovery_of_hard_star hT hc hN6 ?_ ?_ w0 ?_
      · intro v hv1
        by_cases h1 : v = x; exact h1 ▸ hdx4
        by_cases h2 : v = y; exact h2 ▸ hdy4
        by_cases h3 : v = z; exact h3 ▸ hdz4
        have := hge3 v h1 h2 h3; omega
      · intro v hv2
        by_cases h1 : v = x; subst h1; omega
        by_cases h2 : v = y; subst h2; omega
        by_cases h3 : v = z; subst h3; omega
        have := hge3 v h1 h2 h3; omega
      · intro a b hab _ hnu ha5 hb5 hsum
        have hda3 : d T a ≤ 3 := by have := degE_eq hT hN6 a; omega
        have hdb3 : d T b ≤ 3 := by have := degE_eq hT hN6 b; omega
        have hnot_both_L : ¬ ((a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z)) := fun ⟨ha, hb⟩ => by
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact hab rfl
          · exact hnu h3_used.1
          · exact hnu h3_used.2.1
          · exact hnu (by rw [E19K7Core.pair_comm]; exact h3_used.1)
          · exact hab rfl
          · exact hnu h3_used.2.2
          · exact hnu (by rw [E19K7Core.pair_comm]; exact h3_used.2.1)
          · exact hnu (by rw [E19K7Core.pair_comm]; exact h3_used.2.2)
          · exact hab rfl
        by_cases haL : a = x ∨ a = y ∨ a = z
        · have hbL : ¬ (b = x ∨ b = y ∨ b = z) := fun hb => hnot_both_L ⟨haL, hb⟩
          push Not at hbL
          have hb3 := hge3 b hbL.1 hbL.2.1 hbL.2.2
          have ha1 : d T a = 1 := by rcases haL with rfl | rfl | rfl; exact hx; exact hy; exact hz1
          by_cases hb3' : d T b = 3
          · exact Or.inr (hS3_eq b (mem_filter.mpr ⟨mem_erase.mpr ⟨hbL.2.1, mem_erase.mpr ⟨hbL.1, mem_univ b⟩⟩, hb3'⟩))
          · omega
        · push Not at haL
          have ha3 := hge3 a haL.1 haL.2.1 haL.2.2
          by_cases hbL : b = x ∨ b = y ∨ b = z
          · have hb1 : d T b = 1 := by rcases hbL with rfl | rfl | rfl; exact hx; exact hy; exact hz1
            by_cases ha3' : d T a = 3
            · exact Or.inl (hS3_eq a (mem_filter.mpr ⟨mem_erase.mpr ⟨haL.2.1, mem_erase.mpr ⟨haL.1, mem_univ a⟩⟩, ha3'⟩))
            · omega
          · push Not at hbL; have hb3 := hge3 b hbL.1 hbL.2.1 hbL.2.2; omega
    · -- z ∈ pNbr T x, z ∉ pNbr T y => z ∈ ty => d H z = 0 => S3 = ∅!
      have hz_ty : z ∈ ty := by
        by_contra h; exact hzy_p (mem_pNbr_x hy hty_in.1 hty_in.2 h)
      have hdHz0 : d H z = 0 := by have := hT_eq_H z hzV; rw [if_pos hz_ty] at this; omega
      have hS3_0 : S3.card = 0 := by omega
      -- Absorb {x, y} in c1, {x, z} in c2; then x gets 2 (hall_star_7_4_2, M=0), y gets 3 (hall_star_8_5_3, M<=2), z gets 3 (hall_star_8_5_3, M<=5)!
      obtain ⟨c1, hc1⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c y); omega : 0 < (freeC c x ∩ freeC c y).card)
      obtain ⟨c2, hc2⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z); by_cases h : c1 ∈ freeC c x ∩ freeC c z <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega : 0 < ((freeC c x ∩ freeC c z).erase c1).card)
      have hc1x := (mem_inter.mp hc1).1; have hc1y := (mem_inter.mp hc1).2
      have hc21 : c2 ≠ c1 := (mem_erase.mp hc2).1
      have hc2x := (mem_inter.mp (mem_erase.mp hc2).2).1; have hc2z := (mem_inter.mp (mem_erase.mp hc2).2).2
      let N1 := addEdge N0 c1 x y
      have hN1 : Compat7 T c N1 := compat7_addEdge hT hN0 hyx.symm hypx (mem_freeC_iff.mp hc1x) (mem_freeC_iff.mp hc1y) (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) (not_mem_usedEdges_empty _)
      let N2 := addEdge N1 c2 x z
      have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hzx.symm hzx_p (mem_freeC_iff.mp hc2x) (mem_freeC_iff.mp hc2z)
        (nmuv_ne hc21 (not_mem_usedV_empty _ _)) (nmuv_ne hc21 (not_mem_usedV_empty _ _))
        (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))
      have hN2_sub : ∀ i, usedV N2 i ⊆ {x, y, z} :=
        usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _))
      have hN2_ed : ∀ a b, a ≠ x → a ≠ y → a ≠ z → ({b, a} : Blk) ∉ usedEdges N2 := fun a b hax hay haz =>
        not_mem_usedEdges_addEdge_of_not_mem (by simp [hax, haz])
          (not_mem_usedEdges_addEdge_of_not_mem (by simp [hax, hay]) (not_mem_usedEdges_empty _))
      let Ux := ((pNbr T x).erase y).erase z
      have hUx7 : 7 ≤ Ux.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hzy, hzx_p⟩), card_erase_of_mem hypx]; have := card_pNbr hT x; omega
      let Fx := ((freeC c x).erase c1).erase c2
      have hFx4 : Fx.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc21, hc2x⟩), card_erase_of_mem hc1x, hFx_card]
      have hMx0 : ∑ i ∈ Fx, (Ux ∩ usedV N2 i).card ≤ 4 := by
        rw [sum_eq_zero fun i _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          have h2 := hN2_sub i (mem_inter.mp hv).2; simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl
          · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_inter.mp hv).1))).2.1 rfl
          · exact (mem_erase.mp (mem_of_mem_erase (mem_inter.mp hv).1)).1 rfl
          · exact (mem_erase.mp (mem_inter.mp hv).1).1 rfl)]; omega
      obtain ⟨Kx, fx, hKxF, hKx2, hfxU, _, hN3, hdeg3, hdeg3_le⟩ :=
        hall_star_7_4_2 hT hpair hN2 hFx4 hUx7 hMx0
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase hi)),
            nmuv_ne (mem_erase.mp hi).1 (nmuv_ne (mem_erase.mp (mem_of_mem_erase hi)).1 (not_mem_usedV_empty i x))⟩)
          (fun v hv => mem_of_mem_erase (mem_of_mem_erase hv))
          (fun v hv => hN2_ed v x (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.1 (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1)
      set N3 := addStar N2 x Kx fx; change Compat7 T c N3 at hN3
      let Uy := (pNbr T y).erase x
      have hUy8 : 8 ≤ Uy.card := by rw [card_erase_of_mem hxpy]; have := card_pNbr hT y; omega
      have hz_nUy : z ∉ Uy := fun h => hzy_p (mem_of_mem_erase h)
      let Fy := (freeC c y).erase c1
      have hFy5 : Fy.card = 5 := by rw [card_erase_of_mem hc1y, hFy_card]
      have hMy : ∑ i ∈ Fy, (Uy ∩ usedV N3 i).card ≤ 5 := by
        have hle1 : ∀ i ∈ Fy, (Uy ∩ usedV N3 i).card ≤ if i ∈ Kx then 1 else 0 := fun i _ => by
          split_ifs with hiK
          · have hsub : Uy ∩ usedV N3 i ⊆ {fx i} := fun v hv => by
              obtain ⟨hvU, hv3⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N2 x Kx fx i hv3) with hv2 | hvxf
              · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact absurd rfl (mem_erase.mp hvU).1
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase hvU)).2.1
                · exact absurd hvU hz_nUy
              · rw [if_pos hiK] at hvxf; simp only [mem_insert, mem_singleton] at hvxf
                rcases hvxf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_singleton_self _
            exact (card_le_card hsub).trans (by simp)
          · have hemp : Uy ∩ usedV N3 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨hvU, hv3⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N2 x Kx fx i hv3) with hv2 | hvxf
              · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact (mem_erase.mp hvU).1 rfl
                · exact (mem_filter.mp (mem_of_mem_erase hvU)).2.1 rfl
                · exact hz_nUy hvU
              · rw [if_neg hiK] at hvxf; exact notMem_empty v hvxf
            rw [hemp, card_empty]
        calc ∑ i ∈ Fy, (Uy ∩ usedV N3 i).card ≤ ∑ i ∈ Fy, (if i ∈ Kx then 1 else 0) := sum_le_sum hle1
          _ = (Fy ∩ Kx).card := by rw [← card_filter, filter_mem_eq_inter]
          _ ≤ Kx.card := card_le_card inter_subset_right
          _ ≤ 5 := by omega
      obtain ⟨Ky, fy, hKyF, hKy3, hfyU, _, hN4, hdeg4, hdeg4_le⟩ :=
        hall_star_8_5_3 hT hpair hN3 hFy5 hUy8 hMy
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase hi), fun hy3 => by
            rcases mem_union.mp (usedV_addStar_sub N2 x Kx fx i hy3) with hy2 | hyxf
            · by_cases hi2 : i = c2
              · subst hi2; simp [N2, N1, N0, usedV_addEdge, usedV_empty, hc21, hyx, hzy.symm] at hy2
              · exact nmuv_ne hi2 (nmuv_ne (mem_erase.mp hi).1 (not_mem_usedV_empty i y)) hy2
            · split_ifs at hyxf with hiK
              · simp only [mem_insert, mem_singleton] at hyxf
                rcases hyxf with h' | h'; exact hyx h'; exact (mem_erase.mp (mem_of_mem_erase (hfxU i hiK).1)).1 h'.symm
              · exact notMem_empty y hyxf⟩)
          (fun v hv => mem_of_mem_erase hv)
          (fun v hv hy3 => by
            rcases mem_union.mp (usedEdges_addStar_sub N2 x Kx fx hy3) with h2 | h3
            · exact hN2_ed v y (mem_erase.mp hv).1 (mem_filter.mp (mem_of_mem_erase hv)).2.1 (fun h => hz_nUy (h ▸ hv)) h2
            · obtain ⟨j, _, heq⟩ := mem_image.mp h3
              have hx_in : x ∈ ({y, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hx_in
              exact hx_in.elim hyx.symm (mem_erase.mp hv).1.symm)
      set N4 := addStar N3 y Ky fy; change Compat7 T c N4 at hN4
      let Uz := (pNbr T z).erase x
      have hUz8 : 8 ≤ Uz.card := by rw [card_erase_of_mem (pNbr_symm hzx_p)]; have := card_pNbr hT z; omega
      have hy_nUz : y ∉ Uz := fun h => hzy_p (pNbr_symm (mem_of_mem_erase h))
      let Fz := (freeC c z).erase c2
      have hFz5 : Fz.card = 5 := by rw [card_erase_of_mem hc2z, hFz_card]
      have hMz : ∑ i ∈ Fz, (Uz ∩ usedV N4 i).card ≤ 5 := by
        have hle : ∀ i ∈ Fz, (Uz ∩ usedV N4 i).card ≤ (if i ∈ Kx then 1 else 0) + (if i ∈ Ky then 1 else 0) := fun i _ => by
          have hsub : Uz ∩ usedV N4 i ⊆ (if i ∈ Kx then {fx i} else ∅) ∪ (if i ∈ Ky then {fy i} else ∅) := fun v hv => by
            obtain ⟨hvU, hv4⟩ := mem_inter.mp hv
            rcases mem_union.mp (usedV_addStar_sub N3 y Ky fy i hv4) with hv3 | hvyf
            · rcases mem_union.mp (usedV_addStar_sub N2 x Kx fx i hv3) with hv2 | hvxf
              · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact absurd rfl (mem_erase.mp hvU).1
                · exact absurd hvU hy_nUz
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase hvU)).2.1
              · split_ifs at hvxf with hiK
                · simp only [mem_insert, mem_singleton] at hvxf
                  rcases hvxf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_union_left _ (by simp [hiK])
                · exact absurd hvxf (notMem_empty _)
            · split_ifs at hvyf with hiK
              · simp only [mem_insert, mem_singleton] at hvyf
                rcases hvyf with rfl | rfl; exact absurd hvU hy_nUz; exact mem_union_right _ (by simp [hiK])
              · exact absurd hvyf (notMem_empty _)
          refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
          · split_ifs <;> simp
          · split_ifs <;> simp
        calc ∑ i ∈ Fz, (Uz ∩ usedV N4 i).card
            ≤ ∑ i ∈ Fz, ((if i ∈ Kx then 1 else 0) + (if i ∈ Ky then 1 else 0)) := sum_le_sum hle
          _ = (Fz ∩ Kx).card + (Fz ∩ Ky).card := by rw [sum_add_distrib, ← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter]
          _ ≤ Kx.card + Ky.card := Nat.add_le_add (card_le_card inter_subset_right) (card_le_card inter_subset_right)
          _ ≤ 5 := by omega
      obtain ⟨Kz, fz, hKzF, hKz3, _, _, hN5, hdeg5, hdeg5_le⟩ :=
        hall_star_8_5_3 hT hpair hN4 hFz5 hUz8 hMz
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase hi), fun hz4 => by
            rcases mem_union.mp (usedV_addStar_sub N3 y Ky fy i hz4) with hz3 | hzyf
            · rcases mem_union.mp (usedV_addStar_sub N2 x Kx fx i hz3) with hz2 | hzxf
              · by_cases hi1 : i = c1
                · subst hi1; simp [N2, N1, N0, usedV_addEdge, usedV_empty, hc21.symm, hzx, hzy] at hz2
                · exact nmuv_ne (mem_erase.mp hi).1 (nmuv_ne hi1 (not_mem_usedV_empty i z)) hz2
              · split_ifs at hzxf with hiK
                · simp only [mem_insert, mem_singleton] at hzxf
                  rcases hzxf with h' | h'; exact hzx h'; exact (mem_erase.mp (hfxU i hiK).1).1 h'.symm
                · exact notMem_empty z hzxf
            · split_ifs at hzyf with hiK
              · simp only [mem_insert, mem_singleton] at hzyf
                rcases hzyf with h' | h'; exact hzy h'; exact hz_nUy (h' ▸ (hfyU i hiK).1)
              · exact notMem_empty z hzyf⟩)
          (fun v hv => mem_of_mem_erase hv)
          (fun v hv hz4 => by
            rcases mem_union.mp (usedEdges_addStar_sub N3 y Ky fy hz4) with h3 | h4
            · rcases mem_union.mp (usedEdges_addStar_sub N2 x Kx fx h3) with h2 | h3'
              · exact hN2_ed v z (mem_erase.mp hv).1 (fun h => hy_nUz (h ▸ hv)) (mem_filter.mp (mem_of_mem_erase hv)).2.1 h2
              · obtain ⟨j, _, heq⟩ := mem_image.mp h3'
                have hx_in : x ∈ ({z, v} : Blk) := heq ▸ (by simp)
                simp only [mem_insert, mem_singleton] at hx_in
                exact hx_in.elim hzx.symm (mem_erase.mp hv).1.symm
            · obtain ⟨j, _, heq⟩ := mem_image.mp h4
              have hy_in : y ∈ ({z, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hy_in
              exact hy_in.elim hzy.symm (fun h => hy_nUz (h ▸ hv)))
      set N5 := addStar N4 z Kz fz; change Compat7 T c N5 at hN5
      have hdx4 : 4 ≤ degN N5 x := by
        have h1 : degN N1 x = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx.symm]
        have h2 : degN N2 x = 2 := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))]; simp [N1, N0, degN_addEdge, degN_empty_zero, hyx, hyx.symm]
        have := hdeg3_le x; have := hdeg4_le x; have := hdeg5_le x; omega
      have hdy4 : 4 ≤ degN N5 y := by
        have h1 : degN N1 y = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx]
        have h2 : 1 ≤ degN N2 y := (le_of_eq h1.symm).trans (degN_addEdge_ge _ _ _ _ _)
        have := hdeg3_le y; have := hdeg4_le y; have := hdeg5_le y; omega
      have hdz4 : 4 ≤ degN N5 z := by
        have h2 : 1 ≤ degN N2 z := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))]; simp
        have := hdeg3_le z; have := hdeg4_le z; have := hdeg5_le z; omega
      have h2_used : ({x, y} : Blk) ∈ usedEdges N5 ∧ ({x, z} : Blk) ∈ usedEdges N5 := by
        have hsub : usedEdges N2 ⊆ usedEdges N5 := fun e he =>
          usedEdges_addStar_sup N4 z Kz fz (usedEdges_addStar_sup N3 y Ky fy (usedEdges_addStar_sup N2 x Kx fx he))
        refine ⟨hsub ?_, hsub ?_⟩ <;> simp [N2, N1, N0, usedEdges_addEdge]
      have hge4_rest : ∀ v, v ≠ x → v ≠ y → v ≠ z → 4 ≤ d T v := fun v h1 h2 h3 => by
        have h3v := hge3 v h1 h2 h3
        by_contra hlt
        have hvS : v ∈ S3 := mem_filter.mpr ⟨mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ v⟩⟩, by omega⟩
        rw [card_eq_zero.mp hS3_0] at hvS; exact notMem_empty v hvS
      refine recovery_of_hard_star hT hc hN5 ?_ ?_ x ?_
      · intro v hv1
        by_cases h1 : v = x; exact h1 ▸ hdx4
        by_cases h2 : v = y; exact h2 ▸ hdy4
        by_cases h3 : v = z; exact h3 ▸ hdz4
        have := hge4_rest v h1 h2 h3; omega
      · intro v hv2
        by_cases h1 : v = x; subst h1; omega
        by_cases h2 : v = y; subst h2; omega
        by_cases h3 : v = z; subst h3; omega
        have := hge4_rest v h1 h2 h3; omega
      · intro a b hab hbp hnu ha5 hb5 hsum
        have hda3 : d T a ≤ 3 := by have := degE_eq hT hN5 a; omega
        have hdb3 : d T b ≤ 3 := by have := degE_eq hT hN5 b; omega
        by_cases ha1 : a = x; exact Or.inl ha1
        by_cases hb1 : b = x; exact Or.inr hb1
        by_cases ha2 : a = y
        · subst ha2
          by_cases hb3 : b = z; exact absurd (hb3 ▸ hbp) hzy_p
          have := hge4_rest b hb1 hab.symm hb3; omega
        by_cases ha3 : a = z
        · subst ha3
          by_cases hb2 : b = y; exact absurd (pNbr_symm (hb2 ▸ hbp)) hzy_p
          have := hge4_rest b hb1 hb2 hab.symm; omega
        have := hge4_rest a ha1 ha2 ha3
        by_cases hb2 : b = y; omega
        by_cases hb3 : b = z; omega
        have := hge4_rest b hb1 hb2 hb3; omega
  · -- z ∉ pNbr T x => z ∈ tx => since d T z = 1 and tx != ty, z ∈ pNbr T y AND d H z = 0 => S3 = ∅!
    have hz_tx : z ∈ tx := by by_contra h; exact hzx_p (mem_pNbr_x hx htx_in.1 htx_in.2 h)
    have hzy_p : z ∈ pNbr T y := mem_filter.mpr ⟨mem_univ _, hzy, fun t ht ⟨hyt, hzt⟩ =>
      htx_ty ((mem_singleton.mp (by
        have hzt_eq : T.filter (fun s => z ∈ s) = {tx} := eq_of_subset_of_card_le
          (fun s hs => by have := card_le_one.mp (show (T.filter fun s => z ∈ s).card ≤ 1 by change d T z ≤ 1; omega) s hs tx (mem_filter.mpr ⟨htx_in.1, hz_tx⟩); exact mem_singleton.mpr this)
          (by rw [card_singleton]; exact hz1.ge)
        exact hzt_eq ▸ mem_filter.mpr ⟨ht, hzt⟩)).symm.trans (mem_singleton.mp (hty_eq ▸ mem_filter.mpr ⟨ht, hyt⟩)))⟩
    have hdHz0 : d H z = 0 := by have := hT_eq_H z hzV; rw [if_pos hz_tx] at this; omega
    have hS3_0 : S3.card = 0 := by omega
    -- Symmetric to previous subcase with x <-> y! Absorb {x, y} in c1, {y, z} in c2; y gets 2, x gets 3, z gets 3!
    obtain ⟨c1, hc1⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c y) (B := freeC c x); omega : 0 < (freeC c y ∩ freeC c x).card)
    obtain ⟨c2, hc2⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c y) (B := freeC c z); by_cases h : c1 ∈ freeC c y ∩ freeC c z <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega : 0 < ((freeC c y ∩ freeC c z).erase c1).card)
    have hc1y := (mem_inter.mp hc1).1; have hc1x := (mem_inter.mp hc1).2
    have hc21 : c2 ≠ c1 := (mem_erase.mp hc2).1
    have hc2y := (mem_inter.mp (mem_erase.mp hc2).2).1; have hc2z := (mem_inter.mp (mem_erase.mp hc2).2).2
    let N1 := addEdge N0 c1 y x
    have hN1 : Compat7 T c N1 := compat7_addEdge hT hN0 hyx hxpy (mem_freeC_iff.mp hc1y) (mem_freeC_iff.mp hc1x) (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) (not_mem_usedEdges_empty _)
    let N2 := addEdge N1 c2 y z
    have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hzy.symm hzy_p (mem_freeC_iff.mp hc2y) (mem_freeC_iff.mp hc2z)
      (nmuv_ne hc21 (not_mem_usedV_empty _ _)) (nmuv_ne hc21 (not_mem_usedV_empty _ _))
      (not_mem_usedEdges_addEdge (pair_ne_left_eq hzy.symm hzx hyx) (not_mem_usedEdges_empty _))
    have hN2_sub : ∀ i, usedV N2 i ⊆ {y, x, z} :=
      usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _))
    have hN2_ed : ∀ a b, a ≠ y → a ≠ x → a ≠ z → ({b, a} : Blk) ∉ usedEdges N2 := fun a b hay hax haz =>
      not_mem_usedEdges_addEdge_of_not_mem (by simp [hay, haz])
        (not_mem_usedEdges_addEdge_of_not_mem (by simp [hay, hax]) (not_mem_usedEdges_empty _))
    let Uy := ((pNbr T y).erase x).erase z
    have hUy7 : 7 ≤ Uy.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hzx, hzy_p⟩), card_erase_of_mem hxpy]; have := card_pNbr hT y; omega
    let Fy := ((freeC c y).erase c1).erase c2
    have hFy4 : Fy.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc21, hc2y⟩), card_erase_of_mem hc1y, hFy_card]
    have hMy0 : ∑ i ∈ Fy, (Uy ∩ usedV N2 i).card ≤ 4 := by
      rw [sum_eq_zero fun i _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        have h2 := hN2_sub i (mem_inter.mp hv).2; simp only [mem_insert, mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl
        · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_inter.mp hv).1))).2.1 rfl
        · exact (mem_erase.mp (mem_of_mem_erase (mem_inter.mp hv).1)).1 rfl
        · exact (mem_erase.mp (mem_inter.mp hv).1).1 rfl)]; omega
    obtain ⟨Ky, fy, hKyF, hKy2, hfyU, _, hN3, hdeg3, hdeg3_le⟩ :=
      hall_star_7_4_2 hT hpair hN2 hFy4 hUy7 hMy0
        (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase hi)),
          nmuv_ne (mem_erase.mp hi).1 (nmuv_ne (mem_erase.mp (mem_of_mem_erase hi)).1 (not_mem_usedV_empty i y))⟩)
        (fun v hv => mem_of_mem_erase (mem_of_mem_erase hv))
        (fun v hv => hN2_ed v y (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.1 (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1)
    set N3 := addStar N2 y Ky fy; change Compat7 T c N3 at hN3
    let Ux := (pNbr T x).erase y
    have hUx8 : 8 ≤ Ux.card := by rw [card_erase_of_mem hypx]; have := card_pNbr hT x; omega
    have hz_nUx : z ∉ Ux := fun h => hzx_p (mem_of_mem_erase h)
    let Fx := (freeC c x).erase c1
    have hFx5 : Fx.card = 5 := by rw [card_erase_of_mem hc1x, hFx_card]
    have hMx : ∑ i ∈ Fx, (Ux ∩ usedV N3 i).card ≤ 5 := by
      have hle1 : ∀ i ∈ Fx, (Ux ∩ usedV N3 i).card ≤ if i ∈ Ky then 1 else 0 := fun i _ => by
        split_ifs with hiK
        · have hsub : Ux ∩ usedV N3 i ⊆ {fy i} := fun v hv => by
            obtain ⟨hvU, hv3⟩ := mem_inter.mp hv
            rcases mem_union.mp (usedV_addStar_sub N2 y Ky fy i hv3) with hv2 | hvyf
            · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
              rcases h2 with rfl | rfl | rfl
              · exact absurd rfl (mem_erase.mp hvU).1
              · exact absurd rfl (mem_filter.mp (mem_of_mem_erase hvU)).2.1
              · exact absurd hvU hz_nUx
            · rw [if_pos hiK] at hvyf; simp only [mem_insert, mem_singleton] at hvyf
              rcases hvyf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_singleton_self _
          exact (card_le_card hsub).trans (by simp)
        · have hemp : Ux ∩ usedV N3 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            obtain ⟨hvU, hv3⟩ := mem_inter.mp hv
            rcases mem_union.mp (usedV_addStar_sub N2 y Ky fy i hv3) with hv2 | hvyf
            · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
              rcases h2 with rfl | rfl | rfl
              · exact (mem_erase.mp hvU).1 rfl
              · exact (mem_filter.mp (mem_of_mem_erase hvU)).2.1 rfl
              · exact hz_nUx hvU
            · rw [if_neg hiK] at hvyf; exact notMem_empty v hvyf
          rw [hemp, card_empty]
      calc ∑ i ∈ Fx, (Ux ∩ usedV N3 i).card ≤ ∑ i ∈ Fx, (if i ∈ Ky then 1 else 0) := sum_le_sum hle1
        _ = (Fx ∩ Ky).card := by rw [← card_filter, filter_mem_eq_inter]
        _ ≤ Ky.card := card_le_card inter_subset_right
        _ ≤ 5 := by omega
    obtain ⟨Kx, fx, hKxF, hKx3, hfxU, _, hN4, hdeg4, hdeg4_le⟩ :=
      hall_star_8_5_3 hT hpair hN3 hFx5 hUx8 hMx
        (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase hi), fun hx3 => by
          rcases mem_union.mp (usedV_addStar_sub N2 y Ky fy i hx3) with hx2 | hxyf
          · by_cases hi2 : i = c2
            · subst hi2; simp [N2, N1, N0, usedV_addEdge, usedV_empty, hc21, hyx.symm, hzx.symm] at hx2
            · exact nmuv_ne hi2 (nmuv_ne (mem_erase.mp hi).1 (not_mem_usedV_empty i x)) hx2
          · split_ifs at hxyf with hiK
            · simp only [mem_insert, mem_singleton] at hxyf
              rcases hxyf with h' | h'; exact hyx.symm h'; exact (mem_erase.mp (mem_of_mem_erase (hfyU i hiK).1)).1 h'.symm
            · exact notMem_empty x hxyf⟩)
        (fun v hv => mem_of_mem_erase hv)
        (fun v hv hx3 => by
          rcases mem_union.mp (usedEdges_addStar_sub N2 y Ky fy hx3) with h2 | h3
          · exact hN2_ed v x (mem_erase.mp hv).1 (mem_filter.mp (mem_of_mem_erase hv)).2.1 (fun h => hz_nUx (h ▸ hv)) h2
          · obtain ⟨j, _, heq⟩ := mem_image.mp h3
            have hy_in : y ∈ ({x, v} : Blk) := heq ▸ (by simp)
            simp only [mem_insert, mem_singleton] at hy_in
            exact hy_in.elim hyx (mem_erase.mp hv).1.symm)
    set N4 := addStar N3 x Kx fx; change Compat7 T c N4 at hN4
    let Uz := (pNbr T z).erase y
    have hUz8 : 8 ≤ Uz.card := by rw [card_erase_of_mem (pNbr_symm hzy_p)]; have := card_pNbr hT z; omega
    have hx_nUz : x ∉ Uz := fun h => hzx_p (pNbr_symm (mem_of_mem_erase h))
    let Fz := (freeC c z).erase c2
    have hFz5 : Fz.card = 5 := by rw [card_erase_of_mem hc2z, hFz_card]
    have hMz : ∑ i ∈ Fz, (Uz ∩ usedV N4 i).card ≤ 5 := by
      have hle : ∀ i ∈ Fz, (Uz ∩ usedV N4 i).card ≤ (if i ∈ Ky then 1 else 0) + (if i ∈ Kx then 1 else 0) := fun i _ => by
        have hsub : Uz ∩ usedV N4 i ⊆ (if i ∈ Ky then {fy i} else ∅) ∪ (if i ∈ Kx then {fx i} else ∅) := fun v hv => by
          obtain ⟨hvU, hv4⟩ := mem_inter.mp hv
          rcases mem_union.mp (usedV_addStar_sub N3 x Kx fx i hv4) with hv3 | hvxf
          · rcases mem_union.mp (usedV_addStar_sub N2 y Ky fy i hv3) with hv2 | hvyf
            · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
              rcases h2 with rfl | rfl | rfl
              · exact absurd rfl (mem_erase.mp hvU).1
              · exact absurd hvU hx_nUz
              · exact absurd rfl (mem_filter.mp (mem_of_mem_erase hvU)).2.1
            · split_ifs at hvyf with hiK
              · simp only [mem_insert, mem_singleton] at hvyf
                rcases hvyf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_union_left _ (by simp [hiK])
              · exact absurd hvyf (notMem_empty _)
          · split_ifs at hvxf with hiK
            · simp only [mem_insert, mem_singleton] at hvxf
              rcases hvxf with rfl | rfl; exact absurd hvU hx_nUz; exact mem_union_right _ (by simp [hiK])
            · exact absurd hvxf (notMem_empty _)
        refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
        · split_ifs <;> simp
        · split_ifs <;> simp
      calc ∑ i ∈ Fz, (Uz ∩ usedV N4 i).card
          ≤ ∑ i ∈ Fz, ((if i ∈ Ky then 1 else 0) + (if i ∈ Kx then 1 else 0)) := sum_le_sum hle
        _ = (Fz ∩ Ky).card + (Fz ∩ Kx).card := by rw [sum_add_distrib, ← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter]
        _ ≤ Ky.card + Kx.card := Nat.add_le_add (card_le_card inter_subset_right) (card_le_card inter_subset_right)
        _ ≤ 5 := by omega
    obtain ⟨Kz, fz, hKzF, hKz3, _, _, hN5, hdeg5, hdeg5_le⟩ :=
      hall_star_8_5_3 hT hpair hN4 hFz5 hUz8 hMz
        (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase hi), fun hz4 => by
          rcases mem_union.mp (usedV_addStar_sub N3 x Kx fx i hz4) with hz3 | hzxf
          · rcases mem_union.mp (usedV_addStar_sub N2 y Ky fy i hz3) with hz2 | hzyf
            · by_cases hi1 : i = c1
              · subst hi1; simp [N2, N1, N0, usedV_addEdge, usedV_empty, hc21.symm, hzy, hzx] at hz2
              · exact nmuv_ne (mem_erase.mp hi).1 (nmuv_ne hi1 (not_mem_usedV_empty i z)) hz2
            · split_ifs at hzyf with hiK
              · simp only [mem_insert, mem_singleton] at hzyf
                rcases hzyf with h' | h'; exact hzy h'; exact (mem_erase.mp (hfyU i hiK).1).1 h'.symm
              · exact notMem_empty z hzyf
          · split_ifs at hzxf with hiK
            · simp only [mem_insert, mem_singleton] at hzxf
              rcases hzxf with h' | h'; exact hzx h'; exact hz_nUx (h' ▸ (hfxU i hiK).1)
            · exact notMem_empty z hzxf⟩)
        (fun v hv => mem_of_mem_erase hv)
        (fun v hv hz4 => by
          rcases mem_union.mp (usedEdges_addStar_sub N3 x Kx fx hz4) with h3 | h4
          · rcases mem_union.mp (usedEdges_addStar_sub N2 y Ky fy h3) with h2 | h3'
            · exact hN2_ed v z (mem_erase.mp hv).1 (fun h => hx_nUz (h ▸ hv)) (mem_filter.mp (mem_of_mem_erase hv)).2.1 h2
            · obtain ⟨j, _, heq⟩ := mem_image.mp h3'
              have hy_in : y ∈ ({z, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hy_in
              exact hy_in.elim hzy.symm (mem_erase.mp hv).1.symm
          · obtain ⟨j, _, heq⟩ := mem_image.mp h4
            have hx_in : x ∈ ({z, v} : Blk) := heq ▸ (by simp)
            simp only [mem_insert, mem_singleton] at hx_in
            exact hx_in.elim hzx.symm (fun h => hx_nUz (h ▸ hv)))
    set N5 := addStar N4 z Kz fz; change Compat7 T c N5 at hN5
    have hdy4 : 4 ≤ degN N5 y := by
      have h1 : degN N1 y = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx]
      have h2 : degN N2 y = 2 := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzy.symm hzx hyx) (not_mem_usedEdges_empty _))]; simp [N1, N0, degN_addEdge, degN_empty_zero, hyx, hyx.symm]
      have := hdeg3_le y; have := hdeg4_le y; have := hdeg5_le y; omega
    have hdx4 : 4 ≤ degN N5 x := by
      have h1 : degN N1 x = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx.symm]
      have h2 : 1 ≤ degN N2 x := (le_of_eq h1.symm).trans (degN_addEdge_ge _ _ _ _ _)
      have := hdeg3_le x; have := hdeg4_le x; have := hdeg5_le x; omega
    have hdz4 : 4 ≤ degN N5 z := by
      have h2 : 1 ≤ degN N2 z := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzy.symm hzx hyx) (not_mem_usedEdges_empty _))]; simp
      have := hdeg3_le z; have := hdeg4_le z; have := hdeg5_le z; omega
    have hge4_rest : ∀ v, v ≠ x → v ≠ y → v ≠ z → 4 ≤ d T v := fun v h1 h2 h3 => by
      have h3v := hge3 v h1 h2 h3
      by_contra hlt
      have hvS : v ∈ S3 := mem_filter.mpr ⟨mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ v⟩⟩, by omega⟩
      rw [card_eq_zero.mp hS3_0] at hvS; exact notMem_empty v hvS
    refine recovery_of_hard_star hT hc hN5 ?_ ?_ y ?_
    · intro v hv1
      by_cases h1 : v = x; exact h1 ▸ hdx4
      by_cases h2 : v = y; exact h2 ▸ hdy4
      by_cases h3 : v = z; exact h3 ▸ hdz4
      have := hge4_rest v h1 h2 h3; omega
    · intro v hv2
      by_cases h1 : v = x; subst h1; omega
      by_cases h2 : v = y; subst h2; omega
      by_cases h3 : v = z; subst h3; omega
      have := hge4_rest v h1 h2 h3; omega
    · intro a b hab hbp _ ha5 hb5 hsum
      have hda3 : d T a ≤ 3 := by have := degE_eq hT hN5 a; omega
      have hdb3 : d T b ≤ 3 := by have := degE_eq hT hN5 b; omega
      by_cases ha2 : a = y; exact Or.inl ha2
      by_cases hb2 : b = y; exact Or.inr hb2
      by_cases ha1 : a = x
      · subst ha1
        by_cases hb3 : b = z; exact absurd (hb3 ▸ hbp) hzx_p
        have := hge4_rest b hab.symm hb2 hb3; omega
      by_cases ha3 : a = z
      · subst ha3
        by_cases hb1 : b = x; exact absurd (pNbr_symm (hb1 ▸ hbp)) hzx_p
        have := hge4_rest b hb1 hb2 hab.symm; omega
      have := hge4_rest a ha1 ha2 ha3
      by_cases hb1 : b = x; omega
      by_cases hb3 : b = z; omega
      have := hge4_rest b hb1 hb2 hb3; omega

set_option maxHeartbeats 1200000 in
lemma solve_p7_L1_d2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {x y z : Pt} (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y)
    (hx : d T x = 1) (hy : d T y = 1) (hz1 : d T z ≠ 1) (hzd_le2 : d T z ≤ 2) (hzd_ge1 : 1 ≤ d T z)
    (hypx : y ∈ pNbr T x) (tx ty : Blk)
    (htx_eq : T.filter (fun t => x ∈ t) = {tx})
    (hty_eq : T.filter (fun t => y ∈ t) = {ty})
    (htx_in : tx ∈ T ∧ x ∈ tx) (hty_in : ty ∈ T ∧ y ∈ ty)
    (htx_ty : tx ≠ ty)
    (hT_eq_H : ∀ w ∈ (univ.erase x).erase y, d T w = d (T.filter fun t => x ∉ t ∧ y ∉ t) w + (if w ∈ tx then 1 else 0) + (if w ∈ ty then 1 else 0))
    (hH_leT : ∀ w, d (T.filter fun t => x ∉ t ∧ y ∉ t) w ≤ d T w)
    (hS3_bound : (((univ.erase x).erase y).filter fun w => d T w = 3).card + (4 - d (T.filter fun t => x ∉ t ∧ y ∉ t) z) ≤ 4)
    (hge3 : ∀ v, v ≠ x → v ≠ y → v ≠ z → 3 ≤ d T v) :
    SaturatedRecovery T := by
  have hxpy : x ∈ pNbr T y := pNbr_symm hypx
  set H := T.filter fun t => x ∉ t ∧ y ∉ t
  let V10 : Blk := (univ.erase x).erase y
  set S3 := V10.filter fun w => d T w = 3
  have hzV : z ∈ V10 := mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩
  have hFx_card : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFy_card : (freeC c y).card = 6 := by have := card_freeC hc y; omega
  have hN0 : Compat7 T c (fun _ : Col7 => (∅ : Spc)) :=
    ⟨fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
     fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _⟩
  let N0 : Col7 → Spc := fun _ => ∅
  have hz2 : d T z = 2 := by omega
  have hFz_card : (freeC c z).card = 5 := by have := card_freeC hc z; omega
  by_cases hzx_p : z ∈ pNbr T x
  · by_cases hzy_p : z ∈ pNbr T y
    · -- {x, y, z} is K_3 in Pairs! Absorb {x,y}, {x,z}, {y,z}, then z gets 1 (hall_star_5_3_1 -> non-tight!),
      -- x gets 3 (hall_star_7_4_3, M<=1 -> non-tight!), y gets 2 (hall_star_7_4_2, M<=4)! Only y tight in L!
      obtain ⟨c1, hc1⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c y); omega : 0 < (freeC c x ∩ freeC c y).card)
      obtain ⟨c2, hc2⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z); by_cases h : c1 ∈ freeC c x ∩ freeC c z <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega : 0 < ((freeC c x ∩ freeC c z).erase c1).card)
      obtain ⟨c3, hc3⟩ := card_pos.mp (by
        have h4 := inter_card_ge_of_univ7 (A := freeC c y) (B := freeC c z)
        have h1 := card_sdiff_add_card_inter (freeC c y ∩ freeC c z) {c1, c2}
        have h2 : ((freeC c y ∩ freeC c z) ∩ {c1, c2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
        omega : 0 < ((freeC c y ∩ freeC c z) \ {c1, c2}).card)
      have hc1x := (mem_inter.mp hc1).1; have hc1y := (mem_inter.mp hc1).2
      have hc21 : c2 ≠ c1 := (mem_erase.mp hc2).1
      have hc2x := (mem_inter.mp (mem_erase.mp hc2).2).1; have hc2z := (mem_inter.mp (mem_erase.mp hc2).2).2
      have hc3y := (mem_inter.mp (mem_sdiff.mp hc3).1).1; have hc3z := (mem_inter.mp (mem_sdiff.mp hc3).1).2
      have hc31 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
      have hc32 : c3 ≠ c2 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
      let N1 := addEdge N0 c1 x y
      have hN1 : Compat7 T c N1 := compat7_addEdge hT hN0 hyx.symm hypx (mem_freeC_iff.mp hc1x) (mem_freeC_iff.mp hc1y) (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) (not_mem_usedEdges_empty _)
      let N2 := addEdge N1 c2 x z
      have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hzx.symm hzx_p (mem_freeC_iff.mp hc2x) (mem_freeC_iff.mp hc2z)
        (nmuv_ne hc21 (not_mem_usedV_empty _ _)) (nmuv_ne hc21 (not_mem_usedV_empty _ _))
        (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))
      let N3 := addEdge N2 c3 y z
      have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hzy.symm hzy_p (mem_freeC_iff.mp hc3y) (mem_freeC_iff.mp hc3z)
        (nmuv_ne hc32 (nmuv_ne hc31 (not_mem_usedV_empty _ _)))
        (nmuv_ne hc32 (nmuv_ne hc31 (not_mem_usedV_empty _ _)))
        (not_mem_usedEdges_addEdge (pair_ne_right_eq hzy.symm hyx hzx)
          (not_mem_usedEdges_addEdge (pne3 hzy.symm hyx hzx) (not_mem_usedEdges_empty _)))
      have hN3_sub : ∀ i, usedV N3 i ⊆ {x, y, z} :=
        usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _ )))
      have hN3_ed : ∀ a b, a ≠ x → a ≠ y → a ≠ z → ({b, a} : Blk) ∉ usedEdges N3 := fun a b hax hay haz =>
        not_mem_usedEdges_addEdge_of_not_mem (by simp [hay, haz])
          (not_mem_usedEdges_addEdge_of_not_mem (by simp [hax, haz])
            (not_mem_usedEdges_addEdge_of_not_mem (by simp [hax, hay]) (not_mem_usedEdges_empty _)))
      -- z gets 1 edge into Uz = (pNbr T z \ {x, y}), |Uz| = 5, |Fz| = 3, M = 0!
      let Uz := ((pNbr T z).erase x).erase y
      have hUz5 : 5 ≤ Uz.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, pNbr_symm hzy_p⟩), card_erase_of_mem (pNbr_symm hzx_p)]; have := card_pNbr hT z; omega
      let Fz := ((freeC c z).erase c2).erase c3
      have hFz3 : Fz.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc32, hc3z⟩), card_erase_of_mem hc2z, hFz_card]
      have hMz0 : ∑ i ∈ Fz, (Uz ∩ usedV N3 i).card ≤ 1 := by
        rw [sum_eq_zero fun i _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          have h2 := hN3_sub i (mem_inter.mp hv).2; simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl
          · exact (mem_erase.mp (mem_of_mem_erase (mem_inter.mp hv).1)).1 rfl
          · exact (mem_erase.mp (mem_inter.mp hv).1).1 rfl
          · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_inter.mp hv).1))).2.1 rfl)]; omega
      obtain ⟨Kz, fz, hKzF, hKz1, hfzU, _, hN4, hdeg4, hdeg4_le⟩ :=
        hall_star_5_3_1 hT hc hpair hN3 hFz3 hUz5 hMz0
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase hi)), fun hz3 => by
            have hi3 : i ≠ c3 := (mem_erase.mp hi).1
            have hi2 : i ≠ c2 := (mem_erase.mp (mem_of_mem_erase hi)).1
            by_cases hi1 : i = c1
            · subst hi1; simp [N3, N2, N1, N0, usedV_addEdge, usedV_empty, hi3, hi2, hzx, hzy] at hz3
            · exact nmuv_ne hi3 (nmuv_ne hi2 (nmuv_ne hi1 (not_mem_usedV_empty i z))) hz3⟩)
          (fun v hv => mem_of_mem_erase (mem_of_mem_erase hv))
          (fun v hv => hN3_ed v z (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1 (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.1)
      set N4 := addStar N3 z Kz fz; change Compat7 T c N4 at hN4
      -- x gets 3 edges into Ux = pNbr T x \ {y, z}, |Ux| = 7, |Fx| = 4, M <= 1 (from Kz)!
      let Ux := ((pNbr T x).erase y).erase z
      have hUx7 : 7 ≤ Ux.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hzy, hzx_p⟩), card_erase_of_mem hypx]; have := card_pNbr hT x; omega
      let Fx := ((freeC c x).erase c1).erase c2
      have hFx4 : Fx.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc21, hc2x⟩), card_erase_of_mem hc1x, hFx_card]
      have hMx : ∑ i ∈ Fx, (Ux ∩ usedV N4 i).card ≤ 1 := by
        have hle1 : ∀ i ∈ Fx, (Ux ∩ usedV N4 i).card ≤ if i ∈ Kz then 1 else 0 := fun i _ => by
          split_ifs with hiK
          · have hsub : Ux ∩ usedV N4 i ⊆ {fz i} := fun v hv => by
              obtain ⟨hvU, hv4⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N3 z Kz fz i hv4) with hv3 | hvzf
              · have h2 := hN3_sub i hv3; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).2.1
                · exact absurd rfl (mem_erase.mp (mem_of_mem_erase hvU)).1
                · exact absurd rfl (mem_erase.mp hvU).1
              · rw [if_pos hiK] at hvzf; simp only [mem_insert, mem_singleton] at hvzf
                rcases hvzf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_singleton_self _
            exact (card_le_card hsub).trans (by simp)
          · have hemp : Ux ∩ usedV N4 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨hvU, hv4⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N3 z Kz fz i hv4) with hv3 | hvzf
              · have h2 := hN3_sub i hv3; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).2.1 rfl
                · exact (mem_erase.mp (mem_of_mem_erase hvU)).1 rfl
                · exact (mem_erase.mp hvU).1 rfl
              · rw [if_neg hiK] at hvzf; exact notMem_empty v hvzf
            rw [hemp, card_empty]
        calc ∑ i ∈ Fx, (Ux ∩ usedV N4 i).card ≤ ∑ i ∈ Fx, (if i ∈ Kz then 1 else 0) := sum_le_sum hle1
          _ = (Fx ∩ Kz).card := by rw [← card_filter, filter_mem_eq_inter]
          _ ≤ Kz.card := card_le_card inter_subset_right
          _ ≤ 1 := by omega
      obtain ⟨Kx, fx, hKxF, hKx3, hfxU, _, hN5, hdeg5, hdeg5_le⟩ :=
        hall_star_7_4_3 hT hpair hN4 hFx4 hUx7 hMx
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase hi)), fun hx4 => by
            have hi2 : i ≠ c2 := (mem_erase.mp hi).1
            have hi1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi)).1
            rcases mem_union.mp (usedV_addStar_sub N3 z Kz fz i hx4) with hx3 | hxzf
            · by_cases hi3 : i = c3
              · subst hi3; simp [N3, N2, N1, N0, usedV_addEdge, usedV_empty, hi2, hi1, hyx.symm, hzx.symm] at hx3
              · exact nmuv_ne hi3 (nmuv_ne hi2 (nmuv_ne hi1 (not_mem_usedV_empty i x))) hx3
            · split_ifs at hxzf with hiK
              · simp only [mem_insert, mem_singleton] at hxzf
                rcases hxzf with h' | h'; exact hzx.symm h'; exact (mem_erase.mp (mem_of_mem_erase (hfzU i hiK).1)).1 h'.symm
              · exact notMem_empty x hxzf⟩)
          (fun v hv => mem_of_mem_erase (mem_of_mem_erase hv))
          (fun v hv hx4 => by
            rcases mem_union.mp (usedEdges_addStar_sub N3 z Kz fz hx4) with h3 | h4
            · exact hN3_ed v x (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.1 (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1 h3
            · obtain ⟨j, _, heq⟩ := mem_image.mp h4
              have hz_in : z ∈ ({x, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hz_in
              exact hz_in.elim hzx (mem_erase.mp hv).1.symm)
      set N5 := addStar N4 x Kx fx; change Compat7 T c N5 at hN5
      -- y gets 2 edges into Uy = pNbr T y \ {x, z}, |Uy| = 7, |Fy| = 4, M <= 1 + 3 = 4!
      let Uy := ((pNbr T y).erase x).erase z
      have hUy7 : 7 ≤ Uy.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hzx, hzy_p⟩), card_erase_of_mem hxpy]; have := card_pNbr hT y; omega
      let Fy := ((freeC c y).erase c1).erase c3
      have hFy4 : Fy.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc31, hc3y⟩), card_erase_of_mem hc1y, hFy_card]
      have hMy : ∑ i ∈ Fy, (Uy ∩ usedV N5 i).card ≤ 4 := by
        have hle : ∀ i ∈ Fy, (Uy ∩ usedV N5 i).card ≤ (if i ∈ Kz then 1 else 0) + (if i ∈ Kx then 1 else 0) := fun i _ => by
          have hsub : Uy ∩ usedV N5 i ⊆ (if i ∈ Kz then {fz i} else ∅) ∪ (if i ∈ Kx then {fx i} else ∅) := fun v hv => by
            obtain ⟨hvU, hv5⟩ := mem_inter.mp hv
            rcases mem_union.mp (usedV_addStar_sub N4 x Kx fx i hv5) with hv4 | hvxf
            · rcases mem_union.mp (usedV_addStar_sub N3 z Kz fz i hv4) with hv3 | hvzf
              · have h2 := hN3_sub i hv3; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact absurd rfl (mem_erase.mp (mem_of_mem_erase hvU)).1
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).2.1
                · exact absurd rfl (mem_erase.mp hvU).1
              · split_ifs at hvzf with hiK
                · simp only [mem_insert, mem_singleton] at hvzf
                  rcases hvzf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_union_left _ (by simp [hiK])
                · exact absurd hvzf (notMem_empty _)
            · split_ifs at hvxf with hiK
              · simp only [mem_insert, mem_singleton] at hvxf
                rcases hvxf with rfl | rfl; exact absurd rfl (mem_erase.mp (mem_of_mem_erase hvU)).1; exact mem_union_right _ (by simp [hiK])
              · exact absurd hvxf (notMem_empty _)
          refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
          · split_ifs <;> simp
          · split_ifs <;> simp
        calc ∑ i ∈ Fy, (Uy ∩ usedV N5 i).card
            ≤ ∑ i ∈ Fy, ((if i ∈ Kz then 1 else 0) + (if i ∈ Kx then 1 else 0)) := sum_le_sum hle
          _ = (Fy ∩ Kz).card + (Fy ∩ Kx).card := by rw [sum_add_distrib, ← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter]
          _ ≤ Kz.card + Kx.card := Nat.add_le_add (card_le_card inter_subset_right) (card_le_card inter_subset_right)
          _ ≤ 4 := by omega
      obtain ⟨Ky, fy, hKyF, hKy2, _, _, hN6, hdeg6, hdeg6_le⟩ :=
        hall_star_7_4_2 hT hpair hN5 hFy4 hUy7 hMy
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase hi)), fun hy5 => by
            have hi3 : i ≠ c3 := (mem_erase.mp hi).1
            have hi1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi)).1
            rcases mem_union.mp (usedV_addStar_sub N4 x Kx fx i hy5) with hy4 | hyxf
            · rcases mem_union.mp (usedV_addStar_sub N3 z Kz fz i hy4) with hy3 | hyzf
              · by_cases hi2 : i = c2
                · subst hi2; simp [N3, N2, N1, N0, usedV_addEdge, usedV_empty, hi3, hi1, hyx, hzy.symm] at hy3
                · exact nmuv_ne hi3 (nmuv_ne hi2 (nmuv_ne hi1 (not_mem_usedV_empty i y))) hy3
              · split_ifs at hyzf with hiK
                · simp only [mem_insert, mem_singleton] at hyzf
                  rcases hyzf with h' | h'; exact hzy.symm h'; exact (mem_erase.mp (hfzU i hiK).1).1 h'.symm
                · exact notMem_empty y hyzf
            · split_ifs at hyxf with hiK
              · simp only [mem_insert, mem_singleton] at hyxf
                rcases hyxf with h' | h'; exact hyx h'; exact (mem_erase.mp (mem_of_mem_erase (hfxU i hiK).1)).1 h'.symm
              · exact notMem_empty y hyxf⟩)
          (fun v hv => mem_of_mem_erase (mem_of_mem_erase hv))
          (fun v hv hy5 => by
            rcases mem_union.mp (usedEdges_addStar_sub N4 x Kx fx hy5) with h4 | h5
            · rcases mem_union.mp (usedEdges_addStar_sub N3 z Kz fz h4) with h3 | h4'
              · exact hN3_ed v y (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.1 (mem_erase.mp hv).1 h3
              · obtain ⟨j, _, heq⟩ := mem_image.mp h4'
                have hz_in : z ∈ ({y, v} : Blk) := heq ▸ (by simp)
                simp only [mem_insert, mem_singleton] at hz_in
                exact hz_in.elim hzy (mem_erase.mp hv).1.symm
            · obtain ⟨j, _, heq⟩ := mem_image.mp h5
              have hx_in : x ∈ ({y, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hx_in
              exact hx_in.elim hyx.symm (mem_erase.mp (mem_of_mem_erase hv)).1.symm)
      set N6 := addStar N5 y Ky fy; change Compat7 T c N6 at hN6
      -- Degrees: x >= 5 (dE<=4), z >= 3 (dE<=4), y >= 4 (dE<=5)! So y is the ONLY tight vertex in L!
      have hdx5 : 5 ≤ degN N6 x := by
        have h1 : degN N1 x = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx.symm]
        have h2 : degN N2 x = 2 := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))]; simp [N1, N0, degN_addEdge, degN_empty_zero, hyx, hyx.symm]
        have h3 : 2 ≤ degN N3 x := (le_of_eq h2.symm).trans (degN_addEdge_ge _ _ _ _ _)
        have := hdeg4_le x; have := hdeg5_le x; have := hdeg6_le x; omega
      have hdy4 : 4 ≤ degN N6 y := by
        have h1 : degN N1 y = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx]
        have h2 : 1 ≤ degN N2 y := (le_of_eq h1.symm).trans (degN_addEdge_ge _ _ _ _ _)
        have h3 : 2 ≤ degN N3 y := by
          dsimp only [N3]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_right_eq hzy.symm hyx hzx) (not_mem_usedEdges_addEdge (pne3 hzy.symm hyx hzx) (not_mem_usedEdges_empty _)))]; simp only [true_or, or_true, ↓reduceIte]; exact Nat.add_le_add_right h2 1
        have := hdeg4_le y; have := hdeg5_le y; have := hdeg6_le y; omega
      have hdz3 : 3 ≤ degN N6 z := by
        have h2 : 1 ≤ degN N2 z := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))]; simp
        have h3 : 2 ≤ degN N3 z := by
          dsimp only [N3]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_right_eq hzy.symm hyx hzx) (not_mem_usedEdges_addEdge (pne3 hzy.symm hyx hzx) (not_mem_usedEdges_empty _)))]; simp only [true_or, or_true, ↓reduceIte]; exact Nat.add_le_add_right h2 1
        have := hdeg4_le z; have := hdeg5_le z; have := hdeg6_le z; omega
      refine recovery_of_hard_star hT hc hN6 ?_ ?_ y ?_
      · intro v hv1
        by_cases h1 : v = x; exact h1 ▸ (by omega)
        by_cases h2 : v = y; exact h2 ▸ hdy4
        by_cases h3 : v = z; subst h3; omega
        have := hge3 v h1 h2 h3; omega
      · intro v hv2
        by_cases h1 : v = x; subst h1; omega
        by_cases h2 : v = y; subst h2; omega
        by_cases h3 : v = z; exact h3 ▸ (by omega)
        have := hge3 v h1 h2 h3; omega
      · intro a b hab _ _ ha5 hb5 hsum
        by_cases ha1 : a = x; subst ha1; have := degE_eq hT hN6 a; omega
        by_cases hb1 : b = x; subst hb1; have := degE_eq hT hN6 b; omega
        by_cases ha3 : a = z; subst ha3; have := degE_eq hT hN6 a; omega
        by_cases hb3 : b = z; subst hb3; have := degE_eq hT hN6 b; omega
        by_cases ha2 : a = y; exact Or.inl ha2
        by_cases hb2 : b = y; exact Or.inr hb2
        have := hge3 a ha1 ha2 ha3; have := hge3 b hb1 hb2 hb3; omega
    · -- z ∈ pNbr T x, z ∉ pNbr T y => z ∈ ty => d H z <= 1 => S3.card <= 1!
      have hz_ty : z ∈ ty := by by_contra h; exact hzy_p (mem_pNbr_x hy hty_in.1 hty_in.2 h)
      have hdHz_le1 : d H z ≤ 1 := by have := hT_eq_H z hzV; rw [if_pos hz_ty] at this; omega
      have hS3_le1 : S3.card ≤ 1 := by omega
      -- Absorb {x, y} in c1, {x, z} in c2; z gets 1 (hall_star_6_3_1, M=0), x gets 2 (hall_star_7_4_2, M<=1), y gets 3 (hall_star_8_5_3, M<=3)!
      obtain ⟨c1, hc1⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c y); omega : 0 < (freeC c x ∩ freeC c y).card)
      obtain ⟨c2, hc2⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z); by_cases h : c1 ∈ freeC c x ∩ freeC c z <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega : 0 < ((freeC c x ∩ freeC c z).erase c1).card)
      have hc1x := (mem_inter.mp hc1).1; have hc1y := (mem_inter.mp hc1).2
      have hc21 : c2 ≠ c1 := (mem_erase.mp hc2).1
      have hc2x := (mem_inter.mp (mem_erase.mp hc2).2).1; have hc2z := (mem_inter.mp (mem_erase.mp hc2).2).2
      let N1 := addEdge N0 c1 x y
      have hN1 : Compat7 T c N1 := compat7_addEdge hT hN0 hyx.symm hypx (mem_freeC_iff.mp hc1x) (mem_freeC_iff.mp hc1y) (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) (not_mem_usedEdges_empty _)
      let N2 := addEdge N1 c2 x z
      have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hzx.symm hzx_p (mem_freeC_iff.mp hc2x) (mem_freeC_iff.mp hc2z)
        (nmuv_ne hc21 (not_mem_usedV_empty _ _)) (nmuv_ne hc21 (not_mem_usedV_empty _ _))
        (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))
      have hN2_sub : ∀ i, usedV N2 i ⊆ {x, y, z} :=
        usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _))
      have hN2_ed : ∀ a b, a ≠ x → a ≠ y → a ≠ z → ({b, a} : Blk) ∉ usedEdges N2 := fun a b hax hay haz =>
        not_mem_usedEdges_addEdge_of_not_mem (by simp [hax, haz])
          (not_mem_usedEdges_addEdge_of_not_mem (by simp [hax, hay]) (not_mem_usedEdges_empty _))
      -- z gets 1 edge into Uz = (pNbr T z).erase x (card 6, y ∉ Uz!) using 3 colors of (freeC c z).erase c2 (card 4 -> pick 3 avoiding c1!)
      let Uz := (pNbr T z).erase x
      have hUz6 : 6 ≤ Uz.card := by rw [card_erase_of_mem (pNbr_symm hzx_p)]; have := card_pNbr hT z; omega
      have hy_nUz : y ∉ Uz := fun h => hzy_p (pNbr_symm (mem_of_mem_erase h))
      have hFz_ge3 : 3 ≤ (((freeC c z).erase c2).erase c1).card := by
        have h4 : ((freeC c z).erase c2).card = 4 := by rw [card_erase_of_mem hc2z, hFz_card]
        by_cases h : c1 ∈ (freeC c z).erase c2 <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
      obtain ⟨Fz, hFz_sub, hFz3⟩ := exists_subset_card_eq hFz_ge3
      have hMz0 : ∑ i ∈ Fz, (Uz ∩ usedV N2 i).card ≤ 2 := by
        rw [sum_eq_zero fun i _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          have h2 := hN2_sub i (mem_inter.mp hv).2; simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl
          · exact (mem_erase.mp (mem_inter.mp hv).1).1 rfl
          · exact hy_nUz (mem_inter.mp hv).1
          · exact (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hv).1)).2.1 rfl)]; omega
      obtain ⟨Kz, fz, hKzF, hKz1, hfzU, _, hN3, hdeg3, hdeg3_le⟩ :=
        hall_star_6_3_1 hT hc hpair hN2 hFz3 hUz6 hMz0
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase (hFz_sub hi))),
            nmuv_ne (mem_erase.mp (mem_of_mem_erase (hFz_sub hi))).1
              (nmuv_ne (mem_erase.mp (hFz_sub hi)).1 (not_mem_usedV_empty i z))⟩)
          (fun v hv => mem_of_mem_erase hv)
          (fun v hv => hN2_ed v z (mem_erase.mp hv).1 (fun h => hy_nUz (h ▸ hv)) (mem_filter.mp (mem_of_mem_erase hv)).2.1)
      set N3 := addStar N2 z Kz fz; change Compat7 T c N3 at hN3
      -- x gets 2 edges into Ux = pNbr T x \ {y, z} (card 7), Fx = (freeC c x \ {c1, c2}) (card 4), M <= 1!
      let Ux := ((pNbr T x).erase y).erase z
      have hUx7 : 7 ≤ Ux.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hzy, hzx_p⟩), card_erase_of_mem hypx]; have := card_pNbr hT x; omega
      let Fx := ((freeC c x).erase c1).erase c2
      have hFx4 : Fx.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc21, hc2x⟩), card_erase_of_mem hc1x, hFx_card]
      have hMx : ∑ i ∈ Fx, (Ux ∩ usedV N3 i).card ≤ 4 := by
        have hle1 : ∀ i ∈ Fx, (Ux ∩ usedV N3 i).card ≤ if i ∈ Kz then 1 else 0 := fun i _ => by
          split_ifs with hiK
          · have hsub : Ux ∩ usedV N3 i ⊆ {fz i} := fun v hv => by
              obtain ⟨hvU, hv3⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N2 z Kz fz i hv3) with hv2 | hvzf
              · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).2.1
                · exact absurd rfl (mem_erase.mp (mem_of_mem_erase hvU)).1
                · exact absurd rfl (mem_erase.mp hvU).1
              · rw [if_pos hiK] at hvzf; simp only [mem_insert, mem_singleton] at hvzf
                rcases hvzf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_singleton_self _
            exact (card_le_card hsub).trans (by simp)
          · have hemp : Ux ∩ usedV N3 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨hvU, hv3⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N2 z Kz fz i hv3) with hv2 | hvzf
              · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).2.1 rfl
                · exact (mem_erase.mp (mem_of_mem_erase hvU)).1 rfl
                · exact (mem_erase.mp hvU).1 rfl
              · rw [if_neg hiK] at hvzf; exact notMem_empty v hvzf
            rw [hemp, card_empty]
        calc ∑ i ∈ Fx, (Ux ∩ usedV N3 i).card ≤ ∑ i ∈ Fx, (if i ∈ Kz then 1 else 0) := sum_le_sum hle1
          _ = (Fx ∩ Kz).card := by rw [← card_filter, filter_mem_eq_inter]
          _ ≤ Kz.card := card_le_card inter_subset_right
          _ ≤ 4 := by omega
      obtain ⟨Kx, fx, hKxF, hKx2, hfxU, _, hN4, hdeg4, hdeg4_le⟩ :=
        hall_star_7_4_2 hT hpair hN3 hFx4 hUx7 hMx
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase hi)), fun hx3 => by
            rcases mem_union.mp (usedV_addStar_sub N2 z Kz fz i hx3) with hx2 | hxzf
            · exact nmuv_ne (mem_erase.mp hi).1 (nmuv_ne (mem_erase.mp (mem_of_mem_erase hi)).1 (not_mem_usedV_empty i x)) hx2
            · split_ifs at hxzf with hiK
              · simp only [mem_insert, mem_singleton] at hxzf
                rcases hxzf with h' | h'; exact hzx.symm h'; exact (mem_erase.mp (hfzU i hiK).1).1 h'.symm
              · exact notMem_empty x hxzf⟩)
          (fun v hv => mem_of_mem_erase (mem_of_mem_erase hv))
          (fun v hv hx3 => by
            rcases mem_union.mp (usedEdges_addStar_sub N2 z Kz fz hx3) with h2 | h3
            · exact hN2_ed v x (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.1 (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1 h2
            · obtain ⟨j, _, heq⟩ := mem_image.mp h3
              have hz_in : z ∈ ({x, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hz_in
              exact hz_in.elim hzx (mem_erase.mp hv).1.symm)
      set N4 := addStar N3 x Kx fx; change Compat7 T c N4 at hN4
      -- y gets 3 edges into Uy = (pNbr T y).erase x (card 8, z ∉ Uy!), Fy = (freeC c y).erase c1 (card 5), M <= 1 + 2 = 3 <= 5!
      let Uy := (pNbr T y).erase x
      have hUy8 : 8 ≤ Uy.card := by rw [card_erase_of_mem hxpy]; have := card_pNbr hT y; omega
      have hz_nUy : z ∉ Uy := fun h => hzy_p (mem_of_mem_erase h)
      let Fy := (freeC c y).erase c1
      have hFy5 : Fy.card = 5 := by rw [card_erase_of_mem hc1y, hFy_card]
      have hMy : ∑ i ∈ Fy, (Uy ∩ usedV N4 i).card ≤ 5 := by
        have hle : ∀ i ∈ Fy, (Uy ∩ usedV N4 i).card ≤ (if i ∈ Kz then 1 else 0) + (if i ∈ Kx then 1 else 0) := fun i _ => by
          have hsub : Uy ∩ usedV N4 i ⊆ (if i ∈ Kz then {fz i} else ∅) ∪ (if i ∈ Kx then {fx i} else ∅) := fun v hv => by
            obtain ⟨hvU, hv4⟩ := mem_inter.mp hv
            rcases mem_union.mp (usedV_addStar_sub N3 x Kx fx i hv4) with hv3 | hvxf
            · rcases mem_union.mp (usedV_addStar_sub N2 z Kz fz i hv3) with hv2 | hvzf
              · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact absurd rfl (mem_erase.mp hvU).1
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase hvU)).2.1
                · exact absurd hvU hz_nUy
              · split_ifs at hvzf with hiK
                · simp only [mem_insert, mem_singleton] at hvzf
                  rcases hvzf with rfl | rfl; exact absurd hvU hz_nUy; exact mem_union_left _ (by simp [hiK])
                · exact absurd hvzf (notMem_empty _)
            · split_ifs at hvxf with hiK
              · simp only [mem_insert, mem_singleton] at hvxf
                rcases hvxf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_union_right _ (by simp [hiK])
              · exact absurd hvxf (notMem_empty _)
          refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
          · split_ifs <;> simp
          · split_ifs <;> simp
        calc ∑ i ∈ Fy, (Uy ∩ usedV N4 i).card
            ≤ ∑ i ∈ Fy, ((if i ∈ Kz then 1 else 0) + (if i ∈ Kx then 1 else 0)) := sum_le_sum hle
          _ = (Fy ∩ Kz).card + (Fy ∩ Kx).card := by rw [sum_add_distrib, ← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter]
          _ ≤ Kz.card + Kx.card := Nat.add_le_add (card_le_card inter_subset_right) (card_le_card inter_subset_right)
          _ ≤ 5 := by omega
      obtain ⟨Ky, fy, hKyF, hKy3, _, _, hN5, hdeg5, hdeg5_le⟩ :=
        hall_star_8_5_3 hT hpair hN4 hFy5 hUy8 hMy
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase hi), fun hy4 => by
            rcases mem_union.mp (usedV_addStar_sub N3 x Kx fx i hy4) with hy3 | hyxf
            · rcases mem_union.mp (usedV_addStar_sub N2 z Kz fz i hy3) with hy2 | hyzf
              · by_cases hi2 : i = c2
                · subst hi2; simp [N2, N1, N0, usedV_addEdge, usedV_empty, hc21, hyx, hzy.symm] at hy2
                · exact nmuv_ne hi2 (nmuv_ne (mem_erase.mp hi).1 (not_mem_usedV_empty i y)) hy2
              · split_ifs at hyzf with hiK
                · simp only [mem_insert, mem_singleton] at hyzf
                  rcases hyzf with h' | h'; exact hzy.symm h'; exact hy_nUz (h' ▸ (hfzU i hiK).1)
                · exact notMem_empty y hyzf
            · split_ifs at hyxf with hiK
              · simp only [mem_insert, mem_singleton] at hyxf
                rcases hyxf with h' | h'; exact hyx h'; exact (mem_erase.mp (mem_of_mem_erase (hfxU i hiK).1)).1 h'.symm
              · exact notMem_empty y hyxf⟩)
          (fun v hv => mem_of_mem_erase hv)
          (fun v hv hy4 => by
            rcases mem_union.mp (usedEdges_addStar_sub N3 x Kx fx hy4) with h3 | h4
            · rcases mem_union.mp (usedEdges_addStar_sub N2 z Kz fz h3) with h2 | h3'
              · exact hN2_ed v y (mem_erase.mp hv).1 (mem_filter.mp (mem_of_mem_erase hv)).2.1 (fun h => hz_nUy (h ▸ hv)) h2
              · obtain ⟨j, _, heq⟩ := mem_image.mp h3'
                have hz_in : z ∈ ({y, v} : Blk) := heq ▸ (by simp)
                simp only [mem_insert, mem_singleton] at hz_in
                exact hz_in.elim hzy (fun h => hz_nUy (h ▸ hv))
            · obtain ⟨j, _, heq⟩ := mem_image.mp h4
              have hx_in : x ∈ ({y, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hx_in
              exact hx_in.elim hyx.symm (mem_erase.mp hv).1.symm)
      set N5 := addStar N4 y Ky fy; change Compat7 T c N5 at hN5
      have hdx4 : 4 ≤ degN N5 x := by
        have h1 : degN N1 x = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx.symm]
        have h2 : degN N2 x = 2 := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))]; simp [N1, N0, degN_addEdge, degN_empty_zero, hyx, hyx.symm]
        have := hdeg3_le x; have := hdeg4_le x; have := hdeg5_le x; omega
      have hdy4 : 4 ≤ degN N5 y := by
        have h1 : degN N1 y = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx]
        have h2 : 1 ≤ degN N2 y := (le_of_eq h1.symm).trans (degN_addEdge_ge _ _ _ _ _)
        have := hdeg3_le y; have := hdeg4_le y; have := hdeg5_le y; omega
      have hdz2 : 2 ≤ degN N5 z := by
        have h2 : 1 ≤ degN N2 z := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzx.symm hzy hyx.symm) (not_mem_usedEdges_empty _))]; simp
        have := hdeg3_le z; have := hdeg4_le z; have := hdeg5_le z; omega
      have h2_used : ({x, y} : Blk) ∈ usedEdges N5 ∧ ({x, z} : Blk) ∈ usedEdges N5 := by
        have hsub : usedEdges N2 ⊆ usedEdges N5 := fun e he =>
          usedEdges_addStar_sup N4 y Ky fy (usedEdges_addStar_sup N3 x Kx fx (usedEdges_addStar_sup N2 z Kz fz he))
        refine ⟨hsub ?_, hsub ?_⟩ <;> simp [N2, N1, N0, usedEdges_addEdge]
      let w0 : Pt := if h : S3.Nonempty then Classical.choose h else x
      have hS3_eq : ∀ v ∈ S3, v = w0 := fun v hv => by
        have hne : S3.Nonempty := ⟨v, hv⟩
        dsimp only [w0]; rw [dif_pos hne]
        exact card_le_one.mp hS3_le1 v hv (Classical.choose hne) (Classical.choose_spec hne)
      refine recovery_of_hard_star hT hc hN5 ?_ ?_ w0 ?_
      · intro v hv1
        by_cases h1 : v = x; exact h1 ▸ hdx4
        by_cases h2 : v = y; exact h2 ▸ hdy4
        by_cases h3 : v = z; subst h3; omega
        have := hge3 v h1 h2 h3; omega
      · intro v hv2
        by_cases h1 : v = x; subst h1; omega
        by_cases h2 : v = y; subst h2; omega
        by_cases h3 : v = z; exact h3 ▸ hdz2
        have := hge3 v h1 h2 h3; omega
      · intro a b hab hbp hnu ha5 hb5 hsum
        have hda3 : d T a ≤ 3 := by have := degE_eq hT hN5 a; omega
        have hdb3 : d T b ≤ 3 := by have := degE_eq hT hN5 b; omega
        have hnot_both_L : ¬ ((a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z)) := fun ⟨ha, hb⟩ => by
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact hab rfl
          · exact hnu h2_used.1
          · exact hnu h2_used.2
          · exact hnu (by rw [E19K7Core.pair_comm]; exact h2_used.1)
          · exact hab rfl
          · exact hzy_p hbp
          · exact hnu (by rw [E19K7Core.pair_comm]; exact h2_used.2)
          · exact hzy_p (pNbr_symm hbp)
          · exact hab rfl
        by_cases haL : a = x ∨ a = y ∨ a = z
        · have hbL : ¬ (b = x ∨ b = y ∨ b = z) := fun hb => hnot_both_L ⟨haL, hb⟩
          push Not at hbL
          have hb3 := hge3 b hbL.1 hbL.2.1 hbL.2.2
          by_cases hb3' : d T b = 3
          · exact Or.inr (hS3_eq b (mem_filter.mpr ⟨mem_erase.mpr ⟨hbL.2.1, mem_erase.mpr ⟨hbL.1, mem_univ b⟩⟩, hb3'⟩))
          · have ha_ge1 := Packing.full hT a; omega
        · push Not at haL
          have ha3 := hge3 a haL.1 haL.2.1 haL.2.2
          by_cases hbL : b = x ∨ b = y ∨ b = z
          · by_cases ha3' : d T a = 3
            · exact Or.inl (hS3_eq a (mem_filter.mpr ⟨mem_erase.mpr ⟨haL.2.1, mem_erase.mpr ⟨haL.1, mem_univ a⟩⟩, ha3'⟩))
            · have hb_ge1 := Packing.full hT b; omega
          · push Not at hbL; have hb3 := hge3 b hbL.1 hbL.2.1 hbL.2.2; omega
  · by_cases hzy_p : z ∈ pNbr T y
    · -- Symmetric: z ∉ pNbr T x, z ∈ pNbr T y => z ∈ tx => d H z <= 1 => S3.card <= 1!
      have hz_tx : z ∈ tx := by by_contra h; exact hzx_p (mem_pNbr_x hx htx_in.1 htx_in.2 h)
      have hdHz_le1 : d H z ≤ 1 := by have := hT_eq_H z hzV; rw [if_pos hz_tx] at this; omega
      have hS3_le1 : S3.card ≤ 1 := by omega
      obtain ⟨c1, hc1⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c y) (B := freeC c x); omega : 0 < (freeC c y ∩ freeC c x).card)
      obtain ⟨c2, hc2⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c y) (B := freeC c z); by_cases h : c1 ∈ freeC c y ∩ freeC c z <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega : 0 < ((freeC c y ∩ freeC c z).erase c1).card)
      have hc1y := (mem_inter.mp hc1).1; have hc1x := (mem_inter.mp hc1).2
      have hc21 : c2 ≠ c1 := (mem_erase.mp hc2).1
      have hc2y := (mem_inter.mp (mem_erase.mp hc2).2).1; have hc2z := (mem_inter.mp (mem_erase.mp hc2).2).2
      let N1 := addEdge N0 c1 y x
      have hN1 : Compat7 T c N1 := compat7_addEdge hT hN0 hyx hxpy (mem_freeC_iff.mp hc1y) (mem_freeC_iff.mp hc1x) (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) (not_mem_usedEdges_empty _)
      let N2 := addEdge N1 c2 y z
      have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hzy.symm hzy_p (mem_freeC_iff.mp hc2y) (mem_freeC_iff.mp hc2z)
        (nmuv_ne hc21 (not_mem_usedV_empty _ _)) (nmuv_ne hc21 (not_mem_usedV_empty _ _))
        (not_mem_usedEdges_addEdge (pair_ne_left_eq hzy.symm hzx hyx) (not_mem_usedEdges_empty _))
      have hN2_sub : ∀ i, usedV N2 i ⊆ {y, x, z} :=
        usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _))
      have hN2_ed : ∀ a b, a ≠ y → a ≠ x → a ≠ z → ({b, a} : Blk) ∉ usedEdges N2 := fun a b hay hax haz =>
        not_mem_usedEdges_addEdge_of_not_mem (by simp [hay, haz])
          (not_mem_usedEdges_addEdge_of_not_mem (by simp [hay, hax]) (not_mem_usedEdges_empty _))
      let Uz := (pNbr T z).erase y
      have hUz6 : 6 ≤ Uz.card := by rw [card_erase_of_mem (pNbr_symm hzy_p)]; have := card_pNbr hT z; omega
      have hx_nUz : x ∉ Uz := fun h => hzx_p (pNbr_symm (mem_of_mem_erase h))
      have hFz_ge3 : 3 ≤ (((freeC c z).erase c2).erase c1).card := by
        have h4 : ((freeC c z).erase c2).card = 4 := by rw [card_erase_of_mem hc2z, hFz_card]
        by_cases h : c1 ∈ (freeC c z).erase c2 <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
      obtain ⟨Fz, hFz_sub, hFz3⟩ := exists_subset_card_eq hFz_ge3
      have hMz0 : ∑ i ∈ Fz, (Uz ∩ usedV N2 i).card ≤ 2 := by
        rw [sum_eq_zero fun i _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          have h2 := hN2_sub i (mem_inter.mp hv).2; simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl
          · exact (mem_erase.mp (mem_inter.mp hv).1).1 rfl
          · exact hx_nUz (mem_inter.mp hv).1
          · exact (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hv).1)).2.1 rfl)]; omega
      obtain ⟨Kz, fz, hKzF, hKz1, hfzU, _, hN3, hdeg3, hdeg3_le⟩ :=
        hall_star_6_3_1 hT hc hpair hN2 hFz3 hUz6 hMz0
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase (hFz_sub hi))),
            nmuv_ne (mem_erase.mp (mem_of_mem_erase (hFz_sub hi))).1
              (nmuv_ne (mem_erase.mp (hFz_sub hi)).1 (not_mem_usedV_empty i z))⟩)
          (fun v hv => mem_of_mem_erase hv)
          (fun v hv => hN2_ed v z (mem_erase.mp hv).1 (fun h => hx_nUz (h ▸ hv)) (mem_filter.mp (mem_of_mem_erase hv)).2.1)
      set N3 := addStar N2 z Kz fz; change Compat7 T c N3 at hN3
      let Uy := ((pNbr T y).erase x).erase z
      have hUy7 : 7 ≤ Uy.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hzx, hzy_p⟩), card_erase_of_mem hxpy]; have := card_pNbr hT y; omega
      let Fy := ((freeC c y).erase c1).erase c2
      have hFy4 : Fy.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc21, hc2y⟩), card_erase_of_mem hc1y, hFy_card]
      have hMy : ∑ i ∈ Fy, (Uy ∩ usedV N3 i).card ≤ 4 := by
        have hle1 : ∀ i ∈ Fy, (Uy ∩ usedV N3 i).card ≤ if i ∈ Kz then 1 else 0 := fun i _ => by
          split_ifs with hiK
          · have hsub : Uy ∩ usedV N3 i ⊆ {fz i} := fun v hv => by
              obtain ⟨hvU, hv3⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N2 z Kz fz i hv3) with hv2 | hvzf
              · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).2.1
                · exact absurd rfl (mem_erase.mp (mem_of_mem_erase hvU)).1
                · exact absurd rfl (mem_erase.mp hvU).1
              · rw [if_pos hiK] at hvzf; simp only [mem_insert, mem_singleton] at hvzf
                rcases hvzf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_singleton_self _
            exact (card_le_card hsub).trans (by simp)
          · have hemp : Uy ∩ usedV N3 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨hvU, hv3⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N2 z Kz fz i hv3) with hv2 | hvzf
              · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).2.1 rfl
                · exact (mem_erase.mp (mem_of_mem_erase hvU)).1 rfl
                · exact (mem_erase.mp hvU).1 rfl
              · rw [if_neg hiK] at hvzf; exact notMem_empty v hvzf
            rw [hemp, card_empty]
        calc ∑ i ∈ Fy, (Uy ∩ usedV N3 i).card ≤ ∑ i ∈ Fy, (if i ∈ Kz then 1 else 0) := sum_le_sum hle1
          _ = (Fy ∩ Kz).card := by rw [← card_filter, filter_mem_eq_inter]
          _ ≤ Kz.card := card_le_card inter_subset_right
          _ ≤ 4 := by omega
      obtain ⟨Ky, fy, hKyF, hKy2, hfyU, _, hN4, hdeg4, hdeg4_le⟩ :=
        hall_star_7_4_2 hT hpair hN3 hFy4 hUy7 hMy
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase hi)), fun hy3 => by
            rcases mem_union.mp (usedV_addStar_sub N2 z Kz fz i hy3) with hy2 | hyzf
            · exact nmuv_ne (mem_erase.mp hi).1 (nmuv_ne (mem_erase.mp (mem_of_mem_erase hi)).1 (not_mem_usedV_empty i y)) hy2
            · split_ifs at hyzf with hiK
              · simp only [mem_insert, mem_singleton] at hyzf
                rcases hyzf with h' | h'; exact hzy.symm h'; exact (mem_erase.mp (hfzU i hiK).1).1 h'.symm
              · exact notMem_empty y hyzf⟩)
          (fun v hv => mem_of_mem_erase (mem_of_mem_erase hv))
          (fun v hv hy3 => by
            rcases mem_union.mp (usedEdges_addStar_sub N2 z Kz fz hy3) with h2 | h3
            · exact hN2_ed v y (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.1 (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1 h2
            · obtain ⟨j, _, heq⟩ := mem_image.mp h3
              have hz_in : z ∈ ({y, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hz_in
              exact hz_in.elim hzy (mem_erase.mp hv).1.symm)
      set N4 := addStar N3 y Ky fy; change Compat7 T c N4 at hN4
      let Ux := (pNbr T x).erase y
      have hUx8 : 8 ≤ Ux.card := by rw [card_erase_of_mem hypx]; have := card_pNbr hT x; omega
      have hz_nUx : z ∉ Ux := fun h => hzx_p (mem_of_mem_erase h)
      let Fx := (freeC c x).erase c1
      have hFx5 : Fx.card = 5 := by rw [card_erase_of_mem hc1x, hFx_card]
      have hMx : ∑ i ∈ Fx, (Ux ∩ usedV N4 i).card ≤ 5 := by
        have hle : ∀ i ∈ Fx, (Ux ∩ usedV N4 i).card ≤ (if i ∈ Kz then 1 else 0) + (if i ∈ Ky then 1 else 0) := fun i _ => by
          have hsub : Ux ∩ usedV N4 i ⊆ (if i ∈ Kz then {fz i} else ∅) ∪ (if i ∈ Ky then {fy i} else ∅) := fun v hv => by
            obtain ⟨hvU, hv4⟩ := mem_inter.mp hv
            rcases mem_union.mp (usedV_addStar_sub N3 y Ky fy i hv4) with hv3 | hvyf
            · rcases mem_union.mp (usedV_addStar_sub N2 z Kz fz i hv3) with hv2 | hvzf
              · have h2 := hN2_sub i hv2; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                · exact absurd rfl (mem_erase.mp hvU).1
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase hvU)).2.1
                · exact absurd hvU hz_nUx
              · split_ifs at hvzf with hiK
                · simp only [mem_insert, mem_singleton] at hvzf
                  rcases hvzf with rfl | rfl; exact absurd hvU hz_nUx; exact mem_union_left _ (by simp [hiK])
                · exact absurd hvzf (notMem_empty _)
            · split_ifs at hvyf with hiK
              · simp only [mem_insert, mem_singleton] at hvyf
                rcases hvyf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_union_right _ (by simp [hiK])
              · exact absurd hvyf (notMem_empty _)
          refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
          · split_ifs <;> simp
          · split_ifs <;> simp
        calc ∑ i ∈ Fx, (Ux ∩ usedV N4 i).card
            ≤ ∑ i ∈ Fx, ((if i ∈ Kz then 1 else 0) + (if i ∈ Ky then 1 else 0)) := sum_le_sum hle
          _ = (Fx ∩ Kz).card + (Fx ∩ Ky).card := by rw [sum_add_distrib, ← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter]
          _ ≤ Kz.card + Ky.card := Nat.add_le_add (card_le_card inter_subset_right) (card_le_card inter_subset_right)
          _ ≤ 5 := by omega
      obtain ⟨Kx, fx, hKxF, hKx3, _, _, hN5, hdeg5, hdeg5_le⟩ :=
        hall_star_8_5_3 hT hpair hN4 hFx5 hUx8 hMx
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase hi), fun hx4 => by
            rcases mem_union.mp (usedV_addStar_sub N3 y Ky fy i hx4) with hx3 | hxyf
            · rcases mem_union.mp (usedV_addStar_sub N2 z Kz fz i hx3) with hx2 | hxzf
              · by_cases hi2 : i = c2
                · subst hi2; simp [N2, N1, N0, usedV_addEdge, usedV_empty, hc21, hyx.symm, hzx.symm] at hx2
                · exact nmuv_ne hi2 (nmuv_ne (mem_erase.mp hi).1 (not_mem_usedV_empty i x)) hx2
              · split_ifs at hxzf with hiK
                · simp only [mem_insert, mem_singleton] at hxzf
                  rcases hxzf with h' | h'; exact hzx.symm h'; exact hx_nUz (h' ▸ (hfzU i hiK).1)
                · exact notMem_empty x hxzf
            · split_ifs at hxyf with hiK
              · simp only [mem_insert, mem_singleton] at hxyf
                rcases hxyf with h' | h'; exact hyx.symm h'; exact (mem_erase.mp (mem_of_mem_erase (hfyU i hiK).1)).1 h'.symm
              · exact notMem_empty x hxyf⟩)
          (fun v hv => mem_of_mem_erase hv)
          (fun v hv hx4 => by
            rcases mem_union.mp (usedEdges_addStar_sub N3 y Ky fy hx4) with h3 | h4
            · rcases mem_union.mp (usedEdges_addStar_sub N2 z Kz fz h3) with h2 | h3'
              · exact hN2_ed v x (mem_erase.mp hv).1 (mem_filter.mp (mem_of_mem_erase hv)).2.1 (fun h => hz_nUx (h ▸ hv)) h2
              · obtain ⟨j, _, heq⟩ := mem_image.mp h3'
                have hz_in : z ∈ ({x, v} : Blk) := heq ▸ (by simp)
                simp only [mem_insert, mem_singleton] at hz_in
                exact hz_in.elim hzx (fun h => hz_nUx (h ▸ hv))
            · obtain ⟨j, _, heq⟩ := mem_image.mp h4
              have hy_in : y ∈ ({x, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hy_in
              exact hy_in.elim hyx (mem_erase.mp hv).1.symm)
      set N5 := addStar N4 x Kx fx; change Compat7 T c N5 at hN5
      have hdy4 : 4 ≤ degN N5 y := by
        have h1 : degN N1 y = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx]
        have h2 : degN N2 y = 2 := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzy.symm hzx hyx) (not_mem_usedEdges_empty _))]; simp [N1, N0, degN_addEdge, degN_empty_zero, hyx, hyx.symm]
        have := hdeg3_le y; have := hdeg4_le y; have := hdeg5_le y; omega
      have hdx4 : 4 ≤ degN N5 x := by
        have h1 : degN N1 x = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx.symm]
        have h2 : 1 ≤ degN N2 x := (le_of_eq h1.symm).trans (degN_addEdge_ge _ _ _ _ _)
        have := hdeg3_le x; have := hdeg4_le x; have := hdeg5_le x; omega
      have hdz2 : 2 ≤ degN N5 z := by
        have h2 : 1 ≤ degN N2 z := by dsimp only [N2]; rw [degN_addEdge _ _ _ _ (not_mem_usedEdges_addEdge (pair_ne_left_eq hzy.symm hzx hyx) (not_mem_usedEdges_empty _))]; simp
        have := hdeg3_le z; have := hdeg4_le z; have := hdeg5_le z; omega
      have h2_used : ({y, x} : Blk) ∈ usedEdges N5 ∧ ({y, z} : Blk) ∈ usedEdges N5 := by
        have hsub : usedEdges N2 ⊆ usedEdges N5 := fun e he =>
          usedEdges_addStar_sup N4 x Kx fx (usedEdges_addStar_sup N3 y Ky fy (usedEdges_addStar_sup N2 z Kz fz he))
        refine ⟨hsub ?_, hsub ?_⟩ <;> simp [N2, N1, N0, usedEdges_addEdge]
      let w0 : Pt := if h : S3.Nonempty then Classical.choose h else x
      have hS3_eq : ∀ v ∈ S3, v = w0 := fun v hv => by
        have hne : S3.Nonempty := ⟨v, hv⟩
        dsimp only [w0]; rw [dif_pos hne]
        exact card_le_one.mp hS3_le1 v hv (Classical.choose hne) (Classical.choose_spec hne)
      refine recovery_of_hard_star hT hc hN5 ?_ ?_ w0 ?_
      · intro v hv1
        by_cases h1 : v = x; exact h1 ▸ hdx4
        by_cases h2 : v = y; exact h2 ▸ hdy4
        by_cases h3 : v = z; subst h3; omega
        have := hge3 v h1 h2 h3; omega
      · intro v hv2
        by_cases h1 : v = x; subst h1; omega
        by_cases h2 : v = y; subst h2; omega
        by_cases h3 : v = z; exact h3 ▸ hdz2
        have := hge3 v h1 h2 h3; omega
      · intro a b hab hbp hnu ha5 hb5 hsum
        have hda3 : d T a ≤ 3 := by have := degE_eq hT hN5 a; omega
        have hdb3 : d T b ≤ 3 := by have := degE_eq hT hN5 b; omega
        have hnot_both_L : ¬ ((a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z)) := fun ⟨ha, hb⟩ => by
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact hab rfl
          · exact hnu (by rw [E19K7Core.pair_comm]; exact h2_used.1)
          · exact hzx_p hbp
          · exact hnu h2_used.1
          · exact hab rfl
          · exact hnu h2_used.2
          · exact hzx_p (pNbr_symm hbp)
          · exact hnu (by rw [E19K7Core.pair_comm]; exact h2_used.2)
          · exact hab rfl
        by_cases haL : a = x ∨ a = y ∨ a = z
        · have hbL : ¬ (b = x ∨ b = y ∨ b = z) := fun hb => hnot_both_L ⟨haL, hb⟩
          push Not at hbL
          have hb3 := hge3 b hbL.1 hbL.2.1 hbL.2.2
          by_cases hb3' : d T b = 3
          · exact Or.inr (hS3_eq b (mem_filter.mpr ⟨mem_erase.mpr ⟨hbL.2.1, mem_erase.mpr ⟨hbL.1, mem_univ b⟩⟩, hb3'⟩))
          · have ha_ge1 := Packing.full hT a; omega
        · push Not at haL
          have ha3 := hge3 a haL.1 haL.2.1 haL.2.2
          by_cases hbL : b = x ∨ b = y ∨ b = z
          · by_cases ha3' : d T a = 3
            · exact Or.inl (hS3_eq a (mem_filter.mpr ⟨mem_erase.mpr ⟨haL.2.1, mem_erase.mpr ⟨haL.1, mem_univ a⟩⟩, ha3'⟩))
            · have hb_ge1 := Packing.full hT b; omega
          · push Not at hbL; have hb3 := hge3 b hbL.1 hbL.2.1 hbL.2.2; omega
    · -- z ∉ pNbr T x ∧ z ∉ pNbr T y => z ∈ tx ∩ ty => d H z = 0 => S3 = ∅!
      have hz_tx : z ∈ tx := by by_contra h; exact hzx_p (mem_pNbr_x hx htx_in.1 htx_in.2 h)
      have hz_ty : z ∈ ty := by by_contra h; exact hzy_p (mem_pNbr_x hy hty_in.1 hty_in.2 h)
      have hdHz0 : d H z = 0 := by have := hT_eq_H z hzV; rw [if_pos hz_tx, if_pos hz_ty] at this; omega
      have hS3_0 : S3.card = 0 := by omega
      -- Absorb {x, y} in c1 (note c tx != c ty since z ∈ tx ∩ ty, so c1 ∈ freeC c z!),
      -- then z gets 2 into pNbr T z (card 7, Fz = (freeC c z).erase c1, card 4, hall_star_7_4_2, M=0!),
      -- x gets 3 (hall_star_8_5_3, M<=2), y gets 3 (hall_star_8_5_3, M<=5)! ZERO hard tight edges!
      obtain ⟨c1, hc1⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c y); omega : 0 < (freeC c x ∩ freeC c y).card)
      have hc1x := (mem_inter.mp hc1).1; have hc1y := (mem_inter.mp hc1).2
      let N1 := addEdge N0 c1 x y
      have hN1 : Compat7 T c N1 := compat7_addEdge hT hN0 hyx.symm hypx (mem_freeC_iff.mp hc1x) (mem_freeC_iff.mp hc1y) (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) (not_mem_usedEdges_empty _)
      have hN1_sub : ∀ i, usedV N1 i ⊆ {x, y} := usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _)
      have hx_nUz : x ∉ pNbr T z := fun h => hzx_p (pNbr_symm h)
      have hy_nUz : y ∉ pNbr T z := fun h => hzy_p (pNbr_symm h)
      have hFz_ge4 : 4 ≤ ((freeC c z).erase c1).card := by
        by_cases h : c1 ∈ freeC c z <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
      obtain ⟨Fz, hFz_sub, hFz4⟩ := exists_subset_card_eq hFz_ge4
      have hUz7 : 7 ≤ (pNbr T z).card := by have := card_pNbr hT z; omega
      have hMz0 : ∑ i ∈ Fz, (pNbr T z ∩ usedV N1 i).card ≤ 4 := by
        rw [sum_eq_zero fun i _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          have h2 := hN1_sub i (mem_inter.mp hv).2; simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl; exact hx_nUz (mem_inter.mp hv).1; exact hy_nUz (mem_inter.mp hv).1)]; omega
      obtain ⟨Kz, fz, hKzF, hKz2, hfzU, _, hN2, hdeg2, hdeg2_le⟩ :=
        hall_star_7_4_2 hT hpair hN1 hFz4 hUz7 hMz0
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (hFz_sub hi)),
            nmuv_ne (mem_erase.mp (hFz_sub hi)).1 (not_mem_usedV_empty i z)⟩)
          (Subset.refl _)
          (fun v hv => not_mem_usedEdges_addEdge_of_left_not_mem (by simp [hzx, hzy]) (not_mem_usedEdges_empty _))
      set N2 := addStar N1 z Kz fz; change Compat7 T c N2 at hN2
      let Ux := (pNbr T x).erase y
      have hUx8 : 8 ≤ Ux.card := by rw [card_erase_of_mem hypx]; have := card_pNbr hT x; omega
      have hz_nUx : z ∉ Ux := fun h => hzx_p (mem_of_mem_erase h)
      let Fx := (freeC c x).erase c1
      have hFx5 : Fx.card = 5 := by rw [card_erase_of_mem hc1x, hFx_card]
      have hMx : ∑ i ∈ Fx, (Ux ∩ usedV N2 i).card ≤ 5 := by
        have hle1 : ∀ i ∈ Fx, (Ux ∩ usedV N2 i).card ≤ if i ∈ Kz then 1 else 0 := fun i _ => by
          split_ifs with hiK
          · have hsub : Ux ∩ usedV N2 i ⊆ {fz i} := fun v hv => by
              obtain ⟨hvU, hv2⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N1 z Kz fz i hv2) with hv1 | hvzf
              · have h2 := hN1_sub i hv1; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase hvU)).2.1
                · exact absurd rfl (mem_erase.mp hvU).1
              · rw [if_pos hiK] at hvzf; simp only [mem_insert, mem_singleton] at hvzf
                rcases hvzf with rfl | rfl; exact absurd hvU hz_nUx; exact mem_singleton_self _
            exact (card_le_card hsub).trans (by simp)
          · have hemp : Ux ∩ usedV N2 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨hvU, hv2⟩ := mem_inter.mp hv
              rcases mem_union.mp (usedV_addStar_sub N1 z Kz fz i hv2) with hv1 | hvzf
              · have h2 := hN1_sub i hv1; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl
                · exact (mem_filter.mp (mem_of_mem_erase hvU)).2.1 rfl
                · exact (mem_erase.mp hvU).1 rfl
              · rw [if_neg hiK] at hvzf; exact notMem_empty v hvzf
            rw [hemp, card_empty]
        calc ∑ i ∈ Fx, (Ux ∩ usedV N2 i).card ≤ ∑ i ∈ Fx, (if i ∈ Kz then 1 else 0) := sum_le_sum hle1
          _ = (Fx ∩ Kz).card := by rw [← card_filter, filter_mem_eq_inter]
          _ ≤ Kz.card := card_le_card inter_subset_right
          _ ≤ 5 := by omega
      obtain ⟨Kx, fx, hKxF, hKx3, hfxU, _, hN3, hdeg3, hdeg3_le⟩ :=
        hall_star_8_5_3 hT hpair hN2 hFx5 hUx8 hMx
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase hi), fun hx2 => by
            rcases mem_union.mp (usedV_addStar_sub N1 z Kz fz i hx2) with hx1 | hxzf
            · exact nmuv_ne (mem_erase.mp hi).1 (not_mem_usedV_empty i x) hx1
            · split_ifs at hxzf with hiK
              · simp only [mem_insert, mem_singleton] at hxzf
                rcases hxzf with h' | h'; exact hzx.symm h'; exact hx_nUz (h' ▸ (hfzU i hiK).1)
              · exact notMem_empty x hxzf⟩)
          (fun v hv => mem_of_mem_erase hv)
          (fun v hv hx2 => by
            rcases mem_union.mp (usedEdges_addStar_sub N1 z Kz fz hx2) with h1 | h2
            · exact not_mem_usedEdges_addEdge (pair_ne_left_eq (mem_filter.mp (mem_of_mem_erase hv)).2.1.symm (mem_erase.mp hv).1 hyx.symm) (not_mem_usedEdges_empty _) h1
            · obtain ⟨j, _, heq⟩ := mem_image.mp h2
              have hz_in : z ∈ ({x, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hz_in
              exact hz_in.elim hzx (fun h => hz_nUx (h ▸ hv)))
      set N3 := addStar N2 x Kx fx; change Compat7 T c N3 at hN3
      let Uy := (pNbr T y).erase x
      have hUy8 : 8 ≤ Uy.card := by rw [card_erase_of_mem hxpy]; have := card_pNbr hT y; omega
      have hz_nUy : z ∉ Uy := fun h => hzy_p (mem_of_mem_erase h)
      let Fy := (freeC c y).erase c1
      have hFy5 : Fy.card = 5 := by rw [card_erase_of_mem hc1y, hFy_card]
      have hMy : ∑ i ∈ Fy, (Uy ∩ usedV N3 i).card ≤ 5 := by
        have hle : ∀ i ∈ Fy, (Uy ∩ usedV N3 i).card ≤ (if i ∈ Kz then 1 else 0) + (if i ∈ Kx then 1 else 0) := fun i _ => by
          have hsub : Uy ∩ usedV N3 i ⊆ (if i ∈ Kz then {fz i} else ∅) ∪ (if i ∈ Kx then {fx i} else ∅) := fun v hv => by
            obtain ⟨hvU, hv3⟩ := mem_inter.mp hv
            rcases mem_union.mp (usedV_addStar_sub N2 x Kx fx i hv3) with hv2 | hvxf
            · rcases mem_union.mp (usedV_addStar_sub N1 z Kz fz i hv2) with hv1 | hvzf
              · have h2 := hN1_sub i hv1; simp only [mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl
                · exact absurd rfl (mem_erase.mp hvU).1
                · exact absurd rfl (mem_filter.mp (mem_of_mem_erase hvU)).2.1
              · split_ifs at hvzf with hiK
                · simp only [mem_insert, mem_singleton] at hvzf
                  rcases hvzf with rfl | rfl; exact absurd hvU hz_nUy; exact mem_union_left _ (by simp [hiK])
                · exact absurd hvzf (notMem_empty _)
            · split_ifs at hvxf with hiK
              · simp only [mem_insert, mem_singleton] at hvxf
                rcases hvxf with rfl | rfl; exact absurd rfl (mem_erase.mp hvU).1; exact mem_union_right _ (by simp [hiK])
              · exact absurd hvxf (notMem_empty _)
          refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
          · split_ifs <;> simp
          · split_ifs <;> simp
        calc ∑ i ∈ Fy, (Uy ∩ usedV N3 i).card
            ≤ ∑ i ∈ Fy, ((if i ∈ Kz then 1 else 0) + (if i ∈ Kx then 1 else 0)) := sum_le_sum hle
          _ = (Fy ∩ Kz).card + (Fy ∩ Kx).card := by rw [sum_add_distrib, ← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter]
          _ ≤ Kz.card + Kx.card := Nat.add_le_add (card_le_card inter_subset_right) (card_le_card inter_subset_right)
          _ ≤ 5 := by omega
      obtain ⟨Ky, fy, hKyF, hKy3, _, _, hN4, hdeg4, hdeg4_le⟩ :=
        hall_star_8_5_3 hT hpair hN3 hFy5 hUy8 hMy
          (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase hi), fun hy3 => by
            rcases mem_union.mp (usedV_addStar_sub N2 x Kx fx i hy3) with hy2 | hyxf
            · rcases mem_union.mp (usedV_addStar_sub N1 z Kz fz i hy2) with hy1 | hyzf
              · exact nmuv_ne (mem_erase.mp hi).1 (not_mem_usedV_empty i y) hy1
              · split_ifs at hyzf with hiK
                · simp only [mem_insert, mem_singleton] at hyzf
                  rcases hyzf with h' | h'; exact hzy.symm h'; exact hy_nUz (h' ▸ (hfzU i hiK).1)
                · exact notMem_empty y hyzf
            · split_ifs at hyxf with hiK
              · simp only [mem_insert, mem_singleton] at hyxf
                rcases hyxf with h' | h'; exact hyx h'; exact (mem_erase.mp (hfxU i hiK).1).1 h'.symm
              · exact notMem_empty y hyxf⟩)
          (fun v hv => mem_of_mem_erase hv)
          (fun v hv hy3 => by
            rcases mem_union.mp (usedEdges_addStar_sub N2 x Kx fx hy3) with h2 | h3
            · rcases mem_union.mp (usedEdges_addStar_sub N1 z Kz fz h2) with h1 | h2'
              · exact not_mem_usedEdges_addEdge (pne3 (mem_filter.mp (mem_of_mem_erase hv)).2.1.symm hyx (mem_erase.mp hv).1) (not_mem_usedEdges_empty _) h1
              · obtain ⟨j, _, heq⟩ := mem_image.mp h2'
                have hz_in : z ∈ ({y, v} : Blk) := heq ▸ (by simp)
                simp only [mem_insert, mem_singleton] at hz_in
                exact hz_in.elim hzy (fun h => hz_nUy (h ▸ hv))
            · obtain ⟨j, _, heq⟩ := mem_image.mp h3
              have hx_in : x ∈ ({y, v} : Blk) := heq ▸ (by simp)
              simp only [mem_insert, mem_singleton] at hx_in
              exact hx_in.elim hyx.symm (mem_erase.mp hv).1.symm)
      set N4 := addStar N3 y Ky fy; change Compat7 T c N4 at hN4
      have hdx4 : 4 ≤ degN N4 x := by
        have h1 : degN N1 x = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx.symm]
        have := hdeg2_le x; have := hdeg3_le x; have := hdeg4_le x; omega
      have hdy4 : 4 ≤ degN N4 y := by
        have h1 : degN N1 y = 1 := by simp [N1, N0, degN_addEdge, degN_empty_zero, hyx]
        have := hdeg2_le y; have := hdeg3_le y; have := hdeg4_le y; omega
      have hdz2 : 2 ≤ degN N4 z := by
        have := hdeg2_le z; have := hdeg3_le z; have := hdeg4_le z; omega
      have hxy_used : ({x, y} : Blk) ∈ usedEdges N4 :=
        usedEdges_addStar_sup N3 y Ky fy (usedEdges_addStar_sup N2 x Kx fx (usedEdges_addStar_sup N1 z Kz fz (by simp [N1, usedEdges_addEdge])))
      have hge4_rest : ∀ v, v ≠ x → v ≠ y → v ≠ z → 4 ≤ d T v := fun v h1 h2 h3 => by
        have h3v := hge3 v h1 h2 h3
        by_contra hlt
        have hvS : v ∈ S3 := mem_filter.mpr ⟨mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ v⟩⟩, by omega⟩
        rw [card_eq_zero.mp hS3_0] at hvS; exact notMem_empty v hvS
      refine recovery_of_hard_star hT hc hN4 ?_ ?_ x ?_
      · intro v hv1
        by_cases h1 : v = x; exact h1 ▸ hdx4
        by_cases h2 : v = y; exact h2 ▸ hdy4
        by_cases h3 : v = z; subst h3; omega
        have := hge4_rest v h1 h2 h3; omega
      · intro v hv2
        by_cases h1 : v = x; subst h1; omega
        by_cases h2 : v = y; subst h2; omega
        by_cases h3 : v = z; exact h3 ▸ hdz2
        have := hge4_rest v h1 h2 h3; omega
      · intro a b hab hbp hnu ha5 hb5 hsum
        have hda3 : d T a ≤ 3 := by have := degE_eq hT hN4 a; omega
        have hdb3 : d T b ≤ 3 := by have := degE_eq hT hN4 b; omega
        have hnot_both_L : ¬ ((a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z)) := fun ⟨ha, hb⟩ => by
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact hab rfl
          · exact hnu hxy_used
          · exact hzx_p hbp
          · exact hnu (by rw [E19K7Core.pair_comm]; exact hxy_used)
          · exact hab rfl
          · exact hzy_p hbp
          · exact hzx_p (pNbr_symm hbp)
          · exact hzy_p (pNbr_symm hbp)
          · exact hab rfl
        by_cases haL : a = x ∨ a = y ∨ a = z
        · have hbL : ¬ (b = x ∨ b = y ∨ b = z) := fun hb => hnot_both_L ⟨haL, hb⟩
          push Not at hbL; have := hge4_rest b hbL.1 hbL.2.1 hbL.2.2; have := Packing.full hT a; omega
        · push Not at haL; have := hge4_rest a haL.1 haL.2.1 haL.2.2; have := Packing.full hT b; omega

set_option maxHeartbeats 800000 in
lemma solve_p7_L2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {x y : Pt} (hyx : y ≠ x) (hx : d T x = 1) (hy : d T y = 1)
    (hypx : y ∈ pNbr T x) (tx ty : Blk)
    (htx_eq : T.filter (fun t => x ∈ t) = {tx})
    (hty_eq : T.filter (fun t => y ∈ t) = {ty})
    (htx_in : tx ∈ T ∧ x ∈ tx) (hty_in : ty ∈ T ∧ y ∈ ty)
    (hdef4 : ∑ z ∈ (univ.erase x).erase y, (4 - d (T.filter fun t => x ∉ t ∧ y ∉ t) z) = 4)
    (hT_eq_H : ∀ w ∈ (univ.erase x).erase y, d T w = d (T.filter fun t => x ∉ t ∧ y ∉ t) w + (if w ∈ tx then 1 else 0) + (if w ∈ ty then 1 else 0))
    (hH_leT : ∀ w, d (T.filter fun t => x ∉ t ∧ y ∉ t) w ≤ d T w)
    (hL2 : (((univ.erase x).erase y).filter fun z => d T z ≤ 2).card = 2) :
    SaturatedRecovery T := by
  have hxpy : x ∈ pNbr T y := pNbr_symm hypx
  set H := T.filter fun t => x ∉ t ∧ y ∉ t
  let V10 : Blk := (univ.erase x).erase y
  set L10 := V10.filter fun z => d T z ≤ 2
  have hFx_card : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFy_card : (freeC c y).card = 6 := by have := card_freeC hc y; omega
  have hN0 : Compat7 T c (fun _ : Col7 => (∅ : Spc)) :=
    ⟨fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
     fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _⟩
  let N0 : Col7 → Spc := fun _ => ∅
  obtain ⟨z1, z2, hz12, hL10_eq⟩ := card_eq_two.mp hL2
  have hz1_in := mem_filter.mp (show z1 ∈ L10 by rw [hL10_eq]; simp)
  have hz2_in := mem_filter.mp (show z2 ∈ L10 by rw [hL10_eq]; simp)
  have hz1V := hz1_in.1; have hz2V := hz2_in.1
  have hz1y : z1 ≠ y := (mem_erase.mp hz1V).1; have hz1x : z1 ≠ x := (mem_erase.mp (mem_erase.mp hz1V).2).1
  have hz2y : z2 ≠ y := (mem_erase.mp hz2V).1; have hz2x : z2 ≠ x := (mem_erase.mp (mem_erase.mp hz2V).2).1
  have hsum12 : (4 - d H z1) + (4 - d H z2) ≤ 4 := by
    have hsub : ({z1, z2} : Blk) ⊆ V10 := insert_subset_iff.mpr ⟨hz1V, singleton_subset_iff.mpr hz2V⟩
    have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => Nat.zero_le (4 - d H v))
    rw [sum_pair hz12] at h1; change ∑ z ∈ V10, (4 - d H z) = 4 at hdef4; omega
  have hdHz1 : d H z1 = 2 := by have := hH_leT z1; have := hH_leT z2; have := hz1_in.2; have := hz2_in.2; omega
  have hdHz2 : d H z2 = 2 := by have := hH_leT z1; have := hH_leT z2; have := hz1_in.2; have := hz2_in.2; omega
  have hz1d2 : d T z1 = 2 := by have := hH_leT z1; have := hz1_in.2; omega
  have hz2d2 : d T z2 = 2 := by have := hH_leT z2; have := hz2_in.2; omega
  have hz1_ntx : z1 ∉ tx := fun h => by have := hT_eq_H z1 hz1V; rw [if_pos h] at this; omega
  have hz1_nty : z1 ∉ ty := fun h => by have := hT_eq_H z1 hz1V; rw [if_pos h] at this; omega
  have hz2_ntx : z2 ∉ tx := fun h => by have := hT_eq_H z2 hz2V; rw [if_pos h] at this; omega
  have hz2_nty : z2 ∉ ty := fun h => by have := hT_eq_H z2 hz2V; rw [if_pos h] at this; omega
  have hz1px : z1 ∈ pNbr T x := mem_pNbr_x hx htx_in.1 htx_in.2 hz1_ntx
  have hz1py : z1 ∈ pNbr T y := mem_pNbr_x hy hty_in.1 hty_in.2 hz1_nty
  have hz2px : z2 ∈ pNbr T x := mem_pNbr_x hx htx_in.1 htx_in.2 hz2_ntx
  have hz2py : z2 ∈ pNbr T y := mem_pNbr_x hy hty_in.1 hty_in.2 hz2_nty
  have hge4_rest : ∀ v, v ≠ x → v ≠ y → v ≠ z1 → v ≠ z2 → 4 ≤ d T v := fun v hvx hvy hv1 hv2 => by
    have hvV : v ∈ V10 := mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, mem_univ v⟩⟩
    have hsub : ({v, z1, z2} : Blk) ⊆ V10 := insert_subset_iff.mpr ⟨hvV, insert_subset_iff.mpr ⟨hz1V, singleton_subset_iff.mpr hz2V⟩⟩
    have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => Nat.zero_le (4 - d H w))
    rw [sum_insert (by simp [hv1, hv2]), sum_pair hz12] at h1
    have := hH_leT v; change ∑ z ∈ V10, (4 - d H z) = 4 at hdef4; omega
  -- Color the 5 edges {x,z1}, {x,z2}, {y,z1}, {y,z2}, {x,y}!
  have hFz1 : (freeC c z1).card = 5 := by have := card_freeC hc z1; omega
  have hFz2 : (freeC c z2).card = 5 := by have := card_freeC hc z2; omega
  obtain ⟨c1, hc1⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z1); omega : 0 < (freeC c x ∩ freeC c z1).card)
  obtain ⟨c2, hc2⟩ := card_pos.mp (by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z2); by_cases h : c1 ∈ freeC c x ∩ freeC c z2 <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega : 0 < ((freeC c x ∩ freeC c z2).erase c1).card)
  obtain ⟨c3, hc3⟩ := card_pos.mp (by
    have h4 := inter_card_ge_of_univ7 (A := freeC c y) (B := freeC c z1)
    have h1 := card_sdiff_add_card_inter (freeC c y ∩ freeC c z1) {c1, c2}
    have h2 : ((freeC c y ∩ freeC c z1) ∩ {c1, c2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((freeC c y ∩ freeC c z1) \ {c1, c2}).card)
  obtain ⟨c4, hc4⟩ := card_pos.mp (by
    have h4 := inter_card_ge_of_univ7 (A := freeC c y) (B := freeC c z2)
    have h1 := card_sdiff_add_card_inter (freeC c y ∩ freeC c z2) {c1, c2, c3}
    have h2 : ((freeC c y ∩ freeC c z2) ∩ {c1, c2, c3}).card ≤ 3 := (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (by have := card_le_two (a := c2) (b := c3); omega))
    omega : 0 < ((freeC c y ∩ freeC c z2) \ {c1, c2, c3}).card)
  obtain ⟨c5, hc5⟩ := card_pos.mp (by
    have h5 := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c y)
    have h1 := card_sdiff_add_card_inter (freeC c x ∩ freeC c y) {c1, c2, c3, c4}
    have h2 : ((freeC c x ∩ freeC c y) ∩ {c1, c2, c3, c4}).card ≤ 4 :=
      (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (by have := card_le_two (a := c3) (b := c4); omega)) 1))
    omega : 0 < ((freeC c x ∩ freeC c y) \ {c1, c2, c3, c4}).card)
  have hc1x := (mem_inter.mp hc1).1; have hc1z1 := (mem_inter.mp hc1).2
  have hc21 : c2 ≠ c1 := (mem_erase.mp hc2).1
  have hc2x := (mem_inter.mp (mem_erase.mp hc2).2).1; have hc2z2 := (mem_inter.mp (mem_erase.mp hc2).2).2
  have hc3y := (mem_inter.mp (mem_sdiff.mp hc3).1).1; have hc3z1 := (mem_inter.mp (mem_sdiff.mp hc3).1).2
  have hc31 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
  have hc32 : c3 ≠ c2 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
  have hc4y := (mem_inter.mp (mem_sdiff.mp hc4).1).1; have hc4z2 := (mem_inter.mp (mem_sdiff.mp hc4).1).2
  have hc41 : c4 ≠ c1 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
  have hc42 : c4 ≠ c2 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
  have hc43 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
  have hc5x := (mem_inter.mp (mem_sdiff.mp hc5).1).1; have hc5y := (mem_inter.mp (mem_sdiff.mp hc5).1).2
  have hc51 : c5 ≠ c1 := fun h => (mem_sdiff.mp hc5).2 (by simp [h])
  have hc52 : c5 ≠ c2 := fun h => (mem_sdiff.mp hc5).2 (by simp [h])
  have hc53 : c5 ≠ c3 := fun h => (mem_sdiff.mp hc5).2 (by simp [h])
  have hc54 : c5 ≠ c4 := fun h => (mem_sdiff.mp hc5).2 (by simp [h])
  let N1 := addEdge N0 c1 x z1
  have hN1 : Compat7 T c N1 := compat7_addEdge hT hN0 hz1x.symm hz1px (mem_freeC_iff.mp hc1x) (mem_freeC_iff.mp hc1z1) (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) (not_mem_usedEdges_empty _)
  let N2 := addEdge N1 c2 x z2
  have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hz2x.symm hz2px (mem_freeC_iff.mp hc2x) (mem_freeC_iff.mp hc2z2)
    (nmuv_ne hc21 (not_mem_usedV_empty _ _)) (nmuv_ne hc21 (not_mem_usedV_empty _ _))
    (not_mem_usedEdges_addEdge (pair_ne_left_eq hz2x.symm hz12.symm hz1x.symm) (not_mem_usedEdges_empty _))
  let N3 := addEdge N2 c3 y z1
  have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hz1y.symm hz1py (mem_freeC_iff.mp hc3y) (mem_freeC_iff.mp hc3z1)
    (nmuv_ne hc32 (nmuv_ne hc31 (not_mem_usedV_empty _ _)))
    (nmuv_ne hc32 (nmuv_ne hc31 (not_mem_usedV_empty _ _)))
    (not_mem_usedEdges_addEdge (pne3 hz1y.symm hyx hz1x)
      (not_mem_usedEdges_addEdge (pair_ne_right_eq hz1y.symm hyx hz1x) (not_mem_usedEdges_empty _)))
  let N4 := addEdge N3 c4 y z2
  have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hz2y.symm hz2py (mem_freeC_iff.mp hc4y) (mem_freeC_iff.mp hc4z2)
    (nmuv_ne hc43 (nmuv_ne hc42 (nmuv_ne hc41 (not_mem_usedV_empty _ _))))
    (nmuv_ne hc43 (nmuv_ne hc42 (nmuv_ne hc41 (not_mem_usedV_empty _ _))))
    (not_mem_usedEdges_addEdge (pair_ne_left_eq hz2y.symm hz12.symm hz1y.symm)
      (not_mem_usedEdges_addEdge (pair_ne_right_eq hz2y.symm hyx hz2x)
        (not_mem_usedEdges_addEdge (pne3 hz2y.symm hyx hz2x) (not_mem_usedEdges_empty _))))
  let N5 := addEdge N4 c5 x y
  have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hyx.symm hypx (mem_freeC_iff.mp hc5x) (mem_freeC_iff.mp hc5y)
    (nmuv_ne hc54 (nmuv_ne hc53 (nmuv_ne hc52 (nmuv_ne hc51 (not_mem_usedV_empty _ _)))))
    (nmuv_ne hc54 (nmuv_ne hc53 (nmuv_ne hc52 (nmuv_ne hc51 (not_mem_usedV_empty _ _)))))
    (not_mem_usedEdges_addEdge (pair_ne_of_not_eq hyx.symm (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hyx.symm h; exact hz2x.symm h))
      (not_mem_usedEdges_addEdge (pair_ne_of_not_eq hyx.symm (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hyx.symm h; exact hz1x.symm h))
        (not_mem_usedEdges_addEdge (pair_ne_left_eq hyx.symm hz2y.symm hz2x.symm)
          (not_mem_usedEdges_addEdge (pair_ne_left_eq hyx.symm hz1y.symm hz1x.symm) (not_mem_usedEdges_empty _)))))
  have hN5_sub : ∀ i, usedV N5 i ⊆ {x, y, z1, z2} :=
    usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp)
      (usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _)))))
  have hN5_ed : ∀ a b, a ≠ x → a ≠ y → a ≠ z1 → a ≠ z2 → ({b, a} : Blk) ∉ usedEdges N5 := fun a b h1 h2 h3 h4 =>
    not_mem_usedEdges_addEdge_of_not_mem (by simp [h1, h2])
      (not_mem_usedEdges_addEdge_of_not_mem (by simp [h2, h4])
        (not_mem_usedEdges_addEdge_of_not_mem (by simp [h2, h3])
          (not_mem_usedEdges_addEdge_of_not_mem (by simp [h1, h4])
            (not_mem_usedEdges_addEdge_of_not_mem (by simp [h1, h3]) (not_mem_usedEdges_empty _)))))
  -- x gets 1 edge into Ux = (((pNbr T x).erase y).erase z1).erase z2 (card 6), Fx = (((freeC c x).erase c1).erase c2).erase c5 (card 3), M = 0!
  let Ux := (((pNbr T x).erase y).erase z1).erase z2
  have hUx6 : 6 ≤ Ux.card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hz12.symm, mem_erase.mpr ⟨hz2y, hz2px⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hz1y, hz1px⟩), card_erase_of_mem hypx]
    have := card_pNbr hT x; omega
  let Fx := (((freeC c x).erase c1).erase c2).erase c5
  have hFx3 : Fx.card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hc52, mem_erase.mpr ⟨hc51, hc5x⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hc21, hc2x⟩), card_erase_of_mem hc1x, hFx_card]
  have hMx0 : ∑ i ∈ Fx, (Ux ∩ usedV N5 i).card ≤ 2 := by
    rw [sum_eq_zero fun i _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
      have h2 := hN5_sub i (mem_inter.mp hv).2; simp only [mem_insert, mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl | rfl
      · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_inter.mp hv).1)))).2.1 rfl
      · exact (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (mem_inter.mp hv).1))).1 rfl
      · exact (mem_erase.mp (mem_of_mem_erase (mem_inter.mp hv).1)).1 rfl
      · exact (mem_erase.mp (mem_inter.mp hv).1).1 rfl)]; omega
  obtain ⟨Kx, fx, hKxF, hKx1, hfxU, _, hN6, hdeg6, hdeg6_le⟩ :=
    hall_star_6_3_1 hT hc hpair hN5 hFx3 hUx6 hMx0
      (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hi))), fun hx5 => by
        have hi5 : i ≠ c5 := (mem_erase.mp hi).1
        have hi2 : i ≠ c2 := (mem_erase.mp (mem_of_mem_erase hi)).1
        have hi1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hi))).1
        by_cases hi4 : i = c4
        · subst hi4; simp [N5, N4, N3, N2, N1, N0, usedV_addEdge, usedV_empty, hi5, hc43, hi2, hi1, hyx.symm, hz2x.symm] at hx5
        · by_cases hi3 : i = c3
          · subst hi3; simp [N5, N4, N3, N2, N1, N0, usedV_addEdge, usedV_empty, hi5, hi4, hi2, hi1, hyx.symm, hz1x.symm] at hx5
          · exact nmuv_ne hi5 (nmuv_ne hi4 (nmuv_ne hi3 (nmuv_ne hi2 (nmuv_ne hi1 (not_mem_usedV_empty i x))))) hx5⟩)
      (fun v hv => mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv)))
      (fun v hv => hN5_ed v x (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv)))).2.1
        (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hv))).1 (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1)
  set N6 := addStar N5 x Kx fx; change Compat7 T c N6 at hN6
  -- y gets 1 edge into Uy = (((pNbr T y).erase x).erase z1).erase z2 (card 6), Fy = (((freeC c y).erase c3).erase c4).erase c5 (card 3), M <= 1 <= 2!
  let Uy := (((pNbr T y).erase x).erase z1).erase z2
  have hUy6 : 6 ≤ Uy.card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hz12.symm, mem_erase.mpr ⟨hz2x, hz2py⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hz1x, hz1py⟩), card_erase_of_mem hxpy]
    have := card_pNbr hT y; omega
  let Fy := (((freeC c y).erase c3).erase c4).erase c5
  have hFy3 : Fy.card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hc54, mem_erase.mpr ⟨hc53, hc5y⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hc43, hc4y⟩), card_erase_of_mem hc3y, hFy_card]
  have hMy : ∑ i ∈ Fy, (Uy ∩ usedV N6 i).card ≤ 2 := by
    have hle1 : ∀ i ∈ Fy, (Uy ∩ usedV N6 i).card ≤ if i ∈ Kx then 1 else 0 := fun i _ => by
      split_ifs with hiK
      · have hsub : Uy ∩ usedV N6 i ⊆ {fx i} := fun v hv => by
          obtain ⟨hvU, hv6⟩ := mem_inter.mp hv
          rcases mem_union.mp (usedV_addStar_sub N5 x Kx fx i hv6) with hv5 | hvxf
          · have h2 := hN5_sub i hv5; simp only [mem_insert, mem_singleton] at h2
            rcases h2 with rfl | rfl | rfl | rfl
            · exact absurd rfl (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).1
            · exact absurd rfl (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hvU)))).2.1
            · exact absurd rfl (mem_erase.mp (mem_of_mem_erase hvU)).1
            · exact absurd rfl (mem_erase.mp hvU).1
          · rw [if_pos hiK] at hvxf; simp only [mem_insert, mem_singleton] at hvxf
            rcases hvxf with rfl | rfl
            · exact absurd rfl (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).1
            · exact mem_singleton_self _
        exact (card_le_card hsub).trans (by simp)
      · have hemp : Uy ∩ usedV N6 i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          obtain ⟨hvU, hv6⟩ := mem_inter.mp hv
          rcases mem_union.mp (usedV_addStar_sub N5 x Kx fx i hv6) with hv5 | hvxf
          · have h2 := hN5_sub i hv5; simp only [mem_insert, mem_singleton] at h2
            rcases h2 with rfl | rfl | rfl | rfl
            · exact (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hvU))).1 rfl
            · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hvU)))).2.1 rfl
            · exact (mem_erase.mp (mem_of_mem_erase hvU)).1 rfl
            · exact (mem_erase.mp hvU).1 rfl
          · rw [if_neg hiK] at hvxf; exact notMem_empty v hvxf
        rw [hemp, card_empty]
    calc ∑ i ∈ Fy, (Uy ∩ usedV N6 i).card ≤ ∑ i ∈ Fy, (if i ∈ Kx then 1 else 0) := sum_le_sum hle1
      _ = (Fy ∩ Kx).card := by rw [← card_filter, filter_mem_eq_inter]
      _ ≤ Kx.card := card_le_card inter_subset_right
      _ ≤ 2 := by omega
  obtain ⟨Ky, fy, hKyF, hKy1, _, _, hN7, hdeg7, hdeg7_le⟩ :=
    hall_star_6_3_1 hT hc hpair hN6 hFy3 hUy6 hMy
      (fun i hi => ⟨mem_freeC_iff.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hi))), fun hy6 => by
        have hi5 : i ≠ c5 := (mem_erase.mp hi).1
        have hi4 : i ≠ c4 := (mem_erase.mp (mem_of_mem_erase hi)).1
        have hi3 : i ≠ c3 := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hi))).1
        rcases mem_union.mp (usedV_addStar_sub N5 x Kx fx i hy6) with hy5 | hyxf
        · by_cases hi2 : i = c2
          · subst hi2; simp [N5, N4, N3, N2, N1, N0, usedV_addEdge, usedV_empty, hi5, hi4, hi3, hc21, hyx, hz2y.symm] at hy5
          · by_cases hi1 : i = c1
            · subst hi1; simp [N5, N4, N3, N2, N1, N0, usedV_addEdge, usedV_empty, hi5, hi4, hi3, hi2, hyx, hz1y.symm] at hy5
            · exact nmuv_ne hi5 (nmuv_ne hi4 (nmuv_ne hi3 (nmuv_ne hi2 (nmuv_ne hi1 (not_mem_usedV_empty i y))))) hy5
        · split_ifs at hyxf with hiK
          · simp only [mem_insert, mem_singleton] at hyxf
            rcases hyxf with h' | h'; exact hyx h'; exact (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (hfxU i hiK).1))).1 h'.symm
          · exact notMem_empty y hyxf⟩)
      (fun v hv => mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv)))
      (fun v hv hy6 => by
        rcases mem_union.mp (usedEdges_addStar_sub N5 x Kx fx hy6) with h5 | h6
        · exact hN5_ed v y (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hv))).1
            (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv)))).2.1
            (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1 h5
        · obtain ⟨j, _, heq⟩ := mem_image.mp h6
          have hx_in : x ∈ ({y, v} : Blk) := heq ▸ (by simp)
          simp only [mem_insert, mem_singleton] at hx_in
          exact hx_in.elim hyx.symm (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hv))).1.symm)
  set N7 := addStar N6 y Ky fy; change Compat7 T c N7 at hN7
  -- Check degrees: x >= 4, y >= 4, z1 >= 2, z2 >= 2; all 5 edges {x,z1},{x,z2},{y,z1},{y,z2},{x,y} ∈ usedEdges N7; all other d T >= 4!
  have h5_used : ({x, z1} : Blk) ∈ usedEdges N7 ∧ ({x, z2} : Blk) ∈ usedEdges N7 ∧
      ({y, z1} : Blk) ∈ usedEdges N7 ∧ ({y, z2} : Blk) ∈ usedEdges N7 ∧ ({x, y} : Blk) ∈ usedEdges N7 := by
    have hsub : usedEdges N5 ⊆ usedEdges N7 := fun e he =>
      usedEdges_addStar_sup N6 y Ky fy (usedEdges_addStar_sup N5 x Kx fx he)
    refine ⟨hsub ?_, hsub ?_, hsub ?_, hsub ?_, hsub ?_⟩ <;> simp [N5, N4, N3, N2, N1, N0, usedEdges_addEdge]
  have hdx4 : 4 ≤ degN N7 x := by
    have hsub : ({({x, z1} : Blk), {x, z2}, {x, y}} : Spc) ⊆ (usedEdges N5).filter fun e => x ∈ e := fun e he => by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [N5, N4, N3, N2, N1, N0, usedEdges_addEdge]
    have h3 : 3 ≤ degN N5 x := by
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [pair_ne_left_eq hz1x.symm hz12 hz2x.symm, pair_ne_left_eq hz1x.symm hz1y hyx.symm]),
        card_pair (pair_ne_left_eq hz2x.symm hz2y hyx.symm)] at hc; exact hc
    have := hdeg6_le x; have := hdeg7_le x; omega
  have hdy4 : 4 ≤ degN N7 y := by
    have hsub : ({({y, z1} : Blk), {y, z2}, {x, y}} : Spc) ⊆ (usedEdges N5).filter fun e => y ∈ e := fun e he => by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [N5, N4, N3, N2, N1, N0, usedEdges_addEdge]
    have h3 : 3 ≤ degN N5 y := by
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (fun hm => by
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact pair_ne_left_eq hz1y.symm hz12 hz2y.symm h
          · exact pair_ne_of_not_eq hz1y.symm (by rintro (⟨h', _⟩ | ⟨_, h'⟩); exact hyx h'; exact hz1x h') h),
        card_pair (pair_ne_of_not_eq hz2y.symm (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hyx h; exact hz2x h))] at hc; exact hc
    have := hdeg6_le y; have := hdeg7_le y; omega
  have hdz1 : 2 ≤ degN N7 z1 := by
    have hsub : ({({x, z1} : Blk), {y, z1}} : Spc) ⊆ (usedEdges N7).filter fun e => z1 ∈ e := fun e he => by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_filter.mpr ⟨h5_used.1, by simp⟩
      · exact mem_filter.mpr ⟨h5_used.2.2.1, by simp⟩
    have hc := card_le_card hsub
    rw [card_pair (pair_ne_right_eq hz1x.symm hyx.symm hz1y)] at hc; exact hc
  have hdz2 : 2 ≤ degN N7 z2 := by
    have hsub : ({({x, z2} : Blk), {y, z2}} : Spc) ⊆ (usedEdges N7).filter fun e => z2 ∈ e := fun e he => by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_filter.mpr ⟨h5_used.2.1, by simp⟩
      · exact mem_filter.mpr ⟨h5_used.2.2.2.1, by simp⟩
    have hc := card_le_card hsub
    rw [card_pair (pair_ne_right_eq hz2x.symm hyx.symm hz2y)] at hc; exact hc
  refine recovery_of_hard_sub_single hT hc hN7 ?_ ?_ z1 z2 ?_
  · intro v hv1
    by_cases h1 : v = x; exact h1 ▸ hdx4
    by_cases h2 : v = y; exact h2 ▸ hdy4
    by_cases h3 : v = z1; subst h3; omega
    by_cases h4 : v = z2; subst h4; omega
    have := hge4_rest v h1 h2 h3 h4; omega
  · intro v hv2
    by_cases h1 : v = x; subst h1; omega
    by_cases h2 : v = y; subst h2; omega
    by_cases h3 : v = z1; exact h3 ▸ hdz1
    by_cases h4 : v = z2; exact h4 ▸ hdz2
    have := hge4_rest v h1 h2 h3 h4; omega
  · intro a b hab _ hnu ha5 hb5 hsum
    have hda3 : d T a ≤ 3 := by have := degE_eq hT hN7 a; omega
    have hdb3 : d T b ≤ 3 := by have := degE_eq hT hN7 b; omega
    have haL : a = x ∨ a = y ∨ a = z1 ∨ a = z2 := by
      by_contra h; push Not at h
      have := hge4_rest a h.1 h.2.1 h.2.2.1 h.2.2.2; have := Packing.full hT b; omega
    have hbL : b = x ∨ b = y ∨ b = z1 ∨ b = z2 := by
      by_contra h; push Not at h
      have := hge4_rest b h.1 h.2.1 h.2.2.1 h.2.2.2; have := Packing.full hT a; omega
    rcases haL with rfl | rfl | rfl | rfl <;> rcases hbL with rfl | rfl | rfl | rfl
    · exact absurd rfl hab
    · exact absurd h5_used.2.2.2.2 hnu
    · exact absurd h5_used.1 hnu
    · exact absurd h5_used.2.1 hnu
    · exact absurd (by rw [E19K7Core.pair_comm]; exact h5_used.2.2.2.2) hnu
    · exact absurd rfl hab
    · exact absurd h5_used.2.2.1 hnu
    · exact absurd h5_used.2.2.2.1 hnu
    · exact absurd (by rw [E19K7Core.pair_comm]; exact h5_used.1) hnu
    · exact absurd (by rw [E19K7Core.pair_comm]; exact h5_used.2.2.1) hnu
    · exact absurd rfl hab
    · rfl
    · exact absurd (by rw [E19K7Core.pair_comm]; exact h5_used.2.1) hnu
    · exact absurd (by rw [E19K7Core.pair_comm]; exact h5_used.2.2.2.1) hnu
    · exact E19K7Core.pair_comm _ _
    · exact absurd rfl hab


set_option maxHeartbeats 1200000 in
theorem solve_two_deg1_14 {T : Spc} (hT : Packing T) {x y : Pt} (hyx : y ≠ x)
    (hx : d T x = 1) (hy : d T y = 1) (h14 : T.card = 14)
    (hH_le12 : (T.filter fun t => x ∉ t ∧ y ∉ t).card ≤ 12) :
    SaturatedRecovery T := by
  rcases E19M14ColorLocal.E19M14Color.seven_coloring_or_ag23 (by omega : T.card ≤ 14) (Packing.size hT) (Packing.linear hT) with
    ⟨H0, hH0T, hH012, hW9⟩ | ⟨c, hc, hpair0⟩
  · exact solve_ag23 hT (by omega) hH0T hH012 hW9
  have hpair : ∀ i : Col7, (colClass c i).card ≤ 2 := fun i => (card_colClass c i).le.trans (hpair0 i)
  set H := T.filter fun t => x ∉ t ∧ y ∉ t
  have hTH_sub : T \ H ⊆ (T.filter fun t => x ∈ t) ∪ (T.filter fun t => y ∈ t) := fun t ht => by
    obtain ⟨htT, htnH⟩ := mem_sdiff.mp ht
    by_cases hxt : x ∈ t; exact mem_union_left _ (mem_filter.mpr ⟨htT, hxt⟩)
    have hyt : y ∈ t := by by_contra h; exact htnH (mem_filter.mpr ⟨htT, hxt, h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨htT, hyt⟩)
  have hTH_le2 : (T \ H).card ≤ 2 := (card_le_card hTH_sub).trans ((card_union_le _ _).trans (by change d T x + d T y ≤ 2; omega))
  have hH12 : H.card = 12 := by have := card_sdiff_add_card_eq_card (show H ⊆ T from filter_subset _ _); omega
  -- tx != ty, so y ∈ pNbr T x!
  obtain ⟨tx, htx_eq⟩ := card_eq_one.mp hx
  obtain ⟨ty, hty_eq⟩ := card_eq_one.mp hy
  have htx_in := mem_filter.mp (show tx ∈ T.filter fun t => x ∈ t by rw [htx_eq]; simp)
  have hty_in := mem_filter.mp (show ty ∈ T.filter fun t => y ∈ t by rw [hty_eq]; simp)
  have htx_ty : tx ≠ ty := fun heq => by
    have hsub : T \ H ⊆ {tx} := fun t ht => by
      rcases mem_union.mp (hTH_sub ht) with h1 | h2
      · rw [htx_eq] at h1; exact h1
      · rw [hty_eq, ← heq] at h2; exact h2
    have hc1 := card_le_card hsub; rw [card_singleton] at hc1
    have := card_sdiff_add_card_eq_card (show H ⊆ T from filter_subset _ _); omega
  have hypx : y ∈ pNbr T x := mem_filter.mpr ⟨mem_univ _, hyx, fun t ht ⟨hxt, hyt⟩ =>
    htx_ty ((mem_singleton.mp (htx_eq ▸ mem_filter.mpr ⟨ht, hxt⟩)).symm.trans (mem_singleton.mp (hty_eq ▸ mem_filter.mpr ⟨ht, hyt⟩)))⟩
  have hxpy : x ∈ pNbr T y := pNbr_symm hypx
  -- V10 = univ \ {x, y}, deg_H z <= 4, sum (4 - deg_H z) = 4!
  let V10 : Blk := (univ.erase x).erase y
  have hV10 : V10.card = 10 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, mem_univ y⟩), card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  have hH_le4 : ∀ z ∈ V10, d H z ≤ 4 := fun z hz => by
    have hdisj : (↑(H.filter fun t => z ∈ t) : Set Blk).PairwiseDisjoint (fun t => t.erase z) := by
      intro a ha b hb hne
      rw [Function.onFun, disjoint_left]; intro w hwa hwb
      have hwz := (mem_erase.mp hwa).1
      have hsub : ({z, w} : Blk) ⊆ a ∩ b := insert_subset_iff.mpr
        ⟨mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩,
         singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩)⟩
      have hc := (card_le_card hsub).trans (Packing.linear hT a (mem_filter.mp (mem_filter.mp ha).1).1
        b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
      rw [card_pair hwz.symm] at hc; omega
    have hbi : (H.filter fun t => z ∈ t).biUnion (fun t => t.erase z) ⊆ V10.erase z := fun w hw => by
      obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
      have htxy := (mem_filter.mp (mem_filter.mp ht).1).2
      exact mem_erase.mpr ⟨(mem_erase.mp hwt).1, mem_erase.mpr ⟨fun hwy => htxy.2 (hwy ▸ (mem_erase.mp hwt).2),
        mem_erase.mpr ⟨fun hwx => htxy.1 (hwx ▸ (mem_erase.mp hwt).2), mem_univ w⟩⟩⟩
    have hc := card_le_card hbi
    rw [card_biUnion hdisj, card_erase_of_mem hz, hV10] at hc
    have hsum2 : ∑ t ∈ H.filter fun t => z ∈ t, (t.erase z).card = 2 * d H z := by
      calc ∑ t ∈ H.filter fun t => z ∈ t, (t.erase z).card
          = ∑ _t ∈ H.filter fun t => z ∈ t, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2, Packing.size hT t (mem_filter.mp (mem_filter.mp ht).1).1]
        _ = 2 * d H z := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsumH : ∑ z ∈ V10, d H z = 36 := by
    calc ∑ z ∈ V10, d H z
        = ∑ z ∈ V10, ∑ t ∈ H, if z ∈ t then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
      _ = ∑ t ∈ H, ∑ z ∈ V10, if z ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ H, t.card := sum_congr rfl fun t ht => by
            have hsub : t ⊆ V10 := fun w hw => mem_erase.mpr ⟨fun hwy => (mem_filter.mp ht).2.2 (hwy ▸ hw),
              mem_erase.mpr ⟨fun hwx => (mem_filter.mp ht).2.1 (hwx ▸ hw), mem_univ w⟩⟩
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
      _ = 36 := by rw [sum_congr rfl fun t ht => Packing.size hT t (mem_filter.mp ht).1, sum_const, smul_eq_mul, hH12]
  have hdef4 : ∑ z ∈ V10, (4 - d H z) = 4 := by
    have hadd : ∑ z ∈ V10, (4 - d H z) + ∑ z ∈ V10, d H z = ∑ _z ∈ V10, 4 := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun z hz => Nat.sub_add_cancel (hH_le4 z hz)
    rw [sum_const, smul_eq_mul, hV10, hsumH] at hadd; omega
  have hH_leT : ∀ z, d H z ≤ d T z := fun z => card_le_card (filter_subset_filter _ (filter_subset _ _))
  -- Exact relationship between d T z and d H z for z ∈ V10!
  have hT_eq_H : ∀ z ∈ V10, d T z = d H z + (if z ∈ tx then 1 else 0) + (if z ∈ ty then 1 else 0) := fun z _ => by
    have hTH_eq2 : T \ H = {tx, ty} := eq_of_subset_of_card_le
      (fun t ht => by rcases mem_union.mp (hTH_sub ht) with h1 | h2
                      · rw [htx_eq] at h1; exact mem_insert.mpr (Or.inl (mem_singleton.mp h1))
                      · rw [hty_eq] at h2; exact mem_insert.mpr (Or.inr h2))
      (by rw [card_pair htx_ty, card_sdiff_of_subset (filter_subset _ _), h14, hH12])
    have hun : T = H ∪ {tx, ty} := by rw [← hTH_eq2, union_sdiff_of_subset (filter_subset _ _)]
    have hdis : Disjoint H {tx, ty} := by rw [← hTH_eq2]; exact disjoint_sdiff
    have hcard2 : (({tx, ty} : Spc).filter fun t => z ∈ t).card =
        (if z ∈ tx then 1 else 0) + (if z ∈ ty then 1 else 0) := by
      rw [filter_insert, filter_singleton]
      by_cases h1 : z ∈ tx <;> by_cases h2 : z ∈ ty <;> simp [h1, h2, htx_ty]
    unfold d
    conv_lhs => rw [hun]
    rw [filter_union, card_union_of_disjoint (disjoint_left.mpr fun t ht1 ht2 =>
      disjoint_left.mp hdis (mem_filter.mp ht1).1 (mem_filter.mp ht2).1), hcard2]
    omega
  set L10 := V10.filter fun z => d T z ≤ 2
  set S3 := V10.filter fun z => d T z = 3
  have hL10_le2 : L10.card ≤ 2 := by
    have h2 : 2 * L10.card ≤ ∑ z ∈ V10, (4 - d H z) := by
      calc 2 * L10.card = ∑ _z ∈ L10, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ L10, (4 - d H z) := sum_le_sum fun z hz => by
              have := (mem_filter.mp hz).2; have := hH_leT z; omega
        _ ≤ ∑ z ∈ V10, (4 - d H z) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    omega
  -- Common free color helper for x, y
  have hFx_card : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFy_card : (freeC c y).card = 6 := by have := card_freeC hc y; omega
  have hN0 : Compat7 T c (fun _ : Col7 => (∅ : Spc)) :=
    ⟨fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
     fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _⟩
  let N0 : Col7 → Spc := fun _ => ∅
  have hL10_cases : L10.card = 0 ∨ L10.card = 1 ∨ L10.card = 2 := by omega
  rcases hL10_cases with hL0 | hL1 | hL2
  · exact solve_p7_L0 hT hc hpair hyx hx hy hypx hL0
  · obtain ⟨z, hL10_eq⟩ := card_eq_one.mp hL1
    have hz_in := mem_filter.mp (show z ∈ L10 by rw [hL10_eq]; simp)
    have hzV : z ∈ V10 := hz_in.1
    have hzy : z ≠ y := (mem_erase.mp hzV).1
    have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hzV).2).1
    have hzd_le2 : d T z ≤ 2 := hz_in.2
    have hzd_ge1 : 1 ≤ d T z := Packing.full hT z
    have hge3 : ∀ v, v ≠ x → v ≠ y → v ≠ z → 3 ≤ d T v := fun v hvx hvy hvz => by
      by_contra hlt; push Not at hlt
      have hvL : v ∈ L10 := mem_filter.mpr ⟨mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, mem_univ v⟩⟩, by omega⟩
      rw [hL10_eq] at hvL; exact hvz (mem_singleton.mp hvL)
    have hS3_bound : S3.card + (4 - d H z) ≤ 4 := by
      have hdis : z ∉ S3 := fun h => by have := (mem_filter.mp h).2; omega
      have hsub : insert z S3 ⊆ V10 := insert_subset_iff.mpr ⟨hzV, filter_subset _ _⟩
      have hsum : S3.card + (4 - d H z) ≤ ∑ v ∈ insert z S3, (4 - d H v) := by
        rw [sum_insert hdis]
        have hS3 : S3.card ≤ ∑ v ∈ S3, (4 - d H v) := by
          calc S3.card = ∑ _v ∈ S3, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ v ∈ S3, (4 - d H v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; have := hH_leT v; omega
        omega
      exact hsum.trans ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans hdef4.le)
    by_cases hz1 : d T z = 1
    · exact solve_p7_L1_d1 hT hc hpair hyx hzx hzy hx hy hz1 hypx tx ty htx_eq hty_eq htx_in hty_in htx_ty hT_eq_H hH_leT hS3_bound hge3
    · exact solve_p7_L1_d2 hT hc hpair hyx hzx hzy hx hy hz1 hzd_le2 hzd_ge1 hypx tx ty htx_eq hty_eq htx_in hty_in htx_ty hT_eq_H hH_leT hS3_bound hge3
  · exact solve_p7_L2 hT hc hpair hyx hx hy hypx tx ty htx_eq hty_eq htx_in hty_in hdef4 hT_eq_H hH_leT hL2

end E19Leaf8_14

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro T hT x y hyx hx hy h14 hH
  exact E19Leaf8_14.solve_two_deg1_14 hT hyx hx hy h14 hH
