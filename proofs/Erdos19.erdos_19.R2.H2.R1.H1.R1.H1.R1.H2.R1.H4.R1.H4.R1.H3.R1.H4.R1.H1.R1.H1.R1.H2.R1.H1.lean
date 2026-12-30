import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-! Proof of `Balanced7` branch at `|T| = 15, |R| ≤ 2, |R| = 2 → R ∩ tx = ∅`. -/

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



namespace E19M15Absorb

open E19NineStar E19K7Core

lemma card_compl_pNbr_deg2 {T : Spc} (hT : Packing T) {y : Pt} (hy : d T y = 2) :
    (univ \ pNbr T y).card = 5 := by
  have h := card_pNbr hT y
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

/-- Any `y` with `d T y = 2` has a 3-edge matching in ANY `F ⊆ freeC c y` of `≥ 3` paired colors. -/
lemma hall_y_of_paired3 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {y : Pt} (hy : d T y = 2) {F : Finset Col7} (hF3 : 3 ≤ F.card)
    (hpair : ∀ i ∈ F, (colClass c i).card ≤ 2) :
    ∃ (K : Finset Col7), K ⊆ F ∧ K.card = 3 ∧
      ∃ f : Col7 → Pt, Set.InjOn f (K : Set Col7) ∧
        ∀ i ∈ K, f i ∈ uncV c i ∩ pNbr T y := by
  obtain ⟨F3, hF3F, hF3c⟩ := exists_subset_card_eq hF3
  have hcompl := card_compl_pNbr_deg2 hT hy
  have h5 : ∀ i ∈ F3, 1 ≤ (uncV c i ∩ pNbr T y).card := by
    intro i hi
    have h6 := card_uncV_ge6 hT (hpair i (hF3F hi))
    have hsub : uncV c i ⊆ (uncV c i ∩ pNbr T y) ∪ (univ \ pNbr T y) := by
      intro v hv
      by_cases hp : v ∈ pNbr T y
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hp⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hp⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    omega
  obtain ⟨K, hKF3, hKc, f, hfinj, hfm⟩ := hall_defect F3 (fun i => uncV c i ∩ pNbr T y) 3 (by omega) (by
    intro S hSF3
    by_cases hS0 : S.card = 0
    · omega
    by_cases hS1 : S.card = 1
    · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < S.card)
      have := h5 i (hSF3 hi)
      have hsub : uncV c i ∩ pNbr T y ⊆ S.biUnion (fun j => uncV c j ∩ pNbr T y) :=
        subset_biUnion_of_mem (fun j => uncV c j ∩ pNbr T y) hi
      have := card_le_card hsub
      omega
    · have hS2 : 2 ≤ S.card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < S.card)
      have h8 := card_uncV_union2_ge8 hT hij (hpair i (hF3F (hSF3 hi))) (hpair j (hF3F (hSF3 hj)))
      have hsub : uncV c i ∪ uncV c j ⊆
          (S.biUnion fun k => uncV c k ∩ pNbr T y) ∪ (univ \ pNbr T y) := by
        intro v hv
        by_cases hp : v ∈ pNbr T y
        · refine mem_union_left _ (mem_biUnion.mpr ?_)
          rcases mem_union.mp hv with h1 | h2
          · exact ⟨i, hi, mem_inter.mpr ⟨h1, hp⟩⟩
          · exact ⟨j, hj, mem_inter.mpr ⟨h2, hp⟩⟩
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hp⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have hSle : S.card ≤ 3 := by have := card_le_card hSF3; omega
      omega)
  exact ⟨K, hKF3.trans hF3F, hKc, f, hfinj, hfm⟩

/-- Any `y` with `d T y = 2` has a 2-edge matching avoiding 1 vertex `z` in ANY `F` of `≥ 3` paired colors. -/
lemma hall_y_of_paired2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {y z : Pt} (hy : d T y = 2) {F : Finset Col7} (hF3 : 3 ≤ F.card)
    (hpair : ∀ i ∈ F, (colClass c i).card ≤ 2) :
    ∃ (K : Finset Col7), K ⊆ F ∧ K.card = 2 ∧
      ∃ f : Col7 → Pt, Set.InjOn f (K : Set Col7) ∧
        ∀ i ∈ K, f i ∈ (uncV c i ∩ pNbr T y).erase z := by
  obtain ⟨F3, hF3F, hF3c⟩ := exists_subset_card_eq hF3
  have hcompl := card_compl_pNbr_deg2 hT hy
  obtain ⟨K, hKF3, hKc, f, hfinj, hfm⟩ := hall_defect F3 (fun i => (uncV c i ∩ pNbr T y).erase z) 2 (by omega) (by
    intro S hSF3
    by_cases hS1 : S.card ≤ 1
    · omega
    · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < S.card)
      have h8 := card_uncV_union2_ge8 hT hij (hpair i (hF3F (hSF3 hi))) (hpair j (hF3F (hSF3 hj)))
      have hsub : uncV c i ∪ uncV c j ⊆
          (S.biUnion fun k => (uncV c k ∩ pNbr T y).erase z) ∪ insert z (univ \ pNbr T y) := by
        intro v hv
        by_cases hvz : v = z
        · exact mem_union_right _ (mem_insert.mpr (Or.inl hvz))
        · by_cases hp : v ∈ pNbr T y
          · refine mem_union_left _ (mem_biUnion.mpr ?_)
            rcases mem_union.mp hv with h1 | h2
            · exact ⟨i, hi, mem_erase.mpr ⟨hvz, mem_inter.mpr ⟨h1, hp⟩⟩⟩
            · exact ⟨j, hj, mem_erase.mpr ⟨hvz, mem_inter.mpr ⟨h2, hp⟩⟩⟩
          · exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hp⟩))
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := card_insert_le z (univ \ pNbr T y)
      have hSle : S.card ≤ 3 := by have := card_le_card hSF3; omega
      omega)
  exact ⟨K, hKF3.trans hF3F, hKc, f, hfinj, hfm⟩

/-- Given `≥ 2` paired colors and excluded `B` of card `≤ 7`, there exists `(i, v)` with `v ∈ uncV c i \ B`. -/
lemma exists_one_of_two_paired {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {F : Finset Col7} (hF2 : 2 ≤ F.card) (hpair : ∀ i ∈ F, (colClass c i).card ≤ 2)
    {B : Blk} (hB7 : B.card ≤ 7) :
    ∃ i ∈ F, ∃ v ∈ uncV c i \ B, True := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < F.card)
  have h8 := card_uncV_union2_ge8 hT hij (hpair i hi) (hpair j hj)
  have hne : ((uncV c i ∪ uncV c j) \ B).Nonempty := by
    rw [← card_pos]
    have := card_sdiff_add_card_inter (uncV c i ∪ uncV c j) B
    have := card_le_card (inter_subset_right : (uncV c i ∪ uncV c j) ∩ B ⊆ B)
    omega
  obtain ⟨v, hv⟩ := hne
  obtain ⟨huv, hvB⟩ := mem_sdiff.mp hv
  rcases mem_union.mp huv with h1 | h2
  · exact ⟨i, hi, v, mem_sdiff.mpr ⟨h1, hvB⟩, trivial⟩
  · exact ⟨j, hj, v, mem_sdiff.mpr ⟨h2, hvB⟩, trivial⟩

/-- Given `≥ 3` paired colors and excluded `B` of card `≤ 7`, there exist `(i, v)` avoiding any single `(i0, v0)`. -/
lemma exists_avoid_pair_of_three_paired {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {F : Finset Col7} (hF3 : 3 ≤ F.card) (hpair : ∀ i ∈ F, (colClass c i).card ≤ 2)
    {B : Blk} (hB7 : B.card ≤ 7) (i0 : Col7) :
    ∃ i ∈ F, i ≠ i0 ∧ ∃ v ∈ uncV c i \ B, True := by
  have hF2 : 2 ≤ (F.erase i0).card := by
    by_cases h : i0 ∈ F
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨i, hi, v, hv, _⟩ := exists_one_of_two_paired hT hF2
    (fun j hj => hpair j (mem_of_mem_erase hj)) hB7
  exact ⟨i, mem_of_mem_erase hi, (mem_erase.mp hi).1, v, hv, trivial⟩

/-- Defect-1 Hall for `x` on 5 paired colors `F` (`|B| ≤ 3`), with `≤ 3` colors having 1 used vertex
and at least one color `i0 ∈ F` having `4 ≤ (uncV c i0 \ B).card` (or `used = ∅` everywhere). -/
lemma hall_x_defect1_F5 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {F : Finset Col7} (hF5 : F.card = 5) (hpair : ∀ i ∈ F, (colClass c i).card ≤ 2)
    {B : Blk} (hB3 : B.card ≤ 3) (hdeg3 : ∀ v : Pt, v ∉ B → 3 ≤ d T v)
    (used : Col7 → Blk)
    (hmax1 : ∀ i ∈ F, (used i).card ≤ 1)
    (hsum3 : ∑ i ∈ F, (used i).card ≤ 3)
    (hbonus : (∑ i ∈ F, (used i).card = 0) ∨ ∃ i0 ∈ F, 4 ≤ (uncV c i0 \ B).card) :
    ∃ (K : Finset Col7), K ⊆ F ∧ K.card = 4 ∧
      ∃ f : Col7 → Pt, Set.InjOn f (K : Set Col7) ∧
        ∀ i ∈ K, f i ∈ (uncV c i \ B) \ used i := by
  let A : Col7 → Blk := fun i => (uncV c i \ B) \ used i
  have hAi_ge : ∀ i ∈ F, 3 - (used i).card ≤ (A i).card := by
    intro i hi
    have h6 := card_uncV_ge6 hT (hpair i hi)
    have h1 : 3 ≤ (uncV c i \ B).card := by
      have := card_sdiff_add_card_inter (uncV c i) B
      have := card_le_card (inter_subset_right : uncV c i ∩ B ⊆ B)
      omega
    have := card_sdiff_add_card_inter (uncV c i \ B) (used i)
    have := card_le_card (inter_subset_right : (uncV c i \ B) ∩ used i ⊆ used i)
    change 3 - (used i).card ≤ ((uncV c i \ B) \ used i).card
    omega
  apply hall_defect F A 4 (by omega)
  intro S hSF
  by_cases hS1 : S.card ≤ 1
  · omega
  by_cases hS3 : S.card ≤ 3
  · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < S.card)
    have h2 : 2 ≤ (A i).card := by have := hAi_ge i (hSF hi); have := hmax1 i (hSF hi); omega
    have := card_le_card (subset_biUnion_of_mem A hi)
    omega
  by_cases hS4 : S.card = 4
  · -- S has 4 colors of F, while at most 3 colors of F have used i ≠ ∅, so ∃ i ∈ S with used i = ∅!
    have hex0 : ∃ i ∈ S, (used i).card = 0 := by
      by_contra! hpos
      have h4 : 4 ≤ ∑ i ∈ S, (used i).card := by
        calc
          4 = S.card := hS4.symm
          _ = ∑ _i ∈ S, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ i ∈ S, (used i).card := sum_le_sum fun i hi => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hpos i hi))
      have := sum_le_sum_of_subset (f := fun i => (used i).card) hSF
      omega
    obtain ⟨i, hi, hi0⟩ := hex0
    have h3 : 3 ≤ (A i).card := by have := hAi_ge i (hSF hi); omega
    have := card_le_card (subset_biUnion_of_mem A hi)
    omega
  · -- S = F (card 5): need 4 ≤ (F.biUnion A).card
    have hSF_eq : S = F := eq_of_subset_of_card_le hSF (by have := card_le_card hSF; omega)
    rw [hSF_eq]
    by_contra! hlt
    have hUA3 : (F.biUnion A).card ≤ 3 := by omega
    -- Double count ∑_{i ∈ F} (A i).card ≤ 4 * (F.biUnion A).card ≤ 12!
    have hupper : ∑ i ∈ F, (A i).card ≤ 4 * (F.biUnion A).card := by
      have h1 : ∑ i ∈ F, (A i).card = ∑ v ∈ F.biUnion A, (F.filter fun i => v ∈ A i).card := by
        have ha : ∀ i ∈ F, (A i).card = ∑ v ∈ F.biUnion A, if v ∈ A i then 1 else 0 := by
          intro i hi
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          congr 1; ext v
          simp only [mem_filter]
          exact ⟨fun hv => ⟨mem_biUnion.mpr ⟨i, hi, hv⟩, hv⟩, fun h => h.2⟩
        rw [sum_congr rfl ha, sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [h1]
      calc
        ∑ v ∈ F.biUnion A, (F.filter fun i => v ∈ A i).card
            ≤ ∑ _v ∈ F.biUnion A, 4 := by
              apply sum_le_sum
              intro v hv
              obtain ⟨i0, _, hvi0⟩ := mem_biUnion.mp hv
              have hvB : v ∉ B := (mem_sdiff.mp (mem_sdiff.mp hvi0).1).2
              have hd3 := hdeg3 v hvB
              have hfc := card_freeC hc v
              have hsub : (F.filter fun i => v ∈ A i) ⊆ freeC c v := fun i hi =>
                mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hi).2).1).1⟩
              have := card_le_card hsub
              omega
        _ = 4 * (F.biUnion A).card := by rw [sum_const, smul_eq_mul, mul_comm]
    -- Lower bound: ∑_{i ∈ F} (A i).card ≥ 13!
    have hlower : 13 ≤ ∑ i ∈ F, (A i).card := by
      rcases hbonus with h0 | ⟨i0, hi0, h4⟩
      · calc
          13 ≤ 15 := by decide
          _ = ∑ _i ∈ F, 3 := by rw [sum_const, smul_eq_mul, hF5]
          _ = ∑ i ∈ F, (3 - (used i).card) := sum_congr rfl fun i hi => by
                have : (used i).card = 0 := by
                  have hle := single_le_sum (f := fun j => (used j).card) (fun _ _ => Nat.zero_le _) hi
                  omega
                omega
          _ ≤ ∑ i ∈ F, (A i).card := sum_le_sum hAi_ge
      · have hAi0 : 4 - (used i0).card ≤ (A i0).card := by
          have := card_sdiff_add_card_inter (uncV c i0 \ B) (used i0)
          have := card_le_card (inter_subset_right : (uncV c i0 \ B) ∩ used i0 ⊆ used i0)
          change 4 - (used i0).card ≤ ((uncV c i0 \ B) \ used i0).card
          omega
        have hsum_add : (∑ i ∈ F, (A i).card) + (∑ i ∈ F, (used i).card) ≥ 16 := by
          rw [← sum_add_distrib, ← add_sum_erase F _ hi0]
          have hrest : ∑ i ∈ F.erase i0, ((A i).card + (used i).card) ≥ 12 := by
            calc
              12 = 4 * 3 := by decide
              _ = ∑ _i ∈ F.erase i0, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi0, hF5]
              _ ≤ ∑ i ∈ F.erase i0, ((A i).card + (used i).card) := sum_le_sum fun i hi => by
                    have := hAi_ge i (mem_of_mem_erase hi)
                    have := hmax1 i (mem_of_mem_erase hi); omega
          have := hmax1 i0 hi0
          omega
        omega
    omega

/-- Defect-1 Hall for `x` on 4 paired colors `F` (`|B| ≤ 4`), with `∑_{i ∈ F} |used i| ≤ 2` and `|used i| ≤ 1`. -/
lemma hall_x_defect1_F4 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {F : Finset Col7} (hF4 : F.card = 4) (hpair : ∀ i ∈ F, (colClass c i).card ≤ 2)
    {B : Blk} (hB4 : B.card ≤ 4)
    (used : Col7 → Blk) (hmax1 : ∀ i ∈ F, (used i).card ≤ 1)
    (hsum2 : ∑ i ∈ F, (used i).card ≤ 2) :
    ∃ (K : Finset Col7), K ⊆ F ∧ K.card = 3 ∧
      ∃ f : Col7 → Pt, Set.InjOn f (K : Set Col7) ∧
        ∀ i ∈ K, f i ∈ (uncV c i \ B) \ used i := by
  let A : Col7 → Blk := fun i => (uncV c i \ B) \ used i
  apply hall_defect F A 3 (by omega)
  intro S hSF
  by_cases hS1 : S.card ≤ 1
  · omega
  by_cases hS2 : S.card = 2
  · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have h8 := card_uncV_union2_ge8 hT hij (hpair i (hSF hi)) (hpair j (hSF hj))
    have hsub : (uncV c i ∪ uncV c j) \ B ⊆ S.biUnion A ∪ used i ∪ used j := by
      intro v hv
      obtain ⟨huv, hvB⟩ := mem_sdiff.mp hv
      rcases mem_union.mp huv with h1 | h2
      · by_cases hu : v ∈ used i
        · exact mem_union_left _ (mem_union_right _ hu)
        · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1, hvB⟩, hu⟩⟩))
      · by_cases hu : v ∈ used j
        · exact mem_union_right _ hu
        · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h2, hvB⟩, hu⟩⟩))
    have h1 : 4 ≤ ((uncV c i ∪ uncV c j) \ B).card := by
      have := card_sdiff_add_card_inter (uncV c i ∪ uncV c j) B
      have := card_le_card (inter_subset_right : (uncV c i ∪ uncV c j) ∩ B ⊆ B)
      omega
    have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have := hmax1 i (hSF hi); have := hmax1 j (hSF hj)
    omega
  by_cases hS3 : S.card = 3
  · -- S has 3 colors, sum of |used| ≤ 2, so ∃ i0 ∈ S with |used i0| = 0!
    have hex0 : ∃ i0 ∈ S, (used i0).card = 0 := by
      by_contra! hpos
      have h3 : 3 ≤ ∑ i ∈ S, (used i).card := by
        calc
          3 = S.card := hS3.symm
          _ = ∑ _i ∈ S, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ i ∈ S, (used i).card := sum_le_sum fun i hi => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hpos i hi))
      have := sum_le_sum_of_subset (f := fun i => (used i).card) hSF
      omega
    obtain ⟨i0, hi0, h0⟩ := hex0
    obtain ⟨j, hj⟩ := card_pos.mp (by rw [card_erase_of_mem hi0, hS3]; decide)
    have hji0 : j ≠ i0 := (mem_erase.mp hj).1
    have hjS : j ∈ S := (mem_erase.mp hj).2
    have h8 := card_uncV_union2_ge8 hT hji0.symm (hpair i0 (hSF hi0)) (hpair j (hSF hjS))
    have hsub : (uncV c i0 ∪ uncV c j) \ B ⊆ S.biUnion A ∪ used j := by
      intro v hv
      obtain ⟨huv, hvB⟩ := mem_sdiff.mp hv
      rcases mem_union.mp huv with h1 | h2
      · have hu : v ∉ used i0 := by rw [card_eq_zero.mp h0]; exact notMem_empty v
        exact mem_union_left _ (mem_biUnion.mpr ⟨i0, hi0, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1, hvB⟩, hu⟩⟩)
      · by_cases hu : v ∈ used j
        · exact mem_union_right _ hu
        · exact mem_union_left _ (mem_biUnion.mpr ⟨j, hjS, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h2, hvB⟩, hu⟩⟩)
    have h1 : 4 ≤ ((uncV c i0 ∪ uncV c j) \ B).card := by
      have := card_sdiff_add_card_inter (uncV c i0 ∪ uncV c j) B
      have := card_le_card (inter_subset_right : (uncV c i0 ∪ uncV c j) ∩ B ⊆ B)
      omega
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    have := hmax1 j (hSF hjS)
    omega
  · -- S = F (card 4): |(F.biUnion uncV) \ B| ≥ 10 - 4 = 6, minus ≤ 2 used = 4 ≥ 3!
    have hSF_eq : S = F := eq_of_subset_of_card_le hSF (by have := card_le_card hSF; omega)
    rw [hSF_eq]
    have h10 := card_uncV_union4_ge10 hT hF4 hpair
    have hsub : (F.biUnion (uncV c)) \ B ⊆ F.biUnion A ∪ F.biUnion used := by
      intro v hv
      obtain ⟨huv, hvB⟩ := mem_sdiff.mp hv
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp huv
      by_cases hu : v ∈ used i
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, hu⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvi, hvB⟩, hu⟩⟩)
    have h1 : 6 ≤ ((F.biUnion (uncV c)) \ B).card := by
      have := card_sdiff_add_card_inter (F.biUnion (uncV c)) B
      have := card_le_card (inter_subset_right : (F.biUnion (uncV c)) ∩ B ⊆ B)
      omega
    have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    omega

/-- Defect-1 Hall for `x` on 3 paired colors `F` (`|B| ≤ 5`), with `∑_{i ∈ F} |used i| ≤ 2`. -/
lemma hall_x_defect1_F3 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {F : Finset Col7} (hF3 : F.card = 3) (hpair : ∀ i ∈ F, (colClass c i).card ≤ 2)
    {B : Blk} (hB5 : B.card ≤ 5)
    (used : Col7 → Blk) (hsum2 : ∑ i ∈ F, (used i).card ≤ 2) :
    ∃ (K : Finset Col7), K ⊆ F ∧ K.card = 2 ∧
      ∃ f : Col7 → Pt, Set.InjOn f (K : Set Col7) ∧
        ∀ i ∈ K, f i ∈ (uncV c i \ B) \ used i := by
  let A : Col7 → Blk := fun i => (uncV c i \ B) \ used i
  apply hall_defect F A 2 (by omega)
  intro S hSF
  by_cases hS1 : S.card ≤ 1
  · omega
  by_cases hS2 : S.card = 2
  · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have h8 := card_uncV_union2_ge8 hT hij (hpair i (hSF hi)) (hpair j (hSF hj))
    have hsub : (uncV c i ∪ uncV c j) \ B ⊆ S.biUnion A ∪ used i ∪ used j := by
      intro v hv
      obtain ⟨huv, hvB⟩ := mem_sdiff.mp hv
      rcases mem_union.mp huv with h1 | h2
      · by_cases hu : v ∈ used i
        · exact mem_union_left _ (mem_union_right _ hu)
        · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1, hvB⟩, hu⟩⟩))
      · by_cases hu : v ∈ used j
        · exact mem_union_right _ hu
        · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h2, hvB⟩, hu⟩⟩))
    have h1 : 3 ≤ ((uncV c i ∪ uncV c j) \ B).card := by
      have := card_sdiff_add_card_inter (uncV c i ∪ uncV c j) B
      have := card_le_card (inter_subset_right : (uncV c i ∪ uncV c j) ∩ B ⊆ B)
      omega
    have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hsumij : (used i).card + (used j).card ≤ 2 := by
      have hsub2 : ({i, j} : Finset Col7) ⊆ F := fun k hk => by
        simp only [mem_insert, mem_singleton] at hk; rcases hk with rfl | rfl <;> exact hSF ‹_›
      have := sum_le_sum_of_subset (f := fun k => (used k).card) hsub2
      rw [sum_pair hij] at this; omega
    omega
  · -- S = F (card 3): pick i0 with |used i0| = 0, and i1 ≠ i0 with |used i1| ≤ 1!
    have hSF_eq : S = F := eq_of_subset_of_card_le hSF (by have := card_le_card hSF; omega)
    rw [hSF_eq]
    obtain ⟨i1, i2, i3, h12, h13, h23, hFeq⟩ := card_eq_three.mp hF3
    have hsum_eq : (used i1).card + (used i2).card + (used i3).card ≤ 2 := by
      rw [hFeq, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton] at hsum2
      omega
    have hex_pair : ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ (used a).card + (used b).card ≤ 1 := by
      by_cases h12' : (used i1).card + (used i2).card ≤ 1
      · exact ⟨i1, hFeq ▸ by simp, i2, hFeq ▸ by simp, h12, h12'⟩
      · by_cases h13' : (used i1).card + (used i3).card ≤ 1
        · exact ⟨i1, hFeq ▸ by simp, i3, hFeq ▸ by simp, h13, h13'⟩
        · exact ⟨i2, hFeq ▸ by simp, i3, hFeq ▸ by simp, h23, by omega⟩
    obtain ⟨a, haF, b, hbF, hab, hab1⟩ := hex_pair
    have h8 := card_uncV_union2_ge8 hT hab (hpair a haF) (hpair b hbF)
    have hsub : (uncV c a ∪ uncV c b) \ B ⊆ F.biUnion A ∪ used a ∪ used b := by
      intro v hv
      obtain ⟨huv, hvB⟩ := mem_sdiff.mp hv
      rcases mem_union.mp huv with h1 | h2
      · by_cases hu : v ∈ used a
        · exact mem_union_left _ (mem_union_right _ hu)
        · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, haF, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1, hvB⟩, hu⟩⟩))
      · by_cases hu : v ∈ used b
        · exact mem_union_right _ hu
        · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨b, hbF, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h2, hvB⟩, hu⟩⟩))
    have h1 : 3 ≤ ((uncV c a ∪ uncV c b) \ B).card := by
      have := card_sdiff_add_card_inter (uncV c a ∪ uncV c b) B
      have := card_le_card (inter_subset_right : (uncV c a ∪ uncV c b) ∩ B ⊆ B)
      omega
    have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega

end E19M15Absorb


namespace E19M15Balanced

open E19NineStar E19K7Core E19M15Absorb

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

/-- Given `≥ 2` paired colors `C`, at most ONE color `i ∈ C` can satisfy `uncV c i ⊆ B` when `B.card ≤ 6`. -/
lemma at_most_one_bad_color {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {C : Finset Col7} (hpair : ∀ i ∈ C, (colClass c i).card ≤ 2)
    {B : Blk} (hB6 : B.card ≤ 6) {i j : Col7} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j)
    (hbi : uncV c i ⊆ B) (hbj : uncV c j ⊆ B) : False := by
  have h8 := card_uncV_union2_ge8 hT hij (hpair i hi) (hpair j hj)
  have hsub : uncV c i ∪ uncV c j ⊆ B := union_subset hbi hbj
  have := card_le_card hsub
  omega

/-- From `≥ 2` paired colors `C` and `B` of card `≤ 6`, pick `i ∈ C` with `(uncV c i \ B).Nonempty`. -/
lemma exists_good_color_of_ge2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {C : Finset Col7} (hC2 : 2 ≤ C.card) (hpair : ∀ i ∈ C, (colClass c i).card ≤ 2)
    {B : Blk} (hB6 : B.card ≤ 6) :
    ∃ i ∈ C, (uncV c i \ B).Nonempty := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < C.card)
  by_cases h1 : (uncV c i \ B).Nonempty
  · exact ⟨i, hi, h1⟩
  · by_cases h2 : (uncV c j \ B).Nonempty
    · exact ⟨j, hj, h2⟩
    · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h1 h2
      exact (at_most_one_bad_color hT hpair hB6 hi hj hij h1 h2).elim

/-- From `≥ 3` paired colors `C` and two sets `B1, B2` of card `≤ 6`, pick distinct `c1, c2 ∈ C`
such that `(uncV c c2 \ B1).Nonempty` and `(uncV c c1 \ B2).Nonempty`. -/
lemma exists_two_good_colors_of_ge3 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {C : Finset Col7} (hC3 : 3 ≤ C.card) (hpair : ∀ i ∈ C, (colClass c i).card ≤ 2)
    {B1 B2 : Blk} (hB1 : B1.card ≤ 6) (hB2 : B2.card ≤ 6) :
    ∃ c1 ∈ C, ∃ c2 ∈ C, c1 ≠ c2 ∧ (uncV c c2 \ B1).Nonempty ∧ (uncV c c1 \ B2).Nonempty := by
  obtain ⟨c2, hc2, hne1⟩ := exists_good_color_of_ge2 hT (by omega) hpair hB1
  have hC2 : 2 ≤ (C.erase c2).card := by rw [card_erase_of_mem hc2]; omega
  obtain ⟨c1, hc1, hne2⟩ := exists_good_color_of_ge2 hT hC2
    (fun i hi => hpair i (mem_of_mem_erase hi)) hB2
  exact ⟨c1, mem_of_mem_erase hc1, c2, hc2, (mem_erase.mp hc1).1, hne1, hne2⟩

/-- From `3` paired colors `F` and `B` of card `≤ 6`, with `used : Col7 → Blk` having
`∑ i ∈ F, |used i| ≤ 2` and `∀ i ∈ F, |used i| ≤ 1`, there exists `i ∈ F` and `v ∈ (uncV c i \ B) \ used i`. -/
lemma exists_one_of_three_paired_used2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {F : Finset Col7} (hF3 : 3 ≤ F.card) (hpair : ∀ i ∈ F, (colClass c i).card ≤ 2)
    {B : Blk} (hB6 : B.card ≤ 6) (used : Col7 → Blk)
    (hmax1 : ∀ i ∈ F, (used i).card ≤ 1) (hsum2 : ∑ i ∈ F, (used i).card ≤ 2) :
    ∃ i ∈ F, ∃ v ∈ (uncV c i \ B) \ used i, True := by
  obtain ⟨F3, hF3F, hF3c⟩ := exists_subset_card_eq hF3
  have hsumF3 : ∑ i ∈ F3, (used i).card ≤ 2 := (sum_le_sum_of_subset hF3F).trans hsum2
  have hex0 : ∃ i0 ∈ F3, (used i0).card = 0 := by
    by_contra! hpos
    have h3 : 3 ≤ ∑ i ∈ F3, (used i).card := by
      calc
        3 = F3.card := hF3c.symm
        _ = ∑ _i ∈ F3, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ F3, (used i).card := sum_le_sum fun i hi => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hpos i hi))
    omega
  obtain ⟨i0, hi0, h0⟩ := hex0
  obtain ⟨j, hj⟩ := card_pos.mp (by rw [card_erase_of_mem hi0, hF3c]; decide)
  have hji0 : j ≠ i0 := (mem_erase.mp hj).1
  have hjF3 : j ∈ F3 := (mem_erase.mp hj).2
  have h8 := card_uncV_union2_ge8 hT hji0.symm (hpair i0 (hF3F hi0)) (hpair j (hF3F hjF3))
  have hne : (((uncV c i0 ∪ uncV c j) \ B) \ used j).Nonempty := by
    rw [← card_pos]
    have h1 : 2 ≤ ((uncV c i0 ∪ uncV c j) \ B).card := by
      have := card_sdiff_add_card_inter (uncV c i0 ∪ uncV c j) B
      have := card_le_card (inter_subset_right : (uncV c i0 ∪ uncV c j) ∩ B ⊆ B)
      omega
    have := card_sdiff_add_card_inter ((uncV c i0 ∪ uncV c j) \ B) (used j)
    have := card_le_card (inter_subset_right : ((uncV c i0 ∪ uncV c j) \ B) ∩ used j ⊆ used j)
    have := hmax1 j (hF3F hjF3)
    omega
  obtain ⟨v, hv⟩ := hne
  obtain ⟨hv1, hvuj⟩ := mem_sdiff.mp hv
  obtain ⟨huv, hvB⟩ := mem_sdiff.mp hv1
  rcases mem_union.mp huv with h1 | h2
  · have hvui0 : v ∉ used i0 := by rw [card_eq_zero.mp h0]; exact notMem_empty v
    exact ⟨i0, hF3F hi0, v, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1, hvB⟩, hvui0⟩, trivial⟩
  · exact ⟨j, hF3F hjF3, v, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h2, hvB⟩, hvuj⟩, trivial⟩

/-- Main `Balanced7` solver for `|R| ≤ 2` and `|R| = 2 → R ∩ tx = ∅`. -/
theorem solve_balanced7 {T : Spc} (hT : Packing T) {x : Pt} (hx : d T x = 1)
    (huniq : ∀ y, d T y = 1 → y = x)
    (hR2 : (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 2)
    (hRout : (univ.filter fun y => y ≠ x ∧ d T y = 2).card = 2 →
      ∀ y, d T y = 2 → ∀ t ∈ T, x ∈ t → y ∉ t)
    {c : ↑T → Col7} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (γ0 : Col7) (hbal : ∀ i : Col7, i ≠ γ0 → (colClass c i).card ≤ 2) :
    SaturatedRecovery T := by
  let R : Blk := univ.filter fun y => y ≠ x ∧ d T y = 2
  change R.card ≤ 2 at hR2
  obtain ⟨tx, htx_mem⟩ := card_pos.mp (by rw [show (T.filter fun e => x ∈ e).card = 1 from hx]; decide)
  have htxT : tx ∈ T := (mem_filter.mp htx_mem).1
  have hxtx : x ∈ tx := (mem_filter.mp htx_mem).2
  have htx3 : tx.card = 3 := Packing.size hT tx htxT
  have hfx6 : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hcx_not_free : c ⟨tx, htxT⟩ ∉ freeC c x := by
    intro h; exact mem_uncV.mp (mem_filter.mp h).2 ⟨tx, htxT⟩ rfl hxtx
  have hfree_x_eq : freeC c x = univ.erase (c ⟨tx, htxT⟩) := by
    apply eq_of_subset_of_card_le
    · intro i hi; exact mem_erase.mpr ⟨fun h => hcx_not_free (h ▸ hi), mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hfx6]
  have hpair_ne : ∀ i : Col7, i ≠ γ0 → (colClass c i).card ≤ 2 := hbal
  -- Case R.card = 0
  by_cases hR0 : R.card = 0
  · have hno2 : ∀ v : Pt, d T v ≠ 2 := by
      intro v hv2
      have hvx : v ≠ x := fun h => by rw [h] at hv2; omega
      have : v ∈ R := mem_filter.mpr ⟨mem_univ _, hvx, hv2⟩
      rw [card_eq_zero.mp hR0] at this; exact notMem_empty v this
    have hF_ge5 : 5 ≤ ((freeC c x).erase γ0).card := by
      by_cases h : γ0 ∈ freeC c x
      · rw [card_erase_of_mem h, hfx6]
      · rw [erase_eq_of_notMem h, hfx6]; omega
    obtain ⟨F5, hF5sub, hF5c⟩ := exists_subset_card_eq hF_ge5
    obtain ⟨Kx, hKxF5, hKxc, fx, hfxinj, hfxm⟩ := hall_x_defect1_F5 hT hc hF5c
      (fun i hi => hbal i (mem_erase.mp (hF5sub hi)).1) (by omega : tx.card ≤ 3)
      (fun v hv => by
        have hvx : v ≠ x := fun h => hv (h ▸ hxtx)
        have h1 := Packing.full hT v
        have hn1 : d T v ≠ 1 := fun h => hvx (huniq v h)
        have hn2 := hno2 v; omega)
      (fun _ => ∅) (fun _ _ => by simp) (by simp) (Or.inl (by simp))
    let N := addStar (fun _ => ∅) x Kx fx
    have hN : Compat7 T c N := compat7_addStar hT (compat7_empty c) hfxinj
      (fun i hi => mem_pNbr_x hx htxT hxtx (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).2)
      (fun i hi => (mem_filter.mp (mem_of_mem_erase (hF5sub (hKxF5 hi)))).2)
      (fun i hi => (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).1)
      (fun _ _ => by simp [usedV]) (fun _ _ => by simp [usedV])
      (fun _ _ => by simp [usedEdges])
    refine recovery_of_compat7 hT hx huniq hc hN ?_ (fun y hy => (hno2 y hy).elim)
    rw [degN_addStar_u _ hfxinj
      (fun i hi => fun h => (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).2 (h ▸ hxtx))
      (fun _ _ => by simp [usedEdges]), hKxc]
    omega
  -- Case R.card = 1
  by_cases hR1 : R.card = 1
  · obtain ⟨y, hy_eq⟩ := card_eq_one.mp hR1
    have hyR : y ∈ R := hy_eq ▸ mem_singleton_self y
    have hyx : y ≠ x := (mem_filter.mp hyR).2.1
    have hdy2 : d T y = 2 := (mem_filter.mp hyR).2.2
    have hR_only : ∀ z : Pt, d T z = 2 → z = y := fun z hz => by
      have hzx : z ≠ x := fun h => by rw [h] at hz; omega
      have : z ∈ R := mem_filter.mpr ⟨mem_univ _, hzx, hz⟩
      rw [hy_eq] at this; exact mem_singleton.mp this
    have hfy5 : (freeC c y).card = 5 := by have := card_freeC hc y; omega
    -- Subcase 1a: y ∈ tx
    by_cases hytx : y ∈ tx
    · have hfy_sub_fx : freeC c y ⊆ freeC c x := by
        intro i hi
        rw [hfree_x_eq]
        refine mem_erase.mpr ⟨fun heq => ?_, mem_univ _⟩
        exact mem_uncV.mp (mem_filter.mp hi).2 ⟨tx, htxT⟩ heq.symm hytx
      have hFy_ge4 : 4 ≤ ((freeC c y).erase γ0).card := by
        by_cases h : γ0 ∈ freeC c y
        · rw [card_erase_of_mem h, hfy5]
        · rw [erase_eq_of_notMem h, hfy5]; omega
      obtain ⟨Ky, hKyFy, hKyc, fy, hfyinj, hfym⟩ := hall_y_of_paired3 hT hdy2 (by omega : 3 ≤ ((freeC c y).erase γ0).card)
        (fun i hi => hbal i (mem_erase.mp hi).1)
      let N1 := addStar (fun _ => ∅) y Ky fy
      have hN1 : Compat7 T c N1 := compat7_addStar hT (compat7_empty c) hfyinj
        (fun i hi => (mem_inter.mp (hfym i hi)).2)
        (fun i hi => (mem_filter.mp (mem_of_mem_erase (hKyFy hi))).2)
        (fun i hi => (mem_inter.mp (hfym i hi)).1)
        (fun _ _ => by simp [usedV]) (fun _ _ => by simp [usedV])
        (fun _ _ => by simp [usedEdges])
      have hF_ge5 : 5 ≤ ((freeC c x).erase γ0).card := by
        by_cases h : γ0 ∈ freeC c x
        · rw [card_erase_of_mem h, hfx6]
        · rw [erase_eq_of_notMem h, hfx6]; omega
      obtain ⟨F5, hF5sub, hF5c⟩ := exists_subset_card_eq hF_ge5
      -- Bonus: pick b ∈ (tx.erase x).erase y; d T b ≥ 3 so b is covered in ≥ 2 colors of freeC c x,
      -- hence in at least one color i0 ∈ F5, giving 4 ≤ (uncV c i0 \ tx).card!
      have hbonus : ∃ i0 ∈ F5, 4 ≤ (uncV c i0 \ tx).card := by
        have hb_card : ((tx.erase x).erase y).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hytx⟩), card_erase_of_mem hxtx, htx3]
        obtain ⟨b, hb_eq⟩ := card_eq_one.mp hb_card
        have hb_in : b ∈ (tx.erase x).erase y := hb_eq ▸ mem_singleton_self b
        have hby : b ≠ y := (mem_erase.mp hb_in).1
        have hbx : b ≠ x := (mem_erase.mp (mem_erase.mp hb_in).2).1
        have hbtx : b ∈ tx := (mem_erase.mp (mem_erase.mp hb_in).2).2
        have hdb3 : 3 ≤ d T b := by
          have h1 := Packing.full hT b
          have hn1 : d T b ≠ 1 := fun h => hbx (huniq b h)
          have hn2 : d T b ≠ 2 := fun h => hby (hR_only b h)
          omega
        have hfb_le4 : (freeC c b).card ≤ 4 := by have := card_freeC hc b; omega
        have hex : (F5 \ freeC c b).Nonempty := by
          rw [← card_pos]
          have := card_sdiff_add_card_inter F5 (freeC c b)
          have := card_le_card (inter_subset_right : F5 ∩ freeC c b ⊆ freeC c b)
          omega
        obtain ⟨i0, hi0⟩ := hex
        obtain ⟨hi0F5, hi0nb⟩ := mem_sdiff.mp hi0
        have hb_not_u : b ∉ uncV c i0 := fun h => hi0nb (mem_filter.mpr ⟨mem_univ _, h⟩)
        refine ⟨i0, hi0F5, ?_⟩
        have h6 := card_uncV_ge6 hT (hbal i0 (mem_erase.mp (hF5sub hi0F5)).1)
        have hsub : uncV c i0 ∩ tx ⊆ tx.erase b := fun v hv =>
          mem_erase.mpr ⟨fun h => hb_not_u (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
        have hle2 : (uncV c i0 ∩ tx).card ≤ 2 := by
          have := card_le_card hsub; rwa [card_erase_of_mem hbtx, htx3] at this
        have := card_sdiff_add_card_inter (uncV c i0) tx
        omega
      let used : Col7 → Blk := fun i => if i ∈ Ky then {fy i} else ∅
      have hmax1 : ∀ i ∈ F5, (used i).card ≤ 1 := fun i _ => by dsimp [used]; split_ifs <;> simp
      have hsum3 : ∑ i ∈ F5, (used i).card ≤ 3 := by
        calc
          ∑ i ∈ F5, (used i).card ≤ ∑ i ∈ (univ : Finset Col7), (used i).card :=
            sum_le_sum_of_subset (subset_univ F5)
          _ = ∑ i ∈ Ky, 1 := by
            have heq : (univ.filter fun i => i ∈ Ky) = Ky := by ext i; simp
            rw [← heq, sum_filter]
            refine sum_congr rfl fun i _ => ?_
            dsimp only [used]; split_ifs <;> simp
          _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, hKyc]
      obtain ⟨Kx, hKxF5, hKxc, fx, hfxinj, hfxm⟩ := hall_x_defect1_F5 hT hc hF5c
        (fun i hi => hbal i (mem_erase.mp (hF5sub hi)).1) (by omega : tx.card ≤ 3)
        (fun v hv => by
          have hvx : v ≠ x := fun h => hv (h ▸ hxtx)
          have hvy : v ≠ y := fun h => hv (h ▸ hytx)
          have h1 := Packing.full hT v
          have hn1 : d T v ≠ 1 := fun h => hvx (huniq v h)
          have hn2 : d T v ≠ 2 := fun h => hvy (hR_only v h)
          omega)
        used hmax1 hsum3 (Or.inr hbonus)
      let N2 := addStar N1 x Kx fx
      have hfx_ne_y : ∀ i ∈ Kx, fx i ≠ y := fun i hi h =>
        (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).2 (h ▸ hytx)
      have hfx_ne_x : ∀ i ∈ Kx, fx i ≠ x := fun i hi h =>
        (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).2 (h ▸ hxtx)
      have hfy_ne_x : ∀ i ∈ Ky, fy i ≠ x := fun i hi h =>
        (mem_filter.mp (mem_inter.mp (hfym i hi)).2).2.2 tx htxT ⟨hytx, h ▸ hxtx⟩
      have hN2 : Compat7 T c N2 := compat7_addStar hT hN1 hfxinj
        (fun i hi => mem_pNbr_x hx htxT hxtx (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).2)
        (fun i hi => (mem_filter.mp (mem_of_mem_erase (hF5sub (hKxF5 hi)))).2)
        (fun i hi => (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).1)
        (fun i _ => by
          rw [usedV_addStar]; split_ifs with hKy
          · simp [usedV, hyx.symm, (hfy_ne_x i hKy).symm]
          · simp [usedV])
        (fun i hi => by
          rw [usedV_addStar]; split_ifs with hKy
          · have hnotu := (mem_sdiff.mp (hfxm i hi)).2
            simp only [used, if_pos hKy, mem_singleton] at hnotu
            simp [usedV, hfx_ne_y i hi, hnotu]
          · simp [usedV])
        (fun i hi => by
          apply not_mem_usedEdges_of_not_usedV
          intro j hj
          dsimp only [N1, addStar] at hj
          split_ifs at hj with hjK
          · rcases mem_insert.mp hj with heq | hmt
            · have hx_in : x ∈ ({y, fy j} : Blk) := heq ▸ mem_insert_self x _
              rcases mem_insert.mp hx_in with h1 | h2
              · exact hyx h1.symm
              · exact hfy_ne_x j hjK (mem_singleton.mp h2).symm
            · exact notMem_empty _ hmt
          · exact notMem_empty _ hj)
      refine recovery_of_compat7 hT hx huniq hc hN2 ?_ ?_
      · have hdx := degN_addStar_u N1 hfxinj (fun i hi => (hfx_ne_x i hi).symm) (fun i hi => by
          apply not_mem_usedEdges_of_not_usedV; intro j hj
          dsimp only [N1, addStar] at hj; split_ifs at hj with hjK
          · rcases mem_insert.mp hj with heq | hmt
            · have hx_in : x ∈ ({y, fy j} : Blk) := heq ▸ mem_insert_self x _
              rcases mem_insert.mp hx_in with h1 | h2
              · exact hyx h1.symm
              · exact hfy_ne_x j hjK (mem_singleton.mp h2).symm
            · exact notMem_empty _ hmt
          · exact notMem_empty _ hj)
        rw [hdx, hKxc]; omega
      · intro z hz
        rw [hR_only z hz]
        have hdy1 : 3 ≤ degN N1 y := by
          rw [degN_addStar_u _ hfyinj (fun i hi => (mem_filter.mp (mem_inter.mp (hfym i hi)).2).2.1.symm)
            (fun _ _ => by simp [usedEdges]), hKyc]; omega
        exact hdy1.trans (degN_addStar_le N1 x Kx fx y)
    -- Subcase 1b: y ∉ tx!
    · have hy_px : y ∈ pNbr T x := mem_pNbr_x hx htxT hxtx hytx
      -- Pick c1 ∈ freeC c x ∩ freeC c y, preferring γ0 if γ0 ∈ freeC c x ∩ freeC c y!
      have hcap_ge4 : 4 ≤ (freeC c x ∩ freeC c y).card := by
        have := card_union_add_card_inter (freeC c x) (freeC c y)
        have hle7 : (freeC c x ∪ freeC c y).card ≤ 7 := by
          simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (freeC c x ∪ freeC c y))
        omega
      have hex_c1 : ∃ c1 ∈ freeC c x ∩ freeC c y,
          (γ0 ∈ freeC c x ∩ freeC c y → c1 = γ0) := by
        by_cases hg : γ0 ∈ freeC c x ∩ freeC c y
        · exact ⟨γ0, hg, fun _ => rfl⟩
        · obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (freeC c x ∩ freeC c y).card)
          exact ⟨c1, hc1, fun h => (hg h).elim⟩
      obtain ⟨c1, hc1, hc1_pref⟩ := hex_c1
      have hc1x : c1 ∈ freeC c x := (mem_inter.mp hc1).1
      have hc1y : c1 ∈ freeC c y := (mem_inter.mp hc1).2
      let N1 := addEdge (fun _ => ∅) c1 x y
      have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hyx.symm hy_px
        (mem_filter.mp hc1x).2 (mem_filter.mp hc1y).2 (by simp [usedV]) (by simp [usedV]) (by simp [usedEdges])
      have hFy_ge3 : 3 ≤ (((freeC c y).erase γ0).erase c1).card := by
        by_cases h1 : γ0 ∈ freeC c y
        · have h4 : ((freeC c y).erase γ0).card = 4 := by rw [card_erase_of_mem h1, hfy5]
          by_cases h2 : c1 ∈ (freeC c y).erase γ0
          · rw [card_erase_of_mem h2, h4]
          · rw [erase_eq_of_notMem h2, h4]; omega
        · rw [erase_eq_of_notMem h1, card_erase_of_mem hc1y, hfy5]; omega
      obtain ⟨Ky, hKyFy, hKyc, fy, hfyinj, hfym⟩ := hall_y_of_paired2 hT hdy2 hFy_ge3
        (fun i hi => hbal i (mem_erase.mp (mem_of_mem_erase hi)).1)
      have hKy_nec1 : ∀ i ∈ Ky, i ≠ c1 := fun i hi => (mem_erase.mp (hKyFy hi)).1
      have hfy_nex : ∀ i ∈ Ky, fy i ≠ x := fun i hi => (mem_erase.mp (hfym i hi)).1
      let N2 := addStar N1 y Ky fy
      have hN2 : Compat7 T c N2 := compat7_addStar hT hN1 hfyinj
        (fun i hi => (mem_inter.mp (mem_erase.mp (hfym i hi)).2).2)
        (fun i hi => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (hKyFy hi)))).2)
        (fun i hi => (mem_inter.mp (mem_erase.mp (hfym i hi)).2).1)
        (fun i hi => by rw [usedV_addEdge, if_neg (hKy_nec1 i hi)]; simp [usedV])
        (fun i hi => by rw [usedV_addEdge, if_neg (hKy_nec1 i hi)]; simp [usedV])
        (fun i hi => by
          rw [usedEdges_addEdge]; rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
          intro heq
          have hx_in : x ∈ ({y, fy i} : Blk) := heq ▸ mem_insert_self x _
          rcases mem_insert.mp hx_in with h1 | h2
          · exact hyx h1.symm
          · exact hfy_nex i hi (mem_singleton.mp h2).symm)
      let B : Blk := insert y tx
      have hB4 : B.card ≤ 4 := (card_insert_le y tx).trans (by omega)
      let used : Col7 → Blk := fun i => if i ∈ Ky then {fy i} else ∅
      have hmax1 : ∀ i : Col7, (used i).card ≤ 1 := fun i => by dsimp [used]; split_ifs <;> simp
      have hsum2 : ∀ F : Finset Col7, ∑ i ∈ F, (used i).card ≤ 2 := fun F => by
        calc
          ∑ i ∈ F, (used i).card ≤ ∑ i ∈ (univ : Finset Col7), (used i).card :=
            sum_le_sum_of_subset (subset_univ F)
          _ = ∑ i ∈ Ky, 1 := by
            have heq : (univ.filter fun i => i ∈ Ky) = Ky := by ext i; simp
            rw [← heq, sum_filter]
            refine sum_congr rfl fun i _ => ?_
            dsimp only [used]; split_ifs <;> simp
          _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hKyc]
      -- Now x needs 3 edges in F' = ((freeC c x).erase γ0).erase c1 (card 5 if c1 = γ0 or γ0 ∉ freeC c x, else card 4)!
      let F' : Finset Col7 := ((freeC c x).erase γ0).erase c1
      have hKx_ex : ∃ (Kx : Finset Col7), Kx ⊆ F' ∧ Kx.card = 3 ∧
          ∃ fx : Col7 → Pt, Set.InjOn fx (Kx : Set Col7) ∧
            ∀ i ∈ Kx, fx i ∈ (uncV c i \ B) \ used i := by
        by_cases hF5 : F'.card = 5
        · exact step4_hall_x hT (by omega : 1 ≤ 1) (by omega : 1 ≤ 3) hF5
            (fun i hi => hbal i (mem_erase.mp (mem_of_mem_erase hi)).1)
            (by omega : B.card ≤ 3 + 1) used ((hsum2 F').trans (by decide))
        · have hF4 : F'.card = 4 := by
            by_cases hg : γ0 ∈ freeC c x
            · have h5 : ((freeC c x).erase γ0).card = 5 := by rw [card_erase_of_mem hg, hfx6]
              by_cases hc : c1 ∈ (freeC c x).erase γ0
              · rw [show F' = ((freeC c x).erase γ0).erase c1 from rfl, card_erase_of_mem hc, h5]
              · rw [show F' = ((freeC c x).erase γ0).erase c1 from rfl, erase_eq_of_notMem hc, h5] at hF5
                exact (hF5 rfl).elim
            · rw [show F' = ((freeC c x).erase γ0).erase c1 from rfl, erase_eq_of_notMem hg,
                card_erase_of_mem hc1x, hfx6] at hF5
              exact (hF5 rfl).elim
          exact hall_x_defect1_F4 hT hF4
            (fun i hi => hbal i (mem_erase.mp (mem_of_mem_erase hi)).1) hB4 used
            (fun i _ => hmax1 i) (hsum2 F')
      obtain ⟨Kx, hKxF', hKxc, fx, hfxinj, hfxm⟩ := hKx_ex
      have hKx_nec1 : ∀ i ∈ Kx, i ≠ c1 := fun i hi => (mem_erase.mp (hKxF' hi)).1
      have hfx_not_tx : ∀ i ∈ Kx, fx i ∉ tx := fun i hi h =>
        (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).2 (mem_insert_of_mem h)
      have hfx_ne_y : ∀ i ∈ Kx, fx i ≠ y := fun i hi h =>
        (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).2 (h ▸ mem_insert_self y tx)
      have hfx_ne_x : ∀ i ∈ Kx, fx i ≠ x := fun i hi h => hfx_not_tx i hi (h ▸ hxtx)
      let N3 := addStar N2 x Kx fx
      have hnew_x : ∀ i ∈ Kx, ({x, fx i} : Blk) ∉ usedEdges N2 := fun i hi => by
        apply not_mem_usedEdges_of_not_usedV
        intro j hj
        dsimp only [N2, addStar] at hj
        split_ifs at hj with hjK
        · rcases mem_insert.mp hj with heq | h1
          · have hx_in : x ∈ ({y, fy j} : Blk) := heq ▸ mem_insert_self x _
            rcases mem_insert.mp hx_in with h1' | h2'
            · exact hyx h1'.symm
            · exact hfy_nex j hjK (mem_singleton.mp h2').symm
          · dsimp only [N1, addEdge] at h1
            split_ifs at h1 with hjc1
            · rcases mem_insert.mp h1 with heq | hmt
              · have hy_in : y ∈ ({x, fx i} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self y)
                rcases mem_insert.mp hy_in with h1' | h2'
                · exact hyx h1'
                · exact hfx_ne_y i hi (mem_singleton.mp h2').symm
              · exact notMem_empty _ hmt
            · exact notMem_empty _ h1
        · dsimp only [N1, addEdge] at hj
          split_ifs at hj with hjc1
          · rcases mem_insert.mp hj with heq | hmt
            · have hy_in : y ∈ ({x, fx i} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self y)
              rcases mem_insert.mp hy_in with h1' | h2'
              · exact hyx h1'
              · exact hfx_ne_y i hi (mem_singleton.mp h2').symm
            · exact notMem_empty _ hmt
          · exact notMem_empty _ hj
      have hN3 : Compat7 T c N3 := compat7_addStar hT hN2 hfxinj
        (fun i hi => mem_pNbr_x hx htxT hxtx (hfx_not_tx i hi))
        (fun i hi => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (hKxF' hi)))).2)
        (fun i hi => (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).1)
        (fun i hi => by
          rw [usedV_addStar]; split_ifs with hKy
          · rw [usedV_addEdge, if_neg (hKx_nec1 i hi)]
            simp [usedV, hyx.symm, (hfy_nex i hKy).symm]
          · rw [usedV_addEdge, if_neg (hKx_nec1 i hi)]; simp [usedV])
        (fun i hi => by
          rw [usedV_addStar]; split_ifs with hKy
          · rw [usedV_addEdge, if_neg (hKx_nec1 i hi)]
            have hnotu := (mem_sdiff.mp (hfxm i hi)).2
            simp only [used, if_pos hKy, mem_singleton] at hnotu
            simp [usedV, hfx_ne_y i hi, hnotu]
          · rw [usedV_addEdge, if_neg (hKx_nec1 i hi)]; simp [usedV])
        hnew_x
      refine recovery_of_compat7 hT hx huniq hc hN3 ?_ ?_
      · have hdx1 : 1 ≤ degN N1 x := by
          have := (degN_addEdge_inc (fun _ => ∅) c1 (u := x) (v := y) (by simp [usedEdges])).1
          dsimp only [N1]; omega
        have hdx2 : 1 ≤ degN N2 x := hdx1.trans (degN_addStar_le N1 y Ky fy x)
        have hdx3 := degN_addStar_u N2 hfxinj (fun i hi => (hfx_ne_x i hi).symm) hnew_x
        dsimp only [N3]; omega
      · intro z hz
        rw [hR_only z hz]
        have hdy1 : 1 ≤ degN N1 y := by
          have := (degN_addEdge_inc (fun _ => ∅) c1 (u := x) (v := y) (by simp [usedEdges])).2
          dsimp only [N1]; omega
        have hdy2' : 3 ≤ degN N2 y := by
          have h := degN_addStar_u N1 hfyinj
            (fun i hi => (mem_filter.mp (mem_inter.mp (mem_erase.mp (hfym i hi)).2).2).2.1.symm)
            (fun i hi => by
              rw [usedEdges_addEdge]; rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
              intro heq
              have hx_in : x ∈ ({y, fy i} : Blk) := heq ▸ mem_insert_self x _
              rcases mem_insert.mp hx_in with h1 | h2
              · exact hyx h1.symm
              · exact hfy_nex i hi (mem_singleton.mp h2).symm)
          dsimp only [N2]; omega
        exact hdy2'.trans (degN_addStar_le N2 x Kx fx y)
  -- Case R.card = 2: R = {y1, y2}, both ∉ tx!
  have hR_eq2 : R.card = 2 := by omega
  obtain ⟨y1, y2, hy12, hReq⟩ := card_eq_two.mp hR_eq2
  have hy1R : y1 ∈ R := hReq ▸ by simp
  have hy2R : y2 ∈ R := hReq ▸ by simp
  have hy1x : y1 ≠ x := (mem_filter.mp hy1R).2.1
  have hy2x : y2 ≠ x := (mem_filter.mp hy2R).2.1
  have hdy1 : d T y1 = 2 := (mem_filter.mp hy1R).2.2
  have hdy2 : d T y2 = 2 := (mem_filter.mp hy2R).2.2
  have hy1_ntx : y1 ∉ tx := hRout hR_eq2 y1 hdy1 tx htxT hxtx
  have hy2_ntx : y2 ∉ tx := hRout hR_eq2 y2 hdy2 tx htxT hxtx
  have hy1_px : y1 ∈ pNbr T x := mem_pNbr_x hx htxT hxtx hy1_ntx
  have hy2_px : y2 ∈ pNbr T x := mem_pNbr_x hx htxT hxtx hy2_ntx
  have hfy1 : (freeC c y1).card = 5 := by have := card_freeC hc y1; omega
  have hfy2 : (freeC c y2).card = 5 := by have := card_freeC hc y2; omega
  have hR_only : ∀ z : Pt, d T z = 2 → z = y1 ∨ z = y2 := fun z hz => by
    have hzx : z ≠ x := fun h => by rw [h] at hz; omega
    have : z ∈ R := mem_filter.mpr ⟨mem_univ _, hzx, hz⟩
    rw [hReq] at this; simpa using this
  -- Helper: finish x from N_R where x has already matched y1 (in c1) and y2 (in c2),
  -- y1 and y2 each have deg ≥ 3, all other edges touch {y1, y2} only (not x),
  -- and in F' = ((freeC c x).erase γ0).erase c1 |>.erase c2, at most (F'.card - 1) H0-vertices are used!
  have hfinish_x : ∀ (c1 c2 : Col7) (N : Col7 → Spc),
      c1 ≠ c2 → c1 ∈ freeC c x → c2 ∈ freeC c x →
      Compat7 T c N →
      2 ≤ degN N x → 3 ≤ degN N y1 → 3 ≤ degN N y2 →
      (∀ i ∈ ((freeC c x).erase γ0).erase c1 |>.erase c2, x ∉ usedV N i) →
      (∀ e ∈ usedEdges N, x ∈ e → e = {x, y1} ∨ e = {x, y2}) →
      ∑ i ∈ (((freeC c x).erase γ0).erase c1).erase c2, (usedV N i \ (insert y1 (insert y2 tx))).card ≤
        ((((freeC c x).erase γ0).erase c1).erase c2).card - 1 →
      SaturatedRecovery T := by
    intro c1 c2 N hc12 hc1x hc2x hN hdx2 hdy1_3 hdy2_3 hxfree hxonly hE
    let F' : Finset Col7 := (((freeC c x).erase γ0).erase c1).erase c2
    let B : Blk := insert y1 (insert y2 tx)
    have hB5 : B.card ≤ 5 := (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by omega)) 1)
    let used : Col7 → Blk := fun i => usedV N i \ B
    have hKx_ex : ∃ (Kx : Finset Col7), Kx ⊆ F' ∧ Kx.card = 2 ∧
        ∃ fx : Col7 → Pt, Set.InjOn fx (Kx : Set Col7) ∧
          ∀ i ∈ Kx, fx i ∈ (uncV c i \ B) \ used i := by
      have hE' : ∑ i ∈ F', (used i).card ≤ F'.card - 1 := hE
      by_cases hF4 : F'.card = 4
      · exact step4_hall_x hT (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) hF4
          (fun i hi => hbal i (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hi))).1)
          (by omega : B.card ≤ 3 + 2) used (by omega)
      · have hF3 : F'.card = 3 := by
          have h1 : 5 ≤ ((freeC c x).erase γ0).card := by
            by_cases h : γ0 ∈ freeC c x
            · rw [card_erase_of_mem h, hfx6]
            · rw [erase_eq_of_notMem h, hfx6]; omega
          have h2 : (((freeC c x).erase γ0).erase c1).card ≤ 6 := by
            have ha := card_erase_le (a := c1) (s := (freeC c x).erase γ0)
            have hb := card_erase_le (a := γ0) (s := freeC c x); omega
          have h3 : 3 ≤ F'.card := by
            have h' : 4 ≤ (((freeC c x).erase γ0).erase c1).card := by
              by_cases h : c1 ∈ (freeC c x).erase γ0
              · rw [card_erase_of_mem h]; omega
              · rw [erase_eq_of_notMem h]; omega
            by_cases h : c2 ∈ ((freeC c x).erase γ0).erase c1
            · rw [show F' = (((freeC c x).erase γ0).erase c1).erase c2 from rfl, card_erase_of_mem h]; omega
            · rw [show F' = (((freeC c x).erase γ0).erase c1).erase c2 from rfl, erase_eq_of_notMem h]; omega
          have h4 : F'.card ≤ 4 := by
            have hle : F' ⊆ ((freeC c x).erase c1).erase c2 := fun i hi =>
              mem_erase.mpr ⟨(mem_erase.mp hi).1,
                mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hi)).1,
                  mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hi))⟩⟩
            have hc := card_le_card hle
            rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2x⟩), card_erase_of_mem hc1x, hfx6] at hc
            exact hc
          omega
        exact hall_x_defect1_F3 hT hF3
          (fun i hi => hbal i (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hi))).1)
          hB5 used (by omega)
    obtain ⟨Kx, hKxF', hKxc, fx, hfxinj, hfxm⟩ := hKx_ex
    have hfx_notB : ∀ i ∈ Kx, fx i ∉ B := fun i hi => (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).2
    have hfx_ntx : ∀ i ∈ Kx, fx i ∉ tx := fun i hi h => hfx_notB i hi (mem_insert_of_mem (mem_insert_of_mem h))
    have hfx_ne_y1 : ∀ i ∈ Kx, fx i ≠ y1 := fun i hi h => hfx_notB i hi (h ▸ mem_insert_self _ _)
    have hfx_ne_y2 : ∀ i ∈ Kx, fx i ≠ y2 := fun i hi h => hfx_notB i hi (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hfx_ne_x : ∀ i ∈ Kx, fx i ≠ x := fun i hi h => hfx_ntx i hi (h ▸ hxtx)
    have hnew : ∀ i ∈ Kx, ({x, fx i} : Blk) ∉ usedEdges N := fun i hi hm => by
      rcases hxonly _ hm (mem_insert_self x _) with heq | heq
      · have h1 : fx i ∈ ({x, y1} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp h1 with h | h
        · exact hfx_ne_x i hi h
        · exact hfx_ne_y1 i hi (mem_singleton.mp h)
      · have h1 : fx i ∈ ({x, y2} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp h1 with h | h
        · exact hfx_ne_x i hi h
        · exact hfx_ne_y2 i hi (mem_singleton.mp h)
    let N' := addStar N x Kx fx
    have hN' : Compat7 T c N' := compat7_addStar hT hN hfxinj
      (fun i hi => mem_pNbr_x hx htxT hxtx (hfx_ntx i hi))
      (fun i hi => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hKxF' hi))))).2)
      (fun i hi => (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).1)
      (fun i hi => hxfree i (hKxF' hi))
      (fun i hi hmem => (mem_sdiff.mp (hfxm i hi)).2 (mem_sdiff.mpr ⟨hmem, hfx_notB i hi⟩))
      hnew
    refine recovery_of_compat7 hT hx huniq hc hN' ?_ ?_
    · rw [degN_addStar_u N hfxinj (fun i hi => (hfx_ne_x i hi).symm) hnew, hKxc]; omega
    · intro z hz
      rcases hR_only z hz with h | h
      · rw [h]; exact hdy1_3.trans (degN_addStar_le N x Kx fx y1)
      · rw [h]; exact hdy2_3.trans (degN_addStar_le N x Kx fx y2)
  -- Now split on whether {y1, y2} ∈ P (i.e. y2 ∈ pNbr T y1)!
  by_cases h12P : y2 ∈ pNbr T y1
  · -- Subcase {y1, y2} ∈ P: pick c1 ∈ freeC c x ∩ freeC c y1, c2 ∈ freeC c x ∩ freeC c y2 (c1 ≠ c2),
    -- preferring γ0 if γ0 ∈ freeC c x ∩ (freeC c y1 ∪ freeC c y2), then match {y1, y2} in d, then 1 edge each!
    have hc12_ex : ∃ c1 ∈ freeC c x ∩ freeC c y1, ∃ c2 ∈ freeC c x ∩ freeC c y2, c1 ≠ c2 := by
      have h1 : 4 ≤ (freeC c x ∩ freeC c y1).card := by
        have := card_union_add_card_inter (freeC c x) (freeC c y1)
        have : (freeC c x ∪ freeC c y1).card ≤ 7 := by
          simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (_ : Finset Col7))
        omega
      have h2 : 4 ≤ (freeC c x ∩ freeC c y2).card := by
        have := card_union_add_card_inter (freeC c x) (freeC c y2)
        have : (freeC c x ∪ freeC c y2).card ≤ 7 := by
          simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (_ : Finset Col7))
        omega
      obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (freeC c x ∩ freeC c y1).card)
      obtain ⟨c2, hc2⟩ := card_pos.mp (show 0 < ((freeC c x ∩ freeC c y2).erase c1).card by
        have h3 : 3 ≤ ((freeC c x ∩ freeC c y2).erase c1).card := by
          by_cases h : c1 ∈ freeC c x ∩ freeC c y2
          · rw [card_erase_of_mem h]; omega
          · rw [erase_eq_of_notMem h]; omega
        omega)
      exact ⟨c1, hc1, c2, mem_of_mem_erase hc2, (mem_erase.mp hc2).1.symm⟩
    obtain ⟨c1, hc1, c2, hc2, hc12⟩ := hc12_ex
    have hc1x := (mem_inter.mp hc1).1; have hc1y := (mem_inter.mp hc1).2
    have hc2x := (mem_inter.mp hc2).1; have hc2y := (mem_inter.mp hc2).2
    -- Match {x, y1} in c1, {x, y2} in c2
    let N1 := addEdge (fun _ => ∅) c1 x y1
    have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hy1x.symm hy1_px
      (mem_filter.mp hc1x).2 (mem_filter.mp hc1y).2 (by simp [usedV]) (by simp [usedV]) (by simp [usedEdges])
    let N2 := addEdge N1 c2 x y2
    have hnew_xy2 : ({x, y2} : Blk) ∉ usedEdges N1 := by
      rw [usedEdges_addEdge]; rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
      intro heq
      have h : y2 ∈ ({x, y1} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp h with h' | h'
      · exact hy2x h'
      · exact hy12 (mem_singleton.mp h').symm
    have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hy2x.symm hy2_px
      (mem_filter.mp hc2x).2 (mem_filter.mp hc2y).2
      (by rw [usedV_addEdge, if_neg hc12.symm]; simp [usedV])
      (by rw [usedV_addEdge, if_neg hc12.symm]; simp [usedV])
      hnew_xy2
    -- Match {y1, y2} in d ∈ ((freeC c y1 ∩ freeC c y2).erase c1).erase c2, preferring γ0 if present!
    have hcap12 : 3 ≤ (freeC c y1 ∩ freeC c y2).card := by
      have := card_union_add_card_inter (freeC c y1) (freeC c y2)
      have : (freeC c y1 ∪ freeC c y2).card ≤ 7 := by
        simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (_ : Finset Col7))
      omega
    let Dpool : Finset Col7 := ((freeC c y1 ∩ freeC c y2).erase c1).erase c2
    have hDpos : 1 ≤ Dpool.card := by
      have h1 : 2 ≤ ((freeC c y1 ∩ freeC c y2).erase c1).card := by
        by_cases h : c1 ∈ freeC c y1 ∩ freeC c y2
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega
      by_cases h : c2 ∈ (freeC c y1 ∩ freeC c y2).erase c1
      · rw [show Dpool = ((freeC c y1 ∩ freeC c y2).erase c1).erase c2 from rfl, card_erase_of_mem h]; omega
      · rw [show Dpool = ((freeC c y1 ∩ freeC c y2).erase c1).erase c2 from rfl, erase_eq_of_notMem h]; omega
    have hex_d : ∃ d0 ∈ Dpool, (γ0 ∈ Dpool → d0 = γ0) := by
      by_cases hg : γ0 ∈ Dpool
      · exact ⟨γ0, hg, fun _ => rfl⟩
      · obtain ⟨d0, hd0⟩ := card_pos.mp (by omega : 0 < Dpool.card)
        exact ⟨d0, hd0, fun h => (hg h).elim⟩
    obtain ⟨d0, hd0, hd0_pref⟩ := hex_d
    have hd0_nec2 : d0 ≠ c2 := (mem_erase.mp hd0).1
    have hd0_nec1 : d0 ≠ c1 := (mem_erase.mp (mem_of_mem_erase hd0)).1
    have hd0_y1 : d0 ∈ freeC c y1 := (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hd0))).1
    have hd0_y2 : d0 ∈ freeC c y2 := (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hd0))).2
    have hnew_12 : ({y1, y2} : Blk) ∉ usedEdges N2 := by
      rw [usedEdges_addEdge, usedEdges_addEdge]
      rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
      rintro (heq | heq)
      · have hx_in : x ∈ ({y1, y2} : Blk) := heq.symm ▸ mem_insert_self x _
        rcases mem_insert.mp hx_in with h | h
        · exact hy1x h.symm
        · exact hy2x (mem_singleton.mp h).symm
      · have hx_in : x ∈ ({y1, y2} : Blk) := heq.symm ▸ mem_insert_self x _
        rcases mem_insert.mp hx_in with h | h
        · exact hy1x h.symm
        · exact hy2x (mem_singleton.mp h).symm
    let N3 := addEdge N2 d0 y1 y2
    have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hy12 h12P
      (mem_filter.mp hd0_y1).2 (mem_filter.mp hd0_y2).2
      (by rw [usedV_addEdge, if_neg hd0_nec2, usedV_addEdge, if_neg hd0_nec1]; simp [usedV])
      (by rw [usedV_addEdge, if_neg hd0_nec2, usedV_addEdge, if_neg hd0_nec1]; simp [usedV])
      hnew_12
    -- Now at least one of Fy1 = (((freeC c y1).erase c1).erase d0).erase γ0 and
    -- Fy2 = (((freeC c y2).erase c2).erase d0).erase γ0 has card = 3, and the other has card ≥ 2!
    let Fy1 : Finset Col7 := (((freeC c y1).erase c1).erase d0).erase γ0
    let Fy2 : Finset Col7 := (((freeC c y2).erase c2).erase d0).erase γ0
    have hFy1_ge2 : 2 ≤ Fy1.card := by
      have h3 : (((freeC c y1).erase c1).erase d0).card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hd0_nec1, hd0_y1⟩), card_erase_of_mem hc1y, hfy1]
      by_cases h : γ0 ∈ ((freeC c y1).erase c1).erase d0
      · rw [show Fy1 = (((freeC c y1).erase c1).erase d0).erase γ0 from rfl, card_erase_of_mem h, h3]
      · rw [show Fy1 = (((freeC c y1).erase c1).erase d0).erase γ0 from rfl, erase_eq_of_notMem h, h3]; omega
    have hFy2_ge2 : 2 ≤ Fy2.card := by
      have h3 : (((freeC c y2).erase c2).erase d0).card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hd0_nec2, hd0_y2⟩), card_erase_of_mem hc2y, hfy2]
      by_cases h : γ0 ∈ ((freeC c y2).erase c2).erase d0
      · rw [show Fy2 = (((freeC c y2).erase c2).erase d0).erase γ0 from rfl, card_erase_of_mem h, h3]
      · rw [show Fy2 = (((freeC c y2).erase c2).erase d0).erase γ0 from rfl, erase_eq_of_notMem h, h3]; omega
    have hge3_or : 3 ≤ Fy1.card ∨ 3 ≤ Fy2.card := by
      by_cases h1 : γ0 ∈ ((freeC c y1).erase c1).erase d0
      · by_cases h2 : γ0 ∈ ((freeC c y2).erase c2).erase d0
        · -- Then γ0 ∈ Dpool, so d0 = γ0, contradiction with γ0 ∈ erase d0!
          have hgd : γ0 ∈ Dpool := mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase h2)).1,
            mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase h1)).1,
              mem_inter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase h1), mem_of_mem_erase (mem_of_mem_erase h2)⟩⟩⟩
          exact ((mem_erase.mp h1).1 (hd0_pref hgd).symm).elim
        · right
          rw [show Fy2 = (((freeC c y2).erase c2).erase d0).erase γ0 from rfl, erase_eq_of_notMem h2,
            card_erase_of_mem (mem_erase.mpr ⟨hd0_nec2, hd0_y2⟩), card_erase_of_mem hc2y, hfy2]
      · left
        rw [show Fy1 = (((freeC c y1).erase c1).erase d0).erase γ0 from rfl, erase_eq_of_notMem h1,
          card_erase_of_mem (mem_erase.mpr ⟨hd0_nec1, hd0_y1⟩), card_erase_of_mem hc1y, hfy1]
    -- Helper: pick one edge (i1, h1) for y1 in Fy1 and (i2, h2) for y2 in Fy2 with i1 ≠ i2!
    let B1 : Blk := insert x (insert y2 (univ \ pNbr T y1))
    let B2 : Blk := insert x (insert y1 (univ \ pNbr T y2))
    have hB1_7 : B1.card ≤ 7 := (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by rw [card_compl_pNbr_deg2 hT hdy1])) 1)
    have hB2_7 : B2.card ≤ 7 := (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by rw [card_compl_pNbr_deg2 hT hdy2])) 1)
    have hex_pair : ∃ i1 ∈ Fy1, ∃ h1 ∈ uncV c i1 \ B1,
        ∃ i2 ∈ Fy2, ∃ h2 ∈ uncV c i2 \ B2, i1 ≠ i2 := by
      rcases hge3_or with h3 | h3
      · obtain ⟨i2, hi2, h2, hh2, _⟩ := exists_one_of_two_paired hT hFy2_ge2
          (fun i hi => hbal i (mem_erase.mp hi).1) hB2_7
        obtain ⟨i1, hi1, hi12, h1, hh1, _⟩ := exists_avoid_pair_of_three_paired hT h3
          (fun i hi => hbal i (mem_erase.mp hi).1) hB1_7 i2
        exact ⟨i1, hi1, h1, hh1, i2, hi2, h2, hh2, hi12⟩
      · obtain ⟨i1, hi1, h1, hh1, _⟩ := exists_one_of_two_paired hT hFy1_ge2
          (fun i hi => hbal i (mem_erase.mp hi).1) hB1_7
        obtain ⟨i2, hi2, hi21, h2, hh2, _⟩ := exists_avoid_pair_of_three_paired hT h3
          (fun i hi => hbal i (mem_erase.mp hi).1) hB2_7 i1
        exact ⟨i1, hi1, h1, hh1, i2, hi2, h2, hh2, hi21.symm⟩
    obtain ⟨i1, hi1, h1, hh1, i2, hi2, h2, hh2, hi12⟩ := hex_pair
    -- Note i1 might equal c2 (if c2 ∈ Fy1) and i2 might equal c1 (if c1 ∈ Fy2)!
    -- That's completely fine because {x, y2} in c2 uses {x, y2} which are BOTH excluded from {y1, h1} (since x, y2 ∈ B1)!
    have hh1_p : h1 ∈ pNbr T y1 := by
      by_contra hn; exact (mem_sdiff.mp hh1).2 (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hn⟩)))
    have hh2_p : h2 ∈ pNbr T y2 := by
      by_contra hn; exact (mem_sdiff.mp hh2).2 (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hn⟩)))
    have hh1_nex : h1 ≠ x := fun h => (mem_sdiff.mp hh1).2 (h ▸ mem_insert_self _ _)
    have hh1_ney2 : h1 ≠ y2 := fun h => (mem_sdiff.mp hh1).2 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hh1_ney1 : h1 ≠ y1 := (mem_filter.mp hh1_p).2.1
    have hh2_nex : h2 ≠ x := fun h => (mem_sdiff.mp hh2).2 (h ▸ mem_insert_self _ _)
    have hh2_ney1 : h2 ≠ y1 := fun h => (mem_sdiff.mp hh2).2 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hh2_ney2 : h2 ≠ y2 := (mem_filter.mp hh2_p).2.1
    have hi1_nec1 : i1 ≠ c1 := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hi1))).1
    have hi1_ned0 : i1 ≠ d0 := (mem_erase.mp (mem_of_mem_erase hi1)).1
    have hi2_nec2 : i2 ≠ c2 := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hi2))).1
    have hi2_ned0 : i2 ≠ d0 := (mem_erase.mp (mem_of_mem_erase hi2)).1
    have hnew_1 : ({y1, h1} : Blk) ∉ usedEdges N3 := by
      rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]
      rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
      rintro (heq | heq | heq)
      · have : y2 ∈ ({y1, h1} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp this with h | h
        · exact hy12 h.symm
        · exact hh1_ney2 (mem_singleton.mp h).symm
      · have : x ∈ ({y1, h1} : Blk) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h | h
        · exact hy1x h.symm
        · exact hh1_nex (mem_singleton.mp h).symm
      · have : x ∈ ({y1, h1} : Blk) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h | h
        · exact hy1x h.symm
        · exact hh1_nex (mem_singleton.mp h).symm
    let N4 := addEdge N3 i1 y1 h1
    have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hh1_ney1.symm hh1_p
      (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hi1)))).2
      (mem_sdiff.mp hh1).1
      (by rw [usedV_addEdge, if_neg hi1_ned0, usedV_addEdge]; split_ifs
          · rw [usedV_addEdge, if_neg hi1_nec1]; simp [usedV, hy1x, hy12]
          · rw [usedV_addEdge, if_neg hi1_nec1]; simp [usedV])
      (by rw [usedV_addEdge, if_neg hi1_ned0, usedV_addEdge]; split_ifs
          · rw [usedV_addEdge, if_neg hi1_nec1]; simp [usedV, hh1_nex, hh1_ney2]
          · rw [usedV_addEdge, if_neg hi1_nec1]; simp [usedV])
      hnew_1
    have hnew_2 : ({y2, h2} : Blk) ∉ usedEdges N4 := by
      rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]
      rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
      rintro (heq | heq | heq | heq)
      · have : y1 ∈ ({y2, h2} : Blk) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h | h
        · exact hy12 h
        · exact hh2_ney1 (mem_singleton.mp h).symm
      · have : y1 ∈ ({y2, h2} : Blk) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h | h
        · exact hy12 h
        · exact hh2_ney1 (mem_singleton.mp h).symm
      · have : x ∈ ({y2, h2} : Blk) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h | h
        · exact hy2x h.symm
        · exact hh2_nex (mem_singleton.mp h).symm
      · have : x ∈ ({y2, h2} : Blk) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h | h
        · exact hy2x h.symm
        · exact hh2_nex (mem_singleton.mp h).symm
    let N5 := addEdge N4 i2 y2 h2
    have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hh2_ney2.symm hh2_p
      (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hi2)))).2
      (mem_sdiff.mp hh2).1
      (by rw [usedV_addEdge, if_neg hi12.symm, usedV_addEdge, if_neg hi2_ned0, usedV_addEdge, if_neg hi2_nec2, usedV_addEdge]
          split_ifs <;> simp [usedV, hy2x, hy12.symm])
      (by rw [usedV_addEdge, if_neg hi12.symm, usedV_addEdge, if_neg hi2_ned0, usedV_addEdge, if_neg hi2_nec2, usedV_addEdge]
          split_ifs <;> simp [usedV, hh2_nex, hh2_ney1])
      hnew_2
    apply hfinish_x c1 c2 N5 hc12 hc1x hc2x hN5
    · have h1' := (degN_addEdge_inc (fun _ => ∅) c1 (u := x) (v := y1) (by simp [usedEdges])).1
      have h2' := (degN_addEdge_inc N1 c2 hnew_xy2).1
      have h3' := degN_addEdge_le N2 d0 y1 y2 x
      have h4' := degN_addEdge_le N3 i1 y1 h1 x
      have h5' := degN_addEdge_le N4 i2 y2 h2 x
      dsimp only [N1, N2, N3, N4, N5] at *; omega
    · have h1' := (degN_addEdge_inc (fun _ => ∅) c1 (u := x) (v := y1) (by simp [usedEdges])).2
      have h2' := degN_addEdge_le N1 c2 x y2 y1
      have h3' := (degN_addEdge_inc N2 d0 hnew_12).1
      have h4' := (degN_addEdge_inc N3 i1 hnew_1).1
      have h5' := degN_addEdge_le N4 i2 y2 h2 y1
      dsimp only [N1, N2, N3, N4, N5] at *; omega
    · have h1' := degN_addEdge_le (fun _ => ∅) c1 x y1 y2
      have h2' := (degN_addEdge_inc N1 c2 hnew_xy2).2
      have h3' := (degN_addEdge_inc N2 d0 hnew_12).2
      have h4' := degN_addEdge_le N3 i1 y1 h1 y2
      have h5' := (degN_addEdge_inc N4 i2 hnew_2).1
      dsimp only [N1, N2, N3, N4, N5] at *; omega
    · intro i hi
      have hic2 : i ≠ c2 := (mem_erase.mp hi).1
      have hic1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi)).1
      rw [usedV_addEdge]; split_ifs
      · rw [usedV_addEdge]; split_ifs
        · rw [usedV_addEdge]; split_ifs
          · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hy1x.symm, hy2x.symm, hh1_nex.symm, hh2_nex.symm]
          · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hy1x.symm, hy2x.symm, hh1_nex.symm, hh2_nex.symm]
        · rw [usedV_addEdge]; split_ifs
          · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hy1x.symm, hy2x.symm, hh2_nex.symm]
          · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hy2x.symm, hh2_nex.symm]
      · rw [usedV_addEdge]; split_ifs
        · rw [usedV_addEdge]; split_ifs
          · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hy1x.symm, hy2x.symm, hh1_nex.symm]
          · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hy1x.symm, hh1_nex.symm]
        · rw [usedV_addEdge]; split_ifs
          · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hy1x.symm, hy2x.symm]
          · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV]
    · intro e he hxe
      rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge] at he
      rw [usedEdges_empty] at he; simp only [mem_insert, notMem_empty, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rcases mem_insert.mp hxe with h | h; exact (hy2x h.symm).elim; exact (hh2_nex (mem_singleton.mp h).symm).elim
      · rcases mem_insert.mp hxe with h | h; exact (hy1x h.symm).elim; exact (hh1_nex (mem_singleton.mp h).symm).elim
      · rcases mem_insert.mp hxe with h | h; exact (hy1x h.symm).elim; exact (hy2x (mem_singleton.mp h).symm).elim
      · exact Or.inr rfl
      · exact Or.inl rfl
    · -- Sum of |(usedV N5 i) \ B| over F' is at most 2 ≤ F'.card - 1 (since F'.card ≥ 3)!
      let F' := (((freeC c x).erase γ0).erase c1).erase c2
      have hF'3 : 3 ≤ F'.card := by
        have h1 : 5 ≤ ((freeC c x).erase γ0).card := by
          by_cases h : γ0 ∈ freeC c x
          · rw [card_erase_of_mem h, hfx6]
          · rw [erase_eq_of_notMem h, hfx6]; omega
        have h2 : 4 ≤ (((freeC c x).erase γ0).erase c1).card := by
          by_cases h : c1 ∈ (freeC c x).erase γ0
          · rw [card_erase_of_mem h]; omega
          · rw [erase_eq_of_notMem h]; omega
        by_cases h : c2 ∈ ((freeC c x).erase γ0).erase c1
        · rw [show F' = (((freeC c x).erase γ0).erase c1).erase c2 from rfl, card_erase_of_mem h]; omega
        · rw [show F' = (((freeC c x).erase γ0).erase c1).erase c2 from rfl, erase_eq_of_notMem h]; omega
      have hbound_i : ∀ i ∈ F', (usedV N5 i \ insert y1 (insert y2 tx)).card ≤
          (if i = i1 then 1 else 0) + (if i = i2 then 1 else 0) := by
        intro i hi
        have hic2 : i ≠ c2 := (mem_erase.mp hi).1
        have hic1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi)).1
        have hsub : usedV N5 i \ insert y1 (insert y2 tx) ⊆
            (if i = i1 then {h1} else ∅) ∪ (if i = i2 then {h2} else ∅) := by
          intro v hv
          obtain ⟨hvN, hvB⟩ := mem_sdiff.mp hv
          have hvy1 : v ≠ y1 := fun h => hvB (h ▸ mem_insert_self _ _)
          have hvy2 : v ≠ y2 := fun h => hvB (h ▸ mem_insert_of_mem (mem_insert_self _ _))
          rw [usedV_addEdge] at hvN; split_ifs at hvN with hi2'
          · rcases mem_insert.mp hvN with rfl | hvN
            · exact (hvy2 rfl).elim
            · rcases mem_insert.mp hvN with rfl | hvN
              · exact mem_union_right _ (by simp [hi2'])
              · rw [usedV_addEdge, if_neg (hi2' ▸ hi12.symm), usedV_addEdge] at hvN
                split_ifs at hvN
                · rcases mem_insert.mp hvN with rfl | hvN; exact (hvy1 rfl).elim
                  rcases mem_insert.mp hvN with rfl | hvN; exact (hvy2 rfl).elim
                  rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN; simp [usedV] at hvN
                · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN; simp [usedV] at hvN
          · rw [usedV_addEdge] at hvN; split_ifs at hvN with hi1'
            · rcases mem_insert.mp hvN with rfl | hvN
              · exact (hvy1 rfl).elim
              · rcases mem_insert.mp hvN with rfl | hvN
                · exact mem_union_left _ (by simp [hi1'])
                · rw [usedV_addEdge, if_neg (hi1' ▸ hi1_ned0), usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN
                  simp [usedV] at hvN
            · rw [usedV_addEdge] at hvN; split_ifs at hvN
              · rcases mem_insert.mp hvN with rfl | hvN; exact (hvy1 rfl).elim
                rcases mem_insert.mp hvN with rfl | hvN; exact (hvy2 rfl).elim
                rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN; simp [usedV] at hvN
              · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN; simp [usedV] at hvN
        have hc := (card_le_card hsub).trans (card_union_le _ _)
        split_ifs at hc ⊢ <;> simp at hc ⊢ <;> omega
      have hsum : ∑ i ∈ F', (usedV N5 i \ insert y1 (insert y2 tx)).card ≤ 2 := by
        calc
          ∑ i ∈ F', (usedV N5 i \ insert y1 (insert y2 tx)).card
              ≤ ∑ i ∈ F', ((if i = i1 then 1 else 0) + (if i = i2 then 1 else 0)) := sum_le_sum hbound_i
          _ = (∑ i ∈ F', if i = i1 then 1 else 0) + (∑ i ∈ F', if i = i2 then 1 else 0) := sum_add_distrib
          _ ≤ 1 + 1 := Nat.add_le_add
              (by rw [sum_ite_eq']; split_ifs <;> omega)
              (by rw [sum_ite_eq']; split_ifs <;> omega)
      change ∑ i ∈ F', (usedV N5 i \ insert y1 (insert y2 tx)).card ≤ F'.card - 1; omega
  -- Subcase {y1, y2} ∉ P!
  · -- First notice y1, y2 share a triple, so |(freeC c y1 ∩ freeC c y2)| ≥ 4,
    -- hence |((freeC c x ∩ freeC c y1 ∩ freeC c y2).erase γ0)| ≥ 2 (or ≥ 3 when γ0 ∉ freeC c y1 ∩ freeC c y2)!
    have hshare : ∃ t ∈ T, y1 ∈ t ∧ y2 ∈ t := by
      by_contra! hmiss
      exact h12P (mem_filter.mpr ⟨mem_univ _, hy12.symm, fun t ht ⟨h1, h2⟩ => hmiss t ht h1 h2⟩)
    obtain ⟨t12, ht12T, hy1_t12, hy2_t12⟩ := hshare
    have hc12_not1 : c ⟨t12, ht12T⟩ ∉ freeC c y1 := fun h =>
      mem_uncV.mp (mem_filter.mp h).2 ⟨t12, ht12T⟩ rfl hy1_t12
    have hc12_not2 : c ⟨t12, ht12T⟩ ∉ freeC c y2 := fun h =>
      mem_uncV.mp (mem_filter.mp h).2 ⟨t12, ht12T⟩ rfl hy2_t12
    have hcap12_ge4 : 4 ≤ (freeC c y1 ∩ freeC c y2).card := by
      have hsub : freeC c y1 ∪ freeC c y2 ⊆ univ.erase (c ⟨t12, ht12T⟩) := fun i hi =>
        mem_erase.mpr ⟨fun h => by
          rcases mem_union.mp hi with h1 | h2
          · exact hc12_not1 (h ▸ h1)
          · exact hc12_not2 (h ▸ h2), mem_univ _⟩
      have hu6 : (freeC c y1 ∪ freeC c y2).card ≤ 6 := by
        have := card_le_card hsub; rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      have := card_union_add_card_inter (freeC c y1) (freeC c y2)
      omega
    let Cpool : Finset Col7 := (freeC c x ∩ freeC c y1 ∩ freeC c y2).erase γ0
    have hCpool_ge2 : 2 ≤ Cpool.card := by
      have h3 : 3 ≤ (freeC c x ∩ (freeC c y1 ∩ freeC c y2)).card := by
        have := card_union_add_card_inter (freeC c x) (freeC c y1 ∩ freeC c y2)
        have : (freeC c x ∪ (freeC c y1 ∩ freeC c y2)).card ≤ 7 := by
          simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (_ : Finset Col7))
        omega
      have heq : freeC c x ∩ freeC c y1 ∩ freeC c y2 = freeC c x ∩ (freeC c y1 ∩ freeC c y2) := inter_assoc _ _ _
      by_cases hg : γ0 ∈ freeC c x ∩ freeC c y1 ∩ freeC c y2
      · rw [show Cpool = (freeC c x ∩ freeC c y1 ∩ freeC c y2).erase γ0 from rfl, card_erase_of_mem hg, heq]; omega
      · rw [show Cpool = (freeC c x ∩ freeC c y1 ∩ freeC c y2).erase γ0 from rfl, erase_eq_of_notMem hg, heq]; omega
    let B1 : Blk := insert x (univ \ pNbr T y1)
    let B2 : Blk := insert x (univ \ pNbr T y2)
    have hB1_6 : B1.card ≤ 6 := (card_insert_le _ _).trans (by rw [card_compl_pNbr_deg2 hT hdy1])
    have hB2_6 : B2.card ≤ 6 := (card_insert_le _ _).trans (by rw [card_compl_pNbr_deg2 hT hdy2])
    -- Split on whether γ0 ∈ freeC c x ∧ γ0 ∉ freeC c y1 ∧ γ0 ∉ freeC c y2!
    by_cases hcaseB : γ0 ∈ freeC c x ∧ γ0 ∉ freeC c y1 ∧ γ0 ∉ freeC c y2
    · -- Case 2b: ALL 5 colors of freeC c y1 and ALL 5 of freeC c y2 are paired, and Cpool.card ≥ 3!
      have hCpool_ge3 : 3 ≤ Cpool.card := by
        have h3 : 3 ≤ (freeC c x ∩ (freeC c y1 ∩ freeC c y2)).card := by
          have := card_union_add_card_inter (freeC c x) (freeC c y1 ∩ freeC c y2)
          have : (freeC c x ∪ (freeC c y1 ∩ freeC c y2)).card ≤ 7 := by
            simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (_ : Finset Col7))
          omega
        have hng : γ0 ∉ freeC c x ∩ freeC c y1 ∩ freeC c y2 := fun h => hcaseB.2.1 (mem_inter.mp (mem_inter.mp h).1).2
        rw [show Cpool = (freeC c x ∩ freeC c y1 ∩ freeC c y2).erase γ0 from rfl, erase_eq_of_notMem hng, inter_assoc]
        exact h3
      obtain ⟨c1, hc1, c2, hc2, hc12, ⟨g1, hg1⟩, ⟨g2, hg2⟩⟩ := exists_two_good_colors_of_ge3 hT hCpool_ge3
        (fun i hi => hbal i (mem_erase.mp hi).1) hB1_6 hB2_6
      have hc1x : c1 ∈ freeC c x := (mem_inter.mp (mem_inter.mp (mem_of_mem_erase hc1)).1).1
      have hc1y1 : c1 ∈ freeC c y1 := (mem_inter.mp (mem_inter.mp (mem_of_mem_erase hc1)).1).2
      have hc1y2 : c1 ∈ freeC c y2 := (mem_inter.mp (mem_of_mem_erase hc1)).2
      have hc2x : c2 ∈ freeC c x := (mem_inter.mp (mem_inter.mp (mem_of_mem_erase hc2)).1).1
      have hc2y1 : c2 ∈ freeC c y1 := (mem_inter.mp (mem_inter.mp (mem_of_mem_erase hc2)).1).2
      have hc2y2 : c2 ∈ freeC c y2 := (mem_inter.mp (mem_of_mem_erase hc2)).2
      -- Match {x, y1} in c1, {x, y2} in c2, {y1, g1} in c2, {y2, g2} in c1!
      have hg1_p : g1 ∈ pNbr T y1 := by
        by_contra hn; exact (mem_sdiff.mp hg1).2 (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hn⟩))
      have hg2_p : g2 ∈ pNbr T y2 := by
        by_contra hn; exact (mem_sdiff.mp hg2).2 (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hn⟩))
      have hg1_nex : g1 ≠ x := fun h => (mem_sdiff.mp hg1).2 (h ▸ mem_insert_self _ _)
      have hg2_nex : g2 ≠ x := fun h => (mem_sdiff.mp hg2).2 (h ▸ mem_insert_self _ _)
      have hg1_ney1 : g1 ≠ y1 := (mem_filter.mp hg1_p).2.1
      have hg2_ney2 : g2 ≠ y2 := (mem_filter.mp hg2_p).2.1
      have hg1_ney2 : g1 ≠ y2 := fun h => h12P (h ▸ hg1_p)
      have hg2_ney1 : g2 ≠ y1 := fun h => h12P (pNbr_symm (h ▸ hg2_p))
      let N1 := addEdge (fun _ => ∅) c1 x y1
      have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hy1x.symm hy1_px
        (mem_filter.mp hc1x).2 (mem_filter.mp hc1y1).2 (by simp [usedV]) (by simp [usedV]) (by simp [usedEdges])
      have hnew_xy2 : ({x, y2} : Blk) ∉ usedEdges N1 := by
        rw [usedEdges_addEdge]; rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
        intro heq; have h : y2 ∈ ({x, y1} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp h with h' | h'; exact hy2x h'; exact hy12 (mem_singleton.mp h').symm
      let N2 := addEdge N1 c2 x y2
      have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hy2x.symm hy2_px
        (mem_filter.mp hc2x).2 (mem_filter.mp hc2y2).2
        (by rw [usedV_addEdge, if_neg hc12.symm]; simp [usedV])
        (by rw [usedV_addEdge, if_neg hc12.symm]; simp [usedV]) hnew_xy2
      have hnew_g1 : ({y1, g1} : Blk) ∉ usedEdges N2 := by
        rw [usedEdges_addEdge, usedEdges_addEdge]; rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
        rintro (heq | heq) <;> {
          have : x ∈ ({y1, g1} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy1x h.symm; exact hg1_nex (mem_singleton.mp h).symm
        }
      let N3 := addEdge N2 c2 y1 g1
      have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hg1_ney1.symm hg1_p
        (mem_filter.mp hc2y1).2 (mem_sdiff.mp hg1).1
        (by rw [usedV_addEdge, if_pos rfl, usedV_addEdge, if_neg hc12.symm]; simp [usedV, hy1x, hy12])
        (by rw [usedV_addEdge, if_pos rfl, usedV_addEdge, if_neg hc12.symm]; simp [usedV, hg1_nex, hg1_ney2])
        hnew_g1
      have hnew_g2 : ({y2, g2} : Blk) ∉ usedEdges N3 := by
        rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]
        rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
        rintro (heq | heq | heq)
        · have : y1 ∈ ({y2, g2} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy12 h; exact hg2_ney1 (mem_singleton.mp h).symm
        · have : x ∈ ({y2, g2} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy2x h.symm; exact hg2_nex (mem_singleton.mp h).symm
        · have : x ∈ ({y2, g2} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy2x h.symm; exact hg2_nex (mem_singleton.mp h).symm
      let N4 := addEdge N3 c1 y2 g2
      have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hg2_ney2.symm hg2_p
        (mem_filter.mp hc1y2).2 (mem_sdiff.mp hg2).1
        (by rw [usedV_addEdge, if_neg hc12, usedV_addEdge, if_neg hc12, usedV_addEdge, if_pos rfl]; simp [usedV, hy2x, hy12.symm])
        (by rw [usedV_addEdge, if_neg hc12, usedV_addEdge, if_neg hc12, usedV_addEdge, if_pos rfl]; simp [usedV, hg2_nex, hg2_ney1])
        hnew_g2
      -- Now y1 needs 1 edge (avoiding g1) in Fy1 = ((freeC c y1).erase c1).erase c2 (card 3, all paired!),
      -- and y2 needs 1 edge (avoiding g2) in Fy2 = ((freeC c y2).erase c1).erase c2 (card 3, all paired!)!
      let Fy1 : Finset Col7 := ((freeC c y1).erase c1).erase c2
      let Fy2 : Finset Col7 := ((freeC c y2).erase c1).erase c2
      have hFy1_3 : Fy1.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2y1⟩), card_erase_of_mem hc1y1, hfy1]
      have hFy2_3 : Fy2.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2y2⟩), card_erase_of_mem hc1y2, hfy2]
      have hB1'_7 : (insert g1 B1).card ≤ 7 := (card_insert_le _ _).trans (by omega)
      have hB2'_7 : (insert g2 B2).card ≤ 7 := (card_insert_le _ _).trans (by omega)
      obtain ⟨i2, hi2, h2, hh2, _⟩ := exists_one_of_two_paired hT (by omega : 2 ≤ Fy2.card)
        (fun i hi => hbal i fun h => hcaseB.2.2 (h ▸ mem_of_mem_erase (mem_of_mem_erase hi))) hB2'_7
      obtain ⟨i1, hi1, hi12, h1, hh1, _⟩ := exists_avoid_pair_of_three_paired hT (by omega : 3 ≤ Fy1.card)
        (fun i hi => hbal i fun h => hcaseB.2.1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hi))) hB1'_7 i2
      have hi1_nec2 : i1 ≠ c2 := (mem_erase.mp hi1).1
      have hi1_nec1 : i1 ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi1)).1
      have hi2_nec2 : i2 ≠ c2 := (mem_erase.mp hi2).1
      have hi2_nec1 : i2 ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi2)).1
      have hh1_neg1 : h1 ≠ g1 := fun h => (mem_sdiff.mp hh1).2 (h ▸ mem_insert_self _ _)
      have hh1_nex : h1 ≠ x := fun h => (mem_sdiff.mp hh1).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
      have hh1_p : h1 ∈ pNbr T y1 := by
        by_contra hn; exact (mem_sdiff.mp hh1).2 (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hn⟩)))
      have hh1_ney1 : h1 ≠ y1 := (mem_filter.mp hh1_p).2.1
      have hh1_ney2 : h1 ≠ y2 := fun h => h12P (h ▸ hh1_p)
      have hh2_neg2 : h2 ≠ g2 := fun h => (mem_sdiff.mp hh2).2 (h ▸ mem_insert_self _ _)
      have hh2_nex : h2 ≠ x := fun h => (mem_sdiff.mp hh2).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
      have hh2_p : h2 ∈ pNbr T y2 := by
        by_contra hn; exact (mem_sdiff.mp hh2).2 (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hn⟩)))
      have hh2_ney2 : h2 ≠ y2 := (mem_filter.mp hh2_p).2.1
      have hh2_ney1 : h2 ≠ y1 := fun h => h12P (pNbr_symm (h ▸ hh2_p))
      have hnew_h1 : ({y1, h1} : Blk) ∉ usedEdges N4 := by
        rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]
        rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
        rintro (heq | heq | heq | heq)
        · have : y2 ∈ ({y1, h1} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy12 h.symm; exact hh1_ney2 (mem_singleton.mp h).symm
        · have : g1 ∈ ({y1, h1} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp this with h | h; exact hg1_ney1 h; exact hh1_neg1 (mem_singleton.mp h).symm
        · have : x ∈ ({y1, h1} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy1x h.symm; exact hh1_nex (mem_singleton.mp h).symm
        · have : x ∈ ({y1, h1} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy1x h.symm; exact hh1_nex (mem_singleton.mp h).symm
      let N5 := addEdge N4 i1 y1 h1
      have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hh1_ney1.symm hh1_p
        (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hi1))).2 (mem_sdiff.mp hh1).1
        (by rw [usedV_addEdge, if_neg hi1_nec1, usedV_addEdge, if_neg hi1_nec2, usedV_addEdge, if_neg hi1_nec2, usedV_addEdge, if_neg hi1_nec1]; simp [usedV])
        (by rw [usedV_addEdge, if_neg hi1_nec1, usedV_addEdge, if_neg hi1_nec2, usedV_addEdge, if_neg hi1_nec2, usedV_addEdge, if_neg hi1_nec1]; simp [usedV])
        hnew_h1
      have hnew_h2 : ({y2, h2} : Blk) ∉ usedEdges N5 := by
        rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]
        rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
        rintro (heq | heq | heq | heq | heq)
        · have : y1 ∈ ({y2, h2} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy12 h; exact hh2_ney1 (mem_singleton.mp h).symm
        · have : g2 ∈ ({y2, h2} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp this with h | h; exact hg2_ney2 h; exact hh2_neg2 (mem_singleton.mp h).symm
        · have : y1 ∈ ({y2, h2} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy12 h; exact hh2_ney1 (mem_singleton.mp h).symm
        · have : x ∈ ({y2, h2} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy2x h.symm; exact hh2_nex (mem_singleton.mp h).symm
        · have : x ∈ ({y2, h2} : Blk) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h | h; exact hy2x h.symm; exact hh2_nex (mem_singleton.mp h).symm
      let N6 := addEdge N5 i2 y2 h2
      have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hh2_ney2.symm hh2_p
        (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hi2))).2 (mem_sdiff.mp hh2).1
        (by rw [usedV_addEdge, if_neg hi12.symm, usedV_addEdge, if_neg hi2_nec1, usedV_addEdge, if_neg hi2_nec2, usedV_addEdge, if_neg hi2_nec2, usedV_addEdge, if_neg hi2_nec1]; simp [usedV])
        (by rw [usedV_addEdge, if_neg hi12.symm, usedV_addEdge, if_neg hi2_nec1, usedV_addEdge, if_neg hi2_nec2, usedV_addEdge, if_neg hi2_nec2, usedV_addEdge, if_neg hi2_nec1]; simp [usedV])
        hnew_h2
      apply hfinish_x c1 c2 N6 hc12 hc1x hc2x hN6
      · have h1' := (degN_addEdge_inc (fun _ => ∅) c1 (u := x) (v := y1) (by simp [usedEdges])).1
        have h2' := (degN_addEdge_inc N1 c2 hnew_xy2).1
        have h3' := degN_addEdge_le N2 c2 y1 g1 x
        have h4' := degN_addEdge_le N3 c1 y2 g2 x
        have h5' := degN_addEdge_le N4 i1 y1 h1 x
        have h6' := degN_addEdge_le N5 i2 y2 h2 x
        dsimp only [N1, N2, N3, N4, N5, N6] at *; omega
      · have h1' := (degN_addEdge_inc (fun _ => ∅) c1 (u := x) (v := y1) (by simp [usedEdges])).2
        have h2' := degN_addEdge_le N1 c2 x y2 y1
        have h3' := (degN_addEdge_inc N2 c2 hnew_g1).1
        have h4' := degN_addEdge_le N3 c1 y2 g2 y1
        have h5' := (degN_addEdge_inc N4 i1 hnew_h1).1
        have h6' := degN_addEdge_le N5 i2 y2 h2 y1
        dsimp only [N1, N2, N3, N4, N5, N6] at *; omega
      · have h1' := degN_addEdge_le (fun _ => ∅) c1 x y1 y2
        have h2' := (degN_addEdge_inc N1 c2 hnew_xy2).2
        have h3' := degN_addEdge_le N2 c2 y1 g1 y2
        have h4' := (degN_addEdge_inc N3 c1 hnew_g2).1
        have h5' := degN_addEdge_le N4 i1 y1 h1 y2
        have h6' := (degN_addEdge_inc N5 i2 hnew_h2).1
        dsimp only [N1, N2, N3, N4, N5, N6] at *; omega
      · intro i hi
        have hic2 : i ≠ c2 := (mem_erase.mp hi).1
        have hic1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi)).1
        rw [usedV_addEdge]; split_ifs
        · rw [usedV_addEdge]; split_ifs
          · rw [usedV_addEdge, if_neg hic1, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hy1x.symm, hy2x.symm, hh1_nex.symm, hh2_nex.symm]
          · rw [usedV_addEdge, if_neg hic1, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hy2x.symm, hh2_nex.symm]
        · rw [usedV_addEdge]; split_ifs
          · rw [usedV_addEdge, if_neg hic1, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hy1x.symm, hh1_nex.symm]
          · rw [usedV_addEdge, if_neg hic1, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV]
      · intro e he hxe
        rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge] at he
        rw [usedEdges_empty] at he; simp only [mem_insert, notMem_empty, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases mem_insert.mp hxe with h | h; exact (hy2x h.symm).elim; exact (hh2_nex (mem_singleton.mp h).symm).elim
        · rcases mem_insert.mp hxe with h | h; exact (hy1x h.symm).elim; exact (hh1_nex (mem_singleton.mp h).symm).elim
        · rcases mem_insert.mp hxe with h | h; exact (hy2x h.symm).elim; exact (hg2_nex (mem_singleton.mp h).symm).elim
        · rcases mem_insert.mp hxe with h | h; exact (hy1x h.symm).elim; exact (hg1_nex (mem_singleton.mp h).symm).elim
        · exact Or.inr rfl
        · exact Or.inl rfl
      · let F' := (((freeC c x).erase γ0).erase c1).erase c2
        have hF'3 : 3 ≤ F'.card := by
          have h5 : ((freeC c x).erase γ0).card = 5 := by rw [card_erase_of_mem hcaseB.1, hfx6]
          have hc1g : c1 ≠ γ0 := (mem_erase.mp hc1).1
          have hc2g : c2 ≠ γ0 := (mem_erase.mp hc2).1
          rw [show F' = (((freeC c x).erase γ0).erase c1).erase c2 from rfl,
            card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, mem_erase.mpr ⟨hc2g, hc2x⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hc1g, hc1x⟩), h5]
        have hbound_i : ∀ i ∈ F', (usedV N6 i \ insert y1 (insert y2 tx)).card ≤
            (if i = i1 then 1 else 0) + (if i = i2 then 1 else 0) := by
          intro i hi
          have hic2 : i ≠ c2 := (mem_erase.mp hi).1
          have hic1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi)).1
          have hsub : usedV N6 i \ insert y1 (insert y2 tx) ⊆
              (if i = i1 then {h1} else ∅) ∪ (if i = i2 then {h2} else ∅) := by
            intro v hv
            obtain ⟨hvN, hvB⟩ := mem_sdiff.mp hv
            have hvy1 : v ≠ y1 := fun h => hvB (h ▸ mem_insert_self _ _)
            have hvy2 : v ≠ y2 := fun h => hvB (h ▸ mem_insert_of_mem (mem_insert_self _ _))
            rw [usedV_addEdge] at hvN; split_ifs at hvN with hi2'
            · rcases mem_insert.mp hvN with rfl | hvN; exact (hvy2 rfl).elim
              rcases mem_insert.mp hvN with rfl | hvN
              · exact mem_union_right _ (by simp [hi2'])
              · rw [usedV_addEdge, if_neg (hi2' ▸ hi12.symm), usedV_addEdge, if_neg hic1, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN
                simp [usedV] at hvN
            · rw [usedV_addEdge] at hvN; split_ifs at hvN with hi1'
              · rcases mem_insert.mp hvN with rfl | hvN; exact (hvy1 rfl).elim
                rcases mem_insert.mp hvN with rfl | hvN
                · exact mem_union_left _ (by simp [hi1'])
                · rw [usedV_addEdge, if_neg hic1, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN
                  simp [usedV] at hvN
              · rw [usedV_addEdge, if_neg hic1, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN
                simp [usedV] at hvN
          have hc := (card_le_card hsub).trans (card_union_le _ _)
          split_ifs at hc ⊢ <;> simp at hc ⊢ <;> omega
        have hsum : ∑ i ∈ F', (usedV N6 i \ insert y1 (insert y2 tx)).card ≤ 2 := by
          calc
            ∑ i ∈ F', (usedV N6 i \ insert y1 (insert y2 tx)).card
                ≤ ∑ i ∈ F', ((if i = i1 then 1 else 0) + (if i = i2 then 1 else 0)) := sum_le_sum hbound_i
            _ = (∑ i ∈ F', if i = i1 then 1 else 0) + (∑ i ∈ F', if i = i2 then 1 else 0) := sum_add_distrib
            _ ≤ 1 + 1 := Nat.add_le_add (by rw [sum_ite_eq']; split_ifs <;> omega) (by rw [sum_ite_eq']; split_ifs <;> omega)
        change ∑ i ∈ F', (usedV N6 i \ insert y1 (insert y2 tx)).card ≤ F'.card - 1; omega
    -- Case 2a: ¬ (γ0 ∈ freeC c x ∧ γ0 ∉ freeC c y1 ∧ γ0 ∉ freeC c y2), so F' has card = 4 (only need E_{F'} ≤ 3, i.e. 1 edge in G!)
    · -- Pick c1 ∈ freeC c x ∩ freeC c y1, c2 ∈ freeC c x ∩ freeC c y2 (c1 ≠ c2) such that:
      -- (1) γ0 = c1 ∨ γ0 = c2 ∨ γ0 ∉ freeC c x (so F' has card 4!)
      -- (2) either y1 gets 1 edge in c2 OR y2 gets 1 edge in c1!
      -- Actually, if γ0 ∈ freeC c x, then WLOG γ0 ∈ freeC c y1 (or y2): pick c1 = γ0 (so y1 gets {x, y1} in γ0),
      -- and pick c2 ∈ (freeC c x ∩ freeC c y1 ∩ freeC c y2).erase γ0 with (uncV c c2 \ B1).Nonempty!
      -- Wait: if γ0 ∉ freeC c y1 then γ0 ∈ freeC c y2: symmetric! Let's handle both via a clean WLOG helper!
      have hsub_A : ∀ (u1 u2 : Pt), u1 ≠ u2 → u1 ≠ x → u2 ≠ x →
          d T u1 = 2 → d T u2 = 2 → u1 ∉ tx → u2 ∉ tx →
          u2 ∉ pNbr T u1 →
          (∀ z, d T z = 2 → z = u1 ∨ z = u2) →
          (γ0 ∉ freeC c x ∨ γ0 ∈ freeC c u1) →
          SaturatedRecovery T := by
        intro u1 u2 hu12 hu1x hu2x hdu1 hdu2 hu1ntx hu2ntx hu12_np hRu hγ
        have hfu1 : (freeC c u1).card = 5 := by have := card_freeC hc u1; omega
        have hfu2 : (freeC c u2).card = 5 := by have := card_freeC hc u2; omega
        have hsh : ∃ t ∈ T, u1 ∈ t ∧ u2 ∈ t := by
          by_contra! hm; exact hu12_np (mem_filter.mpr ⟨mem_univ _, hu12.symm, fun t ht ⟨h1, h2⟩ => hm t ht h1 h2⟩)
        obtain ⟨t', ht'T, hu1t', hu2t'⟩ := hsh
        have hcapu : 4 ≤ (freeC c u1 ∩ freeC c u2).card := by
          have hsub : freeC c u1 ∪ freeC c u2 ⊆ univ.erase (c ⟨t', ht'T⟩) := fun i hi =>
            mem_erase.mpr ⟨fun h => by
              rcases mem_union.mp hi with h1 | h2
              · exact mem_uncV.mp (mem_filter.mp h1).2 ⟨t', ht'T⟩ h.symm hu1t'
              · exact mem_uncV.mp (mem_filter.mp h2).2 ⟨t', ht'T⟩ h.symm hu2t', mem_univ _⟩
          have hu6 : (freeC c u1 ∪ freeC c u2).card ≤ 6 := by
            have := card_le_card hsub; rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
          have := card_union_add_card_inter (freeC c u1) (freeC c u2); omega
        let Cp : Finset Col7 := (freeC c x ∩ freeC c u1 ∩ freeC c u2).erase γ0
        have hCp2 : 2 ≤ Cp.card := by
          have h3 : 3 ≤ (freeC c x ∩ (freeC c u1 ∩ freeC c u2)).card := by
            have := card_union_add_card_inter (freeC c x) (freeC c u1 ∩ freeC c u2)
            have : (freeC c x ∪ (freeC c u1 ∩ freeC c u2)).card ≤ 7 := by
              simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (_ : Finset Col7))
            omega
          by_cases hg : γ0 ∈ freeC c x ∩ freeC c u1 ∩ freeC c u2
          · rw [show Cp = (freeC c x ∩ freeC c u1 ∩ freeC c u2).erase γ0 from rfl, card_erase_of_mem hg, inter_assoc]; omega
          · rw [show Cp = (freeC c x ∩ freeC c u1 ∩ freeC c u2).erase γ0 from rfl, erase_eq_of_notMem hg, inter_assoc]; omega
        let Bu1 : Blk := insert x (univ \ pNbr T u1)
        have hBu1_6 : Bu1.card ≤ 6 := (card_insert_le _ _).trans (by rw [card_compl_pNbr_deg2 hT hdu1])
        obtain ⟨c2, hc2Cp, ⟨g1, hg1⟩⟩ := exists_good_color_of_ge2 hT hCp2
          (fun i hi => hbal i (mem_erase.mp hi).1) hBu1_6
        have hc2g : c2 ≠ γ0 := (mem_erase.mp hc2Cp).1
        have hc2x : c2 ∈ freeC c x := (mem_inter.mp (mem_inter.mp (mem_of_mem_erase hc2Cp)).1).1
        have hc2u1 : c2 ∈ freeC c u1 := (mem_inter.mp (mem_inter.mp (mem_of_mem_erase hc2Cp)).1).2
        have hc2u2 : c2 ∈ freeC c u2 := (mem_inter.mp (mem_of_mem_erase hc2Cp)).2
        -- Pick c1: if γ0 ∈ freeC c x, then γ0 ∈ freeC c u1, so set c1 = γ0 (≠ c2!);
        -- else pick any c1 ∈ (freeC c x ∩ freeC c u1).erase c2!
        have hex_c1 : ∃ c1 ∈ freeC c x ∩ freeC c u1, c1 ≠ c2 ∧ (γ0 ∈ freeC c x → c1 = γ0) := by
          by_cases hgx : γ0 ∈ freeC c x
          · exact ⟨γ0, mem_inter.mpr ⟨hgx, hγ.resolve_left (not_not.mpr hgx)⟩, hc2g.symm, fun _ => rfl⟩
          · have h3 : 3 ≤ ((freeC c x ∩ freeC c u1).erase c2).card := by
              have h4 : 4 ≤ (freeC c x ∩ freeC c u1).card := by
                have := card_union_add_card_inter (freeC c x) (freeC c u1)
                have : (freeC c x ∪ freeC c u1).card ≤ 7 := by
                  simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (_ : Finset Col7))
                omega
              rw [card_erase_of_mem (mem_inter.mpr ⟨hc2x, hc2u1⟩)]; omega
            obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < ((freeC c x ∩ freeC c u1).erase c2).card)
            exact ⟨c1, mem_of_mem_erase hc1, (mem_erase.mp hc1).1, fun h => (hgx h).elim⟩
        obtain ⟨c1, hc1, hc12, hc1g⟩ := hex_c1
        have hc1x : c1 ∈ freeC c x := (mem_inter.mp hc1).1
        have hc1u1 : c1 ∈ freeC c u1 := (mem_inter.mp hc1).2
        -- Match {x, u1} in c1, {x, u2} in c2, {u1, g1} in c2!
        have hg1_p : g1 ∈ pNbr T u1 := by
          by_contra hn; exact (mem_sdiff.mp hg1).2 (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hn⟩))
        have hg1_nex : g1 ≠ x := fun h => (mem_sdiff.mp hg1).2 (h ▸ mem_insert_self _ _)
        have hg1_neu1 : g1 ≠ u1 := (mem_filter.mp hg1_p).2.1
        have hg1_neu2 : g1 ≠ u2 := fun h => hu12_np (h ▸ hg1_p)
        let N1 := addEdge (fun _ => ∅) c1 x u1
        have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hu1x.symm
          (mem_pNbr_x hx htxT hxtx hu1ntx) (mem_filter.mp hc1x).2 (mem_filter.mp hc1u1).2
          (by simp [usedV]) (by simp [usedV]) (by simp [usedEdges])
        have hnew_xu2 : ({x, u2} : Blk) ∉ usedEdges N1 := by
          rw [usedEdges_addEdge]; rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
          intro heq; have h : u2 ∈ ({x, u1} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp h with h' | h'; exact hu2x h'; exact hu12 (mem_singleton.mp h').symm
        let N2 := addEdge N1 c2 x u2
        have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hu2x.symm
          (mem_pNbr_x hx htxT hxtx hu2ntx) (mem_filter.mp hc2x).2 (mem_filter.mp hc2u2).2
          (by rw [usedV_addEdge, if_neg hc12.symm]; simp [usedV])
          (by rw [usedV_addEdge, if_neg hc12.symm]; simp [usedV]) hnew_xu2
        have hnew_g1 : ({u1, g1} : Blk) ∉ usedEdges N2 := by
          rw [usedEdges_addEdge, usedEdges_addEdge]; rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
          rintro (heq | heq) <;> {
            have : x ∈ ({u1, g1} : Blk) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h | h; exact hu1x h.symm; exact hg1_nex (mem_singleton.mp h).symm
          }
        let N3 := addEdge N2 c2 u1 g1
        have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hg1_neu1.symm hg1_p
          (mem_filter.mp hc2u1).2 (mem_sdiff.mp hg1).1
          (by rw [usedV_addEdge, if_pos rfl, usedV_addEdge, if_neg hc12.symm]; simp [usedV, hu1x, hu12])
          (by rw [usedV_addEdge, if_pos rfl, usedV_addEdge, if_neg hc12.symm]; simp [usedV, hg1_nex, hg1_neu2])
          hnew_g1
        -- Now u2 picks 2 edges in Fu2 = (((freeC c u2).erase c1).erase c2).erase γ0 (Wait: if c1 = γ0, Fu2 has card ≥ 3;
        -- what if γ0 ∉ freeC c x (so γ0 = c_tx) and c1 ∈ freeC c u2? Then Fu2 might have card 2!
        -- Better: u2 ONLY avoids c2 and γ0, so Fu2 = ((freeC c u2).erase c2).erase γ0 has card ≥ 3!
        -- And in c1 (if u2 picks c1), {x, u1} only uses {x, u1}, BOTH excluded from (pNbr T u2).erase x since u1 ∉ pNbr T u2!)
        let Fu2 : Finset Col7 := ((freeC c u2).erase c2).erase γ0
        have hFu2_ge3 : 3 ≤ Fu2.card := by
          have h4 : ((freeC c u2).erase c2).card = 4 := by rw [card_erase_of_mem hc2u2, hfu2]
          by_cases h : γ0 ∈ (freeC c u2).erase c2
          · rw [show Fu2 = ((freeC c u2).erase c2).erase γ0 from rfl, card_erase_of_mem h, h4]
          · rw [show Fu2 = ((freeC c u2).erase c2).erase γ0 from rfl, erase_eq_of_notMem h, h4]; omega
        obtain ⟨Ku2, hKu2F, hKu2c, fu2, hfu2inj, hfu2m⟩ := hall_y_of_paired2 hT hdu2 hFu2_ge3
          (fun i hi => hbal i (mem_erase.mp hi).1)
        have hKu2_nec2 : ∀ i ∈ Ku2, i ≠ c2 := fun i hi => (mem_erase.mp (mem_of_mem_erase (hKu2F hi))).1
        have hfu2_nex : ∀ i ∈ Ku2, fu2 i ≠ x := fun i hi => (mem_erase.mp (hfu2m i hi)).1
        have hfu2_p : ∀ i ∈ Ku2, fu2 i ∈ pNbr T u2 := fun i hi => (mem_inter.mp (mem_erase.mp (hfu2m i hi)).2).2
        have hfu2_neu1 : ∀ i ∈ Ku2, fu2 i ≠ u1 := fun i hi h => hu12_np (pNbr_symm (h ▸ hfu2_p i hi))
        have hfu2_neu2 : ∀ i ∈ Ku2, fu2 i ≠ u2 := fun i hi => (mem_filter.mp (hfu2_p i hi)).2.1
        have hnew_u2 : ∀ i ∈ Ku2, ({u2, fu2 i} : Blk) ∉ usedEdges N3 := fun i hi => by
          rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]
          rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
          rintro (heq | heq | heq)
          · have : u1 ∈ ({u2, fu2 i} : Blk) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h | h; exact hu12 h; exact hfu2_neu1 i hi (mem_singleton.mp h).symm
          · have : x ∈ ({u2, fu2 i} : Blk) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h | h; exact hu2x h.symm; exact hfu2_nex i hi (mem_singleton.mp h).symm
          · have : x ∈ ({u2, fu2 i} : Blk) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h | h; exact hu2x h.symm; exact hfu2_nex i hi (mem_singleton.mp h).symm
        let N4 := addStar N3 u2 Ku2 fu2
        have hN4 : Compat7 T c N4 := compat7_addStar hT hN3 hfu2inj hfu2_p
          (fun i hi => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (hKu2F hi)))).2)
          (fun i hi => (mem_inter.mp (mem_erase.mp (hfu2m i hi)).2).1)
          (fun i hi => by
            rw [usedV_addEdge, if_neg (hKu2_nec2 i hi), usedV_addEdge, if_neg (hKu2_nec2 i hi), usedV_addEdge]
            split_ifs <;> simp [usedV, hu2x, hu12.symm])
          (fun i hi => by
            rw [usedV_addEdge, if_neg (hKu2_nec2 i hi), usedV_addEdge, if_neg (hKu2_nec2 i hi), usedV_addEdge]
            split_ifs <;> simp [usedV, hfu2_nex i hi, hfu2_neu1 i hi])
          hnew_u2
        -- Now u1 needs 1 edge in Fu1 = (((freeC c u1).erase c1).erase c2).erase γ0 (Wait: if γ0 ∉ freeC c x and γ0 ∈ freeC c u1,
        -- Fu1 has card 2! Check: Fu1 = (((freeC c u1).erase c1).erase c2).erase γ0:
        --   - If γ0 ∈ freeC c x: c1 = γ0, so erasing γ0 is redundant -> Fu1.card = 3!
        --   - If γ0 ∉ freeC c x: γ0 = c_tx! If c_tx ∈ freeC c u1, Fu1.card = 2, and Ku2 used ≤ 2 colors, wait:
        --     if Ku2 used BOTH colors of Fu1, can u1 still get an edge?!
        --     CHECK: Fu1 has 2 paired colors {i_a, i_b}! For i_a, i_b: |(U_{i_a} ∪ U_{i_b}) \ (insert x (univ \ pNbr T u1))| ≥ 8 - 6 = 2,
        --     Wait: we ALSO have to avoid g1 (1 vertex) + {fu2 i_a, fu2 i_b} (2 vertices)!
        --     SO IF c_tx ∈ freeC c u1 AND γ0 = c_tx, INSTEAD DO u1's 1 EDGE BEFORE u2 (in Fu1, card 2, just pick (i1, h1) avoiding g1? Wait:
        --     |(U_{i_a} ∪ U_{i_b}) \ (insert g1 Bu1)| ≥ 8 - 7 = 1!!)!
        --     Wait: if we pick u1's 1 edge BEFORE u2, then u2 has 4 paired colors (since c_tx = γ0, if u2 ∈ U_{c_tx} then Fu2.card = 3, else Fu2.card = 4)!
        --     Let's check: u1's 1 edge {u1, h1} in color i1 ONLY removes h1 from color i1!
        --     On Fu2 (3 paired colors!), u2 needs 2 edges with AT MOST 1 color (i1) having 1 vertex (h1) removed!
        --     Check Defect-1 Hall for u2 on 3 paired colors Fu2 with ≤ 1 vertex removed in 1 color:
        --       s=2: |(U_i ∪ U_j) \ Bu2| ≥ 8 - 6 = 2, minus ≤ 1 removed = 1 ≥ 2 - 1!
        --       s=3: pick the 2 EMPTY colors i, j ∈ Fu2 \ {i1}: |(U_i ∪ U_j) \ Bu2| ≥ 8 - 6 = 2 = 3 - 1!!
        --     BOOOOOOM!! DOING u1's 1 EDGE FIRST (BEFORE u2!) MAKES BOTH STEPS 3 LINES WITH ZERO CASE SPLITS!!
        -- Let's do u1's 1 edge in Fu1' = (((freeC c u1).erase c1).erase c2).erase γ0 FIRST (card ≥ 2!), THEN u2's 2 edges in Fu2 (card ≥ 3!)!
        let Fu1 : Finset Col7 := (((freeC c u1).erase c1).erase c2).erase γ0
        have hFu1_ge2 : 2 ≤ Fu1.card := by
          have h3 : (((freeC c u1).erase c1).erase c2).card = 3 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2u1⟩), card_erase_of_mem hc1u1, hfu1]
          by_cases h : γ0 ∈ ((freeC c u1).erase c1).erase c2
          · rw [show Fu1 = (((freeC c u1).erase c1).erase c2).erase γ0 from rfl, card_erase_of_mem h, h3]
          · rw [show Fu1 = (((freeC c u1).erase c1).erase c2).erase γ0 from rfl, erase_eq_of_notMem h, h3]; omega
        have hBu1'_7 : (insert g1 Bu1).card ≤ 7 := (card_insert_le _ _).trans (by omega)
        obtain ⟨i1, hi1, h1, hh1, _⟩ := exists_one_of_two_paired hT hFu1_ge2
          (fun i hi => hbal i (mem_erase.mp hi).1) hBu1'_7
        have hi1_nec2 : i1 ≠ c2 := (mem_erase.mp (mem_of_mem_erase hi1)).1
        have hi1_nec1 : i1 ≠ c1 := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hi1))).1
        have hh1_neg1 : h1 ≠ g1 := fun h => (mem_sdiff.mp hh1).2 (h ▸ mem_insert_self _ _)
        have hh1_nex : h1 ≠ x := fun h => (mem_sdiff.mp hh1).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
        have hh1_p : h1 ∈ pNbr T u1 := by
          by_contra hn; exact (mem_sdiff.mp hh1).2 (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hn⟩)))
        have hh1_neu1 : h1 ≠ u1 := (mem_filter.mp hh1_p).2.1
        have hh1_neu2 : h1 ≠ u2 := fun h => hu12_np (h ▸ hh1_p)
        have hnew_h1 : ({u1, h1} : Blk) ∉ usedEdges N3 := by
          rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]
          rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
          rintro (heq | heq | heq)
          · have : g1 ∈ ({u1, h1} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp this with h | h; exact hg1_neu1 h; exact hh1_neg1 (mem_singleton.mp h).symm
          · have : x ∈ ({u1, h1} : Blk) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h | h; exact hu1x h.symm; exact hh1_nex (mem_singleton.mp h).symm
          · have : x ∈ ({u1, h1} : Blk) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h | h; exact hu1x h.symm; exact hh1_nex (mem_singleton.mp h).symm
        let N4' := addEdge N3 i1 u1 h1
        have hN4' : Compat7 T c N4' := compat7_addEdge hT hN3 hh1_neu1.symm hh1_p
          (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hi1)))).2 (mem_sdiff.mp hh1).1
          (by rw [usedV_addEdge, if_neg hi1_nec2, usedV_addEdge, if_neg hi1_nec2, usedV_addEdge, if_neg hi1_nec1]; simp [usedV])
          (by rw [usedV_addEdge, if_neg hi1_nec2, usedV_addEdge, if_neg hi1_nec2, usedV_addEdge, if_neg hi1_nec1]; simp [usedV])
          hnew_h1
        -- Now u2 picks 2 edges in Fu2 (card ≥ 3, paired!) avoiding h1 in color i1 (and x everywhere)!
        obtain ⟨Fu2_3, hFu2_3sub, hFu2_3c⟩ := exists_subset_card_eq hFu2_ge3
        let Au2 : Col7 → Blk := fun i =>
          if i = i1 then ((uncV c i ∩ pNbr T u2).erase x).erase h1 else (uncV c i ∩ pNbr T u2).erase x
        obtain ⟨Ku2', hKu2'F, hKu2'c, fu2', hfu2'inj, hfu2'm⟩ := hall_defect Fu2_3 Au2 2 (by omega) (by
          intro S hSF
          by_cases hS1 : S.card ≤ 1
          · omega
          by_cases hS2 : S.card = 2
          · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
            have h8 := card_uncV_union2_ge8 hT hab
              (hbal a (mem_erase.mp (hFu2_3sub (hSF ha))).1) (hbal b (mem_erase.mp (hFu2_3sub (hSF hb))).1)
            have hsub : uncV c a ∪ uncV c b ⊆ S.biUnion Au2 ∪ insert h1 (insert x (univ \ pNbr T u2)) := by
              intro v hv
              by_cases hvh : v = h1
              · exact mem_union_right _ (hvh ▸ mem_insert_self _ _)
              · by_cases hvx : v = x
                · exact mem_union_right _ (mem_insert_of_mem (hvx ▸ mem_insert_self _ _))
                · by_cases hp : v ∈ pNbr T u2
                  · refine mem_union_left _ (mem_biUnion.mpr ?_)
                    rcases mem_union.mp hv with h | h
                    · refine ⟨a, ha, ?_⟩; dsimp only [Au2]; split_ifs
                      · exact mem_erase.mpr ⟨hvh, mem_erase.mpr ⟨hvx, mem_inter.mpr ⟨h, hp⟩⟩⟩
                      · exact mem_erase.mpr ⟨hvx, mem_inter.mpr ⟨h, hp⟩⟩
                    · refine ⟨b, hb, ?_⟩; dsimp only [Au2]; split_ifs
                      · exact mem_erase.mpr ⟨hvh, mem_erase.mpr ⟨hvx, mem_inter.mpr ⟨h, hp⟩⟩⟩
                      · exact mem_erase.mpr ⟨hvx, mem_inter.mpr ⟨h, hp⟩⟩
                  · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hp⟩)))
            have h1' := (card_le_card hsub).trans (card_union_le _ _)
            have h2' : (insert h1 (insert x (univ \ pNbr T u2))).card ≤ 7 :=
              (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_compl_pNbr_deg2 hT hdu2])) 1)
            omega
          · have hS3 : S.card = 3 := by have := card_le_card hSF; omega
            have h2 : 2 ≤ (S.erase i1).card := by
              by_cases h : i1 ∈ S
              · rw [card_erase_of_mem h, hS3]
              · rw [erase_eq_of_notMem h, hS3]; omega
            obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (S.erase i1).card)
            have haS := mem_of_mem_erase ha; have hbS := mem_of_mem_erase hb
            have hai1 := (mem_erase.mp ha).1; have hbi1 := (mem_erase.mp hb).1
            have h8 := card_uncV_union2_ge8 hT hab
              (hbal a (mem_erase.mp (hFu2_3sub (hSF haS))).1) (hbal b (mem_erase.mp (hFu2_3sub (hSF hbS))).1)
            have hsub : uncV c a ∪ uncV c b ⊆ S.biUnion Au2 ∪ insert x (univ \ pNbr T u2) := by
              intro v hv
              by_cases hvx : v = x
              · exact mem_union_right _ (hvx ▸ mem_insert_self _ _)
              · by_cases hp : v ∈ pNbr T u2
                · refine mem_union_left _ (mem_biUnion.mpr ?_)
                  rcases mem_union.mp hv with h | h
                  · exact ⟨a, haS, by dsimp only [Au2]; rw [if_neg hai1]; exact mem_erase.mpr ⟨hvx, mem_inter.mpr ⟨h, hp⟩⟩⟩
                  · exact ⟨b, hbS, by dsimp only [Au2]; rw [if_neg hbi1]; exact mem_erase.mpr ⟨hvx, mem_inter.mpr ⟨h, hp⟩⟩⟩
                · exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hp⟩))
            have h1' := (card_le_card hsub).trans (card_union_le _ _)
            have h2' : (insert x (univ \ pNbr T u2)).card ≤ 6 := (card_insert_le _ _).trans (by rw [card_compl_pNbr_deg2 hT hdu2])
            omega)
        have hKu2'_nec2 : ∀ i ∈ Ku2', i ≠ c2 := fun i hi => (mem_erase.mp (mem_of_mem_erase (hFu2_3sub (hKu2'F hi)))).1
        have hfu2'_mem : ∀ i ∈ Ku2', fu2' i ∈ (uncV c i ∩ pNbr T u2).erase x := fun i hi => by
          have hm := hfu2'm i hi; dsimp only [Au2] at hm; split_ifs at hm
          · exact mem_of_mem_erase hm
          · exact hm
        have hfu2'_neh1 : ∀ i ∈ Ku2', i = i1 → fu2' i ≠ h1 := fun i hi heq => by
          have hm := hfu2'm i hi; dsimp only [Au2] at hm; rw [if_pos heq] at hm; exact (mem_erase.mp hm).1
        have hfu2'_nex : ∀ i ∈ Ku2', fu2' i ≠ x := fun i hi => (mem_erase.mp (hfu2'_mem i hi)).1
        have hfu2'_p : ∀ i ∈ Ku2', fu2' i ∈ pNbr T u2 := fun i hi => (mem_inter.mp (mem_erase.mp (hfu2'_mem i hi)).2).2
        have hfu2'_neu1 : ∀ i ∈ Ku2', fu2' i ≠ u1 := fun i hi h => hu12_np (pNbr_symm (h ▸ hfu2'_p i hi))
        have hfu2'_neu2 : ∀ i ∈ Ku2', fu2' i ≠ u2 := fun i hi => (mem_filter.mp (hfu2'_p i hi)).2.1
        have hnew_u2' : ∀ i ∈ Ku2', ({u2, fu2' i} : Blk) ∉ usedEdges N4' := fun i hi => by
          rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]
          rw [usedEdges_empty]; simp only [mem_insert, notMem_empty, or_false]
          rintro (heq | heq | heq | heq)
          · have : u1 ∈ ({u2, fu2' i} : Blk) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h | h; exact hu12 h; exact hfu2'_neu1 i hi (mem_singleton.mp h).symm
          · have : u1 ∈ ({u2, fu2' i} : Blk) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h | h; exact hu12 h; exact hfu2'_neu1 i hi (mem_singleton.mp h).symm
          · have : x ∈ ({u2, fu2' i} : Blk) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h | h; exact hu2x h.symm; exact hfu2'_nex i hi (mem_singleton.mp h).symm
          · have : x ∈ ({u2, fu2' i} : Blk) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h | h; exact hu2x h.symm; exact hfu2'_nex i hi (mem_singleton.mp h).symm
        let N5' := addStar N4' u2 Ku2' fu2'
        have hN5' : Compat7 T c N5' := compat7_addStar hT hN4' hfu2'inj hfu2'_p
          (fun i hi => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (hFu2_3sub (hKu2'F hi))))).2)
          (fun i hi => (mem_inter.mp (mem_erase.mp (hfu2'_mem i hi)).2).1)
          (fun i hi => by
            rw [usedV_addEdge]; split_ifs
            · rw [usedV_addEdge, if_neg (hKu2'_nec2 i hi), usedV_addEdge, if_neg (hKu2'_nec2 i hi), usedV_addEdge]
              split_ifs <;> simp [usedV, hu2x, hu12.symm, hh1_neu2.symm]
            · rw [usedV_addEdge, if_neg (hKu2'_nec2 i hi), usedV_addEdge, if_neg (hKu2'_nec2 i hi), usedV_addEdge]
              split_ifs <;> simp [usedV, hu2x, hu12.symm])
          (fun i hi => by
            rw [usedV_addEdge]; split_ifs with hii1
            · rw [usedV_addEdge, if_neg (hKu2'_nec2 i hi), usedV_addEdge, if_neg (hKu2'_nec2 i hi), usedV_addEdge]
              split_ifs <;> simp [usedV, hfu2'_nex i hi, hfu2'_neu1 i hi, hfu2'_neh1 i hi hii1]
            · rw [usedV_addEdge, if_neg (hKu2'_nec2 i hi), usedV_addEdge, if_neg (hKu2'_nec2 i hi), usedV_addEdge]
              split_ifs <;> simp [usedV, hfu2'_nex i hi, hfu2'_neu1 i hi])
          hnew_u2'
        -- Now finish x in F' = (((freeC c x).erase γ0).erase c1).erase c2 (card = 4!) via step4_hall_x (E_{F'} ≤ 3)!
        let F' : Finset Col7 := (((freeC c x).erase γ0).erase c1).erase c2
        have hF'4 : F'.card = 4 := by
          by_cases hgx : γ0 ∈ freeC c x
          · have hc1e : c1 = γ0 := hc1g hgx
            have h1 : ((freeC c x).erase γ0).erase c1 = (freeC c x).erase γ0 := by
              rw [hc1e]; exact erase_eq_of_notMem (notMem_erase _ _)
            rw [show F' = (((freeC c x).erase γ0).erase c1).erase c2 from rfl, h1,
              card_erase_of_mem (mem_erase.mpr ⟨hc2g, hc2x⟩), card_erase_of_mem hgx, hfx6]
          · rw [show F' = (((freeC c x).erase γ0).erase c1).erase c2 from rfl, erase_eq_of_notMem hgx,
              card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2x⟩), card_erase_of_mem hc1x, hfx6]
        let Bu : Blk := insert u1 (insert u2 tx)
        have hBu5 : Bu.card ≤ 5 := (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by omega)) 1)
        let used : Col7 → Blk := fun i => usedV N5' i \ Bu
        have hsum3 : ∑ i ∈ F', (used i).card ≤ 3 := by
          have hbi : ∀ i ∈ F', (used i).card ≤ (if i = i1 then 1 else 0) + (if i ∈ Ku2' then 1 else 0) := by
            intro i hi
            have hic2 : i ≠ c2 := (mem_erase.mp hi).1
            have hic1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase hi)).1
            have hsub : used i ⊆ (if i = i1 then {h1} else ∅) ∪ (if i ∈ Ku2' then {fu2' i} else ∅) := by
              intro v hv
              obtain ⟨hvN, hvB⟩ := mem_sdiff.mp hv
              have hvu1 : v ≠ u1 := fun h => hvB (h ▸ mem_insert_self _ _)
              have hvu2 : v ≠ u2 := fun h => hvB (h ▸ mem_insert_of_mem (mem_insert_self _ _))
              rw [usedV_addStar] at hvN; split_ifs at hvN with hiK
              · rcases mem_insert.mp hvN with rfl | hvN; exact (hvu2 rfl).elim
                rcases mem_insert.mp hvN with rfl | hvN
                · exact mem_union_right _ (by simp [hiK])
                · rw [usedV_addEdge] at hvN; split_ifs at hvN with hii1
                  · rcases mem_insert.mp hvN with rfl | hvN; exact (hvu1 rfl).elim
                    rcases mem_insert.mp hvN with rfl | hvN
                    · exact mem_union_left _ (by simp [hii1])
                    · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN
                      simp [usedV] at hvN
                  · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN
                    simp [usedV] at hvN
              · rw [usedV_addEdge] at hvN; split_ifs at hvN with hii1
                · rcases mem_insert.mp hvN with rfl | hvN; exact (hvu1 rfl).elim
                  rcases mem_insert.mp hvN with rfl | hvN
                  · exact mem_union_left _ (by simp [hii1])
                  · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN
                    simp [usedV] at hvN
                · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1] at hvN
                  simp [usedV] at hvN
            have hc := (card_le_card hsub).trans (card_union_le _ _)
            split_ifs at hc ⊢ <;> simp at hc ⊢ <;> omega
          calc
            ∑ i ∈ F', (used i).card
                ≤ ∑ i ∈ F', ((if i = i1 then 1 else 0) + (if i ∈ Ku2' then 1 else 0)) := sum_le_sum hbi
            _ = (∑ i ∈ F', if i = i1 then 1 else 0) + (∑ i ∈ F', if i ∈ Ku2' then 1 else 0) := sum_add_distrib
            _ ≤ 1 + 2 := Nat.add_le_add (by rw [sum_ite_eq']; split_ifs <;> omega)
                (by
                  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
                  have hsub : F'.filter (fun i => i ∈ Ku2') ⊆ Ku2' := fun i hi => (mem_filter.mp hi).2
                  have := card_le_card hsub; omega)
        obtain ⟨Kx, hKxF', hKxc, fx, hfxinj, hfxm⟩ := step4_hall_x hT (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) hF'4
          (fun i hi => hbal i (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hi))).1)
          (by omega : Bu.card ≤ 3 + 2) used hsum3
        have hfx_notB : ∀ i ∈ Kx, fx i ∉ Bu := fun i hi => (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).2
        have hfx_ntx : ∀ i ∈ Kx, fx i ∉ tx := fun i hi h => hfx_notB i hi (mem_insert_of_mem (mem_insert_of_mem h))
        have hfx_neu1 : ∀ i ∈ Kx, fx i ≠ u1 := fun i hi h => hfx_notB i hi (h ▸ mem_insert_self _ _)
        have hfx_neu2 : ∀ i ∈ Kx, fx i ≠ u2 := fun i hi h => hfx_notB i hi (h ▸ mem_insert_of_mem (mem_insert_self _ _))
        have hfx_nex : ∀ i ∈ Kx, fx i ≠ x := fun i hi h => hfx_ntx i hi (h ▸ hxtx)
        have hnew_fx : ∀ i ∈ Kx, ({x, fx i} : Blk) ∉ usedEdges N5' := fun i hi hm => by
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp hm
          dsimp only [N5', addStar] at hj; split_ifs at hj with hjK
          · rcases mem_insert.mp hj with heq | h1'
            · have : x ∈ ({u2, fu2' j} : Blk) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp this with h | h; exact hu2x h.symm; exact hfu2'_nex j hjK (mem_singleton.mp h).symm
            · have hmem : ({x, fx i} : Blk) ∈ usedEdges N4' := mem_biUnion.mpr ⟨j, mem_univ _, h1'⟩
              rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge] at hmem
              rw [usedEdges_empty] at hmem; simp only [mem_insert, notMem_empty, or_false] at hmem
              rcases hmem with heq | heq | heq | heq
              · have : x ∈ ({u1, h1} : Blk) := heq ▸ mem_insert_self _ _
                rcases mem_insert.mp this with h | h; exact hu1x h.symm; exact hh1_nex (mem_singleton.mp h).symm
              · have : x ∈ ({u1, g1} : Blk) := heq ▸ mem_insert_self _ _
                rcases mem_insert.mp this with h | h; exact hu1x h.symm; exact hg1_nex (mem_singleton.mp h).symm
              · have : fx i ∈ ({x, u2} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp this with h | h; exact hfx_nex i hi h; exact hfx_neu2 i hi (mem_singleton.mp h)
              · have : fx i ∈ ({x, u1} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp this with h | h; exact hfx_nex i hi h; exact hfx_neu1 i hi (mem_singleton.mp h)
          · have hmem : ({x, fx i} : Blk) ∈ usedEdges N4' := mem_biUnion.mpr ⟨j, mem_univ _, hj⟩
            rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge] at hmem
            rw [usedEdges_empty] at hmem; simp only [mem_insert, notMem_empty, or_false] at hmem
            rcases hmem with heq | heq | heq | heq
            · have : x ∈ ({u1, h1} : Blk) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp this with h | h; exact hu1x h.symm; exact hh1_nex (mem_singleton.mp h).symm
            · have : x ∈ ({u1, g1} : Blk) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp this with h | h; exact hu1x h.symm; exact hg1_nex (mem_singleton.mp h).symm
            · have : fx i ∈ ({x, u2} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp this with h | h; exact hfx_nex i hi h; exact hfx_neu2 i hi (mem_singleton.mp h)
            · have : fx i ∈ ({x, u1} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp this with h | h; exact hfx_nex i hi h; exact hfx_neu1 i hi (mem_singleton.mp h)
        let N6' := addStar N5' x Kx fx
        have hN6' : Compat7 T c N6' := compat7_addStar hT hN5' hfxinj
          (fun i hi => mem_pNbr_x hx htxT hxtx (hfx_ntx i hi))
          (fun i hi => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hKxF' hi))))).2)
          (fun i hi => (mem_sdiff.mp (mem_sdiff.mp (hfxm i hi)).1).1)
          (fun i hi => by
            have hic2 : i ≠ c2 := (mem_erase.mp (hKxF' hi)).1
            have hic1 : i ≠ c1 := (mem_erase.mp (mem_of_mem_erase (hKxF' hi))).1
            rw [usedV_addStar]; split_ifs with hiK
            · rw [usedV_addEdge]; split_ifs
              · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hu1x.symm, hu2x.symm, hh1_nex.symm, (hfu2'_nex i hiK).symm]
              · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hu2x.symm, (hfu2'_nex i hiK).symm]
            · rw [usedV_addEdge]; split_ifs
              · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV, hu1x.symm, hh1_nex.symm]
              · rw [usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic2, usedV_addEdge, if_neg hic1]; simp [usedV])
          (fun i hi hmem => (mem_sdiff.mp (hfxm i hi)).2 (mem_sdiff.mpr ⟨hmem, hfx_notB i hi⟩))
          hnew_fx
        refine recovery_of_compat7 hT hx huniq hc hN6' ?_ ?_
        · have h1' := (degN_addEdge_inc (fun _ => ∅) c1 (u := x) (v := u1) (by simp [usedEdges])).1
          have h2' := (degN_addEdge_inc N1 c2 hnew_xu2).1
          have h3' := degN_addEdge_le N2 c2 u1 g1 x
          have h4' := degN_addEdge_le N3 i1 u1 h1 x
          have h5' := degN_addStar_le N4' u2 Ku2' fu2' x
          have h6' := degN_addStar_u N5' hfxinj (fun i hi => (hfx_nex i hi).symm) hnew_fx
          dsimp only [N1, N2, N3, N4', N5', N6'] at *; omega
        · intro z hz
          rcases hRu z hz with hz' | hz'
          · rw [hz']
            have h1' := (degN_addEdge_inc (fun _ => ∅) c1 (u := x) (v := u1) (by simp [usedEdges])).2
            have h2' := degN_addEdge_le N1 c2 x u2 u1
            have h3' := (degN_addEdge_inc N2 c2 hnew_g1).1
            have h4' := (degN_addEdge_inc N3 i1 hnew_h1).1
            have h5' := degN_addStar_le N4' u2 Ku2' fu2' u1
            have h6' := degN_addStar_le N5' x Kx fx u1
            dsimp only [N1, N2, N3, N4', N5', N6'] at *; omega
          · rw [hz']
            have h1' := degN_addEdge_le (fun _ => ∅) c1 x u1 u2
            have h2' := (degN_addEdge_inc N1 c2 hnew_xu2).2
            have h3' := degN_addEdge_le N2 c2 u1 g1 u2
            have h4' := degN_addEdge_le N3 i1 u1 h1 u2
            have h5' := degN_addStar_u N4' hfu2'inj (fun i hi => (hfu2'_neu2 i hi).symm) hnew_u2'
            have h6' := degN_addStar_le N5' x Kx fx u2
            dsimp only [N1, N2, N3, N4', N5', N6'] at *; omega
      by_cases h1 : γ0 ∉ freeC c x ∨ γ0 ∈ freeC c y1
      · exact hsub_A y1 y2 hy12 hy1x hy2x hdy1 hdy2 hy1_ntx hy2_ntx h12P hR_only h1
      · push Not at h1
        have h2 : γ0 ∈ freeC c y2 := by by_contra hn; exact hcaseB ⟨h1.1, h1.2, hn⟩
        exact hsub_A y2 y1 hy12.symm hy2x hy1x hdy2 hdy1 hy2_ntx hy1_ntx (fun h => h12P (pNbr_symm h))
          (fun z hz => (hR_only z hz).symm) (Or.inr h2)

end E19M15Balanced


open Finset E19NineStar E19K7Core E19M15Balanced in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro T hT x hx huniq _ hR2 hRout hbal
  obtain ⟨c, hc, γ0, hγ0⟩ := hbal
  refine solve_balanced7 hT hx huniq hR2 hRout hc γ0 (fun i hi => ?_)
  have hcard : (colClass c i).card = (T.attach.filter fun A => c A = i).card :=
    card_image_of_injOn (fun a _ b _ h => Subtype.ext h)
  rw [hcard]; exact hγ0 i hi
