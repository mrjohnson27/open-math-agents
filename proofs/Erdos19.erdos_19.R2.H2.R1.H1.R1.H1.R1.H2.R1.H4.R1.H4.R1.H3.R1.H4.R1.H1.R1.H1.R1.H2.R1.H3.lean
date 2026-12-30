import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-! Proof of `HasW9Split` branch at `|T| = 15, |R| ≤ 2, |R| = 2 → R ∩ tx = ∅`. -/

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


end E19M15Balanced

namespace E19M15Col5

open E19NineStar E19K7Core E19M15Absorb E19M15Balanced

lemma mem_usedV_addEdge {N : Col7 → Spc} {i j : Col7} {u v w : Pt} :
    w ∈ usedV (addEdge N i u v) j ↔ (j = i ∧ (w = u ∨ w = v)) ∨ w ∈ usedV N j := by
  rw [usedV_addEdge]; split_ifs with hji <;> simp [hji, or_assoc]

lemma mem_usedV_addStar {N : Col7 → Spc} {u : Pt} {K : Finset Col7} {f : Col7 → Pt} {j : Col7} {w : Pt} :
    w ∈ usedV (addStar N u K f) j ↔ (j ∈ K ∧ (w = u ∨ w = f j)) ∨ w ∈ usedV N j := by
  rw [usedV_addStar]; split_ifs with hj <;> simp [hj, or_assoc]

lemma mem_usedEdges_addEdge {N : Col7 → Spc} {i : Col7} {u v : Pt} {e : Blk} :
    e ∈ usedEdges (addEdge N i u v) ↔ e = {u, v} ∨ e ∈ usedEdges N := by
  rw [usedEdges_addEdge, mem_insert]

lemma pair_ne_of_not_mem {a b c d : Pt} (h : a ≠ c ∧ a ≠ d) : ({a, b} : Blk) ≠ {c, d} := by
  intro heq
  have ha : a ∈ ({c, d} : Blk) := heq ▸ mem_insert_self a {b}
  rcases mem_insert.mp ha with h1 | h2
  · exact h.1 h1
  · exact h.2 (mem_singleton.mp h2)

lemma pair_eq_iff {a b c d : Pt} : ({a, b} : Blk) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Blk) := h ▸ mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Blk) := h ▸ mem_insert_of_mem (mem_singleton_self b)
    have hc : c ∈ ({a, b} : Blk) := h.symm ▸ mem_insert_self c {d}
    have hd : d ∈ ({a, b} : Blk) := h.symm ▸ mem_insert_of_mem (mem_singleton_self d)
    simp only [mem_insert, mem_singleton] at ha hb hc hd
    tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm a b


end E19M15Col5

namespace E19M15W9

open E19NineStar E19K7Core E19M15Absorb E19M15Balanced E19M15Col5

/-- Helper: if `S` is 3 pairwise disjoint 3-sets with `S.biUnion id = W9`, any 3-set `t` meeting every `a ∈ S`
is contained in `W9`. -/
private lemma subset_biUnion_of_meets_all {S : Spc} (hS3 : S.card = 3)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a b)
    {t : Blk} (ht3 : t.card = 3) (hmeet : ∀ a ∈ S, (t ∩ a).Nonempty) :
    t ⊆ S.biUnion id := by
  have hex : ∀ a ∈ S, ∃ v ∈ t, v ∈ a := fun a ha => by
    obtain ⟨v, hv⟩ := hmeet a ha; exact ⟨v, (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
  choose f hft hfa using hex
  let g : Blk → Pt := fun a => if h : a ∈ S then f a h else 0
  have hinj : Set.InjOn g (S : Set Blk) := fun a ha b hb hgeq => by
    simp only [g, dif_pos (mem_coe.mp ha), dif_pos (mem_coe.mp hb)] at hgeq
    by_contra hne
    exact disjoint_left.mp (hdisj a ha b hb hne) (hfa a ha) (hgeq ▸ hfa b hb)
  have hsub_t : S.image g ⊆ t := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv; simp only [g, dif_pos ha]; exact hft a ha
  have hsub_U : S.image g ⊆ S.biUnion id := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv; simp only [g, dif_pos ha]; exact mem_biUnion.mpr ⟨a, ha, hfa a ha⟩
  have hcard : (S.image g).card = 3 := by rw [card_image_of_injOn hinj, hS3]
  have heq : S.image g = t := eq_of_subset_of_card_le hsub_t (by omega)
  exact heq ▸ hsub_U

/-- Helper: if `A` is a subset of `W9` (`|W9| = 9`) and `T_sub` has 4 triples `⊆ W9` all containing `w ∈ W9`,
then EVERY `w' ∈ W9 \ {w}` shares a triple of `T_sub` with `w`! -/
private lemma w9_deg4_covers_all {T : Spc} (hT : Packing T) {W9 : Blk} (hW9 : W9.card = 9)
    {S : Spc} (hST : S ⊆ T) (hSW : ∀ t ∈ S, t ⊆ W9)
    {w : Pt} (hwW : w ∈ W9) (hSw : ∀ t ∈ S, w ∈ t) (hS4 : S.card = 4) :
    ∀ w' ∈ W9, w' ≠ w → ∃ t ∈ S, w ∈ t ∧ w' ∈ t := by
  let U : Blk := S.biUnion fun t => t.erase w
  have hU_sub : U ⊆ W9.erase w := fun v hv => by
    obtain ⟨t, htS, hvt⟩ := mem_biUnion.mp hv
    exact mem_erase.mpr ⟨(mem_erase.mp hvt).1, hSW t htS (mem_erase.mp hvt).2⟩
  have hU_disj : Set.PairwiseDisjoint (S : Set Blk) (fun t => t.erase w) := fun t1 ht1 t2 ht2 hne =>
    disjoint_left.mpr fun v hv1 hv2 => by
      have hvw := (mem_erase.mp hv1).1
      have hsub : ({w, v} : Blk) ⊆ t1 ∩ t2 := fun z hz => by
        rcases mem_insert.mp hz with rfl | h
        · exact mem_inter.mpr ⟨hSw t1 ht1, hSw t2 ht2⟩
        · exact mem_inter.mpr ⟨mem_singleton.mp h ▸ (mem_erase.mp hv1).2, mem_singleton.mp h ▸ (mem_erase.mp hv2).2⟩
      have h2 : 2 ≤ (t1 ∩ t2).card := (card_pair hvw.symm).symm ▸ card_le_card hsub
      have h1 := Packing.linear hT t1 (hST ht1) t2 (hST ht2) hne
      omega
  have hU_card : U.card = 8 := by
    rw [show U = S.biUnion (fun t => t.erase w) from rfl, card_biUnion hU_disj]
    have h2 : ∀ t ∈ S, (t.erase w).card = 2 := fun t ht => by
      rw [card_erase_of_mem (hSw t ht), Packing.size hT t (hST ht)]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, hS4]
  have hU_eq : U = W9.erase w := eq_of_subset_of_card_le hU_sub (by rw [card_erase_of_mem hwW, hW9]; omega)
  intro w' hw'W hne
  have : w' ∈ U := hU_eq ▸ mem_erase.mpr ⟨hne, hw'W⟩
  obtain ⟨t, htS, hw't⟩ := mem_biUnion.mp this
  exact ⟨t, htS, hSw t htS, (mem_erase.mp hw't).2⟩

set_option maxHeartbeats 800000 in
/-- Main solver for `HasW9Split T`. -/
theorem solve_w9_split {T : Spc} (hT : Packing T) {x : Pt} (hx : d T x = 1)
    (huniq : ∀ y, d T y = 1 → y = x) (h15 : T.card = 15)
    (hR2 : (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 2)
    (hRout : (univ.filter fun y => y ≠ x ∧ d T y = 2).card = 2 →
      ∀ y, d T y = 2 → ∀ t ∈ T, x ∈ t → y ∉ t)
    (hw9 : T.card = 15 ∧
      ∃ (C0_big C0 C1 C2 C3 : Finset (Finset (Fin 12))),
        C0_big ⊆ T ∧ C0_big.card = 3 ∧
        (∀ a ∈ C0_big, ∀ b ∈ C0_big, a ≠ b → Disjoint a b) ∧
        C0 ⊆ T \ C0_big ∧ C1 ⊆ T \ C0_big ∧ C2 ⊆ T \ C0_big ∧ C3 ⊆ T \ C0_big ∧
        C0.card = 1 ∧ C1.card = 3 ∧ C2.card = 3 ∧ C3.card = 3 ∧
        Disjoint C0 C1 ∧ Disjoint C0 C2 ∧ Disjoint C0 C3 ∧
        Disjoint C1 C2 ∧ Disjoint C1 C3 ∧ Disjoint C2 C3 ∧
        (∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → Disjoint a b) ∧
        (∀ a ∈ C2, ∀ b ∈ C2, a ≠ b → Disjoint a b) ∧
        (∀ a ∈ C3, ∀ b ∈ C3, a ≠ b → Disjoint a b) ∧
        (∀ a ∈ C0, ∀ b ∈ C1, (a ∩ b).Nonempty) ∧
        (∀ a ∈ C0, ∀ b ∈ C2, (a ∩ b).Nonempty) ∧
        (∀ a ∈ C0, ∀ b ∈ C3, (a ∩ b).Nonempty) ∧
        (∀ a ∈ C1, ∀ b ∈ C2, (a ∩ b).Nonempty) ∧
        (∀ a ∈ C1, ∀ b ∈ C3, (a ∩ b).Nonempty) ∧
        (∀ a ∈ C2, ∀ b ∈ C3, (a ∩ b).Nonempty)) :
    SaturatedRecovery T := by
  let R : Blk := univ.filter fun y => y ≠ x ∧ d T y = 2
  change R.card ≤ 2 at hR2
  obtain ⟨tx, htx_mem⟩ := card_pos.mp (by rw [show (T.filter fun e => x ∈ e).card = 1 from hx]; decide)
  have htxT : tx ∈ T := (mem_filter.mp htx_mem).1
  have hxtx : x ∈ tx := (mem_filter.mp htx_mem).2
  have htx3 : tx.card = 3 := Packing.size hT tx htxT
  have htx_uniq : ∀ t ∈ T, x ∈ t → t = tx := fun t ht hxt =>
    card_le_one.mp (le_of_eq hx) t (mem_filter.mpr ⟨ht, hxt⟩) tx (mem_filter.mpr ⟨htxT, hxtx⟩)
  obtain ⟨_, C0_big, C0, C1, C2, C3, hC0bT, hC0b3, hC0b_disj,
    hC0s, hC1s, hC2s, hC3s, hC0_1, hC1_3, hC2_3, hC3_3,
    hd01, hd02, hd03, hd12, hd13, hd23, hC1d, hC2d, hC3d,
    hm01, hm02, hm03, hm12, hm13, hm23⟩ := hw9
  have hC0T : C0 ⊆ T := hC0s.trans sdiff_subset
  have hC1T : C1 ⊆ T := hC1s.trans sdiff_subset
  have hC2T : C2 ⊆ T := hC2s.trans sdiff_subset
  have hC3T : C3 ⊆ T := hC3s.trans sdiff_subset
  obtain ⟨t0, ht0eq⟩ := card_eq_one.mp hC0_1
  have ht0C0 : t0 ∈ C0 := ht0eq ▸ mem_singleton_self t0
  have ht0T : t0 ∈ T := hC0T ht0C0
  have ht03 : t0.card = 3 := Packing.size hT t0 ht0T
  let W9 : Blk := C1.biUnion id
  have hW9_9 : W9.card = 9 := by
    rw [show W9 = C1.biUnion id from rfl, card_biUnion (t := id) (fun a ha b hb hab => hC1d a ha b hb hab)]
    rw [sum_congr rfl (fun t ht => show (id t).card = 3 from Packing.size hT t (hC1T ht)), sum_const, smul_eq_mul, hC1_3]
  have hC1_subW : ∀ t ∈ C1, t ⊆ W9 := fun t ht v hv => mem_biUnion.mpr ⟨t, ht, hv⟩
  have hC2_subW : ∀ t ∈ C2, t ⊆ W9 := fun t ht =>
    subset_biUnion_of_meets_all hC1_3 hC1d (Packing.size hT t (hC2T ht))
      (fun a ha => by rw [inter_comm]; exact hm12 a ha t ht)
  have hC3_subW : ∀ t ∈ C3, t ⊆ W9 := fun t ht =>
    subset_biUnion_of_meets_all hC1_3 hC1d (Packing.size hT t (hC3T ht))
      (fun a ha => by rw [inter_comm]; exact hm13 a ha t ht)
  have ht0_subW : t0 ⊆ W9 :=
    subset_biUnion_of_meets_all hC1_3 hC1d ht03 (fun a ha => hm01 t0 ht0C0 a ha)
  have hC2_eqW : C2.biUnion id = W9 := by
    have hsub : C2.biUnion id ⊆ W9 := fun v hv => by obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv; exact hC2_subW t ht hvt
    have hc : (C2.biUnion id).card = 9 := by
      rw [card_biUnion (t := id) (fun a ha b hb hab => hC2d a ha b hb hab),
        sum_congr rfl (fun t ht => show (id t).card = 3 from Packing.size hT t (hC2T ht)), sum_const, smul_eq_mul, hC2_3]
    exact eq_of_subset_of_card_le hsub (by omega)
  have hC3_eqW : C3.biUnion id = W9 := by
    have hsub : C3.biUnion id ⊆ W9 := fun v hv => by obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv; exact hC3_subW t ht hvt
    have hc : (C3.biUnion id).card = 9 := by
      rw [card_biUnion (t := id) (fun a ha b hb hab => hC3d a ha b hb hab),
        sum_congr rfl (fun t ht => show (id t).card = 3 from Packing.size hT t (hC3T ht)), sum_const, smul_eq_mul, hC3_3]
    exact eq_of_subset_of_card_le hsub (by omega)
  -- Every w ∈ W9 has d T w ≥ 3!
  have hW9_deg3 : ∀ w ∈ W9, 3 ≤ d T w := fun w hw => by
    obtain ⟨t1, ht1C1, hwt1⟩ := mem_biUnion.mp hw
    obtain ⟨t2, ht2C2, hwt2⟩ := mem_biUnion.mp (hC2_eqW.symm ▸ hw)
    obtain ⟨t3, ht3C3, hwt3⟩ := mem_biUnion.mp (hC3_eqW.symm ▸ hw)
    have h12 : t1 ≠ t2 := fun h => disjoint_left.mp hd12 ht1C1 (h ▸ ht2C2)
    have h13 : t1 ≠ t3 := fun h => disjoint_left.mp hd13 ht1C1 (h ▸ ht3C3)
    have h23 : t2 ≠ t3 := fun h => disjoint_left.mp hd23 ht2C2 (h ▸ ht3C3)
    have hsub : ({t1, t2, t3} : Spc) ⊆ T.filter (fun e => w ∈ e) := fun t ht => by
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hC1T ht1C1, hwt1⟩
      · exact mem_filter.mpr ⟨hC2T ht2C2, hwt2⟩
      · exact mem_filter.mpr ⟨hC3T ht3C3, hwt3⟩
    have hc3 : ({t1, t2, t3} : Spc).card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    exact hc3 ▸ card_le_card hsub
  have hx_nW9 : x ∉ W9 := fun h => by have := hW9_deg3 x h; omega
  have hR_nW9 : ∀ y : Pt, d T y = 2 → y ∉ W9 := fun y hy h => by have := hW9_deg3 y h; omega
  -- univ \ W9 has card 3, contains x, so (univ \ W9).erase x = {u, v}!
  have hout3 : (univ \ W9).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hW9_9]
  have hx_out : x ∈ univ \ W9 := mem_sdiff.mpr ⟨mem_univ _, hx_nW9⟩
  have huv_card : ((univ \ W9).erase x).card = 2 := by rw [card_erase_of_mem hx_out, hout3]
  obtain ⟨u, v, huv, huveq⟩ := card_eq_two.mp huv_card
  have hu_er : u ∈ (univ \ W9).erase x := huveq ▸ by simp
  have hv_er : v ∈ (univ \ W9).erase x := huveq ▸ by simp
  have hux : u ≠ x := (mem_erase.mp hu_er).1
  have hvx : v ≠ x := (mem_erase.mp hv_er).1
  have hu_nW9 : u ∉ W9 := (mem_sdiff.mp (mem_erase.mp hu_er).2).2
  have hv_nW9 : v ∉ W9 := (mem_sdiff.mp (mem_erase.mp hv_er).2).2
  have hout_eq : univ \ W9 = {x, u, v} := by
    ext z; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      · right
        have : z ∈ (univ \ W9).erase x := mem_erase.mpr ⟨hzx, mem_sdiff.mpr ⟨mem_univ _, hz⟩⟩
        rw [huveq] at this; simpa using this
    · rintro (rfl | rfl | rfl); exact hx_nW9; exact hu_nW9; exact hv_nW9
  have hR_sub_uv : ∀ y : Pt, d T y = 2 → y = u ∨ y = v := fun y hy => by
    have hyx : y ≠ x := fun h => by rw [h] at hy; omega
    have : y ∈ (univ \ W9).erase x := mem_erase.mpr ⟨hyx, mem_sdiff.mpr ⟨mem_univ _, hR_nW9 y hy⟩⟩
    rw [huveq] at this; simpa using this
  -- Every w ∈ t0 shares a triple in C0 ∪ C1 ∪ C2 ∪ C3 with EVERY w' ∈ W9 \ {w}!
  let Wset : Spc := C0 ∪ C1 ∪ C2 ∪ C3
  have hWsetT : Wset ⊆ T := union_subset (union_subset (union_subset hC0T hC1T) hC2T) hC3T
  have hWset_disj_C0b : Disjoint C0_big Wset := by
    rw [disjoint_left]; intro t ht hW
    simp only [Wset, mem_union] at hW
    rcases hW with ((h | h) | h) | h
    · exact (mem_sdiff.mp (hC0s h)).2 ht
    · exact (mem_sdiff.mp (hC1s h)).2 ht
    · exact (mem_sdiff.mp (hC2s h)).2 ht
    · exact (mem_sdiff.mp (hC3s h)).2 ht
  have hWset10 : Wset.card = 10 := by
    have hd012 : Disjoint (C0 ∪ C1) C2 := disjoint_union_left.mpr ⟨hd02, hd12⟩
    have hd0123 : Disjoint (C0 ∪ C1 ∪ C2) C3 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
    rw [show Wset = C0 ∪ C1 ∪ C2 ∪ C3 from rfl, card_union_of_disjoint hd0123,
      card_union_of_disjoint hd012, card_union_of_disjoint hd01, hC0_1, hC1_3, hC2_3, hC3_3]
  have ht0_covers : ∀ w ∈ t0, ∀ w' ∈ W9, w' ≠ w → ∃ t ∈ Wset, w ∈ t ∧ w' ∈ t := fun w hwt0 w' hw' hne => by
    have hwW : w ∈ W9 := ht0_subW hwt0
    obtain ⟨t1, ht1C1, hwt1⟩ := mem_biUnion.mp hwW
    obtain ⟨t2, ht2C2, hwt2⟩ := mem_biUnion.mp (hC2_eqW.symm ▸ hwW)
    obtain ⟨t3, ht3C3, hwt3⟩ := mem_biUnion.mp (hC3_eqW.symm ▸ hwW)
    have h01 : t0 ≠ t1 := fun h => disjoint_left.mp hd01 ht0C0 (h ▸ ht1C1)
    have h02 : t0 ≠ t2 := fun h => disjoint_left.mp hd02 ht0C0 (h ▸ ht2C2)
    have h03 : t0 ≠ t3 := fun h => disjoint_left.mp hd03 ht0C0 (h ▸ ht3C3)
    have h12 : t1 ≠ t2 := fun h => disjoint_left.mp hd12 ht1C1 (h ▸ ht2C2)
    have h13 : t1 ≠ t3 := fun h => disjoint_left.mp hd13 ht1C1 (h ▸ ht3C3)
    have h23 : t2 ≠ t3 := fun h => disjoint_left.mp hd23 ht2C2 (h ▸ ht3C3)
    let Sw : Spc := {t0, t1, t2, t3}
    have hSw_sub : Sw ⊆ Wset := fun t ht => by
      simp only [Sw, mem_insert, mem_singleton, Wset, mem_union] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl ht0C0))
      · exact Or.inl (Or.inl (Or.inr ht1C1))
      · exact Or.inl (Or.inr ht2C2)
      · exact Or.inr ht3C3
    have hSw_4 : Sw.card = 4 := by
      rw [show Sw = {t0, t1, t2, t3} from rfl, card_insert_of_notMem (by simp [h01, h02, h03]),
        card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    obtain ⟨t, htSw, h1, h2⟩ := w9_deg4_covers_all hT hW9_9 (hSw_sub.trans hWsetT)
      (fun t ht => by
        simp only [Sw, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ht0_subW
        · exact hC1_subW t ht1C1
        · exact hC2_subW t ht2C2
        · exact hC3_subW t ht3C3)
      hwW (fun t ht => by
        simp only [Sw, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption) hSw_4 w' hw' hne
    exact ⟨t, hSw_sub htSw, h1, h2⟩
  -- Key corollary: any t ∈ T \ Wset meeting t0 has (t ∩ W9).card = 1, hence (t ∩ {x, u, v}).card = 2!
  have hmeet_t0_out2 : ∀ t ∈ T, t ∉ Wset → (t ∩ t0).Nonempty → (t ∩ ({x, u, v} : Blk)).card = 2 := by
    intro t htT htW ⟨w, hw⟩
    have hwt := (mem_inter.mp hw).1
    have hwt0 := (mem_inter.mp hw).2
    have hW9_1 : (t ∩ W9).card = 1 := by
      have hsub : t ∩ W9 ⊆ {w} := fun w' hw' => by
        rw [mem_singleton]; by_contra hne
        obtain ⟨t', ht'W, hwt', hw't'⟩ := ht0_covers w hwt0 w' (mem_inter.mp hw').2 hne
        have hne_tt' : t ≠ t' := fun h => htW (h ▸ ht'W)
        have h2 : 2 ≤ (t ∩ t').card := by
          have hsub2 : ({w, w'} : Blk) ⊆ t ∩ t' := fun z hz => by
            rcases mem_insert.mp hz with rfl | h
            · exact mem_inter.mpr ⟨hwt, hwt'⟩
            · exact mem_inter.mpr ⟨(mem_singleton.mp h ▸ (mem_inter.mp hw').1), (mem_singleton.mp h ▸ hw't')⟩
          exact (card_pair (Ne.symm hne)).symm ▸ card_le_card hsub2
        have h1 := Packing.linear hT t htT t' (hWsetT ht'W) hne_tt'
        omega
      have hw_in : w ∈ t ∩ W9 := mem_inter.mpr ⟨hwt, ht0_subW hwt0⟩
      have heq : t ∩ W9 = {w} := eq_of_subset_of_card_le hsub (by rw [card_singleton]; exact card_pos.mpr ⟨w, hw_in⟩)
      rw [heq, card_singleton]
    have hpart := card_sdiff_add_card_inter t W9
    have hsdiff_eq : t \ W9 = t ∩ ({x, u, v} : Blk) := by
      ext z; rw [mem_sdiff, mem_inter, ← hout_eq, mem_sdiff]; simp
    rw [hsdiff_eq, Packing.size hT t htT, hW9_1] at hpart; omega
  -- E2 = T \ (C0_big ∪ Wset) has card 2!
  let E2 : Spc := T \ (C0_big ∪ Wset)
  have hE2_2 : E2.card = 2 := by
    have hsub : C0_big ∪ Wset ⊆ T := union_subset hC0bT hWsetT
    rw [show E2 = T \ (C0_big ∪ Wset) from rfl, card_sdiff_of_subset hsub,
      card_union_of_disjoint hWset_disj_C0b, hC0b3, hWset10, h15]
  obtain ⟨ea, eb, heab, hE2eq⟩ := card_eq_two.mp hE2_2
  have heaE2 : ea ∈ E2 := hE2eq ▸ by simp
  have hebE2 : eb ∈ E2 := hE2eq ▸ by simp
  -- Helper: if some t_uv ∈ E2 has {u, v} ⊆ t_uv AND tx ∈ E2, impossible (C0_big.biUnion id ⊆ (W9 \ t0) ∪ {u, v}, 9 ≤ 8)!
  have hno_uv_when_tx_E2 : ∀ e_x e_uv : Blk, e_x ∈ E2 → e_uv ∈ E2 → x ∈ e_x → u ∈ e_uv → v ∈ e_uv → False := by
    intro e_x e_uv hexE heuvE hxe hue hve
    have hexT : e_x ∈ T := (mem_sdiff.mp hexE).1
    have heuvT : e_uv ∈ T := (mem_sdiff.mp heuvE).1
    have hsub8 : C0_big.biUnion id ⊆ (W9 \ t0) ∪ ({u, v} : Blk) := fun z hz => by
      obtain ⟨t, htC0b, hzt⟩ := mem_biUnion.mp hz
      have htT : t ∈ T := hC0bT htC0b
      have htx_ne : t ≠ e_x := fun h => (mem_sdiff.mp hexE).2 (mem_union_left _ (h ▸ htC0b))
      have htuv_ne : t ≠ e_uv := fun h => (mem_sdiff.mp heuvE).2 (mem_union_left _ (h ▸ htC0b))
      have hntx : x ∉ t := fun hxt => htx_ne ((htx_uniq t htT hxt).trans (htx_uniq e_x hexT hxe).symm)
      have hnuv : ¬ (u ∈ t ∧ v ∈ t) := fun ⟨hut, hvt⟩ => by
        have hsub2 : ({u, v} : Blk) ⊆ t ∩ e_uv := fun w hw => by
          rcases mem_insert.mp hw with rfl | h
          · exact mem_inter.mpr ⟨hut, hue⟩
          · exact mem_inter.mpr ⟨mem_singleton.mp h ▸ hvt, mem_singleton.mp h ▸ hve⟩
        have h2 : 2 ≤ (t ∩ e_uv).card := (card_pair huv).symm ▸ card_le_card hsub2
        have h1 := Packing.linear hT t htT e_uv heuvT htuv_ne
        omega
      have hout_le1 : (t ∩ ({x, u, v} : Blk)).card ≤ 1 := by
        by_contra! h2
        have hsub : t ∩ ({x, u, v} : Blk) ⊆ {u, v} := fun w hw => by
          have h1 := (mem_inter.mp hw).1; have h2' := (mem_inter.mp hw).2
          rcases mem_insert.mp h2' with rfl | h'; exact (hntx h1).elim; exact h'
        have heq : t ∩ ({x, u, v} : Blk) = {u, v} := eq_of_subset_of_card_le hsub (by rw [card_pair huv]; omega)
        exact hnuv ⟨(mem_inter.mp (heq ▸ mem_insert_self u {v})).1,
          (mem_inter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self v))).1⟩
      have hnt0 : Disjoint t t0 := by
        rw [disjoint_iff_inter_eq_empty]; by_contra hne
        have htW : t ∉ Wset := fun h => disjoint_left.mp hWset_disj_C0b htC0b h
        have h2 := hmeet_t0_out2 t htT htW (nonempty_iff_ne_empty.mpr hne)
        omega
      by_cases hzW : z ∈ W9
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hzW, disjoint_left.mp hnt0 hzt⟩)
      · have : z ∈ univ \ W9 := mem_sdiff.mpr ⟨mem_univ _, hzW⟩
        rw [hout_eq] at this
        rcases mem_insert.mp this with rfl | h
        · exact (hntx hzt).elim
        · exact mem_union_right _ h
    have h9 : (C0_big.biUnion id).card = 9 := by
      rw [card_biUnion (t := id) (fun a ha b hb hab => hC0b_disj a ha b hb hab),
        sum_congr rfl (fun t ht => show (id t).card = 3 from Packing.size hT t (hC0bT ht)), sum_const, smul_eq_mul, hC0b3]
    have h8 : ((W9 \ t0) ∪ ({u, v} : Blk)).card ≤ 8 :=
      (card_union_le _ _).trans (by rw [card_sdiff_of_subset ht0_subW, hW9_9, ht03, card_pair huv])
    have := card_le_card hsub8; omega
  -- Corollary 1: tx ≠ {x, u, v} (so u ∉ tx ∨ v ∉ tx)!
  have htx_ne_xuv : u ∉ tx ∨ v ∉ tx := by
    by_contra! huv_tx
    obtain ⟨hutx, hvtx⟩ := huv_tx
    by_cases htxE2 : tx ∈ E2
    · exact hno_uv_when_tx_E2 tx tx htxE2 htxE2 hxtx hutx hvtx
    · have htx_nW : tx ∉ Wset := fun h => by
        have hsub : tx ⊆ W9 := by
          simp only [Wset, mem_union] at h
          rcases h with ((h | h) | h) | h
          · rw [ht0eq] at h; rw [mem_singleton.mp h]; exact ht0_subW
          · exact hC1_subW tx h
          · exact hC2_subW tx h
          · exact hC3_subW tx h
        exact hx_nW9 (hsub hxtx)
      have htx_C0b : tx ∈ C0_big := by
        by_contra hn; exact htxE2 (mem_sdiff.mpr ⟨htxT, fun hm => by
          rcases mem_union.mp hm with h1 | h2; exact hn h1; exact htx_nW h2⟩)
      have htx_eq_xuv : tx = {x, u, v} := by
        have hsub : ({x, u, v} : Blk) ⊆ tx := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have hc : ({x, u, v} : Blk).card = 3 := by rw [card_insert_of_notMem (by simp [hux.symm, hvx.symm]), card_pair huv]
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      -- The other 2 triples B, C ∈ C0_big.erase tx lie inside W9 \ t0!
      have her2 : (C0_big.erase tx).card = 2 := by rw [card_erase_of_mem htx_C0b, hC0b3]
      obtain ⟨B, C, hBC, hBCeq⟩ := card_eq_two.mp her2
      have hBC_sub : ∀ t ∈ C0_big.erase tx, t ⊆ W9 \ t0 := fun t ht => by
        have hne := (mem_erase.mp ht).1
        have htC := (mem_erase.mp ht).2
        have hdt := hC0b_disj t htC tx htx_C0b hne
        rw [htx_eq_xuv] at hdt
        have hnt0 : Disjoint t t0 := by
          rw [disjoint_iff_inter_eq_empty]; by_contra hnon
          have h2 := hmeet_t0_out2 t (hC0bT htC) (fun h => disjoint_left.mp hWset_disj_C0b htC h) (nonempty_iff_ne_empty.mpr hnon)
          rw [disjoint_iff_inter_eq_empty.mp hdt] at h2; simp at h2
        intro z hz
        have hzW : z ∈ W9 := by
          by_contra hn; have : z ∈ univ \ W9 := mem_sdiff.mpr ⟨mem_univ _, hn⟩
          rw [hout_eq] at this; exact disjoint_left.mp hdt hz this
        exact mem_sdiff.mpr ⟨hzW, disjoint_left.mp hnt0 hz⟩
      have hB_in : B ∈ C0_big.erase tx := hBCeq ▸ by simp
      have hC_in : C ∈ C0_big.erase tx := hBCeq ▸ by simp
      have hBUC : B ∪ C = W9 \ t0 := by
        have hsub : B ∪ C ⊆ W9 \ t0 := union_subset (hBC_sub B hB_in) (hBC_sub C hC_in)
        have h6 : (B ∪ C).card = 6 := by
          rw [card_union_of_disjoint (hC0b_disj B (mem_erase.mp hB_in).2 C (mem_erase.mp hC_in).2 hBC),
            Packing.size hT B (hC0bT (mem_erase.mp hB_in).2), Packing.size hT C (hC0bT (mem_erase.mp hC_in).2)]
        exact eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset ht0_subW, hW9_9, ht03]; omega)
      -- Now take ea ∈ E2: ea ∉ {tx, B, C} and ea ∉ Wset!
      -- ea meets {x, u, v} = tx in ≤ 1 point (linearity with tx), so |ea ∩ W9| ≥ 2!
      -- Pick w1 ≠ w2 ∈ ea ∩ W9! Wait: since |ea ∩ {x, u, v}| ≤ 1, Disjoint ea t0, so w1, w2 ∈ W9 \ t0 = B ∪ C!
      have heaT : ea ∈ T := (mem_sdiff.mp heaE2).1
      have hea_netx : ea ≠ tx := fun h => (mem_sdiff.mp heaE2).2 (mem_union_left _ (h ▸ htx_C0b))
      have hea_nW : ea ∉ Wset := fun h => (mem_sdiff.mp heaE2).2 (mem_union_right _ h)
      have hea_out1 : (ea ∩ ({x, u, v} : Blk)).card ≤ 1 := by
        rw [← htx_eq_xuv]; exact Packing.linear hT ea heaT tx htxT hea_netx
      have hea_nt0 : Disjoint ea t0 := by
        rw [disjoint_iff_inter_eq_empty]; by_contra hne
        have := hmeet_t0_out2 ea heaT hea_nW (nonempty_iff_ne_empty.mpr hne); omega
      have hea_W9_ge2 : 2 ≤ (ea ∩ W9).card := by
        have hpart := card_sdiff_add_card_inter ea W9
        have hsdiff_eq : ea \ W9 = ea ∩ ({x, u, v} : Blk) := by ext z; rw [mem_sdiff, mem_inter, ← hout_eq, mem_sdiff]; simp
        rw [hsdiff_eq, Packing.size hT ea heaT] at hpart; omega
      obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < (ea ∩ W9).card)
      have hw1_in : w1 ∈ B ∪ C := hBUC.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp hw1).2, disjoint_left.mp hea_nt0 (mem_inter.mp hw1).1⟩
      -- Every w1 ∈ B (or C) has 4 triples in C1 ∪ C2 ∪ C3 ∪ {B} (or {C}) ALL ⊆ W9, so shares a triple in Wset ∪ {B, C} with w2!
      have hex_t' : ∃ t' ∈ Wset ∪ C0_big, w1 ∈ t' ∧ w2 ∈ t' := by
        have hw1W : w1 ∈ W9 := (mem_inter.mp hw1).2
        obtain ⟨t1, ht1C1, hwt1⟩ := mem_biUnion.mp hw1W
        obtain ⟨t2, ht2C2, hwt2⟩ := mem_biUnion.mp (hC2_eqW.symm ▸ hw1W)
        obtain ⟨t3, ht3C3, hwt3⟩ := mem_biUnion.mp (hC3_eqW.symm ▸ hw1W)
        have h12 : t1 ≠ t2 := fun h => disjoint_left.mp hd12 ht1C1 (h ▸ ht2C2)
        have h13 : t1 ≠ t3 := fun h => disjoint_left.mp hd13 ht1C1 (h ▸ ht3C3)
        have h23 : t2 ≠ t3 := fun h => disjoint_left.mp hd23 ht2C2 (h ▸ ht3C3)
        have hpick : ∃ tB ∈ C0_big, w1 ∈ tB ∧ tB ⊆ W9 := by
          rcases mem_union.mp hw1_in with h1 | h2
          · exact ⟨B, (mem_erase.mp hB_in).2, h1, (hBC_sub B hB_in).trans sdiff_subset⟩
          · exact ⟨C, (mem_erase.mp hC_in).2, h2, (hBC_sub C hC_in).trans sdiff_subset⟩
        obtain ⟨tB, htBC, hw1B, htBW⟩ := hpick
        have hB1 : tB ≠ t1 := fun h => disjoint_left.mp hWset_disj_C0b htBC (by rw [h]; simp [Wset, ht1C1])
        have hB2 : tB ≠ t2 := fun h => disjoint_left.mp hWset_disj_C0b htBC (by rw [h]; simp [Wset, ht2C2])
        have hB3 : tB ≠ t3 := fun h => disjoint_left.mp hWset_disj_C0b htBC (by rw [h]; simp [Wset, ht3C3])
        let Sw : Spc := {tB, t1, t2, t3}
        have hSw_sub : Sw ⊆ Wset ∪ C0_big := fun t ht => by
          simp only [Sw, mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact mem_union_right _ htBC
          · exact mem_union_left _ (by simp [Wset, ht1C1])
          · exact mem_union_left _ (by simp [Wset, ht2C2])
          · exact mem_union_left _ (by simp [Wset, ht3C3])
        have hSw4 : Sw.card = 4 := by
          rw [show Sw = {tB, t1, t2, t3} from rfl, card_insert_of_notMem (by simp [hB1, hB2, hB3]),
            card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
        obtain ⟨t', ht'Sw, h1', h2'⟩ := w9_deg4_covers_all hT hW9_9 (hSw_sub.trans (union_subset hWsetT hC0bT))
          (fun t ht => by
            simp only [Sw, mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl
            · exact htBW
            · exact hC1_subW t ht1C1
            · exact hC2_subW t ht2C2
            · exact hC3_subW t ht3C3)
          hw1W (fun t ht => by simp only [Sw, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption)
          hSw4 w2 (mem_inter.mp hw2).2 hw12.symm
        exact ⟨t', hSw_sub ht'Sw, h1', h2'⟩
      obtain ⟨t', ht'U, hw1t', hw2t'⟩ := hex_t'
      have hne_eat' : ea ≠ t' := fun h => (mem_sdiff.mp heaE2).2 (by rw [h, union_comm]; exact ht'U)
      have h2 : 2 ≤ (ea ∩ t').card := by
        have hsub2 : ({w1, w2} : Blk) ⊆ ea ∩ t' := fun z hz => by
          rcases mem_insert.mp hz with rfl | h
          · exact mem_inter.mpr ⟨(mem_inter.mp hw1).1, hw1t'⟩
          · exact mem_inter.mpr ⟨mem_singleton.mp h ▸ (mem_inter.mp hw2).1, mem_singleton.mp h ▸ hw2t'⟩
        exact (card_pair hw12).symm ▸ card_le_card hsub2
      have h1 := Packing.linear hT ea heaT t' (union_subset hWsetT hC0bT ht'U) hne_eat'
      omega
  -- Corollary 2: order E2 = {e1, e2} so that Disjoint e2 t0 ∧ e2 ≠ tx!
  have hex_e12 : ∃ e1 e2 : Blk, E2 = {e1, e2} ∧ e1 ≠ e2 ∧ Disjoint e2 t0 ∧ x ∉ e2 := by
    have heaT : ea ∈ T := (mem_sdiff.mp heaE2).1
    have hebT : eb ∈ T := (mem_sdiff.mp hebE2).1
    have hea_nW : ea ∉ Wset := fun h => (mem_sdiff.mp heaE2).2 (mem_union_right _ h)
    have heb_nW : eb ∉ Wset := fun h => (mem_sdiff.mp hebE2).2 (mem_union_right _ h)
    by_cases hxa : x ∈ ea
    · have hxb : x ∉ eb := fun h => heab ((htx_uniq ea heaT hxa).trans (htx_uniq eb hebT h).symm)
      have hdb : Disjoint eb t0 := by
        rw [disjoint_iff_inter_eq_empty]; by_contra hne
        have h2 := hmeet_t0_out2 eb hebT heb_nW (nonempty_iff_ne_empty.mpr hne)
        have hsub : eb ∩ ({x, u, v} : Blk) ⊆ {u, v} := fun w hw => by
          rcases mem_insert.mp (mem_inter.mp hw).2 with rfl | h; exact (hxb (mem_inter.mp hw).1).elim; exact h
        have heq : eb ∩ ({x, u, v} : Blk) = {u, v} := eq_of_subset_of_card_le hsub (by rw [card_pair huv]; omega)
        exact hno_uv_when_tx_E2 ea eb heaE2 hebE2 hxa
          (mem_inter.mp (heq ▸ mem_insert_self u {v})).1
          (mem_inter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self v))).1
      exact ⟨ea, eb, hE2eq, heab, hdb, hxb⟩
    by_cases hxb : x ∈ eb
    · have hda : Disjoint ea t0 := by
        rw [disjoint_iff_inter_eq_empty]; by_contra hne
        have h2 := hmeet_t0_out2 ea heaT hea_nW (nonempty_iff_ne_empty.mpr hne)
        have hsub : ea ∩ ({x, u, v} : Blk) ⊆ {u, v} := fun w hw => by
          rcases mem_insert.mp (mem_inter.mp hw).2 with rfl | h; exact (hxa (mem_inter.mp hw).1).elim; exact h
        have heq : ea ∩ ({x, u, v} : Blk) = {u, v} := eq_of_subset_of_card_le hsub (by rw [card_pair huv]; omega)
        exact hno_uv_when_tx_E2 eb ea hebE2 heaE2 hxb
          (mem_inter.mp (heq ▸ mem_insert_self u {v})).1
          (mem_inter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self v))).1
      exact ⟨eb, ea, by rw [hE2eq, Finset.pair_comm], heab.symm, hda, hxa⟩
    · -- Neither ea nor eb contains x! So at least one is disjoint from t0 (otherwise both contain {u, v}, contradicting linearity)!
      by_cases hdb : Disjoint eb t0
      · exact ⟨ea, eb, hE2eq, heab, hdb, hxb⟩
      · have hda : Disjoint ea t0 := by
          rw [disjoint_iff_inter_eq_empty]; by_contra hne_a
          have hne_b : (eb ∩ t0).Nonempty := nonempty_iff_ne_empty.mpr (fun h => hdb (disjoint_iff_inter_eq_empty.mpr h))
          have h2a := hmeet_t0_out2 ea heaT hea_nW (nonempty_iff_ne_empty.mpr hne_a)
          have h2b := hmeet_t0_out2 eb hebT heb_nW hne_b
          have hsuba : ea ∩ ({x, u, v} : Blk) ⊆ {u, v} := fun w hw => by
            rcases mem_insert.mp (mem_inter.mp hw).2 with rfl | h; exact (hxa (mem_inter.mp hw).1).elim; exact h
          have hsubb : eb ∩ ({x, u, v} : Blk) ⊆ {u, v} := fun w hw => by
            rcases mem_insert.mp (mem_inter.mp hw).2 with rfl | h; exact (hxb (mem_inter.mp hw).1).elim; exact h
          have heqa : ea ∩ ({x, u, v} : Blk) = {u, v} := eq_of_subset_of_card_le hsuba (by rw [card_pair huv]; omega)
          have heqb : eb ∩ ({x, u, v} : Blk) = {u, v} := eq_of_subset_of_card_le hsubb (by rw [card_pair huv]; omega)
          have hsub2 : ({u, v} : Blk) ⊆ ea ∩ eb := fun w hw =>
            mem_inter.mpr ⟨(mem_inter.mp (heqa ▸ hw)).1, (mem_inter.mp (heqb ▸ hw)).1⟩
          have h2 := (card_pair huv).symm ▸ card_le_card hsub2
          have h1 := Packing.linear hT ea heaT eb hebT heab
          omega
        exact ⟨eb, ea, by rw [hE2eq, Finset.pair_comm], heab.symm, hda, hxa⟩
  obtain ⟨e1, e2, hE2_eq, he12, he2_disj_t0, hx_ne2⟩ := hex_e12
  have he1E2 : e1 ∈ E2 := hE2_eq ▸ by simp
  have he2E2 : e2 ∈ E2 := hE2_eq ▸ by simp
  have he1T : e1 ∈ T := (mem_sdiff.mp he1E2).1
  have he2T : e2 ∈ T := (mem_sdiff.mp he2E2).1
  -- Parameterized proper 7-coloring `colOf c1c` for ANY `c1c ∈ C1`!
  let colOf : Blk → ↑T → Col7 := fun c1c t =>
    if t.1 ∈ C0_big then (0 : Col7)
    else if t.1 ∈ C1 then (if t.1 = c1c then (6 : Col7) else (1 : Col7))
    else if t.1 ∈ C2 then (2 : Col7)
    else if t.1 ∈ C3 then (3 : Col7)
    else if t.1 = t0 ∨ t.1 = e2 then (4 : Col7)
    else (5 : Col7)
  have he1_only : ∀ t : ↑T, t.1 ∉ C0_big → t.1 ∉ C1 → t.1 ∉ C2 → t.1 ∉ C3 → ¬ (t.1 = t0 ∨ t.1 = e2) → t.1 = e1 := by
    intro t h0 h1 h2 h3 h4
    have htE2 : t.1 ∈ E2 := mem_sdiff.mpr ⟨t.2, fun hm => by
      rcases mem_union.mp hm with hc0 | hw
      · exact h0 hc0
      · simp only [Wset, mem_union] at hw
        rcases hw with ((hc | hc) | hc) | hc
        · rw [ht0eq] at hc; exact h4 (Or.inl (mem_singleton.mp hc))
        · exact h1 hc
        · exact h2 hc
        · exact h3 hc⟩
    rw [hE2_eq] at htE2; rcases mem_insert.mp htE2 with h | h
    · exact h
    · exact (h4 (Or.inr (mem_singleton.mp h))).elim
  have hcol_cases : ∀ (c1c : Blk) (t : ↑T),
      (colOf c1c t = 0 ∧ t.1 ∈ C0_big) ∨
      (colOf c1c t = 6 ∧ t.1 ∈ C1 ∧ t.1 = c1c) ∨
      (colOf c1c t = 1 ∧ t.1 ∈ C1 ∧ t.1 ≠ c1c) ∨
      (colOf c1c t = 2 ∧ t.1 ∈ C2) ∨
      (colOf c1c t = 3 ∧ t.1 ∈ C3) ∨
      (colOf c1c t = 4 ∧ (t.1 = t0 ∨ t.1 = e2)) ∨
      (colOf c1c t = 5 ∧ t.1 = e1) := fun c1c t => by
    dsimp only [colOf]
    by_cases h0 : t.1 ∈ C0_big
    · left; exact ⟨if_pos h0, h0⟩
    rw [if_neg h0]; right
    by_cases h1 : t.1 ∈ C1
    · rw [if_pos h1]
      by_cases hc : t.1 = c1c
      · left; exact ⟨if_pos hc, h1, hc⟩
      · right; left; exact ⟨if_neg hc, h1, hc⟩
    rw [if_neg h1]; right; right
    by_cases h2 : t.1 ∈ C2
    · left; exact ⟨if_pos h2, h2⟩
    rw [if_neg h2]; right
    by_cases h3 : t.1 ∈ C3
    · left; exact ⟨if_pos h3, h3⟩
    rw [if_neg h3]; right
    by_cases h4 : t.1 = t0 ∨ t.1 = e2
    · left; exact ⟨if_pos h4, h4⟩
    rw [if_neg h4]; right
    exact ⟨rfl, he1_only t h0 h1 h2 h3 h4⟩
  have hcl0 : ∀ c1c (t : ↑T), colOf c1c t = (0 : Col7) → t.1 ∈ C0_big := fun c1c t ht => by
    rcases hcol_cases c1c t with ⟨_, h⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact h
    all_goals rw [h'] at ht; exact absurd ht (by decide)
  have hcl1 : ∀ c1c (t : ↑T), colOf c1c t = (1 : Col7) → t.1 ∈ C1 ∧ t.1 ≠ c1c := fun c1c t ht => by
    rcases hcol_cases c1c t with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · exact h
    all_goals rw [h'] at ht; exact absurd ht (by decide)
  have hcl2 : ∀ c1c (t : ↑T), colOf c1c t = (2 : Col7) → t.1 ∈ C2 := fun c1c t ht => by
    rcases hcol_cases c1c t with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · exact h
    all_goals rw [h'] at ht; exact absurd ht (by decide)
  have hcl3 : ∀ c1c (t : ↑T), colOf c1c t = (3 : Col7) → t.1 ∈ C3 := fun c1c t ht => by
    rcases hcol_cases c1c t with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · exact h
    all_goals rw [h'] at ht; exact absurd ht (by decide)
  have hcl4 : ∀ c1c (t : ↑T), colOf c1c t = (4 : Col7) → t.1 = t0 ∨ t.1 = e2 := fun c1c t ht => by
    rcases hcol_cases c1c t with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h⟩ | ⟨h', _⟩
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · exact h
    · rw [h'] at ht; exact absurd ht (by decide)
  have hcl5 : ∀ c1c (t : ↑T), colOf c1c t = (5 : Col7) → t.1 = e1 := fun c1c t ht => by
    rcases hcol_cases c1c t with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h⟩
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · rw [h'] at ht; exact absurd ht (by decide)
    · exact h
  have hcl6 : ∀ c1c (t : ↑T), colOf c1c t = (6 : Col7) → t.1 = c1c := fun c1c t ht => by
    rcases hcol_cases c1c t with ⟨h', _⟩ | ⟨_, _, h⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · rw [h'] at ht; exact absurd ht (by decide)
    · exact h
    all_goals rw [h'] at ht; exact absurd ht (by decide)
  have hcol_proper : ∀ c1c ∈ C1, ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → colOf c1c A ≠ colOf c1c B := by
    intro c1c _ A B hne hmeet heq
    have hne_val : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    have hnot_disj : ¬ Disjoint A.1 B.1 := fun hd =>
      not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd) hmeet
    rcases hcol_cases c1c A with ⟨h, hA⟩ | ⟨h, _, hA⟩ | ⟨h, hA, _⟩ | ⟨h, hA⟩ | ⟨h, hA⟩ | ⟨h, hA⟩ | ⟨h, hA⟩
    · exact hnot_disj (hC0b_disj A.1 hA B.1 (hcl0 c1c B (heq.symm.trans h)) hne_val)
    · exact hne_val (hA.trans (hcl6 c1c B (heq.symm.trans h)).symm)
    · exact hnot_disj (hC1d A.1 hA B.1 (hcl1 c1c B (heq.symm.trans h)).1 hne_val)
    · exact hnot_disj (hC2d A.1 hA B.1 (hcl2 c1c B (heq.symm.trans h)) hne_val)
    · exact hnot_disj (hC3d A.1 hA B.1 (hcl3 c1c B (heq.symm.trans h)) hne_val)
    · rcases hA with h1 | h1 <;> rcases hcl4 c1c B (heq.symm.trans h) with h2 | h2
      · exact hne_val (h1.trans h2.symm)
      · exact hnot_disj (h1 ▸ h2 ▸ he2_disj_t0.symm)
      · exact hnot_disj (h1 ▸ h2 ▸ he2_disj_t0)
      · exact hne_val (h1.trans h2.symm)
    · exact hne_val (hA.trans (hcl5 c1c B (heq.symm.trans h)).symm)
  have hunc1 : ∀ c1c ∈ C1, ∀ w : Pt, w ∉ W9 ∨ w ∈ c1c → w ∈ uncV (colOf c1c) (1 : Col7) := fun c1c hc1c w hw =>
    mem_uncV.mpr fun t hct hwt => by
      obtain ⟨h1, h1c⟩ := hcl1 c1c t hct
      rcases hw with hnW | hwc
      · exact hnW (hC1_subW t.1 h1 hwt)
      · exact disjoint_left.mp (hC1d t.1 h1 c1c hc1c h1c) hwt hwc
  have hunc2 : ∀ c1c ∈ C1, ∀ w : Pt, w ∉ W9 → w ∈ uncV (colOf c1c) (2 : Col7) := fun c1c _ w hw =>
    mem_uncV.mpr fun t hct hwt => hw (hC2_subW t.1 (hcl2 c1c t hct) hwt)
  have hunc3 : ∀ c1c ∈ C1, ∀ w : Pt, w ∉ W9 → w ∈ uncV (colOf c1c) (3 : Col7) := fun c1c _ w hw =>
    mem_uncV.mpr fun t hct hwt => hw (hC3_subW t.1 (hcl3 c1c t hct) hwt)
  have hunc4_card : ∀ c1c ∈ C1, 6 ≤ (uncV (colOf c1c) (4 : Col7)).card := fun c1c _ => by
    refine card_uncV_ge6 hT ?_
    have hsub : colClass (colOf c1c) (4 : Col7) ⊆ {t0, e2} := fun t ht => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
      rcases hcl4 c1c a (mem_filter.mp ha).2 with h | h <;> simp [h]
    exact (card_le_card hsub).trans card_le_two
  have hunc4_x : ∀ c1c ∈ C1, x ∈ uncV (colOf c1c) (4 : Col7) := fun c1c _ =>
    mem_uncV.mpr fun t hct hxt => by
      rcases hcl4 c1c t hct with h | h
      · exact hx_nW9 (ht0_subW (h ▸ hxt))
      · exact hx_ne2 (h ▸ hxt)
  have hunc5_card : ∀ c1c ∈ C1, 9 ≤ (uncV (colOf c1c) (5 : Col7)).card := fun c1c _ => by
    refine card_uncV_ge9 hT ?_
    have hsub : colClass (colOf c1c) (5 : Col7) ⊆ {e1} := fun t ht => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
      exact mem_singleton.mpr (hcl5 c1c a (mem_filter.mp ha).2)
    exact (card_le_card hsub).trans (by simp)
  have hunc6 : ∀ c1c ∈ C1, ∀ w : Pt, w ∉ c1c → w ∈ uncV (colOf c1c) (6 : Col7) := fun c1c _ w hw =>
    mem_uncV.mpr fun t hct hwt => hw (hcl6 c1c t hct ▸ hwt)
  -- Helper: R.card = 0!
  by_cases hR0 : R.card = 0
  · have hnoR : ∀ y : Pt, d T y ≠ 2 := fun y hy => by
      have hyx : y ≠ x := fun h => by rw [h] at hy; omega
      have : y ∈ R := mem_filter.mpr ⟨mem_univ _, hyx, hy⟩
      rw [card_eq_zero.mp hR0] at this; exact notMem_empty y this
    have hex_u : ∃ z : Pt, z ≠ x ∧ z ∉ W9 ∧ z ∉ tx := by
      rcases htx_ne_xuv with hu | hv
      · exact ⟨u, hux, hu_nW9, hu⟩
      · exact ⟨v, hvx, hv_nW9, hv⟩
    obtain ⟨z0, hz0x, hz0nW, hz0ntx⟩ := hex_u
    obtain ⟨c1c, hc1c⟩ := card_pos.mp (by omega : 0 < C1.card)
    have hc1c3 : c1c.card = 3 := Packing.size hT c1c (hC1T hc1c)
    have htxW2 : (c1c ∩ tx).card ≤ 2 := by
      have hsub : c1c ∩ tx ⊆ tx.erase x := fun w hw =>
        mem_erase.mpr ⟨fun h => hx_nW9 (hC1_subW c1c hc1c (h ▸ (mem_inter.mp hw).1)), (mem_inter.mp hw).2⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hxtx, htx3])
    obtain ⟨w1, hw1⟩ := card_pos.mp (show 0 < (c1c \ tx).card by have := card_sdiff_add_card_inter c1c tx; omega)
    have hw1_c1c : w1 ∈ c1c := (mem_sdiff.mp hw1).1
    have hw1_ntx : w1 ∉ tx := (mem_sdiff.mp hw1).2
    have hw1_nex : w1 ≠ x := fun h => hw1_ntx (h ▸ hxtx)
    have hw1_nez0 : w1 ≠ z0 := fun h => hz0nW (h ▸ hC1_subW c1c hc1c hw1_c1c)
    let col := colOf c1c
    have hcolp := hcol_proper c1c hc1c
    have hw4_pos : 0 < (uncV col (4 : Col7) \ insert z0 (insert w1 tx)).card := by
      have h6 : 6 ≤ (uncV col (4 : Col7)).card := hunc4_card c1c hc1c
      have h5 : (insert z0 (insert w1 tx)).card ≤ 5 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by omega)) 1)
      have := card_sdiff_add_card_inter (uncV col (4 : Col7)) (insert z0 (insert w1 tx))
      have := card_le_card (inter_subset_right (s₁ := uncV col (4 : Col7)) (s₂ := insert z0 (insert w1 tx)))
      omega
    obtain ⟨w4, hw4⟩ := card_pos.mp hw4_pos
    have hw4_u : w4 ∈ uncV col (4 : Col7) := (mem_sdiff.mp hw4).1
    have hw4_nez0 : w4 ≠ z0 := fun h => (mem_sdiff.mp hw4).2 (h ▸ mem_insert_self _ _)
    have hw4_new1 : w4 ≠ w1 := fun h => (mem_sdiff.mp hw4).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
    have hw4_ntx : w4 ∉ tx := fun h => (mem_sdiff.mp hw4).2 (mem_insert_of_mem (mem_insert_of_mem h))
    have hw4_nex : w4 ≠ x := fun h => hw4_ntx (h ▸ hxtx)
    have hw6_pos : 0 < ((W9 \ c1c) \ insert w4 tx).card := by
      have h6 : (W9 \ c1c).card = 6 := by rw [card_sdiff_of_subset (hC1_subW c1c hc1c), hW9_9, hc1c3]
      have h4 : (insert w4 tx).card ≤ 4 := (card_insert_le _ _).trans (by omega)
      have := card_sdiff_add_card_inter (W9 \ c1c) (insert w4 tx)
      have := card_le_card (inter_subset_right (s₁ := W9 \ c1c) (s₂ := insert w4 tx))
      omega
    obtain ⟨w6, hw6⟩ := card_pos.mp hw6_pos
    have hw6_W : w6 ∈ W9 := (mem_sdiff.mp (mem_sdiff.mp hw6).1).1
    have hw6_nc1c : w6 ∉ c1c := (mem_sdiff.mp (mem_sdiff.mp hw6).1).2
    have hw6_new4 : w6 ≠ w4 := fun h => (mem_sdiff.mp hw6).2 (h ▸ mem_insert_self _ _)
    have hw6_ntx : w6 ∉ tx := fun h => (mem_sdiff.mp hw6).2 (mem_insert_of_mem h)
    have hw6_nex : w6 ≠ x := fun h => hw6_ntx (h ▸ hxtx)
    have hw6_nez0 : w6 ≠ z0 := fun h => hz0nW (h ▸ hw6_W)
    have hw6_new1 : w6 ≠ w1 := fun h => hw6_nc1c (h ▸ hw1_c1c)
    let N1 := addEdge (fun _ => ∅) (2 : Col7) x z0
    have hN1 : Compat7 T col N1 := compat7_addEdge hT (compat7_empty col) hz0x.symm
      (mem_pNbr_x hx htxT hxtx hz0ntx) (hunc2 c1c hc1c x hx_nW9) (hunc2 c1c hc1c z0 hz0nW)
      (by simp [usedV]) (by simp [usedV]) (by simp [usedEdges])
    have hnew1 : ({x, w1} : Blk) ∉ usedEdges N1 := by
      dsimp only [N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]; simp [pair_eq_iff, hw1_nex, hw1_nez0]
    let N2 := addEdge N1 (1 : Col7) x w1
    have hN2 : Compat7 T col N2 := compat7_addEdge hT hN1 hw1_nex.symm
      (mem_pNbr_x hx htxT hxtx hw1_ntx) (hunc1 c1c hc1c x (Or.inl hx_nW9)) (hunc1 c1c hc1c w1 (Or.inr hw1_c1c))
      (by dsimp only [N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
      (by dsimp only [N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew1
    have hnew4 : ({x, w4} : Blk) ∉ usedEdges N2 := by
      dsimp only [N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]; simp [pair_eq_iff, hw4_nex, hw4_new1, hw4_nez0]
    let N3 := addEdge N2 (4 : Col7) x w4
    have hN3 : Compat7 T col N3 := compat7_addEdge hT hN2 hw4_nex.symm
      (mem_pNbr_x hx htxT hxtx hw4_ntx) (hunc4_x c1c hc1c) hw4_u
      (by dsimp only [N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
      (by dsimp only [N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew4
    have hnew6 : ({x, w6} : Blk) ∉ usedEdges N3 := by
      dsimp only [N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
      simp [pair_eq_iff, hw6_nex, hw6_new4, hw6_new1, hw6_nez0]
    let N4 := addEdge N3 (6 : Col7) x w6
    have hN4 : Compat7 T col N4 := compat7_addEdge hT hN3 hw6_nex.symm
      (mem_pNbr_x hx htxT hxtx hw6_ntx) (hunc6 c1c hc1c x (fun h => hx_nW9 (hC1_subW c1c hc1c h))) (hunc6 c1c hc1c w6 hw6_nc1c)
      (by dsimp only [N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
      (by dsimp only [N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew6
    refine recovery_of_compat7 hT hx huniq hcolp hN4 ?_ (fun y hy => (hnoR y hy).elim)
    have h1 := (degN_addEdge_inc (fun _ => ∅) (2 : Col7) (u := x) (v := z0) (by simp [usedEdges])).1
    have h2 := (degN_addEdge_inc N1 (1 : Col7) hnew1).1
    have h3 := (degN_addEdge_inc N2 (4 : Col7) hnew4).1
    have h4 := (degN_addEdge_inc N3 (6 : Col7) hnew6).1
    dsimp only [N1, N2, N3, N4] at *; omega
  -- Helper: R.card = 1!
  by_cases hR1 : R.card = 1
  · obtain ⟨y, hReq⟩ := card_eq_one.mp hR1
    have hyR : y ∈ R := hReq ▸ mem_singleton_self y
    have hyx : y ≠ x := (mem_filter.mp hyR).2.1
    have hdy : d T y = 2 := (mem_filter.mp hyR).2.2
    have hynW9 : y ∉ W9 := hR_nW9 y hdy
    have hR_only : ∀ w : Pt, d T w = 2 → w = y := fun w hw => by
      have hwx : w ≠ x := fun h => by rw [h] at hw; omega
      have : w ∈ R := mem_filter.mpr ⟨mem_univ _, hwx, hw⟩
      rw [hReq] at this; exact mem_singleton.mp this
    -- Let z be the other vertex of {u, v} \ {y}!
    have hex_z : ∃ z : Pt, z ≠ x ∧ z ≠ y ∧ z ∉ W9 ∧ ({u, v} : Blk) = {y, z} := by
      rcases hR_sub_uv y hdy with h | h
      · exact ⟨v, hvx, h ▸ huv.symm, hv_nW9, by rw [h]⟩
      · exact ⟨u, hux, h ▸ huv, hu_nW9, by rw [h, Finset.pair_comm]⟩
    obtain ⟨z, hzx, hzy, hznW9, huv_eq_yz⟩ := hex_z
    -- |W9 ∩ pNbr T y| ≥ 5!
    have hWy_ge5 : 5 ≤ (W9 ∩ pNbr T y).card := by
      have hcompl5 := card_compl_pNbr_deg2 hT hdy
      have hsub : W9 \ pNbr T y ⊆ (univ \ pNbr T y).erase y := fun w hw =>
        mem_erase.mpr ⟨fun h => hynW9 (h ▸ (mem_sdiff.mp hw).1), mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩⟩
      have h4 : (W9 \ pNbr T y).card ≤ 4 :=
        (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp h).2.1 rfl⟩), hcompl5])
      have := card_sdiff_add_card_inter W9 (pNbr T y); omega
    -- Pick c1c ∈ C1 maximizing (c1c ∩ pNbr T y).card (so ≥ 2)!
    have hex_c1c : ∃ c1c ∈ C1, 2 ≤ (c1c ∩ pNbr T y).card := by
      by_contra! hle1
      have hsum : ∑ t ∈ C1, (t ∩ pNbr T y).card ≤ 3 :=
        (sum_le_sum fun t ht => Nat.le_of_lt_succ (hle1 t ht)).trans (by rw [sum_const, smul_eq_mul, mul_one, hC1_3])
      have hbi : W9 ∩ pNbr T y = C1.biUnion fun t => t ∩ pNbr T y := by
        ext w; simp only [W9, mem_inter, mem_biUnion, id_eq]; exact ⟨fun ⟨⟨t, ht, hwt⟩, hp⟩ => ⟨t, ht, hwt, hp⟩, fun ⟨t, ht, hwt, hp⟩ => ⟨⟨t, ht, hwt⟩, hp⟩⟩
      have hcard := card_biUnion_le (s := C1) (t := fun t => t ∩ pNbr T y)
      rw [← hbi] at hcard; omega
    -- Helper when y gets 1 edge with a0 (x if y ∉ tx, or z if y ∈ tx ∧ z ∈ pNbr T y), and x gets 1 edge with b0 (y or z)!
    have hcase_yz_or_xy : (y ∉ tx) ∨ (y ∈ tx ∧ z ∈ pNbr T y) → SaturatedRecovery T := by
      intro hok
      obtain ⟨c1c, hc1c, hc1c_py2⟩ := hex_c1c
      have hc1c3 : c1c.card = 3 := Packing.size hT c1c (hC1T hc1c)
      have htxW2 : (c1c ∩ tx).card ≤ 2 := by
        have hsub : c1c ∩ tx ⊆ tx.erase x := fun w hw =>
          mem_erase.mpr ⟨fun h => hx_nW9 (hC1_subW c1c hc1c (h ▸ (mem_inter.mp hw).1)), (mem_inter.mp hw).2⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hxtx, htx3])
      -- Pick hy1 ∈ c1c ∩ pNbr T y and wx1 ∈ c1c \ tx with hy1 ≠ wx1!
      have hex_pair1 : ∃ hy1 ∈ c1c ∩ pNbr T y, ∃ wx1 ∈ c1c \ tx, hy1 ≠ wx1 := by
        by_cases h2 : (c1c ∩ tx).card = 2
        · -- Pigeonhole: 2 + 2 > 3, so c1c ∩ pNbr T y ∩ tx is nonempty!
          have hpos : 0 < ((c1c ∩ pNbr T y) ∩ (c1c ∩ tx)).card := by
            have := card_union_add_card_inter (c1c ∩ pNbr T y) (c1c ∩ tx)
            have hle := card_le_card (union_subset inter_subset_left inter_subset_left : (c1c ∩ pNbr T y) ∪ (c1c ∩ tx) ⊆ c1c)
            omega
          obtain ⟨hy1, hhy1⟩ := card_pos.mp hpos
          obtain ⟨wx1, hwx1⟩ := card_pos.mp (show 0 < (c1c \ tx).card by have := card_sdiff_add_card_inter c1c tx; omega)
          exact ⟨hy1, (mem_inter.mp hhy1).1, wx1, hwx1, fun h => (mem_sdiff.mp hwx1).2 (h ▸ (mem_inter.mp (mem_inter.mp hhy1).2).2)⟩
        · have hge2 : 2 ≤ (c1c \ tx).card := by have := card_sdiff_add_card_inter c1c tx; omega
          obtain ⟨hy1, hhy1⟩ := card_pos.mp (by omega : 0 < (c1c ∩ pNbr T y).card)
          have hpos : 0 < ((c1c \ tx).erase hy1).card := by
            by_cases hm : hy1 ∈ c1c \ tx
            · rw [card_erase_of_mem hm]; omega
            · rw [erase_eq_of_notMem hm]; omega
          obtain ⟨wx1, hwx1⟩ := card_pos.mp hpos
          exact ⟨hy1, hhy1, wx1, mem_of_mem_erase hwx1, (mem_erase.mp hwx1).1.symm⟩
      obtain ⟨hy1, hhy1, wx1, hwx1, hne_1⟩ := hex_pair1
      have hhy1_c : hy1 ∈ c1c := (mem_inter.mp hhy1).1
      have hhy1_p : hy1 ∈ pNbr T y := (mem_inter.mp hhy1).2
      have hhy1_W : hy1 ∈ W9 := hC1_subW c1c hc1c hhy1_c
      have hhy1_nex : hy1 ≠ x := fun h => hx_nW9 (h ▸ hhy1_W)
      have hhy1_ney : hy1 ≠ y := fun h => hynW9 (h ▸ hhy1_W)
      have hhy1_nez : hy1 ≠ z := fun h => hznW9 (h ▸ hhy1_W)
      have hwx1_c : wx1 ∈ c1c := (mem_sdiff.mp hwx1).1
      have hwx1_ntx : wx1 ∉ tx := (mem_sdiff.mp hwx1).2
      have hwx1_W : wx1 ∈ W9 := hC1_subW c1c hc1c hwx1_c
      have hwx1_nex : wx1 ≠ x := fun h => hx_nW9 (h ▸ hwx1_W)
      have hwx1_ney : wx1 ≠ y := fun h => hynW9 (h ▸ hwx1_W)
      have hwx1_nez : wx1 ≠ z := fun h => hznW9 (h ▸ hwx1_W)
      -- Pick hy6 ∈ (W9 \ c1c) ∩ pNbr T y!
      have hhy6_pos : 0 < ((W9 \ c1c) ∩ pNbr T y).card := by
        have hsub : W9 ∩ pNbr T y ⊆ (c1c ∩ pNbr T y) ∪ ((W9 \ c1c) ∩ pNbr T y) := fun w hw => by
          by_cases hc : w ∈ c1c
          · exact mem_union_left _ (mem_inter.mpr ⟨hc, (mem_inter.mp hw).2⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hw).1, hc⟩, (mem_inter.mp hw).2⟩)
        have h1 := card_le_card hsub
        have h2 := card_union_le (c1c ∩ pNbr T y) ((W9 \ c1c) ∩ pNbr T y)
        have h3 : (c1c ∩ pNbr T y).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hc1c3)
        omega
      obtain ⟨hy6, hhy6⟩ := card_pos.mp hhy6_pos
      have hhy6_W : hy6 ∈ W9 := (mem_sdiff.mp (mem_inter.mp hhy6).1).1
      have hhy6_nc : hy6 ∉ c1c := (mem_sdiff.mp (mem_inter.mp hhy6).1).2
      have hhy6_p : hy6 ∈ pNbr T y := (mem_inter.mp hhy6).2
      have hhy6_nex : hy6 ≠ x := fun h => hx_nW9 (h ▸ hhy6_W)
      have hhy6_ney : hy6 ≠ y := fun h => hynW9 (h ▸ hhy6_W)
      have hhy6_nez : hy6 ≠ z := fun h => hznW9 (h ▸ hhy6_W)
      have hhy6_ne1 : hy6 ≠ hy1 := fun h => hhy6_nc (h ▸ hhy1_c)
      have hhy6_newx1 : hy6 ≠ wx1 := fun h => hhy6_nc (h ▸ hwx1_c)
      let col := colOf c1c
      have hcolp := hcol_proper c1c hc1c
      -- Pick wx4 ∈ uncV col 4 \ (insert b0 (insert wx1 tx)) where b0 = y (if y ∉ tx) or z (if y ∈ tx)!
      rcases hok with hyntx | ⟨hytx, hzy_p⟩
      · -- y ∉ tx: {x, y} in 2, {y, hy1} & {x, wx1} in 1, {x, wx4} in 4, {y, hy6} & {x, wx6} in 6!
        have hwx4_pos : 0 < (uncV col (4 : Col7) \ insert y (insert wx1 tx)).card := by
          have h6 : 6 ≤ (uncV col (4 : Col7)).card := hunc4_card c1c hc1c
          have h5 : (insert y (insert wx1 tx)).card ≤ 5 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by omega)) 1)
          have := card_sdiff_add_card_inter (uncV col (4 : Col7)) (insert y (insert wx1 tx))
          have := card_le_card (inter_subset_right (s₁ := uncV col (4 : Col7)) (s₂ := insert y (insert wx1 tx)))
          omega
        obtain ⟨wx4, hwx4⟩ := card_pos.mp hwx4_pos
        have hwx4_u := (mem_sdiff.mp hwx4).1
        have hwx4_ney : wx4 ≠ y := fun h => (mem_sdiff.mp hwx4).2 (h ▸ mem_insert_self _ _)
        have hwx4_new1 : wx4 ≠ wx1 := fun h => (mem_sdiff.mp hwx4).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
        have hwx4_ntx : wx4 ∉ tx := fun h => (mem_sdiff.mp hwx4).2 (mem_insert_of_mem (mem_insert_of_mem h))
        have hwx4_nex : wx4 ≠ x := fun h => hwx4_ntx (h ▸ hxtx)
        have hwx6_pos : 0 < ((W9 \ c1c) \ insert hy6 (insert wx4 tx)).card := by
          have h6 : (W9 \ c1c).card = 6 := by rw [card_sdiff_of_subset (hC1_subW c1c hc1c), hW9_9, hc1c3]
          have hsub : (W9 \ c1c) ∩ insert hy6 (insert wx4 tx) ⊆ insert hy6 (insert wx4 (tx.erase x)) := fun w hw => by
            have h1 := (mem_inter.mp hw).1; have h2 := (mem_inter.mp hw).2
            rcases mem_insert.mp h2 with rfl | h2
            · exact mem_insert_self _ _
            · rcases mem_insert.mp h2 with rfl | h2
              · exact mem_insert_of_mem (mem_insert_self _ _)
              · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hx_nW9 (h ▸ (mem_sdiff.mp h1).1), h2⟩))
          have h4 : (insert hy6 (insert wx4 (tx.erase x))).card ≤ 4 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_erase_of_mem hxtx, htx3])) 1)
          have hle := (card_le_card hsub).trans h4
          have := card_sdiff_add_card_inter (W9 \ c1c) (insert hy6 (insert wx4 tx)); omega
        obtain ⟨wx6, hwx6⟩ := card_pos.mp hwx6_pos
        have hwx6_W : wx6 ∈ W9 := (mem_sdiff.mp (mem_sdiff.mp hwx6).1).1
        have hwx6_nc : wx6 ∉ c1c := (mem_sdiff.mp (mem_sdiff.mp hwx6).1).2
        have hwx6_nehy6 : wx6 ≠ hy6 := fun h => (mem_sdiff.mp hwx6).2 (h ▸ mem_insert_self _ _)
        have hwx6_new4 : wx6 ≠ wx4 := fun h => (mem_sdiff.mp hwx6).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
        have hwx6_ntx : wx6 ∉ tx := fun h => (mem_sdiff.mp hwx6).2 (mem_insert_of_mem (mem_insert_of_mem h))
        have hwx6_nex : wx6 ≠ x := fun h => hwx6_ntx (h ▸ hxtx)
        have hwx6_ney : wx6 ≠ y := fun h => hynW9 (h ▸ hwx6_W)
        have hwx6_new1 : wx6 ≠ wx1 := fun h => hwx6_nc (h ▸ hwx1_c)
        let N1 := addEdge (fun _ => ∅) (2 : Col7) x y
        have hN1 : Compat7 T col N1 := compat7_addEdge hT (compat7_empty col) hyx.symm
          (mem_pNbr_x hx htxT hxtx hyntx) (hunc2 c1c hc1c x hx_nW9) (hunc2 c1c hc1c y hynW9)
          (by simp [usedV]) (by simp [usedV]) (by simp [usedEdges])
        have hnew_y1 : ({y, hy1} : Blk) ∉ usedEdges N1 := by
          dsimp only [N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]; simp [pair_eq_iff, hyx, hhy1_nex]
        let N2 := addEdge N1 (1 : Col7) y hy1
        have hN2 : Compat7 T col N2 := compat7_addEdge hT hN1 hhy1_ney.symm hhy1_p
          (hunc1 c1c hc1c y (Or.inl hynW9)) (hunc1 c1c hc1c hy1 (Or.inr hhy1_c))
          (by dsimp only [N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
          (by dsimp only [N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_y1
        have hnew_x1 : ({x, wx1} : Blk) ∉ usedEdges N2 := by
          dsimp only [N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
          simp [pair_eq_iff, hyx.symm, hhy1_nex.symm, hwx1_nex, hwx1_ney]
        let N3 := addEdge N2 (1 : Col7) x wx1
        have hN3 : Compat7 T col N3 := compat7_addEdge hT hN2 hwx1_nex.symm
          (mem_pNbr_x hx htxT hxtx hwx1_ntx) (hunc1 c1c hc1c x (Or.inl hx_nW9)) (hunc1 c1c hc1c wx1 (Or.inr hwx1_c))
          (by dsimp only [N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hyx.symm, hhy1_nex.symm])
          (by dsimp only [N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hwx1_ney, hne_1.symm]) hnew_x1
        have hnew_x4 : ({x, wx4} : Blk) ∉ usedEdges N3 := by
          dsimp only [N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
          simp [pair_eq_iff, hyx.symm, hhy1_nex.symm, hwx4_nex, hwx4_ney, hwx4_new1]
        let N4 := addEdge N3 (4 : Col7) x wx4
        have hN4 : Compat7 T col N4 := compat7_addEdge hT hN3 hwx4_nex.symm
          (mem_pNbr_x hx htxT hxtx hwx4_ntx) (hunc4_x c1c hc1c) hwx4_u
          (by dsimp only [N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
          (by dsimp only [N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_x4
        have hnew_y6 : ({y, hy6} : Blk) ∉ usedEdges N4 := by
          dsimp only [N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
          simp [pair_eq_iff, hyx, hhy6_nex, hhy6_ney, hhy6_ne1]
        let N5 := addEdge N4 (6 : Col7) y hy6
        have hN5 : Compat7 T col N5 := compat7_addEdge hT hN4 hhy6_ney.symm hhy6_p
          (hunc6 c1c hc1c y (fun h => hynW9 (hC1_subW c1c hc1c h))) (hunc6 c1c hc1c hy6 hhy6_nc)
          (by dsimp only [N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
          (by dsimp only [N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_y6
        have hnew_x6 : ({x, wx6} : Blk) ∉ usedEdges N5 := by
          dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
          simp [pair_eq_iff, hyx.symm, hhy1_nex.symm, hhy6_nex.symm, hwx6_nex, hwx6_ney, hwx6_new1, hwx6_new4]
        let N6 := addEdge N5 (6 : Col7) x wx6
        have hN6 : Compat7 T col N6 := compat7_addEdge hT hN5 hwx6_nex.symm
          (mem_pNbr_x hx htxT hxtx hwx6_ntx) (hunc6 c1c hc1c x (fun h => hx_nW9 (hC1_subW c1c hc1c h))) (hunc6 c1c hc1c wx6 hwx6_nc)
          (by dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hyx.symm, hhy6_nex.symm])
          (by dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hwx6_ney, hwx6_nehy6]) hnew_x6
        refine recovery_of_compat7 hT hx huniq hcolp hN6 ?_ ?_
        · have hd1 := (degN_addEdge_inc (fun _ => ∅) (2 : Col7) (u := x) (v := y) (by simp [usedEdges])).1
          have hd2 := degN_addEdge_le N1 (1 : Col7) y hy1 x
          have hd3 := (degN_addEdge_inc N2 (1 : Col7) hnew_x1).1
          have hd4 := (degN_addEdge_inc N3 (4 : Col7) hnew_x4).1
          have hd5 := degN_addEdge_le N4 (6 : Col7) y hy6 x
          have hd6 := (degN_addEdge_inc N5 (6 : Col7) hnew_x6).1
          dsimp only [N1, N2, N3, N4, N5, N6] at *; omega
        · intro w hw; rw [hR_only w hw]
          have hd1 := (degN_addEdge_inc (fun _ => ∅) (2 : Col7) (u := x) (v := y) (by simp [usedEdges])).2
          have hd2 := (degN_addEdge_inc N1 (1 : Col7) hnew_y1).1
          have hd3 := degN_addEdge_le N2 (1 : Col7) x wx1 y
          have hd4 := degN_addEdge_le N3 (4 : Col7) x wx4 y
          have hd5 := (degN_addEdge_inc N4 (6 : Col7) hnew_y6).1
          have hd6 := degN_addEdge_le N5 (6 : Col7) x wx6 y
          dsimp only [N1, N2, N3, N4, N5, N6] at *; omega
      · -- y ∈ tx ∧ z ∈ pNbr T y: z ∉ tx (by htx_ne_xuv), put {x, z} in 2, {y, z} in 3, {y, hy1} & {x, wx1} in 1, {x, wx4} in 4, {y, hy6} & {x, wx6} in 6!
        have hzntx : z ∉ tx := fun hztx => by
          rcases htx_ne_xuv with hu | hv
          · have : u ∈ ({y, z} : Blk) := huv_eq_yz ▸ mem_insert_self u {v}
            rcases mem_insert.mp this with rfl | h; exact hu hytx; exact hu (mem_singleton.mp h ▸ hztx)
          · have : v ∈ ({y, z} : Blk) := huv_eq_yz ▸ mem_insert_of_mem (mem_singleton_self v)
            rcases mem_insert.mp this with rfl | h; exact hv hytx; exact hv (mem_singleton.mp h ▸ hztx)
        have hwx4_pos : 0 < (uncV col (4 : Col7) \ insert z (insert wx1 tx)).card := by
          have h6 : 6 ≤ (uncV col (4 : Col7)).card := hunc4_card c1c hc1c
          have h5 : (insert z (insert wx1 tx)).card ≤ 5 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by omega)) 1)
          have := card_sdiff_add_card_inter (uncV col (4 : Col7)) (insert z (insert wx1 tx))
          have := card_le_card (inter_subset_right (s₁ := uncV col (4 : Col7)) (s₂ := insert z (insert wx1 tx)))
          omega
        obtain ⟨wx4, hwx4⟩ := card_pos.mp hwx4_pos
        have hwx4_u := (mem_sdiff.mp hwx4).1
        have hwx4_nez : wx4 ≠ z := fun h => (mem_sdiff.mp hwx4).2 (h ▸ mem_insert_self _ _)
        have hwx4_new1 : wx4 ≠ wx1 := fun h => (mem_sdiff.mp hwx4).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
        have hwx4_ntx : wx4 ∉ tx := fun h => (mem_sdiff.mp hwx4).2 (mem_insert_of_mem (mem_insert_of_mem h))
        have hwx4_nex : wx4 ≠ x := fun h => hwx4_ntx (h ▸ hxtx)
        have hwx4_ney : wx4 ≠ y := fun h => hwx4_ntx (h ▸ hytx)
        have hwx6_pos : 0 < ((W9 \ c1c) \ insert hy6 (insert wx4 tx)).card := by
          have h6 : (W9 \ c1c).card = 6 := by rw [card_sdiff_of_subset (hC1_subW c1c hc1c), hW9_9, hc1c3]
          have hsub : (W9 \ c1c) ∩ insert hy6 (insert wx4 tx) ⊆ insert hy6 (insert wx4 (tx.erase x)) := fun w hw => by
            have h1 := (mem_inter.mp hw).1; have h2 := (mem_inter.mp hw).2
            rcases mem_insert.mp h2 with rfl | h2
            · exact mem_insert_self _ _
            · rcases mem_insert.mp h2 with rfl | h2
              · exact mem_insert_of_mem (mem_insert_self _ _)
              · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hx_nW9 (h ▸ (mem_sdiff.mp h1).1), h2⟩))
          have h4 : (insert hy6 (insert wx4 (tx.erase x))).card ≤ 4 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_erase_of_mem hxtx, htx3])) 1)
          have hle := (card_le_card hsub).trans h4
          have := card_sdiff_add_card_inter (W9 \ c1c) (insert hy6 (insert wx4 tx)); omega
        obtain ⟨wx6, hwx6⟩ := card_pos.mp hwx6_pos
        have hwx6_W : wx6 ∈ W9 := (mem_sdiff.mp (mem_sdiff.mp hwx6).1).1
        have hwx6_nc : wx6 ∉ c1c := (mem_sdiff.mp (mem_sdiff.mp hwx6).1).2
        have hwx6_nehy6 : wx6 ≠ hy6 := fun h => (mem_sdiff.mp hwx6).2 (h ▸ mem_insert_self _ _)
        have hwx6_new4 : wx6 ≠ wx4 := fun h => (mem_sdiff.mp hwx6).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
        have hwx6_ntx : wx6 ∉ tx := fun h => (mem_sdiff.mp hwx6).2 (mem_insert_of_mem (mem_insert_of_mem h))
        have hwx6_nex : wx6 ≠ x := fun h => hwx6_ntx (h ▸ hxtx)
        have hwx6_ney : wx6 ≠ y := fun h => hynW9 (h ▸ hwx6_W)
        have hwx6_nez : wx6 ≠ z := fun h => hznW9 (h ▸ hwx6_W)
        have hwx6_new1 : wx6 ≠ wx1 := fun h => hwx6_nc (h ▸ hwx1_c)
        let N1 := addEdge (fun _ => ∅) (2 : Col7) x z
        have hN1 : Compat7 T col N1 := compat7_addEdge hT (compat7_empty col) hzx.symm
          (mem_pNbr_x hx htxT hxtx hzntx) (hunc2 c1c hc1c x hx_nW9) (hunc2 c1c hc1c z hznW9)
          (by simp [usedV]) (by simp [usedV]) (by simp [usedEdges])
        have hnew_yz : ({y, z} : Blk) ∉ usedEdges N1 := by
          dsimp only [N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]; simp [pair_eq_iff, hyx, hzx]
        let N2 := addEdge N1 (3 : Col7) y z
        have hN2 : Compat7 T col N2 := compat7_addEdge hT hN1 hzy.symm hzy_p
          (hunc3 c1c hc1c y hynW9) (hunc3 c1c hc1c z hznW9)
          (by dsimp only [N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
          (by dsimp only [N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_yz
        have hnew_y1 : ({y, hy1} : Blk) ∉ usedEdges N2 := by
          dsimp only [N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
          simp [pair_eq_iff, hyx, hhy1_nex, hhy1_ney, hhy1_nez]
        let N3 := addEdge N2 (1 : Col7) y hy1
        have hN3 : Compat7 T col N3 := compat7_addEdge hT hN2 hhy1_ney.symm hhy1_p
          (hunc1 c1c hc1c y (Or.inl hynW9)) (hunc1 c1c hc1c hy1 (Or.inr hhy1_c))
          (by dsimp only [N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
          (by dsimp only [N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_y1
        have hnew_x1 : ({x, wx1} : Blk) ∉ usedEdges N3 := by
          dsimp only [N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
          simp [pair_eq_iff, hyx.symm, hzx.symm, hhy1_nex.symm, hwx1_nex, hwx1_nez]
        let N4 := addEdge N3 (1 : Col7) x wx1
        have hN4 : Compat7 T col N4 := compat7_addEdge hT hN3 hwx1_nex.symm
          (mem_pNbr_x hx htxT hxtx hwx1_ntx) (hunc1 c1c hc1c x (Or.inl hx_nW9)) (hunc1 c1c hc1c wx1 (Or.inr hwx1_c))
          (by dsimp only [N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hyx.symm, hhy1_nex.symm])
          (by dsimp only [N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hwx1_ney, hne_1.symm]) hnew_x1
        have hnew_x4 : ({x, wx4} : Blk) ∉ usedEdges N4 := by
          dsimp only [N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
          simp [pair_eq_iff, hyx.symm, hzx.symm, hhy1_nex.symm, hwx4_nex, hwx4_nez, hwx4_new1]
        let N5 := addEdge N4 (4 : Col7) x wx4
        have hN5 : Compat7 T col N5 := compat7_addEdge hT hN4 hwx4_nex.symm
          (mem_pNbr_x hx htxT hxtx hwx4_ntx) (hunc4_x c1c hc1c) hwx4_u
          (by dsimp only [N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
          (by dsimp only [N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_x4
        have hnew_y6 : ({y, hy6} : Blk) ∉ usedEdges N5 := by
          dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
          simp [pair_eq_iff, hyx, hhy6_nex, hhy6_ney, hhy6_nez, hhy6_ne1]
        let N6 := addEdge N5 (6 : Col7) y hy6
        have hN6 : Compat7 T col N6 := compat7_addEdge hT hN5 hhy6_ney.symm hhy6_p
          (hunc6 c1c hc1c y (fun h => hynW9 (hC1_subW c1c hc1c h))) (hunc6 c1c hc1c hy6 hhy6_nc)
          (by dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
          (by dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_y6
        have hnew_x6 : ({x, wx6} : Blk) ∉ usedEdges N6 := by
          dsimp only [N6, N5, N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
          simp [pair_eq_iff, hyx.symm, hzx.symm, hhy1_nex.symm, hhy6_nex.symm, hwx6_nex, hwx6_nez, hwx6_new1, hwx6_new4]
        let N7 := addEdge N6 (6 : Col7) x wx6
        have hN7 : Compat7 T col N7 := compat7_addEdge hT hN6 hwx6_nex.symm
          (mem_pNbr_x hx htxT hxtx hwx6_ntx) (hunc6 c1c hc1c x (fun h => hx_nW9 (hC1_subW c1c hc1c h))) (hunc6 c1c hc1c wx6 hwx6_nc)
          (by dsimp only [N6, N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hyx.symm, hhy6_nex.symm])
          (by dsimp only [N6, N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hwx6_ney, hwx6_nehy6]) hnew_x6
        refine recovery_of_compat7 hT hx huniq hcolp hN7 ?_ ?_
        · have hd1 := (degN_addEdge_inc (fun _ => ∅) (2 : Col7) (u := x) (v := z) (by simp [usedEdges])).1
          have hd2 := degN_addEdge_le N1 (3 : Col7) y z x
          have hd3 := degN_addEdge_le N2 (1 : Col7) y hy1 x
          have hd4 := (degN_addEdge_inc N3 (1 : Col7) hnew_x1).1
          have hd5 := (degN_addEdge_inc N4 (4 : Col7) hnew_x4).1
          have hd6 := degN_addEdge_le N5 (6 : Col7) y hy6 x
          have hd7 := (degN_addEdge_inc N6 (6 : Col7) hnew_x6).1
          dsimp only [N1, N2, N3, N4, N5, N6, N7] at *; omega
        · intro w hw; rw [hR_only w hw]
          have hd1 := degN_addEdge_le (fun _ => ∅) (2 : Col7) x z y
          have hd2 := (degN_addEdge_inc N1 (3 : Col7) hnew_yz).1
          have hd3 := (degN_addEdge_inc N2 (1 : Col7) hnew_y1).1
          have hd4 := degN_addEdge_le N3 (1 : Col7) x wx1 y
          have hd5 := degN_addEdge_le N4 (4 : Col7) x wx4 y
          have hd6 := (degN_addEdge_inc N5 (6 : Col7) hnew_y6).1
          have hd7 := degN_addEdge_le N6 (6 : Col7) x wx6 y
          dsimp only [N1, N2, N3, N4, N5, N6, N7] at *; omega
    by_cases hyntx : y ∉ tx
    · exact hcase_yz_or_xy (Or.inl hyntx)
    push Not at hyntx
    by_cases hzy_p : z ∈ pNbr T y
    · exact hcase_yz_or_xy (Or.inr ⟨hyntx, hzy_p⟩)
    -- Remaining subcase of R.card = 1: y ∈ tx AND z ∉ pNbr T y!
    -- Then z ∉ tx, and y has ONLY 2 triples: tx (contains x, y, w_tx) and ty (contains y, z, w_ty)!
    -- So |W9 ∩ pNbr T y| = 7, hence some c1c ∈ C1 has c1c ⊆ pNbr T y (|c1c ∩ pNbr T y| = 3)!
    -- Moreover, either y ∉ e2 (use color 4!) OR y ∈ e2 (so e2 = ty contains {y, z} = {u, v}, hence x ∉ e1 by hno_uv_when_tx_E2,
    -- and y ∉ e1 since y is only in tx and e2, so use color 5!)!
    have hzntx : z ∉ tx := fun hztx => by
      rcases htx_ne_xuv with hu | hv
      · have : u ∈ ({y, z} : Blk) := huv_eq_yz ▸ mem_insert_self u {v}
        rcases mem_insert.mp this with rfl | h; exact hu hyntx; exact hu (mem_singleton.mp h ▸ hztx)
      · have : v ∈ ({y, z} : Blk) := huv_eq_yz ▸ mem_insert_of_mem (mem_singleton_self v)
        rcases mem_insert.mp this with rfl | h; exact hv hyntx; exact hv (mem_singleton.mp h ▸ hztx)
    have hWy_7 : 7 ≤ (W9 ∩ pNbr T y).card := by
      have hcompl5 := card_compl_pNbr_deg2 hT hdy
      have hsub3 : ({x, y, z} : Blk) ⊆ univ \ pNbr T y := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp h).2.2 tx htxT ⟨hyntx, hxtx⟩⟩
        · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp h).2.1 rfl⟩
        · exact mem_sdiff.mpr ⟨mem_univ _, hzy_p⟩
      have hsub : W9 \ pNbr T y ⊆ (univ \ pNbr T y) \ {x, y, z} := fun w hw =>
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩, fun hm => by
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact hx_nW9 (mem_sdiff.mp hw).1
          · exact hynW9 (mem_sdiff.mp hw).1
          · exact hznW9 (mem_sdiff.mp hw).1⟩
      have h3 : ({x, y, z} : Blk).card = 3 := by rw [card_insert_of_notMem (by simp [hyx.symm, hzx.symm]), card_pair hzy.symm]
      have h2 : (W9 \ pNbr T y).card ≤ 2 :=
        (card_le_card hsub).trans (by rw [card_sdiff_of_subset hsub3, hcompl5, h3])
      have := card_sdiff_add_card_inter W9 (pNbr T y); omega
    have hex_c1c3 : ∃ c1c ∈ C1, c1c ⊆ pNbr T y := by
      by_contra! hnot3
      have hle2 : ∀ t ∈ C1, (t ∩ pNbr T y).card ≤ 2 := fun t ht => by
        have h3 := Packing.size hT t (hC1T ht)
        have hlt : (t ∩ pNbr T y).card < 3 := by
          by_contra! hge3
          have heq : t ∩ pNbr T y = t := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact hnot3 t ht (fun w hw => (mem_inter.mp (heq.symm ▸ hw)).2)
        omega
      have hsum : ∑ t ∈ C1, (t ∩ pNbr T y).card ≤ 6 :=
        (sum_le_sum hle2).trans (by rw [sum_const, smul_eq_mul, hC1_3])
      have hbi : W9 ∩ pNbr T y = C1.biUnion fun t => t ∩ pNbr T y := by
        ext w; simp only [W9, mem_inter, mem_biUnion, id_eq]; exact ⟨fun ⟨⟨t, ht, hwt⟩, hp⟩ => ⟨t, ht, hwt, hp⟩, fun ⟨t, ht, hwt, hp⟩ => ⟨⟨t, ht, hwt⟩, hp⟩⟩
      have hcard := card_biUnion_le (s := C1) (t := fun t => t ∩ pNbr T y)
      rw [← hbi] at hcard; omega
    obtain ⟨c1c, hc1c, hc1c_py⟩ := hex_c1c3
    have hc1c3 : c1c.card = 3 := Packing.size hT c1c (hC1T hc1c)
    have hc1c_disj_tx : Disjoint c1c tx := disjoint_left.mpr fun w hwc hwtx =>
      (mem_filter.mp (hc1c_py hwc)).2.2 tx htxT ⟨hyntx, hwtx⟩
    let col := colOf c1c
    have hcolp := hcol_proper c1c hc1c
    -- Find color c45 ∈ {4, 5} with x ∈ uncV col c45, y ∈ uncV col c45, and 6 ≤ (uncV col c45).card!
    have hex_c45 : ∃ c45 : Col7, (c45 = (4 : Col7) ∨ c45 = (5 : Col7)) ∧
        x ∈ uncV col c45 ∧ y ∈ uncV col c45 ∧ 6 ≤ (uncV col c45).card := by
      by_cases hye2 : y ∉ e2
      · refine ⟨(4 : Col7), Or.inl rfl, hunc4_x c1c hc1c, ?_, hunc4_card c1c hc1c⟩
        refine mem_uncV.mpr fun t hct hyt => ?_
        rcases hcl4 c1c t hct with h | h
        · exact hynW9 (ht0_subW (h ▸ hyt))
        · exact hye2 (h ▸ hyt)
      · push Not at hye2
        -- y ∈ e2 and y ∈ tx (e2 ≠ tx since x ∉ e2), so e2 and tx are the ONLY 2 triples containing y!
        have he2_netx : e2 ≠ tx := fun h => hx_ne2 (h ▸ hxtx)
        have hze2 : z ∈ e2 := by
          have hsh : ∃ t ∈ T, y ∈ t ∧ z ∈ t := by
            by_contra! hm; exact hzy_p (mem_filter.mpr ⟨mem_univ _, hzy, fun t ht ⟨h1, h2⟩ => hm t ht h1 h2⟩)
          obtain ⟨ty, htyT, hyty, hzty⟩ := hsh
          have hsub : ({tx, e2} : Spc) ⊆ T.filter (fun e => y ∈ e) := fun t ht => by
            rcases mem_insert.mp ht with rfl | h
            · exact mem_filter.mpr ⟨htxT, hyntx⟩
            · exact mem_singleton.mp h ▸ mem_filter.mpr ⟨he2T, hye2⟩
          have heq : ({tx, e2} : Spc) = T.filter (fun e => y ∈ e) :=
            eq_of_subset_of_card_le hsub (by rw [card_pair he2_netx.symm]; exact le_of_eq hdy)
          have : ty ∈ ({tx, e2} : Spc) := heq ▸ mem_filter.mpr ⟨htyT, hyty⟩
          rcases mem_insert.mp this with rfl | h
          · exact (hzntx hzty).elim
          · exact mem_singleton.mp h ▸ hzty
        have hx_ne1 : x ∉ e1 := fun hxe1 => by
          have hu_e2 : u ∈ e2 := by
            have : u ∈ ({y, z} : Blk) := huv_eq_yz ▸ mem_insert_self u {v}
            rcases mem_insert.mp this with rfl | h; exact hye2; exact mem_singleton.mp h ▸ hze2
          have hv_e2 : v ∈ e2 := by
            have : v ∈ ({y, z} : Blk) := huv_eq_yz ▸ mem_insert_of_mem (mem_singleton_self v)
            rcases mem_insert.mp this with rfl | h; exact hye2; exact mem_singleton.mp h ▸ hze2
          exact hno_uv_when_tx_E2 e1 e2 he1E2 he2E2 hxe1 hu_e2 hv_e2
        have hy_ne1 : y ∉ e1 := fun hye1 => by
          have hsub : ({tx, e2} : Spc) ⊆ T.filter (fun e => y ∈ e) := fun t ht => by
            rcases mem_insert.mp ht with rfl | h
            · exact mem_filter.mpr ⟨htxT, hyntx⟩
            · exact mem_singleton.mp h ▸ mem_filter.mpr ⟨he2T, hye2⟩
          have heq : ({tx, e2} : Spc) = T.filter (fun e => y ∈ e) :=
            eq_of_subset_of_card_le hsub (by rw [card_pair he2_netx.symm]; exact le_of_eq hdy)
          have : e1 ∈ ({tx, e2} : Spc) := heq ▸ mem_filter.mpr ⟨he1T, hye1⟩
          rcases mem_insert.mp this with h | h
          · exact hx_ne1 (h ▸ hxtx)
          · exact he12 (mem_singleton.mp h)
        refine ⟨(5 : Col7), Or.inr rfl, mem_uncV.mpr fun t hct hxt => hx_ne1 (hcl5 c1c t hct ▸ hxt),
          mem_uncV.mpr fun t hct hyt => hy_ne1 (hcl5 c1c t hct ▸ hyt), by have : 9 ≤ (uncV col (5 : Col7)).card := hunc5_card c1c hc1c; omega⟩
    obtain ⟨c45, hc45_or, hc45_x, hc45_y, hc45_6⟩ := hex_c45
    have hc45_ne1 : c45 ≠ (1 : Col7) := by rcases hc45_or with rfl | rfl <;> decide
    have hc45_ne2 : c45 ≠ (2 : Col7) := by rcases hc45_or with rfl | rfl <;> decide
    have hc45_ne6 : c45 ≠ (6 : Col7) := by rcases hc45_or with rfl | rfl <;> decide
    -- Pick hy4 ∈ uncV col c45 ∩ pNbr T y (|uncV| ≥ 6, |univ \ pNbr T y| = 5)!
    have hhy4_pos : 0 < (uncV col c45 ∩ pNbr T y).card := by
      have hcompl5 := card_compl_pNbr_deg2 hT hdy
      have hsub : uncV col c45 \ pNbr T y ⊆ univ \ pNbr T y := fun w hw => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩
      have h5 := (card_le_card hsub).trans (le_of_eq hcompl5)
      have := card_sdiff_add_card_inter (uncV col c45) (pNbr T y); omega
    obtain ⟨hy4, hhy4⟩ := card_pos.mp hhy4_pos
    have hhy4_u : hy4 ∈ uncV col c45 := (mem_inter.mp hhy4).1
    have hhy4_p : hy4 ∈ pNbr T y := (mem_inter.mp hhy4).2
    have hhy4_ntx : hy4 ∉ tx := fun h => (mem_filter.mp hhy4_p).2.2 tx htxT ⟨hyntx, h⟩
    have hhy4_nex : hy4 ≠ x := fun h => hhy4_ntx (h ▸ hxtx)
    have hhy4_ney : hy4 ≠ y := (mem_filter.mp hhy4_p).2.1
    have hhy4_nez : hy4 ≠ z := fun h => hzy_p (h ▸ hhy4_p)
    -- Pick wx4 ∈ uncV col c45 \ insert z (insert hy4 tx) (|insert z (insert hy4 tx)| ≤ 5 < 6)!
    have hwx4_pos : 0 < (uncV col c45 \ insert z (insert hy4 tx)).card := by
      have h5 : (insert z (insert hy4 tx)).card ≤ 5 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by omega)) 1)
      have := card_sdiff_add_card_inter (uncV col c45) (insert z (insert hy4 tx))
      have := card_le_card (inter_subset_right (s₁ := uncV col c45) (s₂ := insert z (insert hy4 tx)))
      omega
    obtain ⟨wx4, hwx4⟩ := card_pos.mp hwx4_pos
    have hwx4_u : wx4 ∈ uncV col c45 := (mem_sdiff.mp hwx4).1
    have hwx4_nez : wx4 ≠ z := fun h => (mem_sdiff.mp hwx4).2 (h ▸ mem_insert_self _ _)
    have hwx4_nehy4 : wx4 ≠ hy4 := fun h => (mem_sdiff.mp hwx4).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
    have hwx4_ntx : wx4 ∉ tx := fun h => (mem_sdiff.mp hwx4).2 (mem_insert_of_mem (mem_insert_of_mem h))
    have hwx4_nex : wx4 ≠ x := fun h => hwx4_ntx (h ▸ hxtx)
    have hwx4_ney : wx4 ≠ y := fun h => hwx4_ntx (h ▸ hyntx)
    -- Pick hy1 ∈ c1c.erase hy4 (card ≥ 2), and wx1 ∈ (c1c.erase hy1).erase wx4 (card ≥ 1)!
    have hhy1_pos : 0 < (c1c.erase hy4).card := by
      by_cases h : hy4 ∈ c1c
      · rw [card_erase_of_mem h, hc1c3]; decide
      · rw [erase_eq_of_notMem h, hc1c3]; decide
    obtain ⟨hy1, hhy1⟩ := card_pos.mp hhy1_pos
    have hhy1_ne4 : hy1 ≠ hy4 := (mem_erase.mp hhy1).1
    have hhy1_c : hy1 ∈ c1c := (mem_erase.mp hhy1).2
    have hhy1_p : hy1 ∈ pNbr T y := hc1c_py hhy1_c
    have hhy1_W : hy1 ∈ W9 := hC1_subW c1c hc1c hhy1_c
    have hhy1_nex : hy1 ≠ x := fun h => hx_nW9 (h ▸ hhy1_W)
    have hhy1_ney : hy1 ≠ y := fun h => hynW9 (h ▸ hhy1_W)
    have hwx1_pos : 0 < ((c1c.erase hy1).erase wx4).card := by
      have h2 : (c1c.erase hy1).card = 2 := by rw [card_erase_of_mem hhy1_c, hc1c3]
      by_cases h : wx4 ∈ c1c.erase hy1
      · rw [card_erase_of_mem h, h2]; decide
      · rw [erase_eq_of_notMem h, h2]; decide
    obtain ⟨wx1, hwx1⟩ := card_pos.mp hwx1_pos
    have hwx1_new4 : wx1 ≠ wx4 := (mem_erase.mp hwx1).1
    have hwx1_nehy1 : wx1 ≠ hy1 := (mem_erase.mp (mem_of_mem_erase hwx1)).1
    have hwx1_c : wx1 ∈ c1c := mem_of_mem_erase (mem_of_mem_erase hwx1)
    have hwx1_ntx : wx1 ∉ tx := disjoint_left.mp hc1c_disj_tx hwx1_c
    have hwx1_W : wx1 ∈ W9 := hC1_subW c1c hc1c hwx1_c
    have hwx1_nex : wx1 ≠ x := fun h => hx_nW9 (h ▸ hwx1_W)
    have hwx1_ney : wx1 ≠ y := fun h => hynW9 (h ▸ hwx1_W)
    have hwx1_nez : wx1 ≠ z := fun h => hznW9 (h ▸ hwx1_W)
    -- Pick hy6 ∈ ((W9 \ c1c) ∩ pNbr T y).erase hy4 (|...| ≥ 4 - 1 = 3 ≥ 1)!
    have hhy6_pos : 0 < (((W9 \ c1c) ∩ pNbr T y).erase hy4).card := by
      have h4 : 4 ≤ ((W9 \ c1c) ∩ pNbr T y).card := by
        have hsub : W9 ∩ pNbr T y ⊆ c1c ∪ ((W9 \ c1c) ∩ pNbr T y) := fun w hw => by
          by_cases hc : w ∈ c1c; exact mem_union_left _ hc
          exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hw).1, hc⟩, (mem_inter.mp hw).2⟩)
        have := (card_le_card hsub).trans (card_union_le _ _); omega
      by_cases h : hy4 ∈ (W9 \ c1c) ∩ pNbr T y
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    obtain ⟨hy6, hhy6⟩ := card_pos.mp hhy6_pos
    have hhy6_ne4 : hy6 ≠ hy4 := (mem_erase.mp hhy6).1
    have hhy6_W : hy6 ∈ W9 := (mem_sdiff.mp (mem_inter.mp (mem_erase.mp hhy6).2).1).1
    have hhy6_nc : hy6 ∉ c1c := (mem_sdiff.mp (mem_inter.mp (mem_erase.mp hhy6).2).1).2
    have hhy6_p : hy6 ∈ pNbr T y := (mem_inter.mp (mem_erase.mp hhy6).2).2
    have hhy6_nex : hy6 ≠ x := fun h => hx_nW9 (h ▸ hhy6_W)
    have hhy6_ney : hy6 ≠ y := fun h => hynW9 (h ▸ hhy6_W)
    have hhy6_ne1 : hy6 ≠ hy1 := fun h => hhy6_nc (h ▸ hhy1_c)
    -- Pick wx6 ∈ (W9 \ c1c) \ insert hy6 (insert wx4 tx) (card ≥ 6 - 3 = 3 ≥ 1)!
    have hwx6_pos : 0 < ((W9 \ c1c) \ insert hy6 (insert wx4 tx)).card := by
      have h6 : (W9 \ c1c).card = 6 := by rw [card_sdiff_of_subset (hC1_subW c1c hc1c), hW9_9, hc1c3]
      have hsub : (W9 \ c1c) ∩ insert hy6 (insert wx4 tx) ⊆ insert hy6 (insert wx4 (tx.erase x)) := fun w hw => by
        have h1 := (mem_inter.mp hw).1; have h2 := (mem_inter.mp hw).2
        rcases mem_insert.mp h2 with rfl | h2
        · exact mem_insert_self _ _
        · rcases mem_insert.mp h2 with rfl | h2
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hx_nW9 (h ▸ (mem_sdiff.mp h1).1), h2⟩))
      have h4 : (insert hy6 (insert wx4 (tx.erase x))).card ≤ 4 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_erase_of_mem hxtx, htx3])) 1)
      have hle := (card_le_card hsub).trans h4
      have := card_sdiff_add_card_inter (W9 \ c1c) (insert hy6 (insert wx4 tx)); omega
    obtain ⟨wx6, hwx6⟩ := card_pos.mp hwx6_pos
    have hwx6_W : wx6 ∈ W9 := (mem_sdiff.mp (mem_sdiff.mp hwx6).1).1
    have hwx6_nc : wx6 ∉ c1c := (mem_sdiff.mp (mem_sdiff.mp hwx6).1).2
    have hwx6_nehy6 : wx6 ≠ hy6 := fun h => (mem_sdiff.mp hwx6).2 (h ▸ mem_insert_self _ _)
    have hwx6_new4 : wx6 ≠ wx4 := fun h => (mem_sdiff.mp hwx6).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
    have hwx6_ntx : wx6 ∉ tx := fun h => (mem_sdiff.mp hwx6).2 (mem_insert_of_mem (mem_insert_of_mem h))
    have hwx6_nex : wx6 ≠ x := fun h => hwx6_ntx (h ▸ hxtx)
    have hwx6_ney : wx6 ≠ y := fun h => hynW9 (h ▸ hwx6_W)
    have hwx6_nez : wx6 ≠ z := fun h => hznW9 (h ▸ hwx6_W)
    have hwx6_new1 : wx6 ≠ wx1 := fun h => hwx6_nc (h ▸ hwx1_c)
    -- Build the 7 edges: {x, z} in 2; {y, hy4}, {x, wx4} in c45; {y, hy1}, {x, wx1} in 1; {y, hy6}, {x, wx6} in 6!
    let N1 := addEdge (fun _ => ∅) (2 : Col7) x z
    have hN1 : Compat7 T col N1 := compat7_addEdge hT (compat7_empty col) hzx.symm
      (mem_pNbr_x hx htxT hxtx hzntx) (hunc2 c1c hc1c x hx_nW9) (hunc2 c1c hc1c z hznW9)
      (by simp [usedV]) (by simp [usedV]) (by simp [usedEdges])
    have hnew_y4 : ({y, hy4} : Blk) ∉ usedEdges N1 := by
      dsimp only [N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]; simp [pair_eq_iff, hyx, hhy4_nex]
    let N2 := addEdge N1 c45 y hy4
    have hN2 : Compat7 T col N2 := compat7_addEdge hT hN1 hhy4_ney.symm hhy4_p hc45_y hhy4_u
      (by dsimp only [N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne2])
      (by dsimp only [N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne2]) hnew_y4
    have hnew_x4 : ({x, wx4} : Blk) ∉ usedEdges N2 := by
      dsimp only [N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
      simp [pair_eq_iff, hyx.symm, hhy4_nex.symm, hwx4_nex, hwx4_nez]
    let N3 := addEdge N2 c45 x wx4
    have hN3 : Compat7 T col N3 := compat7_addEdge hT hN2 hwx4_nex.symm
      (mem_pNbr_x hx htxT hxtx hwx4_ntx) hc45_x hwx4_u
      (by dsimp only [N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne2, hyx.symm, hhy4_nex.symm])
      (by dsimp only [N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne2, hwx4_ney, hwx4_nehy4]) hnew_x4
    have hnew_y1 : ({y, hy1} : Blk) ∉ usedEdges N3 := by
      dsimp only [N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
      simp [pair_eq_iff, hyx, hhy1_nex, hhy1_ney, hhy1_ne4]
    let N4 := addEdge N3 (1 : Col7) y hy1
    have hN4 : Compat7 T col N4 := compat7_addEdge hT hN3 hhy1_ney.symm hhy1_p
      (hunc1 c1c hc1c y (Or.inl hynW9)) (hunc1 c1c hc1c hy1 (Or.inr hhy1_c))
      (by dsimp only [N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne1.symm])
      (by dsimp only [N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne1.symm]) hnew_y1
    have hnew_x1 : ({x, wx1} : Blk) ∉ usedEdges N4 := by
      dsimp only [N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
      simp [pair_eq_iff, hyx.symm, hhy1_nex.symm, hhy4_nex.symm, hwx1_nex, hwx1_nez, hwx1_new4]
    let N5 := addEdge N4 (1 : Col7) x wx1
    have hN5 : Compat7 T col N5 := compat7_addEdge hT hN4 hwx1_nex.symm
      (mem_pNbr_x hx htxT hxtx hwx1_ntx) (hunc1 c1c hc1c x (Or.inl hx_nW9)) (hunc1 c1c hc1c wx1 (Or.inr hwx1_c))
      (by dsimp only [N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne1.symm, hyx.symm, hhy1_nex.symm])
      (by dsimp only [N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne1.symm, hwx1_ney, hwx1_nehy1]) hnew_x1
    have hnew_y6 : ({y, hy6} : Blk) ∉ usedEdges N5 := by
      dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
      simp [pair_eq_iff, hyx, hhy6_nex, hhy6_ney, hhy6_ne1, hhy6_ne4]
    let N6 := addEdge N5 (6 : Col7) y hy6
    have hN6 : Compat7 T col N6 := compat7_addEdge hT hN5 hhy6_ney.symm hhy6_p
      (hunc6 c1c hc1c y (fun h => hynW9 (hC1_subW c1c hc1c h))) (hunc6 c1c hc1c hy6 hhy6_nc)
      (by dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne6.symm])
      (by dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne6.symm]) hnew_y6
    have hnew_x6 : ({x, wx6} : Blk) ∉ usedEdges N6 := by
      dsimp only [N6, N5, N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
      simp [pair_eq_iff, hyx.symm, hhy1_nex.symm, hhy4_nex.symm, hhy6_nex.symm, hwx6_nex, hwx6_nez, hwx6_new1, hwx6_new4]
    let N7 := addEdge N6 (6 : Col7) x wx6
    have hN7 : Compat7 T col N7 := compat7_addEdge hT hN6 hwx6_nex.symm
      (mem_pNbr_x hx htxT hxtx hwx6_ntx) (hunc6 c1c hc1c x (fun h => hx_nW9 (hC1_subW c1c hc1c h))) (hunc6 c1c hc1c wx6 hwx6_nc)
      (by dsimp only [N6, N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne6.symm, hyx.symm, hhy6_nex.symm])
      (by dsimp only [N6, N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hc45_ne6.symm, hwx6_ney, hwx6_nehy6]) hnew_x6
    refine recovery_of_compat7 hT hx huniq hcolp hN7 ?_ ?_
    · have hd1 := (degN_addEdge_inc (fun _ => ∅) (2 : Col7) (u := x) (v := z) (by simp [usedEdges])).1
      have hd2 := degN_addEdge_le N1 c45 y hy4 x
      have hd3 := (degN_addEdge_inc N2 c45 hnew_x4).1
      have hd4 := degN_addEdge_le N3 (1 : Col7) y hy1 x
      have hd5 := (degN_addEdge_inc N4 (1 : Col7) hnew_x1).1
      have hd6 := degN_addEdge_le N5 (6 : Col7) y hy6 x
      have hd7 := (degN_addEdge_inc N6 (6 : Col7) hnew_x6).1
      dsimp only [N1, N2, N3, N4, N5, N6, N7] at *; omega
    · intro w hw; rw [hR_only w hw]
      have hd1 := degN_addEdge_le (fun _ => ∅) (2 : Col7) x z y
      have hd2 := (degN_addEdge_inc N1 c45 hnew_y4).1
      have hd3 := degN_addEdge_le N2 c45 x wx4 y
      have hd4 := (degN_addEdge_inc N3 (1 : Col7) hnew_y1).1
      have hd5 := degN_addEdge_le N4 (1 : Col7) x wx1 y
      have hd6 := (degN_addEdge_inc N5 (6 : Col7) hnew_y6).1
      have hd7 := degN_addEdge_le N6 (6 : Col7) x wx6 y
      dsimp only [N1, N2, N3, N4, N5, N6, N7] at *; omega
  -- Case R.card = 2: R = {u, v}, both ∉ tx!
  have hR_eq2 : R.card = 2 := by omega
  have hReq : R = {u, v} := by
    have hsub : R ⊆ {u, v} := fun w hw => by
      rcases hR_sub_uv w (mem_filter.mp hw).2.2 with rfl | rfl <;> simp
    exact eq_of_subset_of_card_le hsub (by rw [card_pair huv]; omega)
  have hdu : d T u = 2 := (mem_filter.mp (hReq ▸ by simp : u ∈ R)).2.2
  have hdv : d T v = 2 := (mem_filter.mp (hReq ▸ by simp : v ∈ R)).2.2
  have huntx : u ∉ tx := hRout hR_eq2 u hdu tx htxT hxtx
  have hvntx : v ∉ tx := hRout hR_eq2 v hdv tx htxT hxtx
  let Au : Blk := W9 ∩ pNbr T u
  let Av : Blk := W9 ∩ pNbr T v
  have hAu5 : 5 ≤ Au.card := by
    have hcompl5 := card_compl_pNbr_deg2 hT hdu
    have hsub : W9 \ pNbr T u ⊆ (univ \ pNbr T u).erase u := fun w hw =>
      mem_erase.mpr ⟨fun h => hu_nW9 (h ▸ (mem_sdiff.mp hw).1), mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩⟩
    have h4 : (W9 \ pNbr T u).card ≤ 4 :=
      (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp h).2.1 rfl⟩), hcompl5])
    have := card_sdiff_add_card_inter W9 (pNbr T u); change 5 ≤ (W9 ∩ pNbr T u).card; omega
  have hAv5 : 5 ≤ Av.card := by
    have hcompl5 := card_compl_pNbr_deg2 hT hdv
    have hsub : W9 \ pNbr T v ⊆ (univ \ pNbr T v).erase v := fun w hw =>
      mem_erase.mpr ⟨fun h => hv_nW9 (h ▸ (mem_sdiff.mp hw).1), mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩⟩
    have h4 : (W9 \ pNbr T v).card ≤ 4 :=
      (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp h).2.1 rfl⟩), hcompl5])
    have := card_sdiff_add_card_inter W9 (pNbr T v); change 5 ≤ (W9 ∩ pNbr T v).card; omega
  -- Pick c1c ∈ C1 having distinct hu1 ∈ c1c ∩ Au and hv1 ∈ c1c ∩ Av!
  have hex_c1c_uv : ∃ c1c ∈ C1, ∃ hu1 ∈ c1c ∩ Au, ∃ hv1 ∈ c1c ∩ Av, hu1 ≠ hv1 := by
    by_contra! hbad
    have hle3 : ∀ t ∈ C1, (t ∩ Au).card + (t ∩ Av).card ≤ 3 := fun t ht => by
      have ht3 := Packing.size hT t (hC1T ht)
      by_cases ha : (t ∩ Au).card = 0
      · have := (card_le_card inter_subset_left : (t ∩ Av).card ≤ t.card); omega
      by_cases hb : (t ∩ Av).card = 0
      · have := (card_le_card inter_subset_left : (t ∩ Au).card ≤ t.card); omega
      obtain ⟨a, ha'⟩ := card_pos.mp (by omega : 0 < (t ∩ Au).card)
      obtain ⟨b, hb'⟩ := card_pos.mp (by omega : 0 < (t ∩ Av).card)
      have hab : a = b := hbad t ht a ha' b hb'
      have h1a : (t ∩ Au).card = 1 := by
        have hsub : t ∩ Au ⊆ {b} := fun w hw => mem_singleton.mpr (hbad t ht w hw b hb')
        have := card_le_card hsub; simp at this; omega
      have h1b : (t ∩ Av).card = 1 := by
        have hsub : t ∩ Av ⊆ {a} := fun w hw => mem_singleton.mpr (hbad t ht a ha' w hw).symm
        have := card_le_card hsub; simp at this; omega
      omega
    have hsum : ∑ t ∈ C1, ((t ∩ Au).card + (t ∩ Av).card) ≤ 9 :=
      (sum_le_sum hle3).trans (by rw [sum_const, smul_eq_mul, hC1_3])
    have hbia : Au = C1.biUnion fun t => t ∩ Au := by ext w; simp only [Au, W9, mem_inter, mem_biUnion, id_eq]; exact ⟨fun ⟨⟨t, ht, hwt⟩, hp⟩ => ⟨t, ht, hwt, ⟨t, ht, hwt⟩, hp⟩, fun ⟨t, ht, hwt, _, hp⟩ => ⟨⟨t, ht, hwt⟩, hp⟩⟩
    have hbib : Av = C1.biUnion fun t => t ∩ Av := by ext w; simp only [Av, W9, mem_inter, mem_biUnion, id_eq]; exact ⟨fun ⟨⟨t, ht, hwt⟩, hp⟩ => ⟨t, ht, hwt, ⟨t, ht, hwt⟩, hp⟩, fun ⟨t, ht, hwt, _, hp⟩ => ⟨⟨t, ht, hwt⟩, hp⟩⟩
    have hca := card_biUnion_le (s := C1) (t := fun t => t ∩ Au); rw [← hbia] at hca
    have hcb := card_biUnion_le (s := C1) (t := fun t => t ∩ Av); rw [← hbib] at hcb
    rw [sum_add_distrib] at hsum; omega
  obtain ⟨c1c, hc1c, hu1, hhu1, hv1, hhv1, hne_uv1⟩ := hex_c1c_uv
  have hc1c3 : c1c.card = 3 := Packing.size hT c1c (hC1T hc1c)
  have hhu1_c : hu1 ∈ c1c := (mem_inter.mp hhu1).1
  have hhu1_W : hu1 ∈ W9 := (mem_inter.mp (mem_inter.mp hhu1).2).1
  have hhu1_p : hu1 ∈ pNbr T u := (mem_inter.mp (mem_inter.mp hhu1).2).2
  have hhu1_nex : hu1 ≠ x := fun h => hx_nW9 (h ▸ hhu1_W)
  have hhu1_neu : hu1 ≠ u := fun h => hu_nW9 (h ▸ hhu1_W)
  have hhu1_nev : hu1 ≠ v := fun h => hv_nW9 (h ▸ hhu1_W)
  have hhv1_c : hv1 ∈ c1c := (mem_inter.mp hhv1).1
  have hhv1_W : hv1 ∈ W9 := (mem_inter.mp (mem_inter.mp hhv1).2).1
  have hhv1_p : hv1 ∈ pNbr T v := (mem_inter.mp (mem_inter.mp hhv1).2).2
  have hhv1_nex : hv1 ≠ x := fun h => hx_nW9 (h ▸ hhv1_W)
  have hhv1_neu : hv1 ≠ u := fun h => hu_nW9 (h ▸ hhv1_W)
  have hhv1_nev : hv1 ≠ v := fun h => hv_nW9 (h ▸ hhv1_W)
  -- Pick distinct hu6 ∈ (W9 \ c1c) ∩ Au and hv6 ∈ (W9 \ c1c) ∩ Av!
  have hhu6_2 : 2 ≤ ((W9 \ c1c) ∩ pNbr T u).card := by
    have hsub : Au ⊆ c1c ∪ ((W9 \ c1c) ∩ pNbr T u) := fun w hw => by
      by_cases hc : w ∈ c1c; exact mem_union_left _ hc
      exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hw).1, hc⟩, (mem_inter.mp hw).2⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); omega
  have hhv6_2 : 2 ≤ ((W9 \ c1c) ∩ pNbr T v).card := by
    have hsub : Av ⊆ c1c ∪ ((W9 \ c1c) ∩ pNbr T v) := fun w hw => by
      by_cases hc : w ∈ c1c; exact mem_union_left _ hc
      exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hw).1, hc⟩, (mem_inter.mp hw).2⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); omega
  obtain ⟨hu6, hhu6⟩ := card_pos.mp (by omega : 0 < ((W9 \ c1c) ∩ pNbr T u).card)
  have hhv6_pos : 0 < (((W9 \ c1c) ∩ pNbr T v).erase hu6).card := by
    by_cases h : hu6 ∈ (W9 \ c1c) ∩ pNbr T v
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨hv6, hhv6_er⟩ := card_pos.mp hhv6_pos
  have hne_uv6 : hu6 ≠ hv6 := (mem_erase.mp hhv6_er).1.symm
  have hhv6 := (mem_erase.mp hhv6_er).2
  have hhu6_W : hu6 ∈ W9 := (mem_sdiff.mp (mem_inter.mp hhu6).1).1
  have hhu6_nc : hu6 ∉ c1c := (mem_sdiff.mp (mem_inter.mp hhu6).1).2
  have hhu6_p : hu6 ∈ pNbr T u := (mem_inter.mp hhu6).2
  have hhu6_nex : hu6 ≠ x := fun h => hx_nW9 (h ▸ hhu6_W)
  have hhu6_neu : hu6 ≠ u := fun h => hu_nW9 (h ▸ hhu6_W)
  have hhu6_nev : hu6 ≠ v := fun h => hv_nW9 (h ▸ hhu6_W)
  have hhu6_ne1 : hu6 ≠ hu1 := fun h => hhu6_nc (h ▸ hhu1_c)
  have hhv6_W : hv6 ∈ W9 := (mem_sdiff.mp (mem_inter.mp hhv6).1).1
  have hhv6_nc : hv6 ∉ c1c := (mem_sdiff.mp (mem_inter.mp hhv6).1).2
  have hhv6_p : hv6 ∈ pNbr T v := (mem_inter.mp hhv6).2
  have hhv6_nex : hv6 ≠ x := fun h => hx_nW9 (h ▸ hhv6_W)
  have hhv6_neu : hv6 ≠ u := fun h => hu_nW9 (h ▸ hhv6_W)
  have hhv6_nev : hv6 ≠ v := fun h => hv_nW9 (h ▸ hhv6_W)
  have hhv6_ne1 : hv6 ≠ hv1 := fun h => hhv6_nc (h ▸ hhv1_c)
  let col := colOf c1c
  have hcolp := hcol_proper c1c hc1c
  -- Pick wx4 ∈ uncV col 4 \ insert u (insert v tx) (|...| ≤ 5 < 6)!
  have hwx4_pos : 0 < (uncV col (4 : Col7) \ insert u (insert v tx)).card := by
    have h6 : 6 ≤ (uncV col (4 : Col7)).card := hunc4_card c1c hc1c
    have h5 : (insert u (insert v tx)).card ≤ 5 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by omega)) 1)
    have := card_sdiff_add_card_inter (uncV col (4 : Col7)) (insert u (insert v tx))
    have := card_le_card (inter_subset_right (s₁ := uncV col (4 : Col7)) (s₂ := insert u (insert v tx)))
    omega
  obtain ⟨wx4, hwx4⟩ := card_pos.mp hwx4_pos
  have hwx4_u := (mem_sdiff.mp hwx4).1
  have hwx4_neu : wx4 ≠ u := fun h => (mem_sdiff.mp hwx4).2 (h ▸ mem_insert_self _ _)
  have hwx4_nev : wx4 ≠ v := fun h => (mem_sdiff.mp hwx4).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
  have hwx4_ntx : wx4 ∉ tx := fun h => (mem_sdiff.mp hwx4).2 (mem_insert_of_mem (mem_insert_of_mem h))
  have hwx4_nex : wx4 ≠ x := fun h => hwx4_ntx (h ▸ hxtx)
  -- Pick wx6 ∈ (W9 \ c1c) \ insert hu6 (insert hv6 (insert wx4 tx)) (6 - 2 - 3 = 1 ≥ 1)!
  have hwx6_pos : 0 < ((W9 \ c1c) \ insert hu6 (insert hv6 (insert wx4 tx))).card := by
    have h6 : (W9 \ c1c).card = 6 := by rw [card_sdiff_of_subset (hC1_subW c1c hc1c), hW9_9, hc1c3]
    have hsub : (W9 \ c1c) ∩ insert hu6 (insert hv6 (insert wx4 tx)) ⊆
        insert hu6 (insert hv6 (insert wx4 (tx.erase x))) := fun w hw => by
      have h1 := (mem_inter.mp hw).1; have h2 := (mem_inter.mp hw).2
      rcases mem_insert.mp h2 with rfl | h2; exact mem_insert_self _ _
      rcases mem_insert.mp h2 with rfl | h2; exact mem_insert_of_mem (mem_insert_self _ _)
      rcases mem_insert.mp h2 with rfl | h2; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hx_nW9 (h ▸ (mem_sdiff.mp h1).1), h2⟩)))
    have h5 : (insert hu6 (insert hv6 (insert wx4 (tx.erase x)))).card ≤ 5 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (by rw [card_erase_of_mem hxtx, htx3])) 1)) 1)
    have hle := (card_le_card hsub).trans h5
    have := card_sdiff_add_card_inter (W9 \ c1c) (insert hu6 (insert hv6 (insert wx4 tx))); omega
  obtain ⟨wx6, hwx6⟩ := card_pos.mp hwx6_pos
  have hwx6_W : wx6 ∈ W9 := (mem_sdiff.mp (mem_sdiff.mp hwx6).1).1
  have hwx6_nc : wx6 ∉ c1c := (mem_sdiff.mp (mem_sdiff.mp hwx6).1).2
  have hwx6_nehu6 : wx6 ≠ hu6 := fun h => (mem_sdiff.mp hwx6).2 (h ▸ mem_insert_self _ _)
  have hwx6_nehv6 : wx6 ≠ hv6 := fun h => (mem_sdiff.mp hwx6).2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
  have hwx6_new4 : wx6 ≠ wx4 := fun h => (mem_sdiff.mp hwx6).2 (mem_insert_of_mem (mem_insert_of_mem (h ▸ mem_insert_self _ _)))
  have hwx6_ntx : wx6 ∉ tx := fun h => (mem_sdiff.mp hwx6).2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h)))
  have hwx6_nex : wx6 ≠ x := fun h => hwx6_ntx (h ▸ hxtx)
  have hwx6_neu : wx6 ≠ u := fun h => hu_nW9 (h ▸ hwx6_W)
  have hwx6_nev : wx6 ≠ v := fun h => hv_nW9 (h ▸ hwx6_W)
  -- Build the 8 edges: {x, u} in 2; {x, v} in 3; {u, hu1}, {v, hv1} in 1; {x, wx4} in 4; {u, hu6}, {v, hv6}, {x, wx6} in 6!
  let N1 := addEdge (fun _ => ∅) (2 : Col7) x u
  have hN1 : Compat7 T col N1 := compat7_addEdge hT (compat7_empty col) hux.symm
    (mem_pNbr_x hx htxT hxtx huntx) (hunc2 c1c hc1c x hx_nW9) (hunc2 c1c hc1c u hu_nW9)
    (by simp [usedV]) (by simp [usedV]) (by simp [usedEdges])
  have hnew_xv : ({x, v} : Blk) ∉ usedEdges N1 := by
    dsimp only [N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]; simp [pair_eq_iff, hvx, huv.symm]
  let N2 := addEdge N1 (3 : Col7) x v
  have hN2 : Compat7 T col N2 := compat7_addEdge hT hN1 hvx.symm
    (mem_pNbr_x hx htxT hxtx hvntx) (hunc3 c1c hc1c x hx_nW9) (hunc3 c1c hc1c v hv_nW9)
    (by dsimp only [N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
    (by dsimp only [N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_xv
  have hnew_u1 : ({u, hu1} : Blk) ∉ usedEdges N2 := by
    dsimp only [N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]; simp [pair_eq_iff, hux, hhu1_nex]
  let N3 := addEdge N2 (1 : Col7) u hu1
  have hN3 : Compat7 T col N3 := compat7_addEdge hT hN2 hhu1_neu.symm hhu1_p
    (hunc1 c1c hc1c u (Or.inl hu_nW9)) (hunc1 c1c hc1c hu1 (Or.inr hhu1_c))
    (by dsimp only [N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
    (by dsimp only [N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_u1
  have hnew_v1 : ({v, hv1} : Blk) ∉ usedEdges N3 := by
    dsimp only [N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
    simp [pair_eq_iff, hvx, hhv1_nex, huv.symm, hhv1_neu, hhu1_nev.symm]
  let N4 := addEdge N3 (1 : Col7) v hv1
  have hN4 : Compat7 T col N4 := compat7_addEdge hT hN3 hhv1_nev.symm hhv1_p
    (hunc1 c1c hc1c v (Or.inl hv_nW9)) (hunc1 c1c hc1c hv1 (Or.inr hhv1_c))
    (by dsimp only [N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [huv.symm, hhu1_nev.symm])
    (by dsimp only [N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hhv1_neu, hne_uv1.symm]) hnew_v1
  have hnew_x4 : ({x, wx4} : Blk) ∉ usedEdges N4 := by
    dsimp only [N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
    simp [pair_eq_iff, hux.symm, hvx.symm, hhu1_nex.symm, hhv1_nex.symm, hwx4_nex, hwx4_neu, hwx4_nev]
  let N5 := addEdge N4 (4 : Col7) x wx4
  have hN5 : Compat7 T col N5 := compat7_addEdge hT hN4 hwx4_nex.symm
    (mem_pNbr_x hx htxT hxtx hwx4_ntx) (hunc4_x c1c hc1c) hwx4_u
    (by dsimp only [N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
    (by dsimp only [N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_x4
  have hnew_u6 : ({u, hu6} : Blk) ∉ usedEdges N5 := by
    dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
    simp [pair_eq_iff, hux, huv, hhu6_nex, hhu6_neu, hhu6_nev, hhu6_ne1, hhv1_neu.symm]
  let N6 := addEdge N5 (6 : Col7) u hu6
  have hN6 : Compat7 T col N6 := compat7_addEdge hT hN5 hhu6_neu.symm hhu6_p
    (hunc6 c1c hc1c u (fun h => hu_nW9 (hC1_subW c1c hc1c h))) (hunc6 c1c hc1c hu6 hhu6_nc)
    (by dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp)
    (by dsimp only [N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp) hnew_u6
  have hnew_v6 : ({v, hv6} : Blk) ∉ usedEdges N6 := by
    dsimp only [N6, N5, N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
    simp [pair_eq_iff, hvx, huv.symm, hhv6_nex, hhv6_neu, hhv6_nev, hhv6_ne1, hhu1_nev.symm, hhu6_nev.symm]
  let N7 := addEdge N6 (6 : Col7) v hv6
  have hN7 : Compat7 T col N7 := compat7_addEdge hT hN6 hhv6_nev.symm hhv6_p
    (hunc6 c1c hc1c v (fun h => hv_nW9 (hC1_subW c1c hc1c h))) (hunc6 c1c hc1c hv6 hhv6_nc)
    (by dsimp only [N6, N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [huv.symm, hhu6_nev.symm])
    (by dsimp only [N6, N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hhv6_neu, hne_uv6.symm]) hnew_v6
  have hnew_x6 : ({x, wx6} : Blk) ∉ usedEdges N7 := by
    dsimp only [N7, N6, N5, N4, N3, N2, N1]; simp only [mem_usedEdges_addEdge, usedEdges_empty]
    simp [pair_eq_iff, hux.symm, hvx.symm, hhu1_nex.symm, hhv1_nex.symm, hhu6_nex.symm, hhv6_nex.symm,
      hwx6_nex, hwx6_neu, hwx6_nev, hwx6_new4]
  let N8 := addEdge N7 (6 : Col7) x wx6
  have hN8 : Compat7 T col N8 := compat7_addEdge hT hN7 hwx6_nex.symm
    (mem_pNbr_x hx htxT hxtx hwx6_ntx) (hunc6 c1c hc1c x (fun h => hx_nW9 (hC1_subW c1c hc1c h))) (hunc6 c1c hc1c wx6 hwx6_nc)
    (by dsimp only [N7, N6, N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hux.symm, hvx.symm, hhu6_nex.symm, hhv6_nex.symm])
    (by dsimp only [N7, N6, N5, N4, N3, N2, N1]; simp only [mem_usedV_addEdge, usedV_empty]; simp [hwx6_neu, hwx6_nev, hwx6_nehu6, hwx6_nehv6])
    hnew_x6
  refine recovery_of_compat7 hT hx huniq hcolp hN8 ?_ ?_
  · have hd1 := (degN_addEdge_inc (fun _ => ∅) (2 : Col7) (u := x) (v := u) (by simp [usedEdges])).1
    have hd2 := (degN_addEdge_inc N1 (3 : Col7) hnew_xv).1
    have hd3 := degN_addEdge_le N2 (1 : Col7) u hu1 x
    have hd4 := degN_addEdge_le N3 (1 : Col7) v hv1 x
    have hd5 := (degN_addEdge_inc N4 (4 : Col7) hnew_x4).1
    have hd6 := degN_addEdge_le N5 (6 : Col7) u hu6 x
    have hd7 := degN_addEdge_le N6 (6 : Col7) v hv6 x
    have hd8 := (degN_addEdge_inc N7 (6 : Col7) hnew_x6).1
    dsimp only [N1, N2, N3, N4, N5, N6, N7, N8] at *; omega
  · intro w hw; rcases hR_sub_uv w hw with hw' | hw'
    · rw [hw']
      have hd1 := (degN_addEdge_inc (fun _ => ∅) (2 : Col7) (u := x) (v := u) (by simp [usedEdges])).2
      have hd2 := degN_addEdge_le N1 (3 : Col7) x v u
      have hd3 := (degN_addEdge_inc N2 (1 : Col7) hnew_u1).1
      have hd4 := degN_addEdge_le N3 (1 : Col7) v hv1 u
      have hd5 := degN_addEdge_le N4 (4 : Col7) x wx4 u
      have hd6 := (degN_addEdge_inc N5 (6 : Col7) hnew_u6).1
      have hd7 := degN_addEdge_le N6 (6 : Col7) v hv6 u
      have hd8 := degN_addEdge_le N7 (6 : Col7) x wx6 u
      dsimp only [N1, N2, N3, N4, N5, N6, N7, N8] at *; omega
    · rw [hw']
      have hd1 := degN_addEdge_le (fun _ => ∅) (2 : Col7) x u v
      have hd2 := (degN_addEdge_inc N1 (3 : Col7) hnew_xv).2
      have hd3 := degN_addEdge_le N2 (1 : Col7) u hu1 v
      have hd4 := (degN_addEdge_inc N3 (1 : Col7) hnew_v1).1
      have hd5 := degN_addEdge_le N4 (4 : Col7) x wx4 v
      have hd6 := degN_addEdge_le N5 (6 : Col7) u hu6 v
      have hd7 := (degN_addEdge_inc N6 (6 : Col7) hnew_v6).1
      have hd8 := degN_addEdge_le N7 (6 : Col7) x wx6 v
      dsimp only [N1, N2, N3, N4, N5, N6, N7, N8] at *; omega

end E19M15W9

open Finset E19NineStar E19M15W9 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro T hT x hx huniq h15 hR2 hRout hw9
  exact solve_w9_split hT hx huniq h15 hR2 hRout hw9
