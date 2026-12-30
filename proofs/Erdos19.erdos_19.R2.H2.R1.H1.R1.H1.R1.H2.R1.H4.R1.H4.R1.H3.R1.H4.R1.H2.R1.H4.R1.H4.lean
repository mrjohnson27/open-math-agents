import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1

/-! Proof of `H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H4` (TenOnNine with two degree-1 vertices). -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace E19H4H3H4H2R1H4R1H4

open E19NineStar

abbrev Pt := Fin 12
abbrev Blk := Finset Pt
abbrev Spc := Finset Blk
abbrev Col7 := Fin 7

abbrev TriplesLocal (M : Spc) : Spc := M.filter fun a => 3 ≤ a.card
abbrev PairsLocal (M : Spc) : Spc := M.filter fun a => a.card = 2

private lemma pair_other {e : Blk} (h2 : e.card = 2) {x : Pt} (hx : x ∈ e) :
    ∃ y : Pt, y ≠ x ∧ e = {x, y} := by
  have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hx, h2]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hy' : y ∈ e.erase x := hy ▸ mem_singleton_self y
  refine ⟨y, (mem_erase.mp hy').1, ?_⟩
  ext v; simp only [mem_insert, mem_singleton]
  constructor
  · intro hv
    by_cases hvx : v = x
    · exact Or.inl hvx
    · right; have : v ∈ e.erase x := mem_erase.mpr ⟨hvx, hv⟩; rw [hy] at this; exact mem_singleton.mp this
  · rintro (rfl | rfl); exact hx; exact (mem_erase.mp hy').2

private lemma pair_comm (u v : Pt) : ({u, v} : Blk) = {v, u} := by ext w; simp [or_comm]

private lemma triples_complete {T : Spc} (hT : Packing T) :
    TriplesLocal (complete T) = T := by
  ext a; simp only [TriplesLocal, complete, mem_filter, mem_union]
  constructor
  · rintro ⟨ha | ha, h3⟩
    · exact ha
    · have h2 := (mem_powersetCard.mp ha.1).2; omega
  · intro ha; exact ⟨Or.inl ha, by rw [Packing.size hT a ha]⟩

private lemma mem_pairs_complete {T : Spc} (hT : Packing T) {u v : Pt} (huv : u ≠ v) :
    ({u, v} : Blk) ∈ PairsLocal (complete T) ↔ ∀ t ∈ T, ¬ (u ∈ t ∧ v ∈ t) := by
  simp only [PairsLocal, complete, mem_filter, mem_union]
  constructor
  · rintro ⟨hTmem | ⟨_, hmiss⟩, _⟩
    · have := Packing.size hT {u, v} hTmem; rw [card_pair huv] at this; omega
    · intro t ht ⟨hut, hvt⟩
      exact hmiss t ht (fun w hw => by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)
  · intro hmiss
    refine ⟨Or.inr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair huv⟩, ?_⟩, card_pair huv⟩
    intro t ht hsub
    exact hmiss t ht ⟨hsub (mem_insert_self u {v}), hsub (mem_insert_of_mem (mem_singleton_self v))⟩

private lemma complete_size {T : Spc} (hT : Packing T) : ∀ a ∈ complete T, 2 ≤ a.card := by
  intro a ha
  rcases mem_union.mp ha with haT | haP
  · rw [Packing.size hT a haT]; omega
  · rw [(mem_powersetCard.mp (mem_filter.mp haP).1).2]

private lemma complete_upper {T : Spc} (hT : Packing T) : ∀ a ∈ complete T, a.card ≤ 3 := by
  intro a ha
  rcases mem_union.mp ha with haT | haP
  · rw [Packing.size hT a haT]
  · rw [(mem_powersetCard.mp (mem_filter.mp haP).1).2]; omega

private lemma complete_linear {T : Spc} (hT : Packing T) :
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

private lemma complete_cover {T : Spc} :
    ∀ u v : Pt, u ≠ v → ∃ a ∈ complete T, u ∈ a ∧ v ∈ a := by
  intro u v huv
  by_cases hex : ∃ t ∈ T, ({u, v} : Blk) ⊆ t
  · obtain ⟨t, ht, hsub⟩ := hex
    exact ⟨t, mem_union_left _ ht, hsub (by simp), hsub (by simp)⟩
  · push Not at hex
    refine ⟨{u, v}, mem_union_right _ (mem_filter.mpr ⟨?_, hex⟩), by simp, by simp⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair huv⟩

private lemma pair_deg_complete {T : Spc} (hT : Packing T) (v : Pt) :
    d (PairsLocal (complete T)) v + 2 * d T v = 11 := by
  have h := pair_degree_eq (complete_size hT) (complete_linear hT) complete_cover (complete_upper hT) v
  have ht : TriplesLocal (complete T) = T := triples_complete hT
  simpa only [PairsLocal, TriplesLocal, ht] using h

private structure Compat7 (T : Spc) (c : ↑T → Col7) (N : Col7 → Spc) : Prop where
  sub : ∀ i, N i ⊆ PairsLocal (complete T)
  match_ : ∀ i, ∀ e ∈ N i, ∀ f ∈ N i, e ≠ f → Disjoint e f
  avoid : ∀ A : ↑T, ∀ e ∈ N (c A), Disjoint A.1 e
  disj : ∀ i j, i ≠ j → Disjoint (N i) (N j)

private abbrev usedEdges (N : Col7 → Spc) : Spc := (univ : Finset Col7).biUnion N
private abbrev degN (N : Col7 → Spc) (v : Pt) : ℕ := d (usedEdges N) v

private lemma recovery_of_hard_star {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Col7 → Spc} (hN : Compat7 T c N)
    (hdeg : ∀ v : Pt, d T v = 1 → 4 ≤ degN N v)
    (hdeg2 : ∀ v : Pt, d T v = 2 → 2 ≤ degN N v)
    (v0 : Pt)
    (hstar : ∀ u v : Pt, u ≠ v →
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
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < B.card)
      obtain ⟨w, hwB, hwv0⟩ : ∃ w ∈ B, w ≠ v0 := by
        by_cases ha0 : a = v0
        · exact ⟨b, hb, fun h => hab (ha0.trans h.symm)⟩
        · exact ⟨a, ha, ha0⟩
      refine ⟨w, hwB, ?_⟩
      have hsub : (E.filter fun e => w ∈ e ∧ e ⊆ B ∧ 2 + ∑ z ∈ e, d T z ≤ 7) ⊆ {({w, v0} : Blk)} := by
        intro e he
        obtain ⟨heE, hwe, heB, hsum⟩ := mem_filter.mp he
        have h2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
        obtain ⟨z, hzw, rfl⟩ := pair_other h2 hwe
        rw [sum_pair hzw.symm] at hsum
        have hw5 : d E w = 5 := (mem_filter.mp (hB hwB)).2
        have hz5 : d E z = 5 := (mem_filter.mp (hB (heB (by simp)))).2
        rcases hstar w z hzw.symm hw5 hz5 (by omega) with hw0 | hz0
        · exact absurd hw0 hwv0
        · rw [hz0]; exact mem_singleton_self _
      exact (card_le_card hsub).trans (by simp)

private lemma pick_from_sdiff {S F : Blk} (hlt : F.card < S.card) :
    ∃ w ∈ S, w ∉ F := by
  have hpos : 0 < (S \ F).card := by
    have := card_sdiff_add_card_inter S F
    have := card_le_card (inter_subset_right (s₁ := S) (s₂ := F))
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hpos
  exact ⟨w, (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩

private lemma degN_ge_of_distinct_colors {N : Col7 → Spc} (hdisj : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    {u : Pt} {S : Finset Col7}
    (hS : ∀ i ∈ S, ∃ v : Pt, ({u, v} : Blk) ∈ N i) :
    S.card ≤ degN N u := by
  have hcard : (S.biUnion fun i => (N i).filter fun e => u ∈ e).card ≤ degN N u := by
    refine card_le_card fun e he => ?_
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    obtain ⟨heN, hue⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, heN⟩, hue⟩
  rw [card_biUnion (fun i _ j _ hij => disjoint_filter_filter (hdisj i j hij))] at hcard
  have hge1 : ∀ i ∈ S, 1 ≤ ((N i).filter fun e => u ∈ e).card := fun i hi => by
    obtain ⟨v, hv⟩ := hS i hi
    exact card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨hv, by simp⟩⟩
  have hsum : S.card ≤ ∑ i ∈ S, ((N i).filter fun e => u ∈ e).card := by
    calc S.card = ∑ _i ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, ((N i).filter fun e => u ∈ e).card := sum_le_sum hge1
  omega

private lemma recovery_of_W1_U3 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Col7 → Spc} (hN : Compat7 T c N)
    {W1 : Blk} (hW1_deg3 : ∀ w ∈ W1, 3 ≤ d T w)
    {u1 u2 u3 : Pt} (hU3 : ∀ v : Pt, v ∉ W1 → v = u1 ∨ v = u2 ∨ v = u3)
    (hdu1 : d T u1 = 1) (hdu2 : d T u2 = 1)
    (hdN1 : 5 ≤ degN N u1) (hdN2 : 5 ≤ degN N u2)
    (hdN3 : (d T u3 = 1 → 4 ≤ degN N u3) ∧ (d T u3 = 2 → 2 ≤ degN N u3)) :
    SaturatedRecovery T := by
  let P := PairsLocal (complete T)
  let U := usedEdges N
  let E := P \ U
  have hU_sub : U ⊆ P := fun e he => by obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hN.sub i hi
  have hsplit : ∀ v : Pt, d E v + degN N v = d P v := fun v => by
    have h := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => v ∈ e) hU_sub)
    have heq : (P.filter fun e => v ∈ e) \ (U.filter fun e => v ∈ e) = E.filter (fun e => v ∈ e) := by
      ext e; simp only [E, mem_sdiff, mem_filter]; tauto
    rwa [heq] at h
  have hdE_u1 : d E u1 ≤ 4 := by
    have := hsplit u1; have := pair_deg_complete hT u1; change d P u1 + 2 * d T u1 = 11 at this; omega
  have hdE_u2 : d E u2 ≤ 4 := by
    have := hsplit u2; have := pair_deg_complete hT u2; change d P u2 + 2 * d T u2 = 11 at this; omega
  refine recovery_of_hard_star hT hc hN ?_ ?_ u3 ?_
  · intro v hv1
    by_cases hvW : v ∈ W1
    · have := hW1_deg3 v hvW; omega
    · rcases hU3 v hvW with rfl | rfl | rfl; omega; omega; exact hdN3.1 hv1
  · intro v hv2
    by_cases hvW : v ∈ W1
    · have := hW1_deg3 v hvW; omega
    · rcases hU3 v hvW with rfl | rfl | rfl; omega; omega; exact hdN3.2 hv2
  · intro a b _ ha5 hb5 hsum
    change d E a = 5 at ha5; change d E b = 5 at hb5
    by_contra hnot; push Not at hnot
    have haW : a ∈ W1 := by
      by_contra ha_nW
      rcases hU3 a ha_nW with rfl | rfl | rfl; omega; omega; exact hnot.1 rfl
    have hbW : b ∈ W1 := by
      by_contra hb_nW
      rcases hU3 b hb_nW with rfl | rfl | rfl; omega; omega; exact hnot.2 rfl
    have := hW1_deg3 a haW; have := hW1_deg3 b hbW; omega

private lemma mem_pairs_of_disj {T : Spc} (hT : Packing T)
    {H : Spc} {W1 : Blk} (hH_sub : ∀ a ∈ H, a ⊆ W1)
    {t1 t2 : Blk} (hTH : T \ H = {t1, t2})
    {u v : Pt} (huv : u ≠ v) (hu_nW : u ∉ W1)
    (ht1 : ¬ (u ∈ t1 ∧ v ∈ t1)) (ht2 : ¬ (u ∈ t2 ∧ v ∈ t2)) :
    ({u, v} : Blk) ∈ PairsLocal (complete T) := by
  refine (mem_pairs_complete hT huv).mpr fun t ht ⟨hut, hvt⟩ => ?_
  by_cases htH : t ∈ H
  · exact hu_nW (hH_sub t htH hut)
  · have ht_sd : t ∈ T \ H := mem_sdiff.mpr ⟨ht, htH⟩
    rw [hTH] at ht_sd; simp only [mem_insert, mem_singleton] at ht_sd
    rcases ht_sd with rfl | rfl; exact ht1 ⟨hut, hvt⟩; exact ht2 ⟨hut, hvt⟩

private lemma d_T_eq_of_nW {T H : Spc} {W1 : Blk} (hH_sub : ∀ a ∈ H, a ⊆ W1)
    {t1 t2 : Blk} (ht12 : t1 ≠ t2) (hTH : T \ H = {t1, t2})
    {u : Pt} (hu_nW : u ∉ W1) :
    d T u = (if u ∈ t1 then 1 else 0) + (if u ∈ t2 then 1 else 0) := by
  have hfilt : T.filter (fun t => u ∈ t) = ({t1, t2} : Spc).filter (fun t => u ∈ t) := by
    ext t; simp only [mem_filter]
    constructor
    · intro ⟨htT, hut⟩
      have ht_nH : t ∉ H := fun htH => hu_nW (hH_sub t htH hut)
      have : t ∈ T \ H := mem_sdiff.mpr ⟨htT, ht_nH⟩
      rw [hTH] at this; exact ⟨this, hut⟩
    · intro ⟨ht12m, hut⟩
      rw [← hTH] at ht12m; exact ⟨(mem_sdiff.mp ht12m).1, hut⟩
  change (T.filter fun t => u ∈ t).card = _
  rw [hfilt]
  by_cases h1 : u ∈ t1 <;> by_cases h2 : u ∈ t2
  · have : ({t1, t2} : Spc).filter (fun t => u ∈ t) = {t1, t2} := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]; constructor; exact And.left; rintro (rfl | rfl) <;> simp [h1, h2]
    rw [this, card_pair ht12]; simp [h1, h2]
  · have : ({t1, t2} : Spc).filter (fun t => u ∈ t) = {t1} := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]; constructor
      · rintro ⟨rfl | rfl, ht⟩; rfl; exact absurd ht h2
      · rintro rfl; exact ⟨Or.inl rfl, h1⟩
    rw [this, card_singleton]; simp [h1, h2]
  · have : ({t1, t2} : Spc).filter (fun t => u ∈ t) = {t2} := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]; constructor
      · rintro ⟨rfl | rfl, ht⟩; exact absurd ht h1; rfl
      · rintro rfl; exact ⟨Or.inr rfl, h2⟩
    rw [this, card_singleton]; simp [h1, h2]
  · have : ({t1, t2} : Spc).filter (fun t => u ∈ t) = ∅ := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl | rfl, ht⟩; exact h1 ht; exact h2 ht
    rw [this, card_empty]; simp [h1, h2]

private lemma pair_disj_of_ne {a b c d : Pt}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : Blk) {c, d} := by
  rw [disjoint_left]; intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢
  rcases hv with rfl | rfl <;> tauto

private lemma disj_of_tag {N : Col7 → Spc} (tag : Blk → Col7)
    (htag : ∀ i, ∀ e ∈ N i, tag e = i) :
    ∀ i j, i ≠ j → Disjoint (N i) (N j) := fun i j hij =>
  disjoint_left.mpr fun e hei hej => hij ((htag i e hei).symm.trans (htag j e hej))

private lemma card_finset_le_5 {a b c d e : Pt} : ({a, b, c, d, e} : Blk).card ≤ 5 := by
  have := card_insert_le a {b, c, d, e}; have := card_insert_le b {c, d, e}
  have := card_insert_le c {d, e}; have := card_insert_le d {e}; rw [card_singleton] at this; omega

private lemma card_finset_le_6 {a b c d e f : Pt} : ({a, b, c, d, e, f} : Blk).card ≤ 6 := by
  have := card_insert_le a {b, c, d, e, f}; have := card_finset_le_5 (a := b) (b := c) (c := d) (d := e) (e := f); omega

private lemma card_finset_le_7 {a b c d e f g : Pt} : ({a, b, c, d, e, f, g} : Blk).card ≤ 7 := by
  have := card_insert_le a {b, c, d, e, f, g}; have := card_finset_le_6 (a := b) (b := c) (c := d) (d := e) (e := f) (f := g); omega

/-- Helper: build the base 7-coloring from `cH` (splitting class 1 at `a3`), putting `tA` in `cA` and `tB` in `cB`. -/
private def mkCol7 {T H : Spc} (cH : ↑H → Fin 4) (a3 tA : Blk) (cA cB : Col7) : ↑T → Col7 :=
  fun A =>
    if hA : A.1 ∈ H then
      let k := cH ⟨A.1, hA⟩
      if k = 0 then 0
      else if k = 1 then (if A.1 = a3 then 2 else 1)
      else if k = 2 then 3
      else 4
    else if A.1 = tA then cA else cB

private lemma mkCol7_H_prop {T H : Spc} {cH : ↑H → Fin 4}
    (hcH_prop : ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → cH A ≠ cH B)
    {a3 tA : Blk} {cA cB : Col7}
    {A B : ↑T} (hA : A.1 ∈ H) (hB : B.1 ∈ H) (hAB : A ≠ B) (hmeet : (A.1 ∩ B.1).Nonempty) :
    mkCol7 cH a3 tA cA cB A ≠ mkCol7 cH a3 tA cA cB B := by
  have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  have hne_c : cH ⟨A.1, hA⟩ ≠ cH ⟨B.1, hB⟩ :=
    hcH_prop ⟨A.1, hA⟩ ⟨B.1, hB⟩ (fun h => hne (Subtype.mk.inj h)) hmeet
  have h0123 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k => by have := k.isLt; omega
  dsimp only [mkCol7]
  simp only [hA, hB, ↓reduceDIte]
  have hfn : ∀ (k : Fin 4) (a : Blk),
      (if k = 0 then (0 : Col7) else if k = 1 then (if a = a3 then 2 else 1) else if k = 2 then 3 else 4) =
      match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => if a = a3 then 2 else 1 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4 := by
    intro k a; fin_cases k <;> simp
  rcases h0123 (cH ⟨A.1, hA⟩) with hka | hka | hka | hka <;>
  rcases h0123 (cH ⟨B.1, hB⟩) with hkb | hkb | hkb | hkb <;>
  rw [hka, hkb] at hne_c ⊢
  all_goals try exact absurd rfl hne_c
  all_goals (rw [hfn, hfn]; dsimp only; try split_ifs)
  all_goals decide

private lemma mkCol7_H_lt5 {T H : Spc} {cH : ↑H → Fin 4} {a3 tA : Blk} {cA cB : Col7}
    {A : ↑T} (hA : A.1 ∈ H) : (mkCol7 cH a3 tA cA cB A).val < 5 := by
  dsimp only [mkCol7]; simp only [hA, ↓reduceDIte]
  split_ifs <;> decide

private lemma mkCol7_val {T H : Spc} {W1 : Blk} (hH_sub : ∀ a ∈ H, a ⊆ W1)
    {cH : ↑H → Fin 4} {a3 tA tB : Blk} {cA cB : Col7}
    (hTH : T \ H = {tA, tB}) (hcA_ge : 5 ≤ cA.val ∨ cA = 3) (hcB_6 : cB = 6)
    (C : Fin 4 → Spc) (hC_def : ∀ k, C k = (univ.filter fun A : ↑H => cH A = k).image Subtype.val)
    (A : ↑T) :
    (mkCol7 cH a3 tA cA cB A = 0 → A.1 ∈ C 0) ∧
    (mkCol7 cH a3 tA cA cB A = 1 → A.1 ∈ C 1 ∧ A.1 ≠ a3) ∧
    (mkCol7 cH a3 tA cA cB A = 2 → A.1 = a3) ∧
    (mkCol7 cH a3 tA cA cB A = 3 → A.1 ⊆ W1 ∨ (cA = 3 ∧ A.1 = tA)) ∧
    (mkCol7 cH a3 tA cA cB A = 4 → A.1 ⊆ W1) ∧
    (mkCol7 cH a3 tA cA cB A = 5 → cA = 5 ∧ A.1 = tA) ∧
    (mkCol7 cH a3 tA cA cB A = 6 → (cA = 6 ∧ A.1 = tA) ∨ A.1 = tB) := by
  dsimp only [mkCol7]
  by_cases hA : A.1 ∈ H
  · simp only [hA, ↓reduceDIte]
    have h0123 : cH ⟨A.1, hA⟩ = 0 ∨ cH ⟨A.1, hA⟩ = 1 ∨ cH ⟨A.1, hA⟩ = 2 ∨ cH ⟨A.1, hA⟩ = 3 := by
      have := (cH ⟨A.1, hA⟩).isLt; omega
    have hmemC : ∀ k, cH ⟨A.1, hA⟩ = k → A.1 ∈ C k := fun k hk => by
      rw [hC_def k]; exact mem_image.mpr ⟨⟨A.1, hA⟩, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩
    rcases h0123 with hk | hk | hk | hk
    · rw [hk]; simp only [↓reduceIte]
      exact ⟨fun _ => hmemC 0 hk, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hk]; simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      by_cases ha : A.1 = a3
      · rw [if_pos ha]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ha,
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · rw [if_neg ha]
        exact ⟨fun h => absurd h (by decide), fun _ => ⟨hmemC 1 hk, ha⟩, fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hk]; simp only [show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => Or.inl (hH_sub A.1 hA), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hk]; simp only [show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => hH_sub A.1 hA, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · simp only [hA, ↓reduceDIte]
    have hAsd : A.1 ∈ T \ H := mem_sdiff.mpr ⟨A.2, hA⟩
    rw [hTH] at hAsd; simp only [mem_insert, mem_singleton] at hAsd
    by_cases hAtA : A.1 = tA
    · rw [if_pos hAtA]
      refine ⟨fun h => by rcases hcA_ge with h5 | rfl <;> simp_all,
        fun h => by rcases hcA_ge with h5 | rfl <;> simp_all,
        fun h => by rcases hcA_ge with h5 | rfl <;> simp_all,
        fun h => Or.inr ⟨h, hAtA⟩,
        fun h => by rcases hcA_ge with h5 | rfl <;> simp_all,
        fun h => ⟨h, hAtA⟩,
        fun h => Or.inl ⟨h, hAtA⟩⟩
    · rw [if_neg hAtA, hcB_6]
      have hAtB : A.1 = tB := hAsd.resolve_left hAtA
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => Or.inr hAtB⟩

private lemma solve_case_A1 {T H : Spc} {W1 : Blk} (hT : Packing T) (hW1_9 : W1.card = 9)
    (hH_sub : ∀ a ∈ H, a ⊆ W1) (hW1_deg3 : ∀ v ∈ W1, 3 ≤ d T v)
    {cH : ↑H → Fin 4} (hcH_prop : ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → cH A ≠ cH B)
    (C : Fin 4 → Spc) (hC_def : ∀ k, C k = (univ.filter fun A : ↑H => cH A = k).image Subtype.val)
    (hC_sub : ∀ k, C k ⊆ H)
    {a3 : Blk} {F0 F1 F2 : Blk}
    (hF0_def : F0 = W1 \ (C 0).biUnion id) (hF1_def : F1 = a3) (hF2_def : F2 = W1 \ a3)
    (hF0_sub : F0 ⊆ W1) (hF0_card : F0.card = 6) (hF1_sub : F1 ⊆ W1) (hF1_card : F1.card = 3)
    (hF2_sub : F2 ⊆ W1) (hF2_card : F2.card = 6) (hF1_disj_F2 : Disjoint F1 F2)
    (hF1_avoid : ∀ a ∈ C 1, a ≠ a3 → Disjoint a F1)
    {t1 t2 : Blk} (hTH : T \ H = {t1, t2})
    {u1 u2 m w1 w2 : Pt}
    (hu12 : u1 ≠ u2) (hu1m : u1 ≠ m) (hu2m : u2 ≠ m)
    (hu1_nW : u1 ∉ W1) (hu2_nW : u2 ∉ W1) (hm_nW : m ∉ W1)
    (hw1_W1 : w1 ∈ W1) (hw2_W1 : w2 ∈ W1)
    (hU_cov : ∀ v : Pt, v ∉ W1 → v = u1 ∨ v = u2 ∨ v = m)
    (hdu1 : d T u1 = 1) (hdu2 : d T u2 = 1) (hdm : d T m = 2)
    (ht1_eq : t1 = {u1, m, w1}) (ht2_eq : t2 = {u2, m, w2}) :
    SaturatedRecovery T := by
  let c7 := mkCol7 (T := T) cH a3 t1 5 6
  have hc7_prop : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B := by
    intro A B hAB hmeet hceq
    have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    by_cases hA : A.1 ∈ H <;> by_cases hB : B.1 ∈ H
    · exact mkCol7_H_prop hcH_prop hA hB hAB hmeet hceq
    · have hlt : (c7 A).val < 5 := mkCol7_H_lt5 (cH := cH) (a3 := a3) (tA := t1) (cA := 5) (cB := 6) hA
      have hge : 5 ≤ (c7 B).val := by dsimp only [c7, mkCol7]; simp only [hB, ↓reduceDIte]; split_ifs <;> decide
      have := congrArg Fin.val hceq; omega
    · have hlt : (c7 B).val < 5 := mkCol7_H_lt5 (cH := cH) (a3 := a3) (tA := t1) (cA := 5) (cB := 6) hB
      have hge : 5 ≤ (c7 A).val := by dsimp only [c7, mkCol7]; simp only [hA, ↓reduceDIte]; split_ifs <;> decide
      have := congrArg Fin.val hceq; omega
    · dsimp only [c7, mkCol7] at hceq; simp only [hA, hB, ↓reduceDIte] at hceq
      have hAsd : A.1 ∈ T \ H := mem_sdiff.mpr ⟨A.2, hA⟩
      have hBsd : B.1 ∈ T \ H := mem_sdiff.mpr ⟨B.2, hB⟩
      rw [hTH] at hAsd hBsd; simp only [mem_insert, mem_singleton] at hAsd hBsd
      split_ifs at hceq with h1 h2 h2'
      · exact hne (h1.trans h2.symm)
      · exact absurd hceq (by decide)
      · exact absurd hceq (by decide)
      · exact hne ((hAsd.resolve_left h1).trans (hBsd.resolve_left h2').symm)
  have hval := mkCol7_val (T := T) hH_sub (cH := cH) (a3 := a3) (tA := t1) (tB := t2) (cA := 5) (cB := 6) hTH (Or.inl (by decide)) rfl C hC_def
  obtain ⟨q1, hq1F1, hq1_ne⟩ := pick_from_sdiff (S := F1) (F := {w1}) (by rw [hF1_card, card_singleton]; omega)
  have hq1_nw1 : q1 ≠ w1 := by simpa using hq1_ne
  obtain ⟨r1, hr1F1, hr1_ne⟩ := pick_from_sdiff (S := F1) (F := {w2, q1}) (by rw [hF1_card]; have := card_insert_le w2 {q1}; rw [card_singleton] at this; omega)
  have hr1_nw2 : r1 ≠ w2 := fun h => hr1_ne (by simp [h])
  have hr1_nq1 : r1 ≠ q1 := fun h => hr1_ne (by simp [h])
  obtain ⟨p2, hp2F2, hp2_ne⟩ := pick_from_sdiff (S := F2) (F := {w1, w2}) (by rw [hF2_card]; have := card_insert_le w1 {w2}; rw [card_singleton] at this; omega)
  have hp2_nw1 : p2 ≠ w1 := fun h => hp2_ne (by simp [h])
  have hp2_nw2 : p2 ≠ w2 := fun h => hp2_ne (by simp [h])
  obtain ⟨q2, hq2F2, hq2_ne⟩ := pick_from_sdiff (S := F2) (F := {w1, p2}) (by rw [hF2_card]; have := card_insert_le w1 {p2}; rw [card_singleton] at this; omega)
  have hq2_nw1 : q2 ≠ w1 := fun h => hq2_ne (by simp [h])
  have hq2_np2 : q2 ≠ p2 := fun h => hq2_ne (by simp [h])
  obtain ⟨r2, hr2F2, hr2_ne⟩ := pick_from_sdiff (S := F2) (F := {w2, p2, q2}) (by rw [hF2_card]; have := card_insert_le w2 {p2, q2}; have := card_insert_le p2 {q2}; rw [card_singleton] at this; omega)
  have hr2_nw2 : r2 ≠ w2 := fun h => hr2_ne (by simp [h])
  have hr2_np2 : r2 ≠ p2 := fun h => hr2_ne (by simp [h])
  have hr2_nq2 : r2 ≠ q2 := fun h => hr2_ne (by simp [h])
  obtain ⟨p0, hp0F0, hp0_ne⟩ := pick_from_sdiff (S := F0) (F := {w1, w2, p2}) (by rw [hF0_card]; have := card_insert_le w1 {w2, p2}; have := card_insert_le w2 {p2}; rw [card_singleton] at this; omega)
  have hp0_nw1 : p0 ≠ w1 := fun h => hp0_ne (by simp [h])
  have hp0_nw2 : p0 ≠ w2 := fun h => hp0_ne (by simp [h])
  have hp0_np2 : p0 ≠ p2 := fun h => hp0_ne (by simp [h])
  obtain ⟨q0, hq0F0, hq0_ne⟩ := pick_from_sdiff (S := F0) (F := {w1, q1, q2, p0}) (by rw [hF0_card]; have := card_insert_le w1 {q1, q2, p0}; have := card_insert_le q1 {q2, p0}; have := card_insert_le q2 {p0}; rw [card_singleton] at this; omega)
  have hq0_nw1 : q0 ≠ w1 := fun h => hq0_ne (by simp [h])
  have hq0_nq1 : q0 ≠ q1 := fun h => hq0_ne (by simp [h])
  have hq0_nq2 : q0 ≠ q2 := fun h => hq0_ne (by simp [h])
  have hq0_np0 : q0 ≠ p0 := fun h => hq0_ne (by simp [h])
  obtain ⟨r0, hr0F0, hr0_ne⟩ := pick_from_sdiff (S := F0) (F := {w2, r1, r2, p0, q0}) (by rw [hF0_card]; have := card_finset_le_5 (a := w2) (b := r1) (c := r2) (d := p0) (e := q0); omega)
  have hr0_nw2 : r0 ≠ w2 := fun h => hr0_ne (by simp [h])
  have hr0_nr1 : r0 ≠ r1 := fun h => hr0_ne (by simp [h])
  have hr0_nr2 : r0 ≠ r2 := fun h => hr0_ne (by simp [h])
  have hr0_np0 : r0 ≠ p0 := fun h => hr0_ne (by simp [h])
  have hr0_nq0 : r0 ≠ q0 := fun h => hr0_ne (by simp [h])
  obtain ⟨r5, hr5W, hr5_ne⟩ := pick_from_sdiff (S := W1) (F := {w1, w2, r1, r2, r0}) (by rw [hW1_9]; have := card_finset_le_5 (a := w1) (b := w2) (c := r1) (d := r2) (e := r0); omega)
  have hr5_nw1 : r5 ≠ w1 := fun h => hr5_ne (by simp [h])
  have hr5_nw2 : r5 ≠ w2 := fun h => hr5_ne (by simp [h])
  have hr5_nr1 : r5 ≠ r1 := fun h => hr5_ne (by simp [h])
  have hr5_nr2 : r5 ≠ r2 := fun h => hr5_ne (by simp [h])
  have hr5_nr0 : r5 ≠ r0 := fun h => hr5_ne (by simp [h])
  obtain ⟨q6, hq6W, hq6_ne⟩ := pick_from_sdiff (S := W1) (F := {w2, w1, q1, q2, q0}) (by rw [hW1_9]; have := card_finset_le_5 (a := w2) (b := w1) (c := q1) (d := q2) (e := q0); omega)
  have hq6_nw2 : q6 ≠ w2 := fun h => hq6_ne (by simp [h])
  have hq6_nw1 : q6 ≠ w1 := fun h => hq6_ne (by simp [h])
  have hq6_nq1 : q6 ≠ q1 := fun h => hq6_ne (by simp [h])
  have hq6_nq2 : q6 ≠ q2 := fun h => hq6_ne (by simp [h])
  have hq6_nq0 : q6 ≠ q0 := fun h => hq6_ne (by simp [h])
  have hq1_nq2 : q1 ≠ q2 := fun h => disjoint_left.mp hF1_disj_F2 hq1F1 (h ▸ hq2F2)
  have hr1_nr2 : r1 ≠ r2 := fun h => disjoint_left.mp hF1_disj_F2 hr1F1 (h ▸ hr2F2)
  have hW_nu1 : ∀ w ∈ W1, w ≠ u1 := fun w hw h => hu1_nW (h ▸ hw)
  have hW_nu2 : ∀ w ∈ W1, w ≠ u2 := fun w hw h => hu2_nW (h ▸ hw)
  have hW_nm : ∀ w ∈ W1, w ≠ m := fun w hw h => hm_nW (h ▸ hw)
  have hu1_nt2 : u1 ∉ t2 := by rw [ht2_eq]; simp [hu12, hu1m, (hW_nu1 w2 hw2_W1).symm]
  have hu2_nt1 : u2 ∉ t1 := by rw [ht1_eq]; simp [hu12.symm, hu2m, (hW_nu2 w1 hw1_W1).symm]
  have hP_u1 : ∀ w ∈ W1, w ≠ w1 → ({u1, w} : Blk) ∈ PairsLocal (complete T) := fun w hw hww1 =>
    mem_pairs_of_disj hT hH_sub hTH (hW_nu1 w hw).symm hu1_nW
      (fun ⟨_, hwt⟩ => by rw [ht1_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_nu1 w hw h; exact hW_nm w hw h; exact hww1 h)
      (fun ⟨h1, _⟩ => hu1_nt2 h1)
  have hP_u2 : ∀ w ∈ W1, w ≠ w2 → ({u2, w} : Blk) ∈ PairsLocal (complete T) := fun w hw hww2 =>
    mem_pairs_of_disj hT hH_sub hTH (hW_nu2 w hw).symm hu2_nW
      (fun ⟨h1, _⟩ => hu2_nt1 h1)
      (fun ⟨_, hwt⟩ => by rw [ht2_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_nu2 w hw h; exact hW_nm w hw h; exact hww2 h)
  have hP_m : ∀ w ∈ W1, w ≠ w1 → w ≠ w2 → ({m, w} : Blk) ∈ PairsLocal (complete T) := fun w hw h1 h2 =>
    mem_pairs_of_disj hT hH_sub hTH (hW_nm w hw).symm hm_nW
      (fun ⟨_, hwt⟩ => by rw [ht1_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_nu1 w hw h; exact hW_nm w hw h; exact h1 h)
      (fun ⟨_, hwt⟩ => by rw [ht2_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_nu2 w hw h; exact hW_nm w hw h; exact h2 h)
  have hP_12 : ({u1, u2} : Blk) ∈ PairsLocal (complete T) :=
    mem_pairs_of_disj hT hH_sub hTH hu12 hu1_nW (fun ⟨_, h2⟩ => hu2_nt1 h2) (fun ⟨h1, _⟩ => hu1_nt2 h1)
  let N : Col7 → Spc := fun i => match i with
    | ⟨0, _⟩ => {{m, p0}, {u1, q0}, {u2, r0}}
    | ⟨1, _⟩ => {{u1, q1}, {u2, r1}}
    | ⟨2, _⟩ => {{m, p2}, {u1, q2}, {u2, r2}}
    | ⟨3, _⟩ => {{u1, u2}}
    | ⟨4, _⟩ => ∅
    | ⟨5, _⟩ => {{u2, r5}}
    | ⟨6, _⟩ => {{u1, q6}}
  let tag : Blk → Col7 := fun e =>
    if u1 ∈ e ∧ u2 ∈ e then 3
    else if u1 ∈ e then (if q0 ∈ e then 0 else if q1 ∈ e then 1 else if q2 ∈ e then 2 else 6)
    else if u2 ∈ e then (if r0 ∈ e then 0 else if r1 ∈ e then 1 else if r2 ∈ e then 2 else 5)
    else if p0 ∈ e then 0 else 2
  have htag : ∀ i, ∀ e ∈ N i, tag e = i := by
    intro i e he
    fin_cases i <;> dsimp only [N] at he <;> simp only [mem_insert, mem_singleton, notMem_empty] at he
    · rcases he with rfl | rfl | rfl <;> dsimp only [tag]
      · simp [hu1m, hu2m, (hW_nu1 p0 (hF0_sub hp0F0)).symm, (hW_nu2 p0 (hF0_sub hp0F0)).symm]
      · simp [hu12.symm, (hW_nu2 q0 (hF0_sub hq0F0)).symm]
      · simp [hu12, (hW_nu1 r0 (hF0_sub hr0F0)).symm]
    · rcases he with rfl | rfl <;> dsimp only [tag]
      · simp [hu12.symm, (hW_nu2 q1 (hF1_sub hq1F1)).symm, hq0_nq1, hW_nu1 q0 (hF0_sub hq0F0)]
      · simp [hu12, (hW_nu1 r1 (hF1_sub hr1F1)).symm, hr0_nr1, hW_nu2 r0 (hF0_sub hr0F0)]
    · rcases he with rfl | rfl | rfl <;> dsimp only [tag]
      · simp [hu1m, hu2m, (hW_nu1 p2 (hF2_sub hp2F2)).symm, (hW_nu2 p2 (hF2_sub hp2F2)).symm, hp0_np2, hW_nm p0 (hF0_sub hp0F0)]
      · simp [hu12.symm, (hW_nu2 q2 (hF2_sub hq2F2)).symm, hq0_nq2, hq1_nq2, hW_nu1 q0 (hF0_sub hq0F0), hW_nu1 q1 (hF1_sub hq1F1)]
      · simp [hu12, (hW_nu1 r2 (hF2_sub hr2F2)).symm, hr0_nr2, hr1_nr2, hW_nu2 r0 (hF0_sub hr0F0), hW_nu2 r1 (hF1_sub hr1F1)]
    · rcases he with rfl; dsimp only [tag]; simp
    · rcases he with rfl; dsimp only [tag]
      simp [hu12, (hW_nu1 r5 hr5W).symm, hr5_nr0.symm, hr5_nr1.symm, hr5_nr2.symm, hW_nu2 r0 (hF0_sub hr0F0), hW_nu2 r1 (hF1_sub hr1F1), hW_nu2 r2 (hF2_sub hr2F2)]
    · rcases he with rfl; dsimp only [tag]
      simp [hu12.symm, (hW_nu2 q6 hq6W).symm, hq6_nq0.symm, hq6_nq1.symm, hq6_nq2.symm, hW_nu1 q0 (hF0_sub hq0F0), hW_nu1 q1 (hF1_sub hq1F1), hW_nu1 q2 (hF2_sub hq2F2)]
  have hN : Compat7 T c7 N := by
    refine ⟨?_, ?_, ?_, disj_of_tag tag htag⟩
    · intro i e he
      fin_cases i <;> dsimp only [N] at he <;> simp only [mem_insert, mem_singleton, notMem_empty] at he
      · rcases he with rfl | rfl | rfl
        · exact hP_m p0 (hF0_sub hp0F0) hp0_nw1 hp0_nw2
        · exact hP_u1 q0 (hF0_sub hq0F0) hq0_nw1
        · exact hP_u2 r0 (hF0_sub hr0F0) hr0_nw2
      · rcases he with rfl | rfl
        · exact hP_u1 q1 (hF1_sub hq1F1) hq1_nw1
        · exact hP_u2 r1 (hF1_sub hr1F1) hr1_nw2
      · rcases he with rfl | rfl | rfl
        · exact hP_m p2 (hF2_sub hp2F2) hp2_nw1 hp2_nw2
        · exact hP_u1 q2 (hF2_sub hq2F2) hq2_nw1
        · exact hP_u2 r2 (hF2_sub hr2F2) hr2_nw2
      · rcases he with rfl; exact hP_12
      · rcases he with rfl; exact hP_u2 r5 hr5W hr5_nw2
      · rcases he with rfl; exact hP_u1 q6 hq6W hq6_nw1
    · intro i e he f hf hef
      fin_cases i <;> dsimp only [N] at he hf <;> simp only [mem_insert, mem_singleton, notMem_empty] at he hf
      · rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hu1m.symm (hW_nm q0 (hF0_sub hq0F0)).symm (hW_nu1 p0 (hF0_sub hp0F0)) hq0_np0.symm
        · exact pair_disj_of_ne hu2m.symm (hW_nm r0 (hF0_sub hr0F0)).symm (hW_nu2 p0 (hF0_sub hp0F0)) hr0_np0.symm
        · exact (pair_disj_of_ne hu1m.symm (hW_nm q0 (hF0_sub hq0F0)).symm (hW_nu1 p0 (hF0_sub hp0F0)) hq0_np0.symm).symm
        · exact absurd rfl hef
        · exact pair_disj_of_ne hu12 (hW_nu1 r0 (hF0_sub hr0F0)).symm (hW_nu2 q0 (hF0_sub hq0F0)) hr0_nq0.symm
        · exact (pair_disj_of_ne hu2m.symm (hW_nm r0 (hF0_sub hr0F0)).symm (hW_nu2 p0 (hF0_sub hp0F0)) hr0_np0.symm).symm
        · exact (pair_disj_of_ne hu12 (hW_nu1 r0 (hF0_sub hr0F0)).symm (hW_nu2 q0 (hF0_sub hq0F0)) hr0_nq0.symm).symm
        · exact absurd rfl hef
      · rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hu12 (hW_nu1 r1 (hF1_sub hr1F1)).symm (hW_nu2 q1 (hF1_sub hq1F1)) hr1_nq1.symm
        · exact (pair_disj_of_ne hu12 (hW_nu1 r1 (hF1_sub hr1F1)).symm (hW_nu2 q1 (hF1_sub hq1F1)) hr1_nq1.symm).symm
        · exact absurd rfl hef
      · rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hu1m.symm (hW_nm q2 (hF2_sub hq2F2)).symm (hW_nu1 p2 (hF2_sub hp2F2)) hq2_np2.symm
        · exact pair_disj_of_ne hu2m.symm (hW_nm r2 (hF2_sub hr2F2)).symm (hW_nu2 p2 (hF2_sub hp2F2)) hr2_np2.symm
        · exact (pair_disj_of_ne hu1m.symm (hW_nm q2 (hF2_sub hq2F2)).symm (hW_nu1 p2 (hF2_sub hp2F2)) hq2_np2.symm).symm
        · exact absurd rfl hef
        · exact pair_disj_of_ne hu12 (hW_nu1 r2 (hF2_sub hr2F2)).symm (hW_nu2 q2 (hF2_sub hq2F2)) hr2_nq2.symm
        · exact (pair_disj_of_ne hu2m.symm (hW_nm r2 (hF2_sub hr2F2)).symm (hW_nu2 p2 (hF2_sub hp2F2)) hr2_np2.symm).symm
        · exact (pair_disj_of_ne hu12 (hW_nu1 r2 (hF2_sub hr2F2)).symm (hW_nu2 q2 (hF2_sub hq2F2)) hr2_nq2.symm).symm
        · exact absurd rfl hef
      · rcases he with rfl; rcases hf with rfl; exact absurd rfl hef
      · rcases he with rfl; rcases hf with rfl; exact absurd rfl hef
      · rcases he with rfl; rcases hf with rfl; exact absurd rfl hef
    · intro A e he
      rcases hcA : c7 A with ⟨vi, hvi⟩; rw [hcA] at he
      have hdisj0 : ∀ u w, u ∉ W1 → w ∈ F0 → c7 A = 0 → Disjoint A.1 {u, w} := fun u w hu hw h0 => by
        have hAC0 := (hval A).1 h0
        rw [disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact fun hvA => hu (hH_sub A.1 (hC_sub 0 hAC0) hvA)
        · rw [hF0_def] at hw; exact fun hvA => (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨A.1, hAC0, hvA⟩)
      have hdisj1 : ∀ u w, u ∉ W1 → w ∈ F1 → c7 A = 1 → Disjoint A.1 {u, w} := fun u w hu hw h1 => by
        obtain ⟨hAC1, hne⟩ := (hval A).2.1 h1
        rw [disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact fun hvA => hu (hH_sub A.1 (hC_sub 1 hAC1) hvA)
        · exact disjoint_right.mp (hF1_avoid A.1 hAC1 hne) hw
      have hdisj2 : ∀ u w, u ∉ W1 → w ∈ F2 → c7 A = 2 → Disjoint A.1 {u, w} := fun u w hu hw h2 => by
        have hAa3 := (hval A).2.2.1 h2
        rw [hAa3, disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact fun hvA => hu (hF1_sub (hF1_def.symm ▸ hvA))
        · rw [hF2_def] at hw; exact (mem_sdiff.mp hw).2
      interval_cases vi <;> dsimp only [N] at he <;> simp only [mem_insert, mem_singleton, notMem_empty] at he
      · rcases he with rfl | rfl | rfl
        · exact hdisj0 m p0 hm_nW hp0F0 hcA
        · exact hdisj0 u1 q0 hu1_nW hq0F0 hcA
        · exact hdisj0 u2 r0 hu2_nW hr0F0 hcA
      · rcases he with rfl | rfl
        · exact hdisj1 u1 q1 hu1_nW hq1F1 hcA
        · exact hdisj1 u2 r1 hu2_nW hr1F1 hcA
      · rcases he with rfl | rfl | rfl
        · exact hdisj2 m p2 hm_nW hp2F2 hcA
        · exact hdisj2 u1 q2 hu1_nW hq2F2 hcA
        · exact hdisj2 u2 r2 hu2_nW hr2F2 hcA
      · rcases he with rfl
        have hsub : A.1 ⊆ W1 := ((hval A).2.2.2.1 hcA).resolve_right (fun h => absurd h.1 (by decide))
        rw [disjoint_right]; intro v hv hvA; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl; exact hu1_nW (hsub hvA); exact hu2_nW (hsub hvA)
      · rcases he with rfl
        have ht1A := ((hval A).2.2.2.2.2.1 hcA).2
        rw [ht1A, ht1_eq, disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢
        rcases hv with hv | hv <;> rw [hv]
        · rintro (h | h | h); exact hu12.symm h; exact hu2m h; exact hW_nu2 w1 hw1_W1 h.symm
        · rintro (h | h | h); exact hW_nu1 r5 hr5W h; exact hW_nm r5 hr5W h; exact hr5_nw1 h
      · rcases he with rfl
        have ht2A : A.1 = t2 := ((hval A).2.2.2.2.2.2 hcA).resolve_left (fun h => absurd h.1 (by decide))
        rw [ht2A, ht2_eq, disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢
        rcases hv with hv | hv <;> rw [hv]
        · rintro (h | h | h); exact hu12 h; exact hu1m h; exact hW_nu1 w2 hw2_W1 h.symm
        · rintro (h | h | h); exact hW_nu2 q6 hq6W h; exact hW_nm q6 hq6W h; exact hq6_nw2 h
  have hd1 : 5 ≤ degN N u1 := by
    have h := degN_ge_of_distinct_colors hN.disj (u := u1) (S := {0, 1, 2, 3, 6}) (fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact ⟨q0, by simp [N]⟩
      · exact ⟨q1, by simp [N]⟩
      · exact ⟨q2, by simp [N]⟩
      · exact ⟨u2, by simp [N]⟩
      · exact ⟨q6, by simp [N]⟩)
    have hc5 : ({0, 1, 2, 3, 6} : Finset Col7).card = 5 := by decide
    omega
  have hd2 : 5 ≤ degN N u2 := by
    have h := degN_ge_of_distinct_colors hN.disj (u := u2) (S := {0, 1, 2, 3, 5}) (fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact ⟨r0, by simp [N]⟩
      · exact ⟨r1, by simp [N]⟩
      · exact ⟨r2, by simp [N]⟩
      · exact ⟨u1, by simp [N, pair_comm]⟩
      · exact ⟨r5, by simp [N]⟩)
    have hc5 : ({0, 1, 2, 3, 5} : Finset Col7).card = 5 := by decide
    omega
  have hdm2 : 2 ≤ degN N m := by
    have h := degN_ge_of_distinct_colors hN.disj (u := m) (S := {0, 2}) (fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl; exact ⟨p0, by simp [N]⟩; exact ⟨p2, by simp [N]⟩)
    have hc2 : ({0, 2} : Finset Col7).card = 2 := by decide
    omega
  exact recovery_of_W1_U3 hT hc7_prop hN hW1_deg3 hU_cov hdu1 hdu2 hd1 hd2 ⟨fun h => by omega, fun _ => hdm2⟩

private lemma solve_case_A2 {T H : Spc} {W1 : Blk} (hT : Packing T) (hW1_9 : W1.card = 9)
    (hH_sub : ∀ a ∈ H, a ⊆ W1) (hW1_deg3 : ∀ v ∈ W1, 3 ≤ d T v)
    {cH : ↑H → Fin 4} (hcH_prop : ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → cH A ≠ cH B)
    (C : Fin 4 → Spc) (hC_def : ∀ k, C k = (univ.filter fun A : ↑H => cH A = k).image Subtype.val)
    (hC_sub : ∀ k, C k ⊆ H)
    {a3 : Blk} {F0 F1 F2 : Blk}
    (hF0_def : F0 = W1 \ (C 0).biUnion id) (hF1_def : F1 = a3) (hF2_def : F2 = W1 \ a3)
    (hF0_sub : F0 ⊆ W1) (hF0_card : F0.card = 6) (hF1_sub : F1 ⊆ W1) (hF1_card : F1.card = 3)
    (hF2_sub : F2 ⊆ W1) (hF2_card : F2.card = 6) (hF1_disj_F2 : Disjoint F1 F2)
    (hF1_avoid : ∀ a ∈ C 1, a ≠ a3 → Disjoint a F1)
    {tU tW : Blk} (hTH : T \ H = {tU, tW})
    {x y m w1 w2 : Pt}
    (hyx : y ≠ x) (hmx : m ≠ x) (hmy : m ≠ y)
    (hx_nW : x ∉ W1) (hy_nW : y ∉ W1) (hm_nW : m ∉ W1)
    (hw1_W1 : w1 ∈ W1) (hw2_W1 : w2 ∈ W1)
    (hU_cov : ∀ v : Pt, v ∉ W1 → v = x ∨ v = y ∨ v = m)
    (hx : d T x = 1) (hy : d T y = 1) (hdm : d T m = 2)
    (htU_eq : tU = {x, y, m}) (htW_eq : tW = {m, w1, w2}) :
    SaturatedRecovery T := by
  let c7 := mkCol7 (T := T) cH a3 tU 3 6
  have htU_disj_W1 : Disjoint tU W1 := by
    rw [htU_eq, disjoint_left]; intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl; exact hx_nW; exact hy_nW; exact hm_nW
  have hc7_prop : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B := by
    intro A B hAB hmeet hceq
    have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    by_cases hA : A.1 ∈ H <;> by_cases hB : B.1 ∈ H
    · exact mkCol7_H_prop hcH_prop hA hB hAB hmeet hceq
    · by_cases hBtU : B.1 = tU
      · obtain ⟨v, hv⟩ := hmeet
        exact disjoint_left.mp htU_disj_W1 (hBtU ▸ (mem_inter.mp hv).2) (hH_sub A.1 hA (mem_inter.mp hv).1)
      · have hlt : (c7 A).val < 5 := mkCol7_H_lt5 (cH := cH) (a3 := a3) (tA := tU) (cA := 3) (cB := 6) hA
        have h6 : c7 B = 6 := by dsimp only [c7, mkCol7]; simp only [hB, hBtU, ↓reduceDIte, ↓reduceIte]
        rw [h6] at hceq; have hval6 : (c7 A).val = 6 := congrArg Fin.val hceq; omega
    · by_cases hAtU : A.1 = tU
      · obtain ⟨v, hv⟩ := hmeet
        exact disjoint_left.mp htU_disj_W1 (hAtU ▸ (mem_inter.mp hv).1) (hH_sub B.1 hB (mem_inter.mp hv).2)
      · have hlt : (c7 B).val < 5 := mkCol7_H_lt5 (cH := cH) (a3 := a3) (tA := tU) (cA := 3) (cB := 6) hB
        have h6 : c7 A = 6 := by dsimp only [c7, mkCol7]; simp only [hA, hAtU, ↓reduceDIte, ↓reduceIte]
        rw [h6] at hceq; have hval6 : (c7 B).val = 6 := (congrArg Fin.val hceq).symm; omega
    · dsimp only [c7, mkCol7] at hceq; simp only [hA, hB, ↓reduceDIte] at hceq
      have hAsd : A.1 ∈ T \ H := mem_sdiff.mpr ⟨A.2, hA⟩
      have hBsd : B.1 ∈ T \ H := mem_sdiff.mpr ⟨B.2, hB⟩
      rw [hTH] at hAsd hBsd; simp only [mem_insert, mem_singleton] at hAsd hBsd
      split_ifs at hceq with h1 h2 h2'
      · exact hne (h1.trans h2.symm)
      · exact absurd hceq (by decide)
      · exact absurd hceq (by decide)
      · exact hne ((hAsd.resolve_left h1).trans (hBsd.resolve_left h2').symm)
  have hval := mkCol7_val (T := T) hH_sub (cH := cH) (a3 := a3) (tA := tU) (tB := tW) (cA := 3) (cB := 6) hTH (Or.inr rfl) rfl C hC_def
  obtain ⟨q1, hq1F1⟩ := card_pos.mp (by rw [hF1_card]; omega)
  obtain ⟨r1, hr1F1, hr1_ne⟩ := pick_from_sdiff (S := F1) (F := {q1}) (by rw [hF1_card, card_singleton]; omega)
  have hr1_nq1 : r1 ≠ q1 := by simpa using hr1_ne
  obtain ⟨p2, hp2F2, hp2_ne⟩ := pick_from_sdiff (S := F2) (F := {w1, w2}) (by rw [hF2_card]; have := card_insert_le w1 {w2}; rw [card_singleton] at this; omega)
  have hp2_nw1 : p2 ≠ w1 := fun h => hp2_ne (by simp [h])
  have hp2_nw2 : p2 ≠ w2 := fun h => hp2_ne (by simp [h])
  obtain ⟨q2, hq2F2, hq2_ne⟩ := pick_from_sdiff (S := F2) (F := {p2}) (by rw [hF2_card, card_singleton]; omega)
  have hq2_np2 : q2 ≠ p2 := by simpa using hq2_ne
  obtain ⟨r2, hr2F2, hr2_ne⟩ := pick_from_sdiff (S := F2) (F := {p2, q2}) (by rw [hF2_card]; have := card_insert_le p2 {q2}; rw [card_singleton] at this; omega)
  have hr2_np2 : r2 ≠ p2 := fun h => hr2_ne (by simp [h])
  have hr2_nq2 : r2 ≠ q2 := fun h => hr2_ne (by simp [h])
  obtain ⟨p0, hp0F0, hp0_ne⟩ := pick_from_sdiff (S := F0) (F := {w1, w2, p2}) (by rw [hF0_card]; have := card_insert_le w1 {w2, p2}; have := card_insert_le w2 {p2}; rw [card_singleton] at this; omega)
  have hp0_nw1 : p0 ≠ w1 := fun h => hp0_ne (by simp [h])
  have hp0_nw2 : p0 ≠ w2 := fun h => hp0_ne (by simp [h])
  have hp0_np2 : p0 ≠ p2 := fun h => hp0_ne (by simp [h])
  obtain ⟨q0, hq0F0, hq0_ne⟩ := pick_from_sdiff (S := F0) (F := {q1, q2, p0}) (by rw [hF0_card]; have := card_insert_le q1 {q2, p0}; have := card_insert_le q2 {p0}; rw [card_singleton] at this; omega)
  have hq0_nq1 : q0 ≠ q1 := fun h => hq0_ne (by simp [h])
  have hq0_nq2 : q0 ≠ q2 := fun h => hq0_ne (by simp [h])
  have hq0_np0 : q0 ≠ p0 := fun h => hq0_ne (by simp [h])
  obtain ⟨r0, hr0F0, hr0_ne⟩ := pick_from_sdiff (S := F0) (F := {r1, r2, p0, q0}) (by rw [hF0_card]; have := card_insert_le r1 {r2, p0, q0}; have := card_insert_le r2 {p0, q0}; have := card_insert_le p0 {q0}; rw [card_singleton] at this; omega)
  have hr0_nr1 : r0 ≠ r1 := fun h => hr0_ne (by simp [h])
  have hr0_nr2 : r0 ≠ r2 := fun h => hr0_ne (by simp [h])
  have hr0_np0 : r0 ≠ p0 := fun h => hr0_ne (by simp [h])
  have hr0_nq0 : r0 ≠ q0 := fun h => hr0_ne (by simp [h])
  obtain ⟨q5, hq5W, hq5_ne⟩ := pick_from_sdiff (S := W1) (F := {q1, q2, q0}) (by rw [hW1_9]; have := card_insert_le q1 {q2, q0}; have := card_insert_le q2 {q0}; rw [card_singleton] at this; omega)
  have hq5_nq1 : q5 ≠ q1 := fun h => hq5_ne (by simp [h])
  have hq5_nq2 : q5 ≠ q2 := fun h => hq5_ne (by simp [h])
  have hq5_nq0 : q5 ≠ q0 := fun h => hq5_ne (by simp [h])
  obtain ⟨r5, hr5W, hr5_ne⟩ := pick_from_sdiff (S := W1) (F := {r1, r2, r0, q5}) (by rw [hW1_9]; have := card_insert_le r1 {r2, r0, q5}; have := card_insert_le r2 {r0, q5}; have := card_insert_le r0 {q5}; rw [card_singleton] at this; omega)
  have hr5_nr1 : r5 ≠ r1 := fun h => hr5_ne (by simp [h])
  have hr5_nr2 : r5 ≠ r2 := fun h => hr5_ne (by simp [h])
  have hr5_nr0 : r5 ≠ r0 := fun h => hr5_ne (by simp [h])
  have hr5_nq5 : r5 ≠ q5 := fun h => hr5_ne (by simp [h])
  obtain ⟨q6, hq6W, hq6_ne⟩ := pick_from_sdiff (S := W1) (F := {w1, w2, q1, q2, q0, q5}) (by rw [hW1_9]; have := card_finset_le_6 (a := w1) (b := w2) (c := q1) (d := q2) (e := q0) (f := q5); omega)
  have hq6_nw1 : q6 ≠ w1 := fun h => hq6_ne (by simp [h])
  have hq6_nw2 : q6 ≠ w2 := fun h => hq6_ne (by simp [h])
  have hq6_nq1 : q6 ≠ q1 := fun h => hq6_ne (by simp [h])
  have hq6_nq2 : q6 ≠ q2 := fun h => hq6_ne (by simp [h])
  have hq6_nq0 : q6 ≠ q0 := fun h => hq6_ne (by simp [h])
  have hq6_nq5 : q6 ≠ q5 := fun h => hq6_ne (by simp [h])
  obtain ⟨r6, hr6W, hr6_ne⟩ := pick_from_sdiff (S := W1) (F := {w1, w2, r1, r2, r0, r5, q6}) (by rw [hW1_9]; have := card_finset_le_7 (a := w1) (b := w2) (c := r1) (d := r2) (e := r0) (f := r5) (g := q6); omega)
  have hr6_nw1 : r6 ≠ w1 := fun h => hr6_ne (by simp [h])
  have hr6_nw2 : r6 ≠ w2 := fun h => hr6_ne (by simp [h])
  have hr6_nr1 : r6 ≠ r1 := fun h => hr6_ne (by simp [h])
  have hr6_nr2 : r6 ≠ r2 := fun h => hr6_ne (by simp [h])
  have hr6_nr0 : r6 ≠ r0 := fun h => hr6_ne (by simp [h])
  have hr6_nr5 : r6 ≠ r5 := fun h => hr6_ne (by simp [h])
  have hr6_nq6 : r6 ≠ q6 := fun h => hr6_ne (by simp [h])
  have hq1_nq2 : q1 ≠ q2 := fun h => disjoint_left.mp hF1_disj_F2 hq1F1 (h ▸ hq2F2)
  have hr1_nr2 : r1 ≠ r2 := fun h => disjoint_left.mp hF1_disj_F2 hr1F1 (h ▸ hr2F2)
  have hW_nx : ∀ w ∈ W1, w ≠ x := fun w hw h => hx_nW (h ▸ hw)
  have hW_ny : ∀ w ∈ W1, w ≠ y := fun w hw h => hy_nW (h ▸ hw)
  have hW_nm : ∀ w ∈ W1, w ≠ m := fun w hw h => hm_nW (h ▸ hw)
  have hx_ntW : x ∉ tW := by rw [htW_eq]; simp [hmx.symm, (hW_nx w1 hw1_W1).symm, (hW_nx w2 hw2_W1).symm]
  have hy_ntW : y ∉ tW := by rw [htW_eq]; simp [hmy.symm, (hW_ny w1 hw1_W1).symm, (hW_ny w2 hw2_W1).symm]
  have hP_x : ∀ w ∈ W1, ({x, w} : Blk) ∈ PairsLocal (complete T) := fun w hw =>
    mem_pairs_of_disj hT hH_sub hTH (hW_nx w hw).symm hx_nW
      (fun ⟨_, hwt⟩ => by rw [htU_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_nx w hw h; exact hW_ny w hw h; exact hW_nm w hw h)
      (fun ⟨h1, _⟩ => hx_ntW h1)
  have hP_y : ∀ w ∈ W1, ({y, w} : Blk) ∈ PairsLocal (complete T) := fun w hw =>
    mem_pairs_of_disj hT hH_sub hTH (hW_ny w hw).symm hy_nW
      (fun ⟨_, hwt⟩ => by rw [htU_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_nx w hw h; exact hW_ny w hw h; exact hW_nm w hw h)
      (fun ⟨h1, _⟩ => hy_ntW h1)
  have hP_m : ∀ w ∈ W1, w ≠ w1 → w ≠ w2 → ({m, w} : Blk) ∈ PairsLocal (complete T) := fun w hw h1 h2 =>
    mem_pairs_of_disj hT hH_sub hTH (hW_nm w hw).symm hm_nW
      (fun ⟨_, hwt⟩ => by rw [htU_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_nx w hw h; exact hW_ny w hw h; exact hW_nm w hw h)
      (fun ⟨_, hwt⟩ => by rw [htW_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_nm w hw h; exact h1 h; exact h2 h)
  let N : Col7 → Spc := fun i => match i with
    | ⟨0, _⟩ => {{m, p0}, {x, q0}, {y, r0}}
    | ⟨1, _⟩ => {{x, q1}, {y, r1}}
    | ⟨2, _⟩ => {{m, p2}, {x, q2}, {y, r2}}
    | ⟨3, _⟩ => ∅
    | ⟨4, _⟩ => ∅
    | ⟨5, _⟩ => {{x, q5}, {y, r5}}
    | ⟨6, _⟩ => {{x, q6}, {y, r6}}
  let tag : Blk → Col7 := fun e =>
    if x ∈ e then (if q0 ∈ e then 0 else if q1 ∈ e then 1 else if q2 ∈ e then 2 else if q5 ∈ e then 5 else 6)
    else if y ∈ e then (if r0 ∈ e then 0 else if r1 ∈ e then 1 else if r2 ∈ e then 2 else if r5 ∈ e then 5 else 6)
    else if p0 ∈ e then 0 else 2
  have htag : ∀ i, ∀ e ∈ N i, tag e = i := by
    intro i e he
    fin_cases i <;> dsimp only [N] at he <;> simp only [mem_insert, mem_singleton, notMem_empty] at he
    · rcases he with rfl | rfl | rfl <;> dsimp only [tag]
      · simp [hmx.symm, hmy.symm, (hW_nx p0 (hF0_sub hp0F0)).symm, (hW_ny p0 (hF0_sub hp0F0)).symm]
      · simp
      · simp [hyx.symm, (hW_nx r0 (hF0_sub hr0F0)).symm]
    · rcases he with rfl | rfl <;> dsimp only [tag]
      · simp [hq0_nq1, hW_nx q0 (hF0_sub hq0F0)]
      · simp [hyx.symm, (hW_nx r1 (hF1_sub hr1F1)).symm, hr0_nr1, hW_ny r0 (hF0_sub hr0F0)]
    · rcases he with rfl | rfl | rfl <;> dsimp only [tag]
      · simp [hmx.symm, hmy.symm, (hW_nx p2 (hF2_sub hp2F2)).symm, (hW_ny p2 (hF2_sub hp2F2)).symm, hp0_np2, hW_nm p0 (hF0_sub hp0F0)]
      · simp [hq0_nq2, hq1_nq2, hW_nx q0 (hF0_sub hq0F0), hW_nx q1 (hF1_sub hq1F1)]
      · simp [hyx.symm, (hW_nx r2 (hF2_sub hr2F2)).symm, hr0_nr2, hr1_nr2, hW_ny r0 (hF0_sub hr0F0), hW_ny r1 (hF1_sub hr1F1)]
    · rcases he with rfl | rfl <;> dsimp only [tag]
      · simp [hq5_nq0.symm, hq5_nq1.symm, hq5_nq2.symm, hW_nx q0 (hF0_sub hq0F0), hW_nx q1 (hF1_sub hq1F1), hW_nx q2 (hF2_sub hq2F2)]
      · simp [hyx.symm, (hW_nx r5 hr5W).symm, hr5_nr0.symm, hr5_nr1.symm, hr5_nr2.symm, hW_ny r0 (hF0_sub hr0F0), hW_ny r1 (hF1_sub hr1F1), hW_ny r2 (hF2_sub hr2F2)]
    · rcases he with rfl | rfl <;> dsimp only [tag]
      · simp [hq6_nq0.symm, hq6_nq1.symm, hq6_nq2.symm, hq6_nq5.symm, hW_nx q0 (hF0_sub hq0F0), hW_nx q1 (hF1_sub hq1F1), hW_nx q2 (hF2_sub hq2F2), hW_nx q5 hq5W]
      · simp [hyx.symm, (hW_nx r6 hr6W).symm, hr6_nr0.symm, hr6_nr1.symm, hr6_nr2.symm, hr6_nr5.symm, hW_ny r0 (hF0_sub hr0F0), hW_ny r1 (hF1_sub hr1F1), hW_ny r2 (hF2_sub hr2F2), hW_ny r5 hr5W]
  have hN : Compat7 T c7 N := by
    refine ⟨?_, ?_, ?_, disj_of_tag tag htag⟩
    · intro i e he
      fin_cases i <;> dsimp only [N] at he <;> simp only [mem_insert, mem_singleton, notMem_empty] at he
      · rcases he with rfl | rfl | rfl
        · exact hP_m p0 (hF0_sub hp0F0) hp0_nw1 hp0_nw2
        · exact hP_x q0 (hF0_sub hq0F0)
        · exact hP_y r0 (hF0_sub hr0F0)
      · rcases he with rfl | rfl; exact hP_x q1 (hF1_sub hq1F1); exact hP_y r1 (hF1_sub hr1F1)
      · rcases he with rfl | rfl | rfl
        · exact hP_m p2 (hF2_sub hp2F2) hp2_nw1 hp2_nw2
        · exact hP_x q2 (hF2_sub hq2F2)
        · exact hP_y r2 (hF2_sub hr2F2)
      · rcases he with rfl | rfl; exact hP_x q5 hq5W; exact hP_y r5 hr5W
      · rcases he with rfl | rfl; exact hP_x q6 hq6W; exact hP_y r6 hr6W
    · intro i e he f hf hef
      fin_cases i <;> dsimp only [N] at he hf <;> simp only [mem_insert, mem_singleton, notMem_empty] at he hf
      · rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hmx (hW_nm q0 (hF0_sub hq0F0)).symm (hW_nx p0 (hF0_sub hp0F0)) hq0_np0.symm
        · exact pair_disj_of_ne hmy (hW_nm r0 (hF0_sub hr0F0)).symm (hW_ny p0 (hF0_sub hp0F0)) hr0_np0.symm
        · exact (pair_disj_of_ne hmx (hW_nm q0 (hF0_sub hq0F0)).symm (hW_nx p0 (hF0_sub hp0F0)) hq0_np0.symm).symm
        · exact absurd rfl hef
        · exact pair_disj_of_ne hyx.symm (hW_nx r0 (hF0_sub hr0F0)).symm (hW_ny q0 (hF0_sub hq0F0)) hr0_nq0.symm
        · exact (pair_disj_of_ne hmy (hW_nm r0 (hF0_sub hr0F0)).symm (hW_ny p0 (hF0_sub hp0F0)) hr0_np0.symm).symm
        · exact (pair_disj_of_ne hyx.symm (hW_nx r0 (hF0_sub hr0F0)).symm (hW_ny q0 (hF0_sub hq0F0)) hr0_nq0.symm).symm
        · exact absurd rfl hef
      · rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hyx.symm (hW_nx r1 (hF1_sub hr1F1)).symm (hW_ny q1 (hF1_sub hq1F1)) hr1_nq1.symm
        · exact (pair_disj_of_ne hyx.symm (hW_nx r1 (hF1_sub hr1F1)).symm (hW_ny q1 (hF1_sub hq1F1)) hr1_nq1.symm).symm
        · exact absurd rfl hef
      · rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hmx (hW_nm q2 (hF2_sub hq2F2)).symm (hW_nx p2 (hF2_sub hp2F2)) hq2_np2.symm
        · exact pair_disj_of_ne hmy (hW_nm r2 (hF2_sub hr2F2)).symm (hW_ny p2 (hF2_sub hp2F2)) hr2_np2.symm
        · exact (pair_disj_of_ne hmx (hW_nm q2 (hF2_sub hq2F2)).symm (hW_nx p2 (hF2_sub hp2F2)) hq2_np2.symm).symm
        · exact absurd rfl hef
        · exact pair_disj_of_ne hyx.symm (hW_nx r2 (hF2_sub hr2F2)).symm (hW_ny q2 (hF2_sub hq2F2)) hr2_nq2.symm
        · exact (pair_disj_of_ne hmy (hW_nm r2 (hF2_sub hr2F2)).symm (hW_ny p2 (hF2_sub hp2F2)) hr2_np2.symm).symm
        · exact (pair_disj_of_ne hyx.symm (hW_nx r2 (hF2_sub hr2F2)).symm (hW_ny q2 (hF2_sub hq2F2)) hr2_nq2.symm).symm
        · exact absurd rfl hef
      · rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hyx.symm (hW_nx r5 hr5W).symm (hW_ny q5 hq5W) hr5_nq5.symm
        · exact (pair_disj_of_ne hyx.symm (hW_nx r5 hr5W).symm (hW_ny q5 hq5W) hr5_nq5.symm).symm
        · exact absurd rfl hef
      · rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hyx.symm (hW_nx r6 hr6W).symm (hW_ny q6 hq6W) hr6_nq6.symm
        · exact (pair_disj_of_ne hyx.symm (hW_nx r6 hr6W).symm (hW_ny q6 hq6W) hr6_nq6.symm).symm
        · exact absurd rfl hef
    · intro A e he
      rcases hcA : c7 A with ⟨vi, hvi⟩; rw [hcA] at he
      have hdisj0 : ∀ u w, u ∉ W1 → w ∈ F0 → c7 A = 0 → Disjoint A.1 {u, w} := fun u w hu hw h0 => by
        have hAC0 := (hval A).1 h0
        rw [disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact fun hvA => hu (hH_sub A.1 (hC_sub 0 hAC0) hvA)
        · rw [hF0_def] at hw; exact fun hvA => (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨A.1, hAC0, hvA⟩)
      have hdisj1 : ∀ u w, u ∉ W1 → w ∈ F1 → c7 A = 1 → Disjoint A.1 {u, w} := fun u w hu hw h1 => by
        obtain ⟨hAC1, hne⟩ := (hval A).2.1 h1
        rw [disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact fun hvA => hu (hH_sub A.1 (hC_sub 1 hAC1) hvA)
        · exact disjoint_right.mp (hF1_avoid A.1 hAC1 hne) hw
      have hdisj2 : ∀ u w, u ∉ W1 → w ∈ F2 → c7 A = 2 → Disjoint A.1 {u, w} := fun u w hu hw h2 => by
        have hAa3 := (hval A).2.2.1 h2
        rw [hAa3, disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact fun hvA => hu (hF1_sub (hF1_def.symm ▸ hvA))
        · rw [hF2_def] at hw; exact (mem_sdiff.mp hw).2
      interval_cases vi <;> dsimp only [N] at he <;> simp only [mem_insert, mem_singleton, notMem_empty] at he
      · rcases he with rfl | rfl | rfl
        · exact hdisj0 m p0 hm_nW hp0F0 hcA
        · exact hdisj0 x q0 hx_nW hq0F0 hcA
        · exact hdisj0 y r0 hy_nW hr0F0 hcA
      · rcases he with rfl | rfl
        · exact hdisj1 x q1 hx_nW hq1F1 hcA
        · exact hdisj1 y r1 hy_nW hr1F1 hcA
      · rcases he with rfl | rfl | rfl
        · exact hdisj2 m p2 hm_nW hp2F2 hcA
        · exact hdisj2 x q2 hx_nW hq2F2 hcA
        · exact hdisj2 y r2 hy_nW hr2F2 hcA
      · exact absurd ((hval A).2.2.2.2.2.1 hcA).1 (by decide)
      · have htWA : A.1 = tW := ((hval A).2.2.2.2.2.2 hcA).resolve_left (fun h => absurd h.1 (by decide))
        rw [htWA, htW_eq]
        rcases he with rfl | rfl
        · rw [disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢
          rcases hv with hv | hv <;> rw [hv]
          · rintro (h | h | h); exact hmx.symm h; exact hW_nx w1 hw1_W1 h.symm; exact hW_nx w2 hw2_W1 h.symm
          · rintro (h | h | h); exact hW_nm q6 hq6W h; exact hq6_nw1 h; exact hq6_nw2 h
        · rw [disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢
          rcases hv with hv | hv <;> rw [hv]
          · rintro (h | h | h); exact hmy.symm h; exact hW_ny w1 hw1_W1 h.symm; exact hW_ny w2 hw2_W1 h.symm
          · rintro (h | h | h); exact hW_nm r6 hr6W h; exact hr6_nw1 h; exact hr6_nw2 h
  have hd1 : 5 ≤ degN N x := by
    have h := degN_ge_of_distinct_colors hN.disj (u := x) (S := {0, 1, 2, 5, 6}) (fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact ⟨q0, by simp [N]⟩
      · exact ⟨q1, by simp [N]⟩
      · exact ⟨q2, by simp [N]⟩
      · exact ⟨q5, by simp [N]⟩
      · exact ⟨q6, by simp [N]⟩)
    have hc5 : ({0, 1, 2, 5, 6} : Finset Col7).card = 5 := by decide
    omega
  have hd2 : 5 ≤ degN N y := by
    have h := degN_ge_of_distinct_colors hN.disj (u := y) (S := {0, 1, 2, 5, 6}) (fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact ⟨r0, by simp [N]⟩
      · exact ⟨r1, by simp [N]⟩
      · exact ⟨r2, by simp [N]⟩
      · exact ⟨r5, by simp [N]⟩
      · exact ⟨r6, by simp [N]⟩)
    have hc5 : ({0, 1, 2, 5, 6} : Finset Col7).card = 5 := by decide
    omega
  have hdm2 : 2 ≤ degN N m := by
    have h := degN_ge_of_distinct_colors hN.disj (u := m) (S := {0, 2}) (fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl; exact ⟨p0, by simp [N]⟩; exact ⟨p2, by simp [N]⟩)
    have hc2 : ({0, 2} : Finset Col7).card = 2 := by decide
    omega
  exact recovery_of_W1_U3 hT hc7_prop hN hW1_deg3 hU_cov hx hy hd1 hd2 ⟨fun h => by omega, fun _ => hdm2⟩

private lemma solve_case_B {T H : Spc} {W1 : Blk} (hT : Packing T) (hW1_9 : W1.card = 9)
    (hH_sub : ∀ a ∈ H, a ⊆ W1) (hW1_deg3 : ∀ v ∈ W1, 3 ≤ d T v)
    {cH : ↑H → Fin 4} (hcH_prop : ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → cH A ≠ cH B)
    (C : Fin 4 → Spc) (hC_def : ∀ k, C k = (univ.filter fun A : ↑H => cH A = k).image Subtype.val)
    (hC_sub : ∀ k, C k ⊆ H)
    {a3 : Blk} {F0 F1 F2 : Blk}
    (hF0_def : F0 = W1 \ (C 0).biUnion id) (hF1_def : F1 = a3) (hF2_def : F2 = W1 \ a3)
    (hF0_sub : F0 ⊆ W1) (hF0_card : F0.card = 6) (hF1_sub : F1 ⊆ W1) (hF1_card : F1.card = 3)
    (hF2_sub : F2 ⊆ W1) (hF2_card : F2.card = 6) (hF1_disj_F2 : Disjoint F1 F2)
    (hF1_avoid : ∀ a ∈ C 1, a ≠ a3 → Disjoint a F1)
    {tA tC : Blk} (hTH : T \ H = {tA, tC})
    {a b c m w1 : Pt}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha_nW : a ∉ W1) (hb_nW : b ∉ W1) (hc_nW : c ∉ W1)
    (hm_W1 : m ∈ W1) (hw1_W1 : w1 ∈ W1)
    (hU_cov : ∀ v : Pt, v ∉ W1 → v = a ∨ v = b ∨ v = c)
    (hda : d T a = 1) (hdb : d T b = 1) (hdc : d T c = 1)
    (htA_eq : tA = {a, b, m}) (htC_eq : tC = {c, m, w1}) :
    SaturatedRecovery T := by
  let c7 := mkCol7 (T := T) cH a3 tA 5 6
  have hc7_prop : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B := by
    intro A B hAB hmeet hceq
    have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    by_cases hA : A.1 ∈ H <;> by_cases hB : B.1 ∈ H
    · exact mkCol7_H_prop hcH_prop hA hB hAB hmeet hceq
    · have hlt : (c7 A).val < 5 := mkCol7_H_lt5 (cH := cH) (a3 := a3) (tA := tA) (cA := 5) (cB := 6) hA
      have hge : 5 ≤ (c7 B).val := by dsimp only [c7, mkCol7]; simp only [hB, ↓reduceDIte]; split_ifs <;> decide
      have := congrArg Fin.val hceq; omega
    · have hlt : (c7 B).val < 5 := mkCol7_H_lt5 (cH := cH) (a3 := a3) (tA := tA) (cA := 5) (cB := 6) hB
      have hge : 5 ≤ (c7 A).val := by dsimp only [c7, mkCol7]; simp only [hA, ↓reduceDIte]; split_ifs <;> decide
      have := congrArg Fin.val hceq; omega
    · dsimp only [c7, mkCol7] at hceq; simp only [hA, hB, ↓reduceDIte] at hceq
      have hAsd : A.1 ∈ T \ H := mem_sdiff.mpr ⟨A.2, hA⟩
      have hBsd : B.1 ∈ T \ H := mem_sdiff.mpr ⟨B.2, hB⟩
      rw [hTH] at hAsd hBsd; simp only [mem_insert, mem_singleton] at hAsd hBsd
      split_ifs at hceq with h1 h2 h2'
      · exact hne (h1.trans h2.symm)
      · exact absurd hceq (by decide)
      · exact absurd hceq (by decide)
      · exact hne ((hAsd.resolve_left h1).trans (hBsd.resolve_left h2').symm)
  have hval := mkCol7_val (T := T) hH_sub (cH := cH) (a3 := a3) (tA := tA) (tB := tC) (cA := 5) (cB := 6) hTH (Or.inl (by decide)) rfl C hC_def
  obtain ⟨q1, hq1F1, hq1_ne⟩ := pick_from_sdiff (S := F1) (F := {m}) (by rw [hF1_card, card_singleton]; omega)
  have hq1_nm : q1 ≠ m := by simpa using hq1_ne
  obtain ⟨r1, hr1F1, hr1_ne⟩ := pick_from_sdiff (S := F1) (F := {m, q1}) (by rw [hF1_card]; have := card_insert_le m {q1}; rw [card_singleton] at this; omega)
  have hr1_nm : r1 ≠ m := fun h => hr1_ne (by simp [h])
  have hr1_nq1 : r1 ≠ q1 := fun h => hr1_ne (by simp [h])
  obtain ⟨p2, hp2F2, hp2_ne⟩ := pick_from_sdiff (S := F2) (F := {m, w1}) (by rw [hF2_card]; have := card_insert_le m {w1}; rw [card_singleton] at this; omega)
  have hp2_nm : p2 ≠ m := fun h => hp2_ne (by simp [h])
  have hp2_nw1 : p2 ≠ w1 := fun h => hp2_ne (by simp [h])
  obtain ⟨q2, hq2F2, hq2_ne⟩ := pick_from_sdiff (S := F2) (F := {m, p2}) (by rw [hF2_card]; have := card_insert_le m {p2}; rw [card_singleton] at this; omega)
  have hq2_nm : q2 ≠ m := fun h => hq2_ne (by simp [h])
  have hq2_np2 : q2 ≠ p2 := fun h => hq2_ne (by simp [h])
  obtain ⟨r2, hr2F2, hr2_ne⟩ := pick_from_sdiff (S := F2) (F := {m, p2, q2}) (by rw [hF2_card]; have := card_insert_le m {p2, q2}; have := card_insert_le p2 {q2}; rw [card_singleton] at this; omega)
  have hr2_nm : r2 ≠ m := fun h => hr2_ne (by simp [h])
  have hr2_np2 : r2 ≠ p2 := fun h => hr2_ne (by simp [h])
  have hr2_nq2 : r2 ≠ q2 := fun h => hr2_ne (by simp [h])
  obtain ⟨p0, hp0F0, hp0_ne⟩ := pick_from_sdiff (S := F0) (F := {m, w1, p2}) (by rw [hF0_card]; have := card_insert_le m {w1, p2}; have := card_insert_le w1 {p2}; rw [card_singleton] at this; omega)
  have hp0_nm : p0 ≠ m := fun h => hp0_ne (by simp [h])
  have hp0_nw1 : p0 ≠ w1 := fun h => hp0_ne (by simp [h])
  have hp0_np2 : p0 ≠ p2 := fun h => hp0_ne (by simp [h])
  obtain ⟨q0, hq0F0, hq0_ne⟩ := pick_from_sdiff (S := F0) (F := {m, q1, q2, p0}) (by rw [hF0_card]; have := card_insert_le m {q1, q2, p0}; have := card_insert_le q1 {q2, p0}; have := card_insert_le q2 {p0}; rw [card_singleton] at this; omega)
  have hq0_nm : q0 ≠ m := fun h => hq0_ne (by simp [h])
  have hq0_nq1 : q0 ≠ q1 := fun h => hq0_ne (by simp [h])
  have hq0_nq2 : q0 ≠ q2 := fun h => hq0_ne (by simp [h])
  have hq0_np0 : q0 ≠ p0 := fun h => hq0_ne (by simp [h])
  obtain ⟨r0, hr0F0, hr0_ne⟩ := pick_from_sdiff (S := F0) (F := {m, r1, r2, p0, q0}) (by rw [hF0_card]; have := card_finset_le_5 (a := m) (b := r1) (c := r2) (d := p0) (e := q0); omega)
  have hr0_nm : r0 ≠ m := fun h => hr0_ne (by simp [h])
  have hr0_nr1 : r0 ≠ r1 := fun h => hr0_ne (by simp [h])
  have hr0_nr2 : r0 ≠ r2 := fun h => hr0_ne (by simp [h])
  have hr0_np0 : r0 ≠ p0 := fun h => hr0_ne (by simp [h])
  have hr0_nq0 : r0 ≠ q0 := fun h => hr0_ne (by simp [h])
  obtain ⟨q6, hq6W, hq6_ne⟩ := pick_from_sdiff (S := W1) (F := {m, w1, q1, q2, q0}) (by rw [hW1_9]; have := card_finset_le_5 (a := m) (b := w1) (c := q1) (d := q2) (e := q0); omega)
  have hq6_nm : q6 ≠ m := fun h => hq6_ne (by simp [h])
  have hq6_nw1 : q6 ≠ w1 := fun h => hq6_ne (by simp [h])
  have hq6_nq1 : q6 ≠ q1 := fun h => hq6_ne (by simp [h])
  have hq6_nq2 : q6 ≠ q2 := fun h => hq6_ne (by simp [h])
  have hq6_nq0 : q6 ≠ q0 := fun h => hq6_ne (by simp [h])
  obtain ⟨r6, hr6W, hr6_ne⟩ := pick_from_sdiff (S := W1) (F := {m, w1, r1, r2, r0, q6}) (by rw [hW1_9]; have := card_finset_le_6 (a := m) (b := w1) (c := r1) (d := r2) (e := r0) (f := q6); omega)
  have hr6_nm : r6 ≠ m := fun h => hr6_ne (by simp [h])
  have hr6_nw1 : r6 ≠ w1 := fun h => hr6_ne (by simp [h])
  have hr6_nr1 : r6 ≠ r1 := fun h => hr6_ne (by simp [h])
  have hr6_nr2 : r6 ≠ r2 := fun h => hr6_ne (by simp [h])
  have hr6_nr0 : r6 ≠ r0 := fun h => hr6_ne (by simp [h])
  have hr6_nq6 : r6 ≠ q6 := fun h => hr6_ne (by simp [h])
  have hq1_nq2 : q1 ≠ q2 := fun h => disjoint_left.mp hF1_disj_F2 hq1F1 (h ▸ hq2F2)
  have hr1_nr2 : r1 ≠ r2 := fun h => disjoint_left.mp hF1_disj_F2 hr1F1 (h ▸ hr2F2)
  have hW_na : ∀ w ∈ W1, w ≠ a := fun w hw h => ha_nW (h ▸ hw)
  have hW_nb : ∀ w ∈ W1, w ≠ b := fun w hw h => hb_nW (h ▸ hw)
  have hW_nc : ∀ w ∈ W1, w ≠ c := fun w hw h => hc_nW (h ▸ hw)
  have ha_ntC : a ∉ tC := by rw [htC_eq]; simp [hac, (hW_na m hm_W1).symm, (hW_na w1 hw1_W1).symm]
  have hb_ntC : b ∉ tC := by rw [htC_eq]; simp [hbc, (hW_nb m hm_W1).symm, (hW_nb w1 hw1_W1).symm]
  have hc_ntA : c ∉ tA := by rw [htA_eq]; simp [hac.symm, hbc.symm, (hW_nc m hm_W1).symm]
  have hP_a : ∀ w ∈ W1, w ≠ m → ({a, w} : Blk) ∈ PairsLocal (complete T) := fun w hw hwm =>
    mem_pairs_of_disj hT hH_sub hTH (hW_na w hw).symm ha_nW
      (fun ⟨_, hwt⟩ => by rw [htA_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_na w hw h; exact hW_nb w hw h; exact hwm h)
      (fun ⟨h1, _⟩ => ha_ntC h1)
  have hP_b : ∀ w ∈ W1, w ≠ m → ({b, w} : Blk) ∈ PairsLocal (complete T) := fun w hw hwm =>
    mem_pairs_of_disj hT hH_sub hTH (hW_nb w hw).symm hb_nW
      (fun ⟨_, hwt⟩ => by rw [htA_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_na w hw h; exact hW_nb w hw h; exact hwm h)
      (fun ⟨h1, _⟩ => hb_ntC h1)
  have hP_c : ∀ w ∈ W1, w ≠ m → w ≠ w1 → ({c, w} : Blk) ∈ PairsLocal (complete T) := fun w hw hwm hww1 =>
    mem_pairs_of_disj hT hH_sub hTH (hW_nc w hw).symm hc_nW
      (fun ⟨h1, _⟩ => hc_ntA h1)
      (fun ⟨_, hwt⟩ => by rw [htC_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt; rcases hwt with h | h | h; exact hW_nc w hw h; exact hwm h; exact hww1 h)
  have hP_ac : ({a, c} : Blk) ∈ PairsLocal (complete T) :=
    mem_pairs_of_disj hT hH_sub hTH hac ha_nW (fun ⟨_, h2⟩ => hc_ntA h2) (fun ⟨h1, _⟩ => ha_ntC h1)
  have hP_bc : ({b, c} : Blk) ∈ PairsLocal (complete T) :=
    mem_pairs_of_disj hT hH_sub hTH hbc hb_nW (fun ⟨_, h2⟩ => hc_ntA h2) (fun ⟨h1, _⟩ => hb_ntC h1)
  let N : Col7 → Spc := fun i => match i with
    | ⟨0, _⟩ => {{c, p0}, {a, q0}, {b, r0}}
    | ⟨1, _⟩ => {{a, q1}, {b, r1}}
    | ⟨2, _⟩ => {{c, p2}, {a, q2}, {b, r2}}
    | ⟨3, _⟩ => {{a, c}}
    | ⟨4, _⟩ => {{b, c}}
    | ⟨5, _⟩ => ∅
    | ⟨6, _⟩ => {{a, q6}, {b, r6}}
  let tag : Blk → Col7 := fun e =>
    if a ∈ e ∧ c ∈ e then 3
    else if b ∈ e ∧ c ∈ e then 4
    else if a ∈ e then (if q0 ∈ e then 0 else if q1 ∈ e then 1 else if q2 ∈ e then 2 else 6)
    else if b ∈ e then (if r0 ∈ e then 0 else if r1 ∈ e then 1 else if r2 ∈ e then 2 else 6)
    else if p0 ∈ e then 0 else 2
  have htag : ∀ i, ∀ e ∈ N i, tag e = i := by
    intro i e he
    fin_cases i <;> dsimp only [N] at he <;> simp only [mem_insert, mem_singleton, notMem_empty] at he
    · rcases he with rfl | rfl | rfl <;> dsimp only [tag]
      · simp [hac, hbc, (hW_na p0 (hF0_sub hp0F0)).symm, (hW_nb p0 (hF0_sub hp0F0)).symm]
      · simp [hac.symm, (hW_nc q0 (hF0_sub hq0F0)).symm, hab.symm, (hW_nb q0 (hF0_sub hq0F0)).symm]
      · simp [hbc.symm, (hW_nc r0 (hF0_sub hr0F0)).symm, hab, (hW_na r0 (hF0_sub hr0F0)).symm]
    · rcases he with rfl | rfl <;> dsimp only [tag]
      · simp [hac.symm, (hW_nc q1 (hF1_sub hq1F1)).symm, hab.symm, (hW_nb q1 (hF1_sub hq1F1)).symm, hq0_nq1, hW_na q0 (hF0_sub hq0F0)]
      · simp [hbc.symm, (hW_nc r1 (hF1_sub hr1F1)).symm, hab, (hW_na r1 (hF1_sub hr1F1)).symm, hr0_nr1, hW_nb r0 (hF0_sub hr0F0)]
    · rcases he with rfl | rfl | rfl <;> dsimp only [tag]
      · simp [hac, hbc, (hW_na p2 (hF2_sub hp2F2)).symm, (hW_nb p2 (hF2_sub hp2F2)).symm, hp0_np2, hW_nc p0 (hF0_sub hp0F0)]
      · simp [hac.symm, (hW_nc q2 (hF2_sub hq2F2)).symm, hab.symm, (hW_nb q2 (hF2_sub hq2F2)).symm, hq0_nq2, hq1_nq2, hW_na q0 (hF0_sub hq0F0), hW_na q1 (hF1_sub hq1F1)]
      · simp [hbc.symm, (hW_nc r2 (hF2_sub hr2F2)).symm, hab, (hW_na r2 (hF2_sub hr2F2)).symm, hr0_nr2, hr1_nr2, hW_nb r0 (hF0_sub hr0F0), hW_nb r1 (hF1_sub hr1F1)]
    · rcases he with rfl; dsimp only [tag]; simp
    · rcases he with rfl; dsimp only [tag]; simp [hab, hac]
    · rcases he with rfl | rfl <;> dsimp only [tag]
      · simp [hac.symm, (hW_nc q6 hq6W).symm, hab.symm, (hW_nb q6 hq6W).symm, hq6_nq0.symm, hq6_nq1.symm, hq6_nq2.symm, hW_na q0 (hF0_sub hq0F0), hW_na q1 (hF1_sub hq1F1), hW_na q2 (hF2_sub hq2F2)]
      · simp [hbc.symm, (hW_nc r6 hr6W).symm, hab, (hW_na r6 hr6W).symm, hr6_nr0.symm, hr6_nr1.symm, hr6_nr2.symm, hW_nb r0 (hF0_sub hr0F0), hW_nb r1 (hF1_sub hr1F1), hW_nb r2 (hF2_sub hr2F2)]
  have hN : Compat7 T c7 N := by
    refine ⟨?_, ?_, ?_, disj_of_tag tag htag⟩
    · intro i e he
      fin_cases i <;> dsimp only [N] at he <;> simp only [mem_insert, mem_singleton, notMem_empty] at he
      · rcases he with rfl | rfl | rfl
        · exact hP_c p0 (hF0_sub hp0F0) hp0_nm hp0_nw1
        · exact hP_a q0 (hF0_sub hq0F0) hq0_nm
        · exact hP_b r0 (hF0_sub hr0F0) hr0_nm
      · rcases he with rfl | rfl; exact hP_a q1 (hF1_sub hq1F1) hq1_nm; exact hP_b r1 (hF1_sub hr1F1) hr1_nm
      · rcases he with rfl | rfl | rfl
        · exact hP_c p2 (hF2_sub hp2F2) hp2_nm hp2_nw1
        · exact hP_a q2 (hF2_sub hq2F2) hq2_nm
        · exact hP_b r2 (hF2_sub hr2F2) hr2_nm
      · rcases he with rfl; exact hP_ac
      · rcases he with rfl; exact hP_bc
      · rcases he with rfl | rfl; exact hP_a q6 hq6W hq6_nm; exact hP_b r6 hr6W hr6_nm
    · intro i e he f hf hef
      fin_cases i <;> dsimp only [N] at he hf <;> simp only [mem_insert, mem_singleton, notMem_empty] at he hf
      · rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hac.symm (hW_nc q0 (hF0_sub hq0F0)).symm (hW_na p0 (hF0_sub hp0F0)) hq0_np0.symm
        · exact pair_disj_of_ne hbc.symm (hW_nc r0 (hF0_sub hr0F0)).symm (hW_nb p0 (hF0_sub hp0F0)) hr0_np0.symm
        · exact (pair_disj_of_ne hac.symm (hW_nc q0 (hF0_sub hq0F0)).symm (hW_na p0 (hF0_sub hp0F0)) hq0_np0.symm).symm
        · exact absurd rfl hef
        · exact pair_disj_of_ne hab (hW_na r0 (hF0_sub hr0F0)).symm (hW_nb q0 (hF0_sub hq0F0)) hr0_nq0.symm
        · exact (pair_disj_of_ne hbc.symm (hW_nc r0 (hF0_sub hr0F0)).symm (hW_nb p0 (hF0_sub hp0F0)) hr0_np0.symm).symm
        · exact (pair_disj_of_ne hab (hW_na r0 (hF0_sub hr0F0)).symm (hW_nb q0 (hF0_sub hq0F0)) hr0_nq0.symm).symm
        · exact absurd rfl hef
      · rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hab (hW_na r1 (hF1_sub hr1F1)).symm (hW_nb q1 (hF1_sub hq1F1)) hr1_nq1.symm
        · exact (pair_disj_of_ne hab (hW_na r1 (hF1_sub hr1F1)).symm (hW_nb q1 (hF1_sub hq1F1)) hr1_nq1.symm).symm
        · exact absurd rfl hef
      · rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hac.symm (hW_nc q2 (hF2_sub hq2F2)).symm (hW_na p2 (hF2_sub hp2F2)) hq2_np2.symm
        · exact pair_disj_of_ne hbc.symm (hW_nc r2 (hF2_sub hr2F2)).symm (hW_nb p2 (hF2_sub hp2F2)) hr2_np2.symm
        · exact (pair_disj_of_ne hac.symm (hW_nc q2 (hF2_sub hq2F2)).symm (hW_na p2 (hF2_sub hp2F2)) hq2_np2.symm).symm
        · exact absurd rfl hef
        · exact pair_disj_of_ne hab (hW_na r2 (hF2_sub hr2F2)).symm (hW_nb q2 (hF2_sub hq2F2)) hr2_nq2.symm
        · exact (pair_disj_of_ne hbc.symm (hW_nc r2 (hF2_sub hr2F2)).symm (hW_nb p2 (hF2_sub hp2F2)) hr2_np2.symm).symm
        · exact (pair_disj_of_ne hab (hW_na r2 (hF2_sub hr2F2)).symm (hW_nb q2 (hF2_sub hq2F2)) hr2_nq2.symm).symm
        · exact absurd rfl hef
      · rcases he with rfl; rcases hf with rfl; exact absurd rfl hef
      · rcases he with rfl; rcases hf with rfl; exact absurd rfl hef
      · rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact absurd rfl hef
        · exact pair_disj_of_ne hab (hW_na r6 hr6W).symm (hW_nb q6 hq6W) hr6_nq6.symm
        · exact (pair_disj_of_ne hab (hW_na r6 hr6W).symm (hW_nb q6 hq6W) hr6_nq6.symm).symm
        · exact absurd rfl hef
    · intro A e he
      rcases hcA : c7 A with ⟨vi, hvi⟩; rw [hcA] at he
      have hdisj0 : ∀ u w, u ∉ W1 → w ∈ F0 → c7 A = 0 → Disjoint A.1 {u, w} := fun u w hu hw h0 => by
        have hAC0 := (hval A).1 h0
        rw [disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact fun hvA => hu (hH_sub A.1 (hC_sub 0 hAC0) hvA)
        · rw [hF0_def] at hw; exact fun hvA => (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨A.1, hAC0, hvA⟩)
      have hdisj1 : ∀ u w, u ∉ W1 → w ∈ F1 → c7 A = 1 → Disjoint A.1 {u, w} := fun u w hu hw h1 => by
        obtain ⟨hAC1, hne⟩ := (hval A).2.1 h1
        rw [disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact fun hvA => hu (hH_sub A.1 (hC_sub 1 hAC1) hvA)
        · exact disjoint_right.mp (hF1_avoid A.1 hAC1 hne) hw
      have hdisj2 : ∀ u w, u ∉ W1 → w ∈ F2 → c7 A = 2 → Disjoint A.1 {u, w} := fun u w hu hw h2 => by
        have hAa3 := (hval A).2.2.1 h2
        rw [hAa3, disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact fun hvA => hu (hF1_sub (hF1_def.symm ▸ hvA))
        · rw [hF2_def] at hw; exact (mem_sdiff.mp hw).2
      interval_cases vi <;> dsimp only [N] at he <;> simp only [mem_insert, mem_singleton, notMem_empty] at he
      · rcases he with rfl | rfl | rfl
        · exact hdisj0 c p0 hc_nW hp0F0 hcA
        · exact hdisj0 a q0 ha_nW hq0F0 hcA
        · exact hdisj0 b r0 hb_nW hr0F0 hcA
      · rcases he with rfl | rfl
        · exact hdisj1 a q1 ha_nW hq1F1 hcA
        · exact hdisj1 b r1 hb_nW hr1F1 hcA
      · rcases he with rfl | rfl | rfl
        · exact hdisj2 c p2 hc_nW hp2F2 hcA
        · exact hdisj2 a q2 ha_nW hq2F2 hcA
        · exact hdisj2 b r2 hb_nW hr2F2 hcA
      · rcases he with rfl
        have hsub : A.1 ⊆ W1 := ((hval A).2.2.2.1 hcA).resolve_right (fun h => absurd h.1 (by decide))
        rw [disjoint_right]; intro v hv hvA; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl; exact ha_nW (hsub hvA); exact hc_nW (hsub hvA)
      · rcases he with rfl
        have hsub : A.1 ⊆ W1 := (hval A).2.2.2.2.1 hcA
        rw [disjoint_right]; intro v hv hvA; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl; exact hb_nW (hsub hvA); exact hc_nW (hsub hvA)
      · have htCA : A.1 = tC := ((hval A).2.2.2.2.2.2 hcA).resolve_left (fun h => absurd h.1 (by decide))
        rw [htCA, htC_eq]
        rcases he with rfl | rfl
        · rw [disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢
          rcases hv with hv | hv <;> rw [hv]
          · rintro (h | h | h); exact hac h; exact hW_na m hm_W1 h.symm; exact hW_na w1 hw1_W1 h.symm
          · rintro (h | h | h); exact hW_nc q6 hq6W h; exact hq6_nm h; exact hq6_nw1 h
        · rw [disjoint_right]; intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢
          rcases hv with hv | hv <;> rw [hv]
          · rintro (h | h | h); exact hbc h; exact hW_nb m hm_W1 h.symm; exact hW_nb w1 hw1_W1 h.symm
          · rintro (h | h | h); exact hW_nc r6 hr6W h; exact hr6_nm h; exact hr6_nw1 h
  have hd1 : 5 ≤ degN N a := by
    have h := degN_ge_of_distinct_colors hN.disj (u := a) (S := {0, 1, 2, 3, 6}) (fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact ⟨q0, by simp [N]⟩
      · exact ⟨q1, by simp [N]⟩
      · exact ⟨q2, by simp [N]⟩
      · exact ⟨c, by simp [N]⟩
      · exact ⟨q6, by simp [N]⟩)
    have hc5 : ({0, 1, 2, 3, 6} : Finset Col7).card = 5 := by decide
    omega
  have hd2 : 5 ≤ degN N b := by
    have h := degN_ge_of_distinct_colors hN.disj (u := b) (S := {0, 1, 2, 4, 6}) (fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact ⟨r0, by simp [N]⟩
      · exact ⟨r1, by simp [N]⟩
      · exact ⟨r2, by simp [N]⟩
      · exact ⟨c, by simp [N]⟩
      · exact ⟨r6, by simp [N]⟩)
    have hc5 : ({0, 1, 2, 4, 6} : Finset Col7).card = 5 := by decide
    omega
  have hd3 : 4 ≤ degN N c := by
    have h := degN_ge_of_distinct_colors hN.disj (u := c) (S := {0, 2, 3, 4}) (fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨p0, by simp [N]⟩
      · exact ⟨p2, by simp [N]⟩
      · exact ⟨a, by simp [N, pair_comm]⟩
      · exact ⟨b, by simp [N, pair_comm]⟩)
    have hc4 : ({0, 2, 3, 4} : Finset Col7).card = 4 := by decide
    omega
  exact recovery_of_W1_U3 hT hc7_prop hN hW1_deg3 hU_cov hda hdb hd1 hd2 ⟨fun _ => hd3, fun h => by omega⟩

private lemma solve_ten_on_nine {T : Spc} (hT : Packing T)
    {x y : Pt} (hyx : y ≠ x) (hx : d T x = 1) (hy : d T y = 1)
    (hT12 : T.card ≤ 12)
    {H : Spc} {W1 : Blk} (hHT : H ⊆ T) (hH10 : H.card = 10) (hW1_9 : W1.card = 9)
    (hH_sub : ∀ a ∈ H, a ⊆ W1) (hW1_deg3 : ∀ v ∈ W1, 3 ≤ d T v)
    {cH : ↑H → Fin 4}
    (hcH_prop : ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → cH A ≠ cH B)
    (hcH0 : (univ.filter fun A : ↑H => cH A = 0).card ≤ 1) :
    SaturatedRecovery T := by
  let U3 : Blk := univ \ W1
  have hU3_card : U3.card = 3 := by
    rw [card_sdiff_of_subset (subset_univ W1), card_univ, Fintype.card_fin, hW1_9]
  have hx_nW : x ∉ W1 := fun hxW => by have := hW1_deg3 x hxW; omega
  have hy_nW : y ∉ W1 := fun hyW => by have := hW1_deg3 y hyW; omega
  have hx_U3 : x ∈ U3 := mem_sdiff.mpr ⟨mem_univ x, hx_nW⟩
  have hy_U3 : y ∈ U3 := mem_sdiff.mpr ⟨mem_univ y, hy_nW⟩
  have hU3_rem : ((U3.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hy_U3⟩), card_erase_of_mem hx_U3, hU3_card]
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp hU3_rem
  have hz_mem : z ∈ (U3.erase x).erase y := hz_eq ▸ mem_singleton_self z
  have hzy : z ≠ y := (mem_erase.mp hz_mem).1
  have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hz_mem).2).1
  have hz_U3 : z ∈ U3 := (mem_erase.mp (mem_erase.mp hz_mem).2).2
  have hz_nW : z ∉ W1 := (mem_sdiff.mp hz_U3).2
  have hU3_eq : U3 = {x, y, z} := by
    ext v; simp only [mem_insert, mem_singleton]
    constructor
    · intro hv
      by_cases hvx : v = x; exact Or.inl hvx
      by_cases hvy : v = y; exact Or.inr (Or.inl hvy)
      have : v ∈ (U3.erase x).erase y := mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, hv⟩⟩
      rw [hz_eq] at this; exact Or.inr (Or.inr (mem_singleton.mp this))
    · rintro (rfl | rfl | rfl); exact hx_U3; exact hy_U3; exact hz_U3
  have hU3_cov : ∀ v : Pt, v ∉ W1 → v = x ∨ v = y ∨ v = z := fun v hv => by
    have : v ∈ U3 := mem_sdiff.mpr ⟨mem_univ v, hv⟩
    rw [hU3_eq] at this; simpa only [mem_insert, mem_singleton] using this
  have hT_sdiff_le2 : (T \ H).card ≤ 2 := by rw [card_sdiff_of_subset hHT, hH10]; omega
  have hT_sdiff_not_disj : ¬ (∀ a ∈ T \ H, ∀ b ∈ T \ H, a ≠ b → Disjoint a b) := by
    intro hdisj
    apply Packing.noFive hT
    let c5 : ↑T → Fin 5 := fun A =>
      if hA : A.1 ∈ H then (cH ⟨A.1, hA⟩).castSucc else 4
    refine ⟨c5, fun A B hAB hmeet => ?_⟩
    have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    dsimp only [c5]
    by_cases hA : A.1 ∈ H <;> by_cases hB : B.1 ∈ H
    · simp only [hA, hB, ↓reduceDIte]
      intro hceq
      exact hcH_prop ⟨A.1, hA⟩ ⟨B.1, hB⟩ (fun h => hne (Subtype.mk.inj h)) hmeet (Fin.castSucc_inj.mp hceq)
    · simp only [hA, hB, ↓reduceDIte]; exact Fin.castSucc_ne_last _
    · simp only [hA, hB, ↓reduceDIte]; exact (Fin.castSucc_ne_last _).symm
    · simp only [hA, hB, ↓reduceDIte]
      exact absurd (hdisj A.1 (mem_sdiff.mpr ⟨A.2, hA⟩) B.1 (mem_sdiff.mpr ⟨B.2, hB⟩) hne)
        (not_disjoint_iff_nonempty_inter.mpr hmeet)
  have hT_sdiff_card : (T \ H).card = 2 := by
    by_contra hne2
    have hle1 : (T \ H).card ≤ 1 := by omega
    exact hT_sdiff_not_disj fun a ha b hb hab => absurd (card_le_one.mp hle1 a ha b hb) hab
  obtain ⟨t1, t2, ht12, hTH⟩ := card_eq_two.mp hT_sdiff_card
  have ht1T : t1 ∈ T := (mem_sdiff.mp (hTH.symm ▸ mem_insert_self t1 {t2})).1
  have ht2T : t2 ∈ T := (mem_sdiff.mp (hTH.symm ▸ mem_insert_of_mem (mem_singleton_self t2))).1
  have ht1_card : t1.card = 3 := Packing.size hT t1 ht1T
  have ht2_card : t2.card = 3 := Packing.size hT t2 ht2T
  have ht12_meet : (t1 ∩ t2).Nonempty := by
    by_contra hnot; apply hT_sdiff_not_disj
    intro a ha b hb hab; rw [hTH] at ha hb; simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)
    · rw [disjoint_comm]; exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)
    · exact absurd rfl hab
  have ht12_inter1 : (t1 ∩ t2).card = 1 := by
    have hle := Packing.linear hT t1 ht1T t2 ht2T ht12
    have hpos := card_pos.mpr ht12_meet; omega
  obtain ⟨m, hm_eq⟩ := card_eq_one.mp ht12_inter1
  have hm_t1 : m ∈ t1 := (mem_inter.mp (hm_eq ▸ mem_singleton_self m)).1
  have hm_t2 : m ∈ t2 := (mem_inter.mp (hm_eq ▸ mem_singleton_self m)).2
  let C : Fin 4 → Spc := fun k => (univ.filter fun A : ↑H => cH A = k).image Subtype.val
  have hC_sub : ∀ k, C k ⊆ H := fun k a ha => by obtain ⟨A, _, rfl⟩ := mem_image.mp ha; exact A.2
  have hC_card : ∀ k, (C k).card = (univ.filter fun A : ↑H => cH A = k).card := fun k =>
    card_image_of_injective _ Subtype.val_injective
  have hC_disj_pts : ∀ k, ∀ a ∈ C k, ∀ b ∈ C k, a ≠ b → Disjoint a b := fun k a ha b hb hab => by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp ha; obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
    by_contra hnd
    exact hcH_prop A B (fun h => hab (congrArg Subtype.val h))
      (not_disjoint_iff_nonempty_inter.mp hnd) ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hC_cov_card : ∀ k, ((C k).biUnion id).card = 3 * (C k).card := fun k => by
    rw [card_biUnion (t := id) (fun a ha b hb hab => hC_disj_pts k a ha b hb hab)]
    dsimp only [id]
    calc ∑ a ∈ C k, a.card = ∑ _a ∈ C k, 3 := sum_congr rfl fun a ha => Packing.size hT a (hHT (hC_sub k ha))
      _ = 3 * (C k).card := by simp [mul_comm]
  have hC_cov_sub : ∀ k, (C k).biUnion id ⊆ W1 := fun k v hv => by
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv; exact hH_sub a (hC_sub k ha) hva
  have hC_le3 : ∀ k, (C k).card ≤ 3 := fun k => by
    have hle := card_le_card (hC_cov_sub k); rw [hC_cov_card k, hW1_9] at hle; omega
  have hC_sum : ∑ k : Fin 4, (C k).card = 10 := by
    have h1 : ∑ k : Fin 4, (univ.filter fun A : ↑H => cH A = k).card = Fintype.card ↑H := by
      rw [← card_biUnion (fun i _ j _ hij => disjoint_left.mpr fun A hAi hAj => hij ((mem_filter.mp hAi).2.symm.trans (mem_filter.mp hAj).2))]
      have huniv : (univ : Finset (Fin 4)).biUnion (fun k => univ.filter fun A : ↑H => cH A = k) = univ := by ext A; simp
      rw [huniv, card_univ]
    rw [sum_congr rfl fun k _ => hC_card k, h1, Fintype.card_coe, hH10]
  have hC0_1 : (C 0).card = 1 := by
    rw [Fin.sum_univ_four] at hC_sum; have h0 := hC_card 0 ▸ hcH0
    have := hC_le3 1; have := hC_le3 2; have := hC_le3 3; omega
  have hC1_3 : (C 1).card = 3 := by
    rw [Fin.sum_univ_four] at hC_sum; have := hC_le3 1; have := hC_le3 2; have := hC_le3 3; omega
  obtain ⟨a3, ha3⟩ := card_pos.mp (by omega : 0 < (C 1).card)
  let F0 : Blk := W1 \ (C 0).biUnion id
  let F1 : Blk := a3
  let F2 : Blk := W1 \ a3
  have hF0_sub : F0 ⊆ W1 := sdiff_subset
  have hF0_card : F0.card = 6 := by rw [card_sdiff_of_subset (hC_cov_sub 0), hW1_9, hC_cov_card 0, hC0_1]
  have hF1_sub : F1 ⊆ W1 := hH_sub a3 (hC_sub 1 ha3)
  have hF1_card : F1.card = 3 := Packing.size hT a3 (hHT (hC_sub 1 ha3))
  have hF2_sub : F2 ⊆ W1 := sdiff_subset
  have hF2_card : F2.card = 6 := by rw [card_sdiff_of_subset hF1_sub, hW1_9, hF1_card]
  have hF1_disj_F2 : Disjoint F1 F2 := disjoint_sdiff_self_right
  have hF1_avoid : ∀ a ∈ C 1, a ≠ a3 → Disjoint a F1 := fun a ha hne => hC_disj_pts 1 a ha a3 ha3 hne
  have hdx_eq := d_T_eq_of_nW hH_sub ht12 hTH hx_nW
  have hdy_eq := d_T_eq_of_nW hH_sub ht12 hTH hy_nW
  have hdz_eq := d_T_eq_of_nW hH_sub ht12 hTH hz_nW
  have hdz_ge1 : 1 ≤ d T z := Packing.full hT z
  have hmx : m ≠ x := fun h => by subst h; rw [hx] at hdx_eq; simp [hm_t1, hm_t2] at hdx_eq
  have hmy : m ≠ y := fun h => by subst h; rw [hy] at hdy_eq; simp [hm_t1, hm_t2] at hdy_eq
  have hx_xor : (x ∈ t1 ∧ x ∉ t2) ∨ (x ∉ t1 ∧ x ∈ t2) := by
    rw [hx] at hdx_eq; by_cases h1 : x ∈ t1 <;> by_cases h2 : x ∈ t2 <;> simp [h1, h2] at hdx_eq ⊢
  have hy_xor : (y ∈ t1 ∧ y ∉ t2) ∨ (y ∉ t1 ∧ y ∈ t2) := by
    rw [hy] at hdy_eq; by_cases h1 : y ∈ t1 <;> by_cases h2 : y ∈ t2 <;> simp [h1, h2] at hdy_eq ⊢
  have hmk3 : ∀ p q r : Pt, ∀ t : Blk, t.card = 3 → p ≠ q → p ≠ r → q ≠ r → p ∈ t → q ∈ t → r ∈ t → t = {p, q, r} :=
    fun p q r t htc hpq hpr hqr hp hq hr =>
      (eq_of_subset_of_card_le
        (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl; exact hp; exact hq; exact hr)
        (by rw [htc, card_insert_of_notMem (by simp [hpq, hpr]), card_insert_of_notMem (by simp [hqr]), card_singleton])).symm
  by_cases hmz : m = z
  · subst hmz
    have hdz2 : d T m = 2 := by rw [hdz_eq]; simp [hm_t1, hm_t2]
    have hrem1 : ∀ (u1 u2 : Pt), u1 ≠ u2 → u1 ≠ m → u2 ≠ m → u1 ∉ W1 → u2 ∉ W1 →
        (∀ v, v ∉ W1 → v = u1 ∨ v = u2 ∨ v = m) → d T u1 = 1 → d T u2 = 1 →
        u1 ∈ t1 → u1 ∉ t2 → u2 ∉ t1 → u2 ∈ t2 → SaturatedRecovery T := by
      intro u1 u2 hu12 hu1m hu2m hu1_nW hu2_nW hU_cov hdu1 hdu2 hu1_t1 hu1_nt2 hu2_nt1 hu2_t2
      have h1 : ((t1.erase u1).erase m).card = 1 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hu1m.symm, hm_t1⟩), card_erase_of_mem hu1_t1, ht1_card]
      obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp h1
      have hw1_in : w1 ∈ (t1.erase u1).erase m := hw1_eq ▸ mem_singleton_self w1
      have hw1_t1 : w1 ∈ t1 := (mem_erase.mp (mem_erase.mp hw1_in).2).2
      have hw1_nm : w1 ≠ m := (mem_erase.mp hw1_in).1
      have hw1_nu1 : w1 ≠ u1 := (mem_erase.mp (mem_erase.mp hw1_in).2).1
      have hw1_W1 : w1 ∈ W1 := by
        by_contra hw1_nW; rcases hU_cov w1 hw1_nW with rfl | rfl | rfl
        exact hw1_nu1 rfl; exact hu2_nt1 hw1_t1; exact hw1_nm rfl
      have h2 : ((t2.erase u2).erase m).card = 1 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hu2m.symm, hm_t2⟩), card_erase_of_mem hu2_t2, ht2_card]
      obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp h2
      have hw2_in : w2 ∈ (t2.erase u2).erase m := hw2_eq ▸ mem_singleton_self w2
      have hw2_t2 : w2 ∈ t2 := (mem_erase.mp (mem_erase.mp hw2_in).2).2
      have hw2_nm : w2 ≠ m := (mem_erase.mp hw2_in).1
      have hw2_nu2 : w2 ≠ u2 := (mem_erase.mp (mem_erase.mp hw2_in).2).1
      have hw2_W1 : w2 ∈ W1 := by
        by_contra hw2_nW; rcases hU_cov w2 hw2_nW with rfl | rfl | rfl
        exact hu1_nt2 hw2_t2; exact hw2_nu2 rfl; exact hw2_nm rfl
      exact solve_case_A1 hT hW1_9 hH_sub hW1_deg3 hcH_prop C (fun _ => rfl) hC_sub rfl rfl rfl
        hF0_sub hF0_card hF1_sub hF1_card hF2_sub hF2_card hF1_disj_F2 hF1_avoid hTH
        hu12 hu1m hu2m hu1_nW hu2_nW hz_nW hw1_W1 hw2_W1 hU_cov hdu1 hdu2 hdz2
        (hmk3 u1 m w1 t1 ht1_card hu1m hw1_nu1.symm hw1_nm.symm hu1_t1 hm_t1 hw1_t1)
        (hmk3 u2 m w2 t2 ht2_card hu2m hw2_nu2.symm hw2_nm.symm hu2_t2 hm_t2 hw2_t2)
    have hrem2 : ∀ (tU tW : Blk), T \ H = {tU, tW} → tW.card = 3 → tU = {x, y, m} →
        m ∈ tW → x ∉ tW → y ∉ tW → SaturatedRecovery T := by
      intro tU tW hTH' htWc htU_eq hm_tW hx_ntW hy_ntW
      have hr : (tW.erase m).card = 2 := by rw [card_erase_of_mem hm_tW, htWc]
      obtain ⟨w1, w2, hw12, hw12_eq⟩ := card_eq_two.mp hr
      have hw1_tW : w1 ∈ tW := (mem_erase.mp (hw12_eq ▸ mem_insert_self w1 {w2})).2
      have hw2_tW : w2 ∈ tW := (mem_erase.mp (hw12_eq ▸ mem_insert_of_mem (mem_singleton_self w2))).2
      have hw1_nm : w1 ≠ m := (mem_erase.mp (hw12_eq ▸ mem_insert_self w1 {w2})).1
      have hw2_nm : w2 ≠ m := (mem_erase.mp (hw12_eq ▸ mem_insert_of_mem (mem_singleton_self w2))).1
      have hw1_W1 : w1 ∈ W1 := by
        by_contra hn; rcases hU3_cov w1 hn with rfl | rfl | rfl; exact hx_ntW hw1_tW; exact hy_ntW hw1_tW; exact hw1_nm rfl
      have hw2_W1 : w2 ∈ W1 := by
        by_contra hn; rcases hU3_cov w2 hn with rfl | rfl | rfl; exact hx_ntW hw2_tW; exact hy_ntW hw2_tW; exact hw2_nm rfl
      exact solve_case_A2 hT hW1_9 hH_sub hW1_deg3 hcH_prop C (fun _ => rfl) hC_sub rfl rfl rfl
        hF0_sub hF0_card hF1_sub hF1_card hF2_sub hF2_card hF1_disj_F2 hF1_avoid hTH'
        hyx hmx hmy hx_nW hy_nW hz_nW hw1_W1 hw2_W1 hU3_cov hx hy hdz2 htU_eq
        (hmk3 m w1 w2 tW htWc hw1_nm.symm hw2_nm.symm hw12 hm_tW hw1_tW hw2_tW)
    rcases hx_xor with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy_xor with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · exact hrem2 t1 t2 hTH ht2_card (hmk3 x y m t1 ht1_card hyx.symm hmx.symm hmy.symm hx1 hy1 hm_t1) hm_t2 hx2 hy2
    · exact hrem1 x y hyx.symm hmx.symm hmy.symm hx_nW hy_nW hU3_cov hx hy hx1 hx2 hy1 hy2
    · exact hrem1 y x hyx hmy.symm hmx.symm hy_nW hx_nW
        (fun v hv => by rcases hU3_cov v hv with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        hy hx hy1 hy2 hx1 hx2
    · exact hrem2 t2 t1 (by rw [hTH, Finset.pair_comm]) ht1_card (hmk3 x y m t2 ht2_card hyx.symm hmx.symm hmy.symm hx2 hy2 hm_t2) hm_t1 hx1 hy1
  · have hmz' : m ≠ z := hmz
    have hm_W1 : m ∈ W1 := by
      by_contra hm_nW; rcases hU3_cov m hm_nW with h | h | h; exact hmx h; exact hmy h; exact hmz' h
    have hdz1 : d T z = 1 := by
      have hnot : ¬ (z ∈ t1 ∧ z ∈ t2) := fun ⟨h1, h2⟩ => by
        have : z ∈ t1 ∩ t2 := mem_inter.mpr ⟨h1, h2⟩; rw [hm_eq] at this; exact hmz' (mem_singleton.mp this).symm
      by_cases h1 : z ∈ t1 <;> by_cases h2 : z ∈ t2
      · exact absurd ⟨h1, h2⟩ hnot
      · rw [hdz_eq]; simp [h1, h2]
      · rw [hdz_eq]; simp [h1, h2]
      · rw [hdz_eq] at hdz_ge1; simp [h1, h2] at hdz_ge1
    have hz_xor : (z ∈ t1 ∧ z ∉ t2) ∨ (z ∉ t1 ∧ z ∈ t2) := by
      rw [hdz1] at hdz_eq; by_cases h1 : z ∈ t1 <;> by_cases h2 : z ∈ t2 <;> simp [h1, h2] at hdz_eq ⊢
    have hnot_all3 : ∀ t : Blk, t.card = 3 → m ∈ t → ¬ (x ∈ t ∧ y ∈ t ∧ z ∈ t) := fun t htc hmt ⟨hxt, hyt, hzt⟩ => by
      have hsub : ({x, y, z, m} : Blk) ⊆ t := fun v hv => by
        simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl; exact hxt; exact hyt; exact hzt; exact hmt
      have h4 : ({x, y, z, m} : Blk).card = 4 := by
        rw [card_insert_of_notMem (by simp [hyx.symm, hzx.symm, hmx.symm]),
          card_insert_of_notMem (by simp [hzy.symm, hmy.symm]),
          card_insert_of_notMem (by simp [hmz'.symm]), card_singleton]
      have := card_le_card hsub; omega
    have hB : ∀ (a b c : Pt), a ≠ b → a ≠ c → b ≠ c → a ∉ W1 → b ∉ W1 → c ∉ W1 →
        (∀ v, v ∉ W1 → v = a ∨ v = b ∨ v = c) → d T a = 1 → d T b = 1 → d T c = 1 →
        ∀ (tA tC : Blk), T \ H = {tA, tC} → tC.card = 3 → tA = {a, b, m} →
        c ∈ tC → m ∈ tC → a ∉ tC → b ∉ tC → SaturatedRecovery T := by
      intro a b c hab hac hbc ha_nW hb_nW hc_nW hU_cov hda hdb hdc tA tC hTH' htCc htA_eq hc_tC hm_tC ha_ntC hb_ntC
      have hcm : c ≠ m := fun h => hc_nW (h ▸ hm_W1)
      have hr : ((tC.erase c).erase m).card = 1 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hcm.symm, hm_tC⟩), card_erase_of_mem hc_tC, htCc]
      obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp hr
      have hw1_in : w1 ∈ (tC.erase c).erase m := hw1_eq ▸ mem_singleton_self w1
      have hw1_tC : w1 ∈ tC := (mem_erase.mp (mem_erase.mp hw1_in).2).2
      have hw1_nm : w1 ≠ m := (mem_erase.mp hw1_in).1
      have hw1_nc : w1 ≠ c := (mem_erase.mp (mem_erase.mp hw1_in).2).1
      have hw1_W1 : w1 ∈ W1 := by
        by_contra hn; rcases hU_cov w1 hn with rfl | rfl | rfl; exact ha_ntC hw1_tC; exact hb_ntC hw1_tC; exact hw1_nc rfl
      exact solve_case_B hT hW1_9 hH_sub hW1_deg3 hcH_prop C (fun _ => rfl) hC_sub rfl rfl rfl
        hF0_sub hF0_card hF1_sub hF1_card hF2_sub hF2_card hF1_disj_F2 hF1_avoid hTH'
        hab hac hbc ha_nW hb_nW hc_nW hm_W1 hw1_W1 hU_cov hda hdb hdc htA_eq
        (hmk3 c m w1 tC htCc hcm hw1_nc.symm hw1_nm.symm hc_tC hm_tC hw1_tC)
    rcases hx_xor with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy_xor with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> rcases hz_xor with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
    · exact absurd ⟨hx1, hy1, hz1⟩ (hnot_all3 t1 ht1_card hm_t1)
    · exact hB x y z hyx.symm hzx.symm hzy.symm hx_nW hy_nW hz_nW hU3_cov hx hy hdz1 t1 t2 hTH ht2_card
        (hmk3 x y m t1 ht1_card hyx.symm hmx.symm hmy.symm hx1 hy1 hm_t1) hz2 hm_t2 hx2 hy2
    · exact hB x z y hzx.symm hyx.symm hzy hx_nW hz_nW hy_nW
        (fun v hv => by rcases hU3_cov v hv with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl))
        hx hdz1 hy t1 t2 hTH ht2_card
        (hmk3 x z m t1 ht1_card hzx.symm hmx.symm hmz'.symm hx1 hz1 hm_t1) hy2 hm_t2 hx2 hz2
    · exact hB y z x hzy.symm hyx hzx hy_nW hz_nW hx_nW
        (fun v hv => by rcases hU3_cov v hv with rfl | rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl))
        hy hdz1 hx t2 t1 (by rw [hTH, Finset.pair_comm]) ht1_card
        (hmk3 y z m t2 ht2_card hzy.symm hmy.symm hmz'.symm hy2 hz2 hm_t2) hx1 hm_t1 hy1 hz1
    · exact hB y z x hzy.symm hyx hzx hy_nW hz_nW hx_nW
        (fun v hv => by rcases hU3_cov v hv with rfl | rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl))
        hy hdz1 hx t1 t2 hTH ht2_card
        (hmk3 y z m t1 ht1_card hzy.symm hmy.symm hmz'.symm hy1 hz1 hm_t1) hx2 hm_t2 hy2 hz2
    · exact hB x z y hzx.symm hyx.symm hzy hx_nW hz_nW hy_nW
        (fun v hv => by rcases hU3_cov v hv with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl))
        hx hdz1 hy t2 t1 (by rw [hTH, Finset.pair_comm]) ht1_card
        (hmk3 x z m t2 ht2_card hzx.symm hmx.symm hmz'.symm hx2 hz2 hm_t2) hy1 hm_t1 hx1 hz1
    · exact hB x y z hyx.symm hzx.symm hzy.symm hx_nW hy_nW hz_nW hU3_cov hx hy hdz1 t2 t1 (by rw [hTH, Finset.pair_comm]) ht1_card
        (hmk3 x y m t2 ht2_card hyx.symm hmx.symm hmy.symm hx2 hy2 hm_t2) hz1 hm_t1 hx1 hy1
    · exact absurd ⟨hx2, hy2, hz2⟩ (hnot_all3 t2 ht2_card hm_t2)

end E19H4H3H4H2R1H4R1H4

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro T hT x y hyx hx hy _ hT12 ⟨H, W1, hHT, hH10, hW1_9, hH_sub, hW1_deg3, cH, hcH_prop, hcH0⟩
  exact E19H4H3H4H2R1H4R1H4.solve_ten_on_nine hT hyx hx hy hT12 hHT hH10 hW1_9 hH_sub hW1_deg3 hcH_prop hcH0
