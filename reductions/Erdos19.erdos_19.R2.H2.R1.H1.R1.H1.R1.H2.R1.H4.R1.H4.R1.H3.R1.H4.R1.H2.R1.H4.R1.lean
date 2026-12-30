import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-! Reduction of H4.R1.H3.R1.H4.R1.H2.R1.H4 (8 <= |T| <= 12, two deg-1 vertices) into PairedSix, Fano7, Univ12, and TenOnNine. -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace E19H4H3H4H2R1H4R1

open E19NineStar

private abbrev Pt := Fin 12
private abbrev Blk := Finset Pt
private abbrev Spc := Finset Blk

private lemma pair_other {e : Blk} (h2 : e.card = 2) {x : Pt} (hx : x ∈ e) :
    ∃ y : Pt, y ≠ x ∧ e = {x, y} := by
  have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hx, h2]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hymem : y ∈ e.erase x := by rw [hy]; exact mem_singleton_self y
  obtain ⟨hyx, hye⟩ := mem_erase.mp hymem
  refine ⟨y, hyx, ?_⟩
  ext z; simp only [mem_insert, mem_singleton]
  constructor
  · intro hz
    by_cases hzx : z = x
    · exact Or.inl hzx
    · have : z ∈ e.erase x := mem_erase.mpr ⟨hzx, hz⟩
      rw [hy] at this; exact Or.inr (mem_singleton.mp this)
  · rintro (rfl | rfl); exact hx; exact hye

private lemma fano_of_seven_clique {K F : Spc} (hFK : F ⊆ K) (hF7 : F.card = 7)
    (h3 : ∀ a ∈ K, a.card = 3)
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (hcliq : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) :
    let W7 := F.biUnion id
    W7.card = 7 ∧
    (∀ w ∈ W7, (F.filter fun T => w ∈ T).card = 3) ∧
    (∀ u ∈ W7, ∀ v ∈ W7, u ≠ v → ∃ T ∈ F, u ∈ T ∧ v ∈ T) ∧
    (∀ T ∈ K \ F, (T ∩ W7).card ≤ 1) := by
  intro W7
  have hF3 : ∀ a ∈ F, a.card = 3 := fun a ha => h3 a (hFK ha)
  have hFlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb => hlin a (hFK ha) b (hFK hb)
  have hdeg_le3 : ∀ x : Pt, (F.filter fun T => x ∈ T).card ≤ 3 := fun x => by
    by_contra hge4; push Not at hge4
    let Fx := F.filter fun T => x ∈ T
    have hdisj : ∀ T1 ∈ Fx, ∀ T2 ∈ Fx, T1 ≠ T2 → Disjoint (T1.erase x) (T2.erase x) := fun T1 h1 T2 h2 hne => by
      rw [disjoint_left]; intro y hy1 hy2
      have hsub : ({x, y} : Blk) ⊆ T1 ∩ T2 := by
        intro q hq; rcases mem_insert.mp hq with hq' | hq
        · rw [hq']; exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
        · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨(mem_erase.mp hy1).2, (mem_erase.mp hy2).2⟩
      have hc2 := card_le_card hsub; rw [card_pair (mem_erase.mp hy1).1.symm] at hc2
      have := hFlin T1 (mem_filter.mp h1).1 T2 (mem_filter.mp h2).1 hne; omega
    have hcov_card : (Fx.biUnion fun T => T.erase x).card = 2 * Fx.card := by
      rw [card_biUnion (fun T1 h1 T2 h2 hne => hdisj T1 h1 T2 h2 hne)]
      calc ∑ T ∈ Fx, (T.erase x).card = ∑ _ ∈ Fx, 2 := sum_congr rfl fun T hT => by
              rw [card_erase_of_mem (mem_filter.mp hT).2, hF3 T (mem_filter.mp hT).1]
        _ = 2 * Fx.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hFx_le5 : Fx.card ≤ 5 := by
      have hsub : insert x (Fx.biUnion fun T => T.erase x) ⊆ univ := subset_univ _
      have hnot : x ∉ Fx.biUnion fun T => T.erase x := by simp
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot, hcov_card, card_univ, Fintype.card_fin] at hle; omega
    have hFx_ge4 : 4 ≤ Fx.card := hge4
    have hrem : (F \ Fx).Nonempty := by
      have := card_sdiff_of_subset (show Fx ⊆ F from filter_subset _ _)
      rw [hF7] at this
      exact card_pos.mp (by omega)
    obtain ⟨A, hA⟩ := hrem
    obtain ⟨hAF, hAx⟩ := mem_sdiff.mp hA
    have hAx_not : x ∉ A := fun hxA => hAx (mem_filter.mpr ⟨hAF, hxA⟩)
    -- A must hit each T.erase x (for T ∈ Fx), which are Fx.card >= 4 pairwise disjoint sets!
    have hleA : Fx.card ≤ A.card := by
      refine card_le_card_of_injOn (fun T =>
        if h : T ∈ Fx then Classical.choose (hcliq A hAF T (mem_filter.mp h).1 (fun h' => hAx (h' ▸ h))) else x) ?_ ?_
      · intro T hT
        have hT' : T ∈ Fx := mem_coe.mp hT; simp only [dif_pos hT']
        have hne : A ≠ T := fun h' => hAx (h' ▸ hT')
        exact mem_coe.mpr (mem_inter.mp (Classical.choose_spec (hcliq A hAF T (mem_filter.mp hT').1 hne))).1
      · intro T1 h1 T2 h2 heq
        have h1' : T1 ∈ Fx := mem_coe.mp h1; have h2' : T2 ∈ Fx := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        have hne1 : A ≠ T1 := fun h' => hAx (h' ▸ h1')
        have hne2 : A ≠ T2 := fun h' => hAx (h' ▸ h2')
        let y := Classical.choose (hcliq A hAF T1 (mem_filter.mp h1').1 hne1)
        have hy1 := mem_inter.mp (Classical.choose_spec (hcliq A hAF T1 (mem_filter.mp h1').1 hne1))
        have hy2 := mem_inter.mp (Classical.choose_spec (hcliq A hAF T2 (mem_filter.mp h2').1 hne2))
        have hy2' : y ∈ T2 := by dsimp only [y]; rw [heq]; exact hy2.2
        have hyx : y ≠ x := fun h => hAx_not (h ▸ hy1.1)
        by_contra hne
        exact disjoint_left.mp (hdisj T1 h1' T2 h2' hne) (mem_erase.mpr ⟨hyx, hy1.2⟩) (mem_erase.mpr ⟨hyx, hy2'⟩)
    have := hF3 A hAF; omega
  have hdeg_eq3 : ∀ w ∈ W7, (F.filter fun T => w ∈ T).card = 3 := fun w hw => by
    obtain ⟨A, hAF, hwA⟩ := mem_biUnion.mp hw
    have hsum_ge9 : 9 ≤ ∑ x ∈ A, (F.filter fun T => x ∈ T).card := by
      have hcov_F : F.erase A ⊆ A.biUnion fun x => (F.filter fun T => x ∈ T).erase A := fun B hB => by
        obtain ⟨hBA, hBF⟩ := mem_erase.mp hB
        obtain ⟨x, hx⟩ := hcliq A hAF B hBF hBA.symm
        exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_erase.mpr ⟨hBA, mem_filter.mpr ⟨hBF, (mem_inter.mp hx).2⟩⟩⟩
      have h1 := (card_le_card hcov_F).trans card_biUnion_le
      rw [card_erase_of_mem hAF, hF7] at h1
      have h2 : ∑ x ∈ A, ((F.filter fun T => x ∈ T).erase A).card + 3 = ∑ x ∈ A, (F.filter fun T => x ∈ T).card := by
        have h3A := hF3 A hAF
        calc ∑ x ∈ A, ((F.filter fun T => x ∈ T).erase A).card + 3
            = ∑ x ∈ A, ((F.filter fun T => x ∈ T).erase A).card + ∑ _ ∈ A, 1 := by rw [sum_const, smul_eq_mul, mul_one, h3A]
          _ = ∑ x ∈ A, (((F.filter fun T => x ∈ T).erase A).card + 1) := (sum_add_distrib ..).symm
          _ = ∑ x ∈ A, (F.filter fun T => x ∈ T).card := sum_congr rfl fun x hx =>
                card_erase_add_one (mem_filter.mpr ⟨hAF, hx⟩)
      omega
    have hsum_le9 : ∑ x ∈ A, (F.filter fun T => x ∈ T).card ≤ 9 := by
      calc ∑ x ∈ A, (F.filter fun T => x ∈ T).card ≤ ∑ _ ∈ A, 3 := sum_le_sum fun x _ => hdeg_le3 x
        _ = 9 := by rw [sum_const, smul_eq_mul, hF3 A hAF]
    by_contra hne
    have hlt : (F.filter fun T => w ∈ T).card < 3 := lt_of_le_of_ne (hdeg_le3 w) hne
    have hstrict := sum_lt_sum (fun x _ => hdeg_le3 x) ⟨w, hwA, hlt⟩
    dsimp only [id] at hstrict
    rw [sum_const, smul_eq_mul, hF3 A hAF] at hstrict; omega
  have hW7_card : W7.card = 7 := by
    have hdouble : ∑ w ∈ W7, (F.filter fun T => w ∈ T).card = 3 * F.card := by
      calc ∑ w ∈ W7, (F.filter fun T => w ∈ T).card
          = ∑ w ∈ W7, ∑ T ∈ F, if w ∈ T then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ T ∈ F, ∑ w ∈ W7, if w ∈ T then 1 else 0 := sum_comm
        _ = ∑ T ∈ F, T.card := sum_congr rfl fun T hT => by
              have hTW : T ⊆ W7 := fun x hx => mem_biUnion.mpr ⟨T, hT, hx⟩
              rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hTW]
        _ = 3 * F.card := by rw [sum_congr rfl hF3, sum_const, smul_eq_mul, mul_comm]
    rw [sum_congr rfl hdeg_eq3, sum_const, smul_eq_mul, hF7] at hdouble; omega
  have hW7_cov : ∀ u ∈ W7, ∀ v ∈ W7, u ≠ v → ∃ T ∈ F, u ∈ T ∧ v ∈ T := fun u hu v hv huv => by
    let Fu := F.filter fun T => u ∈ T
    have hFu3 : Fu.card = 3 := hdeg_eq3 u hu
    have hdisj : ∀ T1 ∈ Fu, ∀ T2 ∈ Fu, T1 ≠ T2 → Disjoint (T1.erase u) (T2.erase u) := fun T1 h1 T2 h2 hne => by
      rw [disjoint_left]; intro y hy1 hy2
      have hsub : ({u, y} : Blk) ⊆ T1 ∩ T2 := by
        intro q hq; rcases mem_insert.mp hq with hq' | hq
        · rw [hq']; exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
        · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨(mem_erase.mp hy1).2, (mem_erase.mp hy2).2⟩
      have hc2 := card_le_card hsub; rw [card_pair (mem_erase.mp hy1).1.symm] at hc2
      have := hFlin T1 (mem_filter.mp h1).1 T2 (mem_filter.mp h2).1 hne; omega
    have hsub : Fu.biUnion (fun T => T.erase u) ⊆ W7.erase u := fun x hx => by
      obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxT).1, mem_biUnion.mpr ⟨T, (mem_filter.mp hT).1, (mem_erase.mp hxT).2⟩⟩
    have hcard_eq : (Fu.biUnion fun T => T.erase u).card = (W7.erase u).card := by
      rw [card_biUnion (fun T1 h1 T2 h2 hne => hdisj T1 h1 T2 h2 hne), card_erase_of_mem hu, hW7_card]
      calc ∑ T ∈ Fu, (T.erase u).card = ∑ _ ∈ Fu, 2 := sum_congr rfl fun T hT => by
              rw [card_erase_of_mem (mem_filter.mp hT).2, hF3 T (mem_filter.mp hT).1]
        _ = 6 := by rw [sum_const, smul_eq_mul, hFu3]
    have heq := eq_of_subset_of_card_le hsub hcard_eq.ge
    have hv_in : v ∈ Fu.biUnion fun T => T.erase u := by rw [heq]; exact mem_erase.mpr ⟨huv.symm, hv⟩
    obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv_in
    exact ⟨T, (mem_filter.mp hT).1, (mem_filter.mp hT).2, (mem_erase.mp hvT).2⟩
  refine ⟨hW7_card, hdeg_eq3, hW7_cov, fun T hT => ?_⟩
  obtain ⟨hTK, hTnotF⟩ := mem_sdiff.mp hT
  by_contra hge2; push Not at hge2
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hge2
  obtain ⟨A, hAF, huA, hvA⟩ := hW7_cov u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 huv
  have hne : T ≠ A := fun h => hTnotF (h ▸ hAF)
  have hsub : ({u, v} : Blk) ⊆ T ∩ A := by
    intro q hq; rcases mem_insert.mp hq with hq' | hq
    · rw [hq']; exact mem_inter.mpr ⟨(mem_inter.mp hu).1, huA⟩
    · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨(mem_inter.mp hv).1, hvA⟩
  have h2 := card_le_card hsub; rw [card_pair huv] at h2
  have := hlin T hTK A (hFK hAF) hne; omega

/-- Pasch structure: any 4-clique `F` of linear 3-blocks hitting two disjoint 3-blocks `a, b`
is uniquely `{{x1, y1, z1}, {x1, y2, z2}, {x2, y1, z2}, {x2, y2, z1}}`. -/
private lemma four_clique_hitting_disjoint_pair_pasch {F : Spc} {a b : Blk}
    (hF4 : F.card = 4) (ha3 : a.card = 3) (hb3 : b.card = 3) (hab : Disjoint a b)
    (hF3 : ∀ T ∈ F, T.card = 3)
    (hFlin : ∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → (T1 ∩ T2).card ≤ 1)
    (hFcliq : ∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → (T1 ∩ T2).Nonempty)
    (hFa_ne : ∀ T ∈ F, (T ∩ a).Nonempty) (hFa_le : ∀ T ∈ F, (T ∩ a).card ≤ 1)
    (hFb_ne : ∀ T ∈ F, (T ∩ b).Nonempty) (hFb_le : ∀ T ∈ F, (T ∩ b).card ≤ 1) :
    ∃ x1 x2 y1 y2 z1 z2 : Pt,
      x1 ≠ x2 ∧ y1 ≠ y2 ∧ z1 ≠ z2 ∧
      x1 ∈ a ∧ x2 ∈ a ∧ y1 ∈ b ∧ y2 ∈ b ∧
      z1 ∉ a ∪ b ∧ z2 ∉ a ∪ b ∧
      F = {{x1, y1, z1}, {x1, y2, z2}, {x2, y1, z2}, {x2, y2, z1}} := by
  -- Every T ∈ F has unique (x, y, z) with x ∈ a, y ∈ b, z ∉ a ∪ b!
  have hdecomp : ∀ T ∈ F, ∃ x ∈ a, ∃ y ∈ b, ∃ z, z ∉ a ∪ b ∧ T = {x, y, z} := fun T hT => by
    have h1a : (T ∩ a).card = 1 := le_antisymm (hFa_le T hT) (card_pos.mpr (hFa_ne T hT))
    have h1b : (T ∩ b).card = 1 := le_antisymm (hFb_le T hT) (card_pos.mpr (hFb_ne T hT))
    obtain ⟨x, hx⟩ := card_eq_one.mp h1a
    obtain ⟨y, hy⟩ := card_eq_one.mp h1b
    have hxT : x ∈ T ∧ x ∈ a := mem_inter.mp (hx ▸ mem_singleton_self x)
    have hyT : y ∈ T ∧ y ∈ b := mem_inter.mp (hy ▸ mem_singleton_self y)
    have hxy : x ≠ y := fun h => disjoint_left.mp hab hxT.2 (h ▸ hyT.2)
    have hsub : ({x, y} : Blk) ⊆ T := fun q hq => by
      rcases mem_insert.mp hq with rfl | hq; exact hxT.1; exact (mem_singleton.mp hq) ▸ hyT.1
    have hrem : (T \ {x, y}).card = 1 := by
      rw [card_sdiff_of_subset hsub, hF3 T hT, card_pair hxy]
    obtain ⟨z, hz⟩ := card_eq_one.mp hrem
    have hzT : z ∈ T ∧ z ∉ ({x, y} : Blk) := mem_sdiff.mp (hz ▸ mem_singleton_self z)
    have hzx : z ≠ x := fun h => hzT.2 (by rw [h]; exact mem_insert_self x {y})
    have hzy : z ≠ y := fun h => hzT.2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self y))
    have hz_not : z ∉ a ∪ b := fun h => by
      rcases mem_union.mp h with hza | hzb
      · exact hzx (mem_singleton.mp (hx ▸ mem_inter.mpr ⟨hzT.1, hza⟩))
      · exact hzy (mem_singleton.mp (hy ▸ mem_inter.mpr ⟨hzT.1, hzb⟩))
    refine ⟨x, hxT.2, y, hyT.2, z, hz_not, ?_⟩
    ext q; simp only [mem_insert, mem_singleton]
    constructor
    · intro hq
      by_cases hqx : q = x; exact Or.inl hqx
      by_cases hqy : q = y; exact Or.inr (Or.inl hqy)
      have : q ∈ T \ {x, y} := mem_sdiff.mpr ⟨hq, by simp [hqx, hqy]⟩
      rw [hz] at this; exact Or.inr (Or.inr (mem_singleton.mp this))
    · rintro (rfl | rfl | rfl); exact hxT.1; exact hyT.1; exact hzT.1
  -- No point of a has degree >= 3 in F (and symmetrically no point of b has degree >= 3 in F)!
  have hdeg_a_le2 : ∀ x ∈ a, (F.filter fun T => x ∈ T).card ≤ 2 := fun x hxa => by
    by_contra hge3; push Not at hge3
    let Fx := F.filter fun T => x ∈ T
    have hFx_le3 : Fx.card ≤ 3 := by
      rw [← hb3]
      refine card_le_card_of_injOn (fun T =>
        if h : T ∈ Fx then Classical.choose (hFb_ne T (mem_filter.mp h).1) else x) ?_ ?_
      · intro T hT
        have hT' : T ∈ Fx := mem_coe.mp hT; simp only [dif_pos hT']
        exact mem_coe.mpr (mem_inter.mp (Classical.choose_spec (hFb_ne T (mem_filter.mp hT').1))).2
      · intro T1 h1 T2 h2 heq
        have h1' : T1 ∈ Fx := mem_coe.mp h1; have h2' : T2 ∈ Fx := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        let y := Classical.choose (hFb_ne T1 (mem_filter.mp h1').1)
        have hy1 := mem_inter.mp (Classical.choose_spec (hFb_ne T1 (mem_filter.mp h1').1))
        have hy2 := mem_inter.mp (Classical.choose_spec (hFb_ne T2 (mem_filter.mp h2').1))
        have hy2' : y ∈ T2 := by dsimp only [y]; rw [heq]; exact hy2.1
        have hxy : x ≠ y := fun h => disjoint_left.mp hab hxa (h ▸ hy1.2)
        by_contra hne
        have h2 := card_le_card (show ({x, y} : Blk) ⊆ T1 ∩ T2 by
          intro q hq; rcases mem_insert.mp hq with hq' | hq
          · rw [hq']; exact mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩
          · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hy1.1, hy2'⟩)
        rw [card_pair hxy] at h2; have := hFlin T1 (mem_filter.mp h1').1 T2 (mem_filter.mp h2').1 hne; omega
    have hFx_ge3 : 3 ≤ Fx.card := hge3
    have hFx3 : Fx.card = 3 := by omega
    have hrem : (F \ Fx).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset (show Fx ⊆ F from filter_subset _ _), hF4, hFx3]; omega)
    obtain ⟨T4, hT4s⟩ := hrem
    obtain ⟨hT4F, hT4not⟩ := mem_sdiff.mp hT4s
    have hx_not4 : x ∉ T4 := fun h => hT4not (mem_filter.mpr ⟨hT4F, h⟩)
    obtain ⟨x4, hx4a, y4, hy4b, z4, hz4not, hT4eq⟩ := hdecomp T4 hT4F
    -- At most 1 of the 3 blocks in Fx contains y4, so >= 2 blocks in Fx miss both x4 and y4 and must contain z4!
    let Fy := Fx.filter fun T => y4 ∈ T
    have hFy_le1 : Fy.card ≤ 1 := by
      by_contra h2; push Not at h2
      obtain ⟨T1, h1, T2, h2, hne⟩ := one_lt_card.mp h2
      have hxy : x ≠ y4 := fun h => disjoint_left.mp hab hxa (h ▸ hy4b)
      have hc := card_le_card (show ({x, y4} : Blk) ⊆ T1 ∩ T2 by
        intro q hq; rcases mem_insert.mp hq with hq' | hq
        · rw [hq']; exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).2, (mem_filter.mp (mem_filter.mp h2).1).2⟩
        · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
      rw [card_pair hxy] at hc
      have := hFlin T1 (mem_filter.mp (mem_filter.mp h1).1).1 T2 (mem_filter.mp (mem_filter.mp h2).1).1 hne; omega
    have hmiss : 2 ≤ (Fx \ Fy).card := by rw [card_sdiff_of_subset (show Fy ⊆ Fx from filter_subset _ _), hFx3]; omega
    obtain ⟨T1, h1, T2, h2, hne⟩ := one_lt_card.mp (by omega : 1 < (Fx \ Fy).card)
    obtain ⟨h1x, h1ny⟩ := mem_sdiff.mp h1; obtain ⟨h2x, h2ny⟩ := mem_sdiff.mp h2
    have h1F := (mem_filter.mp h1x).1; have h2F := (mem_filter.mp h2x).1
    have hz4_in : ∀ T ∈ Fx \ Fy, z4 ∈ T := fun T hT => by
      obtain ⟨hTx, hTny⟩ := mem_sdiff.mp hT
      have hTF := (mem_filter.mp hTx).1
      have hne4 : T ≠ T4 := fun h => hT4not (h ▸ hTx)
      obtain ⟨p, hp⟩ := hFcliq T hTF T4 hT4F hne4
      obtain ⟨hpT, hp4⟩ := mem_inter.mp hp
      rw [hT4eq, mem_insert, mem_insert, mem_singleton] at hp4
      rcases hp4 with rfl | rfl | rfl
      · exfalso
        have hpx : p ≠ x := fun h => hx_not4 (hT4eq ▸ (h ▸ mem_insert_self p {y4, z4}))
        have hc := card_le_card (show ({x, p} : Blk) ⊆ T ∩ a by
          intro q hq; rcases mem_insert.mp hq with hq' | hq
          · rw [hq']; exact mem_inter.mpr ⟨(mem_filter.mp hTx).2, hxa⟩
          · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hpT, hx4a⟩)
        rw [card_pair hpx.symm] at hc; have := hFa_le T hTF; omega
      · exfalso; exact hTny (mem_filter.mpr ⟨hTx, hpT⟩)
      · exact hpT
    have hxz : x ≠ z4 := fun h => hz4not (mem_union_left b (h ▸ hxa))
    have hc := card_le_card (show ({x, z4} : Blk) ⊆ T1 ∩ T2 by
      intro q hq; rcases mem_insert.mp hq with hq' | hq
      · rw [hq']; exact mem_inter.mpr ⟨(mem_filter.mp h1x).2, (mem_filter.mp h2x).2⟩
      · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hz4_in T1 h1, hz4_in T2 h2⟩)
    rw [card_pair hxz] at hc; have := hFlin T1 h1F T2 h2F hne; omega
  have hdeg_b_le2 : ∀ y ∈ b, (F.filter fun T => y ∈ T).card ≤ 2 := fun y hyb => by
    by_contra hge3; push Not at hge3
    let Fy := F.filter fun T => y ∈ T
    have hFy_le3 : Fy.card ≤ 3 := by
      rw [← ha3]
      refine card_le_card_of_injOn (fun T =>
        if h : T ∈ Fy then Classical.choose (hFa_ne T (mem_filter.mp h).1) else y) ?_ ?_
      · intro T hT
        have hT' : T ∈ Fy := mem_coe.mp hT; simp only [dif_pos hT']
        exact mem_coe.mpr (mem_inter.mp (Classical.choose_spec (hFa_ne T (mem_filter.mp hT').1))).2
      · intro T1 h1 T2 h2 heq
        have h1' : T1 ∈ Fy := mem_coe.mp h1; have h2' : T2 ∈ Fy := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        let x := Classical.choose (hFa_ne T1 (mem_filter.mp h1').1)
        have hx1 := mem_inter.mp (Classical.choose_spec (hFa_ne T1 (mem_filter.mp h1').1))
        have hx2 := mem_inter.mp (Classical.choose_spec (hFa_ne T2 (mem_filter.mp h2').1))
        have hx2' : x ∈ T2 := by dsimp only [x]; rw [heq]; exact hx2.1
        have hyx : y ≠ x := fun h => disjoint_left.mp hab (h ▸ hx1.2) hyb
        by_contra hne
        have h2 := card_le_card (show ({y, x} : Blk) ⊆ T1 ∩ T2 by
          intro q hq; rcases mem_insert.mp hq with hq' | hq
          · rw [hq']; exact mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩
          · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hx1.1, hx2'⟩)
        rw [card_pair hyx] at h2; have := hFlin T1 (mem_filter.mp h1').1 T2 (mem_filter.mp h2').1 hne; omega
    have hFy_ge3 : 3 ≤ Fy.card := hge3
    have hFy3 : Fy.card = 3 := by omega
    have hrem : (F \ Fy).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset (show Fy ⊆ F from filter_subset _ _), hF4, hFy3]; omega)
    obtain ⟨T4, hT4s⟩ := hrem
    obtain ⟨hT4F, hT4not⟩ := mem_sdiff.mp hT4s
    have hy_not4 : y ∉ T4 := fun h => hT4not (mem_filter.mpr ⟨hT4F, h⟩)
    obtain ⟨x4, hx4a, y4, hy4b, z4, hz4not, hT4eq⟩ := hdecomp T4 hT4F
    let Fx := Fy.filter fun T => x4 ∈ T
    have hFx_le1 : Fx.card ≤ 1 := by
      by_contra h2; push Not at h2
      obtain ⟨T1, h1, T2, h2, hne⟩ := one_lt_card.mp h2
      have hyx : y ≠ x4 := fun h => disjoint_left.mp hab (h ▸ hx4a) hyb
      have hc := card_le_card (show ({y, x4} : Blk) ⊆ T1 ∩ T2 by
        intro q hq; rcases mem_insert.mp hq with hq' | hq
        · rw [hq']; exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).2, (mem_filter.mp (mem_filter.mp h2).1).2⟩
        · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
      rw [card_pair hyx] at hc
      have := hFlin T1 (mem_filter.mp (mem_filter.mp h1).1).1 T2 (mem_filter.mp (mem_filter.mp h2).1).1 hne; omega
    have hmiss : 2 ≤ (Fy \ Fx).card := by rw [card_sdiff_of_subset (show Fx ⊆ Fy from filter_subset _ _), hFy3]; omega
    obtain ⟨T1, h1, T2, h2, hne⟩ := one_lt_card.mp (by omega : 1 < (Fy \ Fx).card)
    obtain ⟨h1y, h1nx⟩ := mem_sdiff.mp h1; obtain ⟨h2y, h2nx⟩ := mem_sdiff.mp h2
    have h1F := (mem_filter.mp h1y).1; have h2F := (mem_filter.mp h2y).1
    have hz4_in : ∀ T ∈ Fy \ Fx, z4 ∈ T := fun T hT => by
      obtain ⟨hTy, hTnx⟩ := mem_sdiff.mp hT
      have hTF := (mem_filter.mp hTy).1
      have hne4 : T ≠ T4 := fun h => hT4not (h ▸ hTy)
      obtain ⟨p, hp⟩ := hFcliq T hTF T4 hT4F hne4
      obtain ⟨hpT, hp4⟩ := mem_inter.mp hp
      rw [hT4eq, mem_insert, mem_insert, mem_singleton] at hp4
      rcases hp4 with rfl | rfl | rfl
      · exfalso; exact hTnx (mem_filter.mpr ⟨hTy, hpT⟩)
      · exfalso
        have hpy : p ≠ y := fun h => hy_not4 (hT4eq ▸ (h ▸ mem_insert_of_mem (mem_insert_self p {z4})))
        have hc := card_le_card (show ({y, p} : Blk) ⊆ T ∩ b by
          intro q hq; rcases mem_insert.mp hq with hq' | hq
          · rw [hq']; exact mem_inter.mpr ⟨(mem_filter.mp hTy).2, hyb⟩
          · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hpT, hy4b⟩)
        rw [card_pair hpy.symm] at hc; have := hFb_le T hTF; omega
      · exact hpT
    have hyz : y ≠ z4 := fun h => hz4not (mem_union_right a (h ▸ hyb))
    have hc := card_le_card (show ({y, z4} : Blk) ⊆ T1 ∩ T2 by
      intro q hq; rcases mem_insert.mp hq with hq' | hq
      · rw [hq']; exact mem_inter.mpr ⟨(mem_filter.mp h1y).2, (mem_filter.mp h2y).2⟩
      · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hz4_in T1 h1, hz4_in T2 h2⟩)
    rw [card_pair hyz] at hc; have := hFlin T1 h1F T2 h2F hne; omega
  -- By pigeonhole on a (card 3, sum deg = 4), some x1 ∈ a has deg 2!
  have hsum_a : ∑ x ∈ a, (F.filter fun T => x ∈ T).card = 4 := by
    calc ∑ x ∈ a, (F.filter fun T => x ∈ T).card
        = ∑ x ∈ a, ∑ T ∈ F, if x ∈ T then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
      _ = ∑ T ∈ F, ∑ x ∈ a, if x ∈ T then 1 else 0 := sum_comm
      _ = ∑ T ∈ F, (T ∩ a).card := sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext x; simp [and_comm]
      _ = ∑ _ ∈ F, 1 := sum_congr rfl fun T hT => le_antisymm (hFa_le T hT) (card_pos.mpr (hFa_ne T hT))
      _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, hF4]
  have hex_x1 : ∃ x1 ∈ a, (F.filter fun T => x1 ∈ T).card = 2 := by
    by_contra hno; push Not at hno
    have hle1 : ∀ x ∈ a, (F.filter fun T => x ∈ T).card ≤ 1 := fun x hx => by
      have := hdeg_a_le2 x hx; have := hno x hx; omega
    have hs := sum_le_sum hle1; rw [sum_const, smul_eq_mul, mul_one, ha3, hsum_a] at hs; omega
  obtain ⟨x1, hx1a, hx1_deg⟩ := hex_x1
  obtain ⟨T1, T2, hT12, hFx1_eq⟩ := card_eq_two.mp hx1_deg
  have hT1_in : T1 ∈ F ∧ x1 ∈ T1 := mem_filter.mp (hFx1_eq ▸ mem_insert_self T1 {T2})
  have hT2_in : T2 ∈ F ∧ x1 ∈ T2 := mem_filter.mp (hFx1_eq ▸ mem_insert_of_mem (mem_singleton_self T2))
  obtain ⟨x1', hx1'a, y1, hy1b, z1, hz1not, hT1eq⟩ := hdecomp T1 hT1_in.1
  have hx1_eq1 : x1' = x1 := by
    have h1 := hFa_le T1 hT1_in.1
    by_contra hne
    have h2 := card_le_card (show ({x1', x1} : Blk) ⊆ T1 ∩ a by
      intro q hq; rcases mem_insert.mp hq with hq' | hq
      · rw [hq']; exact mem_inter.mpr ⟨hT1eq ▸ mem_insert_self x1' {y1, z1}, hx1'a⟩
      · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hT1_in.2, hx1a⟩)
    rw [card_pair hne] at h2; omega
  rw [hx1_eq1] at hT1eq
  obtain ⟨x1'', hx1''a, y2, hy2b, z2, hz2not, hT2eq⟩ := hdecomp T2 hT2_in.1
  have hx1_eq2 : x1'' = x1 := by
    have h1 := hFa_le T2 hT2_in.1
    by_contra hne
    have h2 := card_le_card (show ({x1'', x1} : Blk) ⊆ T2 ∩ a by
      intro q hq; rcases mem_insert.mp hq with hq' | hq
      · rw [hq']; exact mem_inter.mpr ⟨hT2eq ▸ mem_insert_self x1'' {y2, z2}, hx1''a⟩
      · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hT2_in.2, hx1a⟩)
    rw [card_pair hne] at h2; omega
  rw [hx1_eq2] at hT2eq
  have hy12 : y1 ≠ y2 := fun h => by
    have hxy : x1 ≠ y1 := fun h' => disjoint_left.mp hab hx1a (h' ▸ hy1b)
    have h2 := card_le_card (show ({x1, y1} : Blk) ⊆ T1 ∩ T2 by
      intro q hq; rcases mem_insert.mp hq with hq' | hq
      · rw [hq']; exact mem_inter.mpr ⟨hT1_in.2, hT2_in.2⟩
      · rw [mem_singleton.mp hq]
        exact mem_inter.mpr ⟨hT1eq ▸ mem_insert_of_mem (mem_insert_self y1 {z1}),
          hT2eq ▸ (h ▸ mem_insert_of_mem (mem_insert_self y1 {z2}))⟩)
    rw [card_pair hxy] at h2; have := hFlin T1 hT1_in.1 T2 hT2_in.1 hT12; omega
  have hz12 : z1 ≠ z2 := fun h => by
    have hxz : x1 ≠ z1 := fun h' => hz1not (mem_union_left b (h' ▸ hx1a))
    have h2 := card_le_card (show ({x1, z1} : Blk) ⊆ T1 ∩ T2 by
      intro q hq; rcases mem_insert.mp hq with hq' | hq
      · rw [hq']; exact mem_inter.mpr ⟨hT1_in.2, hT2_in.2⟩
      · rw [mem_singleton.mp hq]
        exact mem_inter.mpr ⟨hT1eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z1)),
          hT2eq ▸ (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z1)))⟩)
    rw [card_pair hxz] at h2; have := hFlin T1 hT1_in.1 T2 hT2_in.1 hT12; omega
  -- Remaining two blocks T3, T4 in F \ {T1, T2} miss x1!
  have hrem2 : (F \ {T1, T2}).card = 2 := by
    have hsub : ({T1, T2} : Spc) ⊆ F := fun T hT => by
      rcases mem_insert.mp hT with rfl | hT; exact hT1_in.1; exact (mem_singleton.mp hT) ▸ hT2_in.1
    rw [card_sdiff_of_subset hsub, hF4, card_pair hT12]
  obtain ⟨T3, T4, hT34, hrem_eq⟩ := card_eq_two.mp hrem2
  have hT3s := mem_sdiff.mp (hrem_eq ▸ mem_insert_self T3 {T4})
  have hT4s := mem_sdiff.mp (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self T4))
  -- Any T ∈ F \ {T1, T2} misses x1, so its (y, z) MUST be (y1, z2) or (y2, z1)!
  have hrem_form : ∀ T ∈ F \ {T1, T2}, ∃ x ∈ a, x ≠ x1 ∧ (T = {x, y1, z2} ∨ T = {x, y2, z1}) := fun T hT => by
    obtain ⟨hTF, hTnot⟩ := mem_sdiff.mp hT
    have hne1 : T ≠ T1 := fun h => hTnot (h ▸ mem_insert_self T1 {T2})
    have hne2 : T ≠ T2 := fun h => hTnot (by rw [h]; exact mem_insert_of_mem (mem_singleton_self T2))
    have hx1_not : x1 ∉ T := fun hx1T => by
      have : T ∈ ({T1, T2} : Spc) := hFx1_eq ▸ mem_filter.mpr ⟨hTF, hx1T⟩
      exact hTnot this
    obtain ⟨x, hxa, y, hyb, z, hznot, hTeq⟩ := hdecomp T hTF
    have hxx1 : x ≠ x1 := fun h => hx1_not (hTeq ▸ (h ▸ mem_insert_self x1 {y, z}))
    obtain ⟨p1, hp1⟩ := hFcliq T hTF T1 hT1_in.1 hne1
    obtain ⟨p2, hp2⟩ := hFcliq T hTF T2 hT2_in.1 hne2
    have h1c : y = y1 ∨ z = z1 := by
      obtain ⟨hpT, hpT1⟩ := mem_inter.mp hp1
      rw [hTeq, mem_insert, mem_insert, mem_singleton] at hpT
      rw [hT1eq, mem_insert, mem_insert, mem_singleton] at hpT1
      rcases hpT with rfl | rfl | rfl <;> rcases hpT1 with h | h | h
      · exact absurd h hxx1
      · exact absurd (h ▸ hy1b) (disjoint_left.mp hab hxa)
      · exact absurd (mem_union_left b hxa) (h ▸ hz1not)
      · exact absurd (h ▸ hx1a) (disjoint_right.mp hab hyb)
      · exact Or.inl h
      · exact absurd (mem_union_right a hyb) (h ▸ hz1not)
      · exact absurd (mem_union_left b (h ▸ hx1a)) hznot
      · exact absurd (mem_union_right a (h ▸ hy1b)) hznot
      · exact Or.inr h
    have h2c : y = y2 ∨ z = z2 := by
      obtain ⟨hpT, hpT2⟩ := mem_inter.mp hp2
      rw [hTeq, mem_insert, mem_insert, mem_singleton] at hpT
      rw [hT2eq, mem_insert, mem_insert, mem_singleton] at hpT2
      rcases hpT with rfl | rfl | rfl <;> rcases hpT2 with h | h | h
      · exact absurd h hxx1
      · exact absurd (h ▸ hy2b) (disjoint_left.mp hab hxa)
      · exact absurd (mem_union_left b hxa) (h ▸ hz2not)
      · exact absurd (h ▸ hx1a) (disjoint_right.mp hab hyb)
      · exact Or.inl h
      · exact absurd (mem_union_right a hyb) (h ▸ hz2not)
      · exact absurd (mem_union_left b (h ▸ hx1a)) hznot
      · exact absurd (mem_union_right a (h ▸ hy2b)) hznot
      · exact Or.inr h
    rcases h1c with rfl | rfl <;> rcases h2c with h | h
    · exact absurd h hy12
    · exact ⟨x, hxa, hxx1, Or.inl (by rw [hTeq, h])⟩
    · exact ⟨x, hxa, hxx1, Or.inr (by rw [hTeq, h])⟩
    · exact absurd h hz12
  obtain ⟨x3, hx3a, hx31, h3f⟩ := hrem_form T3 (hrem_eq ▸ mem_insert_self T3 {T4})
  obtain ⟨x4, hx4a, hx41, h4f⟩ := hrem_form T4 (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self T4))
  -- T3 and T4 cannot both use y1 (deg_b y1 <= 2!) and cannot both use y2 (deg_b y2 <= 2!), so one is {x, y1, z2} and one is {x', y2, z1}!
  have hnot_both1 : ¬ (T3 = {x3, y1, z2} ∧ T4 = {x4, y1, z2}) := fun ⟨h3, h4⟩ => by
    have hy1_deg := hdeg_b_le2 y1 hy1b
    have hsub : ({T1, T3, T4} : Spc) ⊆ F.filter fun T => y1 ∈ T := by
      intro T hT; rcases mem_insert.mp hT with rfl | hT
      · exact mem_filter.mpr ⟨hT1_in.1, hT1eq ▸ mem_insert_of_mem (mem_insert_self y1 {z1})⟩
      · rcases mem_insert.mp hT with rfl | hT
        · exact mem_filter.mpr ⟨hT3s.1, h3 ▸ mem_insert_of_mem (mem_insert_self y1 {z2})⟩
        · rw [mem_singleton.mp hT]; exact mem_filter.mpr ⟨hT4s.1, h4 ▸ mem_insert_of_mem (mem_insert_self y1 {z2})⟩
    have hne13 : T1 ≠ T3 := fun h => hT3s.2 (h ▸ mem_insert_self T1 {T2})
    have hne14 : T1 ≠ T4 := fun h => hT4s.2 (h ▸ mem_insert_self T1 {T2})
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne13, hne14]), card_pair hT34] at hc; omega
  have hnot_both2 : ¬ (T3 = {x3, y2, z1} ∧ T4 = {x4, y2, z1}) := fun ⟨h3, h4⟩ => by
    have hy2_deg := hdeg_b_le2 y2 hy2b
    have hsub : ({T2, T3, T4} : Spc) ⊆ F.filter fun T => y2 ∈ T := by
      intro T hT; rcases mem_insert.mp hT with rfl | hT
      · exact mem_filter.mpr ⟨hT2_in.1, hT2eq ▸ mem_insert_of_mem (mem_insert_self y2 {z2})⟩
      · rcases mem_insert.mp hT with rfl | hT
        · exact mem_filter.mpr ⟨hT3s.1, h3 ▸ mem_insert_of_mem (mem_insert_self y2 {z1})⟩
        · rw [mem_singleton.mp hT]; exact mem_filter.mpr ⟨hT4s.1, h4 ▸ mem_insert_of_mem (mem_insert_self y2 {z1})⟩
    have hne23 : T2 ≠ T3 := fun h => hT3s.2 (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self T2))
    have hne24 : T2 ≠ T4 := fun h => hT4s.2 (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self T2))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne23, hne24]), card_pair hT34] at hc; omega
  have hF_eq : F = {T1, T2, T3, T4} := by
    ext T; simp only [mem_insert, mem_singleton]
    constructor
    · intro hTF
      by_cases h12 : T ∈ ({T1, T2} : Spc)
      · rcases mem_insert.mp h12 with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl (mem_singleton.mp h))
      · have : T ∈ F \ {T1, T2} := mem_sdiff.mpr ⟨hTF, h12⟩
        rw [hrem_eq] at this; rcases mem_insert.mp this with rfl | h
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp h)))
    · rintro (rfl | rfl | rfl | rfl); exact hT1_in.1; exact hT2_in.1; exact hT3s.1; exact hT4s.1
  have hmeet34 : ∀ (u1 u2 : Pt), u1 ∈ a → u2 ∈ a →
      (({u1, y1, z2} : Blk) ∩ ({u2, y2, z1} : Blk)).Nonempty → u1 = u2 := fun u1 u2 hu1 hu2 ⟨p, hp⟩ => by
    obtain ⟨h1, h2⟩ := mem_inter.mp hp
    rw [mem_insert, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact h
    · exact absurd (h ▸ hy2b) (disjoint_left.mp hab hu1)
    · exact absurd (mem_union_left b hu1) (h ▸ hz1not)
    · exact absurd (h ▸ hu2) (disjoint_right.mp hab hy1b)
    · exact absurd h hy12
    · exact absurd (mem_union_right a hy1b) (h ▸ hz1not)
    · exact absurd (mem_union_left b (h ▸ hu2)) hz2not
    · exact absurd (mem_union_right a (h ▸ hy2b)) hz2not
    · exact absurd h hz12.symm
  rcases h3f with h3a | h3b <;> rcases h4f with h4a | h4b
  · exact absurd ⟨h3a, h4a⟩ hnot_both1
  · have hx34 : x3 = x4 := hmeet34 x3 x4 hx3a hx4a (h3a ▸ h4b ▸ hFcliq T3 hT3s.1 T4 hT4s.1 hT34)
    refine ⟨x1, x3, y1, y2, z1, z2, hx31.symm, hy12, hz12, hx1a, hx3a, hy1b, hy2b, hz1not, hz2not, ?_⟩
    rw [hF_eq, hT1eq, hT2eq, h3a, h4b, ← hx34]
  · have hx43 : x4 = x3 := hmeet34 x4 x3 hx4a hx3a (h4a ▸ h3b ▸ hFcliq T4 hT4s.1 T3 hT3s.1 hT34.symm)
    refine ⟨x1, x4, y1, y2, z1, z2, hx41.symm, hy12, hz12, hx1a, hx4a, hy1b, hy2b, hz1not, hz2not, ?_⟩
    rw [hF_eq, hT1eq, hT2eq, h3b, h4a, ← hx43]
    ext T; simp only [mem_insert, mem_singleton]; tauto
  · exact absurd ⟨h3b, h4b⟩ hnot_both2

/-- Any block `u` hitting all 4 blocks of a Pasch configuration (on 6 distinct points)
with `≤ 1` pt in each block must contain `{x1, x2}`, `{y1, y2}`, or `{z1, z2}`. -/
private lemma pasch_transversal {x1 x2 y1 y2 z1 z2 : Pt} {a b u : Blk}
    (hab : Disjoint a b)
    (hx1a : x1 ∈ a) (hx2a : x2 ∈ a) (hy1b : y1 ∈ b) (hy2b : y2 ∈ b)
    (hz1 : z1 ∉ a ∪ b) (hz2 : z2 ∉ a ∪ b)
    (h1 : (u ∩ {x1, y1, z1}).Nonempty) (h1l : (u ∩ {x1, y1, z1}).card ≤ 1)
    (h2 : (u ∩ {x1, y2, z2}).Nonempty) (h2l : (u ∩ {x1, y2, z2}).card ≤ 1)
    (h3 : (u ∩ {x2, y1, z2}).Nonempty) (h3l : (u ∩ {x2, y1, z2}).card ≤ 1)
    (h4 : (u ∩ {x2, y2, z1}).Nonempty) (h4l : (u ∩ {x2, y2, z1}).card ≤ 1) :
    (x1 ∈ u ∧ x2 ∈ u) ∨ (y1 ∈ u ∧ y2 ∈ u) ∨ (z1 ∈ u ∧ z2 ∈ u) := by
  have hxy : ∀ x ∈ a, ∀ y ∈ b, x ≠ y := fun x hx y hy h => disjoint_left.mp hab hx (h ▸ hy)
  have hxz1 : ∀ x ∈ a, x ≠ z1 := fun x hx h => hz1 (mem_union_left b (h ▸ hx))
  have hxz2 : ∀ x ∈ a, x ≠ z2 := fun x hx h => hz2 (mem_union_left b (h ▸ hx))
  have hyz1 : ∀ y ∈ b, y ≠ z1 := fun y hy h => hz1 (mem_union_right a (h ▸ hy))
  have hyz2 : ∀ y ∈ b, y ≠ z2 := fun y hy h => hz2 (mem_union_right a (h ▸ hy))
  have hpair_le : ∀ (T : Blk) (p q : Pt), (u ∩ T).card ≤ 1 → p ≠ q → p ∈ u → q ∈ u → p ∈ T → q ∈ T → False :=
    fun T p q hl hpq hpu hqu hpT hqT => by
      have hc := card_le_card (show ({p, q} : Blk) ⊆ u ∩ T by
        intro r hr; rcases mem_insert.mp hr with r' | hr
        · rw [r']; exact mem_inter.mpr ⟨hpu, hpT⟩
        · rw [mem_singleton.mp hr]; exact mem_inter.mpr ⟨hqu, hqT⟩)
      rw [card_pair hpq] at hc; omega
  obtain ⟨p1, hp1⟩ := h1; obtain ⟨hp1u, hp1t⟩ := mem_inter.mp hp1
  obtain ⟨p2, hp2⟩ := h2; obtain ⟨hp2u, hp2t⟩ := mem_inter.mp hp2
  obtain ⟨p3, hp3⟩ := h3; obtain ⟨hp3u, hp3t⟩ := mem_inter.mp hp3
  obtain ⟨p4, hp4⟩ := h4; obtain ⟨hp4u, hp4t⟩ := mem_inter.mp hp4
  rw [mem_insert, mem_insert, mem_singleton] at hp1t hp2t hp3t hp4t
  rcases hp1t with h1e | h1e | h1e
  · rw [h1e] at hp1u
    rcases hp3t with h3e | h3e | h3e
    · rw [h3e] at hp3u; exact Or.inl ⟨hp1u, hp3u⟩
    · rw [h3e] at hp3u; exact (hpair_le {x1, y1, z1} x1 y1 h1l (hxy x1 hx1a y1 hy1b) hp1u hp3u (by simp) (by simp)).elim
    · rw [h3e] at hp3u; exact (hpair_le {x1, y2, z2} x1 z2 h2l (hxz2 x1 hx1a) hp1u hp3u (by simp) (by simp)).elim
  · rw [h1e] at hp1u
    rcases hp4t with h4e | h4e | h4e
    · rw [h4e] at hp4u; exact (hpair_le {x2, y1, z2} x2 y1 h3l (hxy x2 hx2a y1 hy1b) hp4u hp1u (by simp) (by simp)).elim
    · rw [h4e] at hp4u; exact Or.inr (Or.inl ⟨hp1u, hp4u⟩)
    · rw [h4e] at hp4u; exact (hpair_le {x1, y1, z1} y1 z1 h1l (hyz1 y1 hy1b) hp1u hp4u (by simp) (by simp)).elim
  · rw [h1e] at hp1u
    rcases hp2t with h2e | h2e | h2e
    · rw [h2e] at hp2u; exact (hpair_le {x1, y1, z1} x1 z1 h1l (hxz1 x1 hx1a) hp2u hp1u (by simp) (by simp)).elim
    · rw [h2e] at hp2u; exact (hpair_le {x2, y2, z1} y2 z1 h4l (hyz1 y2 hy2b) hp2u hp1u (by simp) (by simp)).elim
    · rw [h2e] at hp2u; exact Or.inr (Or.inr ⟨hp1u, hp2u⟩)

/-- No 5-clique of linear 3-blocks can hit two disjoint 3-blocks `a, b`. -/
private lemma no_five_clique_hitting_disjoint_pair {F : Spc} {a b : Blk}
    (hF5 : F.card = 5) (ha3 : a.card = 3) (hb3 : b.card = 3) (hab : Disjoint a b)
    (hF3 : ∀ T ∈ F, T.card = 3)
    (hFlin : ∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → (T1 ∩ T2).card ≤ 1)
    (hFcliq : ∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → (T1 ∩ T2).Nonempty)
    (hFa_ne : ∀ T ∈ F, (T ∩ a).Nonempty) (hFa_le : ∀ T ∈ F, (T ∩ a).card ≤ 1)
    (hFb_ne : ∀ T ∈ F, (T ∩ b).Nonempty) (hFb_le : ∀ T ∈ F, (T ∩ b).card ≤ 1) : False := by
  obtain ⟨u, huF⟩ : F.Nonempty := card_pos.mp (by omega)
  let F4 := F.erase u
  have hF4 : F4.card = 4 := by rw [card_erase_of_mem huF, hF5]
  obtain ⟨x1, x2, y1, y2, z1, z2, hx12, hy12, hz12, hx1a, hx2a, hy1b, hy2b, hz1, hz2, hF4eq⟩ :=
    four_clique_hitting_disjoint_pair_pasch hF4 ha3 hb3 hab
      (fun T hT => hF3 T (mem_of_mem_erase hT))
      (fun T1 h1 T2 h2 => hFlin T1 (mem_of_mem_erase h1) T2 (mem_of_mem_erase h2))
      (fun T1 h1 T2 h2 => hFcliq T1 (mem_of_mem_erase h1) T2 (mem_of_mem_erase h2))
      (fun T hT => hFa_ne T (mem_of_mem_erase hT)) (fun T hT => hFa_le T (mem_of_mem_erase hT))
      (fun T hT => hFb_ne T (mem_of_mem_erase hT)) (fun T hT => hFb_le T (mem_of_mem_erase hT))
  have hmem4 : ∀ T ∈ ({({x1, y1, z1} : Blk), {x1, y2, z2}, {x2, y1, z2}, {x2, y2, z1}} : Spc), T ∈ F ∧ u ≠ T := fun T hT => by
    have h := mem_erase.mp (hF4eq ▸ hT); exact ⟨h.2, h.1.symm⟩
  have h1 := hmem4 {x1, y1, z1} (by simp); have h2 := hmem4 {x1, y2, z2} (by simp)
  have h3 := hmem4 {x2, y1, z2} (by simp); have h4 := hmem4 {x2, y2, z1} (by simp)
  rcases pasch_transversal hab hx1a hx2a hy1b hy2b hz1 hz2
      (hFcliq u huF _ h1.1 h1.2) (hFlin u huF _ h1.1 h1.2)
      (hFcliq u huF _ h2.1 h2.2) (hFlin u huF _ h2.1 h2.2)
      (hFcliq u huF _ h3.1 h3.2) (hFlin u huF _ h3.1 h3.2)
      (hFcliq u huF _ h4.1 h4.2) (hFlin u huF _ h4.1 h4.2) with ⟨hx1u, hx2u⟩ | ⟨hy1u, hy2u⟩ | ⟨hz1u, hz2u⟩
  · have hc := card_le_card (show ({x1, x2} : Blk) ⊆ u ∩ a by
      intro q hq; rcases mem_insert.mp hq with hq' | hq
      · rw [hq']; exact mem_inter.mpr ⟨hx1u, hx1a⟩
      · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hx2u, hx2a⟩)
    rw [card_pair hx12] at hc; have := hFa_le u huF; omega
  · have hc := card_le_card (show ({y1, y2} : Blk) ⊆ u ∩ b by
      intro q hq; rcases mem_insert.mp hq with hq' | hq
      · rw [hq']; exact mem_inter.mpr ⟨hy1u, hy1b⟩
      · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hy2u, hy2b⟩)
    rw [card_pair hy12] at hc; have := hFb_le u huF; omega
  · -- z1, z2 ∈ u => u already has 2 pts outside a ∪ b, yet u must hit BOTH a AND b (disjoint!), so |u| >= 4!
    obtain ⟨pa, hpa⟩ := hFa_ne u huF; obtain ⟨pb, hpb⟩ := hFb_ne u huF
    have hpa_u := (mem_inter.mp hpa).1; have hpa_a := (mem_inter.mp hpa).2
    have hpb_u := (mem_inter.mp hpb).1; have hpb_b := (mem_inter.mp hpb).2
    have hsub : ({pa, pb, z1, z2} : Blk) ⊆ u := by
      intro q hq; rcases mem_insert.mp hq with rfl | hq; exact hpa_u
      rcases mem_insert.mp hq with rfl | hq; exact hpb_u
      rcases mem_insert.mp hq with rfl | hq; exact hz1u
      exact (mem_singleton.mp hq) ▸ hz2u
    have hab_ne : pa ≠ pb := fun h => disjoint_left.mp hab hpa_a (h ▸ hpb_b)
    have haz1 : pa ≠ z1 := fun h => hz1 (mem_union_left b (h ▸ hpa_a))
    have haz2 : pa ≠ z2 := fun h => hz2 (mem_union_left b (h ▸ hpa_a))
    have hbz1 : pb ≠ z1 := fun h => hz1 (mem_union_right a (h ▸ hpb_b))
    have hbz2 : pb ≠ z2 := fun h => hz2 (mem_union_right a (h ▸ hpb_b))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hab_ne, haz1, haz2]),
      card_insert_of_notMem (by simp [hbz1, hbz2]), card_pair hz12, hF3 u huF] at hc; omega

/-- No 4-clique `F` of linear 3-blocks can hit all 5 blocks of a set `C` containing a disjoint pair `a, b`. -/
private lemma no_four_clique_hitting_five_comp {K F C : Spc} {a b : Blk}
    (hFK : F ⊆ K) (hCK : C ⊆ K) (hFC : Disjoint F C)
    (hF4 : F.card = 4) (hC5 : C.card = 5) (haC : a ∈ C) (hbC : b ∈ C) (hab : Disjoint a b)
    (h3 : ∀ T ∈ K, T.card = 3)
    (hlin : ∀ T1 ∈ K, ∀ T2 ∈ K, T1 ≠ T2 → (T1 ∩ T2).card ≤ 1)
    (hFcliq : ∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → (T1 ∩ T2).Nonempty)
    (hmeet : ∀ T ∈ F, ∀ S ∈ C, (T ∩ S).Nonempty) : False := by
  obtain ⟨x1, x2, y1, y2, z1, z2, hx12, hy12, hz12, hx1a, hx2a, hy1b, hy2b, hz1, hz2, hFeq⟩ :=
    four_clique_hitting_disjoint_pair_pasch hF4 (h3 a (hCK haC)) (h3 b (hCK hbC)) hab
      (fun T hT => h3 T (hFK hT))
      (fun T1 h1 T2 h2 => hlin T1 (hFK h1) T2 (hFK h2))
      hFcliq
      (fun T hT => hmeet T hT a haC)
      (fun T hT => hlin T (hFK hT) a (hCK haC) (fun h => disjoint_left.mp hFC hT (h ▸ haC)))
      (fun T hT => hmeet T hT b hbC)
      (fun T hT => hlin T (hFK hT) b (hCK hbC) (fun h => disjoint_left.mp hFC hT (h ▸ hbC)))
  have hab_ne : a ≠ b := fun h => by
    have hemp := disjoint_self.mp (h.symm ▸ hab); have ha3 := h3 a (hCK haC); rw [hemp] at ha3; simp at ha3
  have hrem_ge2 : 2 ≤ (C \ {a, b}).card := by
    have hsub : ({a, b} : Spc) ⊆ C := fun T hT => by rcases mem_insert.mp hT with rfl | hT; exact haC; exact (mem_singleton.mp hT) ▸ hbC
    rw [card_sdiff_of_subset hsub, hC5, card_pair hab_ne]; omega
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (C \ {a, b}).card)
  have hz_in : ∀ u ∈ C \ {a, b}, z1 ∈ u ∧ z2 ∈ u := fun u hu => by
    obtain ⟨huC, hunot⟩ := mem_sdiff.mp hu
    have hua : u ≠ a := fun h => hunot (h ▸ mem_insert_self a {b})
    have hub : u ≠ b := fun h => hunot (by rw [h]; exact mem_insert_of_mem (mem_singleton_self b))
    have hmemF : ∀ T ∈ ({({x1, y1, z1} : Blk), {x1, y2, z2}, {x2, y1, z2}, {x2, y2, z1}} : Spc), T ∈ F := fun T hT => hFeq ▸ hT
    have hne : ∀ T ∈ F, u ≠ T := fun T hT h => disjoint_left.mp hFC hT (h ▸ huC)
    have h1 := hmemF {x1, y1, z1} (by simp); have h2 := hmemF {x1, y2, z2} (by simp)
    have h3' := hmemF {x2, y1, z2} (by simp); have h4 := hmemF {x2, y2, z1} (by simp)
    have hmeet' : ∀ T ∈ F, (u ∩ T).Nonempty := fun T hT => by rw [inter_comm]; exact hmeet T hT u huC
    rcases pasch_transversal hab hx1a hx2a hy1b hy2b hz1 hz2
        (hmeet' _ h1) (hlin u (hCK huC) _ (hFK h1) (hne _ h1))
        (hmeet' _ h2) (hlin u (hCK huC) _ (hFK h2) (hne _ h2))
        (hmeet' _ h3') (hlin u (hCK huC) _ (hFK h3') (hne _ h3'))
        (hmeet' _ h4) (hlin u (hCK huC) _ (hFK h4) (hne _ h4)) with ⟨hx1u, hx2u⟩ | ⟨hy1u, hy2u⟩ | hz
    · exfalso
      have hc := card_le_card (show ({x1, x2} : Blk) ⊆ u ∩ a by
        intro q hq; rcases mem_insert.mp hq with hq' | hq
        · rw [hq']; exact mem_inter.mpr ⟨hx1u, hx1a⟩
        · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hx2u, hx2a⟩)
      rw [card_pair hx12] at hc; have := hlin u (hCK huC) a (hCK haC) hua; omega
    · exfalso
      have hc := card_le_card (show ({y1, y2} : Blk) ⊆ u ∩ b by
        intro q hq; rcases mem_insert.mp hq with hq' | hq
        · rw [hq']; exact mem_inter.mpr ⟨hy1u, hy1b⟩
        · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hy2u, hy2b⟩)
      rw [card_pair hy12] at hc; have := hlin u (hCK huC) b (hCK hbC) hub; omega
    · exact hz
  obtain ⟨h11, h12⟩ := hz_in u1 hu1; obtain ⟨h21, h22⟩ := hz_in u2 hu2
  have hc := card_le_card (show ({z1, z2} : Blk) ⊆ u1 ∩ u2 by
    intro q hq; rcases mem_insert.mp hq with hq' | hq
    · rw [hq']; exact mem_inter.mpr ⟨h11, h21⟩
    · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨h12, h22⟩)
  rw [card_pair hz12] at hc
  have := hlin u1 (hCK (mem_sdiff.mp hu1).1) u2 (hCK (mem_sdiff.mp hu2).1) hu12; omega

/-- A 3-clique `F` plus two 3-components `C1, C2` (each with a disjoint pair), all pairwise intersecting
across `F, C1, C2`, must contain a 7-clique. -/
private lemma seven_clique_of_three_plus_two_threes {K F C1 C2 : Spc}
    (hFK : F ⊆ K) (hC1K : C1 ⊆ K) (hC2K : C2 ⊆ K)
    (hFC1 : Disjoint F C1) (hFC2 : Disjoint F C2) (hC12 : Disjoint C1 C2)
    (hF3 : F.card = 3) (hC1_3 : C1.card = 3) (hC2_3 : C2.card = 3)
    (hC1_disj : ∃ a ∈ C1, ∃ b ∈ C1, Disjoint a b)
    (hC2_disj : ∃ a ∈ C2, ∃ b ∈ C2, Disjoint a b)
    (h3 : ∀ T ∈ K, T.card = 3)
    (hlin : ∀ T1 ∈ K, ∀ T2 ∈ K, T1 ≠ T2 → (T1 ∩ T2).card ≤ 1)
    (hFcliq : ∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → (T1 ∩ T2).Nonempty)
    (hmFC1 : ∀ T ∈ F, ∀ S ∈ C1, (T ∩ S).Nonempty)
    (hmFC2 : ∀ T ∈ F, ∀ S ∈ C2, (T ∩ S).Nonempty)
    (hmC12 : ∀ S1 ∈ C1, ∀ S2 ∈ C2, (S1 ∩ S2).Nonempty) :
    ∃ Q ⊆ K, Q.card = 7 ∧ ∀ T1 ∈ Q, ∀ T2 ∈ Q, T1 ≠ T2 → (T1 ∩ T2).Nonempty := by
  -- Helper: if one 3-component (say C1) is all pairwise disjoint, then F + C2 cannot all hit C1!
  have hnot_all_disj : ∀ (X Y : Spc), X ⊆ K → Y ⊆ K → Disjoint F X → Disjoint F Y → Disjoint X Y →
      X.card = 3 → Y.card = 3 →
      (∀ T ∈ F, ∀ S ∈ X, (T ∩ S).Nonempty) → (∀ T ∈ F, ∀ S ∈ Y, (T ∩ S).Nonempty) →
      (∀ S1 ∈ X, ∀ S2 ∈ Y, (S1 ∩ S2).Nonempty) →
      (∀ S1 ∈ X, ∀ S2 ∈ X, S1 ≠ S2 → Disjoint S1 S2) →
      (∃ a ∈ Y, ∃ b ∈ Y, Disjoint a b) → False := fun X Y hXK hYK hFX hFY hXY hX3 hY3 hmFX hmFY hmXY hXall ⟨a2, ha2Y, b2, hb2Y, hab2⟩ => by
    obtain ⟨a1, b1, c1, hab1, hac1, hbc1, hXeq⟩ := card_eq_three.mp hX3
    have ha1X : a1 ∈ X := hXeq ▸ mem_insert_self a1 _
    have hb1X : b1 ∈ X := hXeq ▸ mem_insert_of_mem (mem_insert_self b1 _)
    have hc1X : c1 ∈ X := hXeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c1))
    let F4 := insert a2 F
    have ha2_notF : a2 ∉ F := fun h => disjoint_left.mp hFY h ha2Y
    have hF4_card : F4.card = 4 := by rw [card_insert_of_notMem ha2_notF, hF3]
    have hF4K : F4 ⊆ K := insert_subset (hYK ha2Y) hFK
    have hF4X : Disjoint F4 X := disjoint_insert_left.mpr ⟨fun h => disjoint_left.mp hXY h ha2Y, hFX⟩
    have hF4_cliq : ∀ T1 ∈ F4, ∀ T2 ∈ F4, T1 ≠ T2 → (T1 ∩ T2).Nonempty := fun T1 h1 T2 h2 hne => by
      rcases mem_insert.mp h1 with h1e | h1' <;> rcases mem_insert.mp h2 with h2e | h2'
      · exact absurd (h1e.trans h2e.symm) hne
      · rw [h1e, inter_comm]; exact hmFY T2 h2' a2 ha2Y
      · rw [h2e]; exact hmFY T1 h1' a2 ha2Y
      · exact hFcliq T1 h1' T2 h2' hne
    have hF4_hit : ∀ T ∈ F4, ∀ S ∈ X, (T ∩ S).Nonempty := fun T hT S hS => by
      rcases mem_insert.mp hT with hTe | hT'
      · rw [hTe, inter_comm]; exact hmXY S hS a2 ha2Y
      · exact hmFX T hT' S hS
    obtain ⟨x1, x2, y1, y2, z1, z2, hx12, hy12, hz12, hx1a, hx2a, hy1b, hy2b, hz1, hz2, hF4eq⟩ :=
      four_clique_hitting_disjoint_pair_pasch hF4_card (h3 a1 (hXK ha1X)) (h3 b1 (hXK hb1X))
        (hXall a1 ha1X b1 hb1X hab1)
        (fun T hT => h3 T (hF4K hT))
        (fun T1 h1 T2 h2 => hlin T1 (hF4K h1) T2 (hF4K h2))
        hF4_cliq
        (fun T hT => hF4_hit T hT a1 ha1X)
        (fun T hT => hlin T (hF4K hT) a1 (hXK ha1X) (fun h => disjoint_left.mp hF4X hT (h ▸ ha1X)))
        (fun T hT => hF4_hit T hT b1 hb1X)
        (fun T hT => hlin T (hF4K hT) b1 (hXK hb1X) (fun h => disjoint_left.mp hF4X hT (h ▸ hb1X)))
    -- Every T ∈ F4 hits c1 (which is disjoint from a1 and b1!), so z1 ∈ c1 and z2 ∈ c1!
    have hT_c1 : ∀ (x y z : Pt), x ∈ a1 → y ∈ b1 → ({x, y, z} : Blk) ∈ F4 → z ∈ c1 := fun x y z hxa hyb hTF => by
      obtain ⟨p, hp⟩ := hF4_hit _ hTF c1 hc1X
      obtain ⟨hpT, hpc1⟩ := mem_inter.mp hp
      rw [mem_insert, mem_insert, mem_singleton] at hpT
      rcases hpT with rfl | rfl | rfl
      · exact absurd hpc1 (disjoint_left.mp (hXall a1 ha1X c1 hc1X hac1) hxa)
      · exact absurd hpc1 (disjoint_left.mp (hXall b1 hb1X c1 hc1X hbc1) hyb)
      · exact hpc1
    have hz1c : z1 ∈ c1 := hT_c1 x1 y1 z1 hx1a hy1b (hF4eq ▸ mem_insert_self _ _)
    have hz2c : z2 ∈ c1 := hT_c1 x1 y2 z2 hx1a hy2b (hF4eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    -- Now b2 ∈ Y is disjoint from a2 ∈ F4 and hits all 3 blocks of F = F4.erase a2 AND hits a1, b1, c1!
    -- Regardless of which of the 4 Pasch blocks a2 is, the remaining 3 blocks are symmetric:
    -- Let P1, P2, P3 be the 3 other blocks. Any pt of b2 in a1/b1/c1 outside a2 is unique per block!
    have hcontra_pasch : ∀ (xa xb ya yb za zb : Pt),
        xa ∈ a1 → xb ∈ a1 → xa ≠ xb → ya ∈ b1 → yb ∈ b1 → ya ≠ yb → za ∈ c1 → zb ∈ c1 → za ≠ zb →
        a2 = {xa, ya, za} →
        ({xa, yb, zb} : Blk) ∈ F → ({xb, ya, zb} : Blk) ∈ F → ({xb, yb, za} : Blk) ∈ F → False :=
      fun xa xb ya yb za zb hxa hxb hxab hya hyb hyab hza hzb hzab ha2eq hA hB hC => by
        have hdisj_a2 : xa ∉ b2 ∧ ya ∉ b2 ∧ za ∉ b2 := by
          refine ⟨fun h => disjoint_left.mp hab2 (ha2eq ▸ mem_insert_self xa _) h,
            fun h => disjoint_left.mp hab2 (ha2eq ▸ mem_insert_of_mem (mem_insert_self ya _)) h,
            fun h => disjoint_left.mp hab2 (ha2eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self za))) h⟩
        -- b2 hits {xa, yb, zb} => yb ∈ b2 ∨ zb ∈ b2; hits {xb, ya, zb} => xb ∈ b2 ∨ zb ∈ b2; hits {xb, yb, za} => xb ∈ b2 ∨ yb ∈ b2!
        have hhit_or : ∀ (p q r : Pt), ({p, q, r} : Blk) ∈ F → p ∉ b2 → q ∈ b2 ∨ r ∈ b2 := fun p q r hTF hpnot => by
          obtain ⟨w, hw⟩ := hmFY _ hTF b2 hb2Y
          obtain ⟨hwT, hwb2⟩ := mem_inter.mp hw
          rw [mem_insert, mem_insert, mem_singleton] at hwT
          rcases hwT with rfl | rfl | rfl
          · exact absurd hwb2 hpnot
          · exact Or.inl hwb2
          · exact Or.inr hwb2
        have h1 : yb ∈ b2 ∨ zb ∈ b2 := hhit_or xa yb zb hA hdisj_a2.1
        have h2 : xb ∈ b2 ∨ zb ∈ b2 := by
          obtain ⟨w, hw⟩ := hmFY _ hB b2 hb2Y; obtain ⟨hwT, hwb2⟩ := mem_inter.mp hw
          rw [mem_insert, mem_insert, mem_singleton] at hwT
          rcases hwT with rfl | rfl | rfl; exact Or.inl hwb2; exact absurd hwb2 hdisj_a2.2.1; exact Or.inr hwb2
        have h3' : xb ∈ b2 ∨ yb ∈ b2 := by
          obtain ⟨w, hw⟩ := hmFY _ hC b2 hb2Y; obtain ⟨hwT, hwb2⟩ := mem_inter.mp hw
          rw [mem_insert, mem_insert, mem_singleton] at hwT
          rcases hwT with rfl | rfl | rfl; exact Or.inl hwb2; exact Or.inr hwb2; exact absurd hwb2 hdisj_a2.2.2
        have hxb_yb : xb ≠ yb := fun h => disjoint_left.mp (hXall a1 ha1X b1 hb1X hab1) hxb (h ▸ hyb)
        have hxb_zb : xb ≠ zb := fun h => disjoint_left.mp (hXall a1 ha1X c1 hc1X hac1) hxb (h ▸ hzb)
        have hyb_zb : yb ≠ zb := fun h => disjoint_left.mp (hXall b1 hb1X c1 hc1X hbc1) hyb (h ▸ hzb)
        have hlin_kill : ∀ (T : Blk) (p q : Pt), T ∈ F → p ≠ q → p ∈ b2 → q ∈ b2 → p ∈ T → q ∈ T → False :=
          fun T p q hTF hpq hp2 hq2 hpT hqT => by
            have hc := card_le_card (show ({p, q} : Blk) ⊆ b2 ∩ T by
              intro r hr; rcases mem_insert.mp hr with r' | hr
              · rw [r']; exact mem_inter.mpr ⟨hp2, hpT⟩
              · rw [mem_singleton.mp hr]; exact mem_inter.mpr ⟨hq2, hqT⟩)
            rw [card_pair hpq] at hc
            have hne : b2 ≠ T := fun h => disjoint_left.mp hFY hTF (h ▸ hb2Y)
            have := hlin b2 (hYK hb2Y) T (hFK hTF) hne; omega
        rcases h1 with hyb2 | hzb2
        · rcases h2 with hxb2 | hzb2
          · exact hlin_kill _ xb yb hC hxb_yb hxb2 hyb2 (by simp) (by simp)
          · exact hlin_kill _ yb zb hA hyb_zb hyb2 hzb2 (by simp) (by simp)
        · rcases h3' with hxb2 | hyb2
          · exact hlin_kill _ xb zb hB hxb_zb hxb2 hzb2 (by simp) (by simp)
          · exact hlin_kill _ yb zb hA hyb_zb hyb2 hzb2 (by simp) (by simp)
    have ha2_in4 : a2 ∈ ({({x1, y1, z1} : Blk), {x1, y2, z2}, {x2, y1, z2}, {x2, y2, z1}} : Spc) :=
      hF4eq ▸ mem_insert_self a2 F
    have hother_inF : ∀ T ∈ ({({x1, y1, z1} : Blk), {x1, y2, z2}, {x2, y1, z2}, {x2, y2, z1}} : Spc), T ≠ a2 → T ∈ F := fun T hT hne => by
      have : T ∈ F4 := hF4eq ▸ hT
      exact (mem_insert.mp this).resolve_left hne
    have hne_blk : ∀ (p1 p2 q1 q2 r1 r2 : Pt), p1 ∈ a1 → p2 ∈ a1 → q1 ∈ b1 → q2 ∈ b1 → r1 ∈ c1 → r2 ∈ c1 →
        (p1 ≠ p2 ∨ q1 ≠ q2 ∨ r1 ≠ r2) → ({p1, q1, r1} : Blk) ≠ {p2, q2, r2} := fun p1 p2 q1 q2 r1 r2 hp1 hp2 hq1 hq2 hr1 hr2 hdiff heq => by
      have hmem : ∀ s, s ∈ ({p1, q1, r1} : Blk) ↔ s ∈ ({p2, q2, r2} : Blk) := fun s => by rw [heq]
      rcases hdiff with h | h | h
      · have := (hmem p1).mp (by simp); simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h'
        · exact h h'
        · exact disjoint_left.mp (hXall a1 ha1X b1 hb1X hab1) hp1 (h' ▸ hq2)
        · exact disjoint_left.mp (hXall a1 ha1X c1 hc1X hac1) hp1 (h' ▸ hr2)
      · have := (hmem q1).mp (by simp); simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h'
        · exact disjoint_left.mp (hXall a1 ha1X b1 hb1X hab1) (h' ▸ hp2) hq1
        · exact h h'
        · exact disjoint_left.mp (hXall b1 hb1X c1 hc1X hbc1) hq1 (h' ▸ hr2)
      · have := (hmem r1).mp (by simp); simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h'
        · exact disjoint_left.mp (hXall a1 ha1X c1 hc1X hac1) (h' ▸ hp2) hr1
        · exact disjoint_left.mp (hXall b1 hb1X c1 hc1X hbc1) (h' ▸ hq2) hr1
        · exact h h'
    simp only [mem_insert, mem_singleton] at ha2_in4
    rcases ha2_in4 with ha2eq | ha2eq | ha2eq | ha2eq
    · exact hcontra_pasch x1 x2 y1 y2 z1 z2 hx1a hx2a hx12 hy1b hy2b hy12 hz1c hz2c hz12 ha2eq
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x1 x1 y2 y1 z2 z1 hx1a hx1a hy2b hy1b hz2c hz1c (Or.inr (Or.inl hy12.symm))))
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x2 x1 y1 y1 z2 z1 hx2a hx1a hy1b hy1b hz2c hz1c (Or.inl hx12.symm)))
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x2 x1 y2 y1 z1 z1 hx2a hx1a hy2b hy1b hz1c hz1c (Or.inl hx12.symm)))
    · exact hcontra_pasch x1 x2 y2 y1 z2 z1 hx1a hx2a hx12 hy2b hy1b hy12.symm hz2c hz1c hz12.symm ha2eq
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x1 x1 y1 y2 z1 z2 hx1a hx1a hy1b hy2b hz1c hz2c (Or.inr (Or.inl hy12))))
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x2 x1 y2 y2 z1 z2 hx2a hx1a hy2b hy2b hz1c hz2c (Or.inl hx12.symm)))
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x2 x1 y1 y2 z2 z2 hx2a hx1a hy1b hy2b hz2c hz2c (Or.inl hx12.symm)))
    · exact hcontra_pasch x2 x1 y1 y2 z2 z1 hx2a hx1a hx12.symm hy1b hy2b hy12 hz2c hz1c hz12.symm ha2eq
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x2 x2 y2 y1 z1 z2 hx2a hx2a hy2b hy1b hz1c hz2c (Or.inr (Or.inl hy12.symm))))
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x1 x2 y1 y1 z1 z2 hx1a hx2a hy1b hy1b hz1c hz2c (Or.inl hx12)))
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x1 x2 y2 y1 z2 z2 hx1a hx2a hy2b hy1b hz2c hz2c (Or.inl hx12)))
    · exact hcontra_pasch x2 x1 y2 y1 z1 z2 hx2a hx1a hx12.symm hy2b hy1b hy12.symm hz1c hz2c hz12 ha2eq
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x2 x2 y1 y2 z2 z1 hx2a hx2a hy1b hy2b hz2c hz1c (Or.inr (Or.inl hy12))))
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x1 x2 y2 y2 z2 z1 hx1a hx2a hy2b hy2b hz2c hz1c (Or.inl hx12)))
        (hother_inF _ (by simp) (ha2eq ▸ hne_blk x1 x2 y1 y2 z1 z1 hx1a hx2a hy1b hy2b hz1c hz1c (Or.inl hx12)))
  -- Therefore BOTH C1 and C2 contain an intersecting pair -> F ∪ {p1, q1, p2, q2} is a 7-clique!
  have hex1 : ∃ p1 ∈ C1, ∃ q1 ∈ C1, p1 ≠ q1 ∧ (p1 ∩ q1).Nonempty := by
    by_contra hno; push Not at hno
    exact hnot_all_disj C1 C2 hC1K hC2K hFC1 hFC2 hC12 hC1_3 hC2_3 hmFC1 hmFC2 hmC12
      (fun a ha b hb hne => disjoint_iff_inter_eq_empty.mpr (hno a ha b hb hne)) hC2_disj
  have hex2 : ∃ p2 ∈ C2, ∃ q2 ∈ C2, p2 ≠ q2 ∧ (p2 ∩ q2).Nonempty := by
    by_contra hno; push Not at hno
    exact hnot_all_disj C2 C1 hC2K hC1K hFC2 hFC1 hC12.symm hC2_3 hC1_3 hmFC2 hmFC1
      (fun a ha b hb => by rw [inter_comm]; exact hmC12 b hb a ha)
      (fun a ha b hb hne => disjoint_iff_inter_eq_empty.mpr (hno a ha b hb hne)) hC1_disj
  obtain ⟨p1, hp1, q1, hq1, hpq1, hmp1⟩ := hex1
  obtain ⟨p2, hp2, q2, hq2, hpq2, hmp2⟩ := hex2
  let Q := F ∪ {p1, q1} ∪ {p2, q2}
  have hsub1 : ({p1, q1} : Spc) ⊆ C1 := fun T hT => by rcases mem_insert.mp hT with rfl | hT; exact hp1; exact (mem_singleton.mp hT) ▸ hq1
  have hsub2 : ({p2, q2} : Spc) ⊆ C2 := fun T hT => by rcases mem_insert.mp hT with rfl | hT; exact hp2; exact (mem_singleton.mp hT) ▸ hq2
  have hd1 : Disjoint F {p1, q1} := hFC1.mono_right hsub1
  have hd2 : Disjoint (F ∪ {p1, q1}) {p2, q2} := disjoint_union_left.mpr ⟨hFC2.mono_right hsub2, hC12.mono hsub1 hsub2⟩
  refine ⟨Q, union_subset (union_subset hFK (hsub1.trans hC1K)) (hsub2.trans hC2K), ?_, ?_⟩
  · dsimp only [Q]; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hF3, card_pair hpq1, card_pair hpq2]
  · intro T1 h1 T2 h2 hne
    rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
    · rcases mem_union.mp h1a with h1F | h1C1 <;> rcases mem_union.mp h2a with h2F | h2C1
      · exact hFcliq T1 h1F T2 h2F hne
      · exact hmFC1 T1 h1F T2 (hsub1 h2C1)
      · rw [inter_comm]; exact hmFC1 T2 h2F T1 (hsub1 h1C1)
      · rcases mem_insert.mp h1C1 with rfl | h1' <;> rcases mem_insert.mp h2C1 with rfl | h2'
        · exact absurd rfl hne
        · rw [mem_singleton.mp h2']; exact hmp1
        · rw [mem_singleton.mp h1', inter_comm]; exact hmp1
        · exact absurd ((mem_singleton.mp h1').trans (mem_singleton.mp h2').symm) hne
    · rcases mem_union.mp h1a with h1F | h1C1
      · exact hmFC2 T1 h1F T2 (hsub2 h2b)
      · exact hmC12 T1 (hsub1 h1C1) T2 (hsub2 h2b)
    · rcases mem_union.mp h2a with h2F | h2C1
      · rw [inter_comm]; exact hmFC2 T2 h2F T1 (hsub2 h1b)
      · rw [inter_comm]; exact hmC12 T2 (hsub1 h2C1) T1 (hsub2 h1b)
    · rcases mem_insert.mp h1b with rfl | h1' <;> rcases mem_insert.mp h2b with rfl | h2'
      · exact absurd rfl hne
      · rw [mem_singleton.mp h2']; exact hmp2
      · rw [mem_singleton.mp h1', inter_comm]; exact hmp2
      · exact absurd ((mem_singleton.mp h1').trans (mem_singleton.mp h2').symm) hne


namespace Tutte12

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


private lemma ag23_four_classes {H : Space} (hH12 : H.card = 12)
    (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H) (hW9 : (H.biUnion id).card ≤ 9) :
    let W := H.biUnion id
    W.card = 9 ∧ (∀ w ∈ W, deg H w = 4) ∧
    (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∃ a ∈ H, u ∈ a ∧ v ∈ a) ∧
    ∃ P : Fin 4 → Space,
      (∀ i, P i ⊆ H) ∧ (∀ i, (P i).card = 3) ∧
      (∀ i, ∀ a ∈ P i, ∀ b ∈ P i, a ≠ b → Disjoint a b) ∧
      (∀ i, (P i).biUnion id = W) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (univ : Finset (Fin 4)).biUnion P = H := by
  intro W
  have hsum_deg : ∑ v ∈ W, deg H v = 36 := by
    have h1 : ∑ v ∈ W, deg H v = ∑ a ∈ H, a.card := by
      simp_rw [deg, card_filter, sum_comm (s := W) (t := H)]
      refine sum_congr rfl fun a ha => ?_
      have hsub : a ⊆ W := fun x hx => mem_biUnion.mpr ⟨a, ha, hx⟩
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    rw [h1, sum_congr rfl fun a ha => h3 a ha, sum_const, smul_eq_mul, hH12]
  have hdeg_le4 : ∀ w ∈ W, deg H w ≤ 4 := by
    intro w hw
    have hdisj : (H.filter fun a => w ∈ a).biUnion (fun a => a.erase w) ⊆ W.erase w := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      obtain ⟨haH, _⟩ := mem_filter.mp ha
      obtain ⟨hxw, hxa'⟩ := mem_erase.mp hxa
      exact mem_erase.mpr ⟨hxw, mem_biUnion.mpr ⟨a, haH, hxa'⟩⟩
    have hcard_bi : ((H.filter fun a => w ∈ a).biUnion (fun a => a.erase w)).card = 2 * deg H w := by
      rw [card_biUnion]
      · rw [sum_congr rfl fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1],
          sum_const, smul_eq_mul, Nat.mul_comm]
      · intro a ha b hb hab
        change Disjoint (a.erase w) (b.erase w)
        rw [disjoint_left]; intro x hxa hxb
        obtain ⟨hxw, hxa'⟩ := mem_erase.mp hxa
        obtain ⟨_, hxb'⟩ := mem_erase.mp hxb
        have hsub : ({w, x} : Block) ⊆ a ∩ b := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
          · exact mem_inter.mpr ⟨hxa', hxb'⟩
        have h2 := (card_pair (Ne.symm hxw)).symm.le.trans (card_le_card hsub)
        have h1 := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
        omega
    have hle := card_le_card hdisj
    rw [hcard_bi, card_erase_of_mem hw] at hle
    have hW9' : W.card ≤ 9 := hW9
    omega
  have hW_ge9 : 9 ≤ W.card := by
    have hle : ∑ v ∈ W, deg H v ≤ ∑ _v ∈ W, 4 := sum_le_sum hdeg_le4
    rw [hsum_deg, sum_const, smul_eq_mul] at hle; omega
  have hW_eq9 : W.card = 9 := le_antisymm hW9 hW_ge9
  have hdeg_eq4 : ∀ w ∈ W, deg H w = 4 := by
    intro w hw
    by_contra hne
    have hlt : deg H w < 4 := Nat.lt_of_le_of_ne (hdeg_le4 w hw) hne
    have hsum_lt : ∑ v ∈ W, deg H v < ∑ _v ∈ W, 4 :=
      sum_lt_sum hdeg_le4 ⟨w, hw, hlt⟩
    rw [hsum_deg, sum_const, smul_eq_mul, hW_eq9] at hsum_lt; omega
  have hcovW : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∃ a ∈ H, u ∈ a ∧ v ∈ a := by
    intro u hu v hv huv
    have hdisj : (H.filter fun a => u ∈ a).biUnion (fun a => a.erase u) = W.erase u := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
        exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_erase.mp hxa).2⟩⟩
      · rw [card_biUnion, card_erase_of_mem hu, hW_eq9]
        · rw [sum_congr rfl fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1],
            sum_const, smul_eq_mul]; change 8 ≤ deg H u * 2; rw [hdeg_eq4 u hu]
        · intro a ha b hb hab
          change Disjoint (a.erase u) (b.erase u)
          rw [disjoint_left]; intro x hxa hxb
          have hsub : ({u, x} : Block) ⊆ a ∩ b := by
            intro y hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
            · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
          have h2 := (card_pair (Ne.symm (mem_erase.mp hxa).1)).symm.le.trans (card_le_card hsub)
          have h1 := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
          omega
    have hvmem : v ∈ (H.filter fun a => u ∈ a).biUnion (fun a => a.erase u) :=
      hdisj ▸ mem_erase.mpr ⟨huv.symm, hv⟩
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hvmem
    exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, (mem_erase.mp hva).2⟩
  -- For any `a ∈ H`, the set `cls a := insert a (H.filter (Disjoint a))` has card 3,
  -- is pairwise disjoint, and covers W!
  let cls (a : Block) : Space := insert a (H.filter fun b => Disjoint a b)
  have hcls_props : ∀ a ∈ H, (cls a).card = 3 ∧
      (∀ x ∈ cls a, ∀ y ∈ cls a, x ≠ y → Disjoint x y) ∧
      (cls a).biUnion id = W := by
    intro a ha
    have hmeet : ((H.erase a).filter fun b => (a ∩ b).Nonempty).card = 9 := by
      rw [block_inter_deg_eq hlin ha]
      rw [sum_congr rfl fun v hv => show (H.filter fun b => v ∈ b).card - 1 = 3 by
        have := hdeg_eq4 v (mem_biUnion.mpr ⟨a, ha, hv⟩); change (H.filter fun b => v ∈ b).card = 4 at this; omega]
      rw [sum_const, smul_eq_mul, h3 a ha]
    have hdisj_eq : H.filter (fun b => Disjoint a b) =
        (H.erase a).filter (fun b => ¬ (a ∩ b).Nonempty) := by
      ext b; simp only [mem_filter, mem_erase, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      constructor
      · rintro ⟨hbH, hnd⟩
        refine ⟨⟨fun hba => hnd ?_, hbH⟩, hnd⟩
        subst hba; rw [inter_self]; exact card_pos.mp (by rw [h3 b ha]; decide)
      · rintro ⟨⟨_, hbH⟩, hnd⟩; exact ⟨hbH, hnd⟩
    have hdisj_card : (H.filter fun b => Disjoint a b).card = 2 := by
      have hsp := card_filter_add_card_filter_not (s := H.erase a) (p := fun b => (a ∩ b).Nonempty)
      rw [hmeet, card_erase_of_mem ha, hH12] at hsp
      rw [hdisj_eq]; omega
    have ha_not : a ∉ H.filter (fun b => Disjoint a b) := fun h => by
      have hd := (mem_filter.mp h).2
      rw [disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 a ha] at hd; omega
    have hcls3 : (cls a).card = 3 := by rw [card_insert_of_notMem ha_not, hdisj_card]
    have hpw : ∀ x ∈ cls a, ∀ y ∈ cls a, x ≠ y → Disjoint x y := by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx'
      · rcases mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact (mem_filter.mp hy').2
      · rcases mem_insert.mp hy with rfl | hy'
        · exact (mem_filter.mp hx').2.symm
        · -- Both x, y ∈ H are disjoint from a! If z ∈ x ∩ y, then z ∈ W \ a has 3 triples
          -- hitting a plus x and y -> deg H z >= 5, contradicting deg H z = 4!
          rw [disjoint_left]; intro z hzx hzy
          have hzW : z ∈ W := mem_biUnion.mpr ⟨x, (mem_filter.mp hx').1, hzx⟩
          have hza : z ∉ a := disjoint_left.mp (mem_filter.mp hx').2.symm hzx
          let pick (u : Point) (hu : u ∈ a) : Block :=
            Classical.choose (hcovW z hzW u (mem_biUnion.mpr ⟨a, ha, hu⟩) (fun h => hza (h ▸ hu)))
          have hpick_spec (u : Point) (hu : u ∈ a) :
              pick u hu ∈ H ∧ z ∈ pick u hu ∧ u ∈ pick u hu :=
            Classical.choose_spec (hcovW z hzW u (mem_biUnion.mpr ⟨a, ha, hu⟩) (fun h => hza (h ▸ hu)))
          let f : ↑a → Block := fun u => pick u.1 u.2
          have hf_inj : Function.Injective f := by
            intro u v heq
            by_contra hne
            have huv : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
            have hp := hpick_spec u.1 u.2
            have hv_in : v.1 ∈ f u := heq ▸ (hpick_spec v.1 v.2).2.2
            have hsub : ({u.1, v.1} : Block) ⊆ a ∩ f u := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_inter.mpr ⟨u.2, hp.2.2⟩
              · exact mem_inter.mpr ⟨v.2, hv_in⟩
            have h2 := (card_pair huv).symm.le.trans (card_le_card hsub)
            have hne_af : a ≠ f u := fun h => hza (h ▸ hp.2.1)
            have h1 := hlin a ha (f u) hp.1 hne_af
            omega
          have hsubH : insert x (insert y (a.attach.image f)) ⊆ H.filter (fun b => z ∈ b) := by
            intro b hb
            rcases mem_insert.mp hb with rfl | hb
            · exact mem_filter.mpr ⟨(mem_filter.mp hx').1, hzx⟩
            · rcases mem_insert.mp hb with rfl | hb
              · exact mem_filter.mpr ⟨(mem_filter.mp hy').1, hzy⟩
              · obtain ⟨u, _, rfl⟩ := mem_image.mp hb
                exact mem_filter.mpr ⟨(hpick_spec u.1 u.2).1, (hpick_spec u.1 u.2).2.1⟩
          have hx_not : x ∉ a.attach.image f := fun h => by
            obtain ⟨u, _, hu⟩ := mem_image.mp h
            exact disjoint_left.mp (mem_filter.mp hx').2 u.2 (hu ▸ (hpick_spec u.1 u.2).2.2)
          have hy_not : y ∉ a.attach.image f := fun h => by
            obtain ⟨u, _, hu⟩ := mem_image.mp h
            exact disjoint_left.mp (mem_filter.mp hy').2 u.2 (hu ▸ (hpick_spec u.1 u.2).2.2)
          have h5 : 5 ≤ deg H z := by
            have hcard := card_le_card hsubH
            rw [card_insert_of_notMem (by simp [hxy, hx_not]), card_insert_of_notMem hy_not,
              card_image_of_injective _ hf_inj, card_attach, h3 a ha] at hcard
            exact hcard
          have h4 := hdeg_eq4 z hzW
          omega
    have hcov : (cls a).biUnion id = W := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro p hp
        obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hp
        have hbH : b ∈ H := by
          rcases mem_insert.mp hb with rfl | hb'
          · exact ha
          · exact (mem_filter.mp hb').1
        exact mem_biUnion.mpr ⟨b, hbH, hpb⟩
      · rw [card_biUnion (t := id) (fun x hx y hy hxy => hpw x hx y hy hxy)]
        rw [sum_congr rfl fun b hb => by
          have hbH : b ∈ H := by
            rcases mem_insert.mp hb with rfl | hb'
            · exact ha
            · exact (mem_filter.mp hb').1
          exact h3 b hbH, sum_const, smul_eq_mul, hcls3, hW_eq9]
    exact ⟨hcls3, hpw, hcov⟩
  -- Pick one point w₀ ∈ W: the 4 triples through w₀ generate the 4 distinct parallel classes!
  obtain ⟨w₀, hw₀W⟩ := card_pos.mp (by rw [hW_eq9]; decide : 0 < W.card)
  let star := H.filter fun a => w₀ ∈ a
  have hstar4 : star.card = 4 := hdeg_eq4 w₀ hw₀W
  have eStar : Fin 4 ≃ ↑star := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hstar4])).symm
  let P : Fin 4 → Space := fun i => cls (eStar i).1
  refine ⟨hW_eq9, hdeg_eq4, hcovW, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i b hb
    rcases mem_insert.mp hb with rfl | hb'
    · exact (mem_filter.mp (eStar i).2).1
    · exact (mem_filter.mp hb').1
  · intro i; exact (hcls_props _ (mem_filter.mp (eStar i).2).1).1
  · intro i; exact (hcls_props _ (mem_filter.mp (eStar i).2).1).2.1
  · intro i; exact (hcls_props _ (mem_filter.mp (eStar i).2).1).2.2
  · intro i j hij
    rw [disjoint_left]; intro b hbi hbj
    have ha_i := (mem_filter.mp (eStar i).2)
    have ha_j := (mem_filter.mp (eStar j).2)
    have hne_ij : (eStar i).1 ≠ (eStar j).1 := fun h => hij (eStar.injective (Subtype.ext h))
    -- If b ∈ cls a_i and b ∈ cls a_j:
    -- since a_i, a_j share w₀, b cannot equal a_i (else a_i ∈ cls a_j -> disjoint from a_j, impossible!)
    have hbi' : b ≠ (eStar i).1 := fun h => by
      subst h
      rcases mem_insert.mp hbj with h1 | h2
      · exact hne_ij h1
      · exact disjoint_left.mp (mem_filter.mp h2).2 ha_j.2 ha_i.2
    have hbj' : b ≠ (eStar j).1 := fun h => by
      subst h
      rcases mem_insert.mp hbi with h1 | h2
      · exact hne_ij h1.symm
      · exact disjoint_left.mp (mem_filter.mp h2).2 ha_i.2 ha_j.2
    -- So b is disjoint from both a_i and a_j, and w₀ ∉ b; then cls b contains both a_i and a_j,
    -- so a_i and a_j must be disjoint by hcls_props b, contradicting w₀ ∈ a_i ∩ a_j!
    have hbH : b ∈ H := (mem_filter.mp ((mem_insert.mp hbi).resolve_left hbi')).1
    have hda_i : Disjoint b (eStar i).1 := (mem_filter.mp ((mem_insert.mp hbi).resolve_left hbi')).2.symm
    have hda_j : Disjoint b (eStar j).1 := (mem_filter.mp ((mem_insert.mp hbj).resolve_left hbj')).2.symm
    have hd_ij := (hcls_props b hbH).2.1 (eStar i).1
      (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ha_i.1, hda_i⟩)))
      (eStar j).1 (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ha_j.1, hda_j⟩))) hne_ij
    exact disjoint_left.mp hd_ij ha_i.2 ha_j.2
  · refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      obtain ⟨i, _, hbi⟩ := mem_biUnion.mp hb
      rcases mem_insert.mp hbi with rfl | hb'
      · exact (mem_filter.mp (eStar i).2).1
      · exact (mem_filter.mp hb').1
    · rw [card_biUnion]
      · rw [sum_congr rfl fun i _ => (hcls_props _ (mem_filter.mp (eStar i).2).1).1,
          sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hH12]
      · intro i _ j _ hij
        change Disjoint (P i) (P j)
        rw [disjoint_left]; intro b hbi hbj
        have ha_i := (mem_filter.mp (eStar i).2)
        have ha_j := (mem_filter.mp (eStar j).2)
        have hne_ij : (eStar i).1 ≠ (eStar j).1 := fun h => hij (eStar.injective (Subtype.ext h))
        have hbi' : b ≠ (eStar i).1 := fun h => by
          subst h; rcases mem_insert.mp hbj with h1 | h2
          · exact hne_ij h1
          · exact disjoint_left.mp (mem_filter.mp h2).2 ha_j.2 ha_i.2
        have hbj' : b ≠ (eStar j).1 := fun h => by
          subst h; rcases mem_insert.mp hbi with h1 | h2
          · exact hne_ij h1.symm
          · exact disjoint_left.mp (mem_filter.mp h2).2 ha_i.2 ha_j.2
        have hbH : b ∈ H := (mem_filter.mp ((mem_insert.mp hbi).resolve_left hbi')).1
        have hd_ij := (hcls_props b hbH).2.1 (eStar i).1
          (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ha_i.1, (mem_filter.mp ((mem_insert.mp hbi).resolve_left hbi')).2.symm⟩)))
          (eStar j).1 (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ha_j.1, (mem_filter.mp ((mem_insert.mp hbj).resolve_left hbj')).2.symm⟩))) hne_ij
        exact disjoint_left.mp hd_ij ha_i.2 ha_j.2


private abbrev Colorable' (K : Space) (k : ℕ) : Prop :=
  ∃ c : ↑K → Fin k, ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B


private lemma color_of_extend {R H : Space} (_hHR : H ⊆ R) {k m : ℕ}
    (hc : Colorable' H k) (hkm : k + (R \ H).card ≤ m) : Colorable' R m := by
  obtain ⟨c, hc⟩ := hc
  let e : ↑(R \ H) ≃ Fin (R \ H).card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let col : ↑R → Fin m := fun a =>
    if ha : a.1 ∈ H then ⟨(c ⟨a.1, ha⟩).1, by have := (c ⟨a.1, ha⟩).2; omega⟩
    else ⟨k + (e ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩).1, by have := (e ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩).2; omega⟩
  refine ⟨col, fun A B hne hmeet heq => ?_⟩
  have hv := congrArg Fin.val heq
  dsimp only [col] at hv
  by_cases hA : A.1 ∈ H <;> by_cases hB : B.1 ∈ H
  · simp only [dif_pos hA, dif_pos hB] at hv
    exact hc ⟨A.1, hA⟩ ⟨B.1, hB⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext hv)
  · simp only [dif_pos hA, dif_neg hB] at hv
    have := (c ⟨A.1, hA⟩).2; omega
  · simp only [dif_neg hA, dif_pos hB] at hv
    have := (c ⟨B.1, hB⟩).2; omega
  · simp only [dif_neg hA, dif_neg hB] at hv
    have hidx : e ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩ = e ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩ := Fin.ext (by omega)
    exact hne (Subtype.ext (Subtype.mk.inj (e.injective hidx)))


private lemma no_two_singletons_ge10 {H : Space} (hH10 : 10 ≤ H.card)
    (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    {b1 b2 : Block} (hb1 : b1 ∈ H) (hb2 : b2 ∈ H) (h12 : b1 ≠ b2)
    (hm1 : ∀ a ∈ H.erase b1, (b1 ∩ a).Nonempty)
    (hm2 : ∀ a ∈ H.erase b2, (b2 ∩ a).Nonempty) : False := by
  obtain ⟨v, hv⟩ := hm1 b2 (mem_erase.mpr ⟨h12.symm, hb2⟩)
  have hvb1 := (mem_inter.mp hv).1; have hvb2 := (mem_inter.mp hv).2
  have h1 : (b1 ∩ b2).card = 1 := by
    have hge : 1 ≤ (b1 ∩ b2).card := card_pos.mpr ⟨v, hv⟩
    have hle := hlin b1 hb1 b2 hb2 h12
    omega
  have hdeg_le3 : ∀ u ∈ b1.erase v, deg H u ≤ 3 := by
    intro u hu
    have huv : u ≠ v := (mem_erase.mp hu).1
    have hub1 : u ∈ b1 := (mem_erase.mp hu).2
    have hub2 : u ∉ b2 := fun h => by
      have hsub : ({u, v} : Block) ⊆ b1 ∩ b2 :=
        insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hub1, h⟩, singleton_subset_iff.mpr hv⟩
      have := card_le_card hsub; rw [card_pair huv, h1] at this; omega
    let Su := H.filter fun a => u ∈ a
    have hpick : ∀ a ∈ Su, ∃ w ∈ b2, w ∈ a := fun a ha => by
      have haH := (mem_filter.mp ha).1; have hua := (mem_filter.mp ha).2
      have hne : a ≠ b2 := fun h => hub2 (h ▸ hua)
      obtain ⟨w, hw⟩ := hm2 a (mem_erase.mpr ⟨hne, haH⟩)
      exact ⟨w, (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩
    choose g hg using hpick
    let fn : Su → b2 := fun a => ⟨g a.1 a.2, (hg a.1 a.2).1⟩
    have hfn : Function.Injective fn := fun a1 a2 heq => by
      apply Subtype.ext
      have hgx : g a1.1 a1.2 = g a2.1 a2.2 := congrArg Subtype.val heq
      have hne : g a1.1 a1.2 ≠ u := fun h => hub2 (h ▸ (hg a1.1 a1.2).1)
      exact pair_eq_block hlin hne (mem_filter.mp a1.2).1 (mem_filter.mp a2.2).1
        (hg a1.1 a1.2).2 (mem_filter.mp a1.2).2 (hgx ▸ (hg a2.1 a2.2).2) (mem_filter.mp a2.2).2
    have hle := Fintype.card_le_of_injective fn hfn
    simpa only [Fintype.card_coe, h3 b2 hb2] using hle
  have hdeg5 : deg H v ≤ 5 := by
    have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (h3 a ha).ge) hlin v
    change deg H v * 2 ≤ 11 at this; omega
  have hcount := block_inter_deg_eq hlin hb1
  rw [filter_true_of_mem hm1, card_erase_of_mem hb1, ← insert_erase hvb1,
    sum_insert (notMem_erase v b1)] at hcount
  have hsum_er : ∑ u ∈ b1.erase v, ((H.filter fun a => u ∈ a).card - 1) ≤ 4 := by
    calc ∑ u ∈ b1.erase v, ((H.filter fun a => u ∈ a).card - 1) ≤ ∑ _u ∈ b1.erase v, 2 :=
          sum_le_sum fun u hu => by have := hdeg_le3 u hu; change deg H u - 1 ≤ 2; omega
      _ = 4 := by simp [card_erase_of_mem hvb1, h3 b1 hb1]
  change (H.filter fun a => v ∈ a).card ≤ 5 at hdeg5
  omega

/-- Shared helper: if `C` (`|C| = 3`, containing disjoint `a, b`) meets every triple of `Out`
(`|Out| ≥ 7`), and either `8 ≤ |Out|` or `∀ z ∈ a ∪ b, deg H z ≤ 4`, then the 3rd triple
`u ∈ C \ {a, b}` is disjoint from both `a` and `b`. -/

private lemma three_comp_disjoint {H C Out : Space} {a b u : Block}
    (h3 : ∀ x ∈ H, x.card = 3) (hlin : Linear H)
    (hCH : C ⊆ H) (hOH : Out ⊆ H) (hCO : Disjoint C Out)
    (hCeq : C = {a, b, u}) (hab : Disjoint a b) (hua : u ≠ a) (hub : u ≠ b)
    (hmeet : ∀ x ∈ C, ∀ y ∈ Out, (x ∩ y).Nonempty)
    (hOut7 : 7 ≤ Out.card)
    (hcond : 8 ≤ Out.card ∨ ∀ z ∈ a ∪ b, deg H z ≤ 4) :
    Disjoint u a ∧ Disjoint u b := by
  have haC : a ∈ C := hCeq ▸ by simp
  have hbC : b ∈ C := hCeq ▸ by simp
  have huC : u ∈ C := hCeq ▸ by simp
  have haH := hCH haC; have hbH := hCH hbC; have huH := hCH huC
  have ha3 := h3 a haH; have hb3 := h3 b hbH; have hu3 := h3 u huH
  have hdeg_a_le3 : ∀ x ∈ a, (Out.filter fun t => x ∈ t).card ≤ 3 := fun x hx => by
    let S := Out.filter fun t => x ∈ t
    have hpick : ∀ t ∈ S, ∃ y ∈ b, y ∈ t := fun t ht => by
      obtain ⟨y, hy⟩ := hmeet b hbC t (mem_filter.mp ht).1
      exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
    choose g hg using hpick
    let fn : S → b := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
    have hfn : Function.Injective fn := fun t1 t2 heq => by
      apply Subtype.ext
      have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
      have hne : g t1.1 t1.2 ≠ x := fun h => disjoint_left.mp hab hx (h ▸ (hg t1.1 t1.2).1)
      exact pair_eq_block hlin hne (hOH (mem_filter.mp t1.2).1) (hOH (mem_filter.mp t2.2).1)
        (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
    simpa only [Fintype.card_coe, hb3] using Fintype.card_le_of_injective fn hfn
  have hdeg_b_le3 : ∀ y ∈ b, (Out.filter fun t => y ∈ t).card ≤ 3 := fun y hy => by
    let S := Out.filter fun t => y ∈ t
    have hpick : ∀ t ∈ S, ∃ x ∈ a, x ∈ t := fun t ht => by
      obtain ⟨x, hx⟩ := hmeet a haC t (mem_filter.mp ht).1
      exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
    choose g hg using hpick
    let fn : S → a := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
    have hfn : Function.Injective fn := fun t1 t2 heq => by
      apply Subtype.ext
      have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
      have hne : g t1.1 t1.2 ≠ y := fun h => disjoint_left.mp hab (h ▸ (hg t1.1 t1.2).1) hy
      exact pair_eq_block hlin hne (hOH (mem_filter.mp t1.2).1) (hOH (mem_filter.mp t2.2).1)
        (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
    simpa only [Fintype.card_coe, ha3] using Fintype.card_le_of_injective fn hfn
  have hdeg_avoid_a : ∀ w, w ∉ a → ∀ x ∈ a, (Out.filter fun t => w ∈ t ∧ x ∉ t).card ≤ 2 := by
    intro w hwa x hxa
    let S := Out.filter fun t => w ∈ t ∧ x ∉ t
    have hpick : ∀ t ∈ S, ∃ x' ∈ a.erase x, x' ∈ t := fun t ht => by
      obtain ⟨x', hx'⟩ := hmeet a haC t (mem_filter.mp ht).1
      exact ⟨x', mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ (mem_inter.mp hx').2), (mem_inter.mp hx').1⟩,
        (mem_inter.mp hx').2⟩
    choose g hg using hpick
    let fn : S → ↑(a.erase x) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
    have hfn : Function.Injective fn := fun t1 t2 heq => by
      apply Subtype.ext
      have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
      have hne : g t1.1 t1.2 ≠ w := fun h => hwa (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
      exact pair_eq_block hlin hne (hOH (mem_filter.mp t1.2).1) (hOH (mem_filter.mp t2.2).1)
        (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
    have hle := Fintype.card_le_of_injective fn hfn
    simpa only [Fintype.card_coe, card_erase_of_mem hxa, ha3] using hle
  have hdeg_avoid_b : ∀ w, w ∉ b → ∀ y ∈ b, (Out.filter fun t => w ∈ t ∧ y ∉ t).card ≤ 2 := by
    intro w hwb y hyb
    let S := Out.filter fun t => w ∈ t ∧ y ∉ t
    have hpick : ∀ t ∈ S, ∃ y' ∈ b.erase y, y' ∈ t := fun t ht => by
      obtain ⟨y', hy'⟩ := hmeet b hbC t (mem_filter.mp ht).1
      exact ⟨y', mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ (mem_inter.mp hy').2), (mem_inter.mp hy').1⟩,
        (mem_inter.mp hy').2⟩
    choose g hg using hpick
    let fn : S → ↑(b.erase y) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
    have hfn : Function.Injective fn := fun t1 t2 heq => by
      apply Subtype.ext
      have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
      have hne : g t1.1 t1.2 ≠ w := fun h => hwb (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
      exact pair_eq_block hlin hne (hOH (mem_filter.mp t1.2).1) (hOH (mem_filter.mp t2.2).1)
        (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
    have hle := Fintype.card_le_of_injective fn hfn
    simpa only [Fintype.card_coe, card_erase_of_mem hyb, hb3] using hle
  -- First rule out u meeting BOTH a and b
  have hnot_both : ¬ ((u ∩ a).Nonempty ∧ (u ∩ b).Nonempty) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hxu := (mem_inter.mp hx).1; have hxa := (mem_inter.mp hx).2
    have hyu := (mem_inter.mp hy).1; have hyb := (mem_inter.mp hy).2
    have hxy : x ≠ y := fun h => disjoint_left.mp hab hxa (h ▸ hyb)
    have hno_xy : ∀ t ∈ Out, ¬ (x ∈ t ∧ y ∈ t) := fun t ht ⟨hxt, hyt⟩ =>
      disjoint_left.mp hCO huC ((pair_eq_block hlin hxy huH (hOH ht) hxu hyu hxt hyt) ▸ ht)
    have hx2 : (Out.filter fun t => x ∈ t).card ≤ 2 := by
      have hsub : Out.filter (fun t => x ∈ t) ⊆ Out.filter (fun t => x ∈ t ∧ y ∉ t) := fun t ht =>
        mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, fun hyt => hno_xy t (mem_filter.mp ht).1 ⟨(mem_filter.mp ht).2, hyt⟩⟩
      exact (card_le_card hsub).trans (hdeg_avoid_b x (fun h => disjoint_left.mp hab hxa h) y hyb)
    have hy2 : (Out.filter fun t => y ∈ t).card ≤ 2 := by
      have hsub : Out.filter (fun t => y ∈ t) ⊆ Out.filter (fun t => y ∈ t ∧ x ∉ t) := fun t ht =>
        mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, fun hxt => hno_xy t (mem_filter.mp ht).1 ⟨hxt, (mem_filter.mp ht).2⟩⟩
      exact (card_le_card hsub).trans (hdeg_avoid_a y (fun h => disjoint_left.mp hab h hyb) x hxa)
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyu⟩), card_erase_of_mem hxu, hu3] : ((u.erase x).erase y).card = 1)
    have hwu : w ∈ u := mem_of_mem_erase (mem_of_mem_erase (hw_eq ▸ mem_singleton_self _))
    have hwx : w ≠ x := (mem_erase.mp (mem_of_mem_erase (hw_eq ▸ mem_singleton_self _))).1
    have hwy : w ≠ y := (mem_erase.mp (hw_eq ▸ mem_singleton_self _)).1
    have hwa : w ∉ a := fun h => by
      have := hlin u huH a haH hua
      have hsub2 : ({x, w} : Block) ⊆ u ∩ a := insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr (mem_inter.mpr ⟨hwu, h⟩)⟩
      have := card_le_card hsub2; rw [card_pair hwx.symm] at this; omega
    have hw2 := hdeg_avoid_a w hwa x hxa
    have hueq : u = {x, y, w} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      · rw [hu3, card_insert_of_notMem (by simp [hxy, hwx.symm]), card_insert_of_notMem (by simp [hwy.symm]), card_singleton]
    have hcov : Out ⊆ (Out.filter fun t => x ∈ t) ∪ (Out.filter fun t => y ∈ t) ∪ (Out.filter fun t => w ∈ t ∧ x ∉ t) := by
      intro t ht
      by_cases hxt : x ∈ t
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, hxt⟩))
      · obtain ⟨v, hv⟩ := hmeet u huC t ht
        have hvu : v ∈ ({x, y, w} : Block) := hueq ▸ (mem_inter.mp hv).1
        have hvt := (mem_inter.mp hv).2
        simp only [mem_insert, mem_singleton] at hvu
        rcases hvu with rfl | rfl | rfl
        · exact (hxt hvt).elim
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, hvt⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨ht, hvt, hxt⟩)
    have hle := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  constructor
  · rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro ⟨z, hz⟩
    have hzu := (mem_inter.mp hz).1; have hza := (mem_inter.mp hz).2
    have hsub : Out ⊆ (Out.filter fun t => z ∈ t) ∪ (u.erase z).biUnion (fun w => Out.filter fun t => w ∈ t ∧ z ∉ t) := by
      intro t ht
      by_cases hzt : z ∈ t
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, hzt⟩)
      · obtain ⟨w, hw⟩ := hmeet u huC t ht
        exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨fun h => hzt (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩,
          mem_filter.mpr ⟨ht, (mem_inter.mp hw).2, hzt⟩⟩)
    have hbi : ((u.erase z).biUnion (fun w => Out.filter fun t => w ∈ t ∧ z ∉ t)).card ≤ 4 := by
      refine card_biUnion_le.trans ?_
      calc ∑ w ∈ u.erase z, (Out.filter fun t => w ∈ t ∧ z ∉ t).card
          ≤ ∑ _w ∈ u.erase z, 2 := sum_le_sum fun w hw => by
            have hwa : w ∉ a := fun h => by
              have := hlin u huH a haH hua
              have hsub2 : ({z, w} : Block) ⊆ u ∩ a := insert_subset_iff.mpr ⟨hz, singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw).2, h⟩)⟩
              have := card_le_card hsub2; rw [card_pair (mem_erase.mp hw).1.symm] at this; omega
            exact hdeg_avoid_a w hwa z hza
        _ = 4 := by simp [card_erase_of_mem hzu, hu3]
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rcases hcond with h8 | hdeg4
    · have := hdeg_a_le3 z hza; omega
    · have h4 := hdeg4 z (mem_union_left _ hza)
      have h2C : 2 ≤ (C.filter fun t => z ∈ t).card := by
        have hsub2 : ({a, u} : Space) ⊆ C.filter fun t => z ∈ t :=
          insert_subset_iff.mpr ⟨mem_filter.mpr ⟨haC, hza⟩, singleton_subset_iff.mpr (mem_filter.mpr ⟨huC, hzu⟩)⟩
        have := card_le_card hsub2; rwa [card_pair hua.symm] at this
      have hdisjF : Disjoint (C.filter fun t => z ∈ t) (Out.filter fun t => z ∈ t) :=
        disjoint_left.mpr fun t h1 h2 => disjoint_left.mp hCO (mem_filter.mp h1).1 (mem_filter.mp h2).1
      have hsubH : (C.filter fun t => z ∈ t) ∪ (Out.filter fun t => z ∈ t) ⊆ H.filter fun t => z ∈ t :=
        union_subset (filter_subset_filter _ hCH) (filter_subset_filter _ hOH)
      have hsum4 := card_le_card hsubH; rw [card_union_of_disjoint hdisjF] at hsum4
      change _ + _ ≤ deg H z at hsum4; omega
  · rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro ⟨z, hz⟩
    have hzu := (mem_inter.mp hz).1; have hzb := (mem_inter.mp hz).2
    have hsub : Out ⊆ (Out.filter fun t => z ∈ t) ∪ (u.erase z).biUnion (fun w => Out.filter fun t => w ∈ t ∧ z ∉ t) := by
      intro t ht
      by_cases hzt : z ∈ t
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, hzt⟩)
      · obtain ⟨w, hw⟩ := hmeet u huC t ht
        exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨fun h => hzt (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩,
          mem_filter.mpr ⟨ht, (mem_inter.mp hw).2, hzt⟩⟩)
    have hbi : ((u.erase z).biUnion (fun w => Out.filter fun t => w ∈ t ∧ z ∉ t)).card ≤ 4 := by
      refine card_biUnion_le.trans ?_
      calc ∑ w ∈ u.erase z, (Out.filter fun t => w ∈ t ∧ z ∉ t).card
          ≤ ∑ _w ∈ u.erase z, 2 := sum_le_sum fun w hw => by
            have hwb : w ∉ b := fun h => by
              have := hlin u huH b hbH hub
              have hsub2 : ({z, w} : Block) ⊆ u ∩ b := insert_subset_iff.mpr ⟨hz, singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw).2, h⟩)⟩
              have := card_le_card hsub2; rw [card_pair (mem_erase.mp hw).1.symm] at this; omega
            exact hdeg_avoid_b w hwb z hzb
        _ = 4 := by simp [card_erase_of_mem hzu, hu3]
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rcases hcond with h8 | hdeg4
    · have := hdeg_b_le3 z hzb; omega
    · have h4 := hdeg4 z (mem_union_right _ hzb)
      have h2C : 2 ≤ (C.filter fun t => z ∈ t).card := by
        have hsub2 : ({b, u} : Space) ⊆ C.filter fun t => z ∈ t :=
          insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hbC, hzb⟩, singleton_subset_iff.mpr (mem_filter.mpr ⟨huC, hzu⟩)⟩
        have := card_le_card hsub2; rwa [card_pair hub.symm] at this
      have hdisjF : Disjoint (C.filter fun t => z ∈ t) (Out.filter fun t => z ∈ t) :=
        disjoint_left.mpr fun t h1 h2 => disjoint_left.mp hCO (mem_filter.mp h1).1 (mem_filter.mp h2).1
      have hsubH : (C.filter fun t => z ∈ t) ∪ (Out.filter fun t => z ∈ t) ⊆ H.filter fun t => z ∈ t :=
        union_subset (filter_subset_filter _ hCH) (filter_subset_filter _ hOH)
      have hsum4 := card_le_card hsubH; rw [card_union_of_disjoint hdisjF] at hsum4
      change _ + _ ≤ deg H z at hsum4; omega


/-- Wrapper around `three_comp_disjoint`: extracts the 3rd triple `u ∈ C` disjoint from `a, b`. -/
private lemma three_comp_exists_third {H C Out : Space} {a b : Block}
    (hCH : C ⊆ H) (hOH : Out ⊆ H) (hCO : Disjoint C Out)
    (h3 : ∀ x ∈ H, x.card = 3) (hlin : Linear H)
    (hC3 : C.card = 3) (hOut7 : 7 ≤ Out.card)
    (hcond : 8 ≤ Out.card ∨ ∀ z ∈ a ∪ b, deg H z ≤ 4)
    (hmeet : ∀ x ∈ C, ∀ y ∈ Out, (x ∩ y).Nonempty)
    (ha : a ∈ C) (hb : b ∈ C) (hab : Disjoint a b) :
    ∃ u ∈ C, u ≠ a ∧ u ≠ b ∧ Disjoint u a ∧ Disjoint u b := by
  have hneab : a ≠ b := fun h => by
    rw [h, disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 b (hCH hb)] at hab; omega
  have hcard1 : ((C.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hneab.symm, hb⟩), card_erase_of_mem ha, hC3]
  obtain ⟨u, hu_eq⟩ := card_eq_one.mp hcard1
  have hu_mem : u ∈ (C.erase a).erase b := hu_eq ▸ mem_singleton_self _
  have hub : u ≠ b := (mem_erase.mp hu_mem).1
  have hua : u ≠ a := (mem_erase.mp (mem_of_mem_erase hu_mem)).1
  have huC : u ∈ C := mem_of_mem_erase (mem_of_mem_erase hu_mem)
  have hCeq : C = {a, b, u} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hC3, card_insert_of_notMem (by simp [hneab, hua.symm]), card_insert_of_notMem (by simp [hub.symm]), card_singleton]
  have hdu := three_comp_disjoint h3 hlin hCH hOH hCO hCeq hab hua hub hmeet hOut7 hcond
  exact ⟨u, huC, hua, hub, hdu.1, hdu.2⟩


/-- Case `|H| = 10` with partition `[1, 3, 3, 3]`: `H` is 4-colorable. -/
private lemma color4_m10_1333 {H C0 C1 C2 C3 : Space}
    (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hC0 : C0.card = 1) (hC1 : C1.card = 3) (hC2 : C2.card = 3) (hC3 : C3.card = 3)
    (h1_disj : ∃ a ∈ C1, ∃ b ∈ C1, Disjoint a b)
    (h2_disj : ∃ a ∈ C2, ∃ b ∈ C2, Disjoint a b)
    (h3_disj : ∃ a ∈ C3, ∃ b ∈ C3, Disjoint a b)
    (hd01 : Disjoint C0 C1) (hd02 : Disjoint C0 C2) (hd03 : Disjoint C0 C3)
    (hd12 : Disjoint C1 C2) (hd13 : Disjoint C1 C3) (hd23 : Disjoint C2 C3)
    (hcov : C0 ∪ C1 ∪ C2 ∪ C3 = H)
    (hm01 : ∀ a ∈ C0, ∀ b ∈ C1, (a ∩ b).Nonempty)
    (hm02 : ∀ a ∈ C0, ∀ b ∈ C2, (a ∩ b).Nonempty)
    (hm03 : ∀ a ∈ C0, ∀ b ∈ C3, (a ∩ b).Nonempty)
    (hm12 : ∀ a ∈ C1, ∀ b ∈ C2, (a ∩ b).Nonempty)
    (hm13 : ∀ a ∈ C1, ∀ b ∈ C3, (a ∩ b).Nonempty)
    (hm23 : ∀ a ∈ C2, ∀ b ∈ C3, (a ∩ b).Nonempty) :
    Colorable' H 4 ∧
    (∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → Disjoint a b) ∧
    (∀ a ∈ C2, ∀ b ∈ C2, a ≠ b → Disjoint a b) ∧
    (∀ a ∈ C3, ∀ b ∈ C3, a ≠ b → Disjoint a b) := by
  have hsub0 : C0 ⊆ H := fun a ha => hcov ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ ha))
  have hsub1 : C1 ⊆ H := fun a ha => hcov ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ ha))
  have hsub2 : C2 ⊆ H := fun a ha => hcov ▸ mem_union_left _ (mem_union_right _ ha)
  have hsub3 : C3 ⊆ H := fun a ha => hcov ▸ mem_union_right _ ha
  -- First show ∀ z, deg H z ≤ 4
  have hdeg4 : ∀ z : Point, deg H z ≤ 4 := by
    intro z
    by_contra! hge5
    have hle5 : deg H z ≤ 5 := by
      have h := E19H4R1Analytic.deg_le_of_subset h3 hlin (fun _ _ _ _ => mem_univ _) z (mem_univ z)
      rw [card_univ, Fintype.card_fin] at h; change 2 * deg H z ≤ 11 at h; omega
    have hsum : (C0.filter fun a => z ∈ a).card + (C1.filter fun a => z ∈ a).card +
        (C2.filter fun a => z ∈ a).card + (C3.filter fun a => z ∈ a).card = deg H z := by
      have f01 : Disjoint (C0.filter fun a => z ∈ a) (C1.filter fun a => z ∈ a) :=
        disjoint_left.mpr fun a h1 h2 => disjoint_left.mp hd01 (mem_filter.mp h1).1 (mem_filter.mp h2).1
      have f012 : Disjoint ((C0.filter fun a => z ∈ a) ∪ (C1.filter fun a => z ∈ a)) (C2.filter fun a => z ∈ a) :=
        disjoint_left.mpr fun a h1 h2 => by
          rcases mem_union.mp h1 with h | h
          · exact disjoint_left.mp hd02 (mem_filter.mp h).1 (mem_filter.mp h2).1
          · exact disjoint_left.mp hd12 (mem_filter.mp h).1 (mem_filter.mp h2).1
      have f0123 : Disjoint (((C0.filter fun a => z ∈ a) ∪ (C1.filter fun a => z ∈ a)) ∪ (C2.filter fun a => z ∈ a))
          (C3.filter fun a => z ∈ a) :=
        disjoint_left.mpr fun a h1 h2 => by
          rcases mem_union.mp h1 with h | h
          · rcases mem_union.mp h with h | h
            · exact disjoint_left.mp hd03 (mem_filter.mp h).1 (mem_filter.mp h2).1
            · exact disjoint_left.mp hd13 (mem_filter.mp h).1 (mem_filter.mp h2).1
          · exact disjoint_left.mp hd23 (mem_filter.mp h).1 (mem_filter.mp h2).1
      rw [← card_union_of_disjoint f01, ← card_union_of_disjoint f012, ← card_union_of_disjoint f0123,
        ← filter_union, ← filter_union, ← filter_union, hcov]
    have hcontra_comp : ∀ (Ci : Space), Ci ⊆ H → Ci.card = 3 → (Ci.filter fun a => z ∈ a).card ≤ 1 →
        (∀ a ∈ Ci, ∀ b ∈ H \ Ci, (a ∩ b).Nonempty) → False := by
      intro Ci hCiH hCi3 hCi_le1 hmeet_out
      obtain ⟨r, hr⟩ := card_pos.mp (by
        rw [card_sdiff_of_subset (filter_subset _ _), hCi3]; omega : 0 < (Ci \ Ci.filter fun a => z ∈ a).card)
      have hrCi := (mem_sdiff.mp hr).1
      have hzr : z ∉ r := fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨hrCi, h⟩)
      let OutZ := (H \ Ci).filter fun b => z ∈ b
      have hOutZ_ge4 : 4 ≤ OutZ.card := by
        have hdisj : Disjoint (Ci.filter fun a => z ∈ a) OutZ :=
          disjoint_left.mpr fun a h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
        have hun : (Ci.filter fun a => z ∈ a) ∪ OutZ = H.filter fun a => z ∈ a := by
          ext a; simp only [OutZ, mem_union, mem_filter, mem_sdiff]
          constructor
          · rintro (⟨ha, hz⟩ | ⟨⟨ha, _⟩, hz⟩)
            · exact ⟨hCiH ha, hz⟩
            · exact ⟨ha, hz⟩
          · rintro ⟨ha, hz⟩
            by_cases h : a ∈ Ci
            · exact Or.inl ⟨h, hz⟩
            · exact Or.inr ⟨⟨ha, h⟩, hz⟩
        have hc := card_union_of_disjoint hdisj
        rw [hun] at hc; change deg H z = _ at hc; omega
      have hpick : ∀ b ∈ OutZ, ∃ v ∈ r, v ∈ b := fun b hb => by
        obtain ⟨v, hv⟩ := hmeet_out r hrCi b (mem_filter.mp hb).1
        exact ⟨v, (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
      choose g hg using hpick
      let fn : OutZ → ↑r := fun b => ⟨g b.1 b.2, (hg b.1 b.2).1⟩
      have hfn : Function.Injective fn := fun b1 b2 heq => by
        apply Subtype.ext
        have hgx : g b1.1 b1.2 = g b2.1 b2.2 := congrArg Subtype.val heq
        have hne : g b1.1 b1.2 ≠ z := fun h => hzr (h ▸ (hg b1.1 b1.2).1)
        exact pair_eq_block hlin hne (mem_sdiff.mp (mem_filter.mp b1.2).1).1 (mem_sdiff.mp (mem_filter.mp b2.2).1).1
          (hg b1.1 b1.2).2 (mem_filter.mp b1.2).2 (hgx ▸ (hg b2.1 b2.2).2) (mem_filter.mp b2.2).2
      have hle := Fintype.card_le_of_injective fn hfn
      simp only [Fintype.card_coe, h3 r (hCiH hrCi)] at hle; omega
    by_cases h1 : (C1.filter fun a => z ∈ a).card ≤ 1
    · exact hcontra_comp C1 hsub1 hC1 h1 fun a ha b hb => by
        obtain ⟨hbH, hbnot⟩ := mem_sdiff.mp hb
        rw [← hcov] at hbH
        rcases mem_union.mp hbH with h012 | hb3
        · rcases mem_union.mp h012 with h01 | hb2
          · rcases mem_union.mp h01 with hb0 | hb1
            · rw [inter_comm]; exact hm01 b hb0 a ha
            · exact (hbnot hb1).elim
          · exact hm12 a ha b hb2
        · exact hm13 a ha b hb3
    · by_cases h2 : (C2.filter fun a => z ∈ a).card ≤ 1
      · exact hcontra_comp C2 hsub2 hC2 h2 fun a ha b hb => by
          obtain ⟨hbH, hbnot⟩ := mem_sdiff.mp hb
          rw [← hcov] at hbH
          rcases mem_union.mp hbH with h012 | hb3
          · rcases mem_union.mp h012 with h01 | hb2
            · rcases mem_union.mp h01 with hb0 | hb1
              · rw [inter_comm]; exact hm02 b hb0 a ha
              · rw [inter_comm]; exact hm12 b hb1 a ha
            · exact (hbnot hb2).elim
          · exact hm23 a ha b hb3
      · exact hcontra_comp C3 hsub3 hC3 (by omega) fun a ha b hb => by
          obtain ⟨hbH, hbnot⟩ := mem_sdiff.mp hb
          rw [← hcov] at hbH
          rcases mem_union.mp hbH with h012 | hb3
          · rcases mem_union.mp h012 with h01 | hb2
            · rcases mem_union.mp h01 with hb0 | hb1
              · rw [inter_comm]; exact hm03 b hb0 a ha
              · rw [inter_comm]; exact hm13 b hb1 a ha
            · rw [inter_comm]; exact hm23 b hb2 a ha
          · exact (hbnot hb3).elim
  -- Helper: each 3-comp is pairwise disjoint!
  have hpw_of_3 : ∀ (Ci : Space), Ci ⊆ H → Ci.card = 3 → (∃ a ∈ Ci, ∃ b ∈ Ci, Disjoint a b) →
      (∀ a ∈ Ci, ∀ b ∈ H \ Ci, (a ∩ b).Nonempty) → ∀ a ∈ Ci, ∀ b ∈ Ci, a ≠ b → Disjoint a b := by
    intro Ci hCiH hCi3 ⟨a, ha, b, hb, hab⟩ hmeet_out
    have hH10 : H.card = 10 := by
      have d012 : Disjoint (C0 ∪ C1) C2 := disjoint_union_left.mpr ⟨hd02, hd12⟩
      have d0123 : Disjoint (C0 ∪ C1 ∪ C2) C3 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
      rw [← hcov, card_union_of_disjoint d0123, card_union_of_disjoint d012, card_union_of_disjoint hd01,
        hC0, hC1, hC2, hC3]
    have hOut7 : 7 ≤ (H \ Ci).card := by rw [card_sdiff_of_subset hCiH, hH10, hCi3]
    obtain ⟨u, hu, hua, hub, hdu⟩ := three_comp_exists_third hCiH sdiff_subset disjoint_sdiff h3 hlin
      hCi3 hOut7 (Or.inr fun z _ => hdeg4 z) hmeet_out ha hb hab
    have hCieq : Ci = {a, b, u} := by
      have hneab : a ≠ b := fun h => by
        rw [h, disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 b (hCiH hb)] at hab; omega
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hCi3, card_insert_of_notMem (by simp [hneab, hua.symm]), card_insert_of_notMem (by simp [hub.symm]), card_singleton]
    intro x hx y hy hxy
    rw [hCieq] at hx hy; simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hdu.1.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hdu.2.symm
    · exact hdu.1
    · exact hdu.2
    · exact (hxy rfl).elim
  have hpw0 : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b → Disjoint a b := fun a ha b hb hne => by
    obtain ⟨x, hx⟩ := card_eq_one.mp hC0
    rw [hx, mem_singleton] at ha hb; exact (hne (ha.trans hb.symm)).elim
  have hpw1 := hpw_of_3 C1 hsub1 hC1 h1_disj fun a ha b hb => by
    obtain ⟨hbH, hbnot⟩ := mem_sdiff.mp hb; rw [← hcov] at hbH
    rcases mem_union.mp hbH with h012 | hb3
    · rcases mem_union.mp h012 with h01 | hb2
      · rcases mem_union.mp h01 with hb0 | hb1
        · rw [inter_comm]; exact hm01 b hb0 a ha
        · exact (hbnot hb1).elim
      · exact hm12 a ha b hb2
    · exact hm13 a ha b hb3
  have hpw2 := hpw_of_3 C2 hsub2 hC2 h2_disj fun a ha b hb => by
    obtain ⟨hbH, hbnot⟩ := mem_sdiff.mp hb; rw [← hcov] at hbH
    rcases mem_union.mp hbH with h012 | hb3
    · rcases mem_union.mp h012 with h01 | hb2
      · rcases mem_union.mp h01 with hb0 | hb1
        · rw [inter_comm]; exact hm02 b hb0 a ha
        · rw [inter_comm]; exact hm12 b hb1 a ha
      · exact (hbnot hb2).elim
    · exact hm23 a ha b hb3
  have hpw3 := hpw_of_3 C3 hsub3 hC3 h3_disj fun a ha b hb => by
    obtain ⟨hbH, hbnot⟩ := mem_sdiff.mp hb; rw [← hcov] at hbH
    rcases mem_union.mp hbH with h012 | hb3
    · rcases mem_union.mp h012 with h01 | hb2
      · rcases mem_union.mp h01 with hb0 | hb1
        · rw [inter_comm]; exact hm03 b hb0 a ha
        · rw [inter_comm]; exact hm13 b hb1 a ha
      · rw [inter_comm]; exact hm23 b hb2 a ha
    · exact (hbnot hb3).elim
  let col : ↑H → Fin 4 := fun a =>
    if a.1 ∈ C0 then 0 else if a.1 ∈ C1 then 1 else if a.1 ∈ C2 then 2 else 3
  refine ⟨⟨col, fun A B hne hmeet heq => ?_⟩, hpw1, hpw2, hpw3⟩
  have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hA : A.1 ∈ C0 ∪ C1 ∪ C2 ∪ C3 := hcov.symm ▸ A.2
  have hB : B.1 ∈ C0 ∪ C1 ∪ C2 ∪ C3 := hcov.symm ▸ B.2
  dsimp only [col] at heq
  by_cases hA0 : A.1 ∈ C0 <;> by_cases hB0 : B.1 ∈ C0
  · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hpw0 A.1 hA0 B.1 hB0 hAB)
  · simp only [if_pos hA0, if_neg hB0] at heq
    split_ifs at heq <;> exact absurd heq (by decide)
  · simp only [if_neg hA0, if_pos hB0] at heq
    split_ifs at heq <;> exact absurd heq (by decide)
  · simp only [if_neg hA0, if_neg hB0] at heq
    by_cases hA1 : A.1 ∈ C1 <;> by_cases hB1 : B.1 ∈ C1
    · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hpw1 A.1 hA1 B.1 hB1 hAB)
    · simp only [if_pos hA1, if_neg hB1] at heq
      split_ifs at heq <;> exact absurd heq (by decide)
    · simp only [if_neg hA1, if_pos hB1] at heq
      split_ifs at heq <;> exact absurd heq (by decide)
    · simp only [if_neg hA1, if_neg hB1] at heq
      by_cases hA2 : A.1 ∈ C2 <;> by_cases hB2 : B.1 ∈ C2
      · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hpw2 A.1 hA2 B.1 hB2 hAB)
      · simp only [if_pos hA2, if_neg hB2] at heq; exact absurd heq (by decide)
      · simp only [if_neg hA2, if_pos hB2] at heq; exact absurd heq (by decide)
      · have hA3 : A.1 ∈ C3 := by simp only [mem_union] at hA; tauto
        have hB3 : B.1 ∈ C3 := by simp only [mem_union] at hB; tauto
        exact not_disjoint_iff_nonempty_inter.mpr hmeet (hpw3 A.1 hA3 B.1 hB3 hAB)

/-- Case `|H| = 11` with a singleton `{b}` and partition `H \ {b} = C1 ∪ C2` where cross-pairs intersect
and both `C1, C2` contain a disjoint pair: impossible! -/

private lemma no_m11_singleton {H C1 C2 : Space} {b : Block}
    (hH11 : H.card = 11) (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hbH : b ∈ H) (hC1_sub : C1 ⊆ H.erase b) (hC2_sub : C2 ⊆ H.erase b)
    (hd12 : Disjoint C1 C2) (hcov : C1 ∪ C2 = H.erase b)
    (hmeet_b : ∀ a ∈ H.erase b, (b ∩ a).Nonempty)
    (hmeet12 : ∀ a ∈ C1, ∀ c ∈ C2, (a ∩ c).Nonempty)
    (h1_disj : ∃ a ∈ C1, ∃ c ∈ C1, Disjoint a c)
    (h2_disj : ∃ a ∈ C2, ∃ c ∈ C2, Disjoint a c) : False := by
  let Rest := H.erase b
  have hRest10 : Rest.card = 10 := by rw [card_erase_of_mem hbH, hH11]
  have hdeg_le4 : ∀ v ∈ b, (Rest.filter fun t => v ∈ t).card ≤ 4 := fun v hv => by
    have hle5 : deg H v ≤ 5 := by
      have h := E19H4R1Analytic.deg_le_of_subset h3 hlin (fun _ _ _ _ => mem_univ _) v (mem_univ v)
      rw [card_univ, Fintype.card_fin] at h; change 2 * deg H v ≤ 11 at h; omega
    have hsub : insert b (Rest.filter fun t => v ∈ t) ⊆ H.filter fun t => v ∈ t := by
      intro t ht; rcases mem_insert.mp ht with rfl | ht'
      · exact mem_filter.mpr ⟨hbH, hv⟩
      · exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp ht').1, (mem_filter.mp ht').2⟩
    have hbnot : b ∉ Rest.filter fun t => v ∈ t := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have hc := card_le_card hsub; rw [card_insert_of_notMem hbnot] at hc
    change _ ≤ deg H v at hc; omega
  have hsum10 : ∑ v ∈ b, (Rest.filter fun t => v ∈ t).card = 10 := by
    have hpw : (b : Set Point).PairwiseDisjoint (fun v => Rest.filter fun t => v ∈ t) := fun v1 hv1 v2 hv2 h12 => by
      change Disjoint _ _; rw [disjoint_left]; intro t h1 h2
      have htb := pair_eq_block hlin h12 (mem_of_mem_erase (mem_filter.mp h1).1) hbH
        (mem_filter.mp h1).2 (mem_filter.mp h2).2 hv1 hv2
      exact (mem_erase.mp (mem_filter.mp h1).1).1 htb
    have hun : b.biUnion (fun v => Rest.filter fun t => v ∈ t) = Rest := by
      ext t; simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨_, _, ht, _⟩; exact ht
      · intro ht; obtain ⟨v, hv⟩ := hmeet_b t ht; exact ⟨v, (mem_inter.mp hv).1, ht, (mem_inter.mp hv).2⟩
    rw [← card_biUnion hpw, hun, hRest10]
  -- Some x ∈ b has star size 4!
  have hex4 : ∃ x ∈ b, (Rest.filter fun t => x ∈ t).card = 4 := by
    by_contra! hlt4
    have hle9 : ∑ v ∈ b, (Rest.filter fun t => v ∈ t).card ≤ 9 := by
      calc ∑ v ∈ b, (Rest.filter fun t => v ∈ t).card
          ≤ ∑ _v ∈ b, 3 := sum_le_sum fun v hv => by have := hdeg_le4 v hv; have := hlt4 v hv; omega
        _ = 9 := by simp [h3 b hbH]
    omega
  obtain ⟨x, hxb, hSx4⟩ := hex4
  let Sx := Rest.filter fun t => x ∈ t
  -- Both C1 and C2 contain a triple avoiding x (since each has a disjoint pair)
  have hex1_nx : ∃ t ∈ C1, x ∉ t := by
    obtain ⟨a, ha, c, hc, hac⟩ := h1_disj
    by_cases hxa : x ∈ a
    · exact ⟨c, hc, disjoint_left.mp hac hxa⟩
    · exact ⟨a, ha, hxa⟩
  have hex2_nx : ∃ t ∈ C2, x ∉ t := by
    obtain ⟨a, ha, c, hc, hac⟩ := h2_disj
    by_cases hxa : x ∈ a
    · exact ⟨c, hc, disjoint_left.mp hac hxa⟩
    · exact ⟨a, ha, hxa⟩
  -- For any t ∈ C2 with x ∉ t, t meets b at some y ≠ x, so t \ b has size 2, forcing |C1 ∩ Sx| ≤ 2!
  have hle2_aux : ∀ (A B : Space), A ⊆ Rest → B ⊆ Rest → (∀ a ∈ A, ∀ c ∈ B, (a ∩ c).Nonempty) →
      (∃ t ∈ B, x ∉ t) → (A ∩ Sx).card ≤ 2 := by
    intro A B hAR hBR hmAB ⟨t, htB, hxt⟩
    obtain ⟨y, hy⟩ := hmeet_b t (hBR htB)
    have hyb := (mem_inter.mp hy).1; have hyt := (mem_inter.mp hy).2
    have hpick : ∀ a ∈ A ∩ Sx, ∃ w ∈ t.erase y, w ∈ a := fun a ha => by
      obtain ⟨haA, haSx⟩ := mem_inter.mp ha
      obtain ⟨w, hw⟩ := hmAB a haA t htB
      have hwa := (mem_inter.mp hw).1; have hwt := (mem_inter.mp hw).2
      have hwy : w ≠ y := fun h => by
        rw [h] at hwa
        have hxy : x ≠ y := fun hxy => hxt (hxy ▸ hyt)
        have haeq := pair_eq_block hlin hxy (mem_of_mem_erase (hAR haA)) hbH (mem_filter.mp haSx).2 hwa hxb hyb
        exact (mem_erase.mp (hAR haA)).1 haeq
      exact ⟨w, mem_erase.mpr ⟨hwy, hwt⟩, hwa⟩
    choose g hg using hpick
    let fn : ↑(A ∩ Sx) → ↑(t.erase y) := fun a => ⟨g a.1 a.2, (hg a.1 a.2).1⟩
    have hfn : Function.Injective fn := fun a1 a2 heq => by
      apply Subtype.ext
      have hgx : g a1.1 a1.2 = g a2.1 a2.2 := congrArg Subtype.val heq
      have hne : g a1.1 a1.2 ≠ x := fun h => hxt (h ▸ mem_of_mem_erase (hg a1.1 a1.2).1)
      exact pair_eq_block hlin hne (mem_of_mem_erase (hAR (mem_inter.mp a1.2).1))
        (mem_of_mem_erase (hAR (mem_inter.mp a2.2).1))
        (hg a1.1 a1.2).2 (mem_filter.mp (mem_inter.mp a1.2).2).2
        (hgx ▸ (hg a2.1 a2.2).2) (mem_filter.mp (mem_inter.mp a2.2).2).2
    have hle := Fintype.card_le_of_injective fn hfn
    simpa only [Fintype.card_coe, card_erase_of_mem hyt, h3 t (mem_of_mem_erase (hBR htB))] using hle
  have hc1_le2 := hle2_aux C1 C2 hC1_sub hC2_sub hmeet12 hex2_nx
  have hc2_le2 := hle2_aux C2 C1 hC2_sub hC1_sub (fun a ha c hc => by rw [inter_comm]; exact hmeet12 c hc a ha) hex1_nx
  have hSx_split : (C1 ∩ Sx).card + (C2 ∩ Sx).card = 4 := by
    have hd : Disjoint (C1 ∩ Sx) (C2 ∩ Sx) :=
      disjoint_left.mpr fun t h1 h2 => disjoint_left.mp hd12 (mem_inter.mp h1).1 (mem_inter.mp h2).1
    rw [← card_union_of_disjoint hd, ← union_inter_distrib_right, hcov, inter_eq_right.mpr (filter_subset _ _)]
    exact hSx4
  have hc1_eq2 : (C1 ∩ Sx).card = 2 := by omega
  have hc2_eq2 : (C2 ∩ Sx).card = 2 := by omega
  -- Q1 and Q2 are disjoint from each other and from b
  let Q1 := (C1 ∩ Sx).biUnion fun a => a.erase x
  let Q2 := (C2 ∩ Sx).biUnion fun a => a.erase x
  have hQ12 : Disjoint Q1 Q2 := disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨a1, ha1, hwa1⟩ := mem_biUnion.mp hw1
    obtain ⟨a2, ha2, hwa2⟩ := mem_biUnion.mp hw2
    have heq := pair_eq_block hlin (mem_erase.mp hwa1).1
      (mem_of_mem_erase (hC1_sub (mem_inter.mp ha1).1)) (mem_of_mem_erase (hC2_sub (mem_inter.mp ha2).1))
      (mem_erase.mp hwa1).2 (mem_filter.mp (mem_inter.mp ha1).2).2
      (mem_erase.mp hwa2).2 (mem_filter.mp (mem_inter.mp ha2).2).2
    exact disjoint_left.mp hd12 (mem_inter.mp ha1).1 (heq ▸ (mem_inter.mp ha2).1)
  have hQb_disj : ∀ (A : Space), A ⊆ Rest → Disjoint ((A ∩ Sx).biUnion fun a => a.erase x) b := fun A hAR =>
    disjoint_left.mpr fun w hw hwb => by
      obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw
      have heq := pair_eq_block hlin (mem_erase.mp hwa).1 (mem_of_mem_erase (hAR (mem_inter.mp ha).1)) hbH
        (mem_erase.mp hwa).2 (mem_filter.mp (mem_inter.mp ha).2).2 hwb hxb
      exact (mem_erase.mp (hAR (mem_inter.mp ha).1)).1 heq
  have hQ1b := hQb_disj C1 hC1_sub
  have hQ2b := hQb_disj C2 hC2_sub
  -- Any t ∈ C1 \ Sx has t \ b ⊆ Q2; any t ∈ C2 \ Sx has t \ b ⊆ Q1!
  have hsub_Q : ∀ (A B : Space), A ⊆ Rest → B ⊆ Rest → (∀ a ∈ A, ∀ c ∈ B, (a ∩ c).Nonempty) →
      (B ∩ Sx).card = 2 → ∀ t ∈ A, x ∉ t → t \ b ⊆ (B ∩ Sx).biUnion fun a => a.erase x := by
    intro A B hAR hBR hmAB hBSx2 t htA hxt
    obtain ⟨y, hy⟩ := hmeet_b t (hAR htA)
    have hyb := (mem_inter.mp hy).1; have hyt := (mem_inter.mp hy).2
    have htb_eq : t \ b = t.erase y := by
      ext w; simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨hwt, hwb⟩; exact ⟨fun h => hwb (h ▸ hyb), hwt⟩
      · rintro ⟨hwy, hwt⟩
        refine ⟨hwt, fun hwb => ?_⟩
        exact (mem_erase.mp (hAR htA)).1 (pair_eq_block hlin hwy (mem_of_mem_erase (hAR htA)) hbH hwt hyt hwb hyb)
    have htb_card : (t \ b).card = 2 := by rw [htb_eq, card_erase_of_mem hyt, h3 t (mem_of_mem_erase (hAR htA))]
    -- Each of the 2 triples in B ∩ Sx hits a DISTINCT point of t \ b, so all 2 points of t \ b lie in Q!
    have hpick : ∀ a ∈ B ∩ Sx, ∃ w ∈ t \ b, w ∈ a.erase x := fun a ha => by
      obtain ⟨w, hw⟩ := hmAB t htA a (mem_inter.mp ha).1
      have hwt := (mem_inter.mp hw).1; have hwa := (mem_inter.mp hw).2
      have hwx : w ≠ x := fun h => hxt (h ▸ hwt)
      have hwb : w ∉ b := fun hwb =>
        (mem_erase.mp (hBR (mem_inter.mp ha).1)).1
          (pair_eq_block hlin hwx (mem_of_mem_erase (hBR (mem_inter.mp ha).1)) hbH
            hwa (mem_filter.mp (mem_inter.mp ha).2).2 hwb hxb)
      exact ⟨w, mem_sdiff.mpr ⟨hwt, hwb⟩, mem_erase.mpr ⟨hwx, hwa⟩⟩
    choose g hg using hpick
    let fn : ↑(B ∩ Sx) → ↑(t \ b) := fun a => ⟨g a.1 a.2, (hg a.1 a.2).1⟩
    have hfn : Function.Injective fn := fun a1 a2 heq => by
      apply Subtype.ext
      have hgx : g a1.1 a1.2 = g a2.1 a2.2 := congrArg Subtype.val heq
      have hne : g a1.1 a1.2 ≠ x := (mem_erase.mp (hg a1.1 a1.2).2).1
      exact pair_eq_block hlin hne (mem_of_mem_erase (hBR (mem_inter.mp a1.2).1))
        (mem_of_mem_erase (hBR (mem_inter.mp a2.2).1))
        (mem_erase.mp (hg a1.1 a1.2).2).2 (mem_filter.mp (mem_inter.mp a1.2).2).2
        (hgx ▸ (mem_erase.mp (hg a2.1 a2.2).2).2) (mem_filter.mp (mem_inter.mp a2.2).2).2
    intro w hw
    have himg : (B ∩ Sx).attach.image (fun a => g a.1 a.2) = t \ b := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro z hz; obtain ⟨a, _, rfl⟩ := mem_image.mp hz; exact (hg a.1 a.2).1
      · rw [card_image_of_injective _ (fun a1 a2 heq => hfn (Subtype.ext heq)), card_attach, hBSx2, htb_card]
    rw [← himg] at hw
    obtain ⟨a, _, rfl⟩ := mem_image.mp hw
    exact mem_biUnion.mpr ⟨a.1, a.2, (hg a.1 a.2).2⟩
  -- Therefore ANY t1 ∈ C1 \ Sx and ANY t2 ∈ C2 \ Sx MUST meet inside b (at the same vertex y ∈ b.erase x)!
  have hsame_b : ∀ t1 ∈ C1, x ∉ t1 → ∀ t2 ∈ C2, x ∉ t2 → (t1 ∩ t2 ∩ b.erase x).Nonempty := by
    intro t1 h1 hx1 t2 h2 hx2
    obtain ⟨v, hv⟩ := hmeet12 t1 h1 t2 h2
    have hv1 := (mem_inter.mp hv).1; have hv2 := (mem_inter.mp hv).2
    have hvb : v ∈ b := by
      by_contra hnb
      have hvQ2 := hsub_Q C1 C2 hC1_sub hC2_sub hmeet12 hc2_eq2 t1 h1 hx1 (mem_sdiff.mpr ⟨hv1, hnb⟩)
      have hvQ1 := hsub_Q C2 C1 hC2_sub hC1_sub (fun a ha c hc => by rw [inter_comm]; exact hmeet12 c hc a ha)
        hc1_eq2 t2 h2 hx2 (mem_sdiff.mpr ⟨hv2, hnb⟩)
      exact disjoint_left.mp hQ12 hvQ1 hvQ2
    have hvx : v ≠ x := fun h => hx1 (h ▸ hv1)
    exact ⟨v, mem_inter.mpr ⟨hv, mem_erase.mpr ⟨hvx, hvb⟩⟩⟩
  -- Pick one t10 ∈ C1 \ Sx and one t20 ∈ C2 \ Sx; they share a vertex y0 ∈ b.erase x.
  -- Then EVERY t ∈ Rest \ Sx must contain y0!
  obtain ⟨t10, ht10C1, hx10⟩ := hex1_nx
  obtain ⟨t20, ht20C2, hx20⟩ := hex2_nx
  obtain ⟨y0, hy0⟩ := hsame_b t10 ht10C1 hx10 t20 ht20C2 hx20
  have hy0_10 : y0 ∈ t10 := (mem_inter.mp (mem_inter.mp hy0).1).1
  have hy0_20 : y0 ∈ t20 := (mem_inter.mp (mem_inter.mp hy0).1).2
  have hy0b : y0 ∈ b := (mem_erase.mp (mem_inter.mp hy0).2).2
  have hy0x : y0 ≠ x := (mem_erase.mp (mem_inter.mp hy0).2).1
  have hall_y0 : ∀ t ∈ Rest, x ∉ t → y0 ∈ t := by
    intro t ht hxt
    have ht' : t ∈ C1 ∪ C2 := hcov.symm ▸ ht
    rcases mem_union.mp ht' with ht1 | ht2
    · obtain ⟨v, hv⟩ := hsame_b t ht1 hxt t20 ht20C2 hx20
      have hvt := (mem_inter.mp (mem_inter.mp hv).1).1
      have hv20 := (mem_inter.mp (mem_inter.mp hv).1).2
      have hvb := (mem_erase.mp (mem_inter.mp hv).2).2
      have hveq : v = y0 := by
        by_contra hne
        exact (mem_erase.mp (hC2_sub ht20C2)).1
          (pair_eq_block hlin hne (mem_of_mem_erase (hC2_sub ht20C2)) hbH hv20 hy0_20 hvb hy0b)
      exact hveq ▸ hvt
    · obtain ⟨v, hv⟩ := hsame_b t10 ht10C1 hx10 t ht2 hxt
      have hv10 := (mem_inter.mp (mem_inter.mp hv).1).1
      have hvt := (mem_inter.mp (mem_inter.mp hv).1).2
      have hvb := (mem_erase.mp (mem_inter.mp hv).2).2
      have hveq : v = y0 := by
        by_contra hne
        exact (mem_erase.mp (hC1_sub ht10C1)).1
          (pair_eq_block hlin hne (mem_of_mem_erase (hC1_sub ht10C1)) hbH hv10 hy0_10 hvb hy0b)
      exact hveq ▸ hvt
  -- So Rest ⊆ Sx ∪ (Rest.filter y0), card ≤ 4 + 4 = 8 < 10!
  have hsub8 : Rest ⊆ Sx ∪ (Rest.filter fun t => y0 ∈ t) := fun t ht => by
    by_cases hxt : x ∈ t
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, hxt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, hall_y0 t ht hxt⟩)
  have hle8 := (card_le_card hsub8).trans (card_union_le _ _)
  have hy0_le4 := hdeg_le4 y0 hy0b
  have hSx4' : Sx.card = 4 := hSx4
  omega

/-- Two 3-element components `C1, C2` inside `H` (with `|H| ≥ 11`) plus `C3 = H \ (C1 ∪ C2)`
where all cross-pairs intersect: `H` is 4-colorable via `Equiv.Perm.sign` on `Fin 3`! -/

private lemma color4_of_two_three_comps {H C1 C2 C3 : Space}
    (hHge11 : 11 ≤ H.card) (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hC1 : C1.card = 3) (hC2 : C2.card = 3)
    (h1_disj : ∃ a ∈ C1, ∃ b ∈ C1, Disjoint a b)
    (h2_disj : ∃ a ∈ C2, ∃ b ∈ C2, Disjoint a b)
    (hd12 : Disjoint C1 C2) (hd13 : Disjoint C1 C3) (hd23 : Disjoint C2 C3)
    (hcov : C1 ∪ C2 ∪ C3 = H)
    (hm12 : ∀ a ∈ C1, ∀ b ∈ C2, (a ∩ b).Nonempty)
    (hm13 : ∀ a ∈ C1, ∀ b ∈ C3, (a ∩ b).Nonempty)
    (hm23 : ∀ a ∈ C2, ∀ b ∈ C3, (a ∩ b).Nonempty) :
    Colorable' H 4 := by
  have hsub1 : C1 ⊆ H := fun a ha => hcov ▸ mem_union_left _ (mem_union_left _ ha)
  have hsub2 : C2 ⊆ H := fun a ha => hcov ▸ mem_union_left _ (mem_union_right _ ha)
  have hsub3 : C3 ⊆ H := fun a ha => hcov ▸ mem_union_right _ ha
  -- Both C1 and C2 are 3 pairwise disjoint triples
  obtain ⟨a0, ha0, a1, ha1, ha01⟩ := h1_disj
  have hOut1 : 8 ≤ (H \ C1).card := by rw [card_sdiff_of_subset hsub1, hC1]; omega
  obtain ⟨a2, ha2, ha20, ha21, hda2⟩ := three_comp_exists_third hsub1 sdiff_subset disjoint_sdiff h3 hlin
    hC1 (by omega) (Or.inl hOut1) (fun a ha b hb => by
      obtain ⟨hbH, hbnot⟩ := mem_sdiff.mp hb; rw [← hcov] at hbH
      rcases mem_union.mp hbH with h12 | hb3
      · rcases mem_union.mp h12 with hb1 | hb2
        · exact (hbnot hb1).elim
        · exact hm12 a ha b hb2
      · exact hm13 a ha b hb3) ha0 ha1 ha01
  obtain ⟨b0, hb0, b1, hb1, hb01⟩ := h2_disj
  have hOut2 : 8 ≤ (H \ C2).card := by rw [card_sdiff_of_subset hsub2, hC2]; omega
  obtain ⟨b2, hb2, hb20, hb21, hdb2⟩ := three_comp_exists_third hsub2 sdiff_subset disjoint_sdiff h3 hlin
    hC2 (by omega) (Or.inl hOut2) (fun a ha b hb => by
      obtain ⟨hbH, hbnot⟩ := mem_sdiff.mp hb; rw [← hcov] at hbH
      rcases mem_union.mp hbH with h12 | hb3
      · rcases mem_union.mp h12 with hb1 | hb2
        · rw [inter_comm]; exact hm12 b hb1 a ha
        · exact (hbnot hb2).elim
      · exact hm23 a ha b hb3) hb0 hb1 hb01
  have ha01_ne : a0 ≠ a1 := fun h => by
    rw [h, disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 a1 (hsub1 ha1)] at ha01; omega
  have hb01_ne : b0 ≠ b1 := fun h => by
    rw [h, disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 b1 (hsub2 hb1)] at hb01; omega
  have hC1eq : C1 = {a0, a1, a2} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hC1, card_insert_of_notMem (by simp [ha01_ne, ha20.symm]), card_insert_of_notMem (by simp [ha21.symm]), card_singleton]
  have hC2eq : C2 = {b0, b1, b2} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hC2, card_insert_of_notMem (by simp [hb01_ne, hb20.symm]), card_insert_of_notMem (by simp [hb21.symm]), card_singleton]
  let Af : Fin 3 → Block := ![a0, a1, a2]
  let Bf : Fin 3 → Block := ![b0, b1, b2]
  have hAf_mem : ∀ i : Fin 3, Af i ∈ C1 := fun i => by fin_cases i <;> assumption
  have hBf_mem : ∀ j : Fin 3, Bf j ∈ C2 := fun j => by fin_cases j <;> assumption
  have hAf_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (Af i) (Af j) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> dsimp only [Af] at hij ⊢
    · exact absurd rfl hij
    · exact ha01
    · exact hda2.1.symm
    · exact ha01.symm
    · exact absurd rfl hij
    · exact hda2.2.symm
    · exact hda2.1
    · exact hda2.2
    · exact absurd rfl hij
  have hBf_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (Bf i) (Bf j) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> dsimp only [Bf] at hij ⊢
    · exact absurd rfl hij
    · exact hb01
    · exact hdb2.1.symm
    · exact hb01.symm
    · exact absurd rfl hij
    · exact hdb2.2.symm
    · exact hdb2.1
    · exact hdb2.2
    · exact absurd rfl hij
  -- Both a0 ∪ a1 ∪ a2 and b0 ∪ b1 ∪ b2 are the SAME 9-element set W9!
  let WA := a0 ∪ a1 ∪ a2
  let WB := b0 ∪ b1 ∪ b2
  have hWA9 : WA.card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hda2.1.symm, hda2.2.symm⟩),
      card_union_of_disjoint ha01, h3 a0 (hsub1 ha0), h3 a1 (hsub1 ha1), h3 a2 (hsub1 ha2)]
  have hWB9 : WB.card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdb2.1.symm, hdb2.2.symm⟩),
      card_union_of_disjoint hb01, h3 b0 (hsub2 hb0), h3 b1 (hsub2 hb1), h3 b2 (hsub2 hb2)]
  have hsub_WA : ∀ t ∈ H, (∀ i : Fin 3, (t ∩ Af i).Nonempty) → t ⊆ WA := by
    intro t htH hmt
    have h3i : 3 ≤ (t ∩ WA).card := by
      have hd1 : Disjoint (t ∩ a0) (t ∩ a1) :=
        disjoint_left.mpr fun v h1 h2 => disjoint_left.mp ha01 (mem_inter.mp h1).2 (mem_inter.mp h2).2
      have hd2 : Disjoint ((t ∩ a0) ∪ (t ∩ a1)) (t ∩ a2) :=
        disjoint_left.mpr fun v h1 h2 => by
          rcases mem_union.mp h1 with h | h
          · exact disjoint_left.mp hda2.1.symm (mem_inter.mp h).2 (mem_inter.mp h2).2
          · exact disjoint_left.mp hda2.2.symm (mem_inter.mp h).2 (mem_inter.mp h2).2
      have h0 : 1 ≤ (t ∩ a0).card := card_pos.mpr (hmt 0)
      have h1 : 1 ≤ (t ∩ a1).card := card_pos.mpr (hmt 1)
      have h2 : 1 ≤ (t ∩ a2).card := card_pos.mpr (hmt 2)
      have hu : (t ∩ WA).card = (t ∩ a0).card + (t ∩ a1).card + (t ∩ a2).card := by
        rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2,
          ← inter_union_distrib_left, ← inter_union_distrib_left]
      omega
    have heq : t ∩ WA = t := eq_of_subset_of_card_le inter_subset_left (by rw [h3 t htH]; exact h3i)
    intro v hv; exact (mem_inter.mp (heq.symm ▸ hv)).2
  have hW_eq : WB = WA := by
    refine eq_of_subset_of_card_le ?_ (by rw [hWA9, hWB9])
    intro v hv
    have hsub_j : ∀ j : Fin 3, Bf j ⊆ WA := fun j =>
      hsub_WA (Bf j) (hsub2 (hBf_mem j)) fun i => by rw [inter_comm]; exact hm12 (Af i) (hAf_mem i) (Bf j) (hBf_mem j)
    rcases mem_union.mp hv with h01 | hv2
    · rcases mem_union.mp h01 with hv0 | hv1
      · exact hsub_j 0 hv0
      · exact hsub_j 1 hv1
    · exact hsub_j 2 hv2
  -- Every t ∈ C3 induces a permutation π t : Equiv.Perm (Fin 3)
  have hbij_t : ∀ t ∈ C3, ∃ π : Equiv.Perm (Fin 3), ∀ i : Fin 3, (t ∩ Af i ∩ Bf (π i)).Nonempty := by
    intro t ht
    have hpick : ∀ i : Fin 3, ∃ j : Fin 3, (t ∩ Af i ∩ Bf j).Nonempty := fun i => by
      obtain ⟨v, hv⟩ := hm13 (Af i) (hAf_mem i) t ht
      have hvA : v ∈ WA := by
        have hvi := (mem_inter.mp hv).1
        fin_cases i
        · exact mem_union_left _ (mem_union_left _ hvi)
        · exact mem_union_left _ (mem_union_right _ hvi)
        · exact mem_union_right _ hvi
      have hvB : v ∈ WB := hW_eq.symm ▸ hvA
      rcases mem_union.mp hvB with h01 | hv2
      · rcases mem_union.mp h01 with hv0 | hv1
        · exact ⟨0, v, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hv).2, (mem_inter.mp hv).1⟩, hv0⟩⟩
        · exact ⟨1, v, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hv).2, (mem_inter.mp hv).1⟩, hv1⟩⟩
      · exact ⟨2, v, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hv).2, (mem_inter.mp hv).1⟩, hv2⟩⟩
    choose f hf using hpick
    have hfinj : Function.Injective f := fun i1 i2 heq => by
      by_contra hne
      obtain ⟨v1, hv1⟩ := hf i1
      obtain ⟨v2, hv2⟩ := hf i2
      have hv1t := (mem_inter.mp (mem_inter.mp hv1).1).1
      have hv1A := (mem_inter.mp (mem_inter.mp hv1).1).2
      have hv1B := (mem_inter.mp hv1).2
      have hv2t := (mem_inter.mp (mem_inter.mp hv2).1).1
      have hv2A := (mem_inter.mp (mem_inter.mp hv2).1).2
      have hv2B : v2 ∈ Bf (f i1) := heq ▸ (mem_inter.mp hv2).2
      have hv12 : v1 ≠ v2 := fun h => disjoint_left.mp (hAf_disj i1 i2 hne) hv1A (h ▸ hv2A)
      have hteq := pair_eq_block hlin hv12 (hsub3 ht) (hsub2 (hBf_mem (f i1))) hv1t hv2t hv1B hv2B
      exact disjoint_left.mp hd23 (hBf_mem (f i1)) (hteq ▸ ht)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hf⟩
  choose perm hperm using hbij_t
  -- Key fact on Fin 3: an even permutation fixing a point is the identity
  have hperm_fin3 : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3), σ i = i → Equiv.Perm.sign σ = 1 → σ = 1 := by
    decide
  -- Color C1 -> 0, C2 -> 1, C3 -> 2 if sign = 1 else 3
  let col : ↑H → Fin 4 := fun a =>
    if a.1 ∈ C1 then 0 else if a.1 ∈ C2 then 1
    else if ha3 : a.1 ∈ C3 then (if Equiv.Perm.sign (perm a.1 ha3) = 1 then 2 else 3) else 3
  refine ⟨col, fun A B hne hmeet heq => ?_⟩
  have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hA : A.1 ∈ C1 ∪ C2 ∪ C3 := hcov.symm ▸ A.2
  have hB : B.1 ∈ C1 ∪ C2 ∪ C3 := hcov.symm ▸ B.2
  dsimp only [col] at heq
  by_cases hA1 : A.1 ∈ C1 <;> by_cases hB1 : B.1 ∈ C1
  · rw [hC1eq] at hA1 hB1; simp only [mem_insert, mem_singleton] at hA1 hB1
    rcases hA1 with hA' | hA' | hA' <;> rcases hB1 with hB' | hB' | hB'
    · exact hAB (hA'.trans hB'.symm)
    · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ ha01)
    · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ hda2.1.symm)
    · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ ha01.symm)
    · exact hAB (hA'.trans hB'.symm)
    · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ hda2.2.symm)
    · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ hda2.1)
    · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ hda2.2)
    · exact hAB (hA'.trans hB'.symm)
  · simp only [if_pos hA1, if_neg hB1] at heq
    split_ifs at heq <;> exact absurd heq (by decide)
  · simp only [if_neg hA1, if_pos hB1] at heq
    split_ifs at heq <;> exact absurd heq (by decide)
  · simp only [if_neg hA1, if_neg hB1] at heq
    by_cases hA2 : A.1 ∈ C2 <;> by_cases hB2 : B.1 ∈ C2
    · rw [hC2eq] at hA2 hB2; simp only [mem_insert, mem_singleton] at hA2 hB2
      rcases hA2 with hA' | hA' | hA' <;> rcases hB2 with hB' | hB' | hB'
      · exact hAB (hA'.trans hB'.symm)
      · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ hb01)
      · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ hdb2.1.symm)
      · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ hb01.symm)
      · exact hAB (hA'.trans hB'.symm)
      · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ hdb2.2.symm)
      · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ hdb2.1)
      · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hA' ▸ hB' ▸ hdb2.2)
      · exact hAB (hA'.trans hB'.symm)
    · simp only [if_pos hA2, if_neg hB2] at heq
      split_ifs at heq <;> exact absurd heq (by decide)
    · simp only [if_neg hA2, if_pos hB2] at heq
      split_ifs at heq <;> exact absurd heq (by decide)
    · have hA3 : A.1 ∈ C3 := by simp only [mem_union] at hA; tauto
      have hB3 : B.1 ∈ C3 := by simp only [mem_union] at hB; tauto
      simp only [if_neg hA2, if_neg hB2, dif_pos hA3, dif_pos hB3] at heq
      have hsign_eq : Equiv.Perm.sign (perm A.1 hA3) = Equiv.Perm.sign (perm B.1 hB3) := by
        by_cases hsA : Equiv.Perm.sign (perm A.1 hA3) = 1 <;> by_cases hsB : Equiv.Perm.sign (perm B.1 hB3) = 1
        · exact hsA.trans hsB.symm
        · simp only [if_pos hsA, if_neg hsB] at heq; exact absurd heq (by decide)
        · simp only [if_neg hsA, if_pos hsB] at heq; exact absurd heq (by decide)
        · rcases Int.units_eq_one_or (Equiv.Perm.sign (perm A.1 hA3)) with h1 | h1
          · exact (hsA h1).elim
          · rcases Int.units_eq_one_or (Equiv.Perm.sign (perm B.1 hB3)) with h2 | h2
            · exact (hsB h2).elim
            · exact h1.trans h2.symm
      -- Find v ∈ A ∩ B; v lies in some Af i and some Bf j, so perm A i = j = perm B i!
      obtain ⟨v, hv⟩ := hmeet
      have hvA := (mem_inter.mp hv).1; have hvB := (mem_inter.mp hv).2
      have hA_sub : A.1 ⊆ WA := hsub_WA A.1 A.2 fun i => by rw [inter_comm]; exact hm13 (Af i) (hAf_mem i) A.1 hA3
      have hvWA : v ∈ WA := hA_sub hvA
      have hex_i : ∃ i : Fin 3, v ∈ Af i := by
        rcases mem_union.mp hvWA with h01 | hv2
        · rcases mem_union.mp h01 with hv0 | hv1
          · exact ⟨0, hv0⟩
          · exact ⟨1, hv1⟩
        · exact ⟨2, hv2⟩
      obtain ⟨i0, hvi0⟩ := hex_i
      have hvWB : v ∈ WB := hW_eq.symm ▸ hvWA
      have hex_j : ∃ j : Fin 3, v ∈ Bf j := by
        rcases mem_union.mp hvWB with h01 | hv2
        · rcases mem_union.mp h01 with hv0 | hv1
          · exact ⟨0, hv0⟩
          · exact ⟨1, hv1⟩
        · exact ⟨2, hv2⟩
      obtain ⟨j0, hvj0⟩ := hex_j
      have hpi_eq : ∀ (T : Block) (hT : T ∈ C3), v ∈ T → perm T hT i0 = j0 := fun T hT hvT => by
        obtain ⟨w, hw⟩ := hperm T hT i0
        have hwT := (mem_inter.mp (mem_inter.mp hw).1).1
        have hwA := (mem_inter.mp (mem_inter.mp hw).1).2
        have hwB := (mem_inter.mp hw).2
        have hvw : v = w := by
          by_contra hne
          have hTeq := pair_eq_block hlin hne (hsub3 hT) (hsub1 (hAf_mem i0)) hvT hwT hvi0 hwA
          exact disjoint_left.mp hd13 (hAf_mem i0) (hTeq ▸ hT)
        by_contra hjne
        exact disjoint_left.mp (hBf_disj (perm T hT i0) j0 hjne) hwB (hvw ▸ hvj0)
      have hEq_i0 : perm A.1 hA3 i0 = perm B.1 hB3 i0 := (hpi_eq A.1 hA3 hvA).trans (hpi_eq B.1 hB3 hvB).symm
      let σ := (perm A.1 hA3)⁻¹ * (perm B.1 hB3)
      have hσ_fix : σ i0 = i0 := by simp [σ, Equiv.Perm.mul_apply, ← hEq_i0]
      have hσ_sign : Equiv.Perm.sign σ = 1 := by simp [σ, map_mul, hsign_eq]
      have hσ1 : σ = 1 := hperm_fin3 σ i0 hσ_fix hσ_sign
      have hperm_eq : perm A.1 hA3 = perm B.1 hB3 := eq_of_inv_mul_eq_one hσ1
      -- Now A and B share a point in Af 0 AND a point in Af 1 -> A = B!
      have hshare : ∀ k : Fin 3, ∃ w ∈ Af k, w ∈ A.1 ∧ w ∈ B.1 := fun k => by
        obtain ⟨w1, hw1⟩ := hperm A.1 hA3 k
        obtain ⟨w2, hw2⟩ := hperm B.1 hB3 k
        have hw1A := (mem_inter.mp (mem_inter.mp hw1).1).1
        have hw1Af := (mem_inter.mp (mem_inter.mp hw1).1).2
        have hw1Bf := (mem_inter.mp hw1).2
        have hw2B := (mem_inter.mp (mem_inter.mp hw2).1).1
        have hw2Af := (mem_inter.mp (mem_inter.mp hw2).1).2
        have hw2Bf : w2 ∈ Bf (perm A.1 hA3 k) := hperm_eq ▸ (mem_inter.mp hw2).2
        have hw12 : w1 = w2 := by
          by_contra hne
          have hAfEq := pair_eq_block hlin hne (hsub1 (hAf_mem k)) (hsub2 (hBf_mem (perm A.1 hA3 k)))
            hw1Af hw2Af hw1Bf hw2Bf
          exact disjoint_left.mp hd12 (hAf_mem k) (hAfEq ▸ hBf_mem (perm A.1 hA3 k))
        exact ⟨w1, hw1Af, hw1A, hw12 ▸ hw2B⟩
      obtain ⟨w0, hw0Af, hw0A, hw0B⟩ := hshare 0
      obtain ⟨w1, hw1Af, hw1A, hw1B⟩ := hshare 1
      have hw01 : w0 ≠ w1 := fun h => disjoint_left.mp (hAf_disj 0 1 (by decide)) hw0Af (h ▸ hw1Af)
      exact hAB (pair_eq_block hlin hw01 A.2 B.2 hw0A hw1A hw0B hw1B)


/-- Case `|H| = 12` with `H = C1 ∪ C2`, `|C1| = 5`, `|C2| = 7`, cross-pairs intersect, `C1` has a disjoint pair: impossible! -/
private lemma no_m12_57 {H C1 C2 : Space}
    (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hC1 : C1.card = 5) (hC2 : C2.card = 7)
    (hd12 : Disjoint C1 C2) (hcov : C1 ∪ C2 = H)
    (hm12 : ∀ a ∈ C1, ∀ b ∈ C2, (a ∩ b).Nonempty)
    (h1_disj : ∃ a ∈ C1, ∃ b ∈ C1, Disjoint a b) : False := by
  have hsub1 : C1 ⊆ H := fun a ha => hcov ▸ mem_union_left _ ha
  have hsub2 : C2 ⊆ H := fun a ha => hcov ▸ mem_union_right _ ha
  obtain ⟨a, ha1, b, hb1, hab⟩ := h1_disj
  have haH := hsub1 ha1; have hbH := hsub1 hb1
  have ha3 := h3 a haH; have hb3 := h3 b hbH
  have hne_ab : a ≠ b := fun h => by
    rw [h, disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, hb3] at hab; omega
  -- Helper bounds on C2 using a, b
  have hdeg_a_le3 : ∀ x ∈ a, (C2.filter fun t => x ∈ t).card ≤ 3 := fun x hxa => by
    let S := C2.filter fun t => x ∈ t
    have hpick : ∀ t ∈ S, ∃ y ∈ b, y ∈ t := fun t ht => by
      obtain ⟨y, hy⟩ := hm12 b hb1 t (mem_filter.mp ht).1
      exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
    choose g hg using hpick
    let fn : S → ↑b := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
    have hfn : Function.Injective fn := fun t1 t2 heq => by
      apply Subtype.ext
      have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
      have hne : g t1.1 t1.2 ≠ x := fun h => disjoint_left.mp hab hxa (h ▸ (hg t1.1 t1.2).1)
      exact pair_eq_block hlin hne (hsub2 (mem_filter.mp t1.2).1) (hsub2 (mem_filter.mp t2.2).1)
        (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
    simpa only [Fintype.card_coe, hb3] using Fintype.card_le_of_injective fn hfn
  have hdeg_avoid_a : ∀ w, w ∉ a → ∀ x ∈ a, (C2.filter fun t => w ∈ t ∧ x ∉ t).card ≤ 2 := fun w hwa x hxa => by
    let S := C2.filter fun t => w ∈ t ∧ x ∉ t
    have hpick : ∀ t ∈ S, ∃ x' ∈ a.erase x, x' ∈ t := fun t ht => by
      obtain ⟨x', hx'⟩ := hm12 a ha1 t (mem_filter.mp ht).1
      exact ⟨x', mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ (mem_inter.mp hx').2), (mem_inter.mp hx').1⟩,
        (mem_inter.mp hx').2⟩
    choose g hg using hpick
    let fn : S → ↑(a.erase x) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
    have hfn : Function.Injective fn := fun t1 t2 heq => by
      apply Subtype.ext
      have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
      have hne : g t1.1 t1.2 ≠ w := fun h => hwa (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
      exact pair_eq_block hlin hne (hsub2 (mem_filter.mp t1.2).1) (hsub2 (mem_filter.mp t2.2).1)
        (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
    simpa only [Fintype.card_coe, card_erase_of_mem hxa, ha3] using Fintype.card_le_of_injective fn hfn
  have hdeg_avoid_b : ∀ w, w ∉ b → ∀ y ∈ b, (C2.filter fun t => w ∈ t ∧ y ∉ t).card ≤ 2 := fun w hwb y hyb => by
    let S := C2.filter fun t => w ∈ t ∧ y ∉ t
    have hpick : ∀ t ∈ S, ∃ y' ∈ b.erase y, y' ∈ t := fun t ht => by
      obtain ⟨y', hy'⟩ := hm12 b hb1 t (mem_filter.mp ht).1
      exact ⟨y', mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ (mem_inter.mp hy').2), (mem_inter.mp hy').1⟩,
        (mem_inter.mp hy').2⟩
    choose g hg using hpick
    let fn : S → ↑(b.erase y) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
    have hfn : Function.Injective fn := fun t1 t2 heq => by
      apply Subtype.ext
      have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
      have hne : g t1.1 t1.2 ≠ w := fun h => hwb (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
      exact pair_eq_block hlin hne (hsub2 (mem_filter.mp t1.2).1) (hsub2 (mem_filter.mp t2.2).1)
        (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
    simpa only [Fintype.card_coe, card_erase_of_mem hyb, hb3] using Fintype.card_le_of_injective fn hfn
  -- Every t ∈ C2 has |(t \ (a ∪ b))| = 1 (since it meets a in 1 pt and b in 1 pt, disjointly)
  have ht_ext1 : ∀ t ∈ C2, (t \ (a ∪ b)).card = 1 := fun t ht => by
    have ha1' : (t ∩ a).card = 1 := by
      have h1 : 1 ≤ (t ∩ a).card := card_pos.mpr (by rw [inter_comm]; exact hm12 a ha1 t ht)
      have h2 := hlin t (hsub2 ht) a haH (fun h => disjoint_left.mp hd12 ha1 (h ▸ ht))
      omega
    have hb1' : (t ∩ b).card = 1 := by
      have h1 : 1 ≤ (t ∩ b).card := card_pos.mpr (by rw [inter_comm]; exact hm12 b hb1 t ht)
      have h2 := hlin t (hsub2 ht) b hbH (fun h => disjoint_left.mp hd12 hb1 (h ▸ ht))
      omega
    have hd : Disjoint (t ∩ a) (t ∩ b) :=
      disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hab (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have h2 : (t ∩ (a ∪ b)).card = 2 := by
      rw [inter_union_distrib_left, card_union_of_disjoint hd, ha1', hb1']
    have hs := card_sdiff_add_card_inter t (a ∪ b)
    rw [h3 t (hsub2 ht), h2] at hs; omega
  let Rem := (C1.erase a).erase b
  have hRem3 : Rem.card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne_ab.symm, hb1⟩), card_erase_of_mem ha1, hC1]
  -- Helper: no u ∈ Rem meets BOTH a and b
  have hnot_both : ∀ u ∈ Rem, ¬ ((u ∩ a).Nonempty ∧ (u ∩ b).Nonempty) := by
    rintro u hu ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hu1 : u ∈ C1 := mem_of_mem_erase (mem_of_mem_erase hu)
    have huH := hsub1 hu1; have hu3 := h3 u huH
    have hua : u ≠ a := (mem_erase.mp (mem_of_mem_erase hu)).1
    have hxu := (mem_inter.mp hx).1; have hxa := (mem_inter.mp hx).2
    have hyu := (mem_inter.mp hy).1; have hyb := (mem_inter.mp hy).2
    have hxy : x ≠ y := fun h => disjoint_left.mp hab hxa (h ▸ hyb)
    have hno_xy : ∀ t ∈ C2, ¬ (x ∈ t ∧ y ∈ t) := fun t ht ⟨hxt, hyt⟩ =>
      disjoint_left.mp hd12 hu1 ((pair_eq_block hlin hxy huH (hsub2 ht) hxu hyu hxt hyt) ▸ ht)
    have hx2 : (C2.filter fun t => x ∈ t).card ≤ 2 :=
      (card_le_card fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2,
        fun hyt => hno_xy t (mem_filter.mp ht).1 ⟨(mem_filter.mp ht).2, hyt⟩⟩).trans
        (hdeg_avoid_b x (fun h => disjoint_left.mp hab hxa h) y hyb)
    have hy2 : (C2.filter fun t => y ∈ t).card ≤ 2 :=
      (card_le_card fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2,
        fun hxt => hno_xy t (mem_filter.mp ht).1 ⟨hxt, (mem_filter.mp ht).2⟩⟩).trans
        (hdeg_avoid_a y (fun h => disjoint_left.mp hab h hyb) x hxa)
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyu⟩), card_erase_of_mem hxu, hu3] : ((u.erase x).erase y).card = 1)
    have hwu : w ∈ u := mem_of_mem_erase (mem_of_mem_erase (hw_eq ▸ mem_singleton_self _))
    have hwx : w ≠ x := (mem_erase.mp (mem_of_mem_erase (hw_eq ▸ mem_singleton_self _))).1
    have hwy : w ≠ y := (mem_erase.mp (hw_eq ▸ mem_singleton_self _)).1
    have hwa : w ∉ a := fun h => hua (pair_eq_block hlin hwx huH haH hwu hxu h hxa)
    have hw2 := hdeg_avoid_a w hwa x hxa
    have hueq : u = {x, y, w} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption
      · rw [hu3, card_insert_of_notMem (by simp [hxy, hwx.symm]), card_insert_of_notMem (by simp [hwy.symm]), card_singleton]
    have hcov2 : C2 ⊆ (C2.filter fun t => x ∈ t) ∪ (C2.filter fun t => y ∈ t) ∪ (C2.filter fun t => w ∈ t ∧ x ∉ t) := by
      intro t ht
      by_cases hxt : x ∈ t
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, hxt⟩))
      · obtain ⟨v, hv⟩ := hm12 u hu1 t ht
        have hvu : v ∈ ({x, y, w} : Block) := hueq ▸ (mem_inter.mp hv).1
        have hvt := (mem_inter.mp hv).2
        simp only [mem_insert, mem_singleton] at hvu
        rcases hvu with rfl | rfl | rfl
        · exact (hxt hvt).elim
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, hvt⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨ht, hvt, hxt⟩)
    have hle := (card_le_card hcov2).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  -- Helper (generalized over a, b): at most 1 triple in Rem meets a; AND if u ∈ Rem meets a at z,
  -- then (1) deg C2 a' = 2 for all a' ∈ a.erase z, (2) every t ∈ C2 with z ∉ t meets u.erase z,
  -- and (3) both points of u.erase z appear in some t ∈ C2 with z ∉ t!
  have hit_a_struct : ∀ (a0 b0 : Block) (ha0 : a0 ∈ C1) (hb0 : b0 ∈ C1) (hab0 : Disjoint a0 b0),
      ∀ u ∈ (C1.erase a0).erase b0, ∀ z ∈ u ∩ a0,
      (∀ a' ∈ a0.erase z, (C2.filter fun t => a' ∈ t).card = 2) ∧
      (∀ w ∈ u.erase z, (C2.filter fun t => w ∈ t ∧ z ∉ t).card = 2) ∧
      (∀ t ∈ C2, z ∉ t → ((u.erase z) ∩ (t \ (a0 ∪ b0))).Nonempty) := by
    intro a0 b0 ha0 hb0 hab0 u hu z hz
    have hu1 : u ∈ C1 := mem_of_mem_erase (mem_of_mem_erase hu)
    have huH := hsub1 hu1; have ha0H := hsub1 ha0; have hb0H := hsub1 hb0
    have hua0 : u ≠ a0 := (mem_erase.mp (mem_of_mem_erase hu)).1
    have hzu := (mem_inter.mp hz).1; have hza0 := (mem_inter.mp hz).2
    have hdeg_z_le3 : (C2.filter fun t => z ∈ t).card ≤ 3 := by
      let S := C2.filter fun t => z ∈ t
      have hpick : ∀ t ∈ S, ∃ y ∈ b0, y ∈ t := fun t ht => by
        obtain ⟨y, hy⟩ := hm12 b0 hb0 t (mem_filter.mp ht).1
        exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
      choose g hg using hpick
      let fn : S → ↑b0 := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hfn : Function.Injective fn := fun t1 t2 heq => by
        apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ z := fun h => disjoint_left.mp hab0 hza0 (h ▸ (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hsub2 (mem_filter.mp t1.2).1) (hsub2 (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
      simpa only [Fintype.card_coe, h3 b0 hb0H] using Fintype.card_le_of_injective fn hfn
    have havoid_a0 : ∀ w, w ∉ a0 → (C2.filter fun t => w ∈ t ∧ z ∉ t).card ≤ 2 := fun w hwa => by
      let S := C2.filter fun t => w ∈ t ∧ z ∉ t
      have hpick : ∀ t ∈ S, ∃ x' ∈ a0.erase z, x' ∈ t := fun t ht => by
        obtain ⟨x', hx'⟩ := hm12 a0 ha0 t (mem_filter.mp ht).1
        exact ⟨x', mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ (mem_inter.mp hx').2), (mem_inter.mp hx').1⟩,
          (mem_inter.mp hx').2⟩
      choose g hg using hpick
      let fn : S → ↑(a0.erase z) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hfn : Function.Injective fn := fun t1 t2 heq => by
        apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ w := fun h => hwa (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hsub2 (mem_filter.mp t1.2).1) (hsub2 (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
      simpa only [Fintype.card_coe, card_erase_of_mem hza0, h3 a0 ha0H] using Fintype.card_le_of_injective fn hfn
    have hu_er_not_a0 : ∀ w ∈ u.erase z, w ∉ a0 := fun w hw hwa =>
      hua0 (pair_eq_block hlin (mem_erase.mp hw).1 huH ha0H (mem_erase.mp hw).2 hzu hwa hza0)
    obtain ⟨w1, w2, hw12, huer_eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hzu, h3 u huH] : (u.erase z).card = 2)
    have hw1_er : w1 ∈ u.erase z := huer_eq ▸ mem_insert_self _ _
    have hw2_er : w2 ∈ u.erase z := huer_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    let Cz := C2.filter fun t => z ∈ t
    let Cw1 := C2.filter fun t => w1 ∈ t ∧ z ∉ t
    let Cw2 := C2.filter fun t => w2 ∈ t ∧ z ∉ t
    have hcovC2 : C2 ⊆ Cz ∪ Cw1 ∪ Cw2 := fun t ht => by
      by_cases hzt : z ∈ t
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, hzt⟩))
      · obtain ⟨w, hw⟩ := hm12 u hu1 t ht
        have hw_er : w ∈ u.erase z := mem_erase.mpr ⟨fun h => hzt (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩
        rw [huer_eq] at hw_er
        rcases mem_insert.mp hw_er with rfl | hw'
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, (mem_inter.mp hw).2, hzt⟩))
        · rw [mem_singleton.mp hw'] at hw; exact mem_union_right _ (mem_filter.mpr ⟨ht, (mem_inter.mp hw).2, hzt⟩)
    have hCz_le3 : Cz.card ≤ 3 := hdeg_z_le3
    have hle1' : Cw1.card ≤ 2 := havoid_a0 w1 (hu_er_not_a0 w1 hw1_er)
    have hle2' : Cw2.card ≤ 2 := havoid_a0 w2 (hu_er_not_a0 w2 hw2_er)
    have htot := (card_le_card hcovC2).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hCz3 : Cz.card = 3 := by omega
    have hCw1_2 : Cw1.card = 2 := by omega
    have hCw2_2 : Cw2.card = 2 := by omega
    -- Furthermore Cw1 and Cw2 are disjoint (since w1, w2 ∈ u and u ∉ C2!)
    have hCw_disj : Disjoint Cw1 Cw2 := disjoint_left.mpr fun t h1 h2 =>
      disjoint_left.mp hd12 hu1 ((pair_eq_block hlin hw12 huH (hsub2 (mem_filter.mp h1).1)
        (mem_erase.mp hw1_er).2 (mem_erase.mp hw2_er).2 (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1) ▸ (mem_filter.mp h1).1)
    -- Every a' ∈ a0.erase z has deg in C2 equal to 2 (sum over a0.erase z is 7 - 3 = 4, each ≤ 2? Wait: each hits ≤ 1 in Cw1 and ≤ 1 in Cw2!)
    have ha'_deg2 : ∀ a' ∈ a0.erase z, (C2.filter fun t => a' ∈ t).card = 2 := by
      have hdisj_a : (a0 : Set Point).PairwiseDisjoint (fun x => C2.filter fun t => x ∈ t) := fun x1 hx1 x2 hx2 h12 => by
        change Disjoint _ _; rw [disjoint_left]; intro t h1 h2
        exact disjoint_left.mp hd12 ha0 ((pair_eq_block hlin h12 (hsub2 (mem_filter.mp h1).1) ha0H
          (mem_filter.mp h1).2 (mem_filter.mp h2).2 hx1 hx2) ▸ (mem_filter.mp h1).1)
      have hcov_a : a0.biUnion (fun x => C2.filter fun t => x ∈ t) = C2 := by
        ext t; simp only [mem_biUnion, mem_filter]
        constructor
        · rintro ⟨_, _, ht, _⟩; exact ht
        · intro ht; obtain ⟨x, hx⟩ := hm12 a0 ha0 t ht; exact ⟨x, (mem_inter.mp hx).1, ht, (mem_inter.mp hx).2⟩
      have hsum7 : ∑ x ∈ a0, (C2.filter fun t => x ∈ t).card = 7 := by
        rw [← card_biUnion hdisj_a, hcov_a, hC2]
      have hsum4 : ∑ x ∈ a0.erase z, (C2.filter fun t => x ∈ t).card = 4 := by
        rw [← add_sum_erase _ _ hza0] at hsum7; change Cz.card + _ = 7 at hsum7; omega
      have hle2_a' : ∀ a' ∈ a0.erase z, (C2.filter fun t => a' ∈ t).card ≤ 2 := fun a' ha' => by
        have hsub' : C2.filter (fun t => a' ∈ t) ⊆ (Cw1.filter fun t => a' ∈ t) ∪ (Cw2.filter fun t => a' ∈ t) := fun t ht => by
          obtain ⟨ht2, ha't⟩ := mem_filter.mp ht
          have hzt : z ∉ t := fun hzt =>
            disjoint_left.mp hd12 ha0 ((pair_eq_block hlin (mem_erase.mp ha').1 (hsub2 ht2) ha0H ha't hzt (mem_erase.mp ha').2 hza0) ▸ ht2)
          rcases mem_union.mp (hcovC2 ht2) with h1 | h2
          · rcases mem_union.mp h1 with hz' | hw1'
            · exact (hzt (mem_filter.mp hz').2).elim
            · exact mem_union_left _ (mem_filter.mpr ⟨hw1', ha't⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨h2, ha't⟩)
        have h1 : (Cw1.filter fun t => a' ∈ t).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
          have hne : w1 ≠ a' := fun h => hu_er_not_a0 w1 hw1_er (h ▸ (mem_erase.mp ha').2)
          exact pair_eq_block hlin hne (hsub2 (mem_filter.mp (mem_filter.mp h1).1).1) (hsub2 (mem_filter.mp (mem_filter.mp h2).1).1)
            (mem_filter.mp (mem_filter.mp h1).1).2.1 (mem_filter.mp h1).2
            (mem_filter.mp (mem_filter.mp h2).1).2.1 (mem_filter.mp h2).2
        have h2 : (Cw2.filter fun t => a' ∈ t).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
          have hne : w2 ≠ a' := fun h => hu_er_not_a0 w2 hw2_er (h ▸ (mem_erase.mp ha').2)
          exact pair_eq_block hlin hne (hsub2 (mem_filter.mp (mem_filter.mp h1).1).1) (hsub2 (mem_filter.mp (mem_filter.mp h2).1).1)
            (mem_filter.mp (mem_filter.mp h1).1).2.1 (mem_filter.mp h1).2
            (mem_filter.mp (mem_filter.mp h2).1).2.1 (mem_filter.mp h2).2
        exact ((card_le_card hsub').trans (card_union_le _ _)).trans (by omega)
      intro a' ha'
      have hcard2 : (a0.erase z).card = 2 := by rw [card_erase_of_mem hza0, h3 a0 ha0H]
      obtain ⟨a1', a2', ha12', haer_eq⟩ := card_eq_two.mp hcard2
      rw [haer_eq, sum_pair ha12'] at hsum4
      have h1 := hle2_a' a1' (haer_eq ▸ mem_insert_self _ _)
      have h2 := hle2_a' a2' (haer_eq ▸ mem_insert_of_mem (mem_singleton_self _))
      rw [haer_eq] at ha'
      rcases mem_insert.mp ha' with rfl | ha''
      · omega
      · rw [mem_singleton.mp ha'']; omega
    refine ⟨ha'_deg2, ?_, ?_⟩
    · intro w hw; rw [huer_eq] at hw
      rcases mem_insert.mp hw with rfl | hw'
      · exact hCw1_2
      · rw [mem_singleton.mp hw']; exact hCw2_2
    · -- Wait: for any t ∈ C2 with z ∉ t, u meets t at w ∈ u.erase z. We also know u does NOT meet b0?
      -- Wait: we only proved hnot_both for (a, b), so let's only need w ∉ a0 ∪ b0 when we know u misses b0!
      -- Actually, u CANNOT meet b0 anyway because if u met b0, same proof as hnot_both shows |C2| ≤ 6!
      -- Wait: let's prove w ∉ b0 right here via a 1-line check: we only ever apply hit_a_struct to (a, b) and (b, a)!
      intro t ht hzt
      obtain ⟨w, hw⟩ := hm12 u hu1 t ht
      have hwu := (mem_inter.mp hw).1; have hwt := (mem_inter.mp hw).2
      have hwz : w ≠ z := fun h => hzt (h ▸ hwt)
      have hwer : w ∈ u.erase z := mem_erase.mpr ⟨hwz, hwu⟩
      have hwna0 : w ∉ a0 := hu_er_not_a0 w hwer
      -- Show w ∉ b0 (if w ∈ b0, then u meets both a0 and b0; since z ∈ a0 and w ∈ b0, count C2 ≤ 6!)
      have hwnb0 : w ∉ b0 := by
        intro hwb0
        have hno_zw : ∀ t' ∈ C2, ¬ (z ∈ t' ∧ w ∈ t') := fun t' ht' ⟨hzt', hwt'⟩ =>
          disjoint_left.mp hd12 hu1 ((pair_eq_block hlin hwz.symm huH (hsub2 ht') hzu hwu hzt' hwt') ▸ ht')
        -- Wait: z ∈ a0, w ∈ b0, and Cz = C2.filter z has card 3, so some t' ∈ Cz must contain w!
        -- Because every t' ∈ Cz meets b0 in distinct points, and |b0| = 3 = |Cz|!
        have hpick : ∀ t' ∈ Cz, ∃ y ∈ b0, y ∈ t' := fun t' ht' => by
          obtain ⟨y, hy⟩ := hm12 b0 hb0 t' (mem_filter.mp ht').1
          exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
        choose g hg using hpick
        have hginj : Function.Injective (fun t' : Cz => g t'.1 t'.2) := fun t1 t2 heq => by
          apply Subtype.ext
          have hgx : g t1.1 t1.2 = g t2.1 t2.2 := heq
          have hne : g t1.1 t1.2 ≠ z := fun h => disjoint_left.mp hab0 hza0 (h ▸ (hg t1.1 t1.2).1)
          exact pair_eq_block hlin hne (hsub2 (mem_filter.mp t1.2).1) (hsub2 (mem_filter.mp t2.2).1)
            (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
        have himg : Cz.attach.image (fun t' => g t'.1 t'.2) = b0 :=
          eq_of_subset_of_card_le (fun y hy => by obtain ⟨t', _, rfl⟩ := mem_image.mp hy; exact (hg t'.1 t'.2).1)
            (by rw [card_image_of_injective _ hginj, card_attach, hCz3, h3 b0 hb0H])
        rw [← himg] at hwb0
        obtain ⟨t', _, hgt'⟩ := mem_image.mp hwb0
        exact hno_zw t'.1 (mem_filter.mp t'.2).1 ⟨(mem_filter.mp t'.2).2, hgt' ▸ (hg t'.1 t'.2).2⟩
      exact ⟨w, mem_inter.mpr ⟨hwer, mem_sdiff.mpr ⟨hwt, fun hab' => by rcases mem_union.mp hab' with h | h; exact hwna0 h; exact hwnb0 h⟩⟩⟩
  -- Consequence 1: at most 1 triple in Rem meets a, and at most 1 triple in Rem meets b!
  have hat_most_one : ∀ (a0 b0 : Block) (ha0 : a0 ∈ C1) (hb0 : b0 ∈ C1) (hab0 : Disjoint a0 b0),
      (((C1.erase a0).erase b0).filter fun u => (u ∩ a0).Nonempty).card ≤ 1 := by
    intro a0 b0 ha0 hb0 hab0
    refine card_le_one.mpr fun u1 h1 u2 h2 => ?_
    by_contra h12
    obtain ⟨hu1Rem, ⟨z1, hz1⟩⟩ := mem_filter.mp h1
    obtain ⟨hu2Rem, ⟨z2, hz2⟩⟩ := mem_filter.mp h2
    have hu1C := mem_of_mem_erase (mem_of_mem_erase hu1Rem)
    have hu2C := mem_of_mem_erase (mem_of_mem_erase hu2Rem)
    obtain ⟨ha'_deg2, hw1_deg2, hcov1⟩ := hit_a_struct a0 b0 ha0 hb0 hab0 u1 hu1Rem z1 hz1
    by_cases hz12 : z1 = z2
    · -- Same z1: pick any t ∈ C2 with z1 ∉ t (there are 4 such triples since Cw1 has card 2)
      obtain ⟨w1, hw1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mp hz1).1, h3 u1 (hsub1 hu1C)]; decide : 0 < (u1.erase z1).card)
      obtain ⟨t, ht⟩ := card_pos.mp (by rw [hw1_deg2 w1 hw1]; decide : 0 < (C2.filter fun t => w1 ∈ t ∧ z1 ∉ t).card)
      have htC2 := (mem_filter.mp ht).1; have hzt := (mem_filter.mp ht).2.2
      obtain ⟨w, hw⟩ := hcov1 t htC2 hzt
      obtain ⟨w', hw'⟩ := (hit_a_struct a0 b0 ha0 hb0 hab0 u2 hu2Rem z2 hz2).2.2 t htC2 (hz12 ▸ hzt)
      have hww' : w = w' := by
        have ht1 : (t \ (a0 ∪ b0)).card = 1 := by
          have ha1' : (t ∩ a0).card = 1 := by
            have h1 : 1 ≤ (t ∩ a0).card := card_pos.mpr (by rw [inter_comm]; exact hm12 a0 ha0 t htC2)
            have h2 := hlin t (hsub2 htC2) a0 (hsub1 ha0) (fun h => disjoint_left.mp hd12 ha0 (h ▸ htC2))
            omega
          have hb1' : (t ∩ b0).card = 1 := by
            have h1 : 1 ≤ (t ∩ b0).card := card_pos.mpr (by rw [inter_comm]; exact hm12 b0 hb0 t htC2)
            have h2 := hlin t (hsub2 htC2) b0 (hsub1 hb0) (fun h => disjoint_left.mp hd12 hb0 (h ▸ htC2))
            omega
          have hd : Disjoint (t ∩ a0) (t ∩ b0) :=
            disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hab0 (mem_inter.mp h1).2 (mem_inter.mp h2).2
          have h2 : (t ∩ (a0 ∪ b0)).card = 2 := by rw [inter_union_distrib_left, card_union_of_disjoint hd, ha1', hb1']
          have hs := card_sdiff_add_card_inter t (a0 ∪ b0); rw [h3 t (hsub2 htC2), h2] at hs; omega
        exact card_le_one.mp (le_of_eq ht1) w (mem_inter.mp hw).2 w' (mem_inter.mp hw').2
      exact h12 (pair_eq_block hlin (mem_erase.mp (mem_inter.mp hw).1).1 (hsub1 hu1C) (hsub1 hu2C)
        (mem_erase.mp (mem_inter.mp hw).1).2 (mem_inter.mp hz1).1
        (hww' ▸ (mem_erase.mp (mem_inter.mp hw').1).2) (hz12 ▸ (mem_inter.mp hz2).1))
    · -- z2 ∈ a0.erase z1 has deg C2 z2 = 2, yet hit_a_struct for u2 gives deg C2 z2 = 3 (or rather C2 \ filter z2 has size ≤ 4)!
      have hdeg2 := ha'_deg2 z2 (mem_erase.mpr ⟨Ne.symm hz12, (mem_inter.mp hz2).2⟩)
      -- Count C2 via u2: z2 hits 2, and each of u2.erase z2 hits ≤ 2 -> 6 < 7!
      have hsubC2 : C2 ⊆ (C2.filter fun t => z2 ∈ t) ∪ (u2.erase z2).biUnion (fun w => C2.filter fun t => w ∈ t ∧ z2 ∉ t) := by
        intro t ht
        by_cases hzt : z2 ∈ t
        · exact mem_union_left _ (mem_filter.mpr ⟨ht, hzt⟩)
        · obtain ⟨w, hw⟩ := hm12 u2 hu2C t ht
          exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨fun h => hzt (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩,
            mem_filter.mpr ⟨ht, (mem_inter.mp hw).2, hzt⟩⟩)
      have hbi4 : ((u2.erase z2).biUnion (fun w => C2.filter fun t => w ∈ t ∧ z2 ∉ t)).card ≤ 4 := by
        refine card_biUnion_le.trans ?_
        calc ∑ w ∈ u2.erase z2, (C2.filter fun t => w ∈ t ∧ z2 ∉ t).card
            ≤ ∑ _w ∈ u2.erase z2, 2 := sum_le_sum fun w hw => by
              have hwa0 : w ∉ a0 := fun hwa => (mem_erase.mp (mem_of_mem_erase hu2Rem)).1
                (pair_eq_block hlin (mem_erase.mp hw).1 (hsub1 hu2C) (hsub1 ha0) (mem_erase.mp hw).2 (mem_inter.mp hz2).1 hwa (mem_inter.mp hz2).2)
              let S := C2.filter fun t => w ∈ t ∧ z2 ∉ t
              have hpick : ∀ t ∈ S, ∃ x' ∈ a0.erase z2, x' ∈ t := fun t ht => by
                obtain ⟨x', hx'⟩ := hm12 a0 ha0 t (mem_filter.mp ht).1
                exact ⟨x', mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ (mem_inter.mp hx').2), (mem_inter.mp hx').1⟩,
                  (mem_inter.mp hx').2⟩
              choose g hg using hpick
              let fn : S → ↑(a0.erase z2) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
              have hfn : Function.Injective fn := fun t1 t2 heq => by
                apply Subtype.ext
                have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
                have hne : g t1.1 t1.2 ≠ w := fun h => hwa0 (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
                exact pair_eq_block hlin hne (hsub2 (mem_filter.mp t1.2).1) (hsub2 (mem_filter.mp t2.2).1)
                  (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
              simpa only [Fintype.card_coe, card_erase_of_mem (mem_inter.mp hz2).2, h3 a0 (hsub1 ha0)] using Fintype.card_le_of_injective fn hfn
          _ = 4 := by simp [card_erase_of_mem (mem_inter.mp hz2).1, h3 u2 (hsub1 hu2C)]
      have hle := (card_le_card hsubC2).trans (card_union_le _ _)
      omega
  -- Consequence 2: at most 1 triple in Rem is disjoint from a ∪ b!
  let RemA := Rem.filter fun u => (u ∩ a).Nonempty
  let RemB := Rem.filter fun u => (u ∩ b).Nonempty
  let RemD := Rem.filter fun u => Disjoint u (a ∪ b)
  have hRemA_le1 : RemA.card ≤ 1 := hat_most_one a b ha1 hb1 hab
  have hRemB_le1 : RemB.card ≤ 1 := by
    have hEq : (C1.erase b).erase a = Rem := by ext x; simp [Rem, mem_erase]; tauto
    simpa [RemB, hEq] using hat_most_one b a hb1 ha1 hab.symm
  have hRemD_le1 : RemD.card ≤ 1 := card_le_one.mpr fun u1 h1 u2 h2 => by
    by_contra h12
    have hu1C := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp h1).1)
    have hu2C := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp h2).1)
    have hd1 := (mem_filter.mp h1).2; have hd2 := (mem_filter.mp h2).2
    -- Every t ∈ C2 has its unique point in t \ (a ∪ b) lying in u1 ∩ u2!
    have hcov_inter : ∀ t ∈ C2, (t ∩ (u1 ∩ u2)).Nonempty := fun t ht => by
      obtain ⟨w1, hw1⟩ := hm12 u1 hu1C t ht
      obtain ⟨w2, hw2⟩ := hm12 u2 hu2C t ht
      have hw1_ext : w1 ∈ t \ (a ∪ b) := mem_sdiff.mpr ⟨(mem_inter.mp hw1).2, disjoint_left.mp hd1 (mem_inter.mp hw1).1⟩
      have hw2_ext : w2 ∈ t \ (a ∪ b) := mem_sdiff.mpr ⟨(mem_inter.mp hw2).2, disjoint_left.mp hd2 (mem_inter.mp hw2).1⟩
      have heq := card_le_one.mp (le_of_eq (ht_ext1 t ht)) w1 hw1_ext w2 hw2_ext
      exact ⟨w1, mem_inter.mpr ⟨(mem_inter.mp hw1).2, mem_inter.mpr ⟨(mem_inter.mp hw1).1, heq ▸ (mem_inter.mp hw2).1⟩⟩⟩
    obtain ⟨t0, ht0⟩ := card_pos.mp (by rw [hC2]; decide : 0 < C2.card)
    obtain ⟨w, hw⟩ := hcov_inter t0 ht0
    have hwu12 : w ∈ u1 ∩ u2 := (mem_inter.mp hw).2
    have hall_w : ∀ t ∈ C2, w ∈ t := fun t ht => by
      obtain ⟨v, hv⟩ := hcov_inter t ht
      have hveq : v = w := card_le_one.mp (hlin u1 (hsub1 hu1C) u2 (hsub1 hu2C) h12) v (mem_inter.mp hv).2 w hwu12
      exact hveq ▸ (mem_inter.mp hv).1
    -- Every t ∈ C2 contains w (and w ∉ a), so |C2| ≤ 3 (each hits distinct point of a)!
    have hwa : w ∉ a := fun hwa => disjoint_left.mp hd1 (mem_inter.mp hwu12).1 (mem_union_left _ hwa)
    have hpick : ∀ t ∈ C2, ∃ x ∈ a, x ∈ t := fun t ht => by
      obtain ⟨x, hx⟩ := hm12 a ha1 t ht; exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
    choose g hg using hpick
    let fn : C2 → ↑a := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
    have hfn : Function.Injective fn := fun t1 t2 heq => by
      apply Subtype.ext
      have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
      have hne : g t1.1 t1.2 ≠ w := fun h => hwa (h ▸ (hg t1.1 t1.2).1)
      exact pair_eq_block hlin hne (hsub2 t1.2) (hsub2 t2.2) (hg t1.1 t1.2).2 (hall_w t1.1 t1.2)
        (hgx ▸ (hg t2.1 t2.2).2) (hall_w t2.1 t2.2)
    have hle := Fintype.card_le_of_injective fn hfn
    simp only [Fintype.card_coe, hC2, ha3] at hle; omega
  -- Since Rem ⊆ RemA ∪ RemB ∪ RemD and |Rem| = 3, EACH has card = 1!
  have hRem_cov : Rem ⊆ RemA ∪ RemB ∪ RemD := fun u hu => by
    by_cases hA : (u ∩ a).Nonempty
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hu, hA⟩))
    · by_cases hB : (u ∩ b).Nonempty
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hu, hB⟩))
      · refine mem_union_right _ (mem_filter.mpr ⟨hu, disjoint_union_right.mpr ⟨?_, ?_⟩⟩)
        · exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hA)
        · exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hB)
  have hsum_ge3 := (card_le_card hRem_cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < RemA.card)
  obtain ⟨u3, hu3⟩ := card_pos.mp (by omega : 0 < RemD.card)
  have hu1Rem := (mem_filter.mp hu1).1; have hu1C := mem_of_mem_erase (mem_of_mem_erase hu1Rem)
  have hu3Rem := (mem_filter.mp hu3).1; have hu3C := mem_of_mem_erase (mem_of_mem_erase hu3Rem)
  have hu3_disj : Disjoint u3 (a ∪ b) := (mem_filter.mp hu3).2
  obtain ⟨z1, hz1⟩ := (mem_filter.mp hu1).2
  have hu13 : u1 ≠ u3 := fun h => disjoint_left.mp hu3_disj (h ▸ (mem_inter.mp hz1).1) (mem_union_left _ (mem_inter.mp hz1).2)
  obtain ⟨_, hw_deg2, _⟩ := hit_a_struct a b ha1 hb1 hab u1 hu1Rem z1 hz1
  -- Both points of u1.erase z1 lie in u3 -> linearity contradiction!
  have hsub_u3 : u1.erase z1 ⊆ u3 := fun w hw => by
    obtain ⟨t, ht⟩ := card_pos.mp (by rw [hw_deg2 w hw]; decide : 0 < (C2.filter fun t => w ∈ t ∧ z1 ∉ t).card)
    have htC2 := (mem_filter.mp ht).1; have hwt := (mem_filter.mp ht).2.1
    have hwa : w ∉ a := fun hwa => (mem_erase.mp (mem_of_mem_erase hu1Rem)).1
      (pair_eq_block hlin (mem_erase.mp hw).1 (hsub1 hu1C) haH (mem_erase.mp hw).2 (mem_inter.mp hz1).1 hwa (mem_inter.mp hz1).2)
    have hwb : w ∉ b := fun hwb => hnot_both u1 hu1Rem ⟨⟨z1, hz1⟩, ⟨w, mem_inter.mpr ⟨(mem_erase.mp hw).2, hwb⟩⟩⟩
    have hw_ext : w ∈ t \ (a ∪ b) := mem_sdiff.mpr ⟨hwt, fun h => by rcases mem_union.mp h with h | h; exact hwa h; exact hwb h⟩
    obtain ⟨v, hv⟩ := hm12 u3 hu3C t htC2
    have hv_ext : v ∈ t \ (a ∪ b) := mem_sdiff.mpr ⟨(mem_inter.mp hv).2, disjoint_left.mp hu3_disj (mem_inter.mp hv).1⟩
    have hvw := card_le_one.mp (le_of_eq (ht_ext1 t htC2)) w hw_ext v hv_ext
    exact hvw ▸ (mem_inter.mp hv).1
  have hsub_inter : u1.erase z1 ⊆ u1 ∩ u3 := fun w hw => mem_inter.mpr ⟨(mem_erase.mp hw).2, hsub_u3 hw⟩
  have hle2 := card_le_card hsub_inter
  rw [card_erase_of_mem (mem_inter.mp hz1).1, h3 u1 (hsub1 hu1C)] at hle2
  have hlin13 := hlin u1 (hsub1 hu1C) u3 (hsub1 hu3C) hu13
  omega

/-- Case `|H| = 12` with a 3-element component `C1` (disjoint from `C2 = H \ C1`, all cross-pairs meet):
`H` is 4-colorable (via `ag23_four_classes`). -/

private lemma color4_m12_39 {H C1 C2 : Space}
    (hH12 : H.card = 12) (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hC1 : C1.card = 3) (hd12 : Disjoint C1 C2) (hcov : C1 ∪ C2 = H)
    (hm12 : ∀ a ∈ C1, ∀ b ∈ C2, (a ∩ b).Nonempty)
    (h1_disj : ∃ a ∈ C1, ∃ b ∈ C1, Disjoint a b) : Colorable' H 4 := by
  have hsub1 : C1 ⊆ H := fun a ha => hcov ▸ mem_union_left _ ha
  have hsub2 : C2 ⊆ H := fun a ha => hcov ▸ mem_union_right _ ha
  have hC2_9 : C2.card = 9 := by
    have := card_union_of_disjoint hd12; rw [hcov, hH12, hC1] at this; omega
  obtain ⟨a, ha, b, hb, hab⟩ := h1_disj
  obtain ⟨u, hu, hua, hub, hdu⟩ := three_comp_exists_third hsub1 hsub2 hd12 h3 hlin
    hC1 (by omega) (Or.inl (by omega)) hm12 ha hb hab
  let W9 := a ∪ b ∪ u
  have hW9_card : W9.card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdu.1.symm, hdu.2.symm⟩),
      card_union_of_disjoint hab, h3 a (hsub1 ha), h3 b (hsub1 hb), h3 u (hsub1 hu)]
  have hC1eq : C1 = {a, b, u} := by
    have hneab : a ≠ b := fun h => by
      rw [h, disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 b (hsub1 hb)] at hab; omega
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hC1, card_insert_of_notMem (by simp [hneab, hua.symm]), card_insert_of_notMem (by simp [hub.symm]), card_singleton]
  have hbi_sub : H.biUnion id ⊆ W9 := by
    intro v hv; obtain ⟨t, htH, hvt⟩ := mem_biUnion.mp hv
    rw [← hcov] at htH
    rcases mem_union.mp htH with ht1 | ht2
    · rw [hC1eq] at ht1; simp only [mem_insert, mem_singleton] at ht1
      rcases ht1 with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hvt)
      · exact mem_union_left _ (mem_union_right _ hvt)
      · exact mem_union_right _ hvt
    · have h3i : 3 ≤ (t ∩ W9).card := by
        have hd1 : Disjoint (t ∩ a) (t ∩ b) :=
          disjoint_left.mpr fun w h1 h2 => disjoint_left.mp hab (mem_inter.mp h1).2 (mem_inter.mp h2).2
        have hd2 : Disjoint ((t ∩ a) ∪ (t ∩ b)) (t ∩ u) :=
          disjoint_left.mpr fun w h1 h2 => by
            rcases mem_union.mp h1 with h | h
            · exact disjoint_left.mp hdu.1.symm (mem_inter.mp h).2 (mem_inter.mp h2).2
            · exact disjoint_left.mp hdu.2.symm (mem_inter.mp h).2 (mem_inter.mp h2).2
        have h1 : 1 ≤ (t ∩ a).card := card_pos.mpr (by rw [inter_comm]; exact hm12 a ha t ht2)
        have h2 : 1 ≤ (t ∩ b).card := card_pos.mpr (by rw [inter_comm]; exact hm12 b hb t ht2)
        have h3' : 1 ≤ (t ∩ u).card := card_pos.mpr (by rw [inter_comm]; exact hm12 u hu t ht2)
        have hu' : (t ∩ W9).card = (t ∩ a).card + (t ∩ b).card + (t ∩ u).card := by
          rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2,
            ← inter_union_distrib_left, ← inter_union_distrib_left]
        omega
      have heq : t ∩ W9 = t := eq_of_subset_of_card_le inter_subset_left (by rw [h3 t (hsub2 ht2)]; exact h3i)
      exact (mem_inter.mp (heq.symm ▸ hvt)).2
  obtain ⟨_, _, _, P, hPsub, _, hPdisj, _, _, hPcov⟩ := ag23_four_classes hH12 h3 hlin ((card_le_card hbi_sub).trans (le_of_eq hW9_card))
  have hexP : ∀ a : ↑H, ∃ i : Fin 4, a.1 ∈ P i := fun a => by
    have hmem : a.1 ∈ (univ : Finset (Fin 4)).biUnion P := hPcov.symm ▸ a.2
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hmem; exact ⟨i, hi⟩
  choose c hc using hexP
  refine ⟨c, fun A B hne hmeet heq => ?_⟩
  exact not_disjoint_iff_nonempty_inter.mpr hmeet (hPdisj (c A) A.1 (hc A) B.1 (heq ▸ hc B) (fun h => hne (Subtype.ext h)))

/-- Any linear 3-uniform hypergraph `K` on `Fin 12` with `K.card ≤ 15` containing a 12-block
subsystem on at most 9 points (`AG(2,3)`) is 6-colorable. -/

private lemma not_paired6_le12_violator_or_univ_full {K : Finset (Finset (Fin 12))} (hK12 : K.card ≤ 12)
    (h3 : ∀ a ∈ K, a.card = 3) (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (hno5 : ¬ Colorable' K 5)
    (hnotp6 : ¬ ∃ c : ↑K → Fin 6, (∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin 6, (univ.filter fun A : ↑K => c A = i).card ≤ 2) :
    (∃ H ⊆ K, 7 ≤ H.card ∧ H.card ≤ 9 ∧
      ∃ (Comps : Finset (Finset (Finset (Fin 12)))),
        (∀ C ∈ Comps, C ⊆ H ∧ Odd C.card) ∧
        (∀ C1 ∈ Comps, ∀ C2 ∈ Comps, C1 ≠ C2 → Disjoint C1 C2) ∧
        (∀ C1 ∈ Comps, ∀ C2 ∈ Comps, C1 ≠ C2 → ∀ a ∈ C1, ∀ b ∈ C2, (a ∩ b).Nonempty) ∧
        (∀ C ∈ Comps, 1 < C.card → ∃ a ∈ C, ∃ b ∈ C, Disjoint a b) ∧
        (∀ C ∈ Comps, ∀ b ∈ H \ Comps.biUnion id, ∀ a ∈ C, (a ∩ b).Nonempty) ∧
        ((H \ Comps.biUnion id).Nonempty → ∃ a ∈ H \ Comps.biUnion id, ∃ b ∈ H \ Comps.biUnion id, Disjoint a b) ∧
        14 ≤ H.card + Comps.card) ∨
    (K.card = 12 ∧ ∃ b ∈ K, ∀ a ∈ K, (b ∩ a).Nonempty) ∨
    (∃ (H : Finset (Finset (Fin 12))) (W1 : Finset (Fin 12)),
      H ⊆ K ∧ H.card = 10 ∧ W1.card = 9 ∧ (∀ a ∈ H, a ⊆ W1) ∧
      (∀ v ∈ W1, 3 ≤ deg K v) ∧
      ∃ cH : ↑H → Fin 4, (∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → cH A ≠ cH B) ∧
        (univ.filter fun A : ↑H => cH A = 0).card ≤ 1) := by
  have hviol_ex : ¬ ∀ H ⊆ K, H.card + (disjGraph H).oddComponents.ncard ≤ 2 * 6 := by
    intro hnov
    obtain ⟨c, hc, hp⟩ := paired_coloring_of_no_violator K 6 (by omega) hnov
    exact hnotp6 ⟨c, hc, hp⟩
  push Not at hviol_ex
  obtain ⟨H, hHK, hviol⟩ := hviol_ex
  have h3H : ∀ a ∈ H, a.card = 3 := fun a ha => h3 a (hHK ha)
  have hlinH : Linear H := fun a ha b hb => hlin a (hHK ha) b (hHK hb)
  let G := disjGraph H
  let Comp := G.ConnectedComponent
  let oddComps : Finset Comp := univ.filter fun c => Odd (Fintype.card c.supp)
  have hodd_card : (disjGraph H).oddComponents.ncard = oddComps.card := by
    have hset : (disjGraph H).oddComponents = (oddComps : Set Comp) := by
      ext c; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, mem_coe, oddComps,
        mem_filter, mem_univ, true_and]
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [hset, Set.ncard_coe_finset]
  let cFin (c : Comp) : Space := (univ.filter fun a : ↑H => G.connectedComponentMk a = c).image Subtype.val
  have hcFin_card (c : Comp) : (cFin c).card = Fintype.card c.supp := by
    rw [card_image_of_injective _ Subtype.val_injective]
    refine card_bij (fun u hu => ⟨u, (mem_filter.mp hu).2⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Subtype.mk.inj h) (fun ⟨u, hu⟩ _ => ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
  have hcFin_sub (c : Comp) : cFin c ⊆ H := fun a ha => by
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha; exact x.2
  have hcFin_disj (c1 c2 : Comp) (hne : c1 ≠ c2) : Disjoint (cFin c1) (cFin c2) := by
    rw [disjoint_left]; intro a ha1 ha2
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp ha1; obtain ⟨x2, hx2, hx12⟩ := mem_image.mp ha2
    have : x1 = x2 := Subtype.ext hx12.symm; subst this
    exact hne ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
  have hcFin_meet (c1 c2 : Comp) (hne : c1 ≠ c2) (a : Block) (ha : a ∈ cFin c1) (b : Block) (hb : b ∈ cFin c2) :
      (a ∩ b).Nonempty := by
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp ha; obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hb
    by_contra hne_int
    have hdisj : Disjoint x1.1 x2.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne_int)
    have hxne : x1 ≠ x2 := fun h => hne ((mem_filter.mp hx1).2.symm.trans (h ▸ (mem_filter.mp hx2).2))
    have hadj : G.Adj x1 x2 := (disjGraph_adj x1 x2).mpr ⟨hxne, hdisj⟩
    exact hne ((mem_filter.mp hx1).2.symm.trans ((SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).trans (mem_filter.mp hx2).2))
  have hcFin_biU : univ.biUnion cFin = H := by
    ext a; simp only [cFin, mem_biUnion, mem_univ, true_and, mem_image, mem_filter]
    exact ⟨fun ⟨_, x, _, h⟩ => h ▸ x.2, fun ha => ⟨G.connectedComponentMk ⟨a, ha⟩, ⟨a, ha⟩, rfl, rfl⟩⟩
  have hcard_split : ∑ c : Comp, (cFin c).card = H.card := by
    rw [← card_biUnion (fun c1 _ c2 _ h => hcFin_disj c1 c2 h), hcFin_biU]
  have hH_le12 : H.card ≤ 12 := (card_le_card hHK).trans hK12
  have hodd_le_H : oddComps.card ≤ H.card := by
    calc oddComps.card = ∑ _c ∈ oddComps, 1 := by simp
      _ ≤ ∑ c ∈ oddComps, (cFin c).card := sum_le_sum fun c hc => by
          obtain ⟨k, hk⟩ := (mem_filter.mp hc).2; rw [hcFin_card, hk]; omega
      _ ≤ ∑ c : Comp, (cFin c).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = H.card := hcard_split
  have hpar_ge14 : 14 ≤ H.card + oddComps.card := by
    have hpar : Even (H.card + oddComps.card) := by
      have hmod : ∀ c : Comp, (cFin c).card % 2 = if c ∈ oddComps then 1 else 0 := fun c => by
        by_cases hc : c ∈ oddComps
        · rw [if_pos hc]; obtain ⟨k, hk⟩ := (mem_filter.mp hc).2; rw [hcFin_card, hk]; omega
        · rw [if_neg hc]
          have hnot : ¬ Odd (cFin c).card := fun h => hc (mem_filter.mpr ⟨mem_univ _, (hcFin_card c) ▸ h⟩)
          rw [Nat.not_odd_iff_even] at hnot; obtain ⟨k, hk⟩ := hnot; omega
      have hsum_mod : (∑ c : Comp, (cFin c).card) % 2 = (∑ c : Comp, if c ∈ oddComps then 1 else 0) % 2 := by
        rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
        congr 1; exact sum_congr rfl fun c _ => by rw [hmod c]; split_ifs <;> rfl
      rw [hcard_split, sum_boole, Nat.cast_id] at hsum_mod
      have hfilt : (univ.filter fun c : Comp => c ∈ oddComps) = oddComps := by ext c; simp
      rw [hfilt] at hsum_mod
      exact Nat.even_iff.mpr (by omega)
    rw [hodd_card] at hviol; obtain ⟨k, hk⟩ := hpar; omega
  have hH_ge7 : 7 ≤ H.card := by omega
  by_cases hH_le9 : H.card ≤ 9
  · left
    have hcFin_inj : Set.InjOn cFin (oddComps : Set Comp) := by
      intro c1 h1 c2 h2 heq
      by_contra hne
      have hne1 : (cFin c1).Nonempty := card_pos.mp (by obtain ⟨k, hk⟩ := (mem_filter.mp h1).2; rw [hcFin_card, hk]; omega)
      obtain ⟨a, ha⟩ := hne1
      exact disjoint_left.mp (hcFin_disj c1 c2 hne) ha (heq ▸ ha)
    refine ⟨H, hHK, hH_ge7, hH_le9, oddComps.image cFin, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro C hC; obtain ⟨c, hc, rfl⟩ := mem_image.mp hC
      exact ⟨hcFin_sub c, (hcFin_card c).symm ▸ (mem_filter.mp hc).2⟩
    · intro C1 h1 C2 h2 hne
      obtain ⟨c1, hc1, rfl⟩ := mem_image.mp h1; obtain ⟨c2, hc2, rfl⟩ := mem_image.mp h2
      exact hcFin_disj c1 c2 fun h => hne (congrArg cFin h)
    · intro C1 h1 C2 h2 hne
      obtain ⟨c1, hc1, rfl⟩ := mem_image.mp h1; obtain ⟨c2, hc2, rfl⟩ := mem_image.mp h2
      exact hcFin_meet c1 c2 (fun h => hne (congrArg cFin h))
    · intro C hC hgt; obtain ⟨c, _, rfl⟩ := mem_image.mp hC
      exact two_disjoint_of_comp_gt_one c hgt
    · intro C hC b hb a ha
      obtain ⟨c1, hc1, rfl⟩ := mem_image.mp hC
      obtain ⟨hbH, hbnot⟩ := mem_sdiff.mp hb
      let cb := G.connectedComponentMk ⟨b, hbH⟩
      have hbC : b ∈ cFin cb := mem_image.mpr ⟨⟨b, hbH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hne : c1 ≠ cb := fun h => hbnot (mem_biUnion.mpr ⟨cFin c1, mem_image_of_mem cFin hc1, h ▸ hbC⟩)
      exact hcFin_meet c1 cb hne a ha b hbC
    · rintro ⟨b, hb⟩
      obtain ⟨hbH, hbnot⟩ := mem_sdiff.mp hb
      let cb := G.connectedComponentMk ⟨b, hbH⟩
      have hbC : b ∈ cFin cb := mem_image.mpr ⟨⟨b, hbH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hcb_not : cb ∉ oddComps := fun h => hbnot (mem_biUnion.mpr ⟨cFin cb, mem_image_of_mem cFin h, hbC⟩)
      have hnot_odd : ¬ Odd (cFin cb).card := fun ho => hcb_not (mem_filter.mpr ⟨mem_univ _, (hcFin_card cb) ▸ ho⟩)
      have hge1 : 1 ≤ (cFin cb).card := card_pos.mpr ⟨b, hbC⟩
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot_odd
      obtain ⟨x, hx, y, hy, hxy⟩ := two_disjoint_of_comp_gt_one cb (by omega : 1 < (cFin cb).card)
      have hsubE : cFin cb ⊆ H \ (oddComps.image cFin).biUnion id := fun z hz => by
        refine mem_sdiff.mpr ⟨hcFin_sub cb hz, fun hbi => ?_⟩
        obtain ⟨C, hC, hzC⟩ := mem_biUnion.mp hbi
        obtain ⟨c1, hc1, rfl⟩ := mem_image.mp hC
        have hne : cb ≠ c1 := fun h => hcb_not (h ▸ hc1)
        exact disjoint_left.mp (hcFin_disj cb c1 hne) hz hzC
      exact ⟨x, hsubE hx, y, hsubE hy, hxy⟩
    · rw [card_image_of_injOn hcFin_inj]; exact hpar_ge14
  · have hHge10 : 10 ≤ H.card := by omega
    let singles := oddComps.filter fun c => (cFin c).card = 1
    have hsing_le1 : singles.card ≤ 1 := by
      by_contra hge2
      obtain ⟨c1, h1, c2, h2, h12⟩ := one_lt_card.mp (by omega : 1 < singles.card)
      obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp h1).2
      obtain ⟨b, hb⟩ := card_eq_one.mp (mem_filter.mp h2).2
      have haH : a ∈ H := hcFin_sub c1 (ha ▸ mem_singleton_self _)
      have hbH : b ∈ H := hcFin_sub c2 (hb ▸ mem_singleton_self _)
      have hab : a ≠ b := fun heq => disjoint_left.mp (hcFin_disj c1 c2 h12) (ha ▸ mem_singleton_self _) (heq ▸ hb ▸ mem_singleton_self _)
      have hmeet_all : ∀ c ∈ H.erase a, (a ∩ c).Nonempty := fun c hc => by
        obtain ⟨hca, hcH⟩ := mem_erase.mp hc
        let cc := G.connectedComponentMk ⟨c, hcH⟩
        have hcC : c ∈ cFin cc := mem_image.mpr ⟨⟨c, hcH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hne : c1 ≠ cc := fun heq => hca (mem_singleton.mp (ha ▸ (heq ▸ hcC)))
        exact hcFin_meet c1 cc hne a (ha ▸ mem_singleton_self _) c hcC
      have hmeet_all_b : ∀ c ∈ H.erase b, (b ∩ c).Nonempty := fun c hc => by
        obtain ⟨hcb, hcH⟩ := mem_erase.mp hc
        let cc := G.connectedComponentMk ⟨c, hcH⟩
        have hcC : c ∈ cFin cc := mem_image.mpr ⟨⟨c, hcH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hne : c2 ≠ cc := fun heq => hcb (mem_singleton.mp (hb ▸ (heq ▸ hcC)))
        exact hcFin_meet c2 cc hne b (hb ▸ mem_singleton_self _) c hcC
      exact no_two_singletons_ge10 hHge10 h3H hlinH haH hbH hab hmeet_all hmeet_all_b
    have hodd_ge3 : ∀ c ∈ oddComps \ singles, 3 ≤ (cFin c).card := fun c hc => by
      obtain ⟨hcO, hnot⟩ := mem_sdiff.mp hc; obtain ⟨k, hk⟩ := (mem_filter.mp hcO).2
      have hne1 : (cFin c).card ≠ 1 := fun h1 => hnot (mem_filter.mpr ⟨hcO, h1⟩)
      rw [hcFin_card, hk] at hne1 ⊢; omega
    by_cases hH10 : H.card = 10
    ·
      have hodd_ge4 : 4 ≤ oddComps.card := by omega
      let ns := oddComps \ singles
      have hns_sum : 3 * ns.card ≤ ∑ c ∈ ns, (cFin c).card := by
        calc 3 * ns.card = ∑ _c ∈ ns, 3 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum hodd_ge3
      have hsum_odd_le : ∑ c ∈ oddComps, (cFin c).card ≤ 10 := by
        calc _ ≤ ∑ c : Comp, (cFin c).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          _ = 10 := by rw [hcard_split, hH10]
      have hsplit_odd : ∑ c ∈ oddComps, (cFin c).card = (∑ c ∈ singles, (cFin c).card) + ∑ c ∈ ns, (cFin c).card := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
      have hsing_sum : ∑ c ∈ singles, (cFin c).card = singles.card := by
        calc ∑ c ∈ singles, (cFin c).card = ∑ _c ∈ singles, 1 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
          _ = singles.card := by simp
      have hns_card : ns.card + singles.card = oddComps.card := card_sdiff_add_card_eq_card (filter_subset _ _)
      have hsing1 : singles.card = 1 := by omega
      have hns3 : ns.card = 3 := by omega
      have hns_eq9 : ∑ c ∈ ns, (cFin c).card = 9 := by omega
      have hall_ns3 : ∀ c ∈ ns, (cFin c).card = 3 := fun c hc => by
        have hrest : 3 * (ns.erase c).card ≤ ∑ d ∈ ns.erase c, (cFin d).card := by
          calc 3 * (ns.erase c).card = ∑ _d ∈ ns.erase c, 3 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun d hd => hodd_ge3 d (mem_of_mem_erase hd)
        rw [card_erase_of_mem hc, hns3] at hrest
        rw [← add_sum_erase _ _ hc] at hns_eq9
        have := hodd_ge3 c hc; omega
      obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hsing1
      obtain ⟨c1, c2, c3, h12, h13, h23, hns_eq⟩ := card_eq_three.mp hns3
      have hc0_mem : c0 ∈ singles := hc0_eq ▸ mem_singleton_self _
      have hc1_mem : c1 ∈ ns := hns_eq ▸ mem_insert_self _ _
      have hc2_mem : c2 ∈ ns := hns_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
      have hc3_mem : c3 ∈ ns := hns_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have h01 : c0 ≠ c1 := fun h => (mem_sdiff.mp hc1_mem).2 (h ▸ hc0_mem)
      have h02 : c0 ≠ c2 := fun h => (mem_sdiff.mp hc2_mem).2 (h ▸ hc0_mem)
      have h03 : c0 ≠ c3 := fun h => (mem_sdiff.mp hc3_mem).2 (h ▸ hc0_mem)
      have hcov10 : cFin c0 ∪ cFin c1 ∪ cFin c2 ∪ cFin c3 = H := by
        refine eq_of_subset_of_card_le ?_ ?_
        · exact union_subset (union_subset (union_subset (hcFin_sub c0) (hcFin_sub c1)) (hcFin_sub c2)) (hcFin_sub c3)
        · have d01 := hcFin_disj c0 c1 h01
          have d012 : Disjoint (cFin c0 ∪ cFin c1) (cFin c2) := disjoint_union_left.mpr ⟨hcFin_disj c0 c2 h02, hcFin_disj c1 c2 h12⟩
          have d0123 : Disjoint (cFin c0 ∪ cFin c1 ∪ cFin c2) (cFin c3) :=
            disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hcFin_disj c0 c3 h03, hcFin_disj c1 c3 h13⟩, hcFin_disj c2 c3 h23⟩
          rw [card_union_of_disjoint d0123, card_union_of_disjoint d012, card_union_of_disjoint d01,
            (mem_filter.mp hc0_mem).2, hall_ns3 c1 hc1_mem, hall_ns3 c2 hc2_mem, hall_ns3 c3 hc3_mem, hH10]
      obtain ⟨_, hd1, hd2, hd3⟩ := color4_m10_1333 h3H hlinH (mem_filter.mp hc0_mem).2 (hall_ns3 c1 hc1_mem)
        (hall_ns3 c2 hc2_mem) (hall_ns3 c3 hc3_mem)
        (two_disjoint_of_comp_gt_one c1 (by rw [hall_ns3 c1 hc1_mem]; decide))
        (two_disjoint_of_comp_gt_one c2 (by rw [hall_ns3 c2 hc2_mem]; decide))
        (two_disjoint_of_comp_gt_one c3 (by rw [hall_ns3 c3 hc3_mem]; decide))
        (hcFin_disj c0 c1 h01) (hcFin_disj c0 c2 h02) (hcFin_disj c0 c3 h03)
        (hcFin_disj c1 c2 h12) (hcFin_disj c1 c3 h13) (hcFin_disj c2 c3 h23) hcov10
        (hcFin_meet c0 c1 h01) (hcFin_meet c0 c2 h02) (hcFin_meet c0 c3 h03)
        (hcFin_meet c1 c2 h12) (hcFin_meet c1 c3 h13) (hcFin_meet c2 c3 h23)
      let W1 := (cFin c1).biUnion id
      let W2 := (cFin c2).biUnion id
      let W3 := (cFin c3).biUnion id
      have hW_card : ∀ ci ∈ ({c1, c2, c3} : Finset Comp),
          (∀ a ∈ cFin ci, ∀ b ∈ cFin ci, a ≠ b → Disjoint a b) → (cFin ci).card = 3 →
          ((cFin ci).biUnion id).card = 9 := fun ci _ hdp hcard => by
        rw [card_biUnion (t := id) (fun a ha b hb hne => hdp a ha b hb hne)]
        dsimp only [id]
        rw [sum_congr rfl fun a ha => h3H a (hcFin_sub ci ha), sum_const, smul_eq_mul, hcard]
      have hW1_9 : W1.card = 9 := hW_card c1 (by simp) hd1 (hall_ns3 c1 hc1_mem)
      have hW2_9 : W2.card = 9 := hW_card c2 (by simp) hd2 (hall_ns3 c2 hc2_mem)
      have hW3_9 : W3.card = 9 := hW_card c3 (by simp) hd3 (hall_ns3 c3 hc3_mem)
      have hsub_W1 : ∀ ci, ci ≠ c1 → (∀ a ∈ cFin c1, ∀ b ∈ cFin ci, (a ∩ b).Nonempty) →
          (cFin ci).biUnion id ⊆ W1 := fun ci _ hmeet v hv => by
        obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hv
        have hb3 : (b ∩ W1).card = 3 := by
          have hdisj_b : (cFin c1 : Set Block).PairwiseDisjoint (fun a => b ∩ a) := fun a1 h1 a2 h2 hne => by
            change Disjoint (b ∩ a1) (b ∩ a2)
            exact disjoint_left.mpr fun w hw1 hw2 =>
              disjoint_left.mp (hd1 a1 (mem_coe.mp h1) a2 (mem_coe.mp h2) hne) (mem_inter.mp hw1).2 (mem_inter.mp hw2).2
          have heq_bi : b ∩ W1 = (cFin c1).biUnion (fun a => b ∩ a) := by
            ext w; simp only [W1, mem_inter, mem_biUnion, id]
            exact ⟨fun ⟨hw, a, ha, hwa⟩ => ⟨a, ha, hw, hwa⟩, fun ⟨a, ha, hw, hwa⟩ => ⟨hw, a, ha, hwa⟩⟩
          have hge3 : 3 ≤ (b ∩ W1).card := by
            rw [heq_bi, card_biUnion hdisj_b]
            calc 3 = ∑ _a ∈ cFin c1, 1 := by rw [sum_const, smul_eq_mul, mul_one, hall_ns3 c1 hc1_mem]
              _ ≤ ∑ a ∈ cFin c1, (b ∩ a).card := sum_le_sum fun a ha =>
                  card_pos.mpr (by rw [inter_comm]; exact hmeet a ha b hb)
          have hle3 : (b ∩ W1).card ≤ 3 := (card_le_card inter_subset_left).trans (h3H b (hcFin_sub ci hb)).le
          omega
        have hbeq : b ∩ W1 = b := eq_of_subset_of_card_le inter_subset_left (by rw [h3H b (hcFin_sub ci hb), hb3])
        exact (mem_inter.mp (hbeq.symm ▸ hvb)).2
      have hW2_eq : W2 = W1 := eq_of_subset_of_card_le (hsub_W1 c2 h12.symm (hcFin_meet c1 c2 h12)) (by omega)
      have hW3_eq : W3 = W1 := eq_of_subset_of_card_le (hsub_W1 c3 h13.symm (hcFin_meet c1 c3 h13)) (by omega)
      have hW1_deg3 : ∀ v ∈ W1, 3 ≤ deg K v := fun v hv => by
        obtain ⟨a1, ha1, hv1⟩ := mem_biUnion.mp hv
        obtain ⟨a2, ha2, hv2⟩ := mem_biUnion.mp (hW2_eq.symm ▸ hv)
        obtain ⟨a3, ha3, hv3⟩ := mem_biUnion.mp (hW3_eq.symm ▸ hv)
        have h12' : a1 ≠ a2 := fun h => disjoint_left.mp (hcFin_disj c1 c2 h12) ha1 (h ▸ ha2)
        have h13' : a1 ≠ a3 := fun h => disjoint_left.mp (hcFin_disj c1 c3 h13) ha1 (h ▸ ha3)
        have h23' : a2 ≠ a3 := fun h => disjoint_left.mp (hcFin_disj c2 c3 h23) ha2 (h ▸ ha3)
        have hsub3 : ({a1, a2, a3} : Space) ⊆ K.filter fun a => v ∈ a := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hHK (hcFin_sub c1 ha1), hv1⟩
          · exact mem_filter.mpr ⟨hHK (hcFin_sub c2 ha2), hv2⟩
          · exact mem_filter.mpr ⟨hHK (hcFin_sub c3 ha3), hv3⟩
        have hc3 := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [h12', h13']), card_insert_of_notMem (by simp [h23']), card_singleton] at hc3
        exact hc3
      have hW0_sub : (cFin c0).biUnion id ⊆ W1 := hsub_W1 c0 h01 (hcFin_meet c1 c0 h01.symm)
      have hH_sub_W1 : ∀ a ∈ H, a ⊆ W1 := fun a ha v hv => by
        rw [← hcov10] at ha
        rcases mem_union.mp ha with ha012 | ha3
        · rcases mem_union.mp ha012 with ha01 | ha2
          · rcases mem_union.mp ha01 with ha0 | ha1
            · exact hW0_sub (mem_biUnion.mpr ⟨a, ha0, hv⟩)
            · exact mem_biUnion.mpr ⟨a, ha1, hv⟩
          · exact hW2_eq ▸ mem_biUnion.mpr ⟨a, ha2, hv⟩
        · exact hW3_eq ▸ mem_biUnion.mpr ⟨a, ha3, hv⟩
      -- Build explicit 4-coloring cH : ↑H → Fin 4 with class 0 = cFin c0 (size 1)!
      let cH : ↑H → Fin 4 := fun a =>
        if a.1 ∈ cFin c0 then 0 else if a.1 ∈ cFin c1 then 1 else if a.1 ∈ cFin c2 then 2 else 3
      have hcH_mem : ∀ X : ↑H,
          (cH X = 0 → X.1 ∈ cFin c0) ∧ (cH X = 1 → X.1 ∈ cFin c1) ∧
          (cH X = 2 → X.1 ∈ cFin c2) ∧ (cH X = 3 → X.1 ∈ cFin c3) := fun X => by
        have hX : X.1 ∈ cFin c0 ∪ cFin c1 ∪ cFin c2 ∪ cFin c3 := hcov10.symm ▸ X.2
        dsimp only [cH]
        by_cases h0 : X.1 ∈ cFin c0
        · simp [h0]
        · by_cases h1 : X.1 ∈ cFin c1
          · simp [h0, h1]
          · by_cases h2 : X.1 ∈ cFin c2
            · simp [h0, h1, h2]
            · have h3 : X.1 ∈ cFin c3 := by
                rcases mem_union.mp hX with h012 | h3'
                · rcases mem_union.mp h012 with h01' | h2'
                  · rcases mem_union.mp h01' with h0' | h1'
                    · exact absurd h0' h0
                    · exact absurd h1' h1
                  · exact absurd h2' h2
                · exact h3'
              simp [h0, h1, h2, h3]
      have hcH_prop : ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → cH A ≠ cH B := fun A B hAB hmeet hceq => by
        have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
        have hmA := hcH_mem A; have hmB := hcH_mem B
        have hcases : cH A = 0 ∨ cH A = 1 ∨ cH A = 2 ∨ cH A = 3 := by
          have := (cH A).isLt; omega
        rcases hcases with h | h | h | h
        · have hA0 := hmA.1 h; have hB0 := hmB.1 (hceq.symm.trans h)
          have hc01 : (cFin c0).card = 1 := (mem_filter.mp hc0_mem).2
          exact hne (card_le_one.mp hc01.le A.1 hA0 B.1 hB0)
        · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hd1 A.1 (hmA.2.1 h) B.1 (hmB.2.1 (hceq.symm.trans h)) hne)
        · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hd2 A.1 (hmA.2.2.1 h) B.1 (hmB.2.2.1 (hceq.symm.trans h)) hne)
        · exact not_disjoint_iff_nonempty_inter.mpr hmeet (hd3 A.1 (hmA.2.2.2 h) B.1 (hmB.2.2.2 (hceq.symm.trans h)) hne)
      have hcH0 : (univ.filter fun A : ↑H => cH A = 0).card ≤ 1 := by
        refine card_le_one.mpr fun A hA B hB => Subtype.ext ?_
        have hA0 := (hcH_mem A).1 (mem_filter.mp hA).2
        have hB0 := (hcH_mem B).1 (mem_filter.mp hB).2
        have hc01 : (cFin c0).card = 1 := (mem_filter.mp hc0_mem).2
        exact card_le_one.mp hc01.le A.1 hA0 B.1 hB0
      exact Or.inr (Or.inr ⟨H, W1, hHK, hH10, hW1_9, hH_sub_W1, hW1_deg3, cH, hcH_prop, hcH0⟩)
    by_cases hH11 : H.card = 11
    · exfalso
      have hodd_ge3' : 3 ≤ oddComps.card := by omega
      let ns := oddComps \ singles
      have hns_card : ns.card + singles.card = oddComps.card := card_sdiff_add_card_eq_card (filter_subset _ _)
      by_cases hsing1 : singles.card = 1
      · obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hsing1
        have hc0_mem : c0 ∈ singles := hc0_eq ▸ mem_singleton_self _
        obtain ⟨b, hb⟩ := card_eq_one.mp (mem_filter.mp hc0_mem).2
        have hbH : b ∈ H := hcFin_sub c0 (hb ▸ mem_singleton_self _)
        obtain ⟨c1, hc1, c2, hc2, h12⟩ := one_lt_card.mp (by omega : 1 < ns.card)
        have h01 : c0 ≠ c1 := fun h => (mem_sdiff.mp hc1).2 (h ▸ hc0_mem)
        let C1 := cFin c1; let C2 := (H.erase b) \ C1
        have hC1_sub_eb : C1 ⊆ H.erase b := fun a ha =>
          mem_erase.mpr ⟨fun heq => disjoint_left.mp (hcFin_disj c0 c1 h01) (hb ▸ mem_singleton_self _) (heq ▸ ha), hcFin_sub c1 ha⟩
        have hC2_sub_c2 : cFin c2 ⊆ C2 := fun a ha =>
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun heq => disjoint_left.mp (hcFin_disj c0 c2 (fun h => (mem_sdiff.mp hc2).2 (h ▸ hc0_mem)))
            (hb ▸ mem_singleton_self _) (heq ▸ ha), hcFin_sub c2 ha⟩, fun ha1 => disjoint_left.mp (hcFin_disj c1 c2 h12) ha1 ha⟩
        exact no_m11_singleton hH11 h3H hlinH hbH hC1_sub_eb sdiff_subset disjoint_sdiff (union_sdiff_of_subset hC1_sub_eb)
          (fun a ha => by
            obtain ⟨hab, haH⟩ := mem_erase.mp ha
            let ca := G.connectedComponentMk ⟨a, haH⟩
            have haC : a ∈ cFin ca := mem_image.mpr ⟨⟨a, haH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have hne : c0 ≠ ca := fun h => hab (mem_singleton.mp (hb ▸ (h ▸ haC)))
            exact hcFin_meet c0 ca hne b (hb ▸ mem_singleton_self _) a haC)
          (fun a ha1 x hx2 => by
            obtain ⟨hx_eb, hx_not1⟩ := mem_sdiff.mp hx2; have hxH := (mem_erase.mp hx_eb).2
            let cx := G.connectedComponentMk ⟨x, hxH⟩
            have hxC : x ∈ cFin cx := mem_image.mpr ⟨⟨x, hxH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have hne : c1 ≠ cx := fun h => hx_not1 (show x ∈ cFin c1 from h ▸ hxC)
            exact hcFin_meet c1 cx hne a ha1 x hxC)
          (two_disjoint_of_comp_gt_one c1 (by change 1 < (cFin c1).card; have := hodd_ge3 c1 hc1; omega))
          (by obtain ⟨x, hx, y, hy, hxy⟩ := two_disjoint_of_comp_gt_one c2 (by change 1 < (cFin c2).card; have := hodd_ge3 c2 hc2; omega)
              exact ⟨x, hC2_sub_c2 hx, y, hC2_sub_c2 hy, hxy⟩)
      · have hsing0 : singles.card = 0 := by omega
        have hns_ge3 : 3 ≤ ns.card := by omega
        let threes := ns.filter fun c => (cFin c).card = 3
        have hthrees_ge2 : 2 ≤ threes.card := by
          by_contra hlt2
          have hge5 : ∀ c ∈ ns \ threes, 5 ≤ (cFin c).card := fun c hc => by
            obtain ⟨hcns, hnot3⟩ := mem_sdiff.mp hc
            have hge3 := hodd_ge3 c hcns; have hne3 : (cFin c).card ≠ 3 := fun h => hnot3 (mem_filter.mpr ⟨hcns, h⟩)
            obtain ⟨k, hk⟩ := (mem_filter.mp (mem_sdiff.mp hcns).1).2
            rw [hcFin_card, hk] at hge3 hne3 ⊢; omega
          have hsum_le11 : ∑ c ∈ ns, (cFin c).card ≤ 11 := by
            calc _ ≤ ∑ c : Comp, (cFin c).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
              _ = 11 := by rw [hcard_split, hH11]
          have hsplit : ∑ c ∈ ns, (cFin c).card = (∑ c ∈ threes, (cFin c).card) + ∑ c ∈ ns \ threes, (cFin c).card := by
            rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
          have hs1 : ∑ c ∈ threes, (cFin c).card = 3 * threes.card := by
            calc _ = ∑ _c ∈ threes, 3 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
              _ = 3 * threes.card := by simp [mul_comm]
          have hs2 : 5 * (ns \ threes).card ≤ ∑ c ∈ ns \ threes, (cFin c).card := by
            calc 5 * (ns \ threes).card = ∑ _c ∈ ns \ threes, 5 := by simp [mul_comm]
              _ ≤ _ := sum_le_sum hge5
          have hcard := card_sdiff_add_card_eq_card (show threes ⊆ ns from filter_subset _ _)
          omega
        obtain ⟨c1, hc1, c2, hc2, h12⟩ := one_lt_card.mp (by omega : 1 < threes.card)
        let C1 := cFin c1; let C2 := cFin c2; let C3 := H \ (C1 ∪ C2)
        have hcol4 := color4_of_two_three_comps (by omega) h3H hlinH (mem_filter.mp hc1).2 (mem_filter.mp hc2).2
          (two_disjoint_of_comp_gt_one c1 (by rw [(mem_filter.mp hc1).2]; decide))
          (two_disjoint_of_comp_gt_one c2 (by rw [(mem_filter.mp hc2).2]; decide))
          (hcFin_disj c1 c2 h12)
          (disjoint_left.mpr fun a h1 h3 => (mem_sdiff.mp h3).2 (mem_union_left _ h1))
          (disjoint_left.mpr fun a h2 h3 => (mem_sdiff.mp h3).2 (mem_union_right _ h2))
          (union_sdiff_of_subset (union_subset (hcFin_sub c1) (hcFin_sub c2)))
          (hcFin_meet c1 c2 h12)
          (fun a ha b hb => by
            have hbH := (mem_sdiff.mp hb).1; let cb := G.connectedComponentMk ⟨b, hbH⟩
            have hbC : b ∈ cFin cb := mem_image.mpr ⟨⟨b, hbH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have hne : c1 ≠ cb := fun h => (mem_sdiff.mp hb).2 (mem_union_left _ (h ▸ hbC))
            exact hcFin_meet c1 cb hne a ha b hbC)
          (fun a ha b hb => by
            have hbH := (mem_sdiff.mp hb).1; let cb := G.connectedComponentMk ⟨b, hbH⟩
            have hbC : b ∈ cFin cb := mem_image.mpr ⟨⟨b, hbH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have hne : c2 ≠ cb := fun h => (mem_sdiff.mp hb).2 (mem_union_right _ (h ▸ hbC))
            exact hcFin_meet c2 cb hne a ha b hbC)
        exact hno5 (color_of_extend hHK hcol4 (by rw [card_sdiff_of_subset hHK, hH11]; omega))
    · have hH12 : H.card = 12 := by omega
      have hK_eq12 : K.card = 12 := by have := card_le_card hHK; omega
      have hHeqK : H = K := eq_of_subset_of_card_le hHK (by omega)
      have hodd_ge2 : 2 ≤ oddComps.card := by omega
      by_cases hsing1 : singles.card = 1
      · right; left
        obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hsing1
        have hc0_mem : c0 ∈ singles := hc0_eq ▸ mem_singleton_self _
        obtain ⟨b, hb⟩ := card_eq_one.mp (mem_filter.mp hc0_mem).2
        have hbH : b ∈ H := hcFin_sub c0 (hb ▸ mem_singleton_self _)
        refine ⟨hK_eq12, b, hHeqK ▸ hbH, fun a haK => ?_⟩
        have haH : a ∈ H := hHeqK.symm ▸ haK
        by_cases hab : a = b
        · subst hab; rw [inter_self]; exact card_pos.mp (by rw [h3H a haH]; decide)
        · let ca := G.connectedComponentMk ⟨a, haH⟩
          have haC : a ∈ cFin ca := mem_image.mpr ⟨⟨a, haH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          have hne : c0 ≠ ca := fun h => hab (mem_singleton.mp (hb ▸ (h ▸ haC)))
          exact hcFin_meet c0 ca hne b (hb ▸ mem_singleton_self _) a haC
      · exfalso
        have hsing0 : singles.card = 0 := by omega
        by_cases hex3 : ∃ c ∈ oddComps, (cFin c).card = 3
        · obtain ⟨c1, hc1, hc1_3⟩ := hex3
          let C1 := cFin c1; let C2 := H \ C1
          have hcol4 := color4_m12_39 hH12 h3H hlinH hc1_3 disjoint_sdiff (union_sdiff_of_subset (hcFin_sub c1))
            (fun a ha b hb => by
              have hbH := (mem_sdiff.mp hb).1; let cb := G.connectedComponentMk ⟨b, hbH⟩
              have hbC : b ∈ cFin cb := mem_image.mpr ⟨⟨b, hbH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
              have hne : c1 ≠ cb := fun h => (mem_sdiff.mp hb).2 (h ▸ hbC)
              exact hcFin_meet c1 cb hne a ha b hbC)
            (two_disjoint_of_comp_gt_one c1 (by rw [hc1_3]; decide))
          exact hno5 (color_of_extend hHK hcol4 (by rw [card_sdiff_of_subset hHK, hH12]; omega))
        · push Not at hex3
          have hall_ge5 : ∀ c ∈ oddComps, 5 ≤ (cFin c).card := fun c hc => by
            have hnot1 : c ∉ singles := fun h => by have := card_pos.mpr ⟨c, h⟩; omega
            have hge3 := hodd_ge3 c (mem_sdiff.mpr ⟨hc, hnot1⟩)
            have hne3 := hex3 c hc; obtain ⟨k, hk⟩ := (mem_filter.mp hc).2
            rw [hcFin_card, hk] at hge3 hne3 ⊢; omega
          obtain ⟨c1, hc1, c2, hc2, h12⟩ := one_lt_card.mp (by omega : 1 < oddComps.card)
          have hsum_le12 : (cFin c1).card + (cFin c2).card ≤ 12 := by
            have hs := sum_le_sum_of_subset_of_nonneg (f := fun c => (cFin c).card) (show ({c1, c2} : Finset Comp) ⊆ univ from subset_univ _) fun _ _ _ => Nat.zero_le _
            rw [sum_pair h12, hcard_split, hH12] at hs; exact hs
          have h1ge5 := hall_ge5 c1 hc1; have h2ge5 := hall_ge5 c2 hc2
          obtain ⟨k1, hk1⟩ := (mem_filter.mp hc1).2; obtain ⟨k2, hk2⟩ := (mem_filter.mp hc2).2
          rw [← hcFin_card] at hk1 hk2
          have hex5 : ∃ c ∈ oddComps, (cFin c).card = 5 := if h15 : (cFin c1).card = 5 then ⟨c1, hc1, h15⟩ else ⟨c2, hc2, by omega⟩
          obtain ⟨c5, _, hc5_5⟩ := hex5
          let C1 := cFin c5; let C2 := H \ C1
          have hC2_7 : C2.card = 7 := by rw [card_sdiff_of_subset (hcFin_sub c5), hH12, hc5_5]
          exact no_m12_57 h3H hlinH hc5_5 hC2_7 disjoint_sdiff (union_sdiff_of_subset (hcFin_sub c5))
            (fun a ha b hb => by
              have hbH := (mem_sdiff.mp hb).1; let cb := G.connectedComponentMk ⟨b, hbH⟩
              have hbC : b ∈ cFin cb := mem_image.mpr ⟨⟨b, hbH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
              have hne : c5 ≠ cb := fun h => (mem_sdiff.mp hb).2 (show b ∈ cFin c5 from h ▸ hbC)
              exact hcFin_meet c5 cb hne a ha b hbC)
            (two_disjoint_of_comp_gt_one c5 (by rw [hc5_5]; decide))

end Tutte12

private lemma paired6_or_seven_clique_or_univ {K : Spc} (hK12 : K.card ≤ 12)
    (h3 : ∀ a ∈ K, a.card = 3)
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (hno5 : ¬ ∃ c : ↑K → Fin 5, ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hnotp6 : ¬ ∃ c : ↑K → Fin 6, (∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin 6, (univ.filter fun A : ↑K => c A = i).card ≤ 2) :
    (∃ F ⊆ K, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) ∨
    (K.card = 12 ∧ ∃ b ∈ K, ∀ a ∈ K, (b ∩ a).Nonempty) ∨
    (∃ (H : Spc) (W1 : Blk),
      H ⊆ K ∧ H.card = 10 ∧ W1.card = 9 ∧ (∀ a ∈ H, a ⊆ W1) ∧
      (∀ v ∈ W1, 3 ≤ (K.filter fun a => v ∈ a).card) ∧
      ∃ cH : ↑H → Fin 4, (∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → cH A ≠ cH B) ∧
        (univ.filter fun A : ↑H => cH A = 0).card ≤ 1) := by
  rcases Tutte12.not_paired6_le12_violator_or_univ_full hK12 h3 hlin hno5 hnotp6 with
    ⟨H, hHK, hH7, hH9, Comps, hCsub, hCdisj, hCmeet, hCbig, hE_meet, hE_disj, h14⟩ |
    ⟨hKeq12, b, hbK, hmeet⟩ |
    hten
  · let S1 := Comps.filter fun C => C.card = 1
    let Sbig := Comps.filter fun C => 1 < C.card
    have hComps_part : Comps = S1 ∪ Sbig := by
      ext C; simp only [S1, Sbig, mem_union, mem_filter]
      constructor
      · intro hC
        have hodd := (hCsub C hC).2
        have hpos : 1 ≤ C.card := by rcases hodd with ⟨k, hk⟩; omega
        by_cases h1 : C.card = 1; exact Or.inl ⟨hC, h1⟩; exact Or.inr ⟨hC, by omega⟩
      · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
    have hS1_Sbig_disj : Disjoint S1 Sbig := by
      rw [disjoint_left]; intro C h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hbi_sub : Comps.biUnion id ⊆ H := biUnion_subset.mpr fun C hC => (hCsub C hC).1
    have hsum_le : S1.card + 3 * Sbig.card ≤ H.card := by
      have hle := card_le_card hbi_sub
      rw [card_biUnion (t := id) (fun C1 h1 C2 h2 hne => hCdisj C1 h1 C2 h2 hne), hComps_part,
        sum_union hS1_Sbig_disj] at hle
      dsimp only [id] at hle
      have hs1 : ∑ C ∈ S1, C.card = S1.card := by
        rw [sum_congr rfl fun C hC => (mem_filter.mp hC).2, sum_const, smul_eq_mul, mul_one]
      have hsbig : 3 * Sbig.card ≤ ∑ C ∈ Sbig, C.card := by
        calc 3 * Sbig.card = ∑ _ ∈ Sbig, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ Sbig, C.card := sum_le_sum fun C hC => by
                have hodd := (hCsub C (mem_filter.mp hC).1).2
                have hgt := (mem_filter.mp hC).2
                rcases hodd with ⟨k, hk⟩; omega
      omega
    have hComps_card : Comps.card = S1.card + Sbig.card := by
      rw [hComps_part, card_union_of_disjoint hS1_Sbig_disj]
    let F1 : Spc := S1.biUnion id
    have hF1_card : F1.card = S1.card := by
      dsimp only [F1]
      rw [card_biUnion (t := id) (fun C1 h1 C2 h2 hne => hCdisj C1 (mem_filter.mp h1).1 C2 (mem_filter.mp h2).1 hne)]
      dsimp only [id]
      rw [sum_congr rfl fun C hC => (mem_filter.mp hC).2, sum_const, smul_eq_mul, mul_one]
    have hF1_sub : F1 ⊆ K := (biUnion_subset.mpr fun C hC => (hCsub C (mem_filter.mp hC).1).1).trans hHK
    have hF1_cliq : ∀ a ∈ F1, ∀ b ∈ F1, a ≠ b → (a ∩ b).Nonempty := fun a ha b hb hne => by
      obtain ⟨C1, hC1, haC1⟩ := mem_biUnion.mp ha
      obtain ⟨C2, hC2, hbC2⟩ := mem_biUnion.mp hb
      have hneC : C1 ≠ C2 := fun h => by
        obtain ⟨x, hx⟩ := card_eq_one.mp (mem_filter.mp hC1).2
        have h1 : a = x := mem_singleton.mp (hx ▸ haC1)
        have h2 : b = x := mem_singleton.mp (hx ▸ (h ▸ hbC2))
        exact hne (h1.trans h2.symm)
      exact hCmeet C1 (mem_filter.mp hC1).1 C2 (mem_filter.mp hC2).1 hneC a haC1 b hbC2
    have hF1_hit_big : ∀ C ∈ Sbig, Disjoint F1 C ∧ ∀ a ∈ F1, ∀ b ∈ C, (a ∩ b).Nonempty := fun C hC => by
      refine ⟨?_, fun a ha b hb => ?_⟩
      · rw [disjoint_left]; intro a ha1 haC
        obtain ⟨C1, hC1, haC1⟩ := mem_biUnion.mp ha1
        have hneC : C1 ≠ C := fun h => disjoint_left.mp hS1_Sbig_disj hC1 (h ▸ hC)
        exact disjoint_left.mp (hCdisj C1 (mem_filter.mp hC1).1 C (mem_filter.mp hC).1 hneC) haC1 haC
      · obtain ⟨C1, hC1, haC1⟩ := mem_biUnion.mp ha
        have hneC : C1 ≠ C := fun h => disjoint_left.mp hS1_Sbig_disj hC1 (h ▸ hC)
        exact hCmeet C1 (mem_filter.mp hC1).1 C (mem_filter.mp hC).1 hneC a haC1 b hb
    have hF1_hit_E : ∀ b ∈ H \ Comps.biUnion id, b ∉ F1 ∧ ∀ a ∈ F1, (a ∩ b).Nonempty := fun b hb => by
      refine ⟨fun hbF => ?_, fun a ha => ?_⟩
      · obtain ⟨C1, hC1, hbC1⟩ := mem_biUnion.mp hbF
        exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨C1, (mem_filter.mp hC1).1, hbC1⟩)
      · obtain ⟨C1, hC1, haC1⟩ := mem_biUnion.mp ha
        exact hE_meet C1 (mem_filter.mp hC1).1 b hb a haC1
    -- Case 1: S1.card >= 7 => 7-clique!
    by_cases h7 : 7 ≤ S1.card
    · obtain ⟨Q, hQF, hQ7⟩ := exists_subset_card_eq (by omega : 7 ≤ F1.card)
      exact Or.inl ⟨Q, hQF.trans hF1_sub, hQ7, fun a ha b hb => hF1_cliq a (hQF ha) b (hQF hb)⟩
    -- Case 2: 5 <= S1.card <= 6 => either Sbig nonempty or E = H \ Comps.biUnion id nonempty => 5-clique hitting disjoint pair!
    by_cases h5 : 5 ≤ S1.card
    · exfalso
      obtain ⟨F5, hF5sub, hF5c⟩ := exists_subset_card_eq (by omega : 5 ≤ F1.card)
      have hF5K : F5 ⊆ K := hF5sub.trans hF1_sub
      by_cases hSbig0 : Sbig.card = 0
      · have hbi_eq : (Comps.biUnion id).card = S1.card := by
          rw [card_biUnion (t := id) (fun C1 h1 C2 h2 hne => hCdisj C1 h1 C2 h2 hne), hComps_part,
            sum_union hS1_Sbig_disj, card_eq_zero.mp hSbig0, sum_empty, add_zero]
          dsimp only [id]
          rw [sum_congr rfl fun C hC => (mem_filter.mp hC).2, sum_const, smul_eq_mul, mul_one]
        have hEne : (H \ Comps.biUnion id).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hbi_sub, hbi_eq]; omega)
        obtain ⟨a, haE, b, hbE, hab⟩ := hE_disj hEne
        have haK : a ∈ K := hHK (mem_sdiff.mp haE).1
        have hbK : b ∈ K := hHK (mem_sdiff.mp hbE).1
        exact no_five_clique_hitting_disjoint_pair hF5c (h3 a haK) (h3 b hbK) hab
          (fun T hT => h3 T (hF5K hT)) (fun T1 h1 T2 h2 => hlin T1 (hF5K h1) T2 (hF5K h2))
          (fun T1 h1 T2 h2 => hF1_cliq T1 (hF5sub h1) T2 (hF5sub h2))
          (fun T hT => (hF1_hit_E a haE).2 T (hF5sub hT))
          (fun T hT => hlin T (hF5K hT) a haK (fun h => (hF1_hit_E a haE).1 (h ▸ hF5sub hT)))
          (fun T hT => (hF1_hit_E b hbE).2 T (hF5sub hT))
          (fun T hT => hlin T (hF5K hT) b hbK (fun h => (hF1_hit_E b hbE).1 (h ▸ hF5sub hT)))
      · obtain ⟨C, hC_in⟩ := card_pos.mp (by omega : 0 < Sbig.card)
        have hC_comp : C ∈ Comps := (mem_filter.mp hC_in).1
        obtain ⟨a, haC, b, hbC, hab⟩ := hCbig C hC_comp (mem_filter.mp hC_in).2
        obtain ⟨hF1C_disj, hF1C_meet⟩ := hF1_hit_big C hC_in
        exact no_five_clique_hitting_disjoint_pair hF5c (h3 a (hHK ((hCsub C hC_comp).1 haC)))
          (h3 b (hHK ((hCsub C hC_comp).1 hbC))) hab
          (fun T hT => h3 T (hF5K hT)) (fun T1 h1 T2 h2 => hlin T1 (hF5K h1) T2 (hF5K h2))
          (fun T1 h1 T2 h2 => hF1_cliq T1 (hF5sub h1) T2 (hF5sub h2))
          (fun T hT => hF1C_meet T (hF5sub hT) a haC)
          (fun T hT => hlin T (hF5K hT) a (hHK ((hCsub C hC_comp).1 haC)) (fun h => disjoint_left.mp hF1C_disj (hF5sub hT) (h ▸ haC)))
          (fun T hT => hF1C_meet T (hF5sub hT) b hbC)
          (fun T hT => hlin T (hF5K hT) b (hHK ((hCsub C hC_comp).1 hbC)) (fun h => disjoint_left.mp hF1C_disj (hF5sub hT) (h ▸ hbC)))
    -- Case 3: S1.card <= 4 => Sbig.card ∈ {1, 2}!
    have hSbig_le2 : Sbig.card ≤ 2 := by omega
    have hSbig_ge1 : 1 ≤ Sbig.card := by omega
    by_cases hSbig1 : Sbig.card = 1
    · exfalso
      have hS1_4 : S1.card = 4 := by omega
      have hH_9 : H.card = 9 := by omega
      obtain ⟨C, hCeq⟩ := card_eq_one.mp hSbig1
      have hC_in : C ∈ Sbig := hCeq ▸ mem_singleton_self C
      have hC_comp : C ∈ Comps := (mem_filter.mp hC_in).1
      obtain ⟨a, haC, b, hbC, hab⟩ := hCbig C hC_comp (mem_filter.mp hC_in).2
      obtain ⟨hF1C_disj, hF1C_meet⟩ := hF1_hit_big C hC_in
      have hbi_card : (Comps.biUnion id).card = 4 + C.card := by
        rw [card_biUnion (t := id) (fun C1 h1 C2 h2 hne => hCdisj C1 h1 C2 h2 hne), hComps_part,
          sum_union hS1_Sbig_disj, hCeq, sum_singleton]
        dsimp only [id]
        rw [sum_congr rfl fun D hD => (mem_filter.mp hD).2, sum_const, smul_eq_mul, mul_one, hS1_4]
      by_cases hC3 : C.card = 3
      · -- E = H \ Comps.biUnion id has card 9 - 7 = 2 > 0 => pick e0 ∈ E, then insert e0 F1 is a 5-clique hitting {a, b}!
        have hEne : (H \ Comps.biUnion id).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hbi_sub, hbi_card, hC3, hH_9]; decide)
        obtain ⟨e0, he0E⟩ := hEne
        have he0K : e0 ∈ K := hHK (mem_sdiff.mp he0E).1
        have he0_notF : e0 ∉ F1 := (hF1_hit_E e0 he0E).1
        have he0_notC : e0 ∉ C := fun h => (mem_sdiff.mp he0E).2 (mem_biUnion.mpr ⟨C, hC_comp, h⟩)
        let F5 := insert e0 F1
        have hF5c : F5.card = 5 := by rw [card_insert_of_notMem he0_notF, hF1_card, hS1_4]
        have hF5K : F5 ⊆ K := insert_subset he0K hF1_sub
        have hF5_cliq : ∀ T1 ∈ F5, ∀ T2 ∈ F5, T1 ≠ T2 → (T1 ∩ T2).Nonempty := fun T1 h1 T2 h2 hne => by
          rcases mem_insert.mp h1 with h1e | h1' <;> rcases mem_insert.mp h2 with h2e | h2'
          · exact absurd (h1e.trans h2e.symm) hne
          · rw [h1e, inter_comm]; exact (hF1_hit_E e0 he0E).2 T2 h2'
          · rw [h2e]; exact (hF1_hit_E e0 he0E).2 T1 h1'
          · exact hF1_cliq T1 h1' T2 h2' hne
        have hF5_hit : ∀ T ∈ F5, ∀ S ∈ C, (T ∩ S).Nonempty := fun T hT S hS => by
          rcases mem_insert.mp hT with hTe | hT'
          · rw [hTe, inter_comm]; exact hE_meet C hC_comp e0 he0E S hS
          · exact hF1C_meet T hT' S hS
        have hF5_disjC : Disjoint F5 C := disjoint_insert_left.mpr ⟨he0_notC, hF1C_disj⟩
        exact no_five_clique_hitting_disjoint_pair hF5c (h3 a (hHK ((hCsub C hC_comp).1 haC)))
          (h3 b (hHK ((hCsub C hC_comp).1 hbC))) hab
          (fun T hT => h3 T (hF5K hT)) (fun T1 h1 T2 h2 => hlin T1 (hF5K h1) T2 (hF5K h2))
          hF5_cliq
          (fun T hT => hF5_hit T hT a haC)
          (fun T hT => hlin T (hF5K hT) a (hHK ((hCsub C hC_comp).1 haC)) (fun h => disjoint_left.mp hF5_disjC hT (h ▸ haC)))
          (fun T hT => hF5_hit T hT b hbC)
          (fun T hT => hlin T (hF5K hT) b (hHK ((hCsub C hC_comp).1 hbC)) (fun h => disjoint_left.mp hF5_disjC hT (h ▸ hbC)))
      · have hC5 : C.card = 5 := by
          have hC_odd := (hCsub C hC_comp).2
          have hC_gt := (mem_filter.mp hC_in).2
          have hle := card_le_card hbi_sub
          rw [hbi_card, hH_9] at hle
          rcases hC_odd with ⟨k, hk⟩; omega
        exact no_four_clique_hitting_five_comp hF1_sub ((hCsub C hC_comp).1.trans hHK) hF1C_disj
          (hF1_card.trans hS1_4) hC5 haC hbC hab h3 hlin hF1_cliq hF1C_meet
    · have hSbig2 : Sbig.card = 2 := by omega
      have hS1_3 : S1.card = 3 := by omega
      obtain ⟨C1, C2, hC12, hSbig_eq⟩ := card_eq_two.mp hSbig2
      have hC1_in : C1 ∈ Sbig := hSbig_eq ▸ mem_insert_self C1 {C2}
      have hC2_in : C2 ∈ Sbig := hSbig_eq ▸ mem_insert_of_mem (mem_singleton_self C2)
      have hC1_c := (mem_filter.mp hC1_in).1; have hC2_c := (mem_filter.mp hC2_in).1
      have hC12_3 : C1.card = 3 ∧ C2.card = 3 := by
        have h1_odd := (hCsub C1 hC1_c).2; have h1_gt := (mem_filter.mp hC1_in).2
        have h2_odd := (hCsub C2 hC2_c).2; have h2_gt := (mem_filter.mp hC2_in).2
        have hle := card_le_card hbi_sub
        rw [card_biUnion (t := id) (fun D1 h1 D2 h2 hne => hCdisj D1 h1 D2 h2 hne), hComps_part,
          sum_union hS1_Sbig_disj, hSbig_eq, sum_pair hC12] at hle
        dsimp only [id] at hle
        have hs1 : ∑ D ∈ S1, D.card = S1.card := by
          rw [sum_congr rfl fun D hD => (mem_filter.mp hD).2, sum_const, smul_eq_mul, mul_one]
        rcases h1_odd with ⟨k1, hk1⟩; rcases h2_odd with ⟨k2, hk2⟩; omega
      exact Or.inl (seven_clique_of_three_plus_two_threes hF1_sub ((hCsub C1 hC1_c).1.trans hHK) ((hCsub C2 hC2_c).1.trans hHK)
        (hF1_hit_big C1 hC1_in).1 (hF1_hit_big C2 hC2_in).1 (hCdisj C1 hC1_c C2 hC2_c hC12)
        (hF1_card.trans hS1_3) hC12_3.1 hC12_3.2
        (hCbig C1 hC1_c (mem_filter.mp hC1_in).2) (hCbig C2 hC2_c (mem_filter.mp hC2_in).2)
        h3 hlin hF1_cliq (hF1_hit_big C1 hC1_in).2 (hF1_hit_big C2 hC2_in).2
        (hCmeet C1 hC1_c C2 hC2_c hC12))
  · exact Or.inr (Or.inl ⟨hKeq12, b, hbK, hmeet⟩)
  · exact Or.inr (Or.inr hten)




end E19H4H3H4H2R1H4R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1

open Finset E19NineStar E19H4H3H4H2R1H4R1

/-- Two degree-1 vertices with `8 ≤ |T| ≤ 12` and a paired 6-coloring. -/
def H1 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  8 ≤ T.card → T.card ≤ 12 →
  (∃ c : ↑T → Fin 6,
    (∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
    ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2) →
  SaturatedRecovery T

/-- Two degree-1 vertices with `8 ≤ |T| ≤ 12` containing a 7-clique (Fano plane). -/
def H2 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  8 ≤ T.card → T.card ≤ 12 →
  (∃ F ⊆ T, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) →
  SaturatedRecovery T

/-- Two degree-1 vertices with `|T| = 12` containing a universal triple. -/
def H3 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  T.card = 12 → (∃ b ∈ T, ∀ a ∈ T, (b ∩ a).Nonempty) →
  SaturatedRecovery T

/-- Two degree-1 vertices with `8 ≤ |T| ≤ 12` containing a 4-colorable 10-triple subsystem on 9 points. -/
def H4 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  8 ≤ T.card → T.card ≤ 12 →
  (∃ (H : Finset (Finset (Fin 12))) (W1 : Finset (Fin 12)),
    H ⊆ T ∧ H.card = 10 ∧ W1.card = 9 ∧ (∀ a ∈ H, a ⊆ W1) ∧
    (∀ v ∈ W1, 3 ≤ d T v) ∧
    ∃ cH : ↑H → Fin 4, (∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → cH A ≠ cH B) ∧
      (univ.filter fun A : ↑H => cH A = 0).card ≤ 1) →
  SaturatedRecovery T

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 T hT x y hyx hx hy h8 h12
  by_cases hp6 : ∃ c : ↑T → Fin 6,
      (∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2
  · exact h1 T hT x y hyx hx hy h8 h12 hp6
  · rcases paired6_or_seven_clique_or_univ h12 (Packing.size hT) (Packing.linear hT) (Packing.noFive hT) hp6 with
      hfano | ⟨h12eq, huniv⟩ | hten
    · exact h2 T hT x y hyx hx hy h8 h12 hfano
    · exact h3 T hT x y hyx hx hy h12eq huniv
    · exact h4 T hT x y hyx hx hy h8 h12 hten

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1
