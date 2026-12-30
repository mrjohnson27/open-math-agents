import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1

/-! Reduction for unique degree-1 saturated packings with `|R| ≤ 4`:
split into `10 ≤ |T| ≤ 14` and `|T| = 15` (which forces `|R| ≤ 2` and `|R| = 2 → R ∩ t_x = ∅`). -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace E19H4H3H4H1R1H1R1

open E19NineStar

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B

private lemma deg_le_five {T : S} (hT : Packing T) (v : V) : d T v ≤ 5 := by
  have hdisj : (T.filter fun e => v ∈ e : Set B).PairwiseDisjoint (fun e => e.erase v) := by
    intro a ha b hb hne
    change Disjoint (a.erase v) (b.erase v)
    rw [Finset.disjoint_left]
    intro w hwa hwb
    have ha' := Finset.mem_coe.mp ha
    have hb' := Finset.mem_coe.mp hb
    have hwa' := mem_erase.mp hwa
    have hwb' := mem_erase.mp hwb
    have hsub : ({v, w} : B) ⊆ a ∩ b := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha').2, (mem_filter.mp hb').2⟩
      · exact mem_inter.mpr ⟨hwa'.2, hwb'.2⟩
    have h2 : 2 ≤ (a ∩ b).card := by
      have := card_le_card hsub
      rwa [card_pair hwa'.1.symm] at this
    have h1 := Packing.linear hT a (mem_filter.mp ha').1 b (mem_filter.mp hb').1 hne
    omega
  have hsub : ((T.filter fun e => v ∈ e).biUnion fun e => e.erase v) ⊆ univ.erase v := by
    intro w hw
    obtain ⟨e, _, hwe⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwe).1, mem_univ _⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdisj] at hcard
  have hsum : ∑ e ∈ T.filter (fun e => v ∈ e), (e.erase v).card = 2 * d T v := by
    calc
      ∑ e ∈ T.filter (fun e => v ∈ e), (e.erase v).card
          = ∑ _e ∈ T.filter (fun e => v ∈ e), 2 := by
            apply sum_congr rfl
            intro e he
            rw [card_erase_of_mem (mem_filter.mp he).2, Packing.size hT e (mem_filter.mp he).1]
      _ = 2 * d T v := by
            rw [sum_const, smul_eq_mul, mul_comm]
  rw [hsum, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hcard
  omega

private lemma sum_deg {T : S} (hT : Packing T) : ∑ v : V, d T v = 3 * T.card := by
  have h1 : ∑ v : V, d T v = ∑ e ∈ T, e.card := by
    simp only [d, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← card_filter]
    congr 1; ext v; simp
  rw [h1]
  calc
    ∑ e ∈ T, e.card = ∑ _e ∈ T, 3 := sum_congr rfl (fun e he => Packing.size hT e he)
    _ = 3 * T.card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma star_erase_disj {T : S} (hT : Packing T) (v : V) :
    (T.filter (fun e => v ∈ e) : Set B).PairwiseDisjoint (fun e => e.erase v) := by
  intro a ha b hb hne
  change Disjoint (a.erase v) (b.erase v)
  rw [Finset.disjoint_left]
  intro w hwa hwb
  have ha' := Finset.mem_coe.mp ha
  have hb' := Finset.mem_coe.mp hb
  have hwa' := mem_erase.mp hwa
  have hwb' := mem_erase.mp hwb
  have hsub : ({v, w} : B) ⊆ a ∩ b := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_inter.mpr ⟨(mem_filter.mp ha').2, (mem_filter.mp hb').2⟩
    · exact mem_inter.mpr ⟨hwa'.2, hwb'.2⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    have := card_le_card hsub
    rwa [card_pair hwa'.1.symm] at this
  have h1 := Packing.linear hT a (mem_filter.mp ha').1 b (mem_filter.mp hb').1 hne
  omega

private lemma nbrs_card {T : S} (hT : Packing T) (v : V) :
    ((T.filter fun e => v ∈ e).biUnion fun e => e.erase v).card = 2 * d T v := by
  rw [card_biUnion (star_erase_disj hT v)]
  calc
    ∑ e ∈ T.filter (fun e => v ∈ e), (e.erase v).card
        = ∑ _e ∈ T.filter (fun e => v ∈ e), 2 := by
          apply sum_congr rfl
          intro e he
          rw [card_erase_of_mem (mem_filter.mp he).2, Packing.size hT e (mem_filter.mp he).1]
    _ = 2 * d T v := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma deg_five_covers_all_other {T : S} (hT : Packing T) {x : V} (hx : d T x = 1)
    {tx : B} (htx : tx ∈ T) (hxtx : x ∈ tx)
    {v : V} (hv : v ∉ tx) (hdv : d T v = 5) :
    ∀ w : V, w ≠ x → w ≠ v → ∃ t ∈ T, v ∈ t ∧ w ∈ t := by
  have hvx : v ≠ x := fun h => hv (h ▸ hxtx)
  let Nv : B := (T.filter fun e => v ∈ e).biUnion fun e => e.erase v
  have hNv_sub : Nv ⊆ (univ.erase x).erase v := by
    intro w hw
    obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
    have htT := (mem_filter.mp ht).1
    have hvt := (mem_filter.mp ht).2
    have hwv := (mem_erase.mp hwt).1
    have hwx : w ≠ x := by
      intro hwx'
      have htx_eq : t = tx := by
        have h1 : (T.filter fun e => x ∈ e).card = 1 := hx
        have hxt : x ∈ t := hwx' ▸ (mem_erase.mp hwt).2
        have ht_in : t ∈ T.filter fun e => x ∈ e := mem_filter.mpr ⟨htT, hxt⟩
        have htx_in : tx ∈ T.filter fun e => x ∈ e := mem_filter.mpr ⟨htx, hxtx⟩
        exact card_le_one.mp (le_of_eq h1) t ht_in tx htx_in
      exact hv (htx_eq ▸ hvt)
    exact mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwx, mem_univ _⟩⟩
  have hNv_card : Nv.card = 10 := by rw [nbrs_card hT v, hdv]
  have htarget_card : ((univ.erase x).erase v).card = 10 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hvx, mem_univ _⟩),
      card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  have hNv_eq : Nv = (univ.erase x).erase v :=
    eq_of_subset_of_card_le hNv_sub (by rw [hNv_card, htarget_card])
  intro w hwx hwv
  have hwNv : w ∈ Nv := hNv_eq ▸ mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwx, mem_univ _⟩⟩
  obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hwNv
  exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2, (mem_erase.mp hwt).2⟩

private lemma sum_deg_bound_of_deg5_le {T : S} (hT : Packing T) {x : V} (hx : d T x = 1)
    (huniq : ∀ y, d T y = 1 → y = x)
    (h15 : T.card = 15) :
    let R := univ.filter fun y => y ≠ x ∧ d T y = 2
    let F5 := univ.filter fun y => y ≠ x ∧ d T y = 5
    2 * R.card ≤ F5.card := by
  intro R F5
  have htot := sum_deg hT
  rw [h15] at htot
  have hrest : ∑ v ∈ univ.erase x, d T v = 44 := by
    have := add_sum_erase (univ : B) (fun v => d T v) (mem_univ x)
    omega
  have hle : ∑ v ∈ univ.erase x, d T v ≤
      ∑ v ∈ univ.erase x, (if d T v = 2 then 2 else if d T v = 5 then 5 else 4) := by
    apply sum_le_sum
    intro v hv
    have hvx : v ≠ x := (mem_erase.mp hv).1
    have hge1 := Packing.full hT v
    have hne1 : d T v ≠ 1 := fun h => hvx (huniq v h)
    have hle5 := deg_le_five hT v
    split_ifs <;> omega
  have hsplit :
      (∑ v ∈ univ.erase x, (if d T v = 2 then 2 else if d T v = 5 then 5 else 4)) + 2 * R.card =
      4 * 11 + F5.card := by
    have hcalc : ∀ v ∈ univ.erase x,
        (if d T v = 2 then 2 else if d T v = 5 then 5 else 4) +
        (if d T v = 2 then 2 else 0) =
        4 + (if d T v = 5 then 1 else 0) := by
      intro v _
      by_cases h2 : d T v = 2
      · simp [h2]
      · by_cases h5 : d T v = 5 <;> simp [h2, h5]
    have hs := sum_congr rfl hcalc
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
      card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hs
    have hR : ∑ v ∈ univ.erase x, (if d T v = 2 then 2 else 0) = 2 * R.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      congr 2; ext v; simp [R, and_comm]
    have hF : ∑ v ∈ univ.erase x, (if d T v = 5 then 1 else 0) = F5.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext v; simp [F5, and_comm]
    rw [hR, hF] at hs
    omega
  omega

private lemma m15_R_bounds {T : S} (hT : Packing T) {x : V} (hx : d T x = 1)
    (huniq : ∀ y, d T y = 1 → y = x) (h15 : T.card = 15) :
    (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 2 ∧
    ((univ.filter fun y => y ≠ x ∧ d T y = 2).card = 2 →
      ∀ y, d T y = 2 → ∀ t ∈ T, x ∈ t → y ∉ t) := by
  let R := univ.filter fun y => y ≠ x ∧ d T y = 2
  let F5 := univ.filter fun y => y ≠ x ∧ d T y = 5
  have h2R_le_F5 : 2 * R.card ≤ F5.card := sum_deg_bound_of_deg5_le hT hx huniq h15
  obtain ⟨tx, htx_mem⟩ := card_pos.mp (by rw [show (T.filter fun e => x ∈ e).card = 1 from hx]; decide)
  have htxT : tx ∈ T := (mem_filter.mp htx_mem).1
  have hxtx : x ∈ tx := (mem_filter.mp htx_mem).2
  have htx_uniq : ∀ t ∈ T, x ∈ t → t = tx := fun t ht hxt => by
    have ht_in : t ∈ T.filter fun e => x ∈ e := mem_filter.mpr ⟨ht, hxt⟩
    exact card_le_one.mp (le_of_eq hx) t ht_in tx htx_mem
  have hno_R_in_tx : 2 ≤ R.card → ∀ y, d T y = 2 → y ∉ tx := by
    intro hR2 y hdy hytx
    have hyx : y ≠ x := fun h => by rw [h] at hdy; omega
    let Ny : B := (T.filter fun e => y ∈ e).biUnion fun e => e.erase y
    have hNy_card : Ny.card = 4 := by rw [nbrs_card hT y, hdy]
    have hF5_sub : F5 ⊆ Ny.erase x := by
      intro v hv
      have hvx := (mem_filter.mp hv).2.1
      have hdv5 := (mem_filter.mp hv).2.2
      refine mem_erase.mpr ⟨hvx, ?_⟩
      by_cases hvtx : v ∈ tx
      · exact mem_biUnion.mpr ⟨tx, mem_filter.mpr ⟨htxT, hytx⟩,
          mem_erase.mpr ⟨fun h => by rw [h] at hdv5; omega, hvtx⟩⟩
      · obtain ⟨t, htT, hvt, hyt⟩ := deg_five_covers_all_other hT hx htxT hxtx hvtx hdv5 y hyx
          (fun h => by rw [h] at hdy; omega)
        exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨htT, hyt⟩,
          mem_erase.mpr ⟨fun h => by rw [h] at hdv5; omega, hvt⟩⟩
    have hxNy : x ∈ Ny := mem_biUnion.mpr ⟨tx, mem_filter.mpr ⟨htxT, hytx⟩,
      mem_erase.mpr ⟨hyx.symm, hxtx⟩⟩
    have hF5_le3 : F5.card ≤ 3 := by
      have := card_le_card hF5_sub
      rw [card_erase_of_mem hxNy, hNy_card] at this
      exact this
    omega
  refine ⟨?_, fun hR2 y hdy t ht hxt => by
    change R.card = 2 at hR2
    rw [htx_uniq t ht hxt]
    exact hno_R_in_tx (by omega) y hdy⟩
  by_contra! hR3
  change 3 ≤ R.card at hR3
  have hR_out : ∀ y ∈ R, y ∉ tx := fun y hy => hno_R_in_tx (by omega) y (mem_filter.mp hy).2.2
  let D5 := (univ \ tx).filter fun v => d T v = 5
  have hD5_ge4 : 4 ≤ D5.card := by
    have hsub : F5 ⊆ D5 ∪ tx.erase x := by
      intro v hv
      have hvx := (mem_filter.mp hv).2.1
      have hdv5 := (mem_filter.mp hv).2.2
      by_cases hvtx : v ∈ tx
      · exact mem_union_right _ (mem_erase.mpr ⟨hvx, hvtx⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvtx⟩, hdv5⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hxtx, Packing.size hT tx htxT] at h1
    omega
  have htx_deg5 : ∀ a ∈ tx.erase x, d T a = 5 := by
    -- First show D5.card ≤ 4 by picking any y ∈ R
    obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < R.card)
    have hD5_le4 : D5.card ≤ 4 := by
      let Ny0 : B := (T.filter fun e => y0 ∈ e).biUnion fun e => e.erase y0
      have hsub : D5 ⊆ Ny0 := by
        intro v hv
        have hvtx := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hdv5 := (mem_filter.mp hv).2
        have hy0x := (mem_filter.mp hy0).2.1
        have hdy0 := (mem_filter.mp hy0).2.2
        have hyv : y0 ≠ v := fun h => by rw [h] at hdy0; omega
        obtain ⟨t, htT, hvt, hyt⟩ := deg_five_covers_all_other hT hx htxT hxtx hvtx hdv5 y0 hy0x hyv
        exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨htT, hyt⟩, mem_erase.mpr ⟨hyv.symm, hvt⟩⟩
      have := card_le_card hsub
      rw [nbrs_card hT y0, (mem_filter.mp hy0).2.2] at this
      exact this
    intro a ha
    by_contra hne5
    have hsub : F5 ⊆ D5 ∪ (tx.erase x).erase a := by
      intro v hv
      have hvx := (mem_filter.mp hv).2.1
      have hdv5 := (mem_filter.mp hv).2.2
      by_cases hvtx : v ∈ tx
      · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hne5 (h ▸ hdv5), mem_erase.mpr ⟨hvx, hvtx⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvtx⟩, hdv5⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem ha, card_erase_of_mem hxtx, Packing.size hT tx htxT] at h1
    omega
  -- Pick a ∈ tx.erase x: d T a = 5, so a has 4 triples outside tx covering 8 points of univ \ tx,
  -- none of which can be in R (since every y ∈ R has Ny = D5 and a ∉ D5)!
  obtain ⟨a, ha⟩ := card_pos.mp (by rw [card_erase_of_mem hxtx, Packing.size hT tx htxT]; decide)
  have hda5 : d T a = 5 := htx_deg5 a ha
  have hatx : a ∈ tx := (mem_erase.mp ha).2
  have hax : a ≠ x := (mem_erase.mp ha).1
  let Na : B := ((T.filter fun e => a ∈ e).erase tx).biUnion fun e => e.erase a
  have hNa_card : Na.card = 8 := by
    have hdisj : (((T.filter fun e => a ∈ e).erase tx : S) : Set B).PairwiseDisjoint (fun e => e.erase a) :=
      (star_erase_disj hT a).subset (fun e he => mem_of_mem_erase he)
    rw [card_biUnion hdisj]
    calc
      ∑ e ∈ (T.filter fun e => a ∈ e).erase tx, (e.erase a).card
          = ∑ _e ∈ (T.filter fun e => a ∈ e).erase tx, 2 := by
            apply sum_congr rfl
            intro e he
            have he' := mem_of_mem_erase he
            rw [card_erase_of_mem (mem_filter.mp he').2, Packing.size hT e (mem_filter.mp he').1]
      _ = 2 * ((T.filter fun e => a ∈ e).erase tx).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = 8 := by
            rw [card_erase_of_mem (mem_filter.mpr ⟨htxT, hatx⟩)]
            change 2 * (d T a - 1) = 8; omega
  have hNa_sub : Na ⊆ (univ \ tx) \ R := by
    intro w hw
    obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
    have htn : t ≠ tx := (mem_erase.mp ht).1
    have htT : t ∈ T := (mem_filter.mp (mem_of_mem_erase ht)).1
    have hat : a ∈ t := (mem_filter.mp (mem_of_mem_erase ht)).2
    have hwa : w ≠ a := (mem_erase.mp hwt).1
    have hwt' : w ∈ t := (mem_erase.mp hwt).2
    have hw_not_tx : w ∉ tx := by
      intro h
      have hsub : ({a, w} : B) ⊆ t ∩ tx := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨hat, hatx⟩
        · exact mem_inter.mpr ⟨hwt', h⟩
      have h2 : 2 ≤ (t ∩ tx).card := by
        have := card_le_card hsub; rwa [card_pair hwa.symm] at this
      have h1 := Packing.linear hT t htT tx htxT htn
      omega
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hw_not_tx⟩, ?_⟩
    intro hwR
    -- w ∈ R has Ny_w = D5, which does not contain a (since a ∈ tx)
    let Nw : B := (T.filter fun e => w ∈ e).biUnion fun e => e.erase w
    have hD5_sub_Nw : D5 ⊆ Nw := by
      intro v hv
      have hvtx := (mem_sdiff.mp (mem_filter.mp hv).1).2
      have hdv5 := (mem_filter.mp hv).2
      have hwx := (mem_filter.mp hwR).2.1
      have hdw := (mem_filter.mp hwR).2.2
      have hwv : w ≠ v := fun h => by rw [h] at hdw; omega
      obtain ⟨t', ht'T, hvt', hwt''⟩ := deg_five_covers_all_other hT hx htxT hxtx hvtx hdv5 w hwx hwv
      exact mem_biUnion.mpr ⟨t', mem_filter.mpr ⟨ht'T, hwt''⟩, mem_erase.mpr ⟨hwv.symm, hvt'⟩⟩
    have hNw_card : Nw.card = 4 := by rw [nbrs_card hT w, (mem_filter.mp hwR).2.2]
    have hD5_eq_Nw : D5 = Nw := eq_of_subset_of_card_le hD5_sub_Nw (by omega)
    have haNw : a ∈ Nw := mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨htT, hwt'⟩, mem_erase.mpr ⟨hwa.symm, hat⟩⟩
    have haD5 : a ∈ D5 := hD5_eq_Nw.symm ▸ haNw
    exact (mem_sdiff.mp (mem_filter.mp haD5).1).2 hatx
  have hR_sub_out : R ⊆ univ \ tx := fun y hy => mem_sdiff.mpr ⟨mem_univ _, hR_out y hy⟩
  have h8 : 8 ≤ ((univ \ tx) \ R).card := hNa_card ▸ card_le_card hNa_sub
  rw [card_sdiff_of_subset hR_sub_out, card_sdiff_of_subset (subset_univ tx),
    card_univ, Fintype.card_fin, Packing.size hT tx htxT] at h8
  omega

end E19H4H3H4H1R1H1R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1

open E19NineStar E19H4H3H4H1R1H1R1

/-- Unique degree-1 packing with `10 ≤ |T| ≤ 14` and `|R| ≤ 4`. -/
def H1 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → 10 ≤ T.card → T.card ≤ 14 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 4 → SaturatedRecovery T

/-- Unique degree-1 packing with `|T| = 15`, `|R| ≤ 2`, and `|R| = 2 → R ∩ t_x = ∅`. -/
def H2 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → T.card = 15 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 2 →
  ((univ.filter fun y => y ≠ x ∧ d T y = 2).card = 2 →
    ∀ y, d T y = 2 → ∀ t ∈ T, x ∈ t → y ∉ t) →
  SaturatedRecovery T

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 T hT x hx huniq h10 hR
  by_cases h14 : T.card ≤ 14
  · exact h1 T hT x hx huniq h10 h14 hR
  · have h15 : T.card = 15 := by have := Packing.upper hT; omega
    obtain ⟨hR2, hout⟩ := m15_R_bounds hT hx huniq h15
    exact h2 T hT x hx huniq h15 hR2 hout

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
