import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1

/-! Proof of H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1: two degree-1 vertices with 8 ≤ |T| ≤ 12 and PairedSix at k = 6. -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace E19H4H3H4H2R1H4R1H1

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

private lemma deg_le_five {T : Spc} (hT : Packing T) (v : Pt) : d T v ≤ 5 := by
  have hdisj : (T.filter fun e => v ∈ e : Set Blk).PairwiseDisjoint (fun e => e.erase v) := by
    intro a ha b hb hne
    change Disjoint (a.erase v) (b.erase v)
    rw [Finset.disjoint_left]; intro w hwa hwb
    have ha' := Finset.mem_coe.mp ha; have hb' := Finset.mem_coe.mp hb
    have hwa' := mem_erase.mp hwa; have hwb' := mem_erase.mp hwb
    have hsub : ({v, w} : Blk) ⊆ a ∩ b := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha').2, (mem_filter.mp hb').2⟩
      · exact mem_inter.mpr ⟨hwa'.2, hwb'.2⟩
    have h2 : 2 ≤ (a ∩ b).card := (card_pair hwa'.1.symm) ▸ card_le_card hsub
    have h1 := Packing.linear hT a (mem_filter.mp ha').1 b (mem_filter.mp hb').1 hne
    omega
  have hsub : ((T.filter fun e => v ∈ e).biUnion fun e => e.erase v) ⊆ univ.erase v := by
    intro w hw; obtain ⟨e, _, hwe⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwe).1, mem_univ _⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdisj, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hcard
  have h2 : ∑ e ∈ T.filter (fun e => v ∈ e), (e.erase v).card = 2 * d T v := by
    rw [sum_congr rfl (g := fun _ => 2) (fun e he => by
      rw [card_erase_of_mem (mem_filter.mp he).2, Packing.size hT e (mem_filter.mp he).1])]
    rw [sum_const, smul_eq_mul, Nat.mul_comm]
  omega


private abbrev Triples (L : Spc) : Spc := L.filter fun a => 3 ≤ a.card
private abbrev Pairs (L : Spc) : Spc := L.filter fun a => a.card = 2

/- Basic properties of `complete T`, `Pairs (complete T)`, and `Compat6` -/

private lemma complete_props {T : Spc} (hT : Packing T) :
    (∀ a ∈ complete T, 2 ≤ a.card) ∧
    (∀ a ∈ complete T, ∀ b ∈ complete T, a ≠ b → (a ∩ b).card ≤ 1) ∧
    (∀ i j : Pt, i ≠ j → ∃ a ∈ complete T, i ∈ a ∧ j ∈ a) ∧
    (∀ a ∈ complete T, a.card ≤ 3) ∧
    Triples (complete T) = T ∧
    Pairs (complete T) = (univ.powersetCard 2).filter (fun e => ∀ a ∈ T, ¬ e ⊆ a) := by
  have hmem : ∀ a, a ∈ complete T ↔ a ∈ T ∨ (a.card = 2 ∧ ∀ t ∈ T, ¬ a ⊆ t) := by
    intro a; simp [complete, mem_powersetCard]
  have hs : ∀ a ∈ complete T, 2 ≤ a.card := fun a ha => by
    rcases (hmem a).mp ha with haT | ⟨ha2, _⟩
    · have := Packing.size hT a haT; omega
    · omega
  have hu : ∀ a ∈ complete T, a.card ≤ 3 := fun a ha => by
    rcases (hmem a).mp ha with haT | ⟨ha2, _⟩
    · exact (Packing.size hT a haT).le
    · omega
  have hl : ∀ a ∈ complete T, ∀ b ∈ complete T, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne => by
    rcases (hmem a).mp ha with haT | ⟨ha2, hna⟩ <;> rcases (hmem b).mp hb with hbT | ⟨hb2, hnb⟩
    · exact Packing.linear hT a haT b hbT hne
    · by_contra! h2
      have hsub : b ⊆ a := by
        have := eq_of_subset_of_card_le inter_subset_right (by omega : b.card ≤ (a ∩ b).card)
        exact this ▸ inter_subset_left
      exact hnb a haT hsub
    · by_contra! h2
      have hsub : a ⊆ b := by
        have := eq_of_subset_of_card_le inter_subset_left (by omega : a.card ≤ (a ∩ b).card)
        exact this ▸ inter_subset_right
      exact hna b hbT hsub
    · by_contra! h2
      have h1 : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2' : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (h1.symm.trans h2')
  have hc : ∀ i j : Pt, i ≠ j → ∃ a ∈ complete T, i ∈ a ∧ j ∈ a := fun i j hij => by
    by_cases hex : ∃ t ∈ T, ({i, j} : Blk) ⊆ t
    · obtain ⟨t, htT, hsub⟩ := hex
      exact ⟨t, (hmem t).mpr (Or.inl htT), hsub (by simp), hsub (by simp)⟩
    · push Not at hex
      exact ⟨{i, j}, (hmem _).mpr (Or.inr ⟨card_pair hij, hex⟩), by simp, by simp⟩
  have htrip : Triples (complete T) = T := by
    ext a; simp only [Triples, mem_filter, hmem]
    constructor
    · rintro ⟨haT | ⟨ha2, _⟩, h3⟩; exact haT; omega
    · intro haT; exact ⟨Or.inl haT, by rw [Packing.size hT a haT]⟩
  have hpairs : Pairs (complete T) = (univ.powersetCard 2).filter (fun e => ∀ a ∈ T, ¬ e ⊆ a) := by
    ext a; simp only [Pairs, mem_filter, hmem, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨haT | ⟨ha2, hna⟩, h2⟩
      · have := Packing.size hT a haT; omega
      · exact ⟨ha2, hna⟩
    · rintro ⟨ha2, hna⟩; exact ⟨Or.inr ⟨ha2, hna⟩, ha2⟩
  exact ⟨hs, hl, hc, hu, htrip, hpairs⟩

private lemma pair_mem_P_iff {T : Spc} (hT : Packing T) {u v : Pt} (huv : u ≠ v) :
    ({u, v} : Blk) ∈ Pairs (complete T) ↔ ∀ a ∈ T, ¬ (u ∈ a ∧ v ∈ a) := by
  rw [(complete_props hT).2.2.2.2.2]
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_pair huv, true_and]
  constructor
  · intro h a ha ⟨hu, hv⟩
    exact h a ha (insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩)
  · intro h a ha hsub
    exact h a ha ⟨hsub (by simp), hsub (by simp)⟩

private lemma dP_add_two_dT {T : Spc} (hT : Packing T) (v : Pt) :
    d (Pairs (complete T)) v + 2 * d T v = 11 := by
  obtain ⟨hs, hl, hc, hu, htrip, _⟩ := complete_props hT
  have h := pair_degree_eq hs hl hc hu v
  change d (Pairs (complete T)) v + 2 * d (Triples (complete T)) v = 11 at h
  rw [htrip] at h
  exact h

private lemma NT_inter_le2_of_common_triple {T : Spc} (hT : Packing T) {u v : Pt} (huv : u ≠ v)
    (hdu : d T u = 2) (hdv : d T v = 2)
    (hsh : ∃ t ∈ T, u ∈ t ∧ v ∈ t) :
    (univ.filter fun w : Pt => w ≠ u ∧ w ≠ v ∧
      (∃ t ∈ T, u ∈ t ∧ w ∈ t) ∧ (∃ t ∈ T, v ∈ t ∧ w ∈ t)).card ≤ 2 := by
  obtain ⟨t0, ht0T, hut0, hvt0⟩ := hsh
  have htu1 : ((T.filter fun t => u ∈ t).erase t0).card = 1 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht0T, hut0⟩)]; exact congrArg (· - 1) hdu
  have htv1 : ((T.filter fun t => v ∈ t).erase t0).card = 1 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht0T, hvt0⟩)]; exact congrArg (· - 1) hdv
  obtain ⟨tu, htu_eq⟩ := card_eq_one.mp htu1
  obtain ⟨tv, htv_eq⟩ := card_eq_one.mp htv1
  have htu_mem : tu ∈ (T.filter fun t => u ∈ t).erase t0 := htu_eq ▸ mem_singleton_self _
  have htv_mem : tv ∈ (T.filter fun t => v ∈ t).erase t0 := htv_eq ▸ mem_singleton_self _
  have htu_ne : tu ≠ t0 := (mem_erase.mp htu_mem).1
  have htu_T : tu ∈ T := (mem_filter.mp (mem_erase.mp htu_mem).2).1
  have htv_T : tv ∈ T := (mem_filter.mp (mem_erase.mp htv_mem).2).1
  have htu_u : u ∈ tu := (mem_filter.mp (mem_erase.mp htu_mem).2).2
  have htv_v : v ∈ tv := (mem_filter.mp (mem_erase.mp htv_mem).2).2
  have htu_ne_tv : tu ≠ tv := fun heq => by
    have hsub : ({u, v} : Blk) ⊆ tu ∩ t0 := by
      intro q hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_inter.mpr ⟨htu_u, hut0⟩
      · exact mem_inter.mpr ⟨heq ▸ htv_v, hvt0⟩
    have h2 := card_le_card hsub; rw [card_pair huv] at h2
    have h1 := Packing.linear hT tu htu_T t0 ht0T htu_ne; omega
  have hsub : (univ.filter fun w : Pt => w ≠ u ∧ w ≠ v ∧
      (∃ t ∈ T, u ∈ t ∧ w ∈ t) ∧ (∃ t ∈ T, v ∈ t ∧ w ∈ t)) ⊆
      ((t0.erase u).erase v) ∪ (tu ∩ tv) := by
    intro w hw
    obtain ⟨_, hwu, hwv, ⟨a, haT, hua, hwa⟩, ⟨b, hbT, hvb, hwb⟩⟩ := mem_filter.mp hw
    by_cases ha0 : a = t0
    · exact mem_union_left _ (mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, ha0 ▸ hwa⟩⟩)
    · by_cases hb0 : b = t0
      · exact mem_union_left _ (mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, hb0 ▸ hwb⟩⟩)
      · have hau : a = tu := mem_singleton.mp (htu_eq ▸ mem_erase.mpr ⟨ha0, mem_filter.mpr ⟨haT, hua⟩⟩)
        have hbv : b = tv := mem_singleton.mp (htv_eq ▸ mem_erase.mpr ⟨hb0, mem_filter.mpr ⟨hbT, hvb⟩⟩)
        exact mem_union_right _ (mem_inter.mpr ⟨hau ▸ hwa, hbv ▸ hwb⟩)
  have hc1 : ((t0.erase u).erase v).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvt0⟩), card_erase_of_mem hut0, Packing.size hT t0 ht0T]
  have hc2 : (tu ∩ tv).card ≤ 1 := Packing.linear hT tu htu_T tv htv_T htu_ne_tv
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/- `Compat6` and single-edge primitive moves (`delEdge`, `addEdge`) -/

private structure Compat6 (T : Spc) (c : ↑T → Fin 6) (N : Fin 6 → Spc) : Prop where
  hpairs : ∀ i, N i ⊆ Pairs (complete T)
  hmatch : ∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b
  havoid : ∀ A : ↑T, ∀ e ∈ N (c A), Disjoint A.1 e
  hunique : ∀ i j, i ≠ j → Disjoint (N i) (N j)

private def U6 (N : Fin 6 → Spc) : Spc := (univ : Finset (Fin 6)).biUnion N
private def E6 (T : Spc) (N : Fin 6 → Spc) : Spc := Pairs (complete T) \ U6 N
private def degN (N : Fin 6 → Spc) (v : Pt) : ℕ := d (U6 N) v
private def dE (T : Spc) (N : Fin 6 → Spc) (v : Pt) : ℕ := d (E6 T N) v

private def tCols {T : Spc} (c : ↑T → Fin 6) (v : Pt) : Finset (Fin 6) :=
  (univ.filter fun A : ↑T => v ∈ A.1).image c

private def nCols (N : Fin 6 → Spc) (v : Pt) : Finset (Fin 6) :=
  univ.filter fun i : Fin 6 => ∃ e ∈ N i, v ∈ e

private def usedCols {T : Spc} (c : ↑T → Fin 6) (N : Fin 6 → Spc) (v : Pt) : Finset (Fin 6) :=
  tCols c v ∪ nCols N v

private def freeCols {T : Spc} (c : ↑T → Fin 6) (N : Fin 6 → Spc) (v : Pt) : Finset (Fin 6) :=
  univ \ usedCols c N v

private def tVerts {T : Spc} (c : ↑T → Fin 6) (i : Fin 6) : Blk :=
  (univ.filter fun A : ↑T => c A = i).biUnion (fun A => A.1)

private def over6 (T : Spc) (N : Fin 6 → Spc) : ℕ := ∑ v : Pt, (dE T N v - 6)
private def B6 (T : Spc) (N : Fin 6 → Spc) : Blk := univ.filter fun v : Pt => dE T N v = 6
private def prot6 (T : Spc) (N : Fin 6 → Spc) : Blk := univ.filter fun v : Pt => 5 ≤ dE T N v

private lemma mem_tCols_iff {T : Spc} {c : ↑T → Fin 6} {v : Pt} {i : Fin 6} :
    i ∈ tCols c v ↔ ∃ A : ↑T, v ∈ A.1 ∧ c A = i := by simp [tCols]

private lemma mem_nCols_iff {N : Fin 6 → Spc} {v : Pt} {i : Fin 6} :
    i ∈ nCols N v ↔ ∃ e ∈ N i, v ∈ e := by simp [nCols]

private lemma mem_tVerts_iff {T : Spc} {c : ↑T → Fin 6} {i : Fin 6} {v : Pt} :
    v ∈ tVerts c i ↔ i ∈ tCols c v := by
  simp only [tVerts, tCols, mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
  exact ⟨fun ⟨A, hAi, hvA⟩ => ⟨A, hvA, hAi⟩, fun ⟨A, hvA, hAi⟩ => ⟨A, hAi, hvA⟩⟩

private lemma card_tVerts_le6 {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2) (i : Fin 6) :
    (tVerts c i).card ≤ 6 := by
  refine card_biUnion_le.trans ?_
  calc ∑ A ∈ univ.filter (fun A : ↑T => c A = i), A.1.card
      = ∑ _A ∈ univ.filter (fun A : ↑T => c A = i), 3 := sum_congr rfl fun A _ => Packing.size hT A.1 A.2
    _ = 3 * (univ.filter fun A : ↑T => c A = i).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ 6 := by have := hpair i; omega

private lemma inter4_tVerts {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2)
    {i j : Fin 6} (hij : i ≠ j) :
    (tVerts c i ∩ tVerts c j).card ≤ 4 := by
  let Ci := univ.filter fun A : ↑T => c A = i
  let Cj := univ.filter fun B : ↑T => c B = j
  have hsub : tVerts c i ∩ tVerts c j ⊆ Ci.biUnion fun A => Cj.biUnion fun B => A.1 ∩ B.1 := by
    intro v hv
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp (mem_inter.mp hv).1
    obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp (mem_inter.mp hv).2
    exact mem_biUnion.mpr ⟨A, hA, mem_biUnion.mpr ⟨B, hB, mem_inter.mpr ⟨hvA, hvB⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ A ∈ Ci, (Cj.biUnion fun B => A.1 ∩ B.1).card
      ≤ ∑ _A ∈ Ci, 2 := by
        refine sum_le_sum fun A hA => card_biUnion_le.trans ?_
        have hle1 : ∀ B ∈ Cj, (A.1 ∩ B.1).card ≤ 1 := fun B hB => by
          have hne : A.1 ≠ B.1 := fun h => by
            have hAB : A = B := Subtype.ext h
            exact hij ((mem_filter.mp hA).2.symm.trans (hAB ▸ (mem_filter.mp hB).2))
          exact Packing.linear hT A.1 A.2 B.1 B.2 hne
        exact (sum_le_sum hle1).trans (by simp only [sum_const, smul_eq_mul, mul_one]; exact hpair j)
    _ ≤ 4 := by simp only [sum_const, smul_eq_mul]; have hCi : Ci.card ≤ 2 := hpair i; omega

private lemma dE_add_degN {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc} (hN : Compat6 T c N) (v : Pt) :
    dE T N v + degN N v = d (Pairs (complete T)) v := by
  have hsub : U6 N ⊆ Pairs (complete T) := biUnion_subset.mpr fun i _ => hN.hpairs i
  have hfsub : (U6 N).filter (fun e => v ∈ e) ⊆ (Pairs (complete T)).filter (fun e => v ∈ e) :=
    filter_subset_filter _ hsub
  have hdiff : (E6 T N).filter (fun e => v ∈ e) =
      ((Pairs (complete T)).filter fun e => v ∈ e) \ ((U6 N).filter fun e => v ∈ e) := by
    ext e; simp only [E6, mem_filter, mem_sdiff]; tauto
  unfold dE degN d
  rw [hdiff, card_sdiff_add_card_eq_card hfsub]

private lemma dE_eq {T : Spc} (hT : Packing T) {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (v : Pt) :
    dE T N v + 2 * d T v + degN N v = 11 := by
  have h1 := dE_add_degN hN v
  have h2 := dP_add_two_dT hT v
  omega

private lemma card_tCols {T : Spc} {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) (v : Pt) :
    (tCols c v).card = d T v := by
  unfold tCols d
  rw [card_image_of_injOn]
  · refine card_bij (fun (A : ↑T) _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
  · intro A hA B hB hAB
    by_contra hne
    exact hc A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hAB

private lemma card_nCols {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc} (hN : Compat6 T c N) (v : Pt) :
    (nCols N v).card = degN N v := by
  unfold nCols degN d U6
  have hpick : ∀ e ∈ ((univ : Finset (Fin 6)).biUnion N).filter (fun e => v ∈ e), ∃ i : Fin 6, e ∈ N i := fun e he => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp he).1; exact ⟨i, hi⟩
  choose col hcol using hpick
  refine (card_bij (fun e he => col e he) ?_ ?_ ?_).symm
  · intro e he; exact mem_filter.mpr ⟨mem_univ _, e, hcol e he, (mem_filter.mp he).2⟩
  · intro e1 h1 e2 h2 heq
    by_contra hne
    exact disjoint_left.mp (hN.hmatch (col e1 h1) e1 (hcol e1 h1) e2 (heq ▸ hcol e2 h2) hne)
      (mem_filter.mp h1).2 (mem_filter.mp h2).2
  · intro i hi
    obtain ⟨_, e, heNi, hve⟩ := mem_filter.mp hi
    have hmem : e ∈ ((univ : Finset (Fin 6)).biUnion N).filter (fun e => v ∈ e) :=
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, heNi⟩, hve⟩
    refine ⟨e, hmem, ?_⟩
    by_contra hne
    exact disjoint_left.mp (hN.hunique _ _ hne) (hcol e hmem) heNi

private lemma disjoint_tCols_nCols {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (v : Pt) : Disjoint (tCols c v) (nCols N v) := by
  rw [disjoint_left]; intro i ht hn
  obtain ⟨A, hvA, hAi⟩ := mem_tCols_iff.mp ht
  obtain ⟨e, heNi, hve⟩ := mem_nCols_iff.mp hn
  exact disjoint_left.mp (hN.havoid A e (hAi.symm ▸ heNi)) hvA hve

private lemma card_usedCols {T : Spc} {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin 6 → Spc} (hN : Compat6 T c N) (v : Pt) :
    (usedCols c N v).card = d T v + degN N v := by
  rw [usedCols, card_union_of_disjoint (disjoint_tCols_nCols hN v), card_tCols hc v, card_nCols hN v]

private lemma card_freeCols {T : Spc} {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin 6 → Spc} (hN : Compat6 T c N) (v : Pt) :
    (freeCols c N v).card + d T v + degN N v = 6 := by
  have h := card_sdiff_add_card_eq_card (subset_univ (usedCols c N v))
  rw [card_univ, Fintype.card_fin, card_usedCols hc hN v] at h
  change (freeCols c N v).card + (d T v + degN N v) = 6 at h
  omega

private def delEdge (N : Fin 6 → Spc) (i : Fin 6) (e : Blk) : Fin 6 → Spc :=
  Function.update N i ((N i).erase e)

private def addEdge (N : Fin 6 → Spc) (i : Fin 6) (e : Blk) : Fin 6 → Spc :=
  Function.update N i (insert e (N i))

private lemma compat6_delEdge {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (i : Fin 6) (e : Blk) : Compat6 T c (delEdge N i e) := by
  have hsub : ∀ j, delEdge N i e j ⊆ N j := fun j => by
    unfold delEdge; by_cases h : j = i
    · rw [h, Function.update_self]; exact erase_subset _ _
    · rw [Function.update_of_ne h]
  exact ⟨fun j => (hsub j).trans (hN.hpairs j),
    fun j a ha b hb => hN.hmatch j a (hsub j ha) b (hsub j hb),
    fun A a ha => hN.havoid A a (hsub _ ha),
    fun j1 j2 hne => disjoint_left.mpr fun a h1 h2 => disjoint_left.mp (hN.hunique j1 j2 hne) (hsub j1 h1) (hsub j2 h2)⟩

private lemma U6_delEdge {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {i : Fin 6} {e : Blk} (he : e ∈ N i) :
    U6 (delEdge N i e) = (U6 N).erase e := by
  ext a; simp only [U6, delEdge, mem_biUnion, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · rw [hji, Function.update_self] at hj
      obtain ⟨hne, ha⟩ := mem_erase.mp hj; exact ⟨hne, i, ha⟩
    · rw [Function.update_of_ne hji] at hj
      exact ⟨fun hae => disjoint_left.mp (hN.hunique j i hji) hj (hae ▸ he), j, hj⟩
  · rintro ⟨hne, j, hj⟩
    refine ⟨j, ?_⟩
    by_cases hji : j = i
    · rw [hji, Function.update_self]; exact mem_erase.mpr ⟨hne, hji ▸ hj⟩
    · rw [Function.update_of_ne hji]; exact hj

private lemma E6_delEdge {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {i : Fin 6} {e : Blk} (he : e ∈ N i) :
    E6 T (delEdge N i e) = insert e (E6 T N) := by
  have heP : e ∈ Pairs (complete T) := hN.hpairs i he
  ext a; simp only [E6, U6_delEdge hN he, mem_sdiff, mem_insert, mem_erase]
  by_cases hae : a = e
  · subst hae; simp [heP]
  · simp [hae]

private lemma dE_delEdge {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {i : Fin 6} {e : Blk} (he : e ∈ N i) (v : Pt) :
    dE T (delEdge N i e) v = dE T N v + if v ∈ e then 1 else 0 := by
  have henotE : e ∉ E6 T N := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i, mem_univ _, he⟩)
  unfold dE d; rw [E6_delEdge hN he, filter_insert]
  split_ifs with hv
  · rw [card_insert_of_notMem (fun h => henotE (mem_filter.mp h).1)]
  · simp

private lemma compat6_addEdge {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {i : Fin 6} {e : Blk} (heE : e ∈ E6 T N)
    (hfree : ∀ v ∈ e, i ∈ freeCols c N v) : Compat6 T c (addEdge N i e) := by
  have heP : e ∈ Pairs (complete T) := (mem_sdiff.mp heE).1
  have henotU : e ∉ U6 N := (mem_sdiff.mp heE).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; unfold addEdge; by_cases hji : j = i
    · rw [hji, Function.update_self]; exact insert_subset heP (hN.hpairs i)
    · rw [Function.update_of_ne hji]; exact hN.hpairs j
  · intro j a ha b hb hne; unfold addEdge at ha hb
    by_cases hji : j = i
    · rw [hji, Function.update_self] at ha hb
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hne
      · rw [disjoint_left]; intro v hva hvb
        exact (mem_sdiff.mp (hfree v hva)).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨b, hb', hvb⟩))
      · rw [disjoint_left]; intro v hva hvb
        exact (mem_sdiff.mp (hfree v hvb)).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨a, ha', hva⟩))
      · exact hN.hmatch i a ha' b hb' hne
    · rw [Function.update_of_ne hji] at ha hb; exact hN.hmatch j a ha b hb hne
  · intro A a ha; unfold addEdge at ha
    by_cases hci : c A = i
    · rw [hci, Function.update_self] at ha
      rcases mem_insert.mp ha with rfl | ha'
      · rw [disjoint_left]; intro v hvA hve
        exact (mem_sdiff.mp (hfree v hve)).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨A, hvA, hci⟩))
      · exact hN.havoid A a (hci.symm ▸ ha')
    · rw [Function.update_of_ne hci] at ha; exact hN.havoid A a ha
  · intro j1 j2 hne; rw [disjoint_left]; intro a h1 h2; unfold addEdge at h1 h2
    by_cases h1i : j1 = i
    · rw [h1i, Function.update_self] at h1
      have h2ne : j2 ≠ i := fun h => hne (h1i.trans h.symm)
      rw [Function.update_of_ne h2ne] at h2
      rcases mem_insert.mp h1 with rfl | h1'
      · exact henotU (mem_biUnion.mpr ⟨j2, mem_univ _, h2⟩)
      · exact disjoint_left.mp (hN.hunique i j2 h2ne.symm) h1' h2
    · by_cases h2i : j2 = i
      · rw [Function.update_of_ne h1i] at h1; rw [h2i, Function.update_self] at h2
        rcases mem_insert.mp h2 with rfl | h2'
        · exact henotU (mem_biUnion.mpr ⟨j1, mem_univ _, h1⟩)
        · exact disjoint_left.mp (hN.hunique j1 i h1i) h1 h2'
      · rw [Function.update_of_ne h1i] at h1; rw [Function.update_of_ne h2i] at h2
        exact disjoint_left.mp (hN.hunique j1 j2 hne) h1 h2

private lemma U6_addEdge (N : Fin 6 → Spc) (i : Fin 6) (e : Blk) :
    U6 (addEdge N i e) = insert e (U6 N) := by
  ext a; simp only [U6, addEdge, mem_biUnion, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · rw [hji, Function.update_self] at hj
      rcases mem_insert.mp hj with rfl | ha'; exact Or.inl rfl; exact Or.inr ⟨i, ha'⟩
    · rw [Function.update_of_ne hji] at hj; exact Or.inr ⟨j, hj⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨i, by rw [Function.update_self]; exact mem_insert_self _ _⟩
    · refine ⟨j, ?_⟩
      by_cases hji : j = i
      · rw [hji, Function.update_self]; exact mem_insert_of_mem (hji ▸ hj)
      · rw [Function.update_of_ne hji]; exact hj

private lemma E6_addEdge (T : Spc) (N : Fin 6 → Spc) (i : Fin 6) (e : Blk) :
    E6 T (addEdge N i e) = (E6 T N).erase e := by
  ext a; simp only [E6, U6_addEdge, mem_sdiff, mem_insert, mem_erase]; tauto

private lemma dE_addEdge (T : Spc) (N : Fin 6 → Spc) (i : Fin 6) {e : Blk} (heE : e ∈ E6 T N) (v : Pt) :
    dE T (addEdge N i e) v = dE T N v - if v ∈ e then 1 else 0 := by
  unfold dE d; rw [E6_addEdge, filter_erase]
  split_ifs with hv
  · rw [card_erase_of_mem (mem_filter.mpr ⟨heE, hv⟩)]
  · have hnot : e ∉ (E6 T N).filter fun a => v ∈ a := fun h => hv (mem_filter.mp h).2
    rw [erase_eq_of_notMem hnot, Nat.sub_zero]

private lemma freeCols_delEdge_self {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {i : Fin 6} {e : Blk} (he : e ∈ N i) {v : Pt} (hv : v ∈ e) :
    i ∈ freeCols c (delEdge N i e) v := by
  refine mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩
  rcases mem_union.mp hu with ht | hn
  · obtain ⟨A, hvA, hAi⟩ := mem_tCols_iff.mp ht
    exact disjoint_left.mp (hN.havoid A e (hAi.symm ▸ he)) hvA hv
  · obtain ⟨e', he', hve'⟩ := mem_nCols_iff.mp hn
    unfold delEdge at he'; rw [Function.update_self] at he'
    obtain ⟨hne, he'Ni⟩ := mem_erase.mp he'
    exact disjoint_left.mp (hN.hmatch i e' he'Ni e he hne) hve' hv

private lemma freeCols_subset_delEdge {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (i : Fin 6) (e : Blk) (v : Pt) :
    freeCols c N v ⊆ freeCols c (delEdge N i e) v := by
  intro j hj
  refine mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_sdiff.mp hj).2 ?_⟩
  rcases mem_union.mp hu with ht | hn
  · exact mem_union_left _ ht
  · obtain ⟨e', he', hve'⟩ := mem_nCols_iff.mp hn
    refine mem_union_right _ (mem_nCols_iff.mpr ⟨e', ?_, hve'⟩)
    unfold delEdge at he'; by_cases hji : j = i
    · rw [hji, Function.update_self] at he'; exact hji ▸ mem_of_mem_erase he'
    · rw [Function.update_of_ne hji] at he'; exact he'

private lemma freeCols_addEdge_of_ne {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    {i j : Fin 6} (hji : j ≠ i) (e : Blk) (v : Pt) :
    j ∈ freeCols c N v → j ∈ freeCols c (addEdge N i e) v := by
  intro hj
  refine mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_sdiff.mp hj).2 ?_⟩
  rcases mem_union.mp hu with ht | hn
  · exact mem_union_left _ ht
  · obtain ⟨e', he', hve'⟩ := mem_nCols_iff.mp hn
    unfold addEdge at he'; rw [Function.update_of_ne hji] at he'
    exact mem_union_right _ (mem_nCols_iff.mpr ⟨e', he', hve'⟩)

/- Reusable Move 1, Move 2, Move 3 constructions -/

private lemma move1_step {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {u w : Pt} {i : Fin 6}
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u) (hiw : i ∈ freeCols c N w) :
    ∃ N' : Fin 6 → Spc, Compat6 T c N' ∧
      ∀ v : Pt, dE T N' v = dE T N v - if v ∈ ({u, w} : Blk) then 1 else 0 := by
  have hfree : ∀ v ∈ ({u, w} : Blk), i ∈ freeCols c N v := fun v hv => by
    rcases mem_insert.mp hv with hvu | hv'
    · exact hvu ▸ hiu
    · exact (mem_singleton.mp hv') ▸ hiw
  exact ⟨addEdge N i {u, w}, compat6_addEdge hN huwE hfree, fun v => dE_addEdge T N i huwE v⟩

private lemma move2_step {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {u w z : Pt} {i j : Fin 6}
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u)
    (hwz : ({w, z} : Blk) ∈ N i) (hjw : j ∈ freeCols c N w) (hjz : j ∈ freeCols c N z) :
    ∃ N' : Fin 6 → Spc, Compat6 T c N' ∧
      ∀ v : Pt, dE T N' v = dE T N v - if v ∈ ({u, w} : Blk) then 1 else 0 := by
  have hji : j ≠ i := fun h => by
    subst h; exact (mem_sdiff.mp hjw).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{w, z}, hwz, by simp⟩))
  have hne_uz : u ≠ z := fun h => by
    subst h; exact (mem_sdiff.mp hiu).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{w, u}, hwz, by simp⟩))
  have hne_uw : u ≠ w := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp huwE).1).2
    rw [h, pair_eq_singleton, card_singleton] at h2; omega
  let N1 := delEdge N i {w, z}
  have hN1 : Compat6 T c N1 := compat6_delEdge hN i {w, z}
  have hwzE1 : ({w, z} : Blk) ∈ E6 T N1 := by rw [E6_delEdge hN hwz]; exact mem_insert_self _ _
  have hfree_j : ∀ v ∈ ({w, z} : Blk), j ∈ freeCols c N1 v := fun v hv => by
    rcases mem_insert.mp hv with hvw | hv'
    · exact hvw ▸ freeCols_subset_delEdge i {w, z} w hjw
    · exact (mem_singleton.mp hv') ▸ freeCols_subset_delEdge i {w, z} z hjz
  let N2 := addEdge N1 j {w, z}
  have hN2 : Compat6 T c N2 := compat6_addEdge hN1 hwzE1 hfree_j
  have huwE2 : ({u, w} : Blk) ∈ E6 T N2 := by
    rw [E6_addEdge, E6_delEdge hN hwz]
    refine mem_erase.mpr ⟨fun h => ?_, mem_insert_of_mem huwE⟩
    have huin : u ∈ ({w, z} : Blk) := h ▸ (by simp)
    rcases mem_insert.mp huin with h' | h'; exact hne_uw h'; exact hne_uz (mem_singleton.mp h')
  have hfree_i : ∀ v ∈ ({u, w} : Blk), i ∈ freeCols c N2 v := fun v hv => by
    rcases mem_insert.mp hv with hvu | hv'
    · exact hvu ▸ freeCols_addEdge_of_ne hji.symm {w, z} u (freeCols_subset_delEdge i {w, z} u hiu)
    · exact (mem_singleton.mp hv') ▸
        freeCols_addEdge_of_ne hji.symm {w, z} w (freeCols_delEdge_self hN hwz (by simp))
  let N3 := addEdge N2 i {u, w}
  refine ⟨N3, compat6_addEdge hN2 huwE2 hfree_i, fun v => ?_⟩
  have h1 := dE_delEdge hN hwz v
  have h2 := dE_addEdge T N1 j hwzE1 v
  have h3 := dE_addEdge T N2 i huwE2 v
  rw [h1] at h2; rw [h2] at h3
  by_cases hv : v ∈ ({w, z} : Blk) <;> simp [hv] at h3 ⊢ <;> omega

private lemma move3_step {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {u w z : Pt} {i : Fin 6}
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u) (hwz : ({w, z} : Blk) ∈ N i) :
    ∃ N' : Fin 6 → Spc, Compat6 T c N' ∧
      (∀ v : Pt, dE T N' v = if v = u then dE T N u - 1 else if v = z then dE T N z + 1 else dE T N v) := by
  have hne_uz : u ≠ z := fun h => by
    subst h; exact (mem_sdiff.mp hiu).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{w, u}, hwz, by simp⟩))
  have hne_uw : u ≠ w := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp huwE).1).2
    rw [h, pair_eq_singleton, card_singleton] at h2; omega
  have hne_wz : w ≠ z := fun h => by
    have h2 := (mem_filter.mp (hN.hpairs i hwz)).2
    rw [h, pair_eq_singleton, card_singleton] at h2; omega
  let N1 := delEdge N i {w, z}
  have hN1 : Compat6 T c N1 := compat6_delEdge hN i {w, z}
  have huwE1 : ({u, w} : Blk) ∈ E6 T N1 := by rw [E6_delEdge hN hwz]; exact mem_insert_of_mem huwE
  have hfree_i : ∀ v ∈ ({u, w} : Blk), i ∈ freeCols c N1 v := fun v hv => by
    rcases mem_insert.mp hv with hvu | hv'
    · exact hvu ▸ freeCols_subset_delEdge i {w, z} u hiu
    · exact (mem_singleton.mp hv') ▸ freeCols_delEdge_self hN hwz (by simp)
  let N2 := addEdge N1 i {u, w}
  refine ⟨N2, compat6_addEdge hN1 huwE1 hfree_i, fun v => ?_⟩
  rw [dE_addEdge T N1 i huwE1 v, dE_delEdge hN hwz v]
  by_cases hvu : v = u
  · subst hvu; simp [hne_uw, hne_uz]
  · by_cases hvz : v = z
    · subst hvz; simp [hne_uz.symm, hne_wz.symm]
    · by_cases hvw : v = w
      · subst hvw; simp [hne_uw.symm, hne_wz]
      · simp [hvu, hvz, hvw]

/- Move 3 with explicit E6 update, plus Move 4 (augmenting path of length 3 in color i) -/

private lemma move3_step_E6 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {u w z : Pt} {i : Fin 6}
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u) (hwz : ({w, z} : Blk) ∈ N i) :
    ∃ N' : Fin 6 → Spc, Compat6 T c N' ∧
      E6 T N' = (insert ({w, z} : Blk) (E6 T N)).erase {u, w} ∧
      (∀ v : Pt, dE T N' v = if v = u then dE T N u - 1 else if v = z then dE T N z + 1 else dE T N v) := by
  have hne_uz : u ≠ z := fun h => by
    subst h; exact (mem_sdiff.mp hiu).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{w, u}, hwz, by simp⟩))
  have hne_uw : u ≠ w := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp huwE).1).2
    rw [h, pair_eq_singleton, card_singleton] at h2; omega
  have hne_wz : w ≠ z := fun h => by
    have h2 := (mem_filter.mp (hN.hpairs i hwz)).2
    rw [h, pair_eq_singleton, card_singleton] at h2; omega
  let N1 := delEdge N i {w, z}
  have hN1 : Compat6 T c N1 := compat6_delEdge hN i {w, z}
  have huwE1 : ({u, w} : Blk) ∈ E6 T N1 := by rw [E6_delEdge hN hwz]; exact mem_insert_of_mem huwE
  have hfree_i : ∀ v ∈ ({u, w} : Blk), i ∈ freeCols c N1 v := fun v hv => by
    rcases mem_insert.mp hv with hvu | hv'
    · exact hvu ▸ freeCols_subset_delEdge i {w, z} u hiu
    · exact (mem_singleton.mp hv') ▸ freeCols_delEdge_self hN hwz (by simp)
  let N2 := addEdge N1 i {u, w}
  refine ⟨N2, compat6_addEdge hN1 huwE1 hfree_i, ?_, fun v => ?_⟩
  · rw [E6_addEdge, E6_delEdge hN hwz]
  · rw [dE_addEdge T N1 i huwE1 v, dE_delEdge hN hwz v]
    by_cases hvu : v = u
    · subst hvu; simp [hne_uw, hne_uz]
    · by_cases hvz : v = z
      · subst hvz; simp [hne_uz.symm, hne_wz.symm]
      · by_cases hvw : v = w
        · subst hvw; simp [hne_uw.symm, hne_wz]
        · simp [hvu, hvz, hvw]

private lemma move1_step_E6 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {u w : Pt} {i : Fin 6}
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u) (hiw : i ∈ freeCols c N w) :
    ∃ N' : Fin 6 → Spc, Compat6 T c N' ∧
      E6 T N' = (E6 T N).erase {u, w} ∧
      ∀ v : Pt, dE T N' v = dE T N v - if v ∈ ({u, w} : Blk) then 1 else 0 := by
  have hfree : ∀ v ∈ ({u, w} : Blk), i ∈ freeCols c N v := fun v hv => by
    rcases mem_insert.mp hv with hvu | hv'
    · exact hvu ▸ hiu
    · exact (mem_singleton.mp hv') ▸ hiw
  exact ⟨addEdge N i {u, w}, compat6_addEdge hN huwE hfree, E6_addEdge T N i {u, w},
    fun v => dE_addEdge T N i huwE v⟩

private lemma move2_step_E6 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {u w z : Pt} {i j : Fin 6}
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u)
    (hwz : ({w, z} : Blk) ∈ N i) (hjw : j ∈ freeCols c N w) (hjz : j ∈ freeCols c N z) :
    ∃ N' : Fin 6 → Spc, Compat6 T c N' ∧
      E6 T N' = (E6 T N).erase {u, w} ∧
      ∀ v : Pt, dE T N' v = dE T N v - if v ∈ ({u, w} : Blk) then 1 else 0 := by
  have hji : j ≠ i := fun h => by
    subst h; exact (mem_sdiff.mp hjw).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{w, z}, hwz, by simp⟩))
  have hne_uz : u ≠ z := fun h => by
    subst h; exact (mem_sdiff.mp hiu).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{w, u}, hwz, by simp⟩))
  have hne_uw : u ≠ w := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp huwE).1).2
    rw [h, pair_eq_singleton, card_singleton] at h2; omega
  let N1 := delEdge N i {w, z}
  have hN1 : Compat6 T c N1 := compat6_delEdge hN i {w, z}
  have hwzE1 : ({w, z} : Blk) ∈ E6 T N1 := by rw [E6_delEdge hN hwz]; exact mem_insert_self _ _
  have hfree_j : ∀ v ∈ ({w, z} : Blk), j ∈ freeCols c N1 v := fun v hv => by
    rcases mem_insert.mp hv with hvw | hv'
    · exact hvw ▸ freeCols_subset_delEdge i {w, z} w hjw
    · exact (mem_singleton.mp hv') ▸ freeCols_subset_delEdge i {w, z} z hjz
  let N2 := addEdge N1 j {w, z}
  have hN2 : Compat6 T c N2 := compat6_addEdge hN1 hwzE1 hfree_j
  have hE2 : E6 T N2 = E6 T N := by
    rw [E6_addEdge, E6_delEdge hN hwz, erase_insert]
    exact fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i, mem_univ _, hwz⟩)
  have huwE2 : ({u, w} : Blk) ∈ E6 T N2 := hE2 ▸ huwE
  have hfree_i : ∀ v ∈ ({u, w} : Blk), i ∈ freeCols c N2 v := fun v hv => by
    rcases mem_insert.mp hv with hvu | hv'
    · exact hvu ▸ freeCols_addEdge_of_ne hji.symm {w, z} u (freeCols_subset_delEdge i {w, z} u hiu)
    · exact (mem_singleton.mp hv') ▸
        freeCols_addEdge_of_ne hji.symm {w, z} w (freeCols_delEdge_self hN hwz (by simp))
  let N3 := addEdge N2 i {u, w}
  refine ⟨N3, compat6_addEdge hN2 huwE2 hfree_i, ?_, fun v => ?_⟩
  · rw [E6_addEdge, hE2]
  · have h1 := dE_delEdge hN hwz v
    have h2 := dE_addEdge T N1 j hwzE1 v
    have h3 := dE_addEdge T N2 i huwE2 v
    rw [h1] at h2; rw [h2] at h3
    by_cases hv : v ∈ ({w, z} : Blk) <;> simp [hv] at h3 ⊢ <;> omega

private lemma move4_step_E6 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) {u w z x : Pt} {i : Fin 6}
    (hux : u ≠ x) (huwE : ({u, w} : Blk) ∈ E6 T N) (hzxE : ({z, x} : Blk) ∈ E6 T N)
    (hiu : i ∈ freeCols c N u) (hix : i ∈ freeCols c N x) (hwz : ({w, z} : Blk) ∈ N i) :
    ∃ N' : Fin 6 → Spc, Compat6 T c N' ∧
      (E6 T N').card + 1 = (E6 T N).card ∧
      (∀ v : Pt, dE T N' v = dE T N v - (if v = u then 1 else 0) - (if v = x then 1 else 0)) := by
  have hne_uw : u ≠ w := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp huwE).1).2
    rw [h, pair_eq_singleton, card_singleton] at h2; omega
  have hne_uz : u ≠ z := fun h => by
    subst h; exact (mem_sdiff.mp hiu).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{w, u}, hwz, by simp⟩))
  have hne_xw : x ≠ w := fun h => by
    subst h; exact (mem_sdiff.mp hix).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{x, z}, hwz, by simp⟩))
  have hne_xz : x ≠ z := fun h => by
    subst h; exact (mem_sdiff.mp hix).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{w, x}, hwz, by simp⟩))
  have hne_wz : w ≠ z := fun h => by
    have h2 := (mem_filter.mp (hN.hpairs i hwz)).2
    rw [h, pair_eq_singleton, card_singleton] at h2; omega
  let N1 := delEdge N i {w, z}
  have hN1 : Compat6 T c N1 := compat6_delEdge hN i {w, z}
  have hE1 : E6 T N1 = insert {w, z} (E6 T N) := E6_delEdge hN hwz
  have huwE1 : ({u, w} : Blk) ∈ E6 T N1 := hE1 ▸ mem_insert_of_mem huwE
  have hfree1 : ∀ v ∈ ({u, w} : Blk), i ∈ freeCols c N1 v := fun v hv => by
    rcases mem_insert.mp hv with hvu | hv'
    · exact hvu ▸ freeCols_subset_delEdge i {w, z} u hiu
    · exact (mem_singleton.mp hv') ▸ freeCols_delEdge_self hN hwz (by simp)
  let N2 := addEdge N1 i {u, w}
  have hN2 : Compat6 T c N2 := compat6_addEdge hN1 huwE1 hfree1
  have hne_zx_uw : ({z, x} : Blk) ≠ {u, w} := fun h => by
    have hzin : z ∈ ({u, w} : Blk) := h ▸ (by simp)
    rcases mem_insert.mp hzin with h' | h'; exact hne_uz h'.symm; exact hne_wz (mem_singleton.mp h').symm
  have hzxE2 : ({z, x} : Blk) ∈ E6 T N2 := by
    rw [E6_addEdge, hE1]; exact mem_erase.mpr ⟨hne_zx_uw, mem_insert_of_mem hzxE⟩
  have hfree2 : ∀ v ∈ ({z, x} : Blk), i ∈ freeCols c N2 v := fun v hv => by
    have hnot_in_uw : v ∉ ({u, w} : Blk) := fun h => by
      rcases mem_insert.mp hv with rfl | hv'
      · rcases mem_insert.mp h with h' | h'; exact hne_uz h'.symm; exact hne_wz (mem_singleton.mp h').symm
      · rw [mem_singleton.mp hv'] at h
        rcases mem_insert.mp h with h' | h'; exact hux h'.symm; exact hne_xw (mem_singleton.mp h')
    have hfree_v1 : i ∈ freeCols c N1 v := by
      rcases mem_insert.mp hv with rfl | hv'
      · exact freeCols_delEdge_self hN hwz (by simp)
      · exact (mem_singleton.mp hv') ▸ freeCols_subset_delEdge i {w, z} x hix
    refine mem_sdiff.mpr ⟨mem_univ _, fun hused => ?_⟩
    rcases mem_union.mp hused with ht | hn
    · exact (mem_sdiff.mp hfree_v1).2 (mem_union_left _ ht)
    · obtain ⟨e', he', hve'⟩ := mem_nCols_iff.mp hn
      dsimp only [N2, addEdge] at he'; rw [Function.update_self] at he'
      rcases mem_insert.mp he' with rfl | he1
      · exact hnot_in_uw hve'
      · exact (mem_sdiff.mp hfree_v1).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨e', he1, hve'⟩))
  let N3 := addEdge N2 i {z, x}
  refine ⟨N3, compat6_addEdge hN2 hzxE2 hfree2, ?_, fun v => ?_⟩
  · have hwz_notE : ({w, z} : Blk) ∉ E6 T N := fun h =>
      (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i, mem_univ _, hwz⟩)
    have h1 : (E6 T N1).card = (E6 T N).card + 1 := by rw [hE1, card_insert_of_notMem hwz_notE]
    have h2 : (E6 T N2).card + 1 = (E6 T N1).card := by
      rw [E6_addEdge, card_erase_of_mem huwE1]; have := card_pos.mpr ⟨_, huwE1⟩; omega
    have h3 : (E6 T N3).card + 1 = (E6 T N2).card := by
      rw [E6_addEdge, card_erase_of_mem hzxE2]; have := card_pos.mpr ⟨_, hzxE2⟩; omega
    omega
  · rw [dE_addEdge T N2 i hzxE2 v, dE_addEdge T N1 i huwE1 v, dE_delEdge hN hwz v]
    by_cases hvu : v = u
    · subst hvu; simp [hux, hne_uw, hne_uz]
    · by_cases hvx : v = x
      · subst hvx; simp [hux.symm, hne_xw, hne_xz]
      · by_cases hvw : v = w
        · subst hvw; simp [hne_uw.symm, hne_xw.symm, hne_wz]
        · by_cases hvz : v = z
          · subst hvz; simp [hne_uz.symm, hne_xz.symm, hne_wz.symm]
          · simp [hvu, hvx, hvw, hvz]

/- Score6 potential: Lex(over6, |B6|, |B6_2|, |E_B6|, |E6|) encoded as a single ℕ -/

private def B6_2 (T : Spc) (N : Fin 6 → Spc) : Blk :=
  (B6 T N).filter fun v => 2 ≤ d T v

private def E_B6 (T : Spc) (N : Fin 6 → Spc) : Spc :=
  (E6 T N).filter fun e => e ⊆ B6 T N

private def score6 (T : Spc) (N : Fin 6 → Spc) : ℕ :=
  over6 T N * 3000000 + (B6 T N).card * 200000 + (B6_2 T N).card * 10000 +
    (E_B6 T N).card * 100 + (E6 T N).card

private lemma card_E6_le_66 (T : Spc) (N : Fin 6 → Spc) : (E6 T N).card ≤ 66 := by
  have hsub : E6 T N ⊆ (univ : Blk).powersetCard 2 := fun e he => by
    have hp := (mem_sdiff.mp he).1
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hp).2⟩
  exact (card_le_card hsub).trans (by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide)

private lemma card_EB6_le_66 (T : Spc) (N : Fin 6 → Spc) : (E_B6 T N).card ≤ 66 :=
  (card_le_card (filter_subset _ _)).trans (card_E6_le_66 T N)

private lemma card_B6_le_12 (T : Spc) (N : Fin 6 → Spc) : (B6 T N).card ≤ 12 :=
  (card_le_univ _).trans (by rw [Fintype.card_fin])

private lemma card_B6_2_le_12 (T : Spc) (N : Fin 6 → Spc) : (B6_2 T N).card ≤ 12 :=
  (card_le_univ _).trans (by rw [Fintype.card_fin])

/- Basic consequences of minimizing `score6 T N` -/

private lemma score6_lt_of_dE_le {T : Spc} {N N' : Fin 6 → Spc}
    (hle : ∀ v : Pt, dE T N' v ≤ dE T N v)
    (hE_lt : (E6 T N').card < (E6 T N).card)
    (hE_sub : E6 T N' ⊆ E6 T N) :
    score6 T N' < score6 T N := by
  have hov : over6 T N' ≤ over6 T N := sum_le_sum fun v _ => by have := hle v; omega
  have hE1 := card_E6_le_66 T N; have hE2 := card_E6_le_66 T N'
  have hEB1 := card_EB6_le_66 T N; have hEB2 := card_EB6_le_66 T N'
  have hB1 := card_B6_le_12 T N; have hB2 := card_B6_le_12 T N'
  have hB21 := card_B6_2_le_12 T N; have hB22 := card_B6_2_le_12 T N'
  by_cases hov_lt : over6 T N' < over6 T N
  · unfold score6; omega
  have hov_eq : over6 T N' = over6 T N := by omega
  have hB_sub : B6 T N' ⊆ B6 T N := fun v hv => by
    have hv6 : dE T N' v = 6 := (mem_filter.mp hv).2
    have hge6 : 6 ≤ dE T N v := hv6 ▸ hle v
    by_cases hgt : 6 < dE T N v
    · exfalso
      have hlt : over6 T N' < over6 T N :=
        sum_lt_sum (fun w _ => by have := hle w; omega) ⟨v, mem_univ v, by omega⟩
      omega
    · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hB_le : (B6 T N').card ≤ (B6 T N).card := card_le_card hB_sub
  by_cases hB_lt : (B6 T N').card < (B6 T N).card
  · unfold score6; omega
  have hB_eq : B6 T N' = B6 T N := eq_of_subset_of_card_le hB_sub (by omega)
  have hB2_eq : B6_2 T N' = B6_2 T N := by simp [B6_2, hB_eq]
  have hEB_le : (E_B6 T N').card ≤ (E_B6 T N).card := card_le_card fun e he => by
    obtain ⟨heE, heB⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hE_sub heE, hB_eq ▸ heB⟩
  unfold score6; rw [hB2_eq]; omega

private lemma score6_lt_of_move4 {T : Spc} {N N' : Fin 6 → Spc} {u x : Pt}
    (hdE : ∀ v : Pt, dE T N' v = dE T N v - (if v = u then 1 else 0) - (if v = x then 1 else 0))
    (hux : u ≠ x) (hu6 : 6 ≤ dE T N u) :
    score6 T N' < score6 T N := by
  have hle : ∀ v : Pt, dE T N' v ≤ dE T N v := fun v => by rw [hdE v]; omega
  have hov : over6 T N' ≤ over6 T N := sum_le_sum fun v _ => by have := hle v; omega
  have hE1 := card_E6_le_66 T N; have hE2 := card_E6_le_66 T N'
  have hEB1 := card_EB6_le_66 T N; have hEB2 := card_EB6_le_66 T N'
  have hB1 := card_B6_le_12 T N; have hB2 := card_B6_le_12 T N'
  have hB21 := card_B6_2_le_12 T N; have hB22 := card_B6_2_le_12 T N'
  by_cases hov_lt : over6 T N' < over6 T N
  · unfold score6; omega
  have hov_eq : over6 T N' = over6 T N := by omega
  have hdu' : dE T N' u = dE T N u - 1 := by rw [hdE u]; simp [hux]
  have hu_le6 : dE T N u ≤ 6 := by
    by_contra! hu7
    have hlt : over6 T N' < over6 T N :=
      sum_lt_sum (fun w _ => by have := hle w; omega) ⟨u, mem_univ u, by omega⟩
    omega
  have hu_eq6 : dE T N u = 6 := by omega
  have hB_sub : B6 T N' ⊆ (B6 T N).erase u := fun v hv => by
    have hv6 : dE T N' v = 6 := (mem_filter.mp hv).2
    have hvu : v ≠ u := fun h => by subst h; omega
    have hge6 : 6 ≤ dE T N v := hv6 ▸ hle v
    by_cases hgt : 6 < dE T N v
    · exfalso
      have hlt : over6 T N' < over6 T N :=
        sum_lt_sum (fun w _ => by have := hle w; omega) ⟨v, mem_univ v, by omega⟩
      omega
    · exact mem_erase.mpr ⟨hvu, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  have huB : u ∈ B6 T N := mem_filter.mpr ⟨mem_univ _, hu_eq6⟩
  have hB_lt : (B6 T N').card < (B6 T N).card := by
    have h1 := card_le_card hB_sub
    rw [card_erase_of_mem huB] at h1
    have hpos := card_pos.mpr ⟨u, huB⟩
    omega
  unfold score6; omega

/- Minimizer properties for `score6 T N` -/

private lemma min_M1 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u w : Pt} (huwE : ({u, w} : Blk) ∈ E6 T N) :
    Disjoint (freeCols c N u) (freeCols c N w) := by
  rw [disjoint_left]; intro i hiu hiw
  obtain ⟨N', hN', hE', hdE'⟩ := move1_step_E6 hN huwE hiu hiw
  have hlt : score6 T N' < score6 T N := score6_lt_of_dE_le
    (fun v => by rw [hdE' v]; omega)
    (by rw [hE', card_erase_of_mem huwE]; have := card_pos.mpr ⟨_, huwE⟩; omega)
    (by rw [hE']; exact erase_subset _ _)
  have := hmin N' hN'; omega

private lemma min_M2 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u w z : Pt} {i : Fin 6} (huwE : ({u, w} : Blk) ∈ E6 T N)
    (hiu : i ∈ freeCols c N u) (hwz : ({w, z} : Blk) ∈ N i) :
    Disjoint (freeCols c N w) (freeCols c N z) := by
  rw [disjoint_left]; intro j hjw hjz
  obtain ⟨N', hN', hE', hdE'⟩ := move2_step_E6 hN huwE hiu hwz hjw hjz
  have hlt : score6 T N' < score6 T N := score6_lt_of_dE_le
    (fun v => by rw [hdE' v]; omega)
    (by rw [hE', card_erase_of_mem huwE]; have := card_pos.mpr ⟨_, huwE⟩; omega)
    (by rw [hE']; exact erase_subset _ _)
  have := hmin N' hN'; omega

private lemma min_M4 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u w z x : Pt} {i : Fin 6} (hu6 : 6 ≤ dE T N u) (hux : u ≠ x)
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hzxE : ({z, x} : Blk) ∈ E6 T N)
    (hiu : i ∈ freeCols c N u) (hix : i ∈ freeCols c N x) (hwz : ({w, z} : Blk) ∈ N i) :
    False := by
  obtain ⟨N', hN', _, hdE'⟩ := move4_step_E6 hN hux huwE hzxE hiu hix hwz
  have hlt := score6_lt_of_move4 hdE' hux hu6
  have := hmin N' hN'; omega

private lemma min_M3_over7 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u w z : Pt} {i : Fin 6} (hu7 : 7 ≤ dE T N u)
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u) (hwz : ({w, z} : Blk) ∈ N i) :
    6 ≤ dE T N z := by
  by_contra! hz5
  obtain ⟨N', hN', _, hdE'⟩ := move3_step_E6 hN huwE hiu hwz
  have hzu : z ≠ u := fun h => by subst h; omega
  have hov_lt : over6 T N' < over6 T N := sum_lt_sum
    (fun v _ => by
      rw [hdE' v]
      by_cases hvu : v = u
      · subst hvu; simp; omega
      · by_cases hvz : v = z
        · subst hvz; simp [hzu]; omega
        · simp [hvu, hvz])
    ⟨u, mem_univ u, by rw [hdE' u, if_pos rfl]; omega⟩
  have hE1 := card_E6_le_66 T N; have hE2 := card_E6_le_66 T N'
  have hEB1 := card_EB6_le_66 T N; have hEB2 := card_EB6_le_66 T N'
  have hB1 := card_B6_le_12 T N; have hB2 := card_B6_le_12 T N'
  have hB21 := card_B6_2_le_12 T N; have hB22 := card_B6_2_le_12 T N'
  have := hmin N' hN'; unfold score6 at this; omega

private lemma min_M3_over8 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u w z : Pt} {i : Fin 6} (hu8 : 8 ≤ dE T N u)
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u) (hwz : ({w, z} : Blk) ∈ N i) :
    7 ≤ dE T N z := by
  have hz6 := min_M3_over7 hN hmin (by omega) huwE hiu hwz
  by_contra! hz7
  have hz_eq6 : dE T N z = 6 := by omega
  have hzu : z ≠ u := fun h => by subst h; omega
  obtain ⟨N', hN', _, hdE'⟩ := move3_step_E6 hN huwE hiu hwz
  have hov_eq : over6 T N' = over6 T N := by
    have hsplit (f : Pt → ℕ) : ∑ v : Pt, f v = f u + f z + ∑ v ∈ (univ.erase u).erase z, f v := by
      have hz_in : z ∈ univ.erase u := mem_erase.mpr ⟨hzu, mem_univ _⟩
      rw [← add_sum_erase univ f (mem_univ u), ← add_sum_erase (univ.erase u) f hz_in, add_assoc]
    unfold over6; rw [hsplit, hsplit]
    have hu' : dE T N' u = dE T N u - 1 := by rw [hdE' u, if_pos rfl]
    have hz' : dE T N' z = 7 := by rw [hdE' z, if_neg hzu, if_pos rfl, hz_eq6]
    have hrest : ∑ v ∈ (univ.erase u).erase z, (dE T N' v - 6) =
        ∑ v ∈ (univ.erase u).erase z, (dE T N v - 6) :=
      sum_congr rfl fun v hv => by
        have hvz := (mem_erase.mp hv).1
        have hvu := (mem_erase.mp (mem_erase.mp hv).2).1
        rw [hdE' v, if_neg hvu, if_neg hvz]
    rw [hrest, hu', hz', hz_eq6]; omega
  have hB_eq : B6 T N' = (B6 T N).erase z := by
    ext v; simp only [B6, mem_filter, mem_univ, true_and, mem_erase]
    rw [hdE' v]
    by_cases hvu : v = u
    · subst hvu; simp [hzu.symm]; omega
    · by_cases hvz : v = z
      · subst hvz; simp [hzu, hz_eq6]
      · simp [hvu, hvz]
  have hzB : z ∈ B6 T N := mem_filter.mpr ⟨mem_univ _, hz_eq6⟩
  have hB_lt : (B6 T N').card < (B6 T N).card := by
    rw [hB_eq, card_erase_of_mem hzB]; have := card_pos.mpr ⟨z, hzB⟩; omega
  have hE1 := card_E6_le_66 T N; have hE2 := card_E6_le_66 T N'
  have hEB1 := card_EB6_le_66 T N; have hEB2 := card_EB6_le_66 T N'
  have hB21 := card_B6_2_le_12 T N; have hB22 := card_B6_2_le_12 T N'
  have := hmin N' hN'; unfold score6 at this; omega

private lemma min_M3_B6 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    (hle6 : ∀ v : Pt, dE T N v ≤ 6)
    {u w z : Pt} {i : Fin 6} (huB : u ∈ B6 T N)
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u) (hwz : ({w, z} : Blk) ∈ N i) :
    5 ≤ dE T N z := by
  by_contra! hz4
  have hu6 : dE T N u = 6 := (mem_filter.mp huB).2
  have hzu : z ≠ u := fun h => by subst h; omega
  obtain ⟨N', hN', _, hdE'⟩ := move3_step_E6 hN huwE hiu hwz
  have hov0 : over6 T N' = 0 := sum_eq_zero fun v _ => by
    rw [hdE' v]; have := hle6 v; split_ifs <;> omega
  have hovN0 : over6 T N = 0 := sum_eq_zero fun v _ => by have := hle6 v; omega
  have hB_eq : B6 T N' = (B6 T N).erase u := by
    ext v; simp only [B6, mem_filter, mem_univ, true_and, mem_erase]
    rw [hdE' v]
    by_cases hvu : v = u
    · subst hvu; simp [hu6]
    · by_cases hvz : v = z
      · subst hvz; simp [hzu]; omega
      · simp [hvu, hvz]
  have hB_lt : (B6 T N').card < (B6 T N).card := by
    rw [hB_eq, card_erase_of_mem huB]; have := card_pos.mpr ⟨u, huB⟩; omega
  have hE1 := card_E6_le_66 T N; have hE2 := card_E6_le_66 T N'
  have hEB1 := card_EB6_le_66 T N; have hEB2 := card_EB6_le_66 T N'
  have hB21 := card_B6_2_le_12 T N; have hB22 := card_B6_2_le_12 T N'
  have := hmin N' hN'; unfold score6 at this; omega

private lemma min_M3_B6_2 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    (hle6 : ∀ v : Pt, dE T N v ≤ 6)
    {u w z : Pt} {i : Fin 6} (huB : u ∈ B6 T N) (hu2 : 2 ≤ d T u)
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u) (hwz : ({w, z} : Blk) ∈ N i)
    (hz5 : dE T N z = 5) :
    2 ≤ d T z := by
  by_contra! hz1
  have hu6 : dE T N u = 6 := (mem_filter.mp huB).2
  have hzu : z ≠ u := fun h => by subst h; omega
  obtain ⟨N', hN', _, hdE'⟩ := move3_step_E6 hN huwE hiu hwz
  have hov0 : over6 T N' = 0 := sum_eq_zero fun v _ => by
    rw [hdE' v]; have := hle6 v; split_ifs <;> omega
  have hovN0 : over6 T N = 0 := sum_eq_zero fun v _ => by have := hle6 v; omega
  have hB_eq : B6 T N' = insert z ((B6 T N).erase u) := by
    ext v; simp only [B6, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
    rw [hdE' v]
    by_cases hvu : v = u
    · subst hvu; simp [hzu.symm, hu6]
    · by_cases hvz : v = z
      · subst hvz; simp [hzu, hz5]
      · simp [hvu, hvz]
  have hz_notB : z ∉ B6 T N := fun h => by have := (mem_filter.mp h).2; omega
  have hB_card : (B6 T N').card = (B6 T N).card := by
    rw [hB_eq, card_insert_of_notMem (fun h => hz_notB (mem_of_mem_erase h)), card_erase_of_mem huB]
    have := card_pos.mpr ⟨u, huB⟩; omega
  have hB2_eq : B6_2 T N' = (B6_2 T N).erase u := by
    ext v; simp only [B6_2, mem_filter, mem_erase, hB_eq, mem_insert]
    constructor
    · rintro ⟨rfl | ⟨hvu, hvB⟩, hv2⟩
      · omega
      · exact ⟨hvu, hvB, hv2⟩
    · rintro ⟨hvu, hvB, hv2⟩
      exact ⟨Or.inr ⟨hvu, hvB⟩, hv2⟩
  have huB2 : u ∈ B6_2 T N := mem_filter.mpr ⟨huB, hu2⟩
  have hB2_lt : (B6_2 T N').card < (B6_2 T N).card := by
    rw [hB2_eq, card_erase_of_mem huB2]; have := card_pos.mpr ⟨u, huB2⟩; omega
  have hE1 := card_E6_le_66 T N; have hE2 := card_E6_le_66 T N'
  have hEB1 := card_EB6_le_66 T N; have hEB2 := card_EB6_le_66 T N'
  have := hmin N' hN'; unfold score6 at this; omega

private lemma min_M3_EB6 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    (hle6 : ∀ v : Pt, dE T N v ≤ 6)
    {u w z : Pt} {i : Fin 6} (huB : u ∈ B6 T N) (_hwB : w ∈ B6 T N)
    (hu1 : d T u = 1) (hz1 : d T z = 1) (hz5 : dE T N z = 5)
    (huwE : ({u, w} : Blk) ∈ E6 T N) (hiu : i ∈ freeCols c N u) (hwz : ({w, z} : Blk) ∈ N i) :
    ((B6 T N).filter fun v => ({u, v} : Blk) ∈ E6 T N).card ≤
      (((B6 T N).erase u).filter fun v => ({z, v} : Blk) ∈ E6 T N).card + 1 := by
  have hu6 : dE T N u = 6 := (mem_filter.mp huB).2
  have hzu : z ≠ u := fun h => by subst h; omega
  have hne_uw : u ≠ w := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp huwE).1).2
    rw [h, pair_eq_singleton, card_singleton] at h2; omega
  have hne_wz : w ≠ z := fun h => by
    have h2 := (mem_filter.mp (hN.hpairs i hwz)).2
    rw [h, pair_eq_singleton, card_singleton] at h2; omega
  obtain ⟨N', hN', hE', hdE'⟩ := move3_step_E6 hN huwE hiu hwz
  have hov0 : over6 T N' = 0 := sum_eq_zero fun v _ => by
    rw [hdE' v]; have := hle6 v; split_ifs <;> omega
  have hovN0 : over6 T N = 0 := sum_eq_zero fun v _ => by have := hle6 v; omega
  have hB_eq : B6 T N' = insert z ((B6 T N).erase u) := by
    ext v; simp only [B6, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
    rw [hdE' v]
    by_cases hvu : v = u
    · subst hvu; simp [hzu.symm, hu6]
    · by_cases hvz : v = z
      · subst hvz; simp [hzu, hz5]
      · simp [hvu, hvz]
  have hz_notB : z ∉ B6 T N := fun h => by have := (mem_filter.mp h).2; omega
  have hB_card : (B6 T N').card = (B6 T N).card := by
    rw [hB_eq, card_insert_of_notMem (fun h => hz_notB (mem_of_mem_erase h)), card_erase_of_mem huB]
    have := card_pos.mpr ⟨u, huB⟩; omega
  have hB2_eq : B6_2 T N' = B6_2 T N := by
    ext v; simp only [B6_2, mem_filter, hB_eq, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_, hvB⟩, hv2⟩
      · omega
      · exact ⟨hvB, hv2⟩
    · rintro ⟨hvB, hv2⟩
      have hvu : v ≠ u := fun h => by subst h; omega
      exact ⟨Or.inr ⟨hvu, hvB⟩, hv2⟩
  -- Compare E_B6 T N' and E_B6 T N via the common core `CoreE = E_B6(B6 \ {u})`
  let B0 := (B6 T N).erase u
  let CoreE := (E6 T N).filter fun e => e ⊆ B0
  let Lost := (E6 T N).filter fun e => u ∈ e ∧ e ⊆ B6 T N
  let Gained := (E6 T N').filter fun e => z ∈ e ∧ e ⊆ insert z B0
  have hEB_part : E_B6 T N = CoreE ∪ Lost := by
    ext e; simp only [E_B6, CoreE, Lost, B0, mem_union, mem_filter]
    constructor
    · rintro ⟨heE, heB⟩
      by_cases hue : u ∈ e
      · exact Or.inr ⟨heE, hue, heB⟩
      · exact Or.inl ⟨heE, fun v hv => mem_erase.mpr ⟨fun h => hue (h ▸ hv), heB hv⟩⟩
    · rintro (⟨heE, heB0⟩ | ⟨heE, _, heB⟩)
      · exact ⟨heE, fun v hv => mem_of_mem_erase (heB0 hv)⟩
      · exact ⟨heE, heB⟩
  have hdisj_CL : Disjoint CoreE Lost := disjoint_left.mpr fun e h1 h2 =>
    (mem_erase.mp ((mem_filter.mp h1).2 (mem_filter.mp h2).2.1)).1 rfl
  have hEB'_part : E_B6 T N' = CoreE ∪ Gained := by
    ext e; simp only [E_B6, CoreE, Gained, B0, hB_eq, mem_union, mem_filter]
    constructor
    · rintro ⟨heE', heB'⟩
      by_cases hze : z ∈ e
      · exact Or.inr ⟨heE', hze, heB'⟩
      · refine Or.inl ⟨?_, fun v hv => (mem_insert.mp (heB' hv)).resolve_left (fun h => hze (h ▸ hv))⟩
        rw [hE'] at heE'
        have he_ne_wz : e ≠ {w, z} := fun h => hze (h ▸ by simp)
        exact (mem_insert.mp (mem_of_mem_erase heE')).resolve_left he_ne_wz
    · rintro (⟨heE, heB0⟩ | ⟨heE', _, heB'⟩)
      · refine ⟨?_, fun v hv => mem_insert_of_mem (heB0 hv)⟩
        rw [hE']
        have he_ne_uw : e ≠ {u, w} := fun h =>
          (mem_erase.mp (heB0 (h ▸ by simp : u ∈ e))).1 rfl
        exact mem_erase.mpr ⟨he_ne_uw, mem_insert_of_mem heE⟩
      · exact ⟨heE', heB'⟩
  have hdisj_CG : Disjoint CoreE Gained := disjoint_left.mpr fun e h1 h2 =>
    hz_notB (mem_of_mem_erase ((mem_filter.mp h1).2 (mem_filter.mp h2).2.1))
  have hLost_card : ((B6 T N).filter fun v => ({u, v} : Blk) ∈ E6 T N).card = Lost.card := by
    refine card_bij (fun v _ => ({u, v} : Blk)) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvB, hvE⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hvE, by simp, insert_subset huB (singleton_subset_iff.mpr hvB)⟩
    · intro v1 h1 v2 h2 heq
      have hne1 : u ≠ v1 := fun h => by
        have h2' := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).2).1).2
        rw [h, pair_eq_singleton, card_singleton] at h2'; omega
      have h1in : v1 ∈ ({u, v2} : Blk) := heq ▸ (by simp)
      rcases mem_insert.mp h1in with h' | h'; exact absurd h'.symm hne1; exact mem_singleton.mp h'
    · intro e he
      obtain ⟨heE, hue, heB⟩ := mem_filter.mp he
      have h2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
      obtain ⟨v, _, rfl⟩ := pair_other h2 hue
      exact ⟨v, mem_filter.mpr ⟨heB (by simp), heE⟩, rfl⟩
  have hGained_card : Gained.card ≤ (B0.filter fun v => ({z, v} : Blk) ∈ E6 T N).card + 1 := by
    have hsub : Gained ⊆ insert ({w, z} : Blk) ((B0.filter fun v => ({z, v} : Blk) ∈ E6 T N).image fun v => ({z, v} : Blk)) := by
      intro e he
      obtain ⟨heE', hze, heB'⟩ := mem_filter.mp he
      by_cases hewz : e = {w, z}
      · exact hewz ▸ mem_insert_self _ _
      · apply mem_insert_of_mem
        rw [hE'] at heE'
        have heE : e ∈ E6 T N := (mem_insert.mp (mem_of_mem_erase heE')).resolve_left hewz
        have h2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
        obtain ⟨v, hvz, rfl⟩ := pair_other h2 hze
        have hvB0 : v ∈ B0 := (mem_insert.mp (heB' (by simp))).resolve_left hvz
        exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hvB0, heE⟩, rfl⟩
    exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (Nat.add_le_add_right card_image_le 1))
  have hEB_card : (E_B6 T N).card = CoreE.card + Lost.card := by
    rw [hEB_part, card_union_of_disjoint hdisj_CL]
  have hEB'_card : (E_B6 T N').card = CoreE.card + Gained.card := by
    rw [hEB'_part, card_union_of_disjoint hdisj_CG]
  have hE1 := card_E6_le_66 T N; have hE2 := card_E6_le_66 T N'
  have hmin_le := hmin N' hN'
  unfold score6 at hmin_le
  rw [hov0, hovN0, hB_card, hB2_eq, hEB_card, hEB'_card] at hmin_le
  rw [hLost_card]
  change Gained.card ≤ (((B6 T N).erase u).filter fun v => ({z, v} : Blk) ∈ E6 T N).card + 1 at hGained_card
  omega

/- Helper: Y = E-neighbors of u, and matching out of Y \ tVerts c i -/

private lemma card_Enbrs {T : Spc} {N : Fin 6 → Spc} (u : Pt) :
    (univ.filter fun w : Pt => ({u, w} : Blk) ∈ E6 T N).card = dE T N u := by
  unfold dE d
  refine card_bij (fun w _ => ({u, w} : Blk)) (fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).2, by simp⟩) ?_ ?_
  · intro w1 h1 w2 h2 heq
    have hne1 : u ≠ w1 := fun h => by
      have h2' := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).2).1).2
      rw [h, pair_eq_singleton, card_singleton] at h2'; omega
    have h1in : w1 ∈ ({u, w2} : Blk) := heq ▸ (by simp)
    rcases mem_insert.mp h1in with h' | h'
    · exact absurd h'.symm hne1
    · exact mem_singleton.mp h'
  · intro e he
    obtain ⟨heE, hue⟩ := mem_filter.mp he
    have h2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
    obtain ⟨w, _, rfl⟩ := pair_other h2 hue
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, heE⟩, rfl⟩

private lemma match_from_Enbr {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u w : Pt} {i : Fin 6} (huwE : ({u, w} : Blk) ∈ E6 T N)
    (hiu : i ∈ freeCols c N u) (hwnot : w ∉ tVerts c i) :
    ∃ z : Pt, z ≠ w ∧ ({w, z} : Blk) ∈ N i := by
  have hnot_free : i ∉ freeCols c N w := fun h => disjoint_left.mp (min_M1 hN hmin huwE) hiu h
  have hused : i ∈ usedCols c N w := by
    by_contra h; exact hnot_free (mem_sdiff.mpr ⟨mem_univ _, h⟩)
  rcases mem_union.mp hused with ht | hn
  · exact absurd (mem_tVerts_iff.mpr ht) hwnot
  · obtain ⟨e, heNi, hwe⟩ := mem_nCols_iff.mp hn
    have h2 := (mem_filter.mp (hN.hpairs i heNi)).2
    obtain ⟨z, hzw, rfl⟩ := pair_other h2 hwe
    exact ⟨z, hzw, heNi⟩

private lemma dE_add_dT_eq {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin 6 → Spc} (hN : Compat6 T c N) (v : Pt) :
    dE T N v + d T v = 5 + (freeCols c N v).card := by
  have h1 := dE_eq hT hN v; have h2 := card_freeCols hc hN v; omega

/- Phase 1a: No vertex has `8 ≤ dE T N u` -/

private lemma phase1_le7 {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2)
    {N : Fin 6 → Spc} (hN : Compat6 T c N)
    (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    (u : Pt) : dE T N u ≤ 7 := by
  by_contra! hu8
  let Y : Blk := univ.filter fun w : Pt => ({u, w} : Blk) ∈ E6 T N
  set F : Finset (Fin 6) := freeCols c N u
  have hY_card : Y.card = dE T N u := card_Enbrs u
  have hF_ge4 : 4 ≤ F.card := by
    have h1 := dE_add_dT_eq hT hc hN u; have h2 := Packing.full hT u
    change dE T N u + d T u = 5 + F.card at h1; omega
  have hlow8 : 8 ≤ ∑ i ∈ F, (Y \ tVerts c i).card := by
    calc 8 ≤ 2 * F.card := by omega
      _ = ∑ _i ∈ F, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ F, (Y \ tVerts c i).card := sum_le_sum fun i _ => by
          have h1 := card_sdiff_add_card_inter Y (tVerts c i)
          have h2 := (card_le_card (inter_subset_right (s₁ := Y) (s₂ := tVerts c i))).trans (card_tVerts_le6 hT hpair i)
          omega
  have hY_le6 : ∀ w ∈ Y, dE T N w ≤ 6 := fun w hwY => by
    have hdisj : Disjoint F (freeCols c N w) := min_M1 hN hmin (mem_filter.mp hwY).2
    have hc' := card_le_univ (freeCols c N w ∪ F)
    rw [card_union_of_disjoint hdisj.symm, Fintype.card_fin] at hc'
    have := dE_add_dT_eq hT hc hN w; have := Packing.full hT w; omega
  let Bu : Blk := univ \ insert u Y
  have hu_notY : u ∉ Y := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).2).1).2
    rw [pair_eq_singleton, card_singleton] at h2; omega
  have hBu_le3 : Bu.card ≤ 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hu_notY, hY_card]; omega
  let Pairs_YW := F.sigma (fun i => Y \ tVerts c i)
  have hpick : ∀ p ∈ Pairs_YW, ∃ z ∈ Bu, 7 ≤ dE T N z ∧ ({p.2, z} : Blk) ∈ N p.1 := fun p hp => by
    obtain ⟨hiF, hw⟩ := mem_sigma.mp hp
    obtain ⟨hwY, hwnot⟩ := mem_sdiff.mp hw
    have huwE := (mem_filter.mp hwY).2
    obtain ⟨z, _, hwz⟩ := match_from_Enbr hN hmin huwE hiF hwnot
    have hz7 : 7 ≤ dE T N z := min_M3_over8 hN hmin hu8 huwE hiF hwz
    have hzu : z ≠ u := fun h => by
      subst h; exact (mem_sdiff.mp hiF).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{p.2, z}, hwz, by simp⟩))
    have hznotY : z ∉ Y := fun hzY => by have := hY_le6 z hzY; omega
    refine ⟨z, mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩, hz7, hwz⟩
    rcases mem_insert.mp h with rfl | h'; exact hzu rfl; exact hznotY h'
  choose g hg using hpick
  let GoodBu := Bu.filter fun z => 7 ≤ dE T N z
  let Target := GoodBu.sigma (fun z => nCols N z)
  have hTarget_le6 : Target.card ≤ 6 := by
    rw [card_sigma]
    calc ∑ z ∈ GoodBu, (nCols N z).card
        ≤ ∑ _z ∈ GoodBu, 2 := sum_le_sum fun z hz => by
            rw [card_nCols hN z]; have := (mem_filter.mp hz).2
            have := dE_eq hT hN z; have := Packing.full hT z; omega
      _ = 2 * GoodBu.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ 6 := by have := card_le_card (show GoodBu ⊆ Bu from filter_subset _ _); omega
  let fn : (Σ _ : Fin 6, Pt) → (Σ _ : Pt, Fin 6) := fun p => if h : p ∈ Pairs_YW then ⟨g p h, p.1⟩ else ⟨u, 0⟩
  have hsub_T : Pairs_YW.image fn ⊆ Target := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    simp only [fn, dif_pos hp]
    obtain ⟨hzBu, hz7, hwz⟩ := hg p hp
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hzBu, hz7⟩, mem_nCols_iff.mpr ⟨{p.2, g p hp}, hwz, by simp⟩⟩
  have hinj : Set.InjOn fn Pairs_YW := by
    intro p1 h1 p2 h2 heq
    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
    dsimp only [fn] at heq; rw [dif_pos h1', dif_pos h2', Sigma.mk.inj_iff] at heq
    obtain ⟨hz_eq, hi_eq⟩ := heq; rw [heq_eq_eq] at hi_eq
    have h1e : ({p1.2, g p1 h1'} : Blk) ∈ N p1.1 := (hg p1 h1').2.2
    have h2e : ({p2.2, g p1 h1'} : Blk) ∈ N p1.1 := by rw [hi_eq, hz_eq]; exact (hg p2 h2').2.2
    have he_eq : ({p1.2, g p1 h1'} : Blk) = {p2.2, g p1 h1'} := by
      by_contra hne
      exact disjoint_left.mp (hN.hmatch p1.1 _ h1e _ h2e hne)
        (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    have hv_eq : p1.2 = p2.2 := by
      have hne1 : p1.2 ≠ g p1 h1' := fun h => by
        have h2'' := (mem_filter.mp (hN.hpairs p1.1 h1e)).2
        rw [h, pair_eq_singleton, card_singleton] at h2''; omega
      have hin : p1.2 ∈ ({p2.2, g p1 h1'} : Blk) := he_eq ▸ (by simp)
      rcases mem_insert.mp hin with h' | h'; exact h'; exact absurd (mem_singleton.mp h') hne1
    cases p1; cases p2; simp only at hi_eq hv_eq; subst hi_eq; subst hv_eq; rfl
  have hle6 := (card_le_card hsub_T).trans hTarget_le6
  rw [card_image_of_injOn hinj, card_sigma] at hle6
  omega

/- Phase 1 shared infrastructure for `dE T N u = 7` -/

private lemma card_tVerts_mul3 {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (i : Fin 6) :
    (tVerts c i).card = 3 * (univ.filter fun A : ↑T => c A = i).card := by
  unfold tVerts
  rw [card_biUnion]
  · calc ∑ A ∈ univ.filter (fun A : ↑T => c A = i), A.1.card
        = ∑ _A ∈ univ.filter (fun A : ↑T => c A = i), 3 :=
          sum_congr rfl fun A _ => Packing.size hT A.1 A.2
      _ = 3 * (univ.filter fun A : ↑T => c A = i).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  · intro A hA B hB hAB
    change Disjoint A.1 B.1
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    exact hc A B hAB (nonempty_iff_ne_empty.mpr hne)
      ((mem_filter.mp (Finset.mem_coe.mp hA)).2.trans (mem_filter.mp (Finset.mem_coe.mp hB)).2.symm)

private lemma dE7_match_Bu {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin 6 → Spc} (hN : Compat6 T c N)
    (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u : Pt} (hu7 : dE T N u = 7) {i : Fin 6} (hiF : i ∈ freeCols c N u)
    {w : Pt} (huwE : ({u, w} : Blk) ∈ E6 T N) (hwnot : w ∉ tVerts c i) :
    ∃ z ∈ (univ \ insert u (univ.filter fun v : Pt => ({u, v} : Blk) ∈ E6 T N)),
      6 ≤ dE T N z ∧ ({w, z} : Blk) ∈ N i := by
  have hF_ge3 : 3 ≤ (freeCols c N u).card := by
    have := dE_add_dT_eq hT hc hN u; have := Packing.full hT u; omega
  obtain ⟨z, _, hwz⟩ := match_from_Enbr hN hmin huwE hiF hwnot
  have hz6 : 6 ≤ dE T N z := min_M3_over7 hN hmin (by omega) huwE hiF hwz
  have hzu : z ≠ u := fun h => by
    subst h; exact (mem_sdiff.mp hiF).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{w, z}, hwz, by simp⟩))
  have hznotY : z ∉ univ.filter fun v : Pt => ({u, v} : Blk) ∈ E6 T N := fun hzY => by
    have huzE := (mem_filter.mp hzY).2
    have hw6 : 6 ≤ dE T N w := min_M3_over7 hN hmin (by omega) huzE hiF (by rwa [pair_comm])
    have hfw : 2 ≤ (freeCols c N w).card := by
      have := dE_add_dT_eq hT hc hN w; have := Packing.full hT w; omega
    have hfz : 2 ≤ (freeCols c N z).card := by
      have := dE_add_dT_eq hT hc hN z; have := Packing.full hT z; omega
    have hdisj := min_M2 hN hmin huwE hiF hwz
    have hdw := min_M1 hN hmin huwE
    have hdz := min_M1 hN hmin huzE
    have hle := card_le_univ (freeCols c N u ∪ freeCols c N w ∪ freeCols c N z)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdz, hdisj⟩),
      card_union_of_disjoint hdw, Fintype.card_fin] at hle
    omega
  refine ⟨z, mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩, hz6, hwz⟩
  rcases mem_insert.mp h with rfl | h'; exact hzu rfl; exact hznotY h'

private lemma dE7_color_types {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2)
    {N : Fin 6 → Spc} (hN : Compat6 T c N)
    (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u : Pt} (hu7 : dE T N u = 7) {j : Fin 6} (hjF : j ∈ freeCols c N u) :
    let Y : Blk := univ.filter fun w : Pt => ({u, w} : Blk) ∈ E6 T N
    let Bu : Blk := univ \ insert u Y
    let Rj : Blk := Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j
    Rj.card = (Y \ tVerts c j).card ∧
      ((Rj.card = 4 ∧ (Bu ∩ tVerts c j).card = 0) ∨
       (Rj.card = 2 ∧ (Bu ∩ tVerts c j).card = 1) ∨
       (Rj.card = 1 ∧ (Bu ∩ tVerts c j).card = 0)) := by
  intro Y Bu Rj
  have hu_notY : u ∉ Y := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).2).1).2
    rw [pair_eq_singleton, card_singleton] at h2; omega
  have hY7 : Y.card = 7 := by rw [card_Enbrs u, hu7]
  have hBu4 : Bu.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hu_notY, hY7]
  have hu_not_tj : u ∉ tVerts c j := fun h =>
    (mem_sdiff.mp hjF).2 (mem_union_left _ (mem_tVerts_iff.mp h))
  have hpick : ∀ w ∈ Y \ tVerts c j, ∃ z ∈ Bu, ({w, z} : Blk) ∈ N j := fun w hw => by
    obtain ⟨hwY, hwnot⟩ := mem_sdiff.mp hw
    obtain ⟨z, hzBu, _, hwz⟩ := dE7_match_Bu hT hc hN hmin hu7 hjF (mem_filter.mp hwY).2 hwnot
    exact ⟨z, hzBu, hwz⟩
  choose g hg using hpick
  let fn : Pt → Pt := fun w => if h : w ∈ Y \ tVerts c j then g w h else u
  have hinj : Set.InjOn fn (Y \ tVerts c j : Finset Pt) := by
    intro w1 h1 w2 h2 heq
    have h1' : w1 ∈ Y \ tVerts c j := h1
    have h2' : w2 ∈ Y \ tVerts c j := h2
    dsimp only [fn] at heq; rw [dif_pos h1', dif_pos h2'] at heq
    have he1 := (hg w1 h1').2; have he2 : ({w2, g w1 h1'} : Blk) ∈ N j := heq ▸ (hg w2 h2').2
    have he_eq : ({w1, g w1 h1'} : Blk) = {w2, g w1 h1'} := by
      by_contra hne
      exact disjoint_left.mp (hN.hmatch j _ he1 _ he2 hne) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    have hne1 : w1 ≠ g w1 h1' := fun h => by
      have h2'' := (mem_filter.mp (hN.hpairs j he1)).2
      rw [← h, pair_eq_singleton, card_singleton] at h2''; omega
    have hin : w1 ∈ ({w2, g w1 h1'} : Blk) := he_eq ▸ (by simp)
    rcases mem_insert.mp hin with h' | h'; exact h'; exact absurd (mem_singleton.mp h') hne1
  have himg : (Y \ tVerts c j).image fn = Rj := by
    ext z; simp only [mem_image, Rj, mem_filter]
    constructor
    · rintro ⟨w, hw, rfl⟩; simp only [fn, dif_pos hw]
      exact ⟨(hg w hw).1, w, (mem_sdiff.mp hw).1, by rw [pair_comm]; exact (hg w hw).2⟩
    · rintro ⟨hzBu, w, hwY, hzw⟩
      have hwnot : w ∉ tVerts c j := fun ht => by
        obtain ⟨A, hwA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp ht)
        exact disjoint_left.mp (hN.havoid A {z, w} (hcA.symm ▸ hzw)) hwA (by simp)
      have hw : w ∈ Y \ tVerts c j := mem_sdiff.mpr ⟨hwY, hwnot⟩
      refine ⟨w, hw, ?_⟩
      simp only [fn, dif_pos hw]
      have hge := (hg w hw).2
      have he_eq : ({w, g w hw} : Blk) = {w, z} := by
        by_contra hne
        exact disjoint_left.mp (hN.hmatch j _ hge _ (by rwa [pair_comm]) hne) (mem_insert_self _ _) (mem_insert_self _ _)
      have hne_wz : w ≠ z := fun h => by
        have h2 := (mem_filter.mp (hN.hpairs j hzw)).2
        rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have hin : g w hw ∈ ({w, z} : Blk) := he_eq ▸ (by simp)
      rcases mem_insert.mp hin with h' | h'
      · exfalso; have h2 := (mem_filter.mp (hN.hpairs j hge)).2
        rw [h', pair_eq_singleton, card_singleton] at h2; omega
      · exact mem_singleton.mp h'
  have hRj_eq : Rj.card = (Y \ tVerts c j).card := by rw [← himg, card_image_of_injOn hinj]
  have hRj_sub : Rj ⊆ Bu \ tVerts c j := fun z hz => by
    obtain ⟨hzBu, w, _, hzw⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hzBu, fun ht => ?_⟩
    obtain ⟨A, hzA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp ht)
    exact disjoint_left.mp (hN.havoid A {z, w} (hcA.symm ▸ hzw)) hzA (by simp)
  have hRj_le : Rj.card ≤ (Bu \ tVerts c j).card := card_le_card hRj_sub
  have hpart : tVerts c j = (Y ∩ tVerts c j) ∪ (Bu ∩ tVerts c j) := by
    ext v; simp only [mem_union, mem_inter, Bu, mem_sdiff, mem_univ, true_and, mem_insert]
    constructor
    · intro hv
      by_cases hvY : v ∈ Y
      · exact Or.inl ⟨hvY, hv⟩
      · exact Or.inr ⟨fun h => by rcases h with rfl | h'; exact hu_not_tj hv; exact hvY h', hv⟩
    · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
  have hdisj_part : Disjoint (Y ∩ tVerts c j) (Bu ∩ tVerts c j) := disjoint_left.mpr fun v h1 h2 =>
    (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_insert_of_mem (mem_inter.mp h1).1)
  have hsum_t : (tVerts c j).card = (Y ∩ tVerts c j).card + (Bu ∩ tVerts c j).card := by
    conv_lhs => rw [hpart]
    exact card_union_of_disjoint hdisj_part
  have hmul3 := card_tVerts_mul3 hT hc j
  have hk_le2 := hpair j
  have hY_s := card_sdiff_add_card_inter Y (tVerts c j)
  have hBu_s := card_sdiff_add_card_inter Bu (tVerts c j)
  refine ⟨hRj_eq, ?_⟩
  have ha_le : (Y ∩ tVerts c j).card ≤ 7 := by omega
  have hb_le : (Bu ∩ tVerts c j).card ≤ 4 := by omega
  omega

private lemma dE7_master_ineq {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2)
    {N : Fin 6 → Spc} (hN : Compat6 T c N)
    (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u : Pt} (hu7 : dE T N u = 7) (K : Fin 6 → ℕ)
    (hK : ∀ c0 ∈ univ \ freeCols c N u,
      K c0 ≤ ((univ.filter fun w : Pt => ({u, w} : Blk) ∈ E6 T N).filter fun w => c0 ∉ freeCols c N w).card) :
    let Y : Blk := univ.filter fun w : Pt => ({u, w} : Blk) ∈ E6 T N
    let Bu : Blk := univ \ insert u Y
    let F : Finset (Fin 6) := freeCols c N u
    let eY (z : Pt) : ℕ := (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N).card
    let r (z : Pt) : ℕ := (F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card
    (∑ z ∈ Bu, eY z) + (∑ c0 ∈ univ \ F, (Y ∩ tVerts c c0).card) + (∑ c0 ∈ univ \ F, K c0) + 14 * F.card
      ≤ 70 + ∑ z ∈ Bu, r z := by
  intro Y Bu F eY r
  have hY7 : Y.card = 7 := by rw [card_Enbrs u, hu7]
  have hsum_id : ∑ w ∈ Y, dE T N w + ∑ w ∈ Y, d T w = 35 + ∑ w ∈ Y, (freeCols c N w).card := by
    rw [← sum_add_distrib]
    calc ∑ w ∈ Y, (dE T N w + d T w)
        = ∑ w ∈ Y, (5 + (freeCols c N w).card) := sum_congr rfl fun w _ => dE_add_dT_eq hT hc hN w
      _ = ∑ _w ∈ Y, 5 + ∑ w ∈ Y, (freeCols c N w).card := sum_add_distrib
      _ = 35 + ∑ w ∈ Y, (freeCols c N w).card := by rw [sum_const, smul_eq_mul, hY7]
  have hsum_dE : 7 + ∑ z ∈ Bu, eY z ≤ ∑ w ∈ Y, dE T N w := by
    have heach : ∀ w ∈ Y, 1 + (Bu.filter fun z => ({z, w} : Blk) ∈ E6 T N).card ≤ dE T N w := fun w hwY => by
      rw [← card_Enbrs w]
      let S1 := insert u (Bu.filter fun z => ({z, w} : Blk) ∈ E6 T N)
      have hu_not_f : u ∉ Bu.filter fun z => ({z, w} : Blk) ∈ E6 T N := fun h =>
        (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_self _ _)
      have hsub : S1 ⊆ univ.filter fun v => ({w, v} : Blk) ∈ E6 T N := by
        intro v hv; rcases mem_insert.mp hv with rfl | hv'
        · exact mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact (mem_filter.mp hwY).2⟩
        · exact mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact (mem_filter.mp hv').2⟩
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem hu_not_f] at hcard; omega
    have h1 := sum_le_sum heach
    rw [sum_add_distrib, sum_const, smul_eq_mul, hY7] at h1
    have hswap : ∑ w ∈ Y, (Bu.filter fun z => ({z, w} : Blk) ∈ E6 T N).card = ∑ z ∈ Bu, eY z := by
      simp only [card_eq_sum_ones, eY, sum_filter]
      exact sum_comm
    omega
  have hsum_dT : ∑ w ∈ Y, d T w = ∑ i : Fin 6, (Y ∩ tVerts c i).card := by
    have h1 : ∀ w : Pt, d T w = (tCols c w).card := fun w => (card_tCols hc w).symm
    simp_rw [h1]
    have h2 : ∀ w : Pt, (tCols c w).card = ∑ i : Fin 6, if w ∈ tVerts c i then 1 else 0 := fun w => by
      rw [← sum_filter, card_eq_sum_ones]
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_tVerts_iff]
    simp_rw [h2]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, card_eq_sum_ones]
    refine sum_congr ?_ (fun _ _ => rfl); ext w; simp [mem_inter, mem_filter]
  have hsum_dT_split : ∑ w ∈ Y, d T w =
      (∑ c0 ∈ univ \ F, (Y ∩ tVerts c c0).card) + ∑ j ∈ F, (Y ∩ tVerts c j).card := by
    rw [hsum_dT, ← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ F)]
  have hsum_r : ∑ j ∈ F, (Y \ tVerts c j).card = ∑ z ∈ Bu, r z := by
    calc ∑ j ∈ F, (Y \ tVerts c j).card
        = ∑ j ∈ F, (Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card :=
          sum_congr rfl fun j hj => (dE7_color_types hT hc hpair hN hmin hu7 hj).1.symm
      _ = ∑ z ∈ Bu, r z := by
          simp only [card_eq_sum_ones, r, sum_filter]
          exact sum_comm
  have hsum_F_t : (∑ j ∈ F, (Y ∩ tVerts c j).card) + ∑ z ∈ Bu, r z = 7 * F.card := by
    rw [← hsum_r, ← sum_add_distrib]
    calc ∑ j ∈ F, ((Y ∩ tVerts c j).card + (Y \ tVerts c j).card)
        = ∑ _j ∈ F, 7 := sum_congr rfl fun j _ => by have := card_sdiff_add_card_inter Y (tVerts c j); omega
      _ = 7 * F.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum_F_w : (∑ w ∈ Y, (freeCols c N w).card) + ∑ c0 ∈ univ \ F, K c0 ≤ 7 * (univ \ F).card := by
    have hswap : ∑ w ∈ Y, (freeCols c N w).card =
        ∑ c0 ∈ univ \ F, (Y.filter fun w => c0 ∈ freeCols c N w).card := by
      have hsub : ∀ w ∈ Y, freeCols c N w ⊆ univ \ F := fun w hwY i hi =>
        mem_sdiff.mpr ⟨mem_univ _, fun hiF => disjoint_left.mp (min_M1 hN hmin (mem_filter.mp hwY).2) hiF hi⟩
      have h1 : ∀ w ∈ Y, (freeCols c N w).card = ∑ c0 ∈ univ \ F, if c0 ∈ freeCols c N w then 1 else 0 := fun w hw => by
        rw [← sum_filter, card_eq_sum_ones]
        congr 1; ext i; simp only [mem_filter]
        exact ⟨fun hi => ⟨hsub w hw hi, hi⟩, fun h => h.2⟩
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun c0 _ => ?_
      rw [← sum_filter, card_eq_sum_ones]
    rw [hswap, ← sum_add_distrib]
    calc ∑ c0 ∈ univ \ F, ((Y.filter fun w => c0 ∈ freeCols c N w).card + K c0)
        ≤ ∑ _c0 ∈ univ \ F, 7 := sum_le_sum fun c0 hc0 => by
            have h1 : K c0 ≤ (Y.filter fun w => c0 ∉ freeCols c N w).card := hK c0 hc0
            have h2 := card_filter_add_card_filter_not (s := Y) (p := fun w => c0 ∈ freeCols c N w)
            omega
      _ = 7 * (univ \ F).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hcompl_card : (univ \ F).card + F.card = 6 := by
    have := card_sdiff_add_card_eq_card (subset_univ F); rw [card_univ, Fintype.card_fin] at this; exact this
  omega

private lemma dE7_K_bound {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u z : Pt} {c0 : Fin 6} (hc0z : c0 ∈ freeCols c N z) :
    let Y : Blk := univ.filter fun w : Pt => ({u, w} : Blk) ∈ E6 T N
    let F : Finset (Fin 6) := freeCols c N u
    (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N).card +
      (F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card ≤
      (Y.filter fun w => c0 ∉ freeCols c N w).card := by
  intro Y F
  let YE := Y.filter fun w => ({z, w} : Blk) ∈ E6 T N
  let YR := Y.filter fun w => ∃ j ∈ F, ({z, w} : Blk) ∈ N j
  have hdisj : Disjoint YE YR := disjoint_left.mpr fun w h1 h2 => by
    obtain ⟨_, hE⟩ := mem_filter.mp h1
    obtain ⟨_, j, _, hNj⟩ := mem_filter.mp h2
    exact (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨j, mem_univ _, hNj⟩)
  have hsub : YE ∪ YR ⊆ Y.filter fun w => c0 ∉ freeCols c N w := by
    intro w hw; rcases mem_union.mp hw with h1 | h2
    · obtain ⟨hwY, hzwE⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨hwY, fun hc0w => disjoint_left.mp (min_M1 hN hmin hzwE) hc0z hc0w⟩
    · obtain ⟨hwY, j, hjF, hzwN⟩ := mem_filter.mp h2
      have hdisj' := min_M2 hN hmin (mem_filter.mp hwY).2 hjF (by rwa [pair_comm])
      exact mem_filter.mpr ⟨hwY, fun hc0w => disjoint_left.mp hdisj' hc0w hc0z⟩
  let RYz := F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j
  have hpick : ∀ j ∈ RYz, ∃ w ∈ Y, ({z, w} : Blk) ∈ N j := fun j hj => (mem_filter.mp hj).2
  choose g hg using hpick
  let fn : Fin 6 → Pt := fun j => if h : j ∈ RYz then g j h else u
  have hinj : Set.InjOn fn RYz := by
    intro j1 h1 j2 h2 heq
    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
    dsimp only [fn] at heq; rw [dif_pos h1', dif_pos h2'] at heq
    by_contra hne
    have he1 := (hg j1 h1').2; have he2 : ({z, g j1 h1'} : Blk) ∈ N j2 := heq ▸ (hg j2 h2').2
    exact disjoint_left.mp (hN.hunique j1 j2 hne) he1 he2
  have himg_sub : RYz.image fn ⊆ YR := by
    intro w hw; obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    simp only [fn, dif_pos hj]
    exact mem_filter.mpr ⟨(hg j hj).1, j, (mem_filter.mp hj).1, (hg j hj).2⟩
  have hRY_le : RYz.card ≤ YR.card := by
    rw [← card_image_of_injOn hinj]; exact card_le_card himg_sub
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hle
  change YE.card + RYz.card ≤ _
  omega

/- Phase 1b: No vertex has `d T u = 2 ∧ dE T N u = 7` -/

private lemma phase1_case20 {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2)
    {N : Fin 6 → Spc} (hN : Compat6 T c N)
    (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u : Pt} (hdu2 : d T u = 2) (hu7 : dE T N u = 7) : False := by
  have hdegN0 : degN N u = 0 := by have := dE_eq hT hN u; omega
  set Y : Blk := univ.filter fun w : Pt => ({u, w} : Blk) ∈ E6 T N
  set F : Finset (Fin 6) := freeCols c N u
  have hY7 : Y.card = 7 := by rw [card_Enbrs u, hu7]
  have hF4 : F.card = 4 := by
    have := card_freeCols hc hN u; change F.card + d T u + degN N u = 6 at this; omega
  have hu_notY : u ∉ Y := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).2).1).2
    rw [pair_eq_singleton, card_singleton] at h2; omega
  set Bu : Blk := univ \ insert u Y
  have hBu4 : Bu.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hu_notY, hY7]
  have hBu_triple : ∀ z ∈ Bu, z ≠ u ∧ ∃ t ∈ T, u ∈ t ∧ z ∈ t := fun z hz => by
    have hnot : z ∉ insert u Y := (mem_sdiff.mp hz).2
    have hzu : z ≠ u := fun h => hnot (h ▸ mem_insert_self _ _)
    have hznotY : z ∉ Y := fun h => hnot (mem_insert_of_mem h)
    have hnotU : ({u, z} : Blk) ∉ U6 N := fun hU => by
      have hpos : 1 ≤ degN N u := card_pos.mpr ⟨{u, z}, mem_filter.mpr ⟨hU, by simp⟩⟩
      omega
    refine ⟨hzu, ?_⟩
    by_contra hno; push Not at hno
    exact hznotY (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr
      ⟨(pair_mem_P_iff hT hzu.symm).mpr fun t ht h => hno t ht h.1 h.2, hnotU⟩⟩)
  obtain ⟨t1, t2, ht12, hTu_eq⟩ := card_eq_two.mp hdu2
  have ht1_in : t1 ∈ T.filter fun t => u ∈ t := hTu_eq ▸ mem_insert_self _ _
  have ht2_in : t2 ∈ T.filter fun t => u ∈ t := hTu_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have ht1T : t1 ∈ T := (mem_filter.mp ht1_in).1; have hut1 : u ∈ t1 := (mem_filter.mp ht1_in).2
  have ht2T : t2 ∈ T := (mem_filter.mp ht2_in).1; have hut2 : u ∈ t2 := (mem_filter.mp ht2_in).2
  set c1 := c ⟨t1, ht1T⟩; set c2 := c ⟨t2, ht2T⟩
  have hc12 : c1 ≠ c2 := hc ⟨t1, ht1T⟩ ⟨t2, ht2T⟩ (fun h => ht12 (congrArg Subtype.val h)) ⟨u, mem_inter.mpr ⟨hut1, hut2⟩⟩
  have hF_compl : univ \ F = {c1, c2} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro i hi; rcases mem_insert.mp hi with rfl | hi'
      · exact mem_sdiff.mpr ⟨mem_univ _, fun hf => (mem_sdiff.mp hf).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨⟨t1, ht1T⟩, hut1, rfl⟩))⟩
      · rw [mem_singleton.mp hi']
        exact mem_sdiff.mpr ⟨mem_univ _, fun hf => (mem_sdiff.mp hf).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨⟨t2, ht2T⟩, hut2, rfl⟩))⟩
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hF4, card_pair hc12]
  have ht1e_card : (t1.erase u).card = 2 := by rw [card_erase_of_mem hut1, Packing.size hT t1 ht1T]
  have ht2e_card : (t2.erase u).card = 2 := by rw [card_erase_of_mem hut2, Packing.size hT t2 ht2T]
  have ht12_disj : Disjoint (t1.erase u) (t2.erase u) := disjoint_left.mpr fun z h1 h2 => by
    have hzu := (mem_erase.mp h1).1
    have hsub : ({u, z} : Blk) ⊆ t1 ∩ t2 := insert_subset (mem_inter.mpr ⟨hut1, hut2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
    have h2 := (card_pair hzu.symm) ▸ card_le_card hsub
    have h1' := Packing.linear hT t1 ht1T t2 ht2T ht12; omega
  have hBu_eq_union : Bu = (t1.erase u) ∪ (t2.erase u) := by
    ext z; simp only [mem_union]
    constructor
    · intro hz; obtain ⟨hzu, t, htT, hut, hzt⟩ := hBu_triple z hz
      have ht_in : t ∈ ({t1, t2} : Spc) := hTu_eq ▸ mem_filter.mpr ⟨htT, hut⟩
      rcases mem_insert.mp ht_in with rfl | ht'
      · exact Or.inl (mem_erase.mpr ⟨hzu, hzt⟩)
      · exact Or.inr (mem_erase.mpr ⟨hzu, (mem_singleton.mp ht') ▸ hzt⟩)
    · rintro (hz | hz)
      · obtain ⟨hzu, hzt1⟩ := mem_erase.mp hz
        refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_insert.mp h with rfl | hzY; exact hzu rfl
        exact ((pair_mem_P_iff hT hzu.symm).mp (mem_sdiff.mp (mem_filter.mp hzY).2).1) t1 ht1T ⟨hut1, hzt1⟩
      · obtain ⟨hzu, hzt2⟩ := mem_erase.mp hz
        refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_insert.mp h with rfl | hzY; exact hzu rfl
        exact ((pair_mem_P_iff hT hzu.symm).mp (mem_sdiff.mp (mem_filter.mp hzY).2).1) t2 ht2T ⟨hut2, hzt2⟩
  let Rj (j : Fin 6) : Blk := Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j
  let Tj (j : Fin 6) : Blk := Bu ∩ tVerts c j
  let NjBu (j : Fin 6) : Blk := Bu.filter fun z => ∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N j
  let Fj (j : Fin 6) : Blk := Bu.filter fun z => j ∈ freeCols c N z
  have hCT : ∀ j ∈ F, ((Rj j).card = 4 ∧ (Tj j).card = 0) ∨ ((Rj j).card = 2 ∧ (Tj j).card = 1) ∨
      ((Rj j).card = 1 ∧ (Tj j).card = 0) := fun j hjF =>
    (dE7_color_types hT hc hpair hN hmin hu7 hjF).2
  have hcross_P : ∀ a ∈ t1.erase u, ∀ b ∈ t2.erase u, ({a, b} : Blk) ∈ Pairs (complete T) := fun a ha b hb => by
    have hab : a ≠ b := fun h => disjoint_left.mp ht12_disj ha (h ▸ hb)
    refine (pair_mem_P_iff hT hab).mpr fun t htT ⟨hat, hbt⟩ => ?_
    set ct := c ⟨t, htT⟩
    have hct_ne1 : ct ≠ c1 := fun h => by
      have htne : t ≠ t1 := fun h' => disjoint_left.mp ht12_disj (mem_erase.mpr ⟨(mem_erase.mp hb).1, h' ▸ hbt⟩) hb
      exact hc ⟨t, htT⟩ ⟨t1, ht1T⟩ (fun h' => htne (congrArg Subtype.val h'))
        ⟨a, mem_inter.mpr ⟨hat, (mem_erase.mp ha).2⟩⟩ h
    have hct_ne2 : ct ≠ c2 := fun h => by
      have htne : t ≠ t2 := fun h' => disjoint_left.mp ht12_disj ha (mem_erase.mpr ⟨(mem_erase.mp ha).1, h' ▸ hat⟩)
      exact hc ⟨t, htT⟩ ⟨t2, ht2T⟩ (fun h' => htne (congrArg Subtype.val h'))
        ⟨b, mem_inter.mpr ⟨hbt, (mem_erase.mp hb).2⟩⟩ h
    have hctF : ct ∈ F := by
      by_contra hnot
      have hin : ct ∈ ({c1, c2} : Finset (Fin 6)) := hF_compl ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩
      rcases mem_insert.mp hin with h' | h'; exact hct_ne1 h'; exact hct_ne2 (mem_singleton.mp h')
    have h2 : 2 ≤ (Tj ct).card := by
      have hsub : ({a, b} : Blk) ⊆ Tj ct := insert_subset
        (mem_inter.mpr ⟨hBu_eq_union ▸ mem_union_left _ ha, mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨⟨t, htT⟩, hat, rfl⟩)⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hBu_eq_union ▸ mem_union_right _ hb, mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨⟨t, htT⟩, hbt, rfl⟩)⟩))
      exact (card_pair hab) ▸ card_le_card hsub
    rcases hCT ct hctF with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h0⟩ <;> omega
  have hcross_or : ∀ a ∈ t1.erase u, ∀ b ∈ t2.erase u,
      ({a, b} : Blk) ∈ E6 T N ∨ ∃ j ∈ F, ({a, b} : Blk) ∈ N j := fun a ha b hb => by
    by_cases hE : ({a, b} : Blk) ∈ E6 T N
    · exact Or.inl hE
    · right
      have hU : ({a, b} : Blk) ∈ U6 N := by
        by_contra hnot; exact hE (mem_sdiff.mpr ⟨hcross_P a ha b hb, hnot⟩)
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU
      have hj1 : j ≠ c1 := fun h => by
        subst h; exact disjoint_left.mp (hN.havoid ⟨t1, ht1T⟩ {a, b} hj) (mem_erase.mp ha).2 (by simp)
      have hj2 : j ≠ c2 := fun h => by
        subst h; exact disjoint_left.mp (hN.havoid ⟨t2, ht2T⟩ {a, b} hj) (mem_erase.mp hb).2 (by simp)
      have hjF : j ∈ F := by
        by_contra hnot
        have hin : j ∈ ({c1, c2} : Finset (Fin 6)) := hF_compl ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩
        rcases mem_insert.mp hin with h' | h'; exact hj1 h'; exact hj2 (mem_singleton.mp h')
      exact ⟨j, hjF, hj⟩
  have hno_same_N : ∀ j : Fin 6, ∀ z1 ∈ Bu, ∀ z2 ∈ Bu, ({z1, z2} : Blk) ∈ N j →
      (z1 ∈ t1.erase u ∧ z2 ∈ t2.erase u) ∨ (z1 ∈ t2.erase u ∧ z2 ∈ t1.erase u) := fun j z1 hz1 z2 hz2 he => by
    have h12 : z1 ≠ z2 := fun h => by
      have h2 := (mem_filter.mp (hN.hpairs j he)).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
    rcases mem_union.mp (hBu_eq_union ▸ hz1) with h1 | h1 <;> rcases mem_union.mp (hBu_eq_union ▸ hz2) with h2 | h2
    · exfalso; exact ((pair_mem_P_iff hT h12).mp (hN.hpairs j he)) t1 ht1T ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exfalso; exact ((pair_mem_P_iff hT h12).mp (hN.hpairs j he)) t2 ht2T ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
  have hBu_part : ∀ j ∈ F, Rj j ∪ Tj j ∪ NjBu j ∪ Fj j = Bu ∧
      Disjoint (Rj j) (Tj j) ∧ Disjoint (Rj j ∪ Tj j) (NjBu j) ∧ Disjoint (Rj j ∪ Tj j ∪ NjBu j) (Fj j) := fun j hjF => by
    have hdis1 : Disjoint (Rj j) (Tj j) := disjoint_left.mpr fun z h1 h2 => by
      obtain ⟨_, w, _, hzw⟩ := mem_filter.mp h1
      obtain ⟨A, hzA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp (mem_inter.mp h2).2)
      exact disjoint_left.mp (hN.havoid A {z, w} (hcA.symm ▸ hzw)) hzA (by simp)
    have hdis2 : Disjoint (Rj j ∪ Tj j) (NjBu j) := disjoint_left.mpr fun z h1 h2 => by
      obtain ⟨_, z', hz'Bu, hzz'⟩ := mem_filter.mp h2
      rcases mem_union.mp h1 with hR | hT'
      · obtain ⟨_, w, hwY, hzw⟩ := mem_filter.mp hR
        have heq : ({z, z'} : Blk) = {z, w} := by
          by_contra hne; exact disjoint_left.mp (hN.hmatch j _ hzz' _ hzw hne) (mem_insert_self _ _) (mem_insert_self _ _)
        have hz'ne : z' ≠ z := fun h => by
          have h2' := (mem_filter.mp (hN.hpairs j hzz')).2; rw [h, pair_eq_singleton, card_singleton] at h2'; omega
        have hin : z' ∈ ({z, w} : Blk) := heq ▸ (by simp)
        rcases mem_insert.mp hin with h' | h'; exact hz'ne h'
        exact (mem_sdiff.mp hz'Bu).2 (mem_insert_of_mem ((mem_singleton.mp h') ▸ hwY))
      · obtain ⟨A, hzA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp (mem_inter.mp hT').2)
        exact disjoint_left.mp (hN.havoid A {z, z'} (hcA.symm ▸ hzz')) hzA (by simp)
    have hdis3 : Disjoint (Rj j ∪ Tj j ∪ NjBu j) (Fj j) := disjoint_left.mpr fun z h1 h2 => by
      have hfree := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with h12 | hN'
      · rcases mem_union.mp h12 with hR | hT'
        · obtain ⟨_, w, _, hzw⟩ := mem_filter.mp hR
          exact (mem_sdiff.mp hfree).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{z, w}, hzw, by simp⟩))
        · exact (mem_sdiff.mp hfree).2 (mem_union_left _ (mem_tVerts_iff.mp (mem_inter.mp hT').2))
      · obtain ⟨_, z', _, hzz'⟩ := mem_filter.mp hN'
        exact (mem_sdiff.mp hfree).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{z, z'}, hzz', by simp⟩))
    refine ⟨?_, hdis1, hdis2, hdis3⟩
    ext z; constructor
    · intro hz
      rcases mem_union.mp hz with h1 | h4
      · rcases mem_union.mp h1 with h2 | h3
        · rcases mem_union.mp h2 with hR | hT'
          · exact (mem_filter.mp hR).1
          · exact (mem_inter.mp hT').1
        · exact (mem_filter.mp h3).1
      · exact (mem_filter.mp h4).1
    · intro hzBu
      by_cases hfree : j ∈ freeCols c N z
      · exact mem_union_right _ (mem_filter.mpr ⟨hzBu, hfree⟩)
      · have hused : j ∈ usedCols c N z := by by_contra h; exact hfree (mem_sdiff.mpr ⟨mem_univ _, h⟩)
        rcases mem_union.mp hused with ht | hn
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hzBu, mem_tVerts_iff.mpr ht⟩)))
        · obtain ⟨e, heNj, hze⟩ := mem_nCols_iff.mp hn
          obtain ⟨v, _, rfl⟩ := pair_other (mem_filter.mp (hN.hpairs j heNj)).2 hze
          by_cases hvY : v ∈ Y
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hzBu, v, hvY, heNj⟩)))
          · have hvu : v ≠ u := fun h => by
              subst h; exact (mem_sdiff.mp hjF).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{z, v}, heNj, by simp⟩))
            have hvBu : v ∈ Bu := mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_insert.mp h with rfl | h'; exact hvu rfl; exact hvY h'⟩
            exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hzBu, v, hvBu, heNj⟩))
  have hsum4_j : ∀ j ∈ F, (Rj j).card + (Tj j).card + (NjBu j).card + (Fj j).card = 4 := fun j hjF => by
    have hp := hBu_part j hjF
    rw [← hBu4, ← hp.1, card_union_of_disjoint hp.2.2.2, card_union_of_disjoint hp.2.2.1, card_union_of_disjoint hp.2.1]
  have hM4_Bu : ∀ j ∈ F, ∀ z ∈ Rj j, ∀ x ∈ Fj j, ({z, x} : Blk) ∉ E6 T N := fun j hjF z hzR x hxF hzxE => by
    obtain ⟨_, w, hwY, hzw⟩ := mem_filter.mp hzR
    have hux : u ≠ x := fun h => (mem_sdiff.mp (mem_filter.mp hxF).1).2 (h ▸ mem_insert_self _ _)
    exact min_M4 hN hmin (by omega) hux (mem_filter.mp hwY).2 hzxE hjF (mem_filter.mp hxF).2 (by rwa [pair_comm])
  have hNjBu_even : ∀ j ∈ F, (NjBu j).card = 0 ∨ (NjBu j).card = 2 := fun j hjF => by
    have hsum4 := hsum4_j j hjF
    have hNj_le3 : (NjBu j).card ≤ 3 := by rcases hCT j hjF with ⟨h4, _⟩ | ⟨h2, h1⟩ | ⟨h1, _⟩ <;> omega
    by_cases h0 : (NjBu j).card = 0
    · exact Or.inl h0
    · right
      obtain ⟨z1, hz1⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨hz1Bu, z2, hz2Bu, hz12⟩ := mem_filter.mp hz1
      have hne12 : z1 ≠ z2 := fun h => by
        have h2 := (mem_filter.mp (hN.hpairs j hz12)).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have hz2 : z2 ∈ NjBu j := mem_filter.mpr ⟨hz2Bu, z1, hz1Bu, by rwa [pair_comm]⟩
      have hge2 : 2 ≤ (NjBu j).card := (card_pair hne12) ▸ card_le_card (insert_subset hz1 (singleton_subset_iff.mpr hz2))
      by_contra hne2
      have h3 : (NjBu j).card = 3 := by omega
      have hpos3 : 0 < (NjBu j \ {z1, z2}).card := by
        rw [card_sdiff_of_subset (insert_subset hz1 (singleton_subset_iff.mpr hz2)), card_pair hne12]; omega
      obtain ⟨z3, hz3⟩ := card_pos.mp hpos3
      obtain ⟨hz3N, hz3not⟩ := mem_sdiff.mp hz3
      obtain ⟨hz3Bu, z4, hz4Bu, hz34⟩ := mem_filter.mp hz3N
      have hne34 : z3 ≠ z4 := fun h => by
        have h2 := (mem_filter.mp (hN.hpairs j hz34)).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have hz4N : z4 ∈ NjBu j := mem_filter.mpr ⟨hz4Bu, z3, hz3Bu, by rwa [pair_comm]⟩
      have hz4not : z4 ∉ ({z1, z2} : Blk) := fun h => by
        have heq : ({z3, z4} : Blk) = {z1, z2} := by
          by_contra hne
          exact disjoint_left.mp (hN.hmatch j _ hz34 _ hz12 hne) (mem_insert_of_mem (mem_singleton_self _)) h
        exact hz3not (heq ▸ mem_insert_self _ _)
      have hge4 : 4 ≤ (NjBu j).card := by
        have hdis : Disjoint ({z1, z2} : Blk) ({z3, z4} : Blk) := disjoint_left.mpr fun v h1 h2 => by
          rcases mem_insert.mp h2 with rfl | h2'
          · exact hz3not h1
          · exact hz4not ((mem_singleton.mp h2') ▸ h1)
        have hsub : ({z1, z2} : Blk) ∪ {z3, z4} ⊆ NjBu j := union_subset
          (insert_subset hz1 (singleton_subset_iff.mpr hz2)) (insert_subset hz3N (singleton_subset_iff.mpr hz4N))
        have hc' := card_le_card hsub
        rw [card_union_of_disjoint hdis, card_pair hne12, card_pair hne34] at hc'; exact hc'
      omega
  obtain ⟨a1, b1, hab1, h1eq⟩ := card_eq_two.mp ht1e_card
  obtain ⟨a2, b2, hab2, h2eq⟩ := card_eq_two.mp ht2e_card
  have ha1 : a1 ∈ t1.erase u := h1eq ▸ mem_insert_self _ _
  have hb1 : b1 ∈ t1.erase u := h1eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have ha2 : a2 ∈ t2.erase u := h2eq ▸ mem_insert_self _ _
  have hb2 : b2 ∈ t2.erase u := h2eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hBu_list : Bu = {a1, b1, a2, b2} := by
    rw [hBu_eq_union, h1eq, h2eq]; ext v; simp only [mem_union, mem_insert, mem_singleton]
    exact ⟨by rintro ((rfl | rfl) | (rfl | rfl)) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have ha12 : a1 ≠ a2 := fun h => disjoint_left.mp ht12_disj ha1 (h ▸ ha2)
  have ha1b2 : a1 ≠ b2 := fun h => disjoint_left.mp ht12_disj ha1 (h ▸ hb2)
  have hb1a2 : b1 ≠ a2 := fun h => disjoint_left.mp ht12_disj hb1 (h ▸ ha2)
  have hb12 : b1 ≠ b2 := fun h => disjoint_left.mp ht12_disj hb1 (h ▸ hb2)
  let e1 : Blk := {a1, a2}; let e2 : Blk := {b1, b2}; let e3 : Blk := {a1, b2}; let e4 : Blk := {b1, a2}
  have hcomp_notE : ∀ p ∈ t1.erase u, ∀ q ∈ t2.erase u, ∀ p' ∈ t1.erase u, ∀ q' ∈ t2.erase u,
      p ≠ p' → q ≠ q' → (∃ j ∈ F, ({p, q} : Blk) ∈ N j) → ({p', q'} : Blk) ∉ E6 T N := by
    rintro p hp q hq p' hp' q' hq' hpp' hqq' ⟨j, hjF, hpq⟩
    have hpBu : p ∈ Bu := hBu_eq_union ▸ mem_union_left _ hp
    have hqBu : q ∈ Bu := hBu_eq_union ▸ mem_union_right _ hq
    have hp'Bu : p' ∈ Bu := hBu_eq_union ▸ mem_union_left _ hp'
    have hq'Bu : q' ∈ Bu := hBu_eq_union ▸ mem_union_right _ hq'
    have hpN : p ∈ NjBu j := mem_filter.mpr ⟨hpBu, q, hqBu, hpq⟩
    have hqN : q ∈ NjBu j := mem_filter.mpr ⟨hqBu, p, hpBu, by rwa [pair_comm]⟩
    have hpq_ne : p ≠ q := fun h => disjoint_left.mp ht12_disj hp (h ▸ hq)
    have hN2 : (NjBu j).card = 2 := by
      have hge2 : 2 ≤ (NjBu j).card := (card_pair hpq_ne) ▸ card_le_card (insert_subset hpN (singleton_subset_iff.mpr hqN))
      rcases hNjBu_even j hjF with h0 | h2; omega; exact h2
    have hpart := hBu_part j hjF
    have hsum4 := hsum4_j j hjF
    have hR1 : (Rj j).card = 1 ∧ (Tj j).card = 0 ∧ (Fj j).card = 1 := by
      rcases hCT j hjF with ⟨h4, h0⟩ | ⟨h2, h1⟩ | ⟨h1, h0⟩ <;> omega
    obtain ⟨zr, hzr⟩ := card_eq_one.mp hR1.1
    obtain ⟨zf, hzf⟩ := card_eq_one.mp hR1.2.2
    have hzr_in : zr ∈ Rj j := hzr ▸ mem_singleton_self _
    have hzf_in : zf ∈ Fj j := hzf ▸ mem_singleton_self _
    have hN_eq : NjBu j = {p, q} := (eq_of_subset_of_card_le (insert_subset hpN (singleton_subset_iff.mpr hqN)) (by rw [hN2, card_pair hpq_ne])).symm
    have hT_eq : Tj j = ∅ := card_eq_zero.mp hR1.2.1
    have hBu_eq' : ({zr, zf} : Blk) ∪ {p, q} = Bu := by
      have h := hpart.1; rw [hzr, hzf, hN_eq, hT_eq, union_empty] at h
      rw [← h]; ext v; simp only [mem_union, mem_insert, mem_singleton]
      exact ⟨by rintro ((rfl | rfl) | (rfl | rfl)) <;> simp, by rintro (((rfl | (rfl | rfl)) | rfl)) <;> simp⟩
    have hp'_in : p' ∈ ({zr, zf} : Blk) := by
      have h1 : p' ∈ ({zr, zf} : Blk) ∪ {p, q} := hBu_eq' ▸ hp'Bu
      rcases mem_union.mp h1 with h' | h'; exact h'
      exfalso; rcases mem_insert.mp h' with rfl | h''; exact hpp' rfl
      exact disjoint_left.mp ht12_disj hp' ((mem_singleton.mp h'') ▸ hq)
    have hq'_in : q' ∈ ({zr, zf} : Blk) := by
      have h1 : q' ∈ ({zr, zf} : Blk) ∪ {p, q} := hBu_eq' ▸ hq'Bu
      rcases mem_union.mp h1 with h' | h'; exact h'
      exfalso; rcases mem_insert.mp h' with rfl | h''; exact disjoint_left.mp ht12_disj hp hq'
      exact hqq' (mem_singleton.mp h'').symm
    have hp'q' : p' ≠ q' := fun h => disjoint_left.mp ht12_disj hp' (h ▸ hq')
    rcases mem_insert.mp hp'_in with rfl | hp'f
    · rcases mem_insert.mp hq'_in with hq'r | hq'f
      · exact absurd hq'r.symm hp'q'
      · rw [mem_singleton.mp hq'f]; exact hM4_Bu j hjF p' hzr_in zf hzf_in
    · rw [mem_singleton.mp hp'f]
      rcases mem_insert.mp hq'_in with rfl | hq'f
      · rw [pair_comm]; exact hM4_Bu j hjF q' hzr_in zf hzf_in
      · exact absurd ((mem_singleton.mp hp'f).trans (mem_singleton.mp hq'f).symm) hp'q'
  have he12_iff : e1 ∈ E6 T N ↔ e2 ∈ E6 T N := by
    constructor <;> intro hE
    · by_contra hnot
      rcases hcross_or b1 hb1 b2 hb2 with h | hN2
      · exact hnot h
      · exact hcomp_notE b1 hb1 b2 hb2 a1 ha1 a2 ha2 hab1.symm hab2.symm hN2 hE
    · by_contra hnot
      rcases hcross_or a1 ha1 a2 ha2 with h | hN1
      · exact hnot h
      · exact hcomp_notE a1 ha1 a2 ha2 b1 hb1 b2 hb2 hab1 hab2 hN1 hE
  have he34_iff : e3 ∈ E6 T N ↔ e4 ∈ E6 T N := by
    constructor <;> intro hE
    · by_contra hnot
      rcases hcross_or b1 hb1 a2 ha2 with h | hN4
      · exact hnot h
      · exact hcomp_notE b1 hb1 a2 ha2 a1 ha1 b2 hb2 hab1.symm hab2 hN4 hE
    · by_contra hnot
      rcases hcross_or a1 ha1 b2 hb2 with h | hN3
      · exact hnot h
      · exact hcomp_notE a1 ha1 b2 hb2 b1 hb1 a2 ha2 hab1 hab2.symm hN3 hE
  let r (z : Pt) : ℕ := (F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card
  let tF (z : Pt) : ℕ := (F.filter fun j => z ∈ tVerts c j).card
  let nBu_deg (z : Pt) : ℕ := (F.filter fun j => z ∈ NjBu j).card
  have hrz_bound : ∀ z ∈ Bu, 1 ≤ r z → r z + 2 * tF z + nBu_deg z ≤ 3 := fun z hzBu hr1 => by
    obtain ⟨j0, hj0⟩ := card_pos.mp hr1
    obtain ⟨hj0F, w0, hw0Y, hzw0⟩ := mem_filter.mp hj0
    have hz6 : 6 ≤ dE T N z := min_M3_over7 hN hmin (by omega) (mem_filter.mp hw0Y).2 hj0F (by rwa [pair_comm])
    have hdT_ge : 1 + tF z ≤ d T z := by
      rw [← card_tCols hc z]
      have hz_c12 : c1 ∈ tCols c z ∨ c2 ∈ tCols c z := by
        rcases mem_union.mp (hBu_eq_union ▸ hzBu) with h1 | h2
        · exact Or.inl (mem_tCols_iff.mpr ⟨⟨t1, ht1T⟩, (mem_erase.mp h1).2, rfl⟩)
        · exact Or.inr (mem_tCols_iff.mpr ⟨⟨t2, ht2T⟩, (mem_erase.mp h2).2, rfl⟩)
      have hsub : F.filter (fun j => z ∈ tVerts c j) ⊆ tCols c z := fun j hj =>
        mem_tVerts_iff.mp (mem_filter.mp hj).2
      rcases hz_c12 with hc1z | hc2z
      · have hnot : c1 ∉ F.filter fun j => z ∈ tVerts c j := fun h =>
          (mem_sdiff.mp (hF_compl ▸ mem_insert_self c1 {c2})).2 (mem_filter.mp h).1
        have := card_le_card (insert_subset hc1z hsub)
        rw [card_insert_of_notMem hnot] at this; change tF z + 1 ≤ _ at this; omega
      · have hnot : c2 ∉ F.filter fun j => z ∈ tVerts c j := fun h =>
          (mem_sdiff.mp (hF_compl ▸ mem_insert_of_mem (mem_singleton_self c2))).2 (mem_filter.mp h).1
        have := card_le_card (insert_subset hc2z hsub)
        rw [card_insert_of_notMem hnot] at this; change tF z + 1 ≤ _ at this; omega
    have hdegN_ge : r z + nBu_deg z ≤ degN N z := by
      rw [← card_nCols hN z]
      have hdis : Disjoint (F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j) (F.filter fun j => z ∈ NjBu j) :=
        disjoint_left.mpr fun j h1 h2 => by
          have hjF := (mem_filter.mp h1).1
          exact disjoint_left.mp (hBu_part j hjF).2.2.1 (mem_union_left _ (mem_filter.mpr ⟨hzBu, (mem_filter.mp h1).2⟩))
            (mem_filter.mp h2).2
      have hsub : (F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j) ∪ (F.filter fun j => z ∈ NjBu j) ⊆ nCols N z :=
        union_subset
          (fun j hj => by obtain ⟨_, w, _, hzw⟩ := mem_filter.mp hj; exact mem_nCols_iff.mpr ⟨{z, w}, hzw, by simp⟩)
          (fun j hj => by obtain ⟨_, z', _, hzz'⟩ := mem_filter.mp (mem_filter.mp hj).2; exact mem_nCols_iff.mpr ⟨{z, z'}, hzz', by simp⟩)
      have hc' := card_le_card hsub
      rw [card_union_of_disjoint hdis] at hc'; exact hc'
    have := dE_eq hT hN z; omega
  -- Shared M = 2 contradiction helper parameterized by ordering (x1, y1) of t1\u and (x2, y2) of t2\u
  have hM2_contra : ∀ x1 y1 x2 y2 : Pt,
      t1.erase u = {x1, y1} → t2.erase u = {x2, y2} →
      x1 ≠ y1 → x2 ≠ y2 →
      ({x1, x2} : Blk) ∈ E6 T N → ({y1, y2} : Blk) ∈ E6 T N →
      ({x1, y2} : Blk) ∉ E6 T N → ({y1, x2} : Blk) ∉ E6 T N → False := by
    intro x1 y1 x2 y2 hx1y1 hx2y2 hxy1 hxy2 hE11 hE22 hNE12 hNE21
    have hx1 : x1 ∈ t1.erase u := hx1y1 ▸ mem_insert_self _ _
    have hy1 : y1 ∈ t1.erase u := hx1y1 ▸ mem_insert_of_mem (mem_singleton_self _)
    have hx2 : x2 ∈ t2.erase u := hx2y2 ▸ mem_insert_self _ _
    have hy2 : y2 ∈ t2.erase u := hx2y2 ▸ mem_insert_of_mem (mem_singleton_self _)
    have hx12 : x1 ≠ x2 := fun h => disjoint_left.mp ht12_disj hx1 (h ▸ hx2)
    have hx1y2 : x1 ≠ y2 := fun h => disjoint_left.mp ht12_disj hx1 (h ▸ hy2)
    have hy1x2 : y1 ≠ x2 := fun h => disjoint_left.mp ht12_disj hy1 (h ▸ hx2)
    have hy12 : y1 ≠ y2 := fun h => disjoint_left.mp ht12_disj hy1 (h ▸ hy2)
    have hBu_xy : Bu = {x1, y1, x2, y2} := by
      rw [hBu_eq_union, hx1y1, hx2y2]; ext v; simp only [mem_union, mem_insert, mem_singleton]
      exact ⟨by rintro ((rfl | rfl) | (rfl | rfl)) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    obtain ⟨ja, hjaF, hja⟩ : ∃ j ∈ F, ({x1, y2} : Blk) ∈ N j := by
      rcases hcross_or x1 hx1 y2 hy2 with h | h; exact absurd h hNE12; exact h
    obtain ⟨jb, hjbF, hjb⟩ : ∃ j ∈ F, ({y1, x2} : Blk) ∈ N j := by
      rcases hcross_or y1 hy1 x2 hx2 with h | h; exact absurd h hNE21; exact h
    have hjab : ja ≠ jb := fun h => by
      subst h
      have h1 : x1 ∈ NjBu ja := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hx1, y2, hBu_eq_union ▸ mem_union_right _ hy2, hja⟩
      have h2 : y2 ∈ NjBu ja := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_right _ hy2, x1, hBu_eq_union ▸ mem_union_left _ hx1, by rwa [pair_comm]⟩
      have h3 : y1 ∈ NjBu ja := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hy1, x2, hBu_eq_union ▸ mem_union_right _ hx2, hjb⟩
      have hge3 : 3 ≤ (NjBu ja).card := by
        have hsub : ({x1, y2, y1} : Blk) ⊆ NjBu ja := insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3))
        have hc3 : ({x1, y2, y1} : Blk).card = 3 := by
          rw [card_insert_of_notMem (by simp [hx1y2, hxy1]), card_pair hy12.symm]
        exact hc3 ▸ card_le_card hsub
      rcases hNjBu_even ja hjaF with h0 | h2' <;> omega
    have hNj_only : ∀ j ∈ F, (NjBu j).card = 2 ↔ j = ja ∨ j = jb := fun j hjF => by
      constructor
      · intro h2
        obtain ⟨z1, hz1⟩ := card_pos.mp (by omega : 0 < (NjBu j).card)
        obtain ⟨hz1Bu, z2, hz2Bu, hz12⟩ := mem_filter.mp hz1
        have hcross : ({z1, z2} : Blk) = {x1, y2} ∨ ({z1, z2} : Blk) = {y1, x2} := by
          rcases hno_same_N j z1 hz1Bu z2 hz2Bu hz12 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · rw [hx1y1] at h1; rw [hx2y2] at h2'
            rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2' with rfl | h2''
            · exact absurd hE11 (fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨j, mem_univ _, hz12⟩))
            · rw [mem_singleton.mp h2'']; exact Or.inl rfl
            · rw [mem_singleton.mp h1']; exact Or.inr rfl
            · rw [mem_singleton.mp h1', mem_singleton.mp h2''] at hz12
              exact absurd hE22 (fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨j, mem_univ _, hz12⟩))
          · rw [hx1y1] at h2'; rw [hx2y2] at h1
            rcases mem_insert.mp h2' with rfl | h2'' <;> rcases mem_insert.mp h1 with rfl | h1'
            · exact absurd hE11 (fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨j, mem_univ _, by rwa [pair_comm]⟩))
            · rw [mem_singleton.mp h1', pair_comm]; exact Or.inl rfl
            · rw [mem_singleton.mp h2'', pair_comm]; exact Or.inr rfl
            · rw [mem_singleton.mp h2'', mem_singleton.mp h1'] at hz12
              exact absurd hE22 (fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨j, mem_univ _, by rwa [pair_comm]⟩))
        rcases hcross with heq | heq
        · left; by_contra hne; exact disjoint_left.mp (hN.hunique j ja hne) (heq ▸ hz12) hja
        · right; by_contra hne; exact disjoint_left.mp (hN.hunique j jb hne) (heq ▸ hz12) hjb
      · rintro (hj_eq | hj_eq)
        · rw [hj_eq]
          have hx1N : x1 ∈ NjBu ja := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hx1, y2, hBu_eq_union ▸ mem_union_right _ hy2, hja⟩
          rcases hNjBu_even ja hjaF with h0 | h2; exact absurd (card_pos.mpr ⟨x1, hx1N⟩) (by omega); exact h2
        · rw [hj_eq]
          have hy1N : y1 ∈ NjBu jb := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hy1, x2, hBu_eq_union ▸ mem_union_right _ hx2, hjb⟩
          rcases hNjBu_even jb hjbF with h0 | h2; exact absurd (card_pos.mpr ⟨y1, hy1N⟩) (by omega); exact h2
    have hnBu1 : ∀ z ∈ Bu, 1 ≤ nBu_deg z := fun z hzBu => by
      rw [hBu_xy] at hzBu
      rcases mem_insert.mp hzBu with rfl | h1
      · exact card_pos.mpr ⟨ja, mem_filter.mpr ⟨hjaF, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hx1, y2, hBu_eq_union ▸ mem_union_right _ hy2, hja⟩⟩⟩
      · rcases mem_insert.mp h1 with rfl | h2
        · exact card_pos.mpr ⟨jb, mem_filter.mpr ⟨hjbF, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hy1, x2, hBu_eq_union ▸ mem_union_right _ hx2, hjb⟩⟩⟩
        · rcases mem_insert.mp h2 with rfl | h3
          · exact card_pos.mpr ⟨jb, mem_filter.mpr ⟨hjbF, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_right _ hx2, y1, hBu_eq_union ▸ mem_union_left _ hy1, by rwa [pair_comm]⟩⟩⟩
          · rw [mem_singleton.mp h3]
            exact card_pos.mpr ⟨ja, mem_filter.mpr ⟨hjaF, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_right _ hy2, x1, hBu_eq_union ▸ mem_union_left _ hx1, by rwa [pair_comm]⟩⟩⟩
    have hother_AB : ∀ j ∈ F \ {ja, jb}, ((Rj j).card = 4 ∧ (Tj j).card = 0) ∨ ((Rj j).card = 2 ∧ (Tj j).card = 1) := fun j hj => by
      obtain ⟨hjF, hjnot⟩ := mem_sdiff.mp hj
      have hN0 : (NjBu j).card = 0 := by
        rcases hNjBu_even j hjF with h0 | h2; exact h0
        exfalso; rcases (hNj_only j hjF).mp h2 with rfl | rfl <;> simp at hjnot
      have hpart := hBu_part j hjF
      have hsum4 := hsum4_j j hjF
      rcases hCT j hjF with ⟨h4, h0⟩ | ⟨h2, h1⟩ | ⟨h1, h0⟩
      · exact Or.inl ⟨h4, h0⟩
      · exact Or.inr ⟨h2, h1⟩
      · exfalso
        obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (Rj j).card)
        have hzBu := (mem_filter.mp hz).1
        have hmate : ∃ x ∈ Bu, x ≠ z ∧ ({z, x} : Blk) ∈ E6 T N := by
          rw [hBu_xy] at hzBu
          rcases mem_insert.mp hzBu with rfl | h'
          · exact ⟨x2, hBu_eq_union ▸ mem_union_right _ hx2, hx12.symm, hE11⟩
          · rcases mem_insert.mp h' with rfl | h''
            · exact ⟨y2, hBu_eq_union ▸ mem_union_right _ hy2, hy12.symm, hE22⟩
            · rcases mem_insert.mp h'' with rfl | h'''
              · exact ⟨x1, hBu_eq_union ▸ mem_union_left _ hx1, hx12, by rwa [pair_comm]⟩
              · rw [mem_singleton.mp h''']; exact ⟨y1, hBu_eq_union ▸ mem_union_left _ hy1, hy12, by rwa [pair_comm]⟩
        obtain ⟨x, hxBu, hxz, hzxE⟩ := hmate
        have hxF : x ∈ Fj j := by
          have hx_in : x ∈ Rj j ∪ Tj j ∪ NjBu j ∪ Fj j := hpart.1.symm ▸ hxBu
          rcases mem_union.mp hx_in with h123 | hF'; swap; exact hF'
          exfalso; rcases mem_union.mp h123 with h12 | hN'
          · rcases mem_union.mp h12 with hR' | hT'
            · have := card_le_card (insert_subset hz (singleton_subset_iff.mpr hR')); rw [card_pair hxz.symm] at this; omega
            · have := card_pos.mpr ⟨x, hT'⟩; omega
          · have := card_pos.mpr ⟨x, hN'⟩; omega
        exact hM4_Bu j hjF z hz x hxF hzxE
    have hjab_R1 : ∀ j ∈ ({ja, jb} : Finset (Fin 6)), (Rj j).card = 1 ∧ (Tj j).card = 0 := fun j hj => by
      have hjF : j ∈ F := by rcases mem_insert.mp hj with rfl | h; exact hjaF; rw [mem_singleton.mp h]; exact hjbF
      have hN2 : (NjBu j).card = 2 := (hNj_only j hjF).mpr (by rcases mem_insert.mp hj with rfl | h; exact Or.inl rfl; exact Or.inr (mem_singleton.mp h))
      have hsum4 := hsum4_j j hjF
      rcases hCT j hjF with ⟨h4, h0⟩ | ⟨h2, h1⟩ | ⟨h1, h0⟩ <;> omega
    have hsubab : ({ja, jb} : Finset (Fin 6)) ⊆ F := insert_subset hjaF (singleton_subset_iff.mpr hjbF)
    have hsum_10 : ∑ z ∈ Bu, (r z + 2 * tF z) = 10 := by
      have hsum_r : ∑ z ∈ Bu, r z = ∑ j ∈ F, (Rj j).card := by
        simp only [r, Rj, card_eq_sum_ones, sum_filter]; exact sum_comm
      have hsum_t : ∑ z ∈ Bu, tF z = ∑ j ∈ F, (Tj j).card := by
        simp only [tF, Tj, card_eq_sum_ones, sum_filter]
        rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
        rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl); ext z; simp [mem_inter, mem_filter]
      rw [sum_add_distrib, ← mul_sum, hsum_r, hsum_t, mul_sum, ← sum_add_distrib]
      have hsplit := (sum_sdiff hsubab (f := fun j => (Rj j).card + 2 * (Tj j).card)).symm
      rw [hsplit]
      have h1 : ∑ j ∈ F \ {ja, jb}, ((Rj j).card + 2 * (Tj j).card) = 8 := by
        calc ∑ j ∈ F \ {ja, jb}, ((Rj j).card + 2 * (Tj j).card)
            = ∑ _j ∈ F \ {ja, jb}, 4 := sum_congr rfl fun j hj => by
                rcases hother_AB j hj with ⟨h4, h0⟩ | ⟨h2, h1⟩ <;> omega
          _ = 4 * (F \ {ja, jb}).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ = 8 := by rw [card_sdiff_of_subset hsubab, hF4, card_pair hjab]
      have h2 : ∑ j ∈ ({ja, jb} : Finset (Fin 6)), ((Rj j).card + 2 * (Tj j).card) = 2 := by
        rw [sum_pair hjab]
        have := hjab_R1 ja (by simp); have := hjab_R1 jb (by simp); omega
      omega
    have hle2 : ∀ z ∈ Bu, 1 ≤ r z → r z + 2 * tF z ≤ 2 := fun z hz hr1 => by
      have := hrz_bound z hz hr1; have := hnBu1 z hz; omega
    have hex_z0 : ∃ z0 ∈ Bu, r z0 = 0 := by
      by_contra hall; push Not at hall
      have hle8 : ∑ z ∈ Bu, (r z + 2 * tF z) ≤ 8 := by
        calc ∑ z ∈ Bu, (r z + 2 * tF z)
            ≤ ∑ _z ∈ Bu, 2 := sum_le_sum fun z hz => hle2 z hz (Nat.pos_of_ne_zero (hall z hz))
          _ = 2 * Bu.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ = 8 := by rw [hBu4]
      omega
    obtain ⟨z0, hz0Bu, hrz0⟩ := hex_z0
    have hother_B : ∀ j ∈ F \ {ja, jb}, (Rj j).card = 2 ∧ (Tj j).card = 1 := fun j hj => by
      rcases hother_AB j hj with ⟨h4, _⟩ | hB
      · exfalso
        have hRj_eq : Rj j = Bu := eq_of_subset_of_card_le (filter_subset _ _) (by rw [h4, hBu4])
        have hz0R : z0 ∈ Rj j := hRj_eq.symm ▸ hz0Bu
        have hpos : 1 ≤ r z0 := card_pos.mpr ⟨j, mem_filter.mpr ⟨(mem_sdiff.mp hj).1, (mem_filter.mp hz0R).2⟩⟩
        omega
      · exact hB
    have hsum_r6 : ∑ z ∈ Bu, r z = 6 := by
      have hsum_r : ∑ z ∈ Bu, r z = ∑ j ∈ F, (Rj j).card := by
        simp only [r, Rj, card_eq_sum_ones, sum_filter]; exact sum_comm
      rw [hsum_r, ← sum_sdiff hsubab]
      have h1 : ∑ j ∈ F \ {ja, jb}, (Rj j).card = 4 := by
        calc ∑ j ∈ F \ {ja, jb}, (Rj j).card = ∑ _j ∈ F \ {ja, jb}, 2 := sum_congr rfl fun j hj => (hother_B j hj).1
          _ = 2 * (F \ {ja, jb}).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ = 4 := by rw [card_sdiff_of_subset hsubab, hF4, card_pair hjab]
      have h2 : ∑ j ∈ ({ja, jb} : Finset (Fin 6)), (Rj j).card = 2 := by
        rw [sum_pair hjab]; have := hjab_R1 ja (by simp); have := hjab_R1 jb (by simp); omega
      omega
    have hrz_le2 : ∀ z ∈ Bu, r z ≤ 2 := fun z hz => by
      by_cases h0 : r z = 0; omega; have := hle2 z hz (Nat.pos_of_ne_zero h0); omega
    have hother_r2 : ∀ z ∈ Bu.erase z0, r z = 2 ∧ tF z = 0 := fun z hz => by
      have hsum_e : ∑ v ∈ Bu.erase z0, r v = 6 := by have := add_sum_erase Bu r hz0Bu; omega
      have hcard_e : (Bu.erase z0).card = 3 := by rw [card_erase_of_mem hz0Bu, hBu4]
      have hrz2 : r z = 2 := by
        by_contra hne
        have hlt : r z ≤ 1 := by have := hrz_le2 z (mem_of_mem_erase hz); omega
        have hle5 : ∑ v ∈ Bu.erase z0, r v ≤ 5 := by
          have := add_sum_erase (Bu.erase z0) r hz
          have hrem : ∑ v ∈ (Bu.erase z0).erase z, r v ≤ 2 * ((Bu.erase z0).erase z).card := by
            calc _ ≤ ∑ _v ∈ (Bu.erase z0).erase z, 2 := sum_le_sum fun v hv => hrz_le2 v (mem_of_mem_erase (mem_of_mem_erase hv))
              _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          rw [card_erase_of_mem hz, hcard_e] at hrem; omega
        omega
      have := hle2 z (mem_of_mem_erase hz) (by omega); exact ⟨hrz2, by omega⟩
    have hTj_z0 : ∀ j ∈ F \ {ja, jb}, Tj j = {z0} := fun j hj => by
      obtain ⟨z, hz⟩ := card_eq_one.mp (hother_B j hj).2
      have hz_in : z ∈ Tj j := hz ▸ mem_singleton_self _
      have hz_eq : z = z0 := by
        by_contra hne
        have hpos : 1 ≤ tF z := card_pos.mpr ⟨j, mem_filter.mpr ⟨(mem_sdiff.mp hj).1, (mem_inter.mp hz_in).2⟩⟩
        have := (hother_r2 z (mem_erase.mpr ⟨hne, (mem_inter.mp hz_in).1⟩)).2; omega
      exact hz_eq ▸ hz
    have hcontra_from : ∀ z1 z2 z3 : Pt, ∀ jD : Fin 6,
        z1 ∈ Bu.erase z0 → z2 ∈ Bu.erase z0 → z3 ∈ Bu.erase z0 →
        z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
        ({z1, z2} : Blk) ∈ E6 T N →
        jD ∈ ({ja, jb} : Finset (Fin 6)) →
        ({z2, z3} : Blk) ∈ N jD → False := by
      intro z1 z2 z3 jD hz1 hz2 hz3 h12 h13 h23 hE12 hjD hN23
      have hjDF : jD ∈ F := by rcases mem_insert.mp hjD with rfl | h; exact hjaF; rw [mem_singleton.mp h]; exact hjbF
      have hz1_jD : z1 ∈ Rj jD := by
        have hpart := hBu_part jD hjDF
        have hz2N : z2 ∈ NjBu jD := mem_filter.mpr ⟨mem_of_mem_erase hz2, z3, mem_of_mem_erase hz3, hN23⟩
        have hz3N : z3 ∈ NjBu jD := mem_filter.mpr ⟨mem_of_mem_erase hz3, z2, mem_of_mem_erase hz2, by rwa [pair_comm]⟩
        obtain ⟨zr, hzr⟩ := card_eq_one.mp (hjab_R1 jD hjD).1
        have hzr_in : zr ∈ Rj jD := hzr ▸ mem_singleton_self _
        have hzrBu : zr ∈ Bu := (mem_filter.mp hzr_in).1
        have hne0 : zr ≠ z0 := fun h => by
          have hz0R : z0 ∈ Rj jD := h ▸ hzr_in
          have : 1 ≤ r z0 := card_pos.mpr ⟨jD, mem_filter.mpr ⟨hjDF, (mem_filter.mp hz0R).2⟩⟩; omega
        have hne2 : zr ≠ z2 := fun h => disjoint_left.mp hpart.2.2.1 (mem_union_left _ hzr_in) (h ▸ hz2N)
        have hne3 : zr ≠ z3 := fun h => disjoint_left.mp hpart.2.2.1 (mem_union_left _ hzr_in) (h ▸ hz3N)
        have hBu4' : ({z0, z1, z2, z3} : Blk) = Bu := eq_of_subset_of_card_le
          (insert_subset hz0Bu (insert_subset (mem_of_mem_erase hz1) (insert_subset (mem_of_mem_erase hz2) (singleton_subset_iff.mpr (mem_of_mem_erase hz3)))))
          (by rw [hBu4, card_insert_of_notMem (by simp [(mem_erase.mp hz1).1.symm, (mem_erase.mp hz2).1.symm, (mem_erase.mp hz3).1.symm]),
                  card_insert_of_notMem (by simp [h12, h13]), card_pair h23])
        have hin : zr ∈ ({z0, z1, z2, z3} : Blk) := hBu4'.symm ▸ hzrBu
        rcases mem_insert.mp hin with rfl | h1'
        · exact absurd rfl hne0
        · rcases mem_insert.mp h1' with rfl | h2'
          · exact hzr_in
          · rcases mem_insert.mp h2' with rfl | h3'
            · exact absurd rfl hne2
            · exact absurd (mem_singleton.mp h3') hne3
      have hz1_B : ∀ j ∈ F \ {ja, jb}, z1 ∈ Rj j := fun j hj => by
        obtain ⟨hjF, hjnot⟩ := mem_sdiff.mp hj
        have hpart := hBu_part j hjF
        have hN0 : (NjBu j).card = 0 := by
          rcases hNjBu_even j hjF with h0 | h2; exact h0
          exfalso; rcases (hNj_only j hjF).mp h2 with rfl | rfl <;> simp at hjnot
        have hsum4 := hsum4_j j hjF
        have hB := hother_B j hj
        have hF1 : (Fj j).card = 1 := by omega
        obtain ⟨xf, hxf⟩ := card_eq_one.mp hF1
        have hxf_in : xf ∈ Fj j := hxf ▸ mem_singleton_self _
        have hinR : ∀ z ∈ Bu, z ≠ z0 → z ≠ xf → z ∈ Rj j := fun z hzBu hz0 hzxf => by
          have hz_in : z ∈ Rj j ∪ Tj j ∪ NjBu j ∪ Fj j := hpart.1.symm ▸ hzBu
          rcases mem_union.mp hz_in with h123 | hF'
          · rcases mem_union.mp h123 with h12' | hN'
            · rcases mem_union.mp h12' with hR' | hT'
              · exact hR'
              · rw [hTj_z0 j hj] at hT'; exact absurd (mem_singleton.mp hT') hz0
            · exact absurd (card_pos.mpr ⟨z, hN'⟩) (by omega)
          · rw [hxf] at hF'; exact absurd (mem_singleton.mp hF') hzxf
        have hne_z1 : z1 ≠ xf := fun h => by
          have hz2R : z2 ∈ Rj j := hinR z2 (mem_of_mem_erase hz2) (mem_erase.mp hz2).1 (h ▸ h12.symm)
          exact hM4_Bu j hjF z2 hz2R z1 (h ▸ hxf_in) (by rwa [pair_comm])
        exact hinR z1 (mem_of_mem_erase hz1) (mem_erase.mp hz1).1 hne_z1
      have hsub : insert jD (F \ {ja, jb}) ⊆ F.filter fun j => ∃ w ∈ Y, ({z1, w} : Blk) ∈ N j := by
        intro j hj; rcases mem_insert.mp hj with rfl | hj'
        · exact mem_filter.mpr ⟨hjDF, (mem_filter.mp hz1_jD).2⟩
        · exact mem_filter.mpr ⟨(mem_sdiff.mp hj').1, (mem_filter.mp (hz1_B j hj')).2⟩
      have hnot_in : jD ∉ F \ {ja, jb} := fun h => (mem_sdiff.mp h).2 hjD
      have hge3 : 3 ≤ r z1 := by
        have hc' := card_le_card hsub
        rw [card_insert_of_notMem hnot_in, card_sdiff_of_subset hsubab, hF4, card_pair hjab] at hc'; exact hc'
      have := (hother_r2 z1 hz1).1; omega
    have hz0_in : z0 ∈ ({x1, y1, x2, y2} : Blk) := hBu_xy ▸ hz0Bu
    rcases mem_insert.mp hz0_in with rfl | h1
    · exact hcontra_from y2 y1 x2 jb (mem_erase.mpr ⟨hx1y2.symm, hBu_eq_union ▸ mem_union_right _ hy2⟩)
        (mem_erase.mpr ⟨hxy1.symm, hBu_eq_union ▸ mem_union_left _ hy1⟩)
        (mem_erase.mpr ⟨hx12.symm, hBu_eq_union ▸ mem_union_right _ hx2⟩)
        hy12.symm hxy2.symm hy1x2 (by rw [pair_comm]; exact hE22) (by simp) hjb
    · rcases mem_insert.mp h1 with rfl | h2
      · exact hcontra_from x2 x1 y2 ja (mem_erase.mpr ⟨hy1x2.symm, hBu_eq_union ▸ mem_union_right _ hx2⟩)
          (mem_erase.mpr ⟨hxy1, hBu_eq_union ▸ mem_union_left _ hx1⟩)
          (mem_erase.mpr ⟨hy12.symm, hBu_eq_union ▸ mem_union_right _ hy2⟩)
          hx12.symm hxy2 hx1y2 (by rw [pair_comm]; exact hE11) (by simp) hja
      · rcases mem_insert.mp h2 with rfl | h3
        · exact hcontra_from y1 y2 x1 ja (mem_erase.mpr ⟨hy1x2, hBu_eq_union ▸ mem_union_left _ hy1⟩)
            (mem_erase.mpr ⟨hxy2.symm, hBu_eq_union ▸ mem_union_right _ hy2⟩)
            (mem_erase.mpr ⟨hx12, hBu_eq_union ▸ mem_union_left _ hx1⟩)
            hy12 hxy1.symm hx1y2.symm hE22 (by simp) (by rw [pair_comm]; exact hja)
        · have hz0_eq : z0 = y2 := mem_singleton.mp h3
          subst hz0_eq
          exact hcontra_from x1 x2 y1 jb (mem_erase.mpr ⟨hx1y2, hBu_eq_union ▸ mem_union_left _ hx1⟩)
            (mem_erase.mpr ⟨hxy2, hBu_eq_union ▸ mem_union_right _ hx2⟩)
            (mem_erase.mpr ⟨hy12, hBu_eq_union ▸ mem_union_left _ hy1⟩)
            hx12 hxy1 hy1x2.symm hE11 (by simp) (by rw [pair_comm]; exact hjb)
  -- Split into M = 0, M = 2 (two symmetric calls), M = 4
  by_cases hE1 : e1 ∈ E6 T N <;> by_cases hE3 : e3 ∈ E6 T N
  · -- Case M = 0
    have hE2 : e2 ∈ E6 T N := he12_iff.mp hE1
    have hE4 : e4 ∈ E6 T N := he34_iff.mp hE3
    have hall_E : ∀ p ∈ t1.erase u, ∀ q ∈ t2.erase u, ({p, q} : Blk) ∈ E6 T N := fun p hp q hq => by
      rw [h1eq] at hp; rw [h2eq] at hq
      rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
      · exact hE1
      · rw [mem_singleton.mp hq']; exact hE3
      · rw [mem_singleton.mp hp']; exact hE4
      · rw [mem_singleton.mp hp', mem_singleton.mp hq']; exact hE2
    have hall_4 : ∀ j ∈ F, (Rj j).card = 4 := fun j hjF => by
      have hN0 : (NjBu j).card = 0 := by
        rcases hNjBu_even j hjF with h0 | h2; exact h0
        obtain ⟨z1, hz1⟩ := card_pos.mp (by omega : 0 < (NjBu j).card)
        obtain ⟨hz1Bu, z2, hz2Bu, hz12⟩ := mem_filter.mp hz1
        rcases hno_same_N j z1 hz1Bu z2 hz2Bu hz12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (hall_E z1 h1 z2 h2) (fun hE => (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨j, mem_univ _, hz12⟩))
        · exact absurd (hall_E z2 h2 z1 h1) (fun hE => (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨j, mem_univ _, by rwa [pair_comm]⟩))
      have hpart := hBu_part j hjF
      have hsum4 := hsum4_j j hjF
      rcases hCT j hjF with ⟨h4, _⟩ | ⟨h2, h1⟩ | ⟨h1, h0⟩
      · exact h4
      · exfalso
        have hF1 : (Fj j).card = 1 := by omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Fj j).card)
        have hxBu := (mem_filter.mp hx).1
        rcases mem_union.mp (hBu_eq_union ▸ hxBu) with hx1 | hx2
        · have hdisj_opp : Disjoint (Rj j) (t2.erase u) := disjoint_left.mpr fun z hzR hz2 =>
            hM4_Bu j hjF z hzR x hx (by rw [pair_comm]; exact hall_E x hx1 z hz2)
          have hsub : Rj j ⊆ (t1.erase u).erase x := fun z hzR => by
            have hzBu := (mem_filter.mp hzR).1
            have hzx : z ≠ x := fun h => disjoint_left.mp hpart.2.2.2 (mem_union_left _ (mem_union_left _ hzR)) (h ▸ hx)
            rcases mem_union.mp (hBu_eq_union ▸ hzBu) with hz1 | hz2
            · exact mem_erase.mpr ⟨hzx, hz1⟩
            · exact absurd hz2 (disjoint_left.mp hdisj_opp hzR)
          have := card_le_card hsub; rw [card_erase_of_mem hx1, ht1e_card] at this; omega
        · have hdisj_opp : Disjoint (Rj j) (t1.erase u) := disjoint_left.mpr fun z hzR hz1 =>
            hM4_Bu j hjF z hzR x hx (hall_E z hz1 x hx2)
          have hsub : Rj j ⊆ (t2.erase u).erase x := fun z hzR => by
            have hzBu := (mem_filter.mp hzR).1
            have hzx : z ≠ x := fun h => disjoint_left.mp hpart.2.2.2 (mem_union_left _ (mem_union_left _ hzR)) (h ▸ hx)
            rcases mem_union.mp (hBu_eq_union ▸ hzBu) with hz1 | hz2
            · exact absurd hz1 (disjoint_left.mp hdisj_opp hzR)
            · exact mem_erase.mpr ⟨hzx, hz2⟩
          have := card_le_card hsub; rw [card_erase_of_mem hx2, ht2e_card] at this; omega
      · exfalso
        obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (Rj j).card)
        have hzBu := (mem_filter.mp hz).1
        rcases mem_union.mp (hBu_eq_union ▸ hzBu) with hz1 | hz2
        · have hsub : t2.erase u ⊆ Fj j := fun x hx2 => by
            have hxBu : x ∈ Bu := hBu_eq_union ▸ mem_union_right _ hx2
            have hzx : x ≠ z := fun h => disjoint_left.mp ht12_disj hz1 (h ▸ hx2)
            have hx_in : x ∈ Rj j ∪ Tj j ∪ NjBu j ∪ Fj j := hpart.1.symm ▸ hxBu
            rcases mem_union.mp hx_in with h123 | hF'
            · exfalso; rcases mem_union.mp h123 with h12 | hN'
              · rcases mem_union.mp h12 with hR' | hT'
                · have := card_le_card (insert_subset hz (singleton_subset_iff.mpr hR')); rw [card_pair hzx.symm] at this; omega
                · have := card_pos.mpr ⟨x, hT'⟩; omega
              · have := card_pos.mpr ⟨x, hN'⟩; omega
            · exact hF'
          exact hM4_Bu j hjF z hz a2 (hsub ha2) (hall_E z hz1 a2 ha2)
        · have hsub : t1.erase u ⊆ Fj j := fun x hx1 => by
            have hxBu : x ∈ Bu := hBu_eq_union ▸ mem_union_left _ hx1
            have hzx : x ≠ z := fun h => disjoint_left.mp ht12_disj hx1 (h ▸ hz2)
            have hx_in : x ∈ Rj j ∪ Tj j ∪ NjBu j ∪ Fj j := hpart.1.symm ▸ hxBu
            rcases mem_union.mp hx_in with h123 | hF'
            · exfalso; rcases mem_union.mp h123 with h12 | hN'
              · rcases mem_union.mp h12 with hR' | hT'
                · have := card_le_card (insert_subset hz (singleton_subset_iff.mpr hR')); rw [card_pair hzx.symm] at this; omega
                · have := card_pos.mpr ⟨x, hT'⟩; omega
              · have := card_pos.mpr ⟨x, hN'⟩; omega
            · exact hF'
          exact hM4_Bu j hjF z hz a1 (hsub ha1) (by rw [pair_comm]; exact hall_E a1 ha1 z hz2)
    have ha1Bu : a1 ∈ Bu := hBu_eq_union ▸ mem_union_left _ ha1
    have hra1 : r a1 = 4 := by
      have heq : F.filter (fun j => ∃ w ∈ Y, ({a1, w} : Blk) ∈ N j) = F := by
        refine eq_of_subset_of_card_le (filter_subset _ _) ?_
        have hsub : F ⊆ F.filter fun j => ∃ w ∈ Y, ({a1, w} : Blk) ∈ N j := fun j hjF => by
          have hRj_eq : Rj j = Bu := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hall_4 j hjF, hBu4])
          have ha1R : a1 ∈ Rj j := hRj_eq.symm ▸ ha1Bu
          exact mem_filter.mpr ⟨hjF, (mem_filter.mp ha1R).2⟩
        exact card_le_card hsub
      change (F.filter _).card = 4; rw [heq, hF4]
    have := hrz_bound a1 ha1Bu (by omega); omega
  · -- Case M = 2 (e1, e2 ∈ E6; e3, e4 ∉ E6)
    exact hM2_contra a1 b1 a2 b2 h1eq h2eq hab1 hab2 hE1 (he12_iff.mp hE1) hE3 (fun h => hE3 (he34_iff.mpr h))
  · -- Case M = 2 (e3, e4 ∈ E6; e1, e2 ∉ E6)
    exact hM2_contra a1 b1 b2 a2 h1eq (by rw [h2eq, pair_comm]) hab1 hab2.symm hE3 (he34_iff.mp hE3) hE1 (fun h => hE1 (he12_iff.mpr h))
  · -- Case M = 4
    have hE2 : e2 ∉ E6 T N := fun h => hE1 (he12_iff.mpr h)
    have hE4 : e4 ∉ E6 T N := fun h => hE3 (he34_iff.mpr h)
    obtain ⟨j1, hj1F, hj1⟩ : ∃ j ∈ F, e1 ∈ N j := by rcases hcross_or a1 ha1 a2 ha2 with h | h; exact absurd h hE1; exact h
    obtain ⟨j2, hj2F, hj2⟩ : ∃ j ∈ F, e2 ∈ N j := by rcases hcross_or b1 hb1 b2 hb2 with h | h; exact absurd h hE2; exact h
    obtain ⟨j3, hj3F, hj3⟩ : ∃ j ∈ F, e3 ∈ N j := by rcases hcross_or a1 ha1 b2 hb2 with h | h; exact absurd h hE3; exact h
    obtain ⟨j4, hj4F, hj4⟩ : ∃ j ∈ F, e4 ∈ N j := by rcases hcross_or b1 hb1 a2 ha2 with h | h; exact absurd h hE4; exact h
    have hne13 : j1 ≠ j3 := fun h => by
      subst h
      have hene : e1 ≠ e3 := fun heq => by
        have hin : a2 ∈ e3 := heq ▸ (by simp [e1])
        rcases mem_insert.mp hin with h' | h'; exact ha12 h'.symm; exact hab2 (mem_singleton.mp h')
      exact disjoint_left.mp (hN.hmatch j1 _ hj1 _ hj3 hene) (mem_insert_self a1 {a2}) (mem_insert_self a1 {b2})
    have hne14 : j1 ≠ j4 := fun h => by
      subst h
      have hene : e1 ≠ e4 := fun heq => by
        have hin : a1 ∈ e4 := heq ▸ (by simp [e1])
        rcases mem_insert.mp hin with h' | h'; exact hab1 h'; exact ha12 (mem_singleton.mp h')
      exact disjoint_left.mp (hN.hmatch j1 _ hj1 _ hj4 hene) (mem_insert_of_mem (mem_singleton_self a2)) (mem_insert_of_mem (mem_singleton_self a2))
    have hne23 : j2 ≠ j3 := fun h => by
      subst h
      have hene : e2 ≠ e3 := fun heq => by
        have hin : b1 ∈ e3 := heq ▸ (by simp [e2])
        rcases mem_insert.mp hin with h' | h'; exact hab1.symm h'; exact hb12 (mem_singleton.mp h')
      exact disjoint_left.mp (hN.hmatch j2 _ hj2 _ hj3 hene) (mem_insert_of_mem (mem_singleton_self b2)) (mem_insert_of_mem (mem_singleton_self b2))
    have hne24 : j2 ≠ j4 := fun h => by
      subst h
      have hene : e2 ≠ e4 := fun heq => by
        have hin : b2 ∈ e4 := heq ▸ (by simp [e2])
        rcases mem_insert.mp hin with h' | h'; exact hb12.symm h'; exact hab2.symm (mem_singleton.mp h')
      exact disjoint_left.mp (hN.hmatch j2 _ hj2 _ hj4 hene) (mem_insert_self b1 {b2}) (mem_insert_self b1 {a2})
    have hne12 : j1 ≠ j2 := fun h => by
      subst h
      have ha1N : a1 ∈ NjBu j1 := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ ha1, a2, hBu_eq_union ▸ mem_union_right _ ha2, hj1⟩
      have ha2N : a2 ∈ NjBu j1 := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_right _ ha2, a1, hBu_eq_union ▸ mem_union_left _ ha1, by rwa [pair_comm]⟩
      have hb1N : b1 ∈ NjBu j1 := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hb1, b2, hBu_eq_union ▸ mem_union_right _ hb2, hj2⟩
      have hge3 : 3 ≤ (NjBu j1).card := by
        have hsub : ({a1, a2, b1} : Blk) ⊆ NjBu j1 := insert_subset ha1N (insert_subset ha2N (singleton_subset_iff.mpr hb1N))
        have hc3 : ({a1, a2, b1} : Blk).card = 3 := by
          rw [card_insert_of_notMem (by simp [ha12, hab1]), card_pair hb1a2.symm]
        exact hc3 ▸ card_le_card hsub
      rcases hNjBu_even j1 hj1F with h0 | h2 <;> omega
    have hne34 : j3 ≠ j4 := fun h => by
      subst h
      have ha1N : a1 ∈ NjBu j3 := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ ha1, b2, hBu_eq_union ▸ mem_union_right _ hb2, hj3⟩
      have hb2N : b2 ∈ NjBu j3 := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_right _ hb2, a1, hBu_eq_union ▸ mem_union_left _ ha1, by rwa [pair_comm]⟩
      have hb1N : b1 ∈ NjBu j3 := mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hb1, a2, hBu_eq_union ▸ mem_union_right _ ha2, hj4⟩
      have hge3 : 3 ≤ (NjBu j3).card := by
        have hsub : ({a1, b2, b1} : Blk) ⊆ NjBu j3 := insert_subset ha1N (insert_subset hb2N (singleton_subset_iff.mpr hb1N))
        have hc3 : ({a1, b2, b1} : Blk).card = 3 := by
          rw [card_insert_of_notMem (by simp [ha1b2, hab1]), card_pair hb12.symm]
        exact hc3 ▸ card_le_card hsub
      rcases hNjBu_even j3 hj3F with h0 | h2 <;> omega
    have hnBu2 : ∀ z ∈ Bu, 2 ≤ nBu_deg z := fun z hzBu => by
      rw [hBu_list] at hzBu
      rcases mem_insert.mp hzBu with hz | h1
      · rw [hz]
        have hsub : ({j1, j3} : Finset (Fin 6)) ⊆ F.filter fun j => a1 ∈ NjBu j := insert_subset
          (mem_filter.mpr ⟨hj1F, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ ha1, a2, hBu_eq_union ▸ mem_union_right _ ha2, hj1⟩⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj3F, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ ha1, b2, hBu_eq_union ▸ mem_union_right _ hb2, hj3⟩⟩))
        exact (card_pair hne13) ▸ card_le_card hsub
      · rcases mem_insert.mp h1 with hz | h2
        · rw [hz]
          have hsub : ({j2, j4} : Finset (Fin 6)) ⊆ F.filter fun j => b1 ∈ NjBu j := insert_subset
            (mem_filter.mpr ⟨hj2F, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hb1, b2, hBu_eq_union ▸ mem_union_right _ hb2, hj2⟩⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj4F, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hb1, a2, hBu_eq_union ▸ mem_union_right _ ha2, hj4⟩⟩))
          exact (card_pair hne24) ▸ card_le_card hsub
        · rcases mem_insert.mp h2 with hz | h3
          · rw [hz]
            have hsub : ({j1, j4} : Finset (Fin 6)) ⊆ F.filter fun j => a2 ∈ NjBu j := insert_subset
              (mem_filter.mpr ⟨hj1F, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_right _ ha2, a1, hBu_eq_union ▸ mem_union_left _ ha1, by rw [pair_comm]; exact hj1⟩⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj4F, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_right _ ha2, b1, hBu_eq_union ▸ mem_union_left _ hb1, by rw [pair_comm]; exact hj4⟩⟩))
            exact (card_pair hne14) ▸ card_le_card hsub
          · rw [mem_singleton.mp h3]
            have hsub : ({j2, j3} : Finset (Fin 6)) ⊆ F.filter fun j => b2 ∈ NjBu j := insert_subset
              (mem_filter.mpr ⟨hj2F, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_right _ hb2, b1, hBu_eq_union ▸ mem_union_left _ hb1, by rw [pair_comm]; exact hj2⟩⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj3F, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_right _ hb2, a1, hBu_eq_union ▸ mem_union_left _ ha1, by rw [pair_comm]; exact hj3⟩⟩))
            exact (card_pair hne23) ▸ card_le_card hsub
    have hF_eq : F = {j1, j2, j3, j4} := eq_of_subset_of_card_le
      (insert_subset hj1F (insert_subset hj2F (insert_subset hj3F (singleton_subset_iff.mpr hj4F))))
      (by rw [hF4, card_insert_of_notMem (by simp [hne12, hne13, hne14]),
              card_insert_of_notMem (by simp [hne23, hne24]), card_pair hne34]) |>.symm
    have hR1_all : ∀ j ∈ F, (Rj j).card = 1 := fun j hjF => by
      have hN2 : (NjBu j).card = 2 := by
        have hpos : 0 < (NjBu j).card := by
          rw [hF_eq] at hjF
          rcases mem_insert.mp hjF with rfl | h1
          · exact card_pos.mpr ⟨a1, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ ha1, a2, hBu_eq_union ▸ mem_union_right _ ha2, hj1⟩⟩
          · rcases mem_insert.mp h1 with rfl | h2
            · exact card_pos.mpr ⟨b1, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hb1, b2, hBu_eq_union ▸ mem_union_right _ hb2, hj2⟩⟩
            · rcases mem_insert.mp h2 with rfl | h3
              · exact card_pos.mpr ⟨a1, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ ha1, b2, hBu_eq_union ▸ mem_union_right _ hb2, hj3⟩⟩
              · rw [mem_singleton.mp h3]
                exact card_pos.mpr ⟨b1, mem_filter.mpr ⟨hBu_eq_union ▸ mem_union_left _ hb1, a2, hBu_eq_union ▸ mem_union_right _ ha2, hj4⟩⟩
        rcases hNjBu_even j hjF with h0 | h2; omega; exact h2
      have hsum4 := hsum4_j j hjF
      rcases hCT j hjF with ⟨h4, h0⟩ | ⟨h2, h1⟩ | ⟨h1, h0⟩ <;> omega
    have hsum_r4 : ∑ z ∈ Bu, r z = 4 := by
      have hsum_r : ∑ z ∈ Bu, r z = ∑ j ∈ F, (Rj j).card := by
        simp only [r, Rj, card_eq_sum_ones, sum_filter]; exact sum_comm
      rw [hsum_r]; calc ∑ j ∈ F, (Rj j).card = ∑ _j ∈ F, 1 := sum_congr rfl hR1_all
        _ = 4 := by rw [sum_const, smul_eq_mul, hF4]
    have hr_le1 : ∀ z ∈ Bu, r z ≤ 1 := fun z hz => by
      by_cases h0 : r z = 0; omega
      have := hrz_bound z hz (Nat.pos_of_ne_zero h0); have := hnBu2 z hz; omega
    have hr_eq1 : ∀ z ∈ Bu, r z = 1 := fun z hz => by
      by_contra hne
      have h0 : r z = 0 := by have := hr_le1 z hz; omega
      have hle3 : ∑ v ∈ Bu, r v ≤ 3 := by
        have := add_sum_erase Bu r hz
        have hrem : ∑ v ∈ Bu.erase z, r v ≤ (Bu.erase z).card := by
          calc _ ≤ ∑ _v ∈ Bu.erase z, 1 := sum_le_sum fun v hv => hr_le1 v (mem_of_mem_erase hv)
            _ = _ := by simp
        rw [card_erase_of_mem hz, hBu4] at hrem; omega
      omega
    have heY_ge6 : ∀ z ∈ Bu, 6 ≤ (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N).card := fun z hzBu => by
      obtain ⟨j0, hj0⟩ := card_pos.mp (by rw [hr_eq1 z hzBu]; omega : 0 < r z)
      obtain ⟨hj0F, w0, hw0Y, hzw0⟩ := mem_filter.mp hj0
      have hz6 : 6 ≤ dE T N z := min_M3_over7 hN hmin (by omega) (mem_filter.mp hw0Y).2 hj0F (by rwa [pair_comm])
      rw [← card_Enbrs z] at hz6
      have hsub : (univ.filter fun w : Pt => ({z, w} : Blk) ∈ E6 T N) ⊆ Y.filter fun w => ({z, w} : Blk) ∈ E6 T N := by
        intro w hw; have hzwE := (mem_filter.mp hw).2
        refine mem_filter.mpr ⟨?_, hzwE⟩
        by_contra hnotY
        by_cases hwu : w = u
        · subst hwu; exact (mem_sdiff.mp hzBu).2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, by rwa [pair_comm]⟩))
        · have hwBu : w ∈ Bu := mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_insert.mp h with rfl | h'; exact hwu rfl; exact hnotY h'⟩
          have hzw_ne : z ≠ w := fun h => by
            have h2 := (mem_filter.mp (mem_sdiff.mp hzwE).1).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
          rcases mem_union.mp (hBu_eq_union ▸ hzBu) with hz1 | hz2 <;> rcases mem_union.mp (hBu_eq_union ▸ hwBu) with hw1 | hw2
          · exact ((pair_mem_P_iff hT hzw_ne).mp (mem_sdiff.mp hzwE).1) t1 ht1T ⟨(mem_erase.mp hz1).2, (mem_erase.mp hw1).2⟩
          · rw [h1eq] at hz1; rw [h2eq] at hw2
            rcases mem_insert.mp hz1 with rfl | hz1' <;> rcases mem_insert.mp hw2 with rfl | hw2'
            · exact hE1 hzwE
            · rw [mem_singleton.mp hw2'] at hzwE; exact hE3 hzwE
            · rw [mem_singleton.mp hz1'] at hzwE; exact hE4 hzwE
            · rw [mem_singleton.mp hz1', mem_singleton.mp hw2'] at hzwE; exact hE2 hzwE
          · rw [h2eq] at hz2; rw [h1eq] at hw1
            rcases mem_insert.mp hw1 with rfl | hw1' <;> rcases mem_insert.mp hz2 with rfl | hz2'
            · exact hE1 (by rw [pair_comm] at hzwE; exact hzwE)
            · rw [mem_singleton.mp hz2'] at hzwE; exact hE3 (by rw [pair_comm] at hzwE; exact hzwE)
            · rw [mem_singleton.mp hw1'] at hzwE; exact hE4 (by rw [pair_comm] at hzwE; exact hzwE)
            · rw [mem_singleton.mp hw1', mem_singleton.mp hz2'] at hzwE; exact hE2 (by rw [pair_comm] at hzwE; exact hzwE)
          · exact ((pair_mem_P_iff hT hzw_ne).mp (mem_sdiff.mp hzwE).1) t2 ht2T ⟨(mem_erase.mp hz2).2, (mem_erase.mp hw2).2⟩
      exact hz6.trans (card_le_card hsub)
    have hM := dE7_master_ineq hT hc hpair hN hmin hu7 (fun _ => 0) (fun _ _ => Nat.zero_le _)
    dsimp only at hM
    have hsum_eY : 24 ≤ ∑ z ∈ Bu, (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N).card := by
      calc 24 = ∑ _z ∈ Bu, 6 := by rw [sum_const, smul_eq_mul, hBu4]
        _ ≤ _ := sum_le_sum heY_ge6
    change (∑ z ∈ Bu, (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N).card) +
        (∑ c0 ∈ univ \ F, (Y ∩ tVerts c c0).card) + (∑ _c0 ∈ univ \ F, 0) + 14 * F.card ≤ 70 + ∑ z ∈ Bu, r z at hM
    rw [hF4, hsum_r4] at hM
    omega


/- Phase 1c: Verified finite 4-vertex Bu checker for `(d T u = 1, degN N u = 2, dE T N u = 7)` -/

private structure FSt where
  t0 : Bool
  t1 : Bool
  t2 : Bool
  t3 : Bool
  y0 : Bool
  y1 : Bool
  y2 : Bool
  y3 : Bool
  f0 : Bool
  f1 : Bool
  f2 : Bool
  f3 : Bool
  ep : Nat
  deriving DecidableEq

private structure CSt where
  t0 : Bool
  t1 : Bool
  t2 : Bool
  t3 : Bool
  y0 : Bool
  y1 : Bool
  y2 : Bool
  y3 : Bool
  f0 : Bool
  f1 : Bool
  f2 : Bool
  f3 : Bool
  cov : Nat
  isN : Bool
  a : Nat
  deriving DecidableEq

private def b2n : Bool → Nat | true => 1 | false => 0
private def max2 (a b : Nat) : Nat := if Nat.ble a b then b else a
private def max1 (a : Nat) : Nat := match a with | 0 => 1 | n => n
private def incE0 : Nat → Nat | 1 => 1 | 2 => 1 | 3 => 1 | _ => 0
private def incE1 : Nat → Nat | 1 => 1 | 4 => 1 | 5 => 1 | _ => 0
private def incE2 : Nat → Nat | 2 => 1 | 4 => 1 | _ => 0
private def incE3 : Nat → Nat | 3 => 1 | 5 => 1 | _ => 0

private def fStates : List FSt := [
  ⟨false,false,false,false,true,true,true,true,false,false,false,false,0⟩,
  ⟨true,false,false,false,false,false,true,true,false,true,false,false,0⟩,
  ⟨true,false,false,false,false,true,false,true,false,false,true,false,0⟩,
  ⟨true,false,false,false,false,true,true,false,false,false,false,true,0⟩,
  ⟨false,true,false,false,false,false,true,true,true,false,false,false,0⟩,
  ⟨false,true,false,false,true,false,false,true,false,false,true,false,0⟩,
  ⟨false,true,false,false,true,false,true,false,false,false,false,true,0⟩,
  ⟨false,false,true,false,false,true,false,true,true,false,false,false,0⟩,
  ⟨false,false,true,false,true,false,false,true,false,true,false,false,0⟩,
  ⟨false,false,true,false,true,true,false,false,false,false,false,true,0⟩,
  ⟨false,false,false,true,false,true,true,false,true,false,false,false,0⟩,
  ⟨false,false,false,true,true,false,true,false,false,true,false,false,0⟩,
  ⟨false,false,false,true,true,true,false,false,false,false,true,false,0⟩,
  ⟨false,false,false,false,true,false,false,false,false,true,true,true,0⟩,
  ⟨false,false,false,false,false,true,false,false,true,false,true,true,0⟩,
  ⟨false,false,false,false,false,false,true,false,true,true,false,true,0⟩,
  ⟨false,false,false,false,false,false,false,true,true,true,true,false,0⟩,
  ⟨false,false,false,false,false,false,true,false,false,false,false,true,1⟩,
  ⟨false,false,false,false,false,false,false,true,false,false,true,false,1⟩,
  ⟨false,false,false,false,false,true,false,false,false,false,false,true,2⟩,
  ⟨false,false,false,false,false,false,false,true,false,true,false,false,2⟩,
  ⟨false,false,false,false,false,true,false,false,false,false,true,false,3⟩,
  ⟨false,false,false,false,false,false,true,false,false,true,false,false,3⟩,
  ⟨false,false,false,false,true,false,false,false,false,false,false,true,4⟩,
  ⟨false,false,false,false,false,false,false,true,true,false,false,false,4⟩,
  ⟨false,false,false,false,true,false,false,false,false,false,true,false,5⟩,
  ⟨false,false,false,false,false,false,true,false,true,false,false,false,5⟩
]

private def c0States : List CSt := [⟨true,true,true,true,false,false,false,false,false,false,false,false,1,false,1⟩,⟨true,false,true,true,false,true,false,false,false,false,false,false,0,false,2⟩,⟨true,false,true,true,false,false,false,false,false,true,false,false,0,false,2⟩,⟨false,true,true,true,true,false,false,false,false,false,false,false,0,false,2⟩,⟨false,false,true,true,true,true,false,false,false,false,false,false,0,false,0⟩,⟨false,false,true,true,true,false,false,false,false,true,false,false,0,false,0⟩,⟨false,true,true,true,false,false,false,false,true,false,false,false,0,false,2⟩,⟨false,false,true,true,false,true,false,false,true,false,false,false,0,false,0⟩,⟨false,false,true,true,false,false,false,false,true,true,false,false,0,false,0⟩,⟨false,false,true,true,false,false,false,false,false,false,false,false,1,true,0⟩]
private def c1States : List CSt := [⟨false,true,true,true,false,false,false,false,false,false,false,false,0,false,3⟩,⟨false,true,true,true,false,false,false,false,false,false,false,false,4,false,3⟩,⟨false,true,true,true,false,false,false,false,false,false,false,false,5,false,3⟩,⟨false,true,true,false,false,false,false,true,false,false,false,false,0,false,4⟩,⟨false,true,true,false,false,false,false,true,false,false,false,false,4,false,1⟩,⟨false,true,true,false,false,false,false,false,false,false,false,true,0,false,4⟩,⟨false,true,true,false,false,false,false,false,false,false,false,true,4,false,1⟩,⟨false,true,false,true,false,false,true,false,false,false,false,false,0,false,4⟩,⟨false,true,false,true,false,false,true,false,false,false,false,false,5,false,1⟩,⟨false,true,false,false,false,false,true,true,false,false,false,false,0,false,2⟩,⟨false,true,false,false,false,false,true,false,false,false,false,true,0,false,2⟩,⟨false,true,false,true,false,false,false,false,false,false,true,false,0,false,4⟩,⟨false,true,false,true,false,false,false,false,false,false,true,false,5,false,1⟩,⟨false,true,false,false,false,false,false,true,false,false,true,false,0,false,2⟩,⟨false,true,false,false,false,false,false,false,false,false,true,true,0,false,2⟩,⟨false,false,true,true,false,true,false,false,false,false,false,false,0,false,4⟩,⟨false,false,true,false,false,true,false,true,false,false,false,false,0,false,2⟩,⟨false,false,true,false,false,true,false,false,false,false,false,true,0,false,2⟩,⟨false,false,false,true,false,true,true,false,false,false,false,false,0,false,2⟩,⟨false,false,false,false,false,true,true,true,false,false,false,false,0,false,0⟩,⟨false,false,false,false,false,true,true,false,false,false,false,true,0,false,0⟩,⟨false,false,false,true,false,true,false,false,false,false,true,false,0,false,2⟩,⟨false,false,false,false,false,true,false,true,false,false,true,false,0,false,0⟩,⟨false,false,false,false,false,true,false,false,false,false,true,true,0,false,0⟩,⟨false,false,true,true,false,false,false,false,false,true,false,false,0,false,4⟩,⟨false,false,true,false,false,false,false,true,false,true,false,false,0,false,2⟩,⟨false,false,true,false,false,false,false,false,false,true,false,true,0,false,2⟩,⟨false,false,false,true,false,false,true,false,false,true,false,false,0,false,2⟩,⟨false,false,false,false,false,false,true,true,false,true,false,false,0,false,0⟩,⟨false,false,false,false,false,false,true,false,false,true,false,true,0,false,0⟩,⟨false,false,false,true,false,false,false,false,false,true,true,false,0,false,2⟩,⟨false,false,false,false,false,false,false,true,false,true,true,false,0,false,0⟩,⟨false,false,false,false,false,false,false,false,false,true,true,true,0,false,0⟩,⟨false,false,false,true,false,false,false,false,false,false,false,false,4,true,2⟩,⟨false,false,false,false,false,false,false,true,false,false,false,false,4,true,0⟩,⟨false,false,false,false,false,false,false,false,false,false,false,true,4,true,0⟩,⟨false,false,true,false,false,false,false,false,false,false,false,false,5,true,2⟩,⟨false,false,false,false,false,false,true,false,false,false,false,false,5,true,0⟩,⟨false,false,false,false,false,false,false,false,false,false,true,false,5,true,0⟩]
private def c2States : List CSt := [⟨true,false,true,true,false,false,false,false,false,false,false,false,0,false,3⟩,⟨true,false,true,true,false,false,false,false,false,false,false,false,2,false,3⟩,⟨true,false,true,true,false,false,false,false,false,false,false,false,3,false,3⟩,⟨true,false,true,false,false,false,false,true,false,false,false,false,0,false,4⟩,⟨true,false,true,false,false,false,false,true,false,false,false,false,2,false,1⟩,⟨true,false,true,false,false,false,false,false,false,false,false,true,0,false,4⟩,⟨true,false,true,false,false,false,false,false,false,false,false,true,2,false,1⟩,⟨true,false,false,true,false,false,true,false,false,false,false,false,0,false,4⟩,⟨true,false,false,true,false,false,true,false,false,false,false,false,3,false,1⟩,⟨true,false,false,false,false,false,true,true,false,false,false,false,0,false,2⟩,⟨true,false,false,false,false,false,true,false,false,false,false,true,0,false,2⟩,⟨true,false,false,true,false,false,false,false,false,false,true,false,0,false,4⟩,⟨true,false,false,true,false,false,false,false,false,false,true,false,3,false,1⟩,⟨true,false,false,false,false,false,false,true,false,false,true,false,0,false,2⟩,⟨true,false,false,false,false,false,false,false,false,false,true,true,0,false,2⟩,⟨false,false,true,true,true,false,false,false,false,false,false,false,0,false,4⟩,⟨false,false,true,false,true,false,false,true,false,false,false,false,0,false,2⟩,⟨false,false,true,false,true,false,false,false,false,false,false,true,0,false,2⟩,⟨false,false,false,true,true,false,true,false,false,false,false,false,0,false,2⟩,⟨false,false,false,false,true,false,true,true,false,false,false,false,0,false,0⟩,⟨false,false,false,false,true,false,true,false,false,false,false,true,0,false,0⟩,⟨false,false,false,true,true,false,false,false,false,false,true,false,0,false,2⟩,⟨false,false,false,false,true,false,false,true,false,false,true,false,0,false,0⟩,⟨false,false,false,false,true,false,false,false,false,false,true,true,0,false,0⟩,⟨false,false,true,true,false,false,false,false,true,false,false,false,0,false,4⟩,⟨false,false,true,false,false,false,false,true,true,false,false,false,0,false,2⟩,⟨false,false,true,false,false,false,false,false,true,false,false,true,0,false,2⟩,⟨false,false,false,true,false,false,true,false,true,false,false,false,0,false,2⟩,⟨false,false,false,false,false,false,true,true,true,false,false,false,0,false,0⟩,⟨false,false,false,false,false,false,true,false,true,false,false,true,0,false,0⟩,⟨false,false,false,true,false,false,false,false,true,false,true,false,0,false,2⟩,⟨false,false,false,false,false,false,false,true,true,false,true,false,0,false,0⟩,⟨false,false,false,false,false,false,false,false,true,false,true,true,0,false,0⟩,⟨false,false,false,true,false,false,false,false,false,false,false,false,2,true,2⟩,⟨false,false,false,false,false,false,false,true,false,false,false,false,2,true,0⟩,⟨false,false,false,false,false,false,false,false,false,false,false,true,2,true,0⟩,⟨false,false,true,false,false,false,false,false,false,false,false,false,3,true,2⟩,⟨false,false,false,false,false,false,true,false,false,false,false,false,3,true,0⟩,⟨false,false,false,false,false,false,false,false,false,false,true,false,3,true,0⟩]

private def okF (e1 e2 e3 e4 e5 : Bool) (s : FSt) : Bool :=
  (!e1 || (!Nat.beq s.ep 1 && !(s.f0 && s.f1) && !(s.y0 && s.f1) && !(s.y1 && s.f0))) &&
  (!e2 || (!Nat.beq s.ep 2 && !(s.f0 && s.f2) && !(s.y0 && s.f2) && !(s.y2 && s.f0))) &&
  (!e3 || (!Nat.beq s.ep 3 && !(s.f0 && s.f3) && !(s.y0 && s.f3) && !(s.y3 && s.f0))) &&
  (!e4 || (!Nat.beq s.ep 4 && !(s.f1 && s.f2) && !(s.y1 && s.f2) && !(s.y2 && s.f1))) &&
  (!e5 || (!Nat.beq s.ep 5 && !(s.f1 && s.f3) && !(s.y1 && s.f3) && !(s.y3 && s.f1)))

private def okC (e1 e2 e3 e4 e5 : Bool) (s : CSt) : Bool :=
  (!e1 || (!Nat.beq s.cov 1 && !(s.f0 && s.f1))) &&
  (!e2 || (!Nat.beq s.cov 2 && !(s.f0 && s.f2))) &&
  (!e3 || (!Nat.beq s.cov 3 && !(s.f0 && s.f3))) &&
  (!e4 || (!Nat.beq s.cov 4 && !(s.f1 && s.f2))) &&
  (!e5 || (!Nat.beq s.cov 5 && !(s.f1 && s.f3)))

private def checkFinal (eb0 eb1 eb2 eb3 r0 r1 r2 r3 tf0 tf1 tf2 tf3 nf0 nf1 nf2 nf3 : Nat) (s0 s1 s2 : CSt) : Bool :=
  let dT0 := tf0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0
  let dT1 := tf1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1
  if Nat.beq dT0 0 || Nat.beq dT1 0 then true
  else
    let dT2 := tf2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2
    let dT3 := tf3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3
    let nY0 := r0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0
    let nY1 := r1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1
    let nY2 := r2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2
    let nY3 := r3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3
    let dN0 := 1 + nY0 + nf0 + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0)
    let dN1 := 1 + nY1 + nf1 + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0)
    let dN2 := nY2 + nf2 + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0)
    let dN3 := nY3 + nf3 + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0)
    let w0 := 2 * dT0 + dN0; let w1 := 2 * dT1 + dN1; let w2 := 2 * dT2 + dN2; let w3 := 2 * dT3 + dN3
    if !Nat.ble w0 11 || !Nat.ble w1 11 || !Nat.ble w2 11 || !Nat.ble w3 11 then true
    else
      let dE0 := 11 - w0; let dE1 := 11 - w1; let dE2 := 11 - w2; let dE3 := 11 - w3
      if (!Nat.beq r0 0 && !Nat.ble 6 dE0) || (!Nat.beq r1 0 && !Nat.ble 6 dE1) || (!Nat.beq r2 0 && !Nat.ble 6 dE2) || (!Nat.beq r3 0 && !Nat.ble 6 dE3) then true
      else if !Nat.ble eb0 dE0 || !Nat.ble eb1 dE1 || !Nat.ble eb2 dE2 || !Nat.ble eb3 dE3 then true
      else
        let ey0 := dE0 - eb0; let ey1 := dE1 - eb1; let ey2 := dE2 - eb2; let ey3 := dE3 - eb3
        if !Nat.ble (ey0 + nY0) 7 || !Nat.ble (ey1 + nY1) 7 || !Nat.ble (ey2 + nY2) 7 || !Nat.ble (ey3 + nY3) 7 then true
        else
          let er0 := ey0 + r0; let er1 := ey1 + r1; let er2 := ey2 + r2; let er3 := ey3 + r3
          let k0 := max2 (if s0.f0 then er0 else 0) (max2 (if s0.f1 then er1 else 0) (max2 (if s0.f2 then er2 else 0) (if s0.f3 then er3 else 0)))
          let k1 := max2 (if s1.f0 then er0 else 0) (max2 (if s1.f1 then er1 else 0) (max2 (if s1.f2 then er2 else 0) (if s1.f3 then er3 else 0)))
          let k2 := max2 (if s2.f0 then er0 else 0) (max2 (if s2.f1 then er1 else 0) (max2 (if s2.f2 then er2 else 0) (if s2.f3 then er3 else 0)))
          Nat.ble (29 + r0 + r1 + r2 + r3) (ey0 + ey1 + ey2 + ey3 + k0 + k1 + k2 + s0.a + s1.a + s2.a)

private def checkTriple (e1 e2 e3 e4 e5 : Bool)
    (c0_0 c0_1 c1_0 c1_4 c1_5 c2_0 c2_2 c2_3 : List CSt) (f0 f1 f2 : FSt) : Bool :=
  let eb0 := b2n e1 + b2n e2 + b2n e3
  let eb1 := b2n e1 + b2n e4 + b2n e5
  let eb2 := b2n e2 + b2n e4
  let eb3 := b2n e3 + b2n e5
  if !Nat.beq f0.ep 0 && Nat.beq f0.ep f1.ep then true
  else if !Nat.beq f2.ep 0 && (Nat.beq f2.ep f0.ep || Nat.beq f2.ep f1.ep) then true
  else
    let rem1 := !e1 && !Nat.beq f0.ep 1 && !Nat.beq f1.ep 1 && !Nat.beq f2.ep 1
    let rem2 := !e2 && !Nat.beq f0.ep 2 && !Nat.beq f1.ep 2 && !Nat.beq f2.ep 2
    let rem3 := !e3 && !Nat.beq f0.ep 3 && !Nat.beq f1.ep 3 && !Nat.beq f2.ep 3
    let rem4 := !e4 && !Nat.beq f0.ep 4 && !Nat.beq f1.ep 4 && !Nat.beq f2.ep 4
    let rem5 := !e5 && !Nat.beq f0.ep 5 && !Nat.beq f1.ep 5 && !Nat.beq f2.ep 5
    if (rem2 && rem3) || (rem4 && rem5) then true
    else
      let r0 := b2n f0.y0 + b2n f1.y0 + b2n f2.y0
      let r1 := b2n f0.y1 + b2n f1.y1 + b2n f2.y1
      let r2 := b2n f0.y2 + b2n f1.y2 + b2n f2.y2
      let r3 := b2n f0.y3 + b2n f1.y3 + b2n f2.y3
      let tf0 := b2n f0.t0 + b2n f1.t0 + b2n f2.t0
      let tf1 := b2n f0.t1 + b2n f1.t1 + b2n f2.t1
      let tf2 := b2n f0.t2 + b2n f1.t2 + b2n f2.t2
      let tf3 := b2n f0.t3 + b2n f1.t3 + b2n f2.t3
      let nf0 := incE0 f0.ep + incE0 f1.ep + incE0 f2.ep
      let nf1 := incE1 f0.ep + incE1 f1.ep + incE1 f2.ep
      let nf2 := incE2 f0.ep + incE2 f1.ep + incE2 f2.ep
      let nf3 := incE3 f0.ep + incE3 f1.ep + incE3 f2.ep
      if (!Nat.beq r0 0 && !Nat.ble (2 * max1 tf0 + 1 + r0 + nf0) 5) ||
         (!Nat.beq r1 0 && !Nat.ble (2 * max1 tf1 + 1 + r1 + nf1) 5) ||
         (!Nat.beq r2 0 && !Nat.ble (2 * (1 + tf2) + r2 + nf2) 5) ||
         (!Nat.beq r3 0 && !Nat.ble (2 * (1 + tf3) + r3 + nf3) 5) then true
      else
        let l0 := if rem1 then c0_1 else c0_0
        let l1 := if rem4 then c1_4 else if rem5 then c1_5 else c1_0
        let l2 := if rem2 then c2_2 else if rem3 then c2_3 else c2_0
        l0.all fun s0 =>
          let t0a := tf0 + b2n s0.t0; let t1a := tf1 + b2n s0.t1
          let n0a := 1 + r0 + b2n s0.y0 + nf0 + (if s0.isN then incE0 s0.cov else 0)
          let n1a := 1 + r1 + b2n s0.y1 + nf1 + (if s0.isN then incE1 s0.cov else 0)
          if (!Nat.beq r0 0 && !Nat.ble (2 * max1 t0a + n0a) 5) ||
             (!Nat.beq r1 0 && !Nat.ble (2 * max1 t1a + n1a) 5) then true
          else l1.all fun s1 =>
            let t1b := t1a + b2n s1.t1; let t2b := 1 + tf2 + b2n s1.t2; let t3b := 1 + tf3 + b2n s1.t3
            let n1b := n1a + b2n s1.y1 + (if s1.isN then incE1 s1.cov else 0)
            let n2b := r2 + b2n s1.y2 + nf2 + (if s1.isN then incE2 s1.cov else 0)
            let n3b := r3 + b2n s1.y3 + nf3 + (if s1.isN then incE3 s1.cov else 0)
            if (!Nat.beq r1 0 && !Nat.ble (2 * max1 t1b + n1b) 5) ||
               (!Nat.beq r2 0 && !Nat.ble (2 * t2b + n2b) 5) ||
               (!Nat.beq r3 0 && !Nat.ble (2 * t3b + n3b) 5) then true
            else l2.all fun s2 =>
              checkFinal eb0 eb1 eb2 eb3 r0 r1 r2 r3 tf0 tf1 tf2 tf3 nf0 nf1 nf2 nf3 s0 s1 s2

private def allOrderedTriples {α : Type} (P : α → α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs =>
    let rec go1 : List α → Bool
      | [] => true
      | y :: ys => (y :: ys).all (P x y) && go1 ys
    go1 (x :: xs) && allOrderedTriples P xs

private def checkEbs (e1 e2 e3 e4 e5 : Bool) : Bool :=
  let fs := fStates.filter (okF e1 e2 e3 e4 e5)
  let c0_0 := c0States.filter fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 0
  let c0_1 := c0States.filter fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 1
  let c1_0 := c1States.filter fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 0
  let c1_4 := c1States.filter fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 4
  let c1_5 := c1States.filter fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 5
  let c2_0 := c2States.filter fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 0
  let c2_2 := c2States.filter fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 2
  let c2_3 := c2States.filter fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 3
  allOrderedTriples (checkTriple e1 e2 e3 e4 e5 c0_0 c0_1 c1_0 c1_4 c1_5 c2_0 c2_2 c2_3) fs

private theorem checkEbs_00 : ∀ e3 e4 e5 : Bool, checkEbs false false e3 e4 e5 = true := by decide
private theorem checkEbs_01 : ∀ e3 e4 e5 : Bool, checkEbs false true e3 e4 e5 = true := by decide
private theorem checkEbs_10 : ∀ e3 e4 e5 : Bool, checkEbs true false e3 e4 e5 = true := by decide
private theorem checkEbs_11 : ∀ e3 e4 e5 : Bool, checkEbs true true e3 e4 e5 = true := by decide

private theorem checkEbs_all (e1 e2 e3 e4 e5 : Bool) : checkEbs e1 e2 e3 e4 e5 = true := by
  cases e1 <;> cases e2
  · exact checkEbs_00 e3 e4 e5
  · exact checkEbs_01 e3 e4 e5
  · exact checkEbs_10 e3 e4 e5
  · exact checkEbs_11 e3 e4 e5

private lemma beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.beq_eq.mp hb) h

private lemma allOrderedTriples_mem {α : Type} {P : α → α → α → Bool}
    (h12 : ∀ a b c, P a b c = P b a c) (h23 : ∀ a b c, P a b c = P a c b)
    {l : List α} (hall : allOrderedTriples P l = true) {a b c : α}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) : P a b c = true := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [allOrderedTriples, Bool.and_eq_true] at hall
    obtain ⟨hgo, hrest⟩ := hall
    have hgo_mem : ∀ {l' : List α}, allOrderedTriples.go1 P x l' = true →
        ∀ {u v : α}, u ∈ l' → v ∈ l' → P x u v = true := by
      intro l'; induction l' with
      | nil => intro _ _ _ hu; cases hu
      | cons y ys ih' =>
        intro hg u v hu hv
        simp only [allOrderedTriples.go1, Bool.and_eq_true, List.all_eq_true] at hg
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
        · exact hg.1 _ (List.mem_cons_self ..)
        · exact hg.1 v (List.mem_cons_of_mem _ hv')
        · rw [h23]; exact hg.1 u (List.mem_cons_of_mem _ hu')
        · exact ih' hg.2 hu' hv'
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hgo_mem hgo hb hc
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rw [h12]; exact hgo_mem hgo ha hc
      · rcases List.mem_cons.mp hc with rfl | hc'
        · rw [h23, h12]; exact hgo_mem hgo ha hb
        · exact ih hrest ha' hb' hc'

private lemma checkTriple_sym12 (e1 e2 e3 e4 e5 : Bool) (c0_0 c0_1 c1_0 c1_4 c1_5 c2_0 c2_2 c2_3 : List CSt)
    (a b c : FSt) :
    checkTriple e1 e2 e3 e4 e5 c0_0 c0_1 c1_0 c1_4 c1_5 c2_0 c2_2 c2_3 a b c =
    checkTriple e1 e2 e3 e4 e5 c0_0 c0_1 c1_0 c1_4 c1_5 c2_0 c2_2 c2_3 b a c := by
  unfold checkTriple
  have h_add : ∀ x y z : Nat, x + y + z = y + x + z := fun x y z => by omega
  have h_and : ∀ p q r s : Bool, (p && q && r && s) = (p && r && q && s) := by decide
  have h_or : ∀ p q : Bool, (p || q) = (q || p) := by decide
  have h_ep : (!Nat.beq a.ep 0 && Nat.beq a.ep b.ep) = (!Nat.beq b.ep 0 && Nat.beq b.ep a.ep) := by
    simp only [beq_eq_decide]; by_cases h1 : a.ep = 0 <;> by_cases h2 : b.ep = 0 <;> by_cases h12 : a.ep = b.ep <;>
    simp [h1, h2, h12, eq_comm]
  rw [h_ep, h_or (Nat.beq c.ep a.ep) (Nat.beq c.ep b.ep),
      h_and (!e1) (!Nat.beq a.ep 1) (!Nat.beq b.ep 1),
      h_and (!e2) (!Nat.beq a.ep 2) (!Nat.beq b.ep 2),
      h_and (!e3) (!Nat.beq a.ep 3) (!Nat.beq b.ep 3),
      h_and (!e4) (!Nat.beq a.ep 4) (!Nat.beq b.ep 4),
      h_and (!e5) (!Nat.beq a.ep 5) (!Nat.beq b.ep 5),
      h_add (b2n a.y0) (b2n b.y0), h_add (b2n a.y1) (b2n b.y1),
      h_add (b2n a.y2) (b2n b.y2), h_add (b2n a.y3) (b2n b.y3),
      h_add (b2n a.t0) (b2n b.t0), h_add (b2n a.t1) (b2n b.t1),
      h_add (b2n a.t2) (b2n b.t2), h_add (b2n a.t3) (b2n b.t3),
      h_add (incE0 a.ep) (incE0 b.ep), h_add (incE1 a.ep) (incE1 b.ep),
      h_add (incE2 a.ep) (incE2 b.ep), h_add (incE3 a.ep) (incE3 b.ep)]

private lemma checkTriple_sym23 (e1 e2 e3 e4 e5 : Bool) (c0_0 c0_1 c1_0 c1_4 c1_5 c2_0 c2_2 c2_3 : List CSt)
    (a b c : FSt) :
    checkTriple e1 e2 e3 e4 e5 c0_0 c0_1 c1_0 c1_4 c1_5 c2_0 c2_2 c2_3 a b c =
    checkTriple e1 e2 e3 e4 e5 c0_0 c0_1 c1_0 c1_4 c1_5 c2_0 c2_2 c2_3 a c b := by
  unfold checkTriple
  dsimp only
  have h_add : ∀ x y z : Nat, x + y + z = x + z + y := fun x y z => by omega
  have h_and : ∀ p q r s : Bool, (p && q && r && s) = (p && q && s && r) := by decide
  have h_ep_eq : ((!Nat.beq a.ep 0 && Nat.beq a.ep b.ep) || (!Nat.beq c.ep 0 && (Nat.beq c.ep a.ep || Nat.beq c.ep b.ep))) =
                 ((!Nat.beq a.ep 0 && Nat.beq a.ep c.ep) || (!Nat.beq b.ep 0 && (Nat.beq b.ep a.ep || Nat.beq b.ep c.ep))) := by
    simp only [beq_eq_decide]
    by_cases h1 : a.ep = 0 <;> by_cases h2 : b.ep = 0 <;> by_cases h3 : c.ep = 0 <;>
    by_cases h12 : a.ep = b.ep <;> by_cases h13 : a.ep = c.ep <;> by_cases h23 : b.ep = c.ep
    all_goals simp_all [eq_comm]
    all_goals omega
  have h_if : ∀ (p q r : Bool), (if p = true then true else if q = true then true else r) = (if (p || q) = true then true else r) := by
    intro p q r; cases p <;> cases q <;> rfl
  conv_lhs => rw [h_if]
  conv_rhs => rw [h_if]
  rw [h_ep_eq,
      h_and (!e1) (!Nat.beq a.ep 1) (!Nat.beq b.ep 1),
      h_and (!e2) (!Nat.beq a.ep 2) (!Nat.beq b.ep 2),
      h_and (!e3) (!Nat.beq a.ep 3) (!Nat.beq b.ep 3),
      h_and (!e4) (!Nat.beq a.ep 4) (!Nat.beq b.ep 4),
      h_and (!e5) (!Nat.beq a.ep 5) (!Nat.beq b.ep 5),
      h_add (b2n a.y0) (b2n b.y0), h_add (b2n a.y1) (b2n b.y1),
      h_add (b2n a.y2) (b2n b.y2), h_add (b2n a.y3) (b2n b.y3),
      h_add (b2n a.t0) (b2n b.t0), h_add (b2n a.t1) (b2n b.t1),
      h_add (b2n a.t2) (b2n b.t2), h_add (b2n a.t3) (b2n b.t3),
      h_add (incE0 a.ep) (incE0 b.ep), h_add (incE1 a.ep) (incE1 b.ep),
      h_add (incE2 a.ep) (incE2 b.ep), h_add (incE3 a.ep) (incE3 b.ep)]

set_option maxHeartbeats 800000 in
private lemma checkEbs_sound (e1 e2 e3 e4 e5 : Bool)
    (f0 f1 f2 : FSt) (s0 s1 s2 : CSt)
    (hf0m : f0 ∈ fStates) (hf1m : f1 ∈ fStates) (hf2m : f2 ∈ fStates)
    (hs0m : s0 ∈ c0States) (hs1m : s1 ∈ c1States) (hs2m : s2 ∈ c2States)
    (hf0o : okF e1 e2 e3 e4 e5 f0 = true) (hf1o : okF e1 e2 e3 e4 e5 f1 = true) (hf2o : okF e1 e2 e3 e4 e5 f2 = true)
    (hs0o : okC e1 e2 e3 e4 e5 s0 = true) (hs1o : okC e1 e2 e3 e4 e5 s1 = true) (hs2o : okC e1 e2 e3 e4 e5 s2 = true)
    (h01 : f0.ep = 0 ∨ f0.ep ≠ f1.ep) (h02 : f2.ep = 0 ∨ f2.ep ≠ f0.ep) (h12 : f2.ep = 0 ∨ f2.ep ≠ f1.ep)
    (hs0_t2 : s0.t2 = true) (hs0_t3 : s0.t3 = true)
    (hs0_y2 : s0.y2 = false) (hs0_y3 : s0.y3 = false) (hs0_n2 : s0.isN = false ∨ incE2 s0.cov = 0) (hs0_n3 : s0.isN = false ∨ incE3 s0.cov = 0)
    (hs1_t0 : s1.t0 = false) (hs1_y0 : s1.y0 = false) (hs1_n0 : s1.isN = false ∨ incE0 s1.cov = 0)
    (hs2_t1 : s2.t1 = false) (hs2_y1 : s2.y1 = false) (hs2_n1 : s2.isN = false ∨ incE1 s2.cov = 0)
    (hcov0 : s0.cov = if (!e1 && !Nat.beq f0.ep 1 && !Nat.beq f1.ep 1 && !Nat.beq f2.ep 1) then 1 else 0)
    (hcov1 : s1.cov = if (!e4 && !Nat.beq f0.ep 4 && !Nat.beq f1.ep 4 && !Nat.beq f2.ep 4) then 4
                      else if (!e5 && !Nat.beq f0.ep 5 && !Nat.beq f1.ep 5 && !Nat.beq f2.ep 5) then 5 else 0)
    (hcov2 : s2.cov = if (!e2 && !Nat.beq f0.ep 2 && !Nat.beq f1.ep 2 && !Nat.beq f2.ep 2) then 2
                      else if (!e3 && !Nat.beq f0.ep 3 && !Nat.beq f1.ep 3 && !Nat.beq f2.ep 3) then 3 else 0)
    (hn23 : (!((!e2 && !Nat.beq f0.ep 2 && !Nat.beq f1.ep 2 && !Nat.beq f2.ep 2) &&
              (!e3 && !Nat.beq f0.ep 3 && !Nat.beq f1.ep 3 && !Nat.beq f2.ep 3))) = true)
    (hn45 : (!((!e4 && !Nat.beq f0.ep 4 && !Nat.beq f1.ep 4 && !Nat.beq f2.ep 4) &&
              (!e5 && !Nat.beq f0.ep 5 && !Nat.beq f1.ep 5 && !Nat.beq f2.ep 5))) = true)
    (hdT0 : 1 ≤ b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0)
    (hdT1 : 1 ≤ b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1)
    (hw0 : 2 * (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0) +
      (1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
        incE0 f0.ep + incE0 f1.ep + incE0 f2.ep + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0)) ≤ 11)
    (hw1 : 2 * (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1) +
      (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
        incE1 f0.ep + incE1 f1.ep + incE1 f2.ep + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0)) ≤ 11)
    (hw2 : 2 * (b2n f0.t2 + b2n f1.t2 + b2n f2.t2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2) +
      ((b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
        incE2 f0.ep + incE2 f1.ep + incE2 f2.ep + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0)) ≤ 11)
    (hw3 : 2 * (b2n f0.t3 + b2n f1.t3 + b2n f2.t3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3) +
      ((b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
        incE3 f0.ep + incE3 f1.ep + incE3 f2.ep + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0)) ≤ 11)
    (hr0_6 : b2n f0.y0 + b2n f1.y0 + b2n f2.y0 ≥ 1 →
      2 * (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0) +
      (1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
        incE0 f0.ep + incE0 f1.ep + incE0 f2.ep + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0)) ≤ 5)
    (hr1_6 : b2n f0.y1 + b2n f1.y1 + b2n f2.y1 ≥ 1 →
      2 * (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1) +
      (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
        incE1 f0.ep + incE1 f1.ep + incE1 f2.ep + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0)) ≤ 5)
    (hr2_6 : b2n f0.y2 + b2n f1.y2 + b2n f2.y2 ≥ 1 →
      2 * (b2n f0.t2 + b2n f1.t2 + b2n f2.t2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2) +
      ((b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
        incE2 f0.ep + incE2 f1.ep + incE2 f2.ep + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0)) ≤ 5)
    (hr3_6 : b2n f0.y3 + b2n f1.y3 + b2n f2.y3 ≥ 1 →
      2 * (b2n f0.t3 + b2n f1.t3 + b2n f2.t3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3) +
      ((b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
        incE3 f0.ep + incE3 f1.ep + incE3 f2.ep + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0)) ≤ 5)
    (heb0 : b2n e1 + b2n e2 + b2n e3 ≤ 11 - (2 * (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0) +
      (1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
        incE0 f0.ep + incE0 f1.ep + incE0 f2.ep + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0))))
    (heb1 : b2n e1 + b2n e4 + b2n e5 ≤ 11 - (2 * (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1) +
      (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
        incE1 f0.ep + incE1 f1.ep + incE1 f2.ep + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0))))
    (heb2 : b2n e2 + b2n e4 ≤ 11 - (2 * (b2n f0.t2 + b2n f1.t2 + b2n f2.t2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2) +
      ((b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
        incE2 f0.ep + incE2 f1.ep + incE2 f2.ep + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0))))
    (heb3 : b2n e3 + b2n e5 ≤ 11 - (2 * (b2n f0.t3 + b2n f1.t3 + b2n f2.t3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3) +
      ((b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
        incE3 f0.ep + incE3 f1.ep + incE3 f2.ep + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0))))
    (hey0 : (11 - (2 * (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0) +
      (1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
        incE0 f0.ep + incE0 f1.ep + incE0 f2.ep + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0))) - (b2n e1 + b2n e2 + b2n e3)) +
      (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) ≤ 7)
    (hey1 : (11 - (2 * (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1) +
      (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
        incE1 f0.ep + incE1 f1.ep + incE1 f2.ep + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0))) - (b2n e1 + b2n e4 + b2n e5)) +
      (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) ≤ 7)
    (hey2 : (11 - (2 * (b2n f0.t2 + b2n f1.t2 + b2n f2.t2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2) +
      ((b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
        incE2 f0.ep + incE2 f1.ep + incE2 f2.ep + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0))) - (b2n e2 + b2n e4)) +
      (b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) ≤ 7)
    (hey3 : (11 - (2 * (b2n f0.t3 + b2n f1.t3 + b2n f2.t3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3) +
      ((b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
        incE3 f0.ep + incE3 f1.ep + incE3 f2.ep + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0))) - (b2n e3 + b2n e5)) +
      (b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) ≤ 7) :
    let eb0 := b2n e1 + b2n e2 + b2n e3
    let eb1 := b2n e1 + b2n e4 + b2n e5
    let eb2 := b2n e2 + b2n e4
    let eb3 := b2n e3 + b2n e5
    let r0 := b2n f0.y0 + b2n f1.y0 + b2n f2.y0
    let r1 := b2n f0.y1 + b2n f1.y1 + b2n f2.y1
    let r2 := b2n f0.y2 + b2n f1.y2 + b2n f2.y2
    let r3 := b2n f0.y3 + b2n f1.y3 + b2n f2.y3
    let tf0 := b2n f0.t0 + b2n f1.t0 + b2n f2.t0
    let tf1 := b2n f0.t1 + b2n f1.t1 + b2n f2.t1
    let tf2 := b2n f0.t2 + b2n f1.t2 + b2n f2.t2
    let tf3 := b2n f0.t3 + b2n f1.t3 + b2n f2.t3
    let nf0 := incE0 f0.ep + incE0 f1.ep + incE0 f2.ep
    let nf1 := incE1 f0.ep + incE1 f1.ep + incE1 f2.ep
    let nf2 := incE2 f0.ep + incE2 f1.ep + incE2 f2.ep
    let nf3 := incE3 f0.ep + incE3 f1.ep + incE3 f2.ep
    let dT0 := tf0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0
    let dT1 := tf1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1
    let dT2 := tf2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2
    let dT3 := tf3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3
    let nY0 := r0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0
    let nY1 := r1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1
    let nY2 := r2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2
    let nY3 := r3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3
    let dN0 := 1 + nY0 + nf0 + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0)
    let dN1 := 1 + nY1 + nf1 + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0)
    let dN2 := nY2 + nf2 + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0)
    let dN3 := nY3 + nf3 + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0)
    let ey0 := (11 - (2 * dT0 + dN0)) - eb0
    let ey1 := (11 - (2 * dT1 + dN1)) - eb1
    let ey2 := (11 - (2 * dT2 + dN2)) - eb2
    let ey3 := (11 - (2 * dT3 + dN3)) - eb3
    let er0 := ey0 + r0; let er1 := ey1 + r1; let er2 := ey2 + r2; let er3 := ey3 + r3
    let k0 := max2 (if s0.f0 then er0 else 0) (max2 (if s0.f1 then er1 else 0) (max2 (if s0.f2 then er2 else 0) (if s0.f3 then er3 else 0)))
    let k1 := max2 (if s1.f0 then er0 else 0) (max2 (if s1.f1 then er1 else 0) (max2 (if s1.f2 then er2 else 0) (if s1.f3 then er3 else 0)))
    let k2 := max2 (if s2.f0 then er0 else 0) (max2 (if s2.f1 then er1 else 0) (max2 (if s2.f2 then er2 else 0) (if s2.f3 then er3 else 0)))
    29 + r0 + r1 + r2 + r3 ≤ ey0 + ey1 + ey2 + ey3 + k0 + k1 + k2 + s0.a + s1.a + s2.a := by
  have hall := checkEbs_all e1 e2 e3 e4 e5
  unfold checkEbs at hall
  have htrip := allOrderedTriples_mem (checkTriple_sym12 e1 e2 e3 e4 e5 _ _ _ _ _ _ _ _)
    (checkTriple_sym23 e1 e2 e3 e4 e5 _ _ _ _ _ _ _ _) hall
    (List.mem_filter.mpr ⟨hf0m, hf0o⟩) (List.mem_filter.mpr ⟨hf1m, hf1o⟩) (List.mem_filter.mpr ⟨hf2m, hf2o⟩)
  unfold checkTriple at htrip
  have hmax1 : ∀ a b : Nat, 1 ≤ b → a ≤ b → max1 a ≤ b := by
    intro a b hb hab; cases a with | zero => exact hb | succ n => exact hab
  have h_ep01 : (!Nat.beq f0.ep 0 && Nat.beq f0.ep f1.ep) = false := by
    simp only [beq_eq_decide]; rcases h01 with h | h <;> simp [h]
  have h_ep2 : (!Nat.beq f2.ep 0 && (Nat.beq f2.ep f0.ep || Nat.beq f2.ep f1.ep)) = false := by
    simp only [beq_eq_decide]
    rcases h02 with h | h
    · simp [h]
    · rcases h12 with h' | h'; simp [h']; simp [h, h']
  have hn23' : ((!e2 && !Nat.beq f0.ep 2 && !Nat.beq f1.ep 2 && !Nat.beq f2.ep 2) &&
                (!e3 && !Nat.beq f0.ep 3 && !Nat.beq f1.ep 3 && !Nat.beq f2.ep 3)) = false := by
    rw [← Bool.not_eq_true']; exact hn23
  have hn45' : ((!e4 && !Nat.beq f0.ep 4 && !Nat.beq f1.ep 4 && !Nat.beq f2.ep 4) &&
                (!e5 && !Nat.beq f0.ep 5 && !Nat.beq f1.ep 5 && !Nat.beq f2.ep 5)) = false := by
    rw [← Bool.not_eq_true']; exact hn45
  have h_or2345 : (((!e2 && !Nat.beq f0.ep 2 && !Nat.beq f1.ep 2 && !Nat.beq f2.ep 2) &&
                    (!e3 && !Nat.beq f0.ep 3 && !Nat.beq f1.ep 3 && !Nat.beq f2.ep 3)) ||
                   ((!e4 && !Nat.beq f0.ep 4 && !Nat.beq f1.ep 4 && !Nat.beq f2.ep 4) &&
                    (!e5 && !Nat.beq f0.ep 5 && !Nat.beq f1.ep 5 && !Nat.beq f2.ep 5))) = false := by
    rw [hn23', hn45']; rfl
  simp only [h_ep01, h_ep2, h_or2345, Bool.false_eq_true, ↓reduceIte] at htrip
  -- Helper: none of the pre-checks fire
  have hpreF :
      ((!Nat.beq (b2n f0.y0 + b2n f1.y0 + b2n f2.y0) 0 &&
          !Nat.ble (2 * max1 (b2n f0.t0 + b2n f1.t0 + b2n f2.t0) + 1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0) + (incE0 f0.ep + incE0 f1.ep + incE0 f2.ep)) 5) ||
        (!Nat.beq (b2n f0.y1 + b2n f1.y1 + b2n f2.y1) 0 &&
          !Nat.ble (2 * max1 (b2n f0.t1 + b2n f1.t1 + b2n f2.t1) + 1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1) + (incE1 f0.ep + incE1 f1.ep + incE1 f2.ep)) 5) ||
        (!Nat.beq (b2n f0.y2 + b2n f1.y2 + b2n f2.y2) 0 &&
          !Nat.ble (2 * (1 + (b2n f0.t2 + b2n f1.t2 + b2n f2.t2)) + (b2n f0.y2 + b2n f1.y2 + b2n f2.y2) + (incE2 f0.ep + incE2 f1.ep + incE2 f2.ep)) 5) ||
        (!Nat.beq (b2n f0.y3 + b2n f1.y3 + b2n f2.y3) 0 &&
          !Nat.ble (2 * (1 + (b2n f0.t3 + b2n f1.t3 + b2n f2.t3)) + (b2n f0.y3 + b2n f1.y3 + b2n f2.y3) + (incE3 f0.ep + incE3 f1.ep + incE3 f2.ep)) 5)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq, Nat.ble_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases h : b2n f0.y0 + b2n f1.y0 + b2n f2.y0 = 0
      · exact Or.inl h
      · right; have h5 := hr0_6 (by omega); have hm := hmax1 (b2n f0.t0 + b2n f1.t0 + b2n f2.t0) _ hdT0 (by omega); omega
    · by_cases h : b2n f0.y1 + b2n f1.y1 + b2n f2.y1 = 0
      · exact Or.inl h
      · right; have h5 := hr1_6 (by omega); have hm := hmax1 (b2n f0.t1 + b2n f1.t1 + b2n f2.t1) _ hdT1 (by omega); omega
    · by_cases h : b2n f0.y2 + b2n f1.y2 + b2n f2.y2 = 0
      · exact Or.inl h
      · right; have h5 := hr2_6 (by omega); have ht2 : b2n s0.t2 = 1 := by rw [hs0_t2]; rfl
        rw [ht2] at h5; omega
    · by_cases h : b2n f0.y3 + b2n f1.y3 + b2n f2.y3 = 0
      · exact Or.inl h
      · right; have h5 := hr3_6 (by omega); have ht3 : b2n s0.t3 = 1 := by rw [hs0_t3]; rfl
        rw [ht3] at h5; omega
  rw [hpreF] at htrip; simp only [Bool.false_eq_true, ↓reduceIte] at htrip
  -- Membership of s0, s1, s2 in l0, l1, l2
  have hs0_in : s0 ∈ (if (!e1 && !Nat.beq f0.ep 1 && !Nat.beq f1.ep 1 && !Nat.beq f2.ep 1)
      then c0States.filter (fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 1)
      else c0States.filter (fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 0)) := by
    split_ifs at hcov0 ⊢ <;> exact List.mem_filter.mpr ⟨hs0m, by simp [hs0o, hcov0, Nat.beq_eq]⟩
  have hs1_in : s1 ∈ (if (!e4 && !Nat.beq f0.ep 4 && !Nat.beq f1.ep 4 && !Nat.beq f2.ep 4)
      then c1States.filter (fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 4)
      else if (!e5 && !Nat.beq f0.ep 5 && !Nat.beq f1.ep 5 && !Nat.beq f2.ep 5)
      then c1States.filter (fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 5)
      else c1States.filter (fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 0)) := by
    split_ifs at hcov1 ⊢ <;> exact List.mem_filter.mpr ⟨hs1m, by simp [hs1o, hcov1, Nat.beq_eq]⟩
  have hs2_in : s2 ∈ (if (!e2 && !Nat.beq f0.ep 2 && !Nat.beq f1.ep 2 && !Nat.beq f2.ep 2)
      then c2States.filter (fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 2)
      else if (!e3 && !Nat.beq f0.ep 3 && !Nat.beq f1.ep 3 && !Nat.beq f2.ep 3)
      then c2States.filter (fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 3)
      else c2States.filter (fun s => okC e1 e2 e3 e4 e5 s && Nat.beq s.cov 0)) := by
    split_ifs at hcov2 ⊢ <;> exact List.mem_filter.mpr ⟨hs2m, by simp [hs2o, hcov2, Nat.beq_eq]⟩
  have hstep0 := List.all_eq_true.mp htrip s0 hs0_in
  have hpre0 :
      ((!Nat.beq (b2n f0.y0 + b2n f1.y0 + b2n f2.y0) 0 &&
          !Nat.ble (2 * max1 (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0) +
            (1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0) + b2n s0.y0 + (incE0 f0.ep + incE0 f1.ep + incE0 f2.ep) +
              if s0.isN then incE0 s0.cov else 0)) 5) ||
        (!Nat.beq (b2n f0.y1 + b2n f1.y1 + b2n f2.y1) 0 &&
          !Nat.ble (2 * max1 (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1) +
            (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1) + b2n s0.y1 + (incE1 f0.ep + incE1 f1.ep + incE1 f2.ep) +
              if s0.isN then incE1 s0.cov else 0)) 5)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq, Nat.ble_eq]
    constructor
    · by_cases h : b2n f0.y0 + b2n f1.y0 + b2n f2.y0 = 0
      · exact Or.inl h
      · right; have h5 := hr0_6 (by omega); have hm := hmax1 (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0) _ hdT0 (by omega); omega
    · by_cases h : b2n f0.y1 + b2n f1.y1 + b2n f2.y1 = 0
      · exact Or.inl h
      · right; have h5 := hr1_6 (by omega); have hm := hmax1 (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1) _ hdT1 (by omega); omega
  rw [hpre0] at hstep0; simp only [Bool.false_eq_true, ↓reduceIte] at hstep0
  have hstep1 := List.all_eq_true.mp hstep0 s1 hs1_in
  have hpre1 :
      ((!Nat.beq (b2n f0.y1 + b2n f1.y1 + b2n f2.y1) 0 &&
          !Nat.ble (2 * max1 (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1) +
            (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1) + b2n s0.y1 + (incE1 f0.ep + incE1 f1.ep + incE1 f2.ep) +
              (if s0.isN then incE1 s0.cov else 0) + b2n s1.y1 + if s1.isN then incE1 s1.cov else 0)) 5) ||
        (!Nat.beq (b2n f0.y2 + b2n f1.y2 + b2n f2.y2) 0 &&
          !Nat.ble (2 * (1 + (b2n f0.t2 + b2n f1.t2 + b2n f2.t2) + b2n s1.t2) +
            ((b2n f0.y2 + b2n f1.y2 + b2n f2.y2) + b2n s1.y2 + (incE2 f0.ep + incE2 f1.ep + incE2 f2.ep) +
              if s1.isN then incE2 s1.cov else 0)) 5) ||
        (!Nat.beq (b2n f0.y3 + b2n f1.y3 + b2n f2.y3) 0 &&
          !Nat.ble (2 * (1 + (b2n f0.t3 + b2n f1.t3 + b2n f2.t3) + b2n s1.t3) +
            ((b2n f0.y3 + b2n f1.y3 + b2n f2.y3) + b2n s1.y3 + (incE3 f0.ep + incE3 f1.ep + incE3 f2.ep) +
              if s1.isN then incE3 s1.cov else 0)) 5)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq, Nat.ble_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h : b2n f0.y1 + b2n f1.y1 + b2n f2.y1 = 0
      · exact Or.inl h
      · right; have h5 := hr1_6 (by omega); have hm := hmax1 (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1) _ hdT1 (by omega); omega
    · by_cases h : b2n f0.y2 + b2n f1.y2 + b2n f2.y2 = 0
      · exact Or.inl h
      · right; have h5 := hr2_6 (by omega); have ht2 : b2n s0.t2 = 1 := by rw [hs0_t2]; rfl
        rw [ht2] at h5; omega
    · by_cases h : b2n f0.y3 + b2n f1.y3 + b2n f2.y3 = 0
      · exact Or.inl h
      · right; have h5 := hr3_6 (by omega); have ht3 : b2n s0.t3 = 1 := by rw [hs0_t3]; rfl
        rw [ht3] at h5; omega
  rw [hpre1] at hstep1; simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
  have hfin := List.all_eq_true.mp hstep1 s2 hs2_in
  unfold checkFinal at hfin
  dsimp only at hfin ⊢
  -- Unwrap each `if ... then true else ...` guard in checkFinal using the hypotheses!
  have hg1 : (Nat.beq (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0) 0 ||
              Nat.beq (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1) 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_decide, decide_eq_false_iff_not]; omega
  rw [hg1] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
  have hg2 : (!Nat.ble (2 * (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0) +
      (1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
        (incE0 f0.ep + incE0 f1.ep + incE0 f2.ep) + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0))) 11 ||
    !Nat.ble (2 * (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1) +
      (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
        (incE1 f0.ep + incE1 f1.ep + incE1 f2.ep) + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0))) 11 ||
    !Nat.ble (2 * (b2n f0.t2 + b2n f1.t2 + b2n f2.t2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2) +
      ((b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
        (incE2 f0.ep + incE2 f1.ep + incE2 f2.ep) + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0))) 11 ||
    !Nat.ble (2 * (b2n f0.t3 + b2n f1.t3 + b2n f2.t3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3) +
      ((b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
        (incE3 f0.ep + incE3 f1.ep + incE3 f2.ep) + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0))) 11) = false := by
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.ble_eq]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  rw [hg2] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
  have hg3 : ((!Nat.beq (b2n f0.y0 + b2n f1.y0 + b2n f2.y0) 0 &&
      !Nat.ble 6 (11 - (2 * (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0) +
        (1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
          (incE0 f0.ep + incE0 f1.ep + incE0 f2.ep) + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0))))) ||
    (!Nat.beq (b2n f0.y1 + b2n f1.y1 + b2n f2.y1) 0 &&
      !Nat.ble 6 (11 - (2 * (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1) +
        (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
          (incE1 f0.ep + incE1 f1.ep + incE1 f2.ep) + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0))))) ||
    (!Nat.beq (b2n f0.y2 + b2n f1.y2 + b2n f2.y2) 0 &&
      !Nat.ble 6 (11 - (2 * (b2n f0.t2 + b2n f1.t2 + b2n f2.t2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2) +
        ((b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
          (incE2 f0.ep + incE2 f1.ep + incE2 f2.ep) + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0))))) ||
    (!Nat.beq (b2n f0.y3 + b2n f1.y3 + b2n f2.y3) 0 &&
      !Nat.ble 6 (11 - (2 * (b2n f0.t3 + b2n f1.t3 + b2n f2.t3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3) +
        ((b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
          (incE3 f0.ep + incE3 f1.ep + incE3 f2.ep) + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0)))))) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq, Nat.ble_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases h : b2n f0.y0 + b2n f1.y0 + b2n f2.y0 = 0; exact Or.inl h; right; have := hr0_6 (by omega); omega
    · by_cases h : b2n f0.y1 + b2n f1.y1 + b2n f2.y1 = 0; exact Or.inl h; right; have := hr1_6 (by omega); omega
    · by_cases h : b2n f0.y2 + b2n f1.y2 + b2n f2.y2 = 0; exact Or.inl h; right; have := hr2_6 (by omega); omega
    · by_cases h : b2n f0.y3 + b2n f1.y3 + b2n f2.y3 = 0; exact Or.inl h; right; have := hr3_6 (by omega); omega
  rw [hg3] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
  have hg4 : (!Nat.ble (b2n e1 + b2n e2 + b2n e3) (11 - (2 * (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0) +
      (1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
        (incE0 f0.ep + incE0 f1.ep + incE0 f2.ep) + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0)))) ||
    !Nat.ble (b2n e1 + b2n e4 + b2n e5) (11 - (2 * (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1) +
      (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
        (incE1 f0.ep + incE1 f1.ep + incE1 f2.ep) + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0)))) ||
    !Nat.ble (b2n e2 + b2n e4) (11 - (2 * (b2n f0.t2 + b2n f1.t2 + b2n f2.t2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2) +
      ((b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
        (incE2 f0.ep + incE2 f1.ep + incE2 f2.ep) + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0)))) ||
    !Nat.ble (b2n e3 + b2n e5) (11 - (2 * (b2n f0.t3 + b2n f1.t3 + b2n f2.t3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3) +
      ((b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
        (incE3 f0.ep + incE3 f1.ep + incE3 f2.ep) + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0))))) = false := by
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.ble_eq]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  rw [hg4] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
  have hg5 : (!Nat.ble ((11 - (2 * (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0) +
      (1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
        (incE0 f0.ep + incE0 f1.ep + incE0 f2.ep) + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0))) - (b2n e1 + b2n e2 + b2n e3)) +
      (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0)) 7 ||
    !Nat.ble ((11 - (2 * (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1) +
      (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
        (incE1 f0.ep + incE1 f1.ep + incE1 f2.ep) + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0))) - (b2n e1 + b2n e4 + b2n e5)) +
      (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1)) 7 ||
    !Nat.ble ((11 - (2 * (b2n f0.t2 + b2n f1.t2 + b2n f2.t2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2) +
      ((b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
        (incE2 f0.ep + incE2 f1.ep + incE2 f2.ep) + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0))) - (b2n e2 + b2n e4)) +
      (b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2)) 7 ||
    !Nat.ble ((11 - (2 * (b2n f0.t3 + b2n f1.t3 + b2n f2.t3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3) +
      ((b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
        (incE3 f0.ep + incE3 f1.ep + incE3 f2.ep) + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0))) - (b2n e3 + b2n e5)) +
      (b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3)) 7) = false := by
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.ble_eq]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  rw [hg5] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
  exact Nat.ble_eq.mp hfin

private def beqFSt (a b : FSt) : Bool :=
  (a.t0 == b.t0) && (a.t1 == b.t1) && (a.t2 == b.t2) && (a.t3 == b.t3) &&
  (a.y0 == b.y0) && (a.y1 == b.y1) && (a.y2 == b.y2) && (a.y3 == b.y3) &&
  (a.f0 == b.f0) && (a.f1 == b.f1) && (a.f2 == b.f2) && (a.f3 == b.f3) &&
  Nat.beq a.ep b.ep

private def beqCSt (a b : CSt) : Bool :=
  (a.t0 == b.t0) && (a.t1 == b.t1) && (a.t2 == b.t2) && (a.t3 == b.t3) &&
  (a.y0 == b.y0) && (a.y1 == b.y1) && (a.y2 == b.y2) && (a.y3 == b.y3) &&
  (a.f0 == b.f0) && (a.f1 == b.f1) && (a.f2 == b.f2) && (a.f3 == b.f3) &&
  Nat.beq a.cov b.cov && (a.isN == b.isN) && Nat.beq a.a b.a

private lemma beqFSt_eq {a b : FSt} (h : beqFSt a b = true) : a = b := by
  cases a; cases b; simp only [beqFSt, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

private lemma beqCSt_eq {a b : CSt} (h : beqCSt a b = true) : a = b := by
  cases a; cases b; simp only [beqCSt, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

private lemma mem_of_any_beqFSt {x : FSt} {l : List FSt} (h : l.any (beqFSt x) = true) : x ∈ l := by
  obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp h; exact (beqFSt_eq hxy) ▸ hy

private lemma mem_of_any_beqCSt {x : CSt} {l : List CSt} (h : l.any (beqCSt x) = true) : x ∈ l := by
  obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp h; exact (beqCSt_eq hxy) ▸ hy

private def decV (s : Fin 4) : Bool × Bool × Bool :=
  match s.val with
  | 0 => (true, false, false)
  | 1 => (false, true, false)
  | 2 => (false, false, true)
  | _ => (false, false, false)

private lemma encV_exists (t y f : Bool) (h : b2n t + b2n y + b2n f ≤ 1) :
    ∃ s : Fin 4, decV s = (t, y, f) := by
  cases t <;> cases y <;> cases f <;> simp [b2n] at h
  · exact ⟨⟨3, by omega⟩, rfl⟩
  · exact ⟨⟨2, by omega⟩, rfl⟩
  · exact ⟨⟨1, by omega⟩, rfl⟩
  · exact ⟨⟨0, by omega⟩, rfl⟩

private lemma max_eq_max2 (a b : Nat) : max a b = max2 a b := by
  unfold max2; split_ifs with h
  · rw [Nat.ble_eq] at h; omega
  · have : ¬ a ≤ b := fun hle => h (Nat.ble_eq.mpr hle); omega

private theorem fSt_mem_bool :
    ∀ s0 s1 s2 s3 : Fin 4, ∀ ep : Fin 6,
    let (t0, y0, f0) := decV s0; let (t1, y1, f1) := decV s1
    let (t2, y2, f2) := decV s2; let (t3, y3, f3) := decV s3
    let cond :=
      Nat.beq (b2n t0 + b2n y0 + b2n f0 + incE0 ep.val) 1 &&
      Nat.beq (b2n t1 + b2n y1 + b2n f1 + incE1 ep.val) 1 &&
      Nat.beq (b2n t2 + b2n y2 + b2n f2 + incE2 ep.val) 1 &&
      Nat.beq (b2n t3 + b2n y3 + b2n f3 + incE3 ep.val) 1 &&
      ((Nat.beq (b2n y0 + b2n y1 + b2n y2 + b2n y3) 4 && Nat.beq (b2n t0 + b2n t1 + b2n t2 + b2n t3) 0) ||
       (Nat.beq (b2n y0 + b2n y1 + b2n y2 + b2n y3) 2 && Nat.beq (b2n t0 + b2n t1 + b2n t2 + b2n t3) 1) ||
       (Nat.beq (b2n y0 + b2n y1 + b2n y2 + b2n y3) 1 && Nat.beq (b2n t0 + b2n t1 + b2n t2 + b2n t3) 0))
    (!cond || fStates.any (beqFSt ⟨t0, t1, t2, t3, y0, y1, y2, y3, f0, f1, f2, f3, ep.val⟩)) = true := by decide

private lemma fSt_mem_fStates (t0 t1 t2 t3 y0 y1 y2 y3 f0 f1 f2 f3 : Bool) (ep : Fin 6)
    (h0 : b2n t0 + b2n y0 + b2n f0 + incE0 ep.val = 1)
    (h1 : b2n t1 + b2n y1 + b2n f1 + incE1 ep.val = 1)
    (h2 : b2n t2 + b2n y2 + b2n f2 + incE2 ep.val = 1)
    (h3 : b2n t3 + b2n y3 + b2n f3 + incE3 ep.val = 1)
    (hct : (b2n y0 + b2n y1 + b2n y2 + b2n y3 = 4 ∧ b2n t0 + b2n t1 + b2n t2 + b2n t3 = 0) ∨
           (b2n y0 + b2n y1 + b2n y2 + b2n y3 = 2 ∧ b2n t0 + b2n t1 + b2n t2 + b2n t3 = 1) ∨
           (b2n y0 + b2n y1 + b2n y2 + b2n y3 = 1 ∧ b2n t0 + b2n t1 + b2n t2 + b2n t3 = 0)) :
    (⟨t0, t1, t2, t3, y0, y1, y2, y3, f0, f1, f2, f3, ep.val⟩ : FSt) ∈ fStates := by
  obtain ⟨s0, hs0⟩ := encV_exists t0 y0 f0 (by omega)
  obtain ⟨s1, hs1⟩ := encV_exists t1 y1 f1 (by omega)
  obtain ⟨s2, hs2⟩ := encV_exists t2 y2 f2 (by omega)
  obtain ⟨s3, hs3⟩ := encV_exists t3 y3 f3 (by omega)
  have hb := fSt_mem_bool s0 s1 s2 s3 ep
  dsimp only at hb; rw [hs0, hs1, hs2, hs3] at hb; dsimp only at hb
  apply mem_of_any_beqFSt
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hb
  rcases hb with hbad | hok
  · exfalso
    rcases hct with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [h0, h1, h2, h3, ha, hb] at hbad
  · exact hok

private theorem c0St_mem_bool :
    ∀ s0 s1 : Fin 4, ∀ isN : Bool, ∀ cov : Fin 2,
    let (t0, y0, f0) := decV s0; let (t1, y1, f1) := decV s1
    let cond :=
      Nat.beq (b2n t0 + b2n y0 + b2n f0 + (if isN then incE0 cov.val else 0)) 1 &&
      Nat.beq (b2n t1 + b2n y1 + b2n f1 + (if isN then incE1 cov.val else 0)) 1 &&
      (!isN || Nat.beq cov.val 1) &&
      (isN || Nat.beq cov.val (if (t0 && t1) then 1 else 0))
    (!cond || c0States.any (beqCSt ⟨t0, t1, true, true, y0, y1, false, false, f0, f1, false, false, cov.val, isN,
      if Nat.beq (b2n t0 + b2n t1) 0 then 0 else 3 - (b2n t0 + b2n t1)⟩)) = true := by decide

private lemma c0St_mem_c0States (t0 t1 y0 y1 f0 f1 isN : Bool) (cov : Fin 2)
    (h0 : b2n t0 + b2n y0 + b2n f0 + (if isN then incE0 cov.val else 0) = 1)
    (h1 : b2n t1 + b2n y1 + b2n f1 + (if isN then incE1 cov.val else 0) = 1)
    (hisN : isN = true → cov.val = 1)
    (hcov : isN = false → cov.val = if (t0 && t1) then 1 else 0) :
    (⟨t0, t1, true, true, y0, y1, false, false, f0, f1, false, false, cov.val, isN,
      if (b2n t0 + b2n t1) == 0 then 0 else 3 - (b2n t0 + b2n t1)⟩ : CSt) ∈ c0States := by
  obtain ⟨s0, hs0⟩ := encV_exists t0 y0 f0 (by omega)
  obtain ⟨s1, hs1⟩ := encV_exists t1 y1 f1 (by omega)
  have hb := c0St_mem_bool s0 s1 isN cov
  dsimp only at hb; rw [hs0, hs1] at hb; dsimp only at hb
  have hcond : (Nat.beq (b2n t0 + b2n y0 + b2n f0 + (if isN then incE0 cov.val else 0)) 1 &&
      Nat.beq (b2n t1 + b2n y1 + b2n f1 + (if isN then incE1 cov.val else 0)) 1 &&
      (!isN || Nat.beq cov.val 1) &&
      (isN || Nat.beq cov.val (if (t0 && t1) then 1 else 0))) = true := by
    cases isN
    · have hcv := hcov rfl
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.false_or, Bool.and_true, Bool.and_eq_true, Nat.beq_eq] at h0 h1 ⊢
      exact ⟨⟨h0, h1⟩, by simpa [Bool.and_eq_true] using hcv⟩
    · have hcv := hisN rfl
      simp only [↓reduceIte, Bool.not_true, Bool.false_or, Bool.true_or, Bool.and_true, Bool.and_eq_true, Nat.beq_eq] at h0 h1 ⊢
      exact ⟨⟨h0, h1⟩, hcv⟩
  rw [hcond] at hb; exact mem_of_any_beqCSt (by simpa [beq_eq_decide] using hb)

private def cov1Val : Fin 3 → Nat | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5

private theorem c1St_mem_bool :
    ∀ s1 s2 s3 : Fin 4, ∀ isN : Bool, ∀ ci : Fin 3,
    let cov := cov1Val ci
    let (t1, y1, f1) := decV s1; let (t2, y2, f2) := decV s2; let (t3, y3, f3) := decV s3
    let cond :=
      Nat.beq (b2n t1 + b2n y1 + b2n f1 + (if isN then incE1 cov else 0)) 1 &&
      Nat.beq (b2n t2 + b2n y2 + b2n f2 + (if isN then incE2 cov else 0)) 1 &&
      Nat.beq (b2n t3 + b2n y3 + b2n f3 + (if isN then incE3 cov else 0)) 1 &&
      (!isN || Nat.beq cov 4 || Nat.beq cov 5) &&
      (isN || !Nat.beq cov 4 || (t1 && t2)) &&
      (isN || !Nat.beq cov 5 || (t1 && t3))
    let b1 := b2n t1; let b2 := b2n t2; let b3 := b2n t3
    let k0 := max2 b1 (b2 + b3)
    let k1 := if (t1 && t2 && !Nat.beq cov 4) then max2 k0 2 else k0
    let k := if (t1 && t3 && !Nat.beq cov 5) then max2 k1 2 else k1
    (!cond || c1States.any (beqCSt ⟨false, t1, t2, t3, false, y1, y2, y3, false, f1, f2, f3, cov, isN, 3 * k - (b1 + b2 + b3)⟩)) = true := by decide

private lemma c1St_mem_c1States (t1 t2 t3 y1 y2 y3 f1 f2 f3 isN : Bool) (cov : Fin 6)
    (hcov_vals : cov.val = 0 ∨ cov.val = 4 ∨ cov.val = 5)
    (h1 : b2n t1 + b2n y1 + b2n f1 + (if isN then incE1 cov.val else 0) = 1)
    (h2 : b2n t2 + b2n y2 + b2n f2 + (if isN then incE2 cov.val else 0) = 1)
    (h3 : b2n t3 + b2n y3 + b2n f3 + (if isN then incE3 cov.val else 0) = 1)
    (hisN : isN = true → cov.val = 4 ∨ cov.val = 5)
    (hsT4 : isN = false → cov.val = 4 → t1 = true ∧ t2 = true)
    (hsT5 : isN = false → cov.val = 5 → t1 = true ∧ t3 = true) :
    let b1 := b2n t1; let b2 := b2n t2; let b3 := b2n t3
    let k0 := max b1 (b2 + b3)
    let k1 := if (t1 && t2 && !Nat.beq cov.val 4) then max k0 2 else k0
    let k := if (t1 && t3 && !Nat.beq cov.val 5) then max k1 2 else k1
    (⟨false, t1, t2, t3, false, y1, y2, y3, false, f1, f2, f3, cov.val, isN, 3 * k - (b1 + b2 + b3)⟩ : CSt) ∈ c1States := by
  obtain ⟨s1, hs1⟩ := encV_exists t1 y1 f1 (by omega)
  obtain ⟨s2, hs2⟩ := encV_exists t2 y2 f2 (by omega)
  obtain ⟨s3, hs3⟩ := encV_exists t3 y3 f3 (by omega)
  have ⟨ci, hci⟩ : ∃ ci : Fin 3, cov1Val ci = cov.val := by
    rcases hcov_vals with h | h | h
    · exact ⟨⟨0, by omega⟩, h.symm⟩
    · exact ⟨⟨1, by omega⟩, h.symm⟩
    · exact ⟨⟨2, by omega⟩, h.symm⟩
  have hb := c1St_mem_bool s1 s2 s3 isN ci
  dsimp only at hb ⊢; rw [hs1, hs2, hs3, hci] at hb; dsimp only at hb
  have hcond : (Nat.beq (b2n t1 + b2n y1 + b2n f1 + (if isN then incE1 cov.val else 0)) 1 &&
      Nat.beq (b2n t2 + b2n y2 + b2n f2 + (if isN then incE2 cov.val else 0)) 1 &&
      Nat.beq (b2n t3 + b2n y3 + b2n f3 + (if isN then incE3 cov.val else 0)) 1 &&
      (!isN || Nat.beq cov.val 4 || Nat.beq cov.val 5) &&
      (isN || !Nat.beq cov.val 4 || (t1 && t2)) &&
      (isN || !Nat.beq cov.val 5 || (t1 && t3))) = true := by
    cases isN
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.false_or, Bool.and_true, Bool.and_eq_true, Nat.beq_eq] at h1 h2 h3 ⊢
      refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, ?_⟩
      · rcases hcov_vals with h | h | h
        · rw [h]; rfl
        · obtain ⟨ht1, ht2⟩ := hsT4 rfl h; simp [ht1, ht2]
        · rw [h]; rfl
      · rcases hcov_vals with h | h | h
        · rw [h]; rfl
        · rw [h]; rfl
        · obtain ⟨ht1, ht3⟩ := hsT5 rfl h; simp [ht1, ht3]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_or, Bool.true_or, Bool.and_true, Bool.and_eq_true, Nat.beq_eq] at h1 h2 h3 ⊢
      refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
      rcases hisN rfl with h | h <;> rw [h] <;> rfl
  rw [hcond] at hb; simp only [max_eq_max2]
  exact mem_of_any_beqCSt (by simpa using hb)

private def cov2Val : Fin 3 → Nat | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3

private theorem c2St_mem_bool :
    ∀ s0 s2 s3 : Fin 4, ∀ isN : Bool, ∀ ci : Fin 3,
    let cov := cov2Val ci
    let (t0, y0, f0) := decV s0; let (t2, y2, f2) := decV s2; let (t3, y3, f3) := decV s3
    let cond :=
      Nat.beq (b2n t0 + b2n y0 + b2n f0 + (if isN then incE0 cov else 0)) 1 &&
      Nat.beq (b2n t2 + b2n y2 + b2n f2 + (if isN then incE2 cov else 0)) 1 &&
      Nat.beq (b2n t3 + b2n y3 + b2n f3 + (if isN then incE3 cov else 0)) 1 &&
      (!isN || Nat.beq cov 2 || Nat.beq cov 3) &&
      (isN || !Nat.beq cov 2 || (t0 && t2)) &&
      (isN || !Nat.beq cov 3 || (t0 && t3))
    let b0 := b2n t0; let b2 := b2n t2; let b3 := b2n t3
    let k0 := max2 b0 (b2 + b3)
    let k1 := if (t0 && t2 && !Nat.beq cov 2) then max2 k0 2 else k0
    let k := if (t0 && t3 && !Nat.beq cov 3) then max2 k1 2 else k1
    (!cond || c2States.any (beqCSt ⟨t0, false, t2, t3, y0, false, y2, y3, f0, false, f2, f3, cov, isN, 3 * k - (b0 + b2 + b3)⟩)) = true := by decide

private lemma c2St_mem_c2States (t0 t2 t3 y0 y2 y3 f0 f2 f3 isN : Bool) (cov : Fin 6)
    (hcov_vals : cov.val = 0 ∨ cov.val = 2 ∨ cov.val = 3)
    (h0 : b2n t0 + b2n y0 + b2n f0 + (if isN then incE0 cov.val else 0) = 1)
    (h2 : b2n t2 + b2n y2 + b2n f2 + (if isN then incE2 cov.val else 0) = 1)
    (h3 : b2n t3 + b2n y3 + b2n f3 + (if isN then incE3 cov.val else 0) = 1)
    (hisN : isN = true → cov.val = 2 ∨ cov.val = 3)
    (hsT2 : isN = false → cov.val = 2 → t0 = true ∧ t2 = true)
    (hsT3 : isN = false → cov.val = 3 → t0 = true ∧ t3 = true) :
    let b0 := b2n t0; let b2 := b2n t2; let b3 := b2n t3
    let k0 := max b0 (b2 + b3)
    let k1 := if (t0 && t2 && !Nat.beq cov.val 2) then max k0 2 else k0
    let k := if (t0 && t3 && !Nat.beq cov.val 3) then max k1 2 else k1
    (⟨t0, false, t2, t3, y0, false, y2, y3, f0, false, f2, f3, cov.val, isN, 3 * k - (b0 + b2 + b3)⟩ : CSt) ∈ c2States := by
  obtain ⟨s0, hs0⟩ := encV_exists t0 y0 f0 (by omega)
  obtain ⟨s2, hs2⟩ := encV_exists t2 y2 f2 (by omega)
  obtain ⟨s3, hs3⟩ := encV_exists t3 y3 f3 (by omega)
  have ⟨ci, hci⟩ : ∃ ci : Fin 3, cov2Val ci = cov.val := by
    rcases hcov_vals with h | h | h
    · exact ⟨⟨0, by omega⟩, h.symm⟩
    · exact ⟨⟨1, by omega⟩, h.symm⟩
    · exact ⟨⟨2, by omega⟩, h.symm⟩
  have hb := c2St_mem_bool s0 s2 s3 isN ci
  dsimp only at hb ⊢; rw [hs0, hs2, hs3, hci] at hb; dsimp only at hb
  have hcond : (Nat.beq (b2n t0 + b2n y0 + b2n f0 + (if isN then incE0 cov.val else 0)) 1 &&
      Nat.beq (b2n t2 + b2n y2 + b2n f2 + (if isN then incE2 cov.val else 0)) 1 &&
      Nat.beq (b2n t3 + b2n y3 + b2n f3 + (if isN then incE3 cov.val else 0)) 1 &&
      (!isN || Nat.beq cov.val 2 || Nat.beq cov.val 3) &&
      (isN || !Nat.beq cov.val 2 || (t0 && t2)) &&
      (isN || !Nat.beq cov.val 3 || (t0 && t3))) = true := by
    cases isN
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.false_or, Bool.and_true, Bool.and_eq_true, Nat.beq_eq] at h0 h2 h3 ⊢
      refine ⟨⟨⟨⟨h0, h2⟩, h3⟩, ?_⟩, ?_⟩
      · rcases hcov_vals with h | h | h
        · rw [h]; rfl
        · obtain ⟨ht0, ht2⟩ := hsT2 rfl h; simp [ht0, ht2]
        · rw [h]; rfl
      · rcases hcov_vals with h | h | h
        · rw [h]; rfl
        · rw [h]; rfl
        · obtain ⟨ht0, ht3⟩ := hsT3 rfl h; simp [ht0, ht3]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_or, Bool.true_or, Bool.and_true, Bool.and_eq_true, Nat.beq_eq] at h0 h2 h3 ⊢
      refine ⟨⟨⟨h0, h2⟩, h3⟩, ?_⟩
      rcases hisN rfl with h | h <;> rw [h] <;> rfl
  rw [hcond] at hb; simp only [max_eq_max2]
  exact mem_of_any_beqCSt (by simpa using hb)

set_option maxHeartbeats 2000000 in
private lemma phase1_case12 {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2)
    {N : Fin 6 → Spc} (hN : Compat6 T c N)
    (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    {u : Pt} (hdu1 : d T u = 1) (hu7 : dE T N u = 7) : False := by
  have hdegN2 : degN N u = 2 := by have := dE_eq hT hN u; omega
  set Y : Blk := univ.filter fun w : Pt => ({u, w} : Blk) ∈ E6 T N
  set F : Finset (Fin 6) := freeCols c N u
  have hY7 : Y.card = 7 := by rw [card_Enbrs u, hu7]
  have hF3 : F.card = 3 := by have := card_freeCols hc hN u; change F.card + d T u + degN N u = 6 at this; omega
  have hu_notY : u ∉ Y := fun h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).2).1).2
    rw [pair_eq_singleton, card_singleton] at h2; omega
  set Bu : Blk := univ \ insert u Y
  have hBu4 : Bu.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hu_notY, hY7]
  -- Extract unique triple t0 = {u, p1, p2} of color c0, and two N-edges {u, na} ∈ N c1, {u, nb} ∈ N c2
  obtain ⟨t0, ht0_eq⟩ := card_eq_one.mp hdu1
  have ht0_in : t0 ∈ T.filter fun t => u ∈ t := ht0_eq ▸ mem_singleton_self _
  have ht0T : t0 ∈ T := (mem_filter.mp ht0_in).1
  have hut0 : u ∈ t0 := (mem_filter.mp ht0_in).2
  set c0 : Fin 6 := c ⟨t0, ht0T⟩
  have ht0e_card : (t0.erase u).card = 2 := by rw [card_erase_of_mem hut0, Packing.size hT t0 ht0T]
  obtain ⟨p1, p2, hp12, hp_eq⟩ := card_eq_two.mp ht0e_card
  have hp1_e : p1 ∈ t0.erase u := hp_eq ▸ mem_insert_self _ _
  have hp2_e : p2 ∈ t0.erase u := hp_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hp1u : p1 ≠ u := (mem_erase.mp hp1_e).1
  have hp2u : p2 ≠ u := (mem_erase.mp hp2_e).1
  have hp1t0 : p1 ∈ t0 := (mem_erase.mp hp1_e).2
  have hp2t0 : p2 ∈ t0 := (mem_erase.mp hp2_e).2
  have hnCols2 : (nCols N u).card = 2 := by rw [card_nCols hN u, hdegN2]
  obtain ⟨c1, c2, hc12, hnCols_eq⟩ := card_eq_two.mp hnCols2
  have hc1_in : c1 ∈ nCols N u := hnCols_eq ▸ mem_insert_self _ _
  have hc2_in : c2 ∈ nCols N u := hnCols_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨ea, hea_N, huea⟩ := mem_nCols_iff.mp hc1_in
  obtain ⟨eb, heb_N, hueb⟩ := mem_nCols_iff.mp hc2_in
  obtain ⟨na, hnau, rfl⟩ := pair_other (mem_filter.mp (hN.hpairs c1 hea_N)).2 huea
  obtain ⟨nb, hnbu, rfl⟩ := pair_other (mem_filter.mp (hN.hpairs c2 heb_N)).2 hueb
  have hnab : na ≠ nb := fun h => by
    subst h; exact disjoint_left.mp (hN.hunique c1 c2 hc12) hea_N heb_N
  have hna_not_t0 : na ∉ t0 := fun h =>
    ((pair_mem_P_iff hT hnau.symm).mp (hN.hpairs c1 hea_N)) t0 ht0T ⟨hut0, h⟩
  have hnb_not_t0 : nb ∉ t0 := fun h =>
    ((pair_mem_P_iff hT hnbu.symm).mp (hN.hpairs c2 heb_N)) t0 ht0T ⟨hut0, h⟩
  have hna_p1 : na ≠ p1 := fun h => hna_not_t0 (h ▸ hp1t0)
  have hna_p2 : na ≠ p2 := fun h => hna_not_t0 (h ▸ hp2t0)
  have hnb_p1 : nb ≠ p1 := fun h => hnb_not_t0 (h ▸ hp1t0)
  have hnb_p2 : nb ≠ p2 := fun h => hnb_not_t0 (h ▸ hp2t0)
  have hc01 : c0 ≠ c1 := fun h => by
    rw [← h] at hea_N; exact disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {u, na} hea_N) hut0 (by simp)
  have hc02 : c0 ≠ c2 := fun h => by
    rw [← h] at heb_N; exact disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {u, nb} heb_N) hut0 (by simp)
  -- Bu = {na, nb, p1, p2}
  have hnaBu : na ∈ Bu := mem_sdiff.mpr ⟨mem_univ _, fun h => by
    rcases mem_insert.mp h with rfl | hY; exact hnau rfl
    exact (mem_sdiff.mp (mem_filter.mp hY).2).2 (mem_biUnion.mpr ⟨c1, mem_univ _, hea_N⟩)⟩
  have hnbBu : nb ∈ Bu := mem_sdiff.mpr ⟨mem_univ _, fun h => by
    rcases mem_insert.mp h with rfl | hY; exact hnbu rfl
    exact (mem_sdiff.mp (mem_filter.mp hY).2).2 (mem_biUnion.mpr ⟨c2, mem_univ _, heb_N⟩)⟩
  have hp1Bu : p1 ∈ Bu := mem_sdiff.mpr ⟨mem_univ _, fun h => by
    rcases mem_insert.mp h with rfl | hY; exact hp1u rfl
    exact ((pair_mem_P_iff hT hp1u.symm).mp (mem_sdiff.mp (mem_filter.mp hY).2).1) t0 ht0T ⟨hut0, hp1t0⟩⟩
  have hp2Bu : p2 ∈ Bu := mem_sdiff.mpr ⟨mem_univ _, fun h => by
    rcases mem_insert.mp h with rfl | hY; exact hp2u rfl
    exact ((pair_mem_P_iff hT hp2u.symm).mp (mem_sdiff.mp (mem_filter.mp hY).2).1) t0 ht0T ⟨hut0, hp2t0⟩⟩
  have hBu_eq : Bu = {na, nb, p1, p2} := (eq_of_subset_of_card_le
    (insert_subset hnaBu (insert_subset hnbBu (insert_subset hp1Bu (singleton_subset_iff.mpr hp2Bu))))
    (by rw [hBu4, card_insert_of_notMem (by simp [hnab, hna_p1, hna_p2]),
            card_insert_of_notMem (by simp [hnb_p1, hnb_p2]), card_pair hp12])).symm
  -- Colors: univ \ F = {c0, c1, c2} and F = {j0, j1, j2}
  have hF_compl : univ \ F = {c0, c1, c2} := (eq_of_subset_of_card_le (by
    intro i hi; rcases mem_insert.mp hi with rfl | h1
    · exact mem_sdiff.mpr ⟨mem_univ _, fun hf => (mem_sdiff.mp hf).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hut0, rfl⟩))⟩
    · rcases mem_insert.mp h1 with rfl | h2
      · exact mem_sdiff.mpr ⟨mem_univ _, fun hf => (mem_sdiff.mp hf).2 (mem_union_right _ hc1_in)⟩
      · rw [mem_singleton.mp h2]
        exact mem_sdiff.mpr ⟨mem_univ _, fun hf => (mem_sdiff.mp hf).2 (mem_union_right _ hc2_in)⟩)
    (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hF3,
            card_insert_of_notMem (by simp [hc01, hc02]), card_pair hc12])).symm
  obtain ⟨j0, j1, j2, hj01, hj02, hj12, hF_eq⟩ := card_eq_three.mp hF3
  have hj0F : j0 ∈ F := hF_eq ▸ mem_insert_self _ _
  have hj1F : j1 ∈ F := hF_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hj2F : j2 ∈ F := hF_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  -- Distinctness of {c0, c1, c2, j0, j1, j2} = univ
  have huniv_cols : (univ : Finset (Fin 6)) = {c0, c1, c2, j0, j1, j2} := by
    have h := sdiff_union_of_subset (subset_univ F)
    rw [hF_compl, hF_eq] at h; rw [← h]; ext i; simp only [mem_union, mem_insert, mem_singleton]
    exact ⟨by rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp, by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp⟩
  have hdisj_cF : ∀ ck ∈ ({c0, c1, c2} : Finset (Fin 6)), ∀ j ∈ F, ck ≠ j := fun ck hck j hj h => by
    subst h; exact (mem_sdiff.mp (hF_compl.symm ▸ hck)).2 hj
  -- Boolean edge indicators on the 5 pairs of Bu: 1={na,nb}, 2={na,p1}, 3={na,p2}, 4={nb,p1}, 5={nb,p2}
  let e1 : Bool := decide (({na, nb} : Blk) ∈ E6 T N)
  let e2 : Bool := decide (({na, p1} : Blk) ∈ E6 T N)
  let e3 : Bool := decide (({na, p2} : Blk) ∈ E6 T N)
  let e4 : Bool := decide (({nb, p1} : Blk) ∈ E6 T N)
  let e5 : Bool := decide (({nb, p2} : Blk) ∈ E6 T N)
  -- Helper: unique N-edge index (0..5) inside Bu for any color i
  let epOf (i : Fin 6) : Fin 6 :=
    if ({na, nb} : Blk) ∈ N i then ⟨1, by omega⟩
    else if ({na, p1} : Blk) ∈ N i then ⟨2, by omega⟩
    else if ({na, p2} : Blk) ∈ N i then ⟨3, by omega⟩
    else if ({nb, p1} : Blk) ∈ N i then ⟨4, by omega⟩
    else if ({nb, p2} : Blk) ∈ N i then ⟨5, by omega⟩
    else ⟨0, by omega⟩
  -- Helper: any color i has at most ONE N i edge inside Bu if it's in F (since |Rj| + |Tj| + |NjBu| + |Fj| = 4 and |Rj| ≥ 1)
  have hno_p12_N : ∀ i : Fin 6, ({p1, p2} : Blk) ∉ N i := fun i h =>
    ((pair_mem_P_iff hT hp12).mp (hN.hpairs i h)) t0 ht0T ⟨hp1t0, hp2t0⟩
  -- Helper: for any color i, an N i edge inside Bu is one of the 5 pairs
  have hN_Bu_five : ∀ i : Fin 6, ∀ z1 ∈ Bu, ∀ z2 ∈ Bu, ({z1, z2} : Blk) ∈ N i →
      ({z1, z2} : Blk) = {na, nb} ∨ ({z1, z2} : Blk) = {na, p1} ∨ ({z1, z2} : Blk) = {na, p2} ∨
      ({z1, z2} : Blk) = {nb, p1} ∨ ({z1, z2} : Blk) = {nb, p2} := by
    intro i z1 hz1 z2 hz2 he
    have hne : z1 ≠ z2 := fun h => by
      have h2 := (mem_filter.mp (hN.hpairs i he)).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
    rw [hBu_eq] at hz1 hz2
    rcases mem_insert.mp hz1 with rfl | h1 <;> rcases mem_insert.mp hz2 with rfl | h2
    · exact absurd rfl hne
    · rcases mem_insert.mp h2 with rfl | h2'; exact Or.inl rfl
      rcases mem_insert.mp h2' with rfl | h2''; exact Or.inr (Or.inl rfl)
      rw [mem_singleton.mp h2'']; exact Or.inr (Or.inr (Or.inl rfl))
    · rcases mem_insert.mp h1 with rfl | h1'; exact Or.inl (pair_comm _ _)
      rcases mem_insert.mp h1' with rfl | h1''; exact Or.inr (Or.inl (pair_comm _ _))
      rw [mem_singleton.mp h1'']; exact Or.inr (Or.inr (Or.inl (pair_comm _ _)))
    · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · rcases mem_insert.mp h2' with rfl | h2''; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        rw [mem_singleton.mp h2'']; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rcases mem_insert.mp h1' with rfl | h1''; exact Or.inr (Or.inr (Or.inr (Or.inl (pair_comm _ _))))
        rw [mem_singleton.mp h1'']; exact Or.inr (Or.inr (Or.inr (Or.inr (pair_comm _ _))))
      · rcases mem_insert.mp h1' with rfl | h1'' <;> rcases mem_insert.mp h2' with rfl | h2''
        · exact absurd rfl hne
        · rw [mem_singleton.mp h2''] at he; exact absurd he (hno_p12_N i)
        · rw [mem_singleton.mp h1''] at he; exact absurd (by rwa [pair_comm] at he) (hno_p12_N i)
        · rw [mem_singleton.mp h1'', mem_singleton.mp h2''] at hne; exact absurd rfl hne
  -- For any color i with AT MOST ONE N i edge inside Bu, incE_z (epOf i) counts whether z has an N i neighbor in Bu!
  have h_one_N_Bu : ∀ i : Fin 6,
      (∀ eA ∈ N i, ∀ eB ∈ N i, eA ⊆ Bu → eB ⊆ Bu → eA = eB) →
      (incE0 (epOf i).val = b2n (decide (∃ z' ∈ Bu, ({na, z'} : Blk) ∈ N i))) ∧
      (incE1 (epOf i).val = b2n (decide (∃ z' ∈ Bu, ({nb, z'} : Blk) ∈ N i))) ∧
      (incE2 (epOf i).val = b2n (decide (∃ z' ∈ Bu, ({p1, z'} : Blk) ∈ N i))) ∧
      (incE3 (epOf i).val = b2n (decide (∃ z' ∈ Bu, ({p2, z'} : Blk) ∈ N i))) := by
    intro i huniq
    have hsub5 : ∀ x y : Pt, x ∈ Bu → y ∈ Bu → ({x, y} : Blk) ⊆ Bu := fun x y hx hy => insert_subset hx (singleton_subset_iff.mpr hy)
    by_cases h1 : ({na, nb} : Blk) ∈ N i
    · have hep : (epOf i).val = 1 := by simp [epOf, h1]
      rw [hep]
      have h0 : ∃ z' ∈ Bu, ({na, z'} : Blk) ∈ N i := ⟨nb, hnbBu, h1⟩
      have h1' : ∃ z' ∈ Bu, ({nb, z'} : Blk) ∈ N i := ⟨na, hnaBu, by rwa [pair_comm]⟩
      have h2 : ¬ ∃ z' ∈ Bu, ({p1, z'} : Blk) ∈ N i := by
        rintro ⟨z', hz', he⟩; have := huniq _ he _ h1 (hsub5 _ _ hp1Bu hz') (hsub5 _ _ hnaBu hnbBu)
        have hin : p1 ∈ ({na, nb} : Blk) := this ▸ mem_insert_self _ _
        rcases mem_insert.mp hin with h' | h'; exact hna_p1 h'.symm; exact hnb_p1 (mem_singleton.mp h').symm
      have h3 : ¬ ∃ z' ∈ Bu, ({p2, z'} : Blk) ∈ N i := by
        rintro ⟨z', hz', he⟩; have := huniq _ he _ h1 (hsub5 _ _ hp2Bu hz') (hsub5 _ _ hnaBu hnbBu)
        have hin : p2 ∈ ({na, nb} : Blk) := this ▸ mem_insert_self _ _
        rcases mem_insert.mp hin with h' | h'; exact hna_p2 h'.symm; exact hnb_p2 (mem_singleton.mp h').symm
      simp [incE0, incE1, incE2, incE3, b2n, h0, h1', h2, h3]
    · by_cases h2 : ({na, p1} : Blk) ∈ N i
      · have hep : (epOf i).val = 2 := by simp [epOf, h1, h2]
        rw [hep]
        have h0 : ∃ z' ∈ Bu, ({na, z'} : Blk) ∈ N i := ⟨p1, hp1Bu, h2⟩
        have h1' : ¬ ∃ z' ∈ Bu, ({nb, z'} : Blk) ∈ N i := by
          rintro ⟨z', hz', he⟩; have := huniq _ he _ h2 (hsub5 _ _ hnbBu hz') (hsub5 _ _ hnaBu hp1Bu)
          have hin : nb ∈ ({na, p1} : Blk) := this ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p1 (mem_singleton.mp h')
        have h2' : ∃ z' ∈ Bu, ({p1, z'} : Blk) ∈ N i := ⟨na, hnaBu, by rwa [pair_comm]⟩
        have h3 : ¬ ∃ z' ∈ Bu, ({p2, z'} : Blk) ∈ N i := by
          rintro ⟨z', hz', he⟩; have := huniq _ he _ h2 (hsub5 _ _ hp2Bu hz') (hsub5 _ _ hnaBu hp1Bu)
          have hin : p2 ∈ ({na, p1} : Blk) := this ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hna_p2 h'.symm; exact hp12 (mem_singleton.mp h').symm
        simp [incE0, incE1, incE2, incE3, b2n, h0, h1', h2', h3]
      · by_cases h3 : ({na, p2} : Blk) ∈ N i
        · have hep : (epOf i).val = 3 := by simp [epOf, h1, h2, h3]
          rw [hep]
          have h0 : ∃ z' ∈ Bu, ({na, z'} : Blk) ∈ N i := ⟨p2, hp2Bu, h3⟩
          have h1' : ¬ ∃ z' ∈ Bu, ({nb, z'} : Blk) ∈ N i := by
            rintro ⟨z', hz', he⟩; have := huniq _ he _ h3 (hsub5 _ _ hnbBu hz') (hsub5 _ _ hnaBu hp2Bu)
            have hin : nb ∈ ({na, p2} : Blk) := this ▸ mem_insert_self _ _
            rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p2 (mem_singleton.mp h')
          have h2' : ¬ ∃ z' ∈ Bu, ({p1, z'} : Blk) ∈ N i := by
            rintro ⟨z', hz', he⟩; have := huniq _ he _ h3 (hsub5 _ _ hp1Bu hz') (hsub5 _ _ hnaBu hp2Bu)
            have hin : p1 ∈ ({na, p2} : Blk) := this ▸ mem_insert_self _ _
            rcases mem_insert.mp hin with h' | h'; exact hna_p1 h'.symm; exact hp12 (mem_singleton.mp h')
          have h3' : ∃ z' ∈ Bu, ({p2, z'} : Blk) ∈ N i := ⟨na, hnaBu, by rwa [pair_comm]⟩
          simp [incE0, incE1, incE2, incE3, b2n, h0, h1', h2', h3']
        · by_cases h4 : ({nb, p1} : Blk) ∈ N i
          · have hep : (epOf i).val = 4 := by simp [epOf, h1, h2, h3, h4]
            rw [hep]
            have h0 : ¬ ∃ z' ∈ Bu, ({na, z'} : Blk) ∈ N i := by
              rintro ⟨z', hz', he⟩; have := huniq _ he _ h4 (hsub5 _ _ hnaBu hz') (hsub5 _ _ hnbBu hp1Bu)
              have hin : na ∈ ({nb, p1} : Blk) := this ▸ mem_insert_self _ _
              rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p1 (mem_singleton.mp h')
            have h1' : ∃ z' ∈ Bu, ({nb, z'} : Blk) ∈ N i := ⟨p1, hp1Bu, h4⟩
            have h2' : ∃ z' ∈ Bu, ({p1, z'} : Blk) ∈ N i := ⟨nb, hnbBu, by rwa [pair_comm]⟩
            have h3' : ¬ ∃ z' ∈ Bu, ({p2, z'} : Blk) ∈ N i := by
              rintro ⟨z', hz', he⟩; have := huniq _ he _ h4 (hsub5 _ _ hp2Bu hz') (hsub5 _ _ hnbBu hp1Bu)
              have hin : p2 ∈ ({nb, p1} : Blk) := this ▸ mem_insert_self _ _
              rcases mem_insert.mp hin with h' | h'; exact hnb_p2 h'.symm; exact hp12 (mem_singleton.mp h').symm
            simp [incE0, incE1, incE2, incE3, b2n, h0, h1', h2', h3']
          · by_cases h5 : ({nb, p2} : Blk) ∈ N i
            · have hep : (epOf i).val = 5 := by simp [epOf, h1, h2, h3, h4, h5]
              rw [hep]
              have h0 : ¬ ∃ z' ∈ Bu, ({na, z'} : Blk) ∈ N i := by
                rintro ⟨z', hz', he⟩; have := huniq _ he _ h5 (hsub5 _ _ hnaBu hz') (hsub5 _ _ hnbBu hp2Bu)
                have hin : na ∈ ({nb, p2} : Blk) := this ▸ mem_insert_self _ _
                rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p2 (mem_singleton.mp h')
              have h1' : ∃ z' ∈ Bu, ({nb, z'} : Blk) ∈ N i := ⟨p2, hp2Bu, h5⟩
              have h2' : ¬ ∃ z' ∈ Bu, ({p1, z'} : Blk) ∈ N i := by
                rintro ⟨z', hz', he⟩; have := huniq _ he _ h5 (hsub5 _ _ hp1Bu hz') (hsub5 _ _ hnbBu hp2Bu)
                have hin : p1 ∈ ({nb, p2} : Blk) := this ▸ mem_insert_self _ _
                rcases mem_insert.mp hin with h' | h'; exact hnb_p1 h'.symm; exact hp12 (mem_singleton.mp h')
              have h3' : ∃ z' ∈ Bu, ({p2, z'} : Blk) ∈ N i := ⟨nb, hnbBu, by rwa [pair_comm]⟩
              simp [incE0, incE1, incE2, incE3, b2n, h0, h1', h2', h3']
            · have hep : (epOf i).val = 0 := by simp [epOf, h1, h2, h3, h4, h5]
              rw [hep]
              have hno : ∀ z ∈ Bu, ¬ ∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i := fun z hz ⟨z', hz', he⟩ => by
                rcases hN_Bu_five i z hz z' hz' he with hm | hm | hm | hm | hm
                · exact h1 (hm ▸ he)
                · exact h2 (hm ▸ he)
                · exact h3 (hm ▸ he)
                · exact h4 (hm ▸ he)
                · exact h5 (hm ▸ he)
              simp [incE0, incE1, incE2, incE3, b2n, hno na hnaBu, hno nb hnbBu, hno p1 hp1Bu, hno p2 hp2Bu]
  -- For any color i and vertex z ∈ Bu, exact 1-of-4 partition: tVerts, nY, nBu, nU, free
  have hz_part : ∀ (i : Fin 6) (z : Pt), z ∈ Bu → ({z, u} : Blk) ∉ N i →
      b2n (decide (z ∈ tVerts c i)) + b2n (decide (∃ w ∈ Y, ({z, w} : Blk) ∈ N i)) +
      b2n (decide (i ∈ freeCols c N z)) + b2n (decide (∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i)) = 1 := by
    intro i z hzBu hnoU
    by_cases ht : z ∈ tVerts c i
    · have hny : ¬ ∃ w ∈ Y, ({z, w} : Blk) ∈ N i := fun ⟨w, _, hzw⟩ => by
        obtain ⟨A, hzA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp ht)
        exact disjoint_left.mp (hN.havoid A {z, w} (hcA.symm ▸ hzw)) hzA (by simp)
      have hnb : ¬ ∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i := fun ⟨z', _, hzz'⟩ => by
        obtain ⟨A, hzA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp ht)
        exact disjoint_left.mp (hN.havoid A {z, z'} (hcA.symm ▸ hzz')) hzA (by simp)
      have hf : i ∉ freeCols c N z := fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_tVerts_iff.mp ht))
      simp [b2n, ht, hny, hf, hnb]
    · by_cases hf : i ∈ freeCols c N z
      · have hny : ¬ ∃ w ∈ Y, ({z, w} : Blk) ∈ N i := fun ⟨w, _, hzw⟩ =>
          (mem_sdiff.mp hf).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{z, w}, hzw, by simp⟩))
        have hnb : ¬ ∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i := fun ⟨z', _, hzz'⟩ =>
          (mem_sdiff.mp hf).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{z, z'}, hzz', by simp⟩))
        simp [b2n, ht, hny, hf, hnb]
      · have hused : i ∈ usedCols c N z := by by_contra h; exact hf (mem_sdiff.mpr ⟨mem_univ _, h⟩)
        have hn : i ∈ nCols N z := by
          rcases mem_union.mp hused with ht' | hn'; exact absurd (mem_tVerts_iff.mpr ht') ht; exact hn'
        obtain ⟨e, heNi, hze⟩ := mem_nCols_iff.mp hn
        obtain ⟨v, _, rfl⟩ := pair_other (mem_filter.mp (hN.hpairs i heNi)).2 hze
        have hvu : v ≠ u := fun h => hnoU (h ▸ heNi)
        by_cases hvY : v ∈ Y
        · have hny : ∃ w ∈ Y, ({z, w} : Blk) ∈ N i := ⟨v, hvY, heNi⟩
          have hnb : ¬ ∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i := fun ⟨z', hz'Bu, hzz'⟩ => by
            have heq : ({z, z'} : Blk) = {z, v} := by
              by_contra hne; exact disjoint_left.mp (hN.hmatch i _ hzz' _ heNi hne) (mem_insert_self _ _) (mem_insert_self _ _)
            have hne' : z' ≠ z := fun h => by
              have h2 := (mem_filter.mp (hN.hpairs i hzz')).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
            have hin : z' ∈ ({z, v} : Blk) := heq ▸ (by simp)
            rcases mem_insert.mp hin with h' | h'; exact hne' h'
            exact (mem_sdiff.mp hz'Bu).2 (mem_insert_of_mem ((mem_singleton.mp h') ▸ hvY))
          simp [b2n, ht, hny, hf, hnb]
        · have hvBu : v ∈ Bu := mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_insert.mp h with rfl | h'; exact hvu rfl; exact hvY h'⟩
          have hnb : ∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i := ⟨v, hvBu, heNi⟩
          have hny : ¬ ∃ w ∈ Y, ({z, w} : Blk) ∈ N i := fun ⟨w, hwY, hzw⟩ => by
            have heq : ({z, w} : Blk) = {z, v} := by
              by_contra hne; exact disjoint_left.mp (hN.hmatch i _ hzw _ heNi hne) (mem_insert_self _ _) (mem_insert_self _ _)
            have hne' : w ≠ z := fun h => by
              have h2 := (mem_filter.mp (hN.hpairs i hzw)).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
            have hin : w ∈ ({z, v} : Blk) := heq ▸ (by simp)
            rcases mem_insert.mp hin with h' | h'; exact hne' h'
            exact hvY ((mem_singleton.mp h') ▸ hwY)
          simp [b2n, ht, hny, hf, hnb]
  -- Every j ∈ F has AT MOST ONE N j edge inside Bu (since ≥ 2 disjoint N j edges in Bu would cover all 4 vertices of Bu, leaving Rj = ∅, contradicting |Rj| ≥ 1!)
  have hF_uniq_NBu : ∀ j ∈ F, ∀ eA ∈ N j, ∀ eB ∈ N j, eA ⊆ Bu → eB ⊆ Bu → eA = eB := by
    intro j hjF eA heA eB heB hABu hBBu
    by_contra hne
    have hdisj := hN.hmatch j eA heA eB heB hne
    have hcard : (eA ∪ eB).card = 4 := by
      rw [card_union_of_disjoint hdisj, (mem_filter.mp (hN.hpairs j heA)).2, (mem_filter.mp (hN.hpairs j heB)).2]
    have hEqBu : eA ∪ eB = Bu := eq_of_subset_of_card_le (union_subset hABu hBBu) (by omega)
    -- Then no vertex in Bu can be matched to Y in N j, so (Rj j).card = 0!
    have hR0 : (Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz; obtain ⟨hzBu, w, hwY, hzw⟩ := mem_filter.mp hz
      have hzin : z ∈ eA ∪ eB := hEqBu.symm ▸ hzBu
      have hnot_eq : ∀ e : Blk, e ⊆ Bu → ({z, w} : Blk) ≠ e := fun e heBu heq =>
        (mem_sdiff.mp (heBu (heq ▸ mem_insert_of_mem (mem_singleton_self w)))).2 (mem_insert_of_mem hwY)
      rcases mem_union.mp hzin with hzA | hzB
      · exact disjoint_left.mp (hN.hmatch j _ hzw _ heA (hnot_eq eA hABu)) (mem_insert_self _ _) hzA
      · exact disjoint_left.mp (hN.hmatch j _ hzw _ heB (hnot_eq eB hBBu)) (mem_insert_self _ _) hzB
    have hct := (dE7_color_types hT hc hpair hN hmin hu7 hjF).2
    change ((Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card = 4 ∧ (Bu ∩ tVerts c j).card = 0) ∨
           ((Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card = 2 ∧ (Bu ∩ tVerts c j).card = 1) ∨
           ((Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card = 1 ∧ (Bu ∩ tVerts c j).card = 0) at hct
    rcases hct with ⟨h4, _⟩ | ⟨h2, _⟩ | ⟨h1, _⟩ <;> omega
  -- Construct FSt for any j ∈ F and verify fStOf j ∈ fStates and okF = true!
  let fStOf (j : Fin 6) : FSt :=
    ⟨decide (na ∈ tVerts c j), decide (nb ∈ tVerts c j), decide (p1 ∈ tVerts c j), decide (p2 ∈ tVerts c j),
     decide (∃ w ∈ Y, ({na, w} : Blk) ∈ N j), decide (∃ w ∈ Y, ({nb, w} : Blk) ∈ N j),
     decide (∃ w ∈ Y, ({p1, w} : Blk) ∈ N j), decide (∃ w ∈ Y, ({p2, w} : Blk) ∈ N j),
     decide (j ∈ freeCols c N na), decide (j ∈ freeCols c N nb),
     decide (j ∈ freeCols c N p1), decide (j ∈ freeCols c N p2), (epOf j).val⟩
  have hfSt_mem : ∀ j ∈ F, fStOf j ∈ fStates := fun j hjF => by
    have hnoU : ∀ z ∈ Bu, ({z, u} : Blk) ∉ N j := fun z _ h =>
      (mem_sdiff.mp hjF).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{z, u}, h, by simp⟩))
    have hinc := h_one_N_Bu j (hF_uniq_NBu j hjF)
    have h0 := hz_part j na hnaBu (hnoU na hnaBu); rw [← hinc.1] at h0
    have h1 := hz_part j nb hnbBu (hnoU nb hnbBu); rw [← hinc.2.1] at h1
    have h2 := hz_part j p1 hp1Bu (hnoU p1 hp1Bu); rw [← hinc.2.2.1] at h2
    have h3 := hz_part j p2 hp2Bu (hnoU p2 hp2Bu); rw [← hinc.2.2.2] at h3
    have hsum_y : b2n (decide (∃ w ∈ Y, ({na, w} : Blk) ∈ N j)) + b2n (decide (∃ w ∈ Y, ({nb, w} : Blk) ∈ N j)) +
        b2n (decide (∃ w ∈ Y, ({p1, w} : Blk) ∈ N j)) + b2n (decide (∃ w ∈ Y, ({p2, w} : Blk) ∈ N j)) =
        (Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card := by
      rw [hBu_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [hnab, hna_p1, hna_p2]),
          sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]
      by_cases p0 : ∃ w ∈ Y, ({na, w} : Blk) ∈ N j <;> by_cases p1' : ∃ w ∈ Y, ({nb, w} : Blk) ∈ N j <;>
      by_cases p2' : ∃ w ∈ Y, ({p1, w} : Blk) ∈ N j <;> by_cases p3' : ∃ w ∈ Y, ({p2, w} : Blk) ∈ N j <;>
      simp [b2n, p0, p1', p2', p3']
    have hsum_t : b2n (decide (na ∈ tVerts c j)) + b2n (decide (nb ∈ tVerts c j)) +
        b2n (decide (p1 ∈ tVerts c j)) + b2n (decide (p2 ∈ tVerts c j)) =
        (Bu ∩ tVerts c j).card := by
      have heq : Bu ∩ tVerts c j = Bu.filter (fun z => z ∈ tVerts c j) := by ext z; simp [mem_inter, mem_filter]
      rw [heq, hBu_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [hnab, hna_p1, hna_p2]),
          sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]
      by_cases q0 : na ∈ tVerts c j <;> by_cases q1 : nb ∈ tVerts c j <;>
      by_cases q2 : p1 ∈ tVerts c j <;> by_cases q3 : p2 ∈ tVerts c j <;>
      simp [b2n, q0, q1, q2, q3]
    have hct := (dE7_color_types hT hc hpair hN hmin hu7 hjF).2
    rw [← hsum_y, ← hsum_t] at hct
    exact fSt_mem_fStates _ _ _ _ _ _ _ _ _ _ _ _ (epOf j) h0 h1 h2 h3 hct
  have hfSt_ok : ∀ j ∈ F, okF e1 e2 e3 e4 e5 (fStOf j) = true := fun j hjF => by
    have hM1 : ∀ x y : Pt, ({x, y} : Blk) ∈ E6 T N → ¬ (j ∈ freeCols c N x ∧ j ∈ freeCols c N y) :=
      fun x y hE ⟨hx, hy⟩ => disjoint_left.mp (min_M1 hN hmin hE) hx hy
    have hM4 : ∀ x y : Pt, y ∈ Bu → ({x, y} : Blk) ∈ E6 T N →
        ¬ ((∃ w ∈ Y, ({x, w} : Blk) ∈ N j) ∧ j ∈ freeCols c N y) := fun x y hyBu hE ⟨⟨w, hwY, hxw⟩, hjy⟩ =>
      min_M4 hN hmin (by omega) (fun h => (mem_sdiff.mp hyBu).2 (by rw [← h]; exact mem_insert_self _ _))
        (mem_filter.mp hwY).2 hE hjF hjy (by rwa [pair_comm])
    have hE_notN : ∀ x y : Pt, ({x, y} : Blk) ∈ E6 T N → ({x, y} : Blk) ∉ N j := fun x y hE hNj =>
      (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨j, mem_univ _, hNj⟩)
    unfold okF
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_decide, decide_eq_false_iff_not, decide_eq_true_eq, fStOf]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hE : ({na, nb} : Blk) ∈ E6 T N
      · right; have hnotN := hE_notN na nb hE
        refine ⟨⟨⟨by dsimp only [epOf]; split_ifs <;> first | exact absurd ‹_› hnotN | simp, ?_⟩, ?_⟩, ?_⟩
        · by_cases hx : j ∈ freeCols c N na; exact Or.inr (fun hy => hM1 na nb hE ⟨hx, hy⟩); exact Or.inl hx
        · by_cases hx : ∃ w ∈ Y, ({na, w} : Blk) ∈ N j; exact Or.inr (fun hy => hM4 na nb hnbBu hE ⟨hx, hy⟩); exact Or.inl hx
        · by_cases hx : ∃ w ∈ Y, ({nb, w} : Blk) ∈ N j; exact Or.inr (fun hy => hM4 nb na hnaBu (by rwa [pair_comm]) ⟨hx, hy⟩); exact Or.inl hx
      · exact Or.inl (by simp [e1, hE])
    · by_cases hE : ({na, p1} : Blk) ∈ E6 T N
      · right; have hnotN := hE_notN na p1 hE
        refine ⟨⟨⟨by dsimp only [epOf]; split_ifs <;> first | exact absurd ‹_› hnotN | simp, ?_⟩, ?_⟩, ?_⟩
        · by_cases hx : j ∈ freeCols c N na; exact Or.inr (fun hy => hM1 na p1 hE ⟨hx, hy⟩); exact Or.inl hx
        · by_cases hx : ∃ w ∈ Y, ({na, w} : Blk) ∈ N j; exact Or.inr (fun hy => hM4 na p1 hp1Bu hE ⟨hx, hy⟩); exact Or.inl hx
        · by_cases hx : ∃ w ∈ Y, ({p1, w} : Blk) ∈ N j; exact Or.inr (fun hy => hM4 p1 na hnaBu (by rwa [pair_comm]) ⟨hx, hy⟩); exact Or.inl hx
      · exact Or.inl (by simp [e2, hE])
    · by_cases hE : ({na, p2} : Blk) ∈ E6 T N
      · right; have hnotN := hE_notN na p2 hE
        refine ⟨⟨⟨by dsimp only [epOf]; split_ifs <;> first | exact absurd ‹_› hnotN | simp, ?_⟩, ?_⟩, ?_⟩
        · by_cases hx : j ∈ freeCols c N na; exact Or.inr (fun hy => hM1 na p2 hE ⟨hx, hy⟩); exact Or.inl hx
        · by_cases hx : ∃ w ∈ Y, ({na, w} : Blk) ∈ N j; exact Or.inr (fun hy => hM4 na p2 hp2Bu hE ⟨hx, hy⟩); exact Or.inl hx
        · by_cases hx : ∃ w ∈ Y, ({p2, w} : Blk) ∈ N j; exact Or.inr (fun hy => hM4 p2 na hnaBu (by rwa [pair_comm]) ⟨hx, hy⟩); exact Or.inl hx
      · exact Or.inl (by simp [e3, hE])
    · by_cases hE : ({nb, p1} : Blk) ∈ E6 T N
      · right; have hnotN := hE_notN nb p1 hE
        refine ⟨⟨⟨by dsimp only [epOf]; split_ifs <;> first | exact absurd ‹_› hnotN | simp, ?_⟩, ?_⟩, ?_⟩
        · by_cases hx : j ∈ freeCols c N nb; exact Or.inr (fun hy => hM1 nb p1 hE ⟨hx, hy⟩); exact Or.inl hx
        · by_cases hx : ∃ w ∈ Y, ({nb, w} : Blk) ∈ N j; exact Or.inr (fun hy => hM4 nb p1 hp1Bu hE ⟨hx, hy⟩); exact Or.inl hx
        · by_cases hx : ∃ w ∈ Y, ({p1, w} : Blk) ∈ N j; exact Or.inr (fun hy => hM4 p1 nb hnbBu (by rwa [pair_comm]) ⟨hx, hy⟩); exact Or.inl hx
      · exact Or.inl (by simp [e4, hE])
    · by_cases hE : ({nb, p2} : Blk) ∈ E6 T N
      · right; have hnotN := hE_notN nb p2 hE
        refine ⟨⟨⟨by dsimp only [epOf]; split_ifs <;> first | exact absurd ‹_› hnotN | simp, ?_⟩, ?_⟩, ?_⟩
        · by_cases hx : j ∈ freeCols c N nb; exact Or.inr (fun hy => hM1 nb p2 hE ⟨hx, hy⟩); exact Or.inl hx
        · by_cases hx : ∃ w ∈ Y, ({nb, w} : Blk) ∈ N j; exact Or.inr (fun hy => hM4 nb p2 hp2Bu hE ⟨hx, hy⟩); exact Or.inl hx
        · by_cases hx : ∃ w ∈ Y, ({p2, w} : Blk) ∈ N j; exact Or.inr (fun hy => hM4 p2 nb hnbBu (by rwa [pair_comm]) ⟨hx, hy⟩); exact Or.inl hx
      · exact Or.inl (by simp [e5, hE])
  -- Build s0 (for c0), s1 (for c1), s2 (for c2)!
  -- For c0: p1, p2 ∈ t0 (color c0), so N c0 avoids p1, p2 and u! Only N c0 edge in Bu is {na, nb}!
  have hc0_onlyN : ∀ eA ∈ N c0, eA ⊆ Bu → eA = {na, nb} := fun eA heA hABu => by
    obtain ⟨z1, hz1⟩ := card_pos.mp (by rw [(mem_filter.mp (hN.hpairs c0 heA)).2]; omega : 0 < eA.card)
    obtain ⟨z2, _, rfl⟩ := pair_other (mem_filter.mp (hN.hpairs c0 heA)).2 hz1
    have hno_p1 : p1 ∉ ({z1, z2} : Blk) := fun h => disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {z1, z2} heA) hp1t0 h
    have hno_p2 : p2 ∉ ({z1, z2} : Blk) := fun h => disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {z1, z2} heA) hp2t0 h
    rcases hN_Bu_five c0 z1 (hABu (by simp)) z2 (hABu (by simp)) heA with hm | hm | hm | hm | hm
    · exact hm
    · exact absurd (hm.symm ▸ mem_insert_of_mem (mem_singleton_self p1)) hno_p1
    · exact absurd (hm.symm ▸ mem_insert_of_mem (mem_singleton_self p2)) hno_p2
    · exact absurd (hm.symm ▸ mem_insert_of_mem (mem_singleton_self p1)) hno_p1
    · exact absurd (hm.symm ▸ mem_insert_of_mem (mem_singleton_self p2)) hno_p2
  have hc0_uniq_NBu : ∀ eA ∈ N c0, ∀ eB ∈ N c0, eA ⊆ Bu → eB ⊆ Bu → eA = eB := fun eA hA eB hB hAB hBB =>
    (hc0_onlyN eA hA hAB).trans (hc0_onlyN eB hB hBB).symm
  let s0_isN : Bool := decide (({na, nb} : Blk) ∈ N c0)
  let s0_cov : Fin 2 := if s0_isN || (decide (na ∈ tVerts c c0) && decide (nb ∈ tVerts c c0)) then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let s0 : CSt :=
    ⟨decide (na ∈ tVerts c c0), decide (nb ∈ tVerts c c0), true, true,
     decide (∃ w ∈ Y, ({na, w} : Blk) ∈ N c0), decide (∃ w ∈ Y, ({nb, w} : Blk) ∈ N c0), false, false,
     decide (c0 ∈ freeCols c N na), decide (c0 ∈ freeCols c N nb), false, false,
     s0_cov.val, s0_isN,
     if (b2n (decide (na ∈ tVerts c c0)) + b2n (decide (nb ∈ tVerts c c0))) == 0 then 0
     else 3 - (b2n (decide (na ∈ tVerts c c0)) + b2n (decide (nb ∈ tVerts c c0)))⟩
  have hs0_mem : s0 ∈ c0States := by
    have hnoU : ∀ z ∈ Bu, ({z, u} : Blk) ∉ N c0 := fun z _ h =>
      disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {z, u} h) hut0 (by simp)
    have hinc := h_one_N_Bu c0 hc0_uniq_NBu
    have hep0 : (if s0_isN then incE0 s0_cov.val else 0) = b2n (decide (∃ z' ∈ Bu, ({na, z'} : Blk) ∈ N c0)) := by
      rw [← hinc.1]; by_cases h : ({na, nb} : Blk) ∈ N c0
      · simp [s0_isN, s0_cov, epOf, h, incE0]
      · have hep_zero : (epOf c0).val = 0 := by
          have hno : ∀ x y : Pt, x ∈ Bu → y ∈ Bu → ({x, y} : Blk) ∉ N c0 := fun x y hx hy he =>
            h ((hc0_onlyN {x, y} he (insert_subset hx (singleton_subset_iff.mpr hy))) ▸ he)
          simp [epOf, hno na nb hnaBu hnbBu, hno na p1 hnaBu hp1Bu, hno na p2 hnaBu hp2Bu, hno nb p1 hnbBu hp1Bu, hno nb p2 hnbBu hp2Bu]
        simp [s0_isN, h, hep_zero, incE0]
    have hep1 : (if s0_isN then incE1 s0_cov.val else 0) = b2n (decide (∃ z' ∈ Bu, ({nb, z'} : Blk) ∈ N c0)) := by
      rw [← hinc.2.1]; by_cases h : ({na, nb} : Blk) ∈ N c0
      · simp [s0_isN, s0_cov, epOf, h, incE1]
      · have hep_zero : (epOf c0).val = 0 := by
          have hno : ∀ x y : Pt, x ∈ Bu → y ∈ Bu → ({x, y} : Blk) ∉ N c0 := fun x y hx hy he =>
            h ((hc0_onlyN {x, y} he (insert_subset hx (singleton_subset_iff.mpr hy))) ▸ he)
          simp [epOf, hno na nb hnaBu hnbBu, hno na p1 hnaBu hp1Bu, hno na p2 hnaBu hp2Bu, hno nb p1 hnbBu hp1Bu, hno nb p2 hnbBu hp2Bu]
        simp [s0_isN, h, hep_zero, incE1]
    have h0 := hz_part c0 na hnaBu (hnoU na hnaBu); rw [← hep0] at h0
    have h1 := hz_part c0 nb hnbBu (hnoU nb hnbBu); rw [← hep1] at h1
    exact c0St_mem_c0States _ _ _ _ _ _ s0_isN s0_cov h0 h1
      (fun h => by simp [s0_cov, h]) (fun h => by simp [s0_cov, h]; split_ifs <;> rfl)
  -- For c0: s0.a ≤ (Y ∩ tVerts c c0).card!
  have hs0_a : s0.a ≤ (Y ∩ tVerts c c0).card := by
    have hmul3 := card_tVerts_mul3 hT hc c0
    have hpart : tVerts c c0 = (Y ∩ tVerts c c0) ∪ (insert u Bu ∩ tVerts c c0) := by
      ext v; simp only [mem_union, mem_inter, mem_insert, Bu, mem_sdiff, mem_univ, true_and]
      by_cases hvY : v ∈ Y <;> by_cases hvu : v = u <;> simp [hvY, hvu]
    have hdisj : Disjoint (Y ∩ tVerts c c0) (insert u Bu ∩ tVerts c c0) := disjoint_left.mpr fun v h1 h2 => by
      have hvY := (mem_inter.mp h1).1
      rcases mem_insert.mp (mem_inter.mp h2).1 with rfl | hvBu
      · exact hu_notY hvY
      · exact (mem_sdiff.mp hvBu).2 (mem_insert_of_mem hvY)
    have hsum : (tVerts c c0).card = (Y ∩ tVerts c c0).card + (insert u Bu ∩ tVerts c c0).card := by
      conv_lhs => rw [hpart]
      exact card_union_of_disjoint hdisj
    have hu_in_t0 : u ∈ tVerts c c0 := mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hut0, rfl⟩)
    have hp1_in_t0 : p1 ∈ tVerts c c0 := mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hp1t0, rfl⟩)
    have hp2_in_t0 : p2 ∈ tVerts c c0 := mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hp2t0, rfl⟩)
    have hcard_uBu : (insert u Bu ∩ tVerts c c0).card = 3 + b2n (decide (na ∈ tVerts c c0)) + b2n (decide (nb ∈ tVerts c c0)) := by
      have heq : insert u Bu ∩ tVerts c c0 = ({u, na, nb, p1, p2} : Blk).filter (fun z => z ∈ tVerts c c0) := by
        rw [hBu_eq]; ext z; simp [mem_inter, mem_filter]
      rw [heq, card_eq_sum_ones, sum_filter,
          sum_insert (by simp [hnau.symm, hnbu.symm, hp1u.symm, hp2u.symm]),
          sum_insert (by simp [hnab, hna_p1, hna_p2]), sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]
      by_cases ha : na ∈ tVerts c c0 <;> by_cases hb : nb ∈ tVerts c c0 <;> simp [b2n, hu_in_t0, hp1_in_t0, hp2_in_t0, ha, hb] <;> omega
    have hk_ge : (if (b2n (decide (na ∈ tVerts c c0)) + b2n (decide (nb ∈ tVerts c c0))) == 0 then 1 else 2) ≤
        (univ.filter fun A : ↑T => c A = c0).card := by
      have ht0_mem : (⟨t0, ht0T⟩ : ↑T) ∈ univ.filter fun A : ↑T => c A = c0 := mem_filter.mpr ⟨mem_univ _, rfl⟩
      by_cases h0 : na ∈ tVerts c c0 ∨ nb ∈ tVerts c c0
      · have hne0 : (b2n (decide (na ∈ tVerts c c0)) + b2n (decide (nb ∈ tVerts c c0)) == 0) = false := by
          rcases h0 with ha | hb <;> [by_cases hb : nb ∈ tVerts c c0; by_cases ha : na ∈ tVerts c c0] <;> simp [b2n, ha, hb]
        rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hex : ∃ A : ↑T, A ≠ ⟨t0, ht0T⟩ ∧ c A = c0 := by
          rcases h0 with ha | hb
          · obtain ⟨A, hA_na, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp ha)
            exact ⟨A, fun h => hna_not_t0 (by rw [h] at hA_na; exact hA_na), hcA⟩
          · obtain ⟨A, hA_nb, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hb)
            exact ⟨A, fun h => hnb_not_t0 (by rw [h] at hA_nb; exact hA_nb), hcA⟩
        obtain ⟨A, hAne, hcA⟩ := hex
        have hsub : ({A, ⟨t0, ht0T⟩} : Finset ↑T) ⊆ univ.filter fun B : ↑T => c B = c0 :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hcA⟩) (singleton_subset_iff.mpr ht0_mem)
        exact (card_pair hAne) ▸ card_le_card hsub
      · push Not at h0
        have hpos : 1 ≤ (univ.filter fun A : ↑T => c A = c0).card := card_pos.mpr ⟨⟨t0, ht0T⟩, ht0_mem⟩
        simp only [b2n, h0.1, h0.2, decide_false, add_zero, beq_self_eq_true, ↓reduceIte]
        exact hpos
    dsimp only [s0]; split_ifs at hk_ge ⊢ <;> omega
  -- For c1 ({u, na} ∈ N c1): only N c1 edges in Bu are {nb, p1} or {nb, p2} (at most one, since both contain nb!)
  have hc1_onlyN : ∀ eA ∈ N c1, eA ⊆ Bu → eA = {nb, p1} ∨ eA = {nb, p2} := fun eA heA hABu => by
    obtain ⟨z1, hz1⟩ := card_pos.mp (by rw [(mem_filter.mp (hN.hpairs c1 heA)).2]; omega : 0 < eA.card)
    obtain ⟨z2, _, rfl⟩ := pair_other (mem_filter.mp (hN.hpairs c1 heA)).2 hz1
    have hno_na : na ∉ ({z1, z2} : Blk) := fun h => by
      have hne : ({z1, z2} : Blk) ≠ {u, na} := fun heq =>
        (mem_sdiff.mp (hABu (heq ▸ mem_insert_self u {na}))).2 (mem_insert_self _ _)
      exact disjoint_left.mp (hN.hmatch c1 _ heA _ hea_N hne) h (mem_insert_of_mem (mem_singleton_self na))
    rcases hN_Bu_five c1 z1 (hABu (by simp)) z2 (hABu (by simp)) heA with hm | hm | hm | hm | hm
    · exact absurd (hm.symm ▸ mem_insert_self na {nb}) hno_na
    · exact absurd (hm.symm ▸ mem_insert_self na {p1}) hno_na
    · exact absurd (hm.symm ▸ mem_insert_self na {p2}) hno_na
    · exact Or.inl hm
    · exact Or.inr hm
  have hc1_uniq_NBu : ∀ eA ∈ N c1, ∀ eB ∈ N c1, eA ⊆ Bu → eB ⊆ Bu → eA = eB := fun eA hA eB hB hAB hBB => by
    by_contra hne
    rcases hc1_onlyN eA hA hAB with rfl | rfl <;> rcases hc1_onlyN eB hB hBB with rfl | rfl
    · exact hne rfl
    · exact disjoint_left.mp (hN.hmatch c1 _ hA _ hB hne) (mem_insert_self nb {p1}) (mem_insert_self nb {p2})
    · exact disjoint_left.mp (hN.hmatch c1 _ hA _ hB hne) (mem_insert_self nb {p2}) (mem_insert_self nb {p1})
    · exact hne rfl
  let s1_isN : Bool := decide (({nb, p1} : Blk) ∈ N c1 ∨ ({nb, p2} : Blk) ∈ N c1)
  let s1_cov : Fin 6 :=
    if ({nb, p1} : Blk) ∈ N c1 then ⟨4, by omega⟩
    else if ({nb, p2} : Blk) ∈ N c1 then ⟨5, by omega⟩
    else if ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p1 ∈ A.1 then ⟨4, by omega⟩
    else if ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p2 ∈ A.1 then ⟨5, by omega⟩
    else ⟨0, by omega⟩
  let s1_b1 := b2n (decide (nb ∈ tVerts c c1))
  let s1_b2 := b2n (decide (p1 ∈ tVerts c c1))
  let s1_b3 := b2n (decide (p2 ∈ tVerts c c1))
  let s1_k0 := max s1_b1 (s1_b2 + s1_b3)
  let s1_k1 := if (decide (nb ∈ tVerts c c1) && decide (p1 ∈ tVerts c c1) && !Nat.beq s1_cov.val 4) then max s1_k0 2 else s1_k0
  let s1_k := if (decide (nb ∈ tVerts c c1) && decide (p2 ∈ tVerts c c1) && !Nat.beq s1_cov.val 5) then max s1_k1 2 else s1_k1
  let s1 : CSt :=
    ⟨false, decide (nb ∈ tVerts c c1), decide (p1 ∈ tVerts c c1), decide (p2 ∈ tVerts c c1),
     false, decide (∃ w ∈ Y, ({nb, w} : Blk) ∈ N c1), decide (∃ w ∈ Y, ({p1, w} : Blk) ∈ N c1), decide (∃ w ∈ Y, ({p2, w} : Blk) ∈ N c1),
     false, decide (c1 ∈ freeCols c N nb), decide (c1 ∈ freeCols c N p1), decide (c1 ∈ freeCols c N p2),
     s1_cov.val, s1_isN, 3 * s1_k - (s1_b1 + s1_b2 + s1_b3)⟩
  have hs1_mem : s1 ∈ c1States := by
    have hnoU : ∀ z ∈ ({nb, p1, p2} : Blk), ({z, u} : Blk) ∉ N c1 := fun z hz h => by
      have hzne : z ≠ na := by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hnab.symm; exact hna_p1.symm; exact hna_p2.symm
      have hene : ({z, u} : Blk) ≠ {u, na} := fun heq => by
        have hin : z ∈ ({u, na} : Blk) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp hin with rfl | h'; simp only [mem_insert, mem_singleton] at hz; rcases hz with h' | h' | h'; exact hnbu h'.symm; exact hp1u h'.symm; exact hp2u h'.symm
        exact hzne (mem_singleton.mp h')
      exact disjoint_left.mp (hN.hmatch c1 _ h _ hea_N hene) (mem_insert_of_mem (mem_singleton_self u)) (mem_insert_self u {na})
    have hinc := h_one_N_Bu c1 hc1_uniq_NBu
    have hno123 : ({na, nb} : Blk) ∉ N c1 ∧ ({na, p1} : Blk) ∉ N c1 ∧ ({na, p2} : Blk) ∉ N c1 := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases hc1_onlyN _ h (insert_subset hnaBu (singleton_subset_iff.mpr hnbBu)) with hm | hm
        · have hin : na ∈ ({nb, p1} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p1 (mem_singleton.mp h')
        · have hin : na ∈ ({nb, p2} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p2 (mem_singleton.mp h')
      · rcases hc1_onlyN _ h (insert_subset hnaBu (singleton_subset_iff.mpr hp1Bu)) with hm | hm
        · have hin : na ∈ ({nb, p1} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p1 (mem_singleton.mp h')
        · have hin : na ∈ ({nb, p2} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p2 (mem_singleton.mp h')
      · rcases hc1_onlyN _ h (insert_subset hnaBu (singleton_subset_iff.mpr hp2Bu)) with hm | hm
        · have hin : na ∈ ({nb, p1} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p1 (mem_singleton.mp h')
        · have hin : na ∈ ({nb, p2} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p2 (mem_singleton.mp h')
    have hep_eq : ∀ (inc : Nat → Nat), (inc = incE1 ∨ inc = incE2 ∨ inc = incE3) →
        (if s1_isN then inc s1_cov.val else 0) = inc (epOf c1).val := fun inc hinc_eq => by
      by_cases h4 : ({nb, p1} : Blk) ∈ N c1
      · simp [s1_isN, s1_cov, epOf, hno123.1, hno123.2.1, hno123.2.2, h4]
      · by_cases h5 : ({nb, p2} : Blk) ∈ N c1
        · simp [s1_isN, s1_cov, epOf, hno123.1, hno123.2.1, hno123.2.2, h4, h5]
        · rcases hinc_eq with rfl | rfl | rfl <;> simp [s1_isN, epOf, hno123.1, hno123.2.1, hno123.2.2, h4, h5, incE1, incE2, incE3]
    have h1 := hz_part c1 nb hnbBu (hnoU nb (by simp)); rw [← hinc.2.1, ← hep_eq incE1 (Or.inl rfl)] at h1
    have h2 := hz_part c1 p1 hp1Bu (hnoU p1 (by simp)); rw [← hinc.2.2.1, ← hep_eq incE2 (Or.inr (Or.inl rfl))] at h2
    have h3 := hz_part c1 p2 hp2Bu (hnoU p2 (by simp)); rw [← hinc.2.2.2, ← hep_eq incE3 (Or.inr (Or.inr rfl))] at h3
    refine c1St_mem_c1States _ _ _ _ _ _ _ _ _ s1_isN s1_cov ?_ h1 h2 h3 ?_ ?_ ?_
    · dsimp only [s1_cov]; split_ifs <;> simp
    · intro h; simp only [s1_isN, decide_eq_true_eq] at h; dsimp only [s1_cov]; rcases h with h4 | h5
      · simp [h4]
      · by_cases h4 : ({nb, p1} : Blk) ∈ N c1 <;> simp [h4, h5]
    · intro hisN hcov4
      simp only [s1_isN, decide_eq_false_iff_not, not_or] at hisN
      simp only [s1_cov, hisN.1, hisN.2, ↓reduceIte] at hcov4
      split_ifs at hcov4 with hA4 hA5
      · obtain ⟨A, hcA, hnbA, hp1A⟩ := hA4
        exact ⟨decide_eq_true (mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨A, hnbA, hcA⟩)),
               decide_eq_true (mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨A, hp1A, hcA⟩))⟩
      · simp at hcov4
    · intro hisN hcov5
      simp only [s1_isN, decide_eq_false_iff_not, not_or] at hisN
      simp only [s1_cov, hisN.1, hisN.2, ↓reduceIte] at hcov5
      split_ifs at hcov5 with hA4 hA5
      · simp at hcov5
      · obtain ⟨A, hcA, hnbA, hp2A⟩ := hA5
        exact ⟨decide_eq_true (mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨A, hnbA, hcA⟩)),
               decide_eq_true (mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨A, hp2A, hcA⟩))⟩
  -- Helper: s1.a ≤ (Y ∩ tVerts c c1).card
  have hs1_a : s1.a ≤ (Y ∩ tVerts c c1).card := by
    have hmul3 := card_tVerts_mul3 hT hc c1
    have hu_not : u ∉ tVerts c c1 := fun h => by
      obtain ⟨A, huA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h)
      exact disjoint_left.mp (hN.havoid A {u, na} (hcA.symm ▸ hea_N)) huA (by simp)
    have hna_not : na ∉ tVerts c c1 := fun h => by
      obtain ⟨A, hnaA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h)
      exact disjoint_left.mp (hN.havoid A {u, na} (hcA.symm ▸ hea_N)) hnaA (by simp)
    have hpart : tVerts c c1 = (Y ∩ tVerts c c1) ∪ (Bu ∩ tVerts c c1) := by
      ext v; simp only [mem_union, mem_inter, Bu, mem_sdiff, mem_univ, true_and, mem_insert]
      constructor
      · intro hv; by_cases hvY : v ∈ Y; exact Or.inl ⟨hvY, hv⟩
        exact Or.inr ⟨fun h => by rcases h with rfl | h'; exact hu_not hv; exact hvY h', hv⟩
      · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
    have hdisj : Disjoint (Y ∩ tVerts c c1) (Bu ∩ tVerts c c1) := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_insert_of_mem (mem_inter.mp h1).1)
    have hsum : (tVerts c c1).card = (Y ∩ tVerts c c1).card + (Bu ∩ tVerts c c1).card := by
      conv_lhs => rw [hpart]
      exact card_union_of_disjoint hdisj
    have hBu_c1 : (Bu ∩ tVerts c c1).card = s1_b1 + s1_b2 + s1_b3 := by
      have heq : Bu ∩ tVerts c c1 = Bu.filter (fun z => z ∈ tVerts c c1) := by ext z; simp [mem_inter, mem_filter]
      rw [heq, hBu_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [hnab, hna_p1, hna_p2]),
          sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]
      by_cases h1 : nb ∈ tVerts c c1 <;> by_cases h2 : p1 ∈ tVerts c c1 <;> by_cases h3 : p2 ∈ tVerts c c1 <;>
      simp [s1_b1, s1_b2, s1_b3, b2n, hna_not, h1, h2, h3]
    set k1 := (univ.filter fun A : ↑T => c A = c1).card
    have hk_b1 : s1_b1 ≤ k1 := by
      by_cases h : nb ∈ tVerts c c1
      · obtain ⟨A, _, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h)
        have hpos : 1 ≤ k1 := card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hcA⟩⟩
        simp [s1_b1, b2n, h, hpos]
      · simp [s1_b1, b2n, h]
    have hk_b23 : s1_b2 + s1_b3 ≤ k1 := by
      by_cases h2 : p1 ∈ tVerts c c1 <;> by_cases h3 : p2 ∈ tVerts c c1
      · obtain ⟨A1, hp1A1, hcA1⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h2)
        obtain ⟨A2, hp2A2, hcA2⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h3)
        have hne : A1 ≠ A2 := fun h => by
          subst h
          have hsub : ({p1, p2} : Blk) ⊆ A1.1 ∩ t0 := insert_subset (mem_inter.mpr ⟨hp1A1, hp1t0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2A2, hp2t0⟩))
          have hne0 : A1.1 ≠ t0 := fun h' => hc01 (show c ⟨t0, ht0T⟩ = c1 by have : A1 = ⟨t0, ht0T⟩ := Subtype.ext h'; rw [← this, hcA1])
          have h1 := Packing.linear hT A1.1 A1.2 t0 ht0T hne0
          have h2' := (card_pair hp12) ▸ card_le_card hsub; omega
        have hsub : ({A1, A2} : Finset ↑T) ⊆ univ.filter fun A : ↑T => c A = c1 :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hcA1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hcA2⟩))
        have hge2 : 2 ≤ k1 := (card_pair hne) ▸ card_le_card hsub
        simp [s1_b2, s1_b3, b2n, h2, h3, hge2]
      · obtain ⟨A1, _, hcA1⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h2)
        have hpos : 1 ≤ k1 := card_pos.mpr ⟨A1, mem_filter.mpr ⟨mem_univ _, hcA1⟩⟩
        simp [s1_b2, s1_b3, b2n, h2, h3, hpos]
      · obtain ⟨A2, _, hcA2⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h3)
        have hpos : 1 ≤ k1 := card_pos.mpr ⟨A2, mem_filter.mpr ⟨mem_univ _, hcA2⟩⟩
        simp [s1_b2, s1_b3, b2n, h2, h3, hpos]
      · simp [s1_b2, s1_b3, b2n, h2, h3]
    have hk_le : s1_k ≤ k1 := by
      have hk0 : s1_k0 ≤ k1 := max_le hk_b1 hk_b23
      have hk1 : s1_k1 ≤ k1 := by
        dsimp only [s1_k1]; split_ifs with h
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at h
          obtain ⟨⟨hnbT, hp1T⟩, hne4⟩ := h
          obtain ⟨A1, hnbA1, hcA1⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hnbT)
          obtain ⟨A2, hp1A2, hcA2⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hp1T)
          have hneA : A1 ≠ A2 := fun heq => by
            subst heq
            have hnoN4 : ({nb, p1} : Blk) ∉ N c1 := fun hN4 => disjoint_left.mp (hN.havoid A1 {nb, p1} (hcA1.symm ▸ hN4)) hnbA1 (by simp)
            have hnoN5 : ({nb, p2} : Blk) ∉ N c1 := fun hN5 => disjoint_left.mp (hN.havoid A1 {nb, p2} (hcA1.symm ▸ hN5)) hnbA1 (by simp)
            have h4 : s1_cov.val = 4 := by
              have hex : ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p1 ∈ A.1 := ⟨A1, hcA1, hnbA1, hp1A2⟩
              simp [s1_cov, hnoN4, hnoN5, hex]
            exact hne4 h4
          have hge2 : 2 ≤ k1 := (card_pair hneA) ▸ card_le_card
            (insert_subset (mem_filter.mpr ⟨mem_univ _, hcA1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hcA2⟩)))
          exact max_le hk0 hge2
        · exact hk0
      dsimp only [s1_k]; split_ifs with h
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at h
        obtain ⟨⟨hnbT, hp2T⟩, hne5⟩ := h
        obtain ⟨A1, hnbA1, hcA1⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hnbT)
        obtain ⟨A2, hp2A2, hcA2⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hp2T)
        have hneA : A1 ≠ A2 := fun heq => by
          subst heq
          have hnoN4 : ({nb, p1} : Blk) ∉ N c1 := fun hN4 => disjoint_left.mp (hN.havoid A1 {nb, p1} (hcA1.symm ▸ hN4)) hnbA1 (by simp)
          have hnoN5 : ({nb, p2} : Blk) ∉ N c1 := fun hN5 => disjoint_left.mp (hN.havoid A1 {nb, p2} (hcA1.symm ▸ hN5)) hnbA1 (by simp)
          have hnoA4 : ¬ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p1 ∈ A.1 := by
            rintro ⟨A, hcA, hnbA, hp1A⟩
            have hAeq : A = A1 := by
              by_contra hne'; exact hc A A1 hne' ⟨nb, mem_inter.mpr ⟨hnbA, hnbA1⟩⟩ (hcA.trans hcA1.symm)
            subst hAeq
            have hsub : ({p1, p2} : Blk) ⊆ A.1 ∩ t0 := insert_subset (mem_inter.mpr ⟨hp1A, hp1t0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2A2, hp2t0⟩))
            have hne0 : A.1 ≠ t0 := fun h' => hc01 (show c ⟨t0, ht0T⟩ = c1 by have : A = ⟨t0, ht0T⟩ := Subtype.ext h'; rw [← this, hcA1])
            have h1 := Packing.linear hT A.1 A.2 t0 ht0T hne0
            have h2' := (card_pair hp12) ▸ card_le_card hsub; omega
          have h5 : s1_cov.val = 5 := by
            have hex : ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p2 ∈ A.1 := ⟨A1, hcA1, hnbA1, hp2A2⟩
            simp [s1_cov, hnoN4, hnoN5, hnoA4, hex]
          exact hne5 h5
        have hge2 : 2 ≤ k1 := (card_pair hneA) ▸ card_le_card
          (insert_subset (mem_filter.mpr ⟨mem_univ _, hcA1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hcA2⟩)))
        exact max_le hk1 hge2
      · exact hk1
    dsimp only [s1]; omega
  -- For c2 ({u, nb} ∈ N c2): exact mirror of c1 with na ↔ nb!
  have hc2_onlyN : ∀ eA ∈ N c2, eA ⊆ Bu → eA = {na, p1} ∨ eA = {na, p2} := fun eA heA hABu => by
    obtain ⟨z1, hz1⟩ := card_pos.mp (by rw [(mem_filter.mp (hN.hpairs c2 heA)).2]; omega : 0 < eA.card)
    obtain ⟨z2, _, rfl⟩ := pair_other (mem_filter.mp (hN.hpairs c2 heA)).2 hz1
    have hno_nb : nb ∉ ({z1, z2} : Blk) := fun h => by
      have hne : ({z1, z2} : Blk) ≠ {u, nb} := fun heq =>
        (mem_sdiff.mp (hABu (heq ▸ mem_insert_self u {nb}))).2 (mem_insert_self _ _)
      exact disjoint_left.mp (hN.hmatch c2 _ heA _ heb_N hne) h (mem_insert_of_mem (mem_singleton_self nb))
    rcases hN_Bu_five c2 z1 (hABu (by simp)) z2 (hABu (by simp)) heA with hm | hm | hm | hm | hm
    · exact absurd (hm.symm ▸ mem_insert_of_mem (mem_singleton_self nb)) hno_nb
    · exact Or.inl hm
    · exact Or.inr hm
    · exact absurd (hm.symm ▸ mem_insert_self nb {p1}) hno_nb
    · exact absurd (hm.symm ▸ mem_insert_self nb {p2}) hno_nb
  have hc2_uniq_NBu : ∀ eA ∈ N c2, ∀ eB ∈ N c2, eA ⊆ Bu → eB ⊆ Bu → eA = eB := fun eA hA eB hB hAB hBB => by
    by_contra hne
    rcases hc2_onlyN eA hA hAB with rfl | rfl <;> rcases hc2_onlyN eB hB hBB with rfl | rfl
    · exact hne rfl
    · exact disjoint_left.mp (hN.hmatch c2 _ hA _ hB hne) (mem_insert_self na {p1}) (mem_insert_self na {p2})
    · exact disjoint_left.mp (hN.hmatch c2 _ hA _ hB hne) (mem_insert_self na {p2}) (mem_insert_self na {p1})
    · exact hne rfl
  let s2_isN : Bool := decide (({na, p1} : Blk) ∈ N c2 ∨ ({na, p2} : Blk) ∈ N c2)
  let s2_cov : Fin 6 :=
    if ({na, p1} : Blk) ∈ N c2 then ⟨2, by omega⟩
    else if ({na, p2} : Blk) ∈ N c2 then ⟨3, by omega⟩
    else if ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p1 ∈ A.1 then ⟨2, by omega⟩
    else if ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p2 ∈ A.1 then ⟨3, by omega⟩
    else ⟨0, by omega⟩
  let s2_b0 := b2n (decide (na ∈ tVerts c c2))
  let s2_b2 := b2n (decide (p1 ∈ tVerts c c2))
  let s2_b3 := b2n (decide (p2 ∈ tVerts c c2))
  let s2_k0 := max s2_b0 (s2_b2 + s2_b3)
  let s2_k1 := if (decide (na ∈ tVerts c c2) && decide (p1 ∈ tVerts c c2) && !Nat.beq s2_cov.val 2) then max s2_k0 2 else s2_k0
  let s2_k := if (decide (na ∈ tVerts c c2) && decide (p2 ∈ tVerts c c2) && !Nat.beq s2_cov.val 3) then max s2_k1 2 else s2_k1
  let s2 : CSt :=
    ⟨decide (na ∈ tVerts c c2), false, decide (p1 ∈ tVerts c c2), decide (p2 ∈ tVerts c c2),
     decide (∃ w ∈ Y, ({na, w} : Blk) ∈ N c2), false, decide (∃ w ∈ Y, ({p1, w} : Blk) ∈ N c2), decide (∃ w ∈ Y, ({p2, w} : Blk) ∈ N c2),
     decide (c2 ∈ freeCols c N na), false, decide (c2 ∈ freeCols c N p1), decide (c2 ∈ freeCols c N p2),
     s2_cov.val, s2_isN, 3 * s2_k - (s2_b0 + s2_b2 + s2_b3)⟩
  have hs2_mem : s2 ∈ c2States := by
    have hnoU : ∀ z ∈ ({na, p1, p2} : Blk), ({z, u} : Blk) ∉ N c2 := fun z hz h => by
      have hzne : z ≠ nb := by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hnab; exact hnb_p1.symm; exact hnb_p2.symm
      have hene : ({z, u} : Blk) ≠ {u, nb} := fun heq => by
        have hin : z ∈ ({u, nb} : Blk) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp hin with rfl | h'; simp only [mem_insert, mem_singleton] at hz; rcases hz with h' | h' | h'; exact hnau h'.symm; exact hp1u h'.symm; exact hp2u h'.symm
        exact hzne (mem_singleton.mp h')
      exact disjoint_left.mp (hN.hmatch c2 _ h _ heb_N hene) (mem_insert_of_mem (mem_singleton_self u)) (mem_insert_self u {nb})
    have hinc := h_one_N_Bu c2 hc2_uniq_NBu
    have hno145 : ({na, nb} : Blk) ∉ N c2 ∧ ({nb, p1} : Blk) ∉ N c2 ∧ ({nb, p2} : Blk) ∉ N c2 := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases hc2_onlyN _ h (insert_subset hnaBu (singleton_subset_iff.mpr hnbBu)) with hm | hm
        · have hin : nb ∈ ({na, p1} : Blk) := hm ▸ mem_insert_of_mem (mem_singleton_self nb)
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p1 (mem_singleton.mp h')
        · have hin : nb ∈ ({na, p2} : Blk) := hm ▸ mem_insert_of_mem (mem_singleton_self nb)
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p2 (mem_singleton.mp h')
      · rcases hc2_onlyN _ h (insert_subset hnbBu (singleton_subset_iff.mpr hp1Bu)) with hm | hm
        · have hin : nb ∈ ({na, p1} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p1 (mem_singleton.mp h')
        · have hin : nb ∈ ({na, p2} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p2 (mem_singleton.mp h')
      · rcases hc2_onlyN _ h (insert_subset hnbBu (singleton_subset_iff.mpr hp2Bu)) with hm | hm
        · have hin : nb ∈ ({na, p1} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p1 (mem_singleton.mp h')
        · have hin : nb ∈ ({na, p2} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p2 (mem_singleton.mp h')
    have hep_eq : ∀ (inc : Nat → Nat), (inc = incE0 ∨ inc = incE2 ∨ inc = incE3) →
        (if s2_isN then inc s2_cov.val else 0) = inc (epOf c2).val := fun inc hinc_eq => by
      by_cases h2 : ({na, p1} : Blk) ∈ N c2
      · simp [s2_isN, s2_cov, epOf, hno145.1, h2]
      · by_cases h3 : ({na, p2} : Blk) ∈ N c2
        · simp [s2_isN, s2_cov, epOf, hno145.1, h2, h3]
        · rcases hinc_eq with rfl | rfl | rfl <;> simp [s2_isN, epOf, hno145.1, hno145.2.1, hno145.2.2, h2, h3, incE0, incE2, incE3]
    have h0 := hz_part c2 na hnaBu (hnoU na (by simp)); rw [← hinc.1, ← hep_eq incE0 (Or.inl rfl)] at h0
    have h2 := hz_part c2 p1 hp1Bu (hnoU p1 (by simp)); rw [← hinc.2.2.1, ← hep_eq incE2 (Or.inr (Or.inl rfl))] at h2
    have h3 := hz_part c2 p2 hp2Bu (hnoU p2 (by simp)); rw [← hinc.2.2.2, ← hep_eq incE3 (Or.inr (Or.inr rfl))] at h3
    refine c2St_mem_c2States _ _ _ _ _ _ _ _ _ s2_isN s2_cov ?_ h0 h2 h3 ?_ ?_ ?_
    · dsimp only [s2_cov]; split_ifs <;> simp
    · intro h; simp only [s2_isN, decide_eq_true_eq] at h; dsimp only [s2_cov]; rcases h with h2' | h3'
      · simp [h2']
      · by_cases h2' : ({na, p1} : Blk) ∈ N c2 <;> simp [h2', h3']
    · intro hisN hcov2
      simp only [s2_isN, decide_eq_false_iff_not, not_or] at hisN
      simp only [s2_cov, hisN.1, hisN.2, ↓reduceIte] at hcov2
      split_ifs at hcov2 with hA2 hA3
      · obtain ⟨A, hcA, hnaA, hp1A⟩ := hA2
        exact ⟨decide_eq_true (mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨A, hnaA, hcA⟩)),
               decide_eq_true (mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨A, hp1A, hcA⟩))⟩
      · simp at hcov2
    · intro hisN hcov3
      simp only [s2_isN, decide_eq_false_iff_not, not_or] at hisN
      simp only [s2_cov, hisN.1, hisN.2, ↓reduceIte] at hcov3
      split_ifs at hcov3 with hA2 hA3
      · simp at hcov3
      · obtain ⟨A, hcA, hnaA, hp2A⟩ := hA3
        exact ⟨decide_eq_true (mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨A, hnaA, hcA⟩)),
               decide_eq_true (mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨A, hp2A, hcA⟩))⟩
  have hs2_a : s2.a ≤ (Y ∩ tVerts c c2).card := by
    have hmul3 := card_tVerts_mul3 hT hc c2
    have hu_not : u ∉ tVerts c c2 := fun h => by
      obtain ⟨A, huA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h)
      exact disjoint_left.mp (hN.havoid A {u, nb} (hcA.symm ▸ heb_N)) huA (by simp)
    have hnb_not : nb ∉ tVerts c c2 := fun h => by
      obtain ⟨A, hnbA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h)
      exact disjoint_left.mp (hN.havoid A {u, nb} (hcA.symm ▸ heb_N)) hnbA (by simp)
    have hpart : tVerts c c2 = (Y ∩ tVerts c c2) ∪ (Bu ∩ tVerts c c2) := by
      ext v; simp only [mem_union, mem_inter, Bu, mem_sdiff, mem_univ, true_and, mem_insert]
      constructor
      · intro hv; by_cases hvY : v ∈ Y; exact Or.inl ⟨hvY, hv⟩
        exact Or.inr ⟨fun h => by rcases h with rfl | h'; exact hu_not hv; exact hvY h', hv⟩
      · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
    have hdisj : Disjoint (Y ∩ tVerts c c2) (Bu ∩ tVerts c c2) := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_insert_of_mem (mem_inter.mp h1).1)
    have hsum : (tVerts c c2).card = (Y ∩ tVerts c c2).card + (Bu ∩ tVerts c c2).card := by
      conv_lhs => rw [hpart]
      exact card_union_of_disjoint hdisj
    have hBu_c2 : (Bu ∩ tVerts c c2).card = s2_b0 + s2_b2 + s2_b3 := by
      have heq : Bu ∩ tVerts c c2 = Bu.filter (fun z => z ∈ tVerts c c2) := by ext z; simp [mem_inter, mem_filter]
      rw [heq, hBu_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [hnab, hna_p1, hna_p2]),
          sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]
      by_cases h0 : na ∈ tVerts c c2 <;> by_cases h2 : p1 ∈ tVerts c c2 <;> by_cases h3 : p2 ∈ tVerts c c2 <;>
      simp [s2_b0, s2_b2, s2_b3, b2n, hnb_not, h0, h2, h3]
    set k2 := (univ.filter fun A : ↑T => c A = c2).card
    have hk_b0 : s2_b0 ≤ k2 := by
      by_cases h : na ∈ tVerts c c2
      · obtain ⟨A, _, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h)
        have hpos : 1 ≤ k2 := card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hcA⟩⟩
        simp [s2_b0, b2n, h, hpos]
      · simp [s2_b0, b2n, h]
    have hk_b23 : s2_b2 + s2_b3 ≤ k2 := by
      by_cases h2 : p1 ∈ tVerts c c2 <;> by_cases h3 : p2 ∈ tVerts c c2
      · obtain ⟨A1, hp1A1, hcA1⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h2)
        obtain ⟨A2, hp2A2, hcA2⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h3)
        have hne : A1 ≠ A2 := fun h => by
          subst h
          have hsub : ({p1, p2} : Blk) ⊆ A1.1 ∩ t0 := insert_subset (mem_inter.mpr ⟨hp1A1, hp1t0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2A2, hp2t0⟩))
          have hne0 : A1.1 ≠ t0 := fun h' => hc02 (show c ⟨t0, ht0T⟩ = c2 by have : A1 = ⟨t0, ht0T⟩ := Subtype.ext h'; rw [← this, hcA1])
          have h1 := Packing.linear hT A1.1 A1.2 t0 ht0T hne0
          have h2' := (card_pair hp12) ▸ card_le_card hsub; omega
        have hge2 : 2 ≤ k2 := (card_pair hne) ▸ card_le_card
          (insert_subset (mem_filter.mpr ⟨mem_univ _, hcA1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hcA2⟩)))
        simp [s2_b2, s2_b3, b2n, h2, h3, hge2]
      · obtain ⟨A1, _, hcA1⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h2)
        have hpos : 1 ≤ k2 := card_pos.mpr ⟨A1, mem_filter.mpr ⟨mem_univ _, hcA1⟩⟩
        simp [s2_b2, s2_b3, b2n, h2, h3, hpos]
      · obtain ⟨A2, _, hcA2⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h3)
        have hpos : 1 ≤ k2 := card_pos.mpr ⟨A2, mem_filter.mpr ⟨mem_univ _, hcA2⟩⟩
        simp [s2_b2, s2_b3, b2n, h2, h3, hpos]
      · simp [s2_b2, s2_b3, b2n, h2, h3]
    have hk_le : s2_k ≤ k2 := by
      have hk0 : s2_k0 ≤ k2 := max_le hk_b0 hk_b23
      have hk1 : s2_k1 ≤ k2 := by
        dsimp only [s2_k1]; split_ifs with h
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at h
          obtain ⟨⟨hnaT, hp1T⟩, hne2⟩ := h
          obtain ⟨A1, hnaA1, hcA1⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hnaT)
          obtain ⟨A2, hp1A2, hcA2⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hp1T)
          have hneA : A1 ≠ A2 := fun heq => by
            subst heq
            have hnoN2 : ({na, p1} : Blk) ∉ N c2 := fun hN2 => disjoint_left.mp (hN.havoid A1 {na, p1} (hcA1.symm ▸ hN2)) hnaA1 (by simp)
            have hnoN3 : ({na, p2} : Blk) ∉ N c2 := fun hN3 => disjoint_left.mp (hN.havoid A1 {na, p2} (hcA1.symm ▸ hN3)) hnaA1 (by simp)
            have h2' : s2_cov.val = 2 := by
              have hex : ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p1 ∈ A.1 := ⟨A1, hcA1, hnaA1, hp1A2⟩
              simp [s2_cov, hnoN2, hnoN3, hex]
            exact hne2 h2'
          have hge2 : 2 ≤ k2 := (card_pair hneA) ▸ card_le_card
            (insert_subset (mem_filter.mpr ⟨mem_univ _, hcA1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hcA2⟩)))
          exact max_le hk0 hge2
        · exact hk0
      dsimp only [s2_k]; split_ifs with h
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at h
        obtain ⟨⟨hnaT, hp2T⟩, hne3⟩ := h
        obtain ⟨A1, hnaA1, hcA1⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hnaT)
        obtain ⟨A2, hp2A2, hcA2⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hp2T)
        have hneA : A1 ≠ A2 := fun heq => by
          subst heq
          have hnoN2 : ({na, p1} : Blk) ∉ N c2 := fun hN2 => disjoint_left.mp (hN.havoid A1 {na, p1} (hcA1.symm ▸ hN2)) hnaA1 (by simp)
          have hnoN3 : ({na, p2} : Blk) ∉ N c2 := fun hN3 => disjoint_left.mp (hN.havoid A1 {na, p2} (hcA1.symm ▸ hN3)) hnaA1 (by simp)
          have hnoA2 : ¬ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p1 ∈ A.1 := by
            rintro ⟨A, hcA, hnaA, hp1A⟩
            have hAeq : A = A1 := by
              by_contra hne'; exact hc A A1 hne' ⟨na, mem_inter.mpr ⟨hnaA, hnaA1⟩⟩ (hcA.trans hcA1.symm)
            subst hAeq
            have hsub : ({p1, p2} : Blk) ⊆ A.1 ∩ t0 := insert_subset (mem_inter.mpr ⟨hp1A, hp1t0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2A2, hp2t0⟩))
            have hne0 : A.1 ≠ t0 := fun h' => hc02 (show c ⟨t0, ht0T⟩ = c2 by have : A = ⟨t0, ht0T⟩ := Subtype.ext h'; rw [← this, hcA1])
            have h1 := Packing.linear hT A.1 A.2 t0 ht0T hne0
            have h2' := (card_pair hp12) ▸ card_le_card hsub; omega
          have h3' : s2_cov.val = 3 := by
            have hex : ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p2 ∈ A.1 := ⟨A1, hcA1, hnaA1, hp2A2⟩
            simp [s2_cov, hnoN2, hnoN3, hnoA2, hex]
          exact hne3 h3'
        have hge2 : 2 ≤ k2 := (card_pair hneA) ▸ card_le_card
          (insert_subset (mem_filter.mpr ⟨mem_univ _, hcA1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hcA2⟩)))
        exact max_le hk1 hge2
      · exact hk1
    dsimp only [s2]; omega
  -- Helper: any non-E6 pair {x, y} among the 5 pairs is EITHER in N i for a unique i, OR in a triple A ∈ T of the unique allowed color (c0 for {na,nb}, c1 for {nb,p1}/{nb,p2}, c2 for {na,p1}/{na,p2})!
  have hno_t_F : ∀ j ∈ F, ∀ x ∈ Bu, ∀ y ∈ Bu, x ≠ y → ¬ ∃ A : ↑T, c A = j ∧ x ∈ A.1 ∧ y ∈ A.1 := by
    rintro j hjF x hx y hy hxy ⟨A, hcA, hxA, hyA⟩
    have h2 : 2 ≤ (Bu ∩ tVerts c j).card := (card_pair hxy) ▸ card_le_card
      (insert_subset (mem_inter.mpr ⟨hx, mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨A, hxA, hcA⟩)⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy, mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨A, hyA, hcA⟩)⟩)))
    have hct := (dE7_color_types hT hc hpair hN hmin hu7 hjF).2
    change ((Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card = 4 ∧ (Bu ∩ tVerts c j).card = 0) ∨
           ((Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card = 2 ∧ (Bu ∩ tVerts c j).card = 1) ∨
           ((Bu.filter fun z => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card = 1 ∧ (Bu ∩ tVerts c j).card = 0) at hct
    rcases hct with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h0⟩ <;> omega
  have hcov_pair1 : ({na, nb} : Blk) ∉ E6 T N →
      ({na, nb} : Blk) ∈ N j0 ∨ ({na, nb} : Blk) ∈ N j1 ∨ ({na, nb} : Blk) ∈ N j2 ∨
      ({na, nb} : Blk) ∈ N c0 ∨ (na ∈ tVerts c c0 ∧ nb ∈ tVerts c c0) := fun hnotE => by
    by_cases hP : ({na, nb} : Blk) ∈ Pairs (complete T)
    · have hU : ({na, nb} : Blk) ∈ U6 N := by by_contra h; exact hnotE (mem_sdiff.mpr ⟨hP, h⟩)
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
      have hi_in : i ∈ ({c0, c1, c2, j0, j1, j2} : Finset (Fin 6)) := huniv_cols ▸ mem_univ i
      simp only [mem_insert, mem_singleton] at hi_in
      rcases hi_in with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
      · exfalso; rcases hc1_onlyN _ hi (insert_subset hnaBu (singleton_subset_iff.mpr hnbBu)) with hm | hm
        · have hin : na ∈ ({nb, p1} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p1 (mem_singleton.mp h')
        · have hin : na ∈ ({nb, p2} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p2 (mem_singleton.mp h')
      · exfalso; rcases hc2_onlyN _ hi (insert_subset hnaBu (singleton_subset_iff.mpr hnbBu)) with hm | hm
        · have hin : nb ∈ ({na, p1} : Blk) := hm ▸ mem_insert_of_mem (mem_singleton_self nb)
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p1 (mem_singleton.mp h')
        · have hin : nb ∈ ({na, p2} : Blk) := hm ▸ mem_insert_of_mem (mem_singleton_self nb)
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p2 (mem_singleton.mp h')
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
    · have hex : ∃ t ∈ T, na ∈ t ∧ nb ∈ t := by
        by_contra hno; push Not at hno; exact hP ((pair_mem_P_iff hT hnab).mpr fun t ht h => hno t ht h.1 h.2)
      obtain ⟨t, htT, hnat, hnbt⟩ := hex
      set ct := c ⟨t, htT⟩
      have hct_in : ct ∈ ({c0, c1, c2, j0, j1, j2} : Finset (Fin 6)) := huniv_cols ▸ mem_univ ct
      simp only [mem_insert, mem_singleton] at hct_in
      rcases hct_in with h | h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨⟨t, htT⟩, hnat, h⟩),
                                              mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨⟨t, htT⟩, hnbt, h⟩)⟩)))
      · exfalso; exact disjoint_left.mp (hN.havoid ⟨t, htT⟩ {u, na} (by change {u, na} ∈ N ct; rw [h]; exact hea_N)) hnat (by simp)
      · exfalso; exact disjoint_left.mp (hN.havoid ⟨t, htT⟩ {u, nb} (by change {u, nb} ∈ N ct; rw [h]; exact heb_N)) hnbt (by simp)
      · exact absurd ⟨⟨t, htT⟩, h, hnat, hnbt⟩ (hno_t_F j0 hj0F na hnaBu nb hnbBu hnab)
      · exact absurd ⟨⟨t, htT⟩, h, hnat, hnbt⟩ (hno_t_F j1 hj1F na hnaBu nb hnbBu hnab)
      · exact absurd ⟨⟨t, htT⟩, h, hnat, hnbt⟩ (hno_t_F j2 hj2F na hnaBu nb hnbBu hnab)
  have hcov_pair_c2 : ∀ p ∈ ({p1, p2} : Blk), ({na, p} : Blk) ∉ E6 T N →
      ({na, p} : Blk) ∈ N j0 ∨ ({na, p} : Blk) ∈ N j1 ∨ ({na, p} : Blk) ∈ N j2 ∨
      ({na, p} : Blk) ∈ N c2 ∨ (∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p ∈ A.1) := fun p hp hnotE => by
    have hpBu : p ∈ Bu := by rcases mem_insert.mp hp with rfl | h'; exact hp1Bu; rw [mem_singleton.mp h']; exact hp2Bu
    have hnap : na ≠ p := by rcases mem_insert.mp hp with rfl | h'; exact hna_p1; rw [mem_singleton.mp h']; exact hna_p2
    have hpt0 : p ∈ t0 := by rcases mem_insert.mp hp with rfl | h'; exact hp1t0; rw [mem_singleton.mp h']; exact hp2t0
    by_cases hP : ({na, p} : Blk) ∈ Pairs (complete T)
    · have hU : ({na, p} : Blk) ∈ U6 N := by by_contra h; exact hnotE (mem_sdiff.mpr ⟨hP, h⟩)
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
      have hi_in : i ∈ ({c0, c1, c2, j0, j1, j2} : Finset (Fin 6)) := huniv_cols ▸ mem_univ i
      simp only [mem_insert, mem_singleton] at hi_in
      rcases hi_in with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {na, p} hi) hpt0 (by simp)
      · exfalso; rcases hc1_onlyN _ hi (insert_subset hnaBu (singleton_subset_iff.mpr hpBu)) with hm | hm
        · have hin : na ∈ ({nb, p1} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p1 (mem_singleton.mp h')
        · have hin : na ∈ ({nb, p2} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p2 (mem_singleton.mp h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
    · have hex : ∃ t ∈ T, na ∈ t ∧ p ∈ t := by
        by_contra hno; push Not at hno; exact hP ((pair_mem_P_iff hT hnap).mpr fun t ht h => hno t ht h.1 h.2)
      obtain ⟨t, htT, hnat, hpt⟩ := hex
      set ct := c ⟨t, htT⟩
      have hct_in : ct ∈ ({c0, c1, c2, j0, j1, j2} : Finset (Fin 6)) := huniv_cols ▸ mem_univ ct
      simp only [mem_insert, mem_singleton] at hct_in
      rcases hct_in with h | h | h | h | h | h
      · exfalso
        have hne : t ≠ t0 := fun heq => hna_not_t0 (heq ▸ hnat)
        exact hc ⟨t, htT⟩ ⟨t0, ht0T⟩ (fun h' => hne (congrArg Subtype.val h')) ⟨p, mem_inter.mpr ⟨hpt, hpt0⟩⟩ h
      · exfalso; exact disjoint_left.mp (hN.havoid ⟨t, htT⟩ {u, na} (by change {u, na} ∈ N ct; rw [h]; exact hea_N)) hnat (by simp)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨t, htT⟩, h, hnat, hpt⟩)))
      · exact absurd ⟨⟨t, htT⟩, h, hnat, hpt⟩ (hno_t_F j0 hj0F na hnaBu p hpBu hnap)
      · exact absurd ⟨⟨t, htT⟩, h, hnat, hpt⟩ (hno_t_F j1 hj1F na hnaBu p hpBu hnap)
      · exact absurd ⟨⟨t, htT⟩, h, hnat, hpt⟩ (hno_t_F j2 hj2F na hnaBu p hpBu hnap)
  have hcov_pair_c1 : ∀ p ∈ ({p1, p2} : Blk), ({nb, p} : Blk) ∉ E6 T N →
      ({nb, p} : Blk) ∈ N j0 ∨ ({nb, p} : Blk) ∈ N j1 ∨ ({nb, p} : Blk) ∈ N j2 ∨
      ({nb, p} : Blk) ∈ N c1 ∨ (∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p ∈ A.1) := fun p hp hnotE => by
    have hpBu : p ∈ Bu := by rcases mem_insert.mp hp with rfl | h'; exact hp1Bu; rw [mem_singleton.mp h']; exact hp2Bu
    have hnbp : nb ≠ p := by rcases mem_insert.mp hp with rfl | h'; exact hnb_p1; rw [mem_singleton.mp h']; exact hnb_p2
    have hpt0 : p ∈ t0 := by rcases mem_insert.mp hp with rfl | h'; exact hp1t0; rw [mem_singleton.mp h']; exact hp2t0
    by_cases hP : ({nb, p} : Blk) ∈ Pairs (complete T)
    · have hU : ({nb, p} : Blk) ∈ U6 N := by by_contra h; exact hnotE (mem_sdiff.mpr ⟨hP, h⟩)
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
      have hi_in : i ∈ ({c0, c1, c2, j0, j1, j2} : Finset (Fin 6)) := huniv_cols ▸ mem_univ i
      simp only [mem_insert, mem_singleton] at hi_in
      rcases hi_in with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {nb, p} hi) hpt0 (by simp)
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
      · exfalso; rcases hc2_onlyN _ hi (insert_subset hnbBu (singleton_subset_iff.mpr hpBu)) with hm | hm
        · have hin : nb ∈ ({na, p1} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p1 (mem_singleton.mp h')
        · have hin : nb ∈ ({na, p2} : Blk) := hm ▸ mem_insert_self _ _
          rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p2 (mem_singleton.mp h')
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
    · have hex : ∃ t ∈ T, nb ∈ t ∧ p ∈ t := by
        by_contra hno; push Not at hno; exact hP ((pair_mem_P_iff hT hnbp).mpr fun t ht h => hno t ht h.1 h.2)
      obtain ⟨t, htT, hnbt, hpt⟩ := hex
      set ct := c ⟨t, htT⟩
      have hct_in : ct ∈ ({c0, c1, c2, j0, j1, j2} : Finset (Fin 6)) := huniv_cols ▸ mem_univ ct
      simp only [mem_insert, mem_singleton] at hct_in
      rcases hct_in with h | h | h | h | h | h
      · exfalso
        have hne : t ≠ t0 := fun heq => hnb_not_t0 (heq ▸ hnbt)
        exact hc ⟨t, htT⟩ ⟨t0, ht0T⟩ (fun h' => hne (congrArg Subtype.val h')) ⟨p, mem_inter.mpr ⟨hpt, hpt0⟩⟩ h
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨t, htT⟩, h, hnbt, hpt⟩)))
      · exfalso; exact disjoint_left.mp (hN.havoid ⟨t, htT⟩ {u, nb} (by change {u, nb} ∈ N ct; rw [h]; exact heb_N)) hnbt (by simp)
      · exact absurd ⟨⟨t, htT⟩, h, hnbt, hpt⟩ (hno_t_F j0 hj0F nb hnbBu p hpBu hnbp)
      · exact absurd ⟨⟨t, htT⟩, h, hnbt, hpt⟩ (hno_t_F j1 hj1F nb hnbBu p hpBu hnbp)
      · exact absurd ⟨⟨t, htT⟩, h, hnbt, hpt⟩ (hno_t_F j2 hj2F nb hnbBu p hpBu hnbp)
  -- Helper: okC for s0, s1, s2!
  have hokC_gen : ∀ (ck : Fin 6) (sk : CSt),
      (sk.f0 = true → ck ∈ freeCols c N na) → (sk.f1 = true → ck ∈ freeCols c N nb) →
      (sk.f2 = true → ck ∈ freeCols c N p1) → (sk.f3 = true → ck ∈ freeCols c N p2) →
      (sk.cov = 1 → ({na, nb} : Blk) ∉ E6 T N) → (sk.cov = 2 → ({na, p1} : Blk) ∉ E6 T N) →
      (sk.cov = 3 → ({na, p2} : Blk) ∉ E6 T N) → (sk.cov = 4 → ({nb, p1} : Blk) ∉ E6 T N) →
      (sk.cov = 5 → ({nb, p2} : Blk) ∉ E6 T N) → okC e1 e2 e3 e4 e5 sk = true := by
    intro ck sk hf0 hf1 hf2 hf3 hc1' hc2' hc3' hc4' hc5'
    unfold okC
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_decide, decide_eq_false_iff_not, decide_eq_true_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hE : ({na, nb} : Blk) ∈ E6 T N
      · right; refine ⟨fun h => hc1' h hE, ?_⟩
        by_cases h0 : sk.f0 = true; exact Or.inr (by cases h1 : sk.f1; rfl; exact absurd (hf1 h1) (disjoint_left.mp (min_M1 hN hmin hE) (hf0 h0))); exact Or.inl (Bool.eq_false_iff.mpr h0)
      · exact Or.inl (by simp [e1, hE])
    · by_cases hE : ({na, p1} : Blk) ∈ E6 T N
      · right; refine ⟨fun h => hc2' h hE, ?_⟩
        by_cases h0 : sk.f0 = true; exact Or.inr (by cases h2 : sk.f2; rfl; exact absurd (hf2 h2) (disjoint_left.mp (min_M1 hN hmin hE) (hf0 h0))); exact Or.inl (Bool.eq_false_iff.mpr h0)
      · exact Or.inl (by simp [e2, hE])
    · by_cases hE : ({na, p2} : Blk) ∈ E6 T N
      · right; refine ⟨fun h => hc3' h hE, ?_⟩
        by_cases h0 : sk.f0 = true; exact Or.inr (by cases h3 : sk.f3; rfl; exact absurd (hf3 h3) (disjoint_left.mp (min_M1 hN hmin hE) (hf0 h0))); exact Or.inl (Bool.eq_false_iff.mpr h0)
      · exact Or.inl (by simp [e3, hE])
    · by_cases hE : ({nb, p1} : Blk) ∈ E6 T N
      · right; refine ⟨fun h => hc4' h hE, ?_⟩
        by_cases h1 : sk.f1 = true; exact Or.inr (by cases h2 : sk.f2; rfl; exact absurd (hf2 h2) (disjoint_left.mp (min_M1 hN hmin hE) (hf1 h1))); exact Or.inl (Bool.eq_false_iff.mpr h1)
      · exact Or.inl (by simp [e4, hE])
    · by_cases hE : ({nb, p2} : Blk) ∈ E6 T N
      · right; refine ⟨fun h => hc5' h hE, ?_⟩
        by_cases h1 : sk.f1 = true; exact Or.inr (by cases h3 : sk.f3; rfl; exact absurd (hf3 h3) (disjoint_left.mp (min_M1 hN hmin hE) (hf1 h1))); exact Or.inl (Bool.eq_false_iff.mpr h1)
      · exact Or.inl (by simp [e5, hE])
  have hs0_ok : okC e1 e2 e3 e4 e5 s0 = true := hokC_gen c0 s0
    (fun h => by simpa [s0] using h) (fun h => by simpa [s0] using h) (fun h => by simp [s0] at h) (fun h => by simp [s0] at h)
    (fun h1 hE => by
      dsimp only [s0, s0_cov] at h1; split_ifs at h1 with h
      · simp only [s0_isN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with hN0 | ⟨haT, hbT⟩
        · exact (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨c0, mem_univ _, hN0⟩)
        · obtain ⟨A1, hnaA1, hcA1⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp haT)
          obtain ⟨A2, hnbA2, hcA2⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hbT)
          have hA1ne : A1 ≠ ⟨t0, ht0T⟩ := fun h' => hna_not_t0 (by rw [h'] at hnaA1; exact hnaA1)
          have hA2ne : A2 ≠ ⟨t0, ht0T⟩ := fun h' => hnb_not_t0 (by rw [h'] at hnbA2; exact hnbA2)
          have hA12 : A1 = A2 := by
            by_contra hne
            have h3 : 3 ≤ (univ.filter fun A : ↑T => c A = c0).card := by
              have hsub : ({A1, A2, ⟨t0, ht0T⟩} : Finset ↑T) ⊆ univ.filter fun A : ↑T => c A = c0 :=
                insert_subset (mem_filter.mpr ⟨mem_univ _, hcA1⟩)
                  (insert_subset (mem_filter.mpr ⟨mem_univ _, hcA2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, rfl⟩)))
              have hc3 : ({A1, A2, ⟨t0, ht0T⟩} : Finset ↑T).card = 3 := by
                rw [card_insert_of_notMem (by simp [hne, hA1ne]), card_pair hA2ne]
              exact hc3 ▸ card_le_card hsub
            have := hpair c0; omega
          exact ((pair_mem_P_iff hT hnab).mp (mem_sdiff.mp hE).1) A1.1 A1.2 ⟨hnaA1, hA12 ▸ hnbA2⟩)
    (fun h => by dsimp only [s0] at h; have := s0_cov.isLt; omega)
    (fun h => by dsimp only [s0] at h; have := s0_cov.isLt; omega)
    (fun h => by dsimp only [s0] at h; have := s0_cov.isLt; omega)
    (fun h => by dsimp only [s0] at h; have := s0_cov.isLt; omega)
  have hs1_ok : okC e1 e2 e3 e4 e5 s1 = true := hokC_gen c1 s1
    (fun h => by simp [s1] at h) (fun h => by simpa [s1] using h) (fun h => by simpa [s1] using h) (fun h => by simpa [s1] using h)
    (fun h => by dsimp only [s1, s1_cov] at h; split_ifs at h <;> simp at h)
    (fun h => by dsimp only [s1, s1_cov] at h; split_ifs at h <;> simp at h)
    (fun h => by dsimp only [s1, s1_cov] at h; split_ifs at h <;> simp at h)
    (fun h hE => by
      dsimp only [s1, s1_cov] at h; split_ifs at h with hN4 hN5 hA4 hA5
      · exact (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨c1, mem_univ _, hN4⟩)
      · simp at h
      · obtain ⟨A, _, hnbA, hp1A⟩ := hA4; exact ((pair_mem_P_iff hT hnb_p1).mp (mem_sdiff.mp hE).1) A.1 A.2 ⟨hnbA, hp1A⟩
      · simp at h)
    (fun h hE => by
      dsimp only [s1, s1_cov] at h; split_ifs at h with hN4 hN5 hA4 hA5
      · simp at h
      · exact (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨c1, mem_univ _, hN5⟩)
      · simp at h
      · obtain ⟨A, _, hnbA, hp2A⟩ := hA5; exact ((pair_mem_P_iff hT hnb_p2).mp (mem_sdiff.mp hE).1) A.1 A.2 ⟨hnbA, hp2A⟩)
  have hs2_ok : okC e1 e2 e3 e4 e5 s2 = true := hokC_gen c2 s2
    (fun h => by simpa [s2] using h) (fun h => by simp [s2] at h) (fun h => by simpa [s2] using h) (fun h => by simpa [s2] using h)
    (fun h => by dsimp only [s2, s2_cov] at h; split_ifs at h <;> simp at h)
    (fun h hE => by
      dsimp only [s2, s2_cov] at h; split_ifs at h with hN2 hN3 hA2 hA3
      · exact (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨c2, mem_univ _, hN2⟩)
      · simp at h
      · obtain ⟨A, _, hnaA, hp1A⟩ := hA2; exact ((pair_mem_P_iff hT hna_p1).mp (mem_sdiff.mp hE).1) A.1 A.2 ⟨hnaA, hp1A⟩
      · simp at h)
    (fun h hE => by
      dsimp only [s2, s2_cov] at h; split_ifs at h with hN2 hN3 hA2 hA3
      · simp at h
      · exact (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨c2, mem_univ _, hN3⟩)
      · simp at h
      · obtain ⟨A, _, hnaA, hp2A⟩ := hA3; exact ((pair_mem_P_iff hT hna_p2).mp (mem_sdiff.mp hE).1) A.1 A.2 ⟨hnaA, hp2A⟩)
    (fun h => by dsimp only [s2, s2_cov] at h; split_ifs at h <;> simp at h)
    (fun h => by dsimp only [s2, s2_cov] at h; split_ifs at h <;> simp at h)
  -- Helper: epOf j = k ↔ pair k ∈ N j (for j ∈ F)
  have hep_iff : ∀ j ∈ F,
      ((epOf j).val = 1 ↔ ({na, nb} : Blk) ∈ N j) ∧
      ((epOf j).val = 2 ↔ ({na, p1} : Blk) ∈ N j) ∧
      ((epOf j).val = 3 ↔ ({na, p2} : Blk) ∈ N j) ∧
      ((epOf j).val = 4 ↔ ({nb, p1} : Blk) ∈ N j) ∧
      ((epOf j).val = 5 ↔ ({nb, p2} : Blk) ∈ N j) := fun j hjF => by
    have hu := hF_uniq_NBu j hjF
    have h12 : ({na, nb} : Blk) ∈ N j → ({na, p1} : Blk) ∉ N j := fun h1 h2 => by
      have := hu _ h1 _ h2 (insert_subset hnaBu (singleton_subset_iff.mpr hnbBu)) (insert_subset hnaBu (singleton_subset_iff.mpr hp1Bu))
      have hin : nb ∈ ({na, p1} : Blk) := this ▸ mem_insert_of_mem (mem_singleton_self nb)
      rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p1 (mem_singleton.mp h')
    have h13 : ({na, nb} : Blk) ∈ N j → ({na, p2} : Blk) ∉ N j := fun h1 h2 => by
      have := hu _ h1 _ h2 (insert_subset hnaBu (singleton_subset_iff.mpr hnbBu)) (insert_subset hnaBu (singleton_subset_iff.mpr hp2Bu))
      have hin : nb ∈ ({na, p2} : Blk) := this ▸ mem_insert_of_mem (mem_singleton_self nb)
      rcases mem_insert.mp hin with h' | h'; exact hnab h'.symm; exact hnb_p2 (mem_singleton.mp h')
    have h14 : ({na, nb} : Blk) ∈ N j → ({nb, p1} : Blk) ∉ N j := fun h1 h2 => by
      have := hu _ h1 _ h2 (insert_subset hnaBu (singleton_subset_iff.mpr hnbBu)) (insert_subset hnbBu (singleton_subset_iff.mpr hp1Bu))
      have hin : na ∈ ({nb, p1} : Blk) := this ▸ mem_insert_self _ _
      rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p1 (mem_singleton.mp h')
    have h15 : ({na, nb} : Blk) ∈ N j → ({nb, p2} : Blk) ∉ N j := fun h1 h2 => by
      have := hu _ h1 _ h2 (insert_subset hnaBu (singleton_subset_iff.mpr hnbBu)) (insert_subset hnbBu (singleton_subset_iff.mpr hp2Bu))
      have hin : na ∈ ({nb, p2} : Blk) := this ▸ mem_insert_self _ _
      rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p2 (mem_singleton.mp h')
    have h23 : ({na, p1} : Blk) ∈ N j → ({na, p2} : Blk) ∉ N j := fun h1 h2 => by
      have := hu _ h1 _ h2 (insert_subset hnaBu (singleton_subset_iff.mpr hp1Bu)) (insert_subset hnaBu (singleton_subset_iff.mpr hp2Bu))
      have hin : p1 ∈ ({na, p2} : Blk) := this ▸ mem_insert_of_mem (mem_singleton_self p1)
      rcases mem_insert.mp hin with h' | h'; exact hna_p1 h'.symm; exact hp12 (mem_singleton.mp h')
    have h24 : ({na, p1} : Blk) ∈ N j → ({nb, p1} : Blk) ∉ N j := fun h1 h2 => by
      have := hu _ h1 _ h2 (insert_subset hnaBu (singleton_subset_iff.mpr hp1Bu)) (insert_subset hnbBu (singleton_subset_iff.mpr hp1Bu))
      have hin : na ∈ ({nb, p1} : Blk) := this ▸ mem_insert_self _ _
      rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p1 (mem_singleton.mp h')
    have h25 : ({na, p1} : Blk) ∈ N j → ({nb, p2} : Blk) ∉ N j := fun h1 h2 => by
      have := hu _ h1 _ h2 (insert_subset hnaBu (singleton_subset_iff.mpr hp1Bu)) (insert_subset hnbBu (singleton_subset_iff.mpr hp2Bu))
      have hin : na ∈ ({nb, p2} : Blk) := this ▸ mem_insert_self _ _
      rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p2 (mem_singleton.mp h')
    have h34 : ({na, p2} : Blk) ∈ N j → ({nb, p1} : Blk) ∉ N j := fun h1 h2 => by
      have := hu _ h1 _ h2 (insert_subset hnaBu (singleton_subset_iff.mpr hp2Bu)) (insert_subset hnbBu (singleton_subset_iff.mpr hp1Bu))
      have hin : na ∈ ({nb, p1} : Blk) := this ▸ mem_insert_self _ _
      rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p1 (mem_singleton.mp h')
    have h35 : ({na, p2} : Blk) ∈ N j → ({nb, p2} : Blk) ∉ N j := fun h1 h2 => by
      have := hu _ h1 _ h2 (insert_subset hnaBu (singleton_subset_iff.mpr hp2Bu)) (insert_subset hnbBu (singleton_subset_iff.mpr hp2Bu))
      have hin : na ∈ ({nb, p2} : Blk) := this ▸ mem_insert_self _ _
      rcases mem_insert.mp hin with h' | h'; exact hnab h'; exact hna_p2 (mem_singleton.mp h')
    have h45 : ({nb, p1} : Blk) ∈ N j → ({nb, p2} : Blk) ∉ N j := fun h1 h2 => by
      have := hu _ h1 _ h2 (insert_subset hnbBu (singleton_subset_iff.mpr hp1Bu)) (insert_subset hnbBu (singleton_subset_iff.mpr hp2Bu))
      have hin : p1 ∈ ({nb, p2} : Blk) := this ▸ mem_insert_of_mem (mem_singleton_self p1)
      rcases mem_insert.mp hin with h' | h'; exact hnb_p1 h'.symm; exact hp12 (mem_singleton.mp h')
    by_cases h1 : ({na, nb} : Blk) ∈ N j
    · simp [epOf, h1, h12 h1, h13 h1, h14 h1, h15 h1]
    · by_cases h2 : ({na, p1} : Blk) ∈ N j
      · simp [epOf, h1, h2, h23 h2, h24 h2, h25 h2]
      · by_cases h3 : ({na, p2} : Blk) ∈ N j
        · simp [epOf, h1, h2, h3, h34 h3, h35 h3]
        · by_cases h4 : ({nb, p1} : Blk) ∈ N j
          · simp [epOf, h1, h2, h3, h4, h45 h4]
          · by_cases h5 : ({nb, p2} : Blk) ∈ N j <;> simp [epOf, h1, h2, h3, h4, h5]
  -- Disjointness of nonzero ep among j0, j1, j2
  have hep_disj : ∀ ja ∈ F, ∀ jb ∈ F, ja ≠ jb → (epOf ja).val = 0 ∨ (epOf ja).val ≠ (epOf jb).val := fun ja hja jb hjb hne => by
    by_cases h0 : (epOf ja).val = 0; exact Or.inl h0
    right; intro heq
    have hlt := (epOf ja).isLt
    have hcases : (epOf ja).val = 1 ∨ (epOf ja).val = 2 ∨ (epOf ja).val = 3 ∨ (epOf ja).val = 4 ∨ (epOf ja).val = 5 := by omega
    rcases hcases with h | h | h | h | h
    · exact disjoint_left.mp (hN.hunique ja jb hne) ((hep_iff ja hja).1.mp h) ((hep_iff jb hjb).1.mp (heq ▸ h))
    · exact disjoint_left.mp (hN.hunique ja jb hne) ((hep_iff ja hja).2.1.mp h) ((hep_iff jb hjb).2.1.mp (heq ▸ h))
    · exact disjoint_left.mp (hN.hunique ja jb hne) ((hep_iff ja hja).2.2.1.mp h) ((hep_iff jb hjb).2.2.1.mp (heq ▸ h))
    · exact disjoint_left.mp (hN.hunique ja jb hne) ((hep_iff ja hja).2.2.2.1.mp h) ((hep_iff jb hjb).2.2.2.1.mp (heq ▸ h))
    · exact disjoint_left.mp (hN.hunique ja jb hne) ((hep_iff ja hja).2.2.2.2.mp h) ((hep_iff jb hjb).2.2.2.2.mp (heq ▸ h))
  -- Coverage equations hcov0, hcov1, hcov2, hn23, hn45!
  let f0 := fStOf j0; let f1 := fStOf j1; let f2 := fStOf j2
  have hcov0 : s0.cov = if (!e1 && !Nat.beq f0.ep 1 && !Nat.beq f1.ep 1 && !Nat.beq f2.ep 1) then 1 else 0 := by
    simp only [beq_eq_decide, e1, f0, f1, f2, fStOf, (hep_iff j0 hj0F).1, (hep_iff j1 hj1F).1, (hep_iff j2 hj2F).1]
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨hnotE, hnj0⟩, hnj1⟩, hnj2⟩ := h
      rcases hcov_pair1 hnotE with h0 | h1 | h2 | hN0 | ⟨ha0, hb0⟩
      · exact absurd h0 hnj0
      · exact absurd h1 hnj1
      · exact absurd h2 hnj2
      · simp [s0, s0_cov, s0_isN, hN0]
      · simp [s0, s0_cov, ha0, hb0]
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_not] at h
      have hno0 : ({na, nb} : Blk) ∉ N c0 ∧ ¬ (na ∈ tVerts c c0 ∧ nb ∈ tVerts c c0) := by
        have hor : ({na, nb} : Blk) ∈ E6 T N ∨ ({na, nb} : Blk) ∈ N j0 ∨ ({na, nb} : Blk) ∈ N j1 ∨ ({na, nb} : Blk) ∈ N j2 := by
          by_cases hE : ({na, nb} : Blk) ∈ E6 T N; exact Or.inl hE
          by_cases h0 : ({na, nb} : Blk) ∈ N j0; exact Or.inr (Or.inl h0)
          by_cases h1 : ({na, nb} : Blk) ∈ N j1; exact Or.inr (Or.inr (Or.inl h1))
          exact Or.inr (Or.inr (Or.inr (h ⟨⟨hE, h0⟩, h1⟩)))
        have hP : ({na, nb} : Blk) ∈ Pairs (complete T) := by
          rcases hor with hE | h0 | h1 | h2
          · exact (mem_sdiff.mp hE).1
          · exact hN.hpairs j0 h0
          · exact hN.hpairs j1 h1
          · exact hN.hpairs j2 h2
        refine ⟨?_, fun ⟨haT, hbT⟩ => ?_⟩
        · rcases hor with hE | h0 | h1 | h2
          · exact fun hN0 => (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨c0, mem_univ _, hN0⟩)
          · exact fun hN0 => disjoint_left.mp (hN.hunique c0 j0 (hdisj_cF c0 (by simp) j0 hj0F)) hN0 h0
          · exact fun hN0 => disjoint_left.mp (hN.hunique c0 j1 (hdisj_cF c0 (by simp) j1 hj1F)) hN0 h1
          · exact fun hN0 => disjoint_left.mp (hN.hunique c0 j2 (hdisj_cF c0 (by simp) j2 hj2F)) hN0 h2
        · obtain ⟨A1, hnaA1, hcA1⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp haT)
          obtain ⟨A2, hnbA2, hcA2⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp hbT)
          have hA1ne : A1 ≠ ⟨t0, ht0T⟩ := fun h' => hna_not_t0 (by rw [h'] at hnaA1; exact hnaA1)
          have hA2ne : A2 ≠ ⟨t0, ht0T⟩ := fun h' => hnb_not_t0 (by rw [h'] at hnbA2; exact hnbA2)
          have hA12 : A1 = A2 := by
            by_contra hne
            have h3 : 3 ≤ (univ.filter fun A : ↑T => c A = c0).card := by
              have hsub : ({A1, A2, ⟨t0, ht0T⟩} : Finset ↑T) ⊆ univ.filter fun A : ↑T => c A = c0 :=
                insert_subset (mem_filter.mpr ⟨mem_univ _, hcA1⟩)
                  (insert_subset (mem_filter.mpr ⟨mem_univ _, hcA2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, rfl⟩)))
              have hc3 : ({A1, A2, ⟨t0, ht0T⟩} : Finset ↑T).card = 3 := by
                rw [card_insert_of_notMem (by simp [hne, hA1ne]), card_pair hA2ne]
              exact hc3 ▸ card_le_card hsub
            have := hpair c0; omega
          exact ((pair_mem_P_iff hT hnab).mp hP) A1.1 A1.2 ⟨hnaA1, hA12 ▸ hnbA2⟩
      simp only [s0, s0_cov, s0_isN, hno0.1, decide_false, Bool.false_or]
      have : (decide (na ∈ tVerts c c0) && decide (nb ∈ tVerts c c0)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact not_and_or.mp hno0.2
      rw [this]; rfl
  have h_not_both_c1 : ¬ ((({nb, p1} : Blk) ∈ N c1 ∨ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p1 ∈ A.1) ∧
                          (({nb, p2} : Blk) ∈ N c1 ∨ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p2 ∈ A.1)) := by
    rintro ⟨h4, h5⟩
    rcases h4 with hN4 | ⟨A1, hcA1, hnbA1, hp1A1⟩ <;> rcases h5 with hN5 | ⟨A2, hcA2, hnbA2, hp2A2⟩
    · have hne : ({nb, p1} : Blk) ≠ {nb, p2} := fun heq => by
        have hin : p1 ∈ ({nb, p2} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self p1)
        rcases mem_insert.mp hin with h' | h'; exact hnb_p1 h'.symm; exact hp12 (mem_singleton.mp h')
      exact disjoint_left.mp (hN.hmatch c1 _ hN4 _ hN5 hne) (mem_insert_self nb {p1}) (mem_insert_self nb {p2})
    · exact disjoint_left.mp (hN.havoid A2 {nb, p1} (hcA2.symm ▸ hN4)) hnbA2 (by simp)
    · exact disjoint_left.mp (hN.havoid A1 {nb, p2} (hcA1.symm ▸ hN5)) hnbA1 (by simp)
    · have hA12 : A1 = A2 := by
        by_contra hne; exact hc A1 A2 hne ⟨nb, mem_inter.mpr ⟨hnbA1, hnbA2⟩⟩ (hcA1.trans hcA2.symm)
      subst hA12
      have hsub : ({p1, p2} : Blk) ⊆ A1.1 ∩ t0 := insert_subset (mem_inter.mpr ⟨hp1A1, hp1t0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2A2, hp2t0⟩))
      have hne0 : A1.1 ≠ t0 := fun h' => hc01 (show c ⟨t0, ht0T⟩ = c1 by have : A1 = ⟨t0, ht0T⟩ := Subtype.ext h'; rw [← this, hcA1])
      have h1 := Packing.linear hT A1.1 A1.2 t0 ht0T hne0
      have h2' := (card_pair hp12) ▸ card_le_card hsub; omega
  have h_not_both_c2 : ¬ ((({na, p1} : Blk) ∈ N c2 ∨ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p1 ∈ A.1) ∧
                          (({na, p2} : Blk) ∈ N c2 ∨ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p2 ∈ A.1)) := by
    rintro ⟨h2, h3⟩
    rcases h2 with hN2 | ⟨A1, hcA1, hnaA1, hp1A1⟩ <;> rcases h3 with hN3 | ⟨A2, hcA2, hnaA2, hp2A2⟩
    · have hne : ({na, p1} : Blk) ≠ {na, p2} := fun heq => by
        have hin : p1 ∈ ({na, p2} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self p1)
        rcases mem_insert.mp hin with h' | h'; exact hna_p1 h'.symm; exact hp12 (mem_singleton.mp h')
      exact disjoint_left.mp (hN.hmatch c2 _ hN2 _ hN3 hne) (mem_insert_self na {p1}) (mem_insert_self na {p2})
    · exact disjoint_left.mp (hN.havoid A2 {na, p1} (hcA2.symm ▸ hN2)) hnaA2 (by simp)
    · exact disjoint_left.mp (hN.havoid A1 {na, p2} (hcA1.symm ▸ hN3)) hnaA1 (by simp)
    · have hA12 : A1 = A2 := by
        by_contra hne; exact hc A1 A2 hne ⟨na, mem_inter.mpr ⟨hnaA1, hnaA2⟩⟩ (hcA1.trans hcA2.symm)
      subst hA12
      have hsub : ({p1, p2} : Blk) ⊆ A1.1 ∩ t0 := insert_subset (mem_inter.mpr ⟨hp1A1, hp1t0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2A2, hp2t0⟩))
      have hne0 : A1.1 ≠ t0 := fun h' => hc02 (show c ⟨t0, ht0T⟩ = c2 by have : A1 = ⟨t0, ht0T⟩ := Subtype.ext h'; rw [← this, hcA1])
      have h1 := Packing.linear hT A1.1 A1.2 t0 ht0T hne0
      have h2' := (card_pair hp12) ▸ card_le_card hsub; omega
  have hrem4_iff : ((!e4 && !Nat.beq f0.ep 4 && !Nat.beq f1.ep 4 && !Nat.beq f2.ep 4) = true) ↔
      (({nb, p1} : Blk) ∈ N c1 ∨ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p1 ∈ A.1) := by
    simp only [beq_eq_decide, e4, f0, f1, f2, fStOf, (hep_iff j0 hj0F).2.2.2.1, (hep_iff j1 hj1F).2.2.2.1, (hep_iff j2 hj2F).2.2.2.1,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨⟨hnotE, h0⟩, h1⟩, h2⟩
      rcases hcov_pair_c1 p1 (by simp) hnotE with h | h | h | hN1 | hA1
      · exact absurd h h0
      · exact absurd h h1
      · exact absurd h h2
      · exact Or.inl hN1
      · exact Or.inr hA1
    · rintro (hN1 | ⟨A, _, hnbA, hp1A⟩)
      · exact ⟨⟨⟨fun hE => (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨c1, mem_univ _, hN1⟩),
                 fun h => disjoint_left.mp (hN.hunique c1 j0 (hdisj_cF c1 (by simp) j0 hj0F)) hN1 h⟩,
                fun h => disjoint_left.mp (hN.hunique c1 j1 (hdisj_cF c1 (by simp) j1 hj1F)) hN1 h⟩,
               fun h => disjoint_left.mp (hN.hunique c1 j2 (hdisj_cF c1 (by simp) j2 hj2F)) hN1 h⟩
      · exact ⟨⟨⟨fun hE => ((pair_mem_P_iff hT hnb_p1).mp (mem_sdiff.mp hE).1) A.1 A.2 ⟨hnbA, hp1A⟩,
                 fun h => ((pair_mem_P_iff hT hnb_p1).mp (hN.hpairs j0 h)) A.1 A.2 ⟨hnbA, hp1A⟩⟩,
                fun h => ((pair_mem_P_iff hT hnb_p1).mp (hN.hpairs j1 h)) A.1 A.2 ⟨hnbA, hp1A⟩⟩,
               fun h => ((pair_mem_P_iff hT hnb_p1).mp (hN.hpairs j2 h)) A.1 A.2 ⟨hnbA, hp1A⟩⟩
  have hrem5_iff : ((!e5 && !Nat.beq f0.ep 5 && !Nat.beq f1.ep 5 && !Nat.beq f2.ep 5) = true) ↔
      (({nb, p2} : Blk) ∈ N c1 ∨ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p2 ∈ A.1) := by
    simp only [beq_eq_decide, e5, f0, f1, f2, fStOf, (hep_iff j0 hj0F).2.2.2.2, (hep_iff j1 hj1F).2.2.2.2, (hep_iff j2 hj2F).2.2.2.2,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨⟨hnotE, h0⟩, h1⟩, h2⟩
      rcases hcov_pair_c1 p2 (by simp) hnotE with h | h | h | hN1 | hA1
      · exact absurd h h0
      · exact absurd h h1
      · exact absurd h h2
      · exact Or.inl hN1
      · exact Or.inr hA1
    · rintro (hN1 | ⟨A, _, hnbA, hp2A⟩)
      · exact ⟨⟨⟨fun hE => (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨c1, mem_univ _, hN1⟩),
                 fun h => disjoint_left.mp (hN.hunique c1 j0 (hdisj_cF c1 (by simp) j0 hj0F)) hN1 h⟩,
                fun h => disjoint_left.mp (hN.hunique c1 j1 (hdisj_cF c1 (by simp) j1 hj1F)) hN1 h⟩,
               fun h => disjoint_left.mp (hN.hunique c1 j2 (hdisj_cF c1 (by simp) j2 hj2F)) hN1 h⟩
      · exact ⟨⟨⟨fun hE => ((pair_mem_P_iff hT hnb_p2).mp (mem_sdiff.mp hE).1) A.1 A.2 ⟨hnbA, hp2A⟩,
                 fun h => ((pair_mem_P_iff hT hnb_p2).mp (hN.hpairs j0 h)) A.1 A.2 ⟨hnbA, hp2A⟩⟩,
                fun h => ((pair_mem_P_iff hT hnb_p2).mp (hN.hpairs j1 h)) A.1 A.2 ⟨hnbA, hp2A⟩⟩,
               fun h => ((pair_mem_P_iff hT hnb_p2).mp (hN.hpairs j2 h)) A.1 A.2 ⟨hnbA, hp2A⟩⟩
  have hrem2_iff : ((!e2 && !Nat.beq f0.ep 2 && !Nat.beq f1.ep 2 && !Nat.beq f2.ep 2) = true) ↔
      (({na, p1} : Blk) ∈ N c2 ∨ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p1 ∈ A.1) := by
    simp only [beq_eq_decide, e2, f0, f1, f2, fStOf, (hep_iff j0 hj0F).2.1, (hep_iff j1 hj1F).2.1, (hep_iff j2 hj2F).2.1,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨⟨hnotE, h0⟩, h1⟩, h2⟩
      rcases hcov_pair_c2 p1 (by simp) hnotE with h | h | h | hN2 | hA2
      · exact absurd h h0
      · exact absurd h h1
      · exact absurd h h2
      · exact Or.inl hN2
      · exact Or.inr hA2
    · rintro (hN2 | ⟨A, _, hnaA, hp1A⟩)
      · exact ⟨⟨⟨fun hE => (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨c2, mem_univ _, hN2⟩),
                 fun h => disjoint_left.mp (hN.hunique c2 j0 (hdisj_cF c2 (by simp) j0 hj0F)) hN2 h⟩,
                fun h => disjoint_left.mp (hN.hunique c2 j1 (hdisj_cF c2 (by simp) j1 hj1F)) hN2 h⟩,
               fun h => disjoint_left.mp (hN.hunique c2 j2 (hdisj_cF c2 (by simp) j2 hj2F)) hN2 h⟩
      · exact ⟨⟨⟨fun hE => ((pair_mem_P_iff hT hna_p1).mp (mem_sdiff.mp hE).1) A.1 A.2 ⟨hnaA, hp1A⟩,
                 fun h => ((pair_mem_P_iff hT hna_p1).mp (hN.hpairs j0 h)) A.1 A.2 ⟨hnaA, hp1A⟩⟩,
                fun h => ((pair_mem_P_iff hT hna_p1).mp (hN.hpairs j1 h)) A.1 A.2 ⟨hnaA, hp1A⟩⟩,
               fun h => ((pair_mem_P_iff hT hna_p1).mp (hN.hpairs j2 h)) A.1 A.2 ⟨hnaA, hp1A⟩⟩
  have hrem3_iff : ((!e3 && !Nat.beq f0.ep 3 && !Nat.beq f1.ep 3 && !Nat.beq f2.ep 3) = true) ↔
      (({na, p2} : Blk) ∈ N c2 ∨ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p2 ∈ A.1) := by
    simp only [beq_eq_decide, e3, f0, f1, f2, fStOf, (hep_iff j0 hj0F).2.2.1, (hep_iff j1 hj1F).2.2.1, (hep_iff j2 hj2F).2.2.1,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨⟨hnotE, h0⟩, h1⟩, h2⟩
      rcases hcov_pair_c2 p2 (by simp) hnotE with h | h | h | hN2 | hA2
      · exact absurd h h0
      · exact absurd h h1
      · exact absurd h h2
      · exact Or.inl hN2
      · exact Or.inr hA2
    · rintro (hN2 | ⟨A, _, hnaA, hp2A⟩)
      · exact ⟨⟨⟨fun hE => (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨c2, mem_univ _, hN2⟩),
                 fun h => disjoint_left.mp (hN.hunique c2 j0 (hdisj_cF c2 (by simp) j0 hj0F)) hN2 h⟩,
                fun h => disjoint_left.mp (hN.hunique c2 j1 (hdisj_cF c2 (by simp) j1 hj1F)) hN2 h⟩,
               fun h => disjoint_left.mp (hN.hunique c2 j2 (hdisj_cF c2 (by simp) j2 hj2F)) hN2 h⟩
      · exact ⟨⟨⟨fun hE => ((pair_mem_P_iff hT hna_p2).mp (mem_sdiff.mp hE).1) A.1 A.2 ⟨hnaA, hp2A⟩,
                 fun h => ((pair_mem_P_iff hT hna_p2).mp (hN.hpairs j0 h)) A.1 A.2 ⟨hnaA, hp2A⟩⟩,
                fun h => ((pair_mem_P_iff hT hna_p2).mp (hN.hpairs j1 h)) A.1 A.2 ⟨hnaA, hp2A⟩⟩,
               fun h => ((pair_mem_P_iff hT hna_p2).mp (hN.hpairs j2 h)) A.1 A.2 ⟨hnaA, hp2A⟩⟩
  have hn45 : (!((!e4 && !Nat.beq f0.ep 4 && !Nat.beq f1.ep 4 && !Nat.beq f2.ep 4) &&
                (!e5 && !Nat.beq f0.ep 5 && !Nat.beq f1.ep 5 && !Nat.beq f2.ep 5))) = true := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]; intro h
    rw [Bool.and_eq_true] at h
    exact h_not_both_c1 ⟨hrem4_iff.mp h.1, hrem5_iff.mp h.2⟩
  have hn23 : (!((!e2 && !Nat.beq f0.ep 2 && !Nat.beq f1.ep 2 && !Nat.beq f2.ep 2) &&
                (!e3 && !Nat.beq f0.ep 3 && !Nat.beq f1.ep 3 && !Nat.beq f2.ep 3))) = true := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]; intro h
    rw [Bool.and_eq_true] at h
    exact h_not_both_c2 ⟨hrem2_iff.mp h.1, hrem3_iff.mp h.2⟩
  have hcov1 : s1.cov = if (!e4 && !Nat.beq f0.ep 4 && !Nat.beq f1.ep 4 && !Nat.beq f2.ep 4) then 4
                        else if (!e5 && !Nat.beq f0.ep 5 && !Nat.beq f1.ep 5 && !Nat.beq f2.ep 5) then 5 else 0 := by
    split_ifs with h4 h5
    · have h4' := hrem4_iff.mp h4; have h5' : ¬ (({nb, p2} : Blk) ∈ N c1 ∨ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p2 ∈ A.1) :=
        fun h => h_not_both_c1 ⟨h4', h⟩
      have h5n : ({nb, p2} : Blk) ∉ N c1 := fun h => h5' (Or.inl h)
      dsimp only [s1, s1_cov]; rcases h4' with hN4 | hA4
      · simp [hN4, h5n]
      · simp [hA4, h5n]
    · have h5' := hrem5_iff.mp h5; have h4' : ¬ (({nb, p1} : Blk) ∈ N c1 ∨ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p1 ∈ A.1) :=
        fun h => h_not_both_c1 ⟨h, h5'⟩
      have h4n : ({nb, p1} : Blk) ∉ N c1 := fun h => h4' (Or.inl h)
      have h4a : ¬ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p1 ∈ A.1 := fun h => h4' (Or.inr h)
      dsimp only [s1, s1_cov]; rcases h5' with hN5 | hA5
      · simp [hN5, h4n, h4a]
      · simp [hA5, h4n, h4a]
    · have h4' : ¬ (({nb, p1} : Blk) ∈ N c1 ∨ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p1 ∈ A.1) := fun h => h4 (hrem4_iff.mpr h)
      have h5' : ¬ (({nb, p2} : Blk) ∈ N c1 ∨ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p2 ∈ A.1) := fun h => h5 (hrem5_iff.mpr h)
      have h4n : ({nb, p1} : Blk) ∉ N c1 := fun h => h4' (Or.inl h)
      have h4a : ¬ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p1 ∈ A.1 := fun h => h4' (Or.inr h)
      have h5n : ({nb, p2} : Blk) ∉ N c1 := fun h => h5' (Or.inl h)
      have h5a : ¬ ∃ A : ↑T, c A = c1 ∧ nb ∈ A.1 ∧ p2 ∈ A.1 := fun h => h5' (Or.inr h)
      dsimp only [s1, s1_cov]; simp [h4n, h4a, h5n, h5a]
  have hcov2 : s2.cov = if (!e2 && !Nat.beq f0.ep 2 && !Nat.beq f1.ep 2 && !Nat.beq f2.ep 2) then 2
                        else if (!e3 && !Nat.beq f0.ep 3 && !Nat.beq f1.ep 3 && !Nat.beq f2.ep 3) then 3 else 0 := by
    split_ifs with h2 h3
    · have h2' := hrem2_iff.mp h2; have h3' : ¬ (({na, p2} : Blk) ∈ N c2 ∨ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p2 ∈ A.1) :=
        fun h => h_not_both_c2 ⟨h2', h⟩
      have h3n : ({na, p2} : Blk) ∉ N c2 := fun h => h3' (Or.inl h)
      dsimp only [s2, s2_cov]; rcases h2' with hN2 | hA2
      · simp [hN2, h3n]
      · simp [hA2, h3n]
    · have h3' := hrem3_iff.mp h3; have h2' : ¬ (({na, p1} : Blk) ∈ N c2 ∨ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p1 ∈ A.1) :=
        fun h => h_not_both_c2 ⟨h, h3'⟩
      have h2n : ({na, p1} : Blk) ∉ N c2 := fun h => h2' (Or.inl h)
      have h2a : ¬ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p1 ∈ A.1 := fun h => h2' (Or.inr h)
      dsimp only [s2, s2_cov]; rcases h3' with hN3 | hA3
      · simp [hN3, h2n, h2a]
      · simp [hA3, h2n, h2a]
    · have h2' : ¬ (({na, p1} : Blk) ∈ N c2 ∨ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p1 ∈ A.1) := fun h => h2 (hrem2_iff.mpr h)
      have h3' : ¬ (({na, p2} : Blk) ∈ N c2 ∨ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p2 ∈ A.1) := fun h => h3 (hrem3_iff.mpr h)
      have h2n : ({na, p1} : Blk) ∉ N c2 := fun h => h2' (Or.inl h)
      have h2a : ¬ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p1 ∈ A.1 := fun h => h2' (Or.inr h)
      have h3n : ({na, p2} : Blk) ∉ N c2 := fun h => h3' (Or.inl h)
      have h3a : ¬ ∃ A : ↑T, c A = c2 ∧ na ∈ A.1 ∧ p2 ∈ A.1 := fun h => h3' (Or.inr h)
      dsimp only [s2, s2_cov]; simp [h2n, h2a, h3n, h3a]
  -- Exact graph identities for dT, degN, dE, eY, r on {na, nb, p1, p2}
  have hdT_eq_sum : ∀ z : Pt, d T z = ∑ i : Fin 6, b2n (decide (z ∈ tVerts c i)) := fun z => by
    rw [← card_tCols hc z, card_eq_sum_ones]
    have h1 : tCols c z = univ.filter fun i => z ∈ tVerts c i := by ext i; simp [mem_tVerts_iff]
    rw [h1, sum_filter]; refine sum_congr rfl fun i _ => ?_; by_cases h : z ∈ tVerts c i <;> simp [b2n, h]
  have hsum6 : ∀ g : Fin 6 → ℕ, ∑ i : Fin 6, g i = g j0 + g j1 + g j2 + g c0 + g c1 + g c2 := fun g => by
    have hne : ∀ a ∈ ({c0, c1, c2} : Finset (Fin 6)), ∀ b ∈ ({j0, j1, j2} : Finset (Fin 6)), a ≠ b :=
      fun a ha b hb => hdisj_cF a ha b (hF_eq ▸ hb)
    have hc_not : c0 ∉ ({c1, c2, j0, j1, j2} : Finset (Fin 6)) := by
      simp [hc01, hc02, hne c0 (by simp) j0 (by simp), hne c0 (by simp) j1 (by simp), hne c0 (by simp) j2 (by simp)]
    have hc1_not : c1 ∉ ({c2, j0, j1, j2} : Finset (Fin 6)) := by
      simp [hc12, hne c1 (by simp) j0 (by simp), hne c1 (by simp) j1 (by simp), hne c1 (by simp) j2 (by simp)]
    have hc2_not : c2 ∉ ({j0, j1, j2} : Finset (Fin 6)) := by
      simp [hne c2 (by simp) j0 (by simp), hne c2 (by simp) j1 (by simp), hne c2 (by simp) j2 (by simp)]
    rw [huniv_cols, sum_insert hc_not, sum_insert hc1_not, sum_insert hc2_not,
        sum_insert (by simp [hj01, hj02]), sum_pair hj12]; omega
  -- Exact dT values
  have hna_not_c1 : na ∉ tVerts c c1 := fun h => by
    obtain ⟨A, hnaA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h)
    exact disjoint_left.mp (hN.havoid A {u, na} (hcA.symm ▸ hea_N)) hnaA (by simp)
  have hnb_not_c2 : nb ∉ tVerts c c2 := fun h => by
    obtain ⟨A, hnbA, hcA⟩ := mem_tCols_iff.mp (mem_tVerts_iff.mp h)
    exact disjoint_left.mp (hN.havoid A {u, nb} (hcA.symm ▸ heb_N)) hnbA (by simp)
  have hdT_na : d T na = b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0 := by
    rw [hdT_eq_sum na, hsum6]; simp [f0, f1, f2, fStOf, s0, s1, s2, hna_not_c1]
  have hdT_nb : d T nb = b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1 := by
    rw [hdT_eq_sum nb, hsum6]; simp [f0, f1, f2, fStOf, s0, s1, s2, hnb_not_c2]
  have hdT_p1 : d T p1 = b2n f0.t2 + b2n f1.t2 + b2n f2.t2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2 := by
    have hp1t : p1 ∈ tVerts c c0 := mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hp1t0, rfl⟩)
    rw [hdT_eq_sum p1, hsum6]; simp [f0, f1, f2, fStOf, s0, s1, s2, hp1t]
  have hdT_p2 : d T p2 = b2n f0.t3 + b2n f1.t3 + b2n f2.t3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3 := by
    have hp2t : p2 ∈ tVerts c c0 := mem_tVerts_iff.mpr (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hp2t0, rfl⟩)
    rw [hdT_eq_sum p2, hsum6]; simp [f0, f1, f2, fStOf, s0, s1, s2, hp2t]
  -- Exact degN values
  have hdegN_split : ∀ (z : Pt), z ∈ Bu → ∀ (i : Fin 6),
      b2n (decide (i ∈ nCols N z)) =
      b2n (decide (({z, u} : Blk) ∈ N i)) + b2n (decide (∃ w ∈ Y, ({z, w} : Blk) ∈ N i)) +
      b2n (decide (∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i)) := fun z hzBu i => by
    by_cases hU : ({z, u} : Blk) ∈ N i
    · have hin : i ∈ nCols N z := mem_nCols_iff.mpr ⟨{z, u}, hU, by simp⟩
      have hny : ¬ ∃ w ∈ Y, ({z, w} : Blk) ∈ N i := fun ⟨w, hwY, hzw⟩ => by
        have heq : ({z, w} : Blk) = {z, u} := by by_contra hne; exact disjoint_left.mp (hN.hmatch i _ hzw _ hU hne) (mem_insert_self _ _) (mem_insert_self _ _)
        have hne' : w ≠ z := fun h => by have h2 := (mem_filter.mp (hN.hpairs i hzw)).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
        have hin' : w ∈ ({z, u} : Blk) := heq ▸ (by simp)
        rcases mem_insert.mp hin' with h' | h'; exact hne' h'; exact hu_notY ((mem_singleton.mp h') ▸ hwY)
      have hnb : ¬ ∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i := fun ⟨z', hz'Bu, hzz'⟩ => by
        have heq : ({z, z'} : Blk) = {z, u} := by by_contra hne; exact disjoint_left.mp (hN.hmatch i _ hzz' _ hU hne) (mem_insert_self _ _) (mem_insert_self _ _)
        have hne' : z' ≠ z := fun h => by have h2 := (mem_filter.mp (hN.hpairs i hzz')).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
        have hin' : z' ∈ ({z, u} : Blk) := heq ▸ (by simp)
        rcases mem_insert.mp hin' with h' | h'; exact hne' h'; exact (mem_sdiff.mp hz'Bu).2 ((mem_singleton.mp h') ▸ mem_insert_self _ _)
      simp [b2n, hin, hU, hny, hnb]
    · by_cases hin : i ∈ nCols N z
      · obtain ⟨e, heNi, hze⟩ := mem_nCols_iff.mp hin
        obtain ⟨v, _, rfl⟩ := pair_other (mem_filter.mp (hN.hpairs i heNi)).2 hze
        have hvu : v ≠ u := fun h => hU (h ▸ heNi)
        by_cases hvY : v ∈ Y
        · have hny : ∃ w ∈ Y, ({z, w} : Blk) ∈ N i := ⟨v, hvY, heNi⟩
          have hnb : ¬ ∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i := fun ⟨z', hz'Bu, hzz'⟩ => by
            have heq : ({z, z'} : Blk) = {z, v} := by by_contra hne; exact disjoint_left.mp (hN.hmatch i _ hzz' _ heNi hne) (mem_insert_self _ _) (mem_insert_self _ _)
            have hne' : z' ≠ z := fun h => by have h2 := (mem_filter.mp (hN.hpairs i hzz')).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
            have hin' : z' ∈ ({z, v} : Blk) := heq ▸ (by simp)
            rcases mem_insert.mp hin' with h' | h'; exact hne' h'; exact (mem_sdiff.mp hz'Bu).2 (mem_insert_of_mem ((mem_singleton.mp h') ▸ hvY))
          simp [b2n, hin, hU, hny, hnb]
        · have hvBu : v ∈ Bu := mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_insert.mp h with rfl | h'; exact hvu rfl; exact hvY h'⟩
          have hnb : ∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i := ⟨v, hvBu, heNi⟩
          have hny : ¬ ∃ w ∈ Y, ({z, w} : Blk) ∈ N i := fun ⟨w, hwY, hzw⟩ => by
            have heq : ({z, w} : Blk) = {z, v} := by by_contra hne; exact disjoint_left.mp (hN.hmatch i _ hzw _ heNi hne) (mem_insert_self _ _) (mem_insert_self _ _)
            have hne' : w ≠ z := fun h => by have h2 := (mem_filter.mp (hN.hpairs i hzw)).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
            have hin' : w ∈ ({z, v} : Blk) := heq ▸ (by simp)
            rcases mem_insert.mp hin' with h' | h'; exact hne' h'; exact hvY ((mem_singleton.mp h') ▸ hwY)
          simp [b2n, hin, hU, hny, hnb]
      · have hny : ¬ ∃ w ∈ Y, ({z, w} : Blk) ∈ N i := fun ⟨w, _, hzw⟩ => hin (mem_nCols_iff.mpr ⟨{z, w}, hzw, by simp⟩)
        have hnb : ¬ ∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i := fun ⟨z', _, hzz'⟩ => hin (mem_nCols_iff.mpr ⟨{z, z'}, hzz', by simp⟩)
        simp [b2n, hin, hU, hny, hnb]
  have hdegN_sum : ∀ z ∈ Bu, degN N z = ∑ i : Fin 6,
      (b2n (decide (({z, u} : Blk) ∈ N i)) + b2n (decide (∃ w ∈ Y, ({z, w} : Blk) ∈ N i)) +
       b2n (decide (∃ z' ∈ Bu, ({z, z'} : Blk) ∈ N i))) := fun z hzBu => by
    rw [← card_nCols hN z, card_eq_sum_ones]
    have h1 : nCols N z = univ.filter fun i => i ∈ nCols N z := by ext i; simp
    rw [h1, sum_filter]; refine sum_congr rfl fun i _ => ?_
    rw [← hdegN_split z hzBu i]; by_cases h : i ∈ nCols N z <;> simp [b2n, h]
  -- Evaluate the U-part, nY-part, nBu-part for na, nb, p1, p2
  have hnoU_F : ∀ j ∈ F, ∀ z ∈ Bu, ({z, u} : Blk) ∉ N j := fun j hjF z _ h =>
    (mem_sdiff.mp hjF).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{z, u}, h, by simp⟩))
  have hnoU_c0 : ∀ z ∈ Bu, ({z, u} : Blk) ∉ N c0 := fun z _ h =>
    disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {z, u} h) hut0 (by simp)
  have hnoU_c1 : ∀ z ∈ ({nb, p1, p2} : Blk), ({z, u} : Blk) ∉ N c1 := fun z hz h => by
    have hzne : z ≠ na := by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hnab.symm; exact hna_p1.symm; exact hna_p2.symm
    have hene : ({z, u} : Blk) ≠ {u, na} := fun heq => by
      have hin : z ∈ ({u, na} : Blk) := heq ▸ mem_insert_self _ _
      rcases mem_insert.mp hin with rfl | h'; simp only [mem_insert, mem_singleton] at hz; rcases hz with h' | h' | h'; exact hnbu h'.symm; exact hp1u h'.symm; exact hp2u h'.symm
      exact hzne (mem_singleton.mp h')
    exact disjoint_left.mp (hN.hmatch c1 _ h _ hea_N hene) (mem_insert_of_mem (mem_singleton_self u)) (mem_insert_self u {na})
  have hnoU_c2 : ∀ z ∈ ({na, p1, p2} : Blk), ({z, u} : Blk) ∉ N c2 := fun z hz h => by
    have hzne : z ≠ nb := by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hnab; exact hnb_p1.symm; exact hnb_p2.symm
    have hene : ({z, u} : Blk) ≠ {u, nb} := fun heq => by
      have hin : z ∈ ({u, nb} : Blk) := heq ▸ mem_insert_self _ _
      rcases mem_insert.mp hin with rfl | h'; simp only [mem_insert, mem_singleton] at hz; rcases hz with h' | h' | h'; exact hnau h'.symm; exact hp1u h'.symm; exact hp2u h'.symm
      exact hzne (mem_singleton.mp h')
    exact disjoint_left.mp (hN.hmatch c2 _ h _ heb_N hene) (mem_insert_of_mem (mem_singleton_self u)) (mem_insert_self u {nb})
  have hnoY_na_c1 : ¬ ∃ w ∈ Y, ({na, w} : Blk) ∈ N c1 := fun ⟨w, hwY, hnw⟩ => by
    have hene : ({na, w} : Blk) ≠ {u, na} := fun heq => by
      have hin : w ∈ ({u, na} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
      rcases mem_insert.mp hin with rfl | h'; exact hu_notY hwY
      exact (mem_sdiff.mp hnaBu).2 (mem_insert_of_mem ((mem_singleton.mp h') ▸ hwY))
    exact disjoint_left.mp (hN.hmatch c1 _ hnw _ hea_N hene) (mem_insert_self na {w}) (mem_insert_of_mem (mem_singleton_self na))
  have hnoY_nb_c2 : ¬ ∃ w ∈ Y, ({nb, w} : Blk) ∈ N c2 := fun ⟨w, hwY, hnw⟩ => by
    have hene : ({nb, w} : Blk) ≠ {u, nb} := fun heq => by
      have hin : w ∈ ({u, nb} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
      rcases mem_insert.mp hin with rfl | h'; exact hu_notY hwY
      exact (mem_sdiff.mp hnbBu).2 (mem_insert_of_mem ((mem_singleton.mp h') ▸ hwY))
    exact disjoint_left.mp (hN.hmatch c2 _ hnw _ heb_N hene) (mem_insert_self nb {w}) (mem_insert_of_mem (mem_singleton_self nb))
  have hnoY_p1_c0 : ¬ ∃ w ∈ Y, ({p1, w} : Blk) ∈ N c0 := fun ⟨w, _, h⟩ => disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {p1, w} h) hp1t0 (by simp)
  have hnoY_p2_c0 : ¬ ∃ w ∈ Y, ({p2, w} : Blk) ∈ N c0 := fun ⟨w, _, h⟩ => disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {p2, w} h) hp2t0 (by simp)
  have hnoB_na_c1 : ¬ ∃ z' ∈ Bu, ({na, z'} : Blk) ∈ N c1 := fun ⟨z', hz'Bu, hnz⟩ => by
    have hene : ({na, z'} : Blk) ≠ {u, na} := fun heq =>
      (mem_sdiff.mp (insert_subset hnaBu (singleton_subset_iff.mpr hz'Bu) (heq ▸ mem_insert_self u {na}))).2 (mem_insert_self _ _)
    exact disjoint_left.mp (hN.hmatch c1 _ hnz _ hea_N hene) (mem_insert_self na {z'}) (mem_insert_of_mem (mem_singleton_self na))
  have hnoB_nb_c2 : ¬ ∃ z' ∈ Bu, ({nb, z'} : Blk) ∈ N c2 := fun ⟨z', hz'Bu, hnz⟩ => by
    have hene : ({nb, z'} : Blk) ≠ {u, nb} := fun heq =>
      (mem_sdiff.mp (insert_subset hnbBu (singleton_subset_iff.mpr hz'Bu) (heq ▸ mem_insert_self u {nb}))).2 (mem_insert_self _ _)
    exact disjoint_left.mp (hN.hmatch c2 _ hnz _ heb_N hene) (mem_insert_self nb {z'}) (mem_insert_of_mem (mem_singleton_self nb))
  have hnoB_p1_c0 : ¬ ∃ z' ∈ Bu, ({p1, z'} : Blk) ∈ N c0 := fun ⟨z', _, h⟩ => disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {p1, z'} h) hp1t0 (by simp)
  have hnoB_p2_c0 : ¬ ∃ z' ∈ Bu, ({p2, z'} : Blk) ∈ N c0 := fun ⟨z', _, h⟩ => disjoint_left.mp (hN.havoid ⟨t0, ht0T⟩ {p2, z'} h) hp2t0 (by simp)
  -- Express (if s_k.isN then incE_z s_k.cov else 0) = b2n (∃ z' ∈ Bu, {z, z'} ∈ N c_k) for each (k, z)
  have hinc_j0 := h_one_N_Bu j0 (hF_uniq_NBu j0 hj0F)
  have hinc_j1 := h_one_N_Bu j1 (hF_uniq_NBu j1 hj1F)
  have hinc_j2 := h_one_N_Bu j2 (hF_uniq_NBu j2 hj2F)
  have hinc_c0 := h_one_N_Bu c0 hc0_uniq_NBu
  have hinc_c1 := h_one_N_Bu c1 hc1_uniq_NBu
  have hinc_c2 := h_one_N_Bu c2 hc2_uniq_NBu
  have hs0_inc : (if s0.isN then incE0 s0.cov else 0) = b2n (decide (∃ z' ∈ Bu, ({na, z'} : Blk) ∈ N c0)) ∧
      (if s0.isN then incE1 s0.cov else 0) = b2n (decide (∃ z' ∈ Bu, ({nb, z'} : Blk) ∈ N c0)) ∧
      (if s0.isN then incE2 s0.cov else 0) = 0 ∧ (if s0.isN then incE3 s0.cov else 0) = 0 := by
    have he01 : ∀ inc : Nat → Nat, (inc = incE0 ∨ inc = incE1) →
        (if s0.isN then inc s0.cov else 0) = inc (epOf c0).val := fun inc h => by
      by_cases h1 : ({na, nb} : Blk) ∈ N c0
      · simp [s0, s0_isN, s0_cov, epOf, h1]
      · have hep0 : (epOf c0).val = 0 := by
          have hno : ∀ x y : Pt, x ∈ Bu → y ∈ Bu → ({x, y} : Blk) ∉ N c0 := fun x y hx hy he =>
            h1 ((hc0_onlyN {x, y} he (insert_subset hx (singleton_subset_iff.mpr hy))) ▸ he)
          simp [epOf, hno na nb hnaBu hnbBu, hno na p1 hnaBu hp1Bu, hno na p2 hnaBu hp2Bu, hno nb p1 hnbBu hp1Bu, hno nb p2 hnbBu hp2Bu]
        rcases h with rfl | rfl <;> simp [s0, s0_isN, h1, hep0, incE0, incE1]
    refine ⟨(he01 incE0 (Or.inl rfl)).trans hinc_c0.1, (he01 incE1 (Or.inr rfl)).trans hinc_c0.2.1, ?_, ?_⟩
    · dsimp only [s0, s0_cov]; split_ifs <;> rfl
    · dsimp only [s0, s0_cov]; split_ifs <;> rfl
  have hs1_inc : (if s1.isN then incE0 s1.cov else 0) = 0 ∧
      (if s1.isN then incE1 s1.cov else 0) = b2n (decide (∃ z' ∈ Bu, ({nb, z'} : Blk) ∈ N c1)) ∧
      (if s1.isN then incE2 s1.cov else 0) = b2n (decide (∃ z' ∈ Bu, ({p1, z'} : Blk) ∈ N c1)) ∧
      (if s1.isN then incE3 s1.cov else 0) = b2n (decide (∃ z' ∈ Bu, ({p2, z'} : Blk) ∈ N c1)) := by
    have hno123 : ({na, nb} : Blk) ∉ N c1 ∧ ({na, p1} : Blk) ∉ N c1 ∧ ({na, p2} : Blk) ∉ N c1 := by
      refine ⟨fun h => hnoB_na_c1 ⟨nb, hnbBu, h⟩, fun h => hnoB_na_c1 ⟨p1, hp1Bu, h⟩, fun h => hnoB_na_c1 ⟨p2, hp2Bu, h⟩⟩
    have he123 : ∀ inc : Nat → Nat, (inc = incE1 ∨ inc = incE2 ∨ inc = incE3) →
        (if s1.isN then inc s1.cov else 0) = inc (epOf c1).val := fun inc h => by
      by_cases h4 : ({nb, p1} : Blk) ∈ N c1
      · simp [s1, s1_isN, s1_cov, epOf, hno123.1, hno123.2.1, hno123.2.2, h4]
      · by_cases h5 : ({nb, p2} : Blk) ∈ N c1
        · simp [s1, s1_isN, s1_cov, epOf, hno123.1, hno123.2.1, hno123.2.2, h4, h5]
        · rcases h with rfl | rfl | rfl <;> simp [s1, s1_isN, epOf, hno123.1, hno123.2.1, hno123.2.2, h4, h5, incE1, incE2, incE3]
    refine ⟨?_, (he123 incE1 (Or.inl rfl)).trans hinc_c1.2.1, (he123 incE2 (Or.inr (Or.inl rfl))).trans hinc_c1.2.2.1,
            (he123 incE3 (Or.inr (Or.inr rfl))).trans hinc_c1.2.2.2⟩
    dsimp only [s1, s1_cov]; split_ifs <;> rfl
  have hs2_inc : (if s2.isN then incE0 s2.cov else 0) = b2n (decide (∃ z' ∈ Bu, ({na, z'} : Blk) ∈ N c2)) ∧
      (if s2.isN then incE1 s2.cov else 0) = 0 ∧
      (if s2.isN then incE2 s2.cov else 0) = b2n (decide (∃ z' ∈ Bu, ({p1, z'} : Blk) ∈ N c2)) ∧
      (if s2.isN then incE3 s2.cov else 0) = b2n (decide (∃ z' ∈ Bu, ({p2, z'} : Blk) ∈ N c2)) := by
    have hno145 : ({na, nb} : Blk) ∉ N c2 ∧ ({nb, p1} : Blk) ∉ N c2 ∧ ({nb, p2} : Blk) ∉ N c2 := by
      refine ⟨fun h => hnoB_nb_c2 ⟨na, hnaBu, by rwa [pair_comm]⟩, fun h => hnoB_nb_c2 ⟨p1, hp1Bu, h⟩, fun h => hnoB_nb_c2 ⟨p2, hp2Bu, h⟩⟩
    have he023 : ∀ inc : Nat → Nat, (inc = incE0 ∨ inc = incE2 ∨ inc = incE3) →
        (if s2.isN then inc s2.cov else 0) = inc (epOf c2).val := fun inc h => by
      by_cases h2 : ({na, p1} : Blk) ∈ N c2
      · simp [s2, s2_isN, s2_cov, epOf, hno145.1, h2]
      · by_cases h3 : ({na, p2} : Blk) ∈ N c2
        · simp [s2, s2_isN, s2_cov, epOf, hno145.1, h2, h3]
        · rcases h with rfl | rfl | rfl <;> simp [s2, s2_isN, epOf, hno145.1, hno145.2.1, hno145.2.2, h2, h3, incE0, incE2, incE3]
    refine ⟨(he023 incE0 (Or.inl rfl)).trans hinc_c2.1, ?_, (he023 incE2 (Or.inr (Or.inl rfl))).trans hinc_c2.2.2.1,
            (he023 incE3 (Or.inr (Or.inr rfl))).trans hinc_c2.2.2.2⟩
    dsimp only [s2, s2_cov]; split_ifs <;> rfl
  -- Now prove exact degN formulas for na, nb, p1, p2!
  have hdegN_na : degN N na = 1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
      incE0 f0.ep + incE0 f1.ep + incE0 f2.ep + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0) := by
    rw [hdegN_sum na hnaBu, hsum6]
    have haU : ({na, u} : Blk) ∈ N c1 := by rw [pair_comm]; exact hea_N
    rw [hs0_inc.1, hs1_inc.1, hs2_inc.1]
    simp only [f0, f1, f2, fStOf, hinc_j0.1, hinc_j1.1, hinc_j2.1, s0, s1, s2,
      hnoU_F j0 hj0F na hnaBu, hnoU_F j1 hj1F na hnaBu, hnoU_F j2 hj2F na hnaBu,
      hnoU_c0 na hnaBu, haU, hnoU_c2 na (by simp), hnoY_na_c1, hnoB_na_c1, decide_true, decide_false, b2n]
    omega
  have hdegN_nb : degN N nb = 1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
      incE1 f0.ep + incE1 f1.ep + incE1 f2.ep + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0) := by
    rw [hdegN_sum nb hnbBu, hsum6]
    have hbU : ({nb, u} : Blk) ∈ N c2 := by rw [pair_comm]; exact heb_N
    rw [hs0_inc.2.1, hs1_inc.2.1, hs2_inc.2.1]
    simp only [f0, f1, f2, fStOf, hinc_j0.2.1, hinc_j1.2.1, hinc_j2.2.1, s0, s1, s2,
      hnoU_F j0 hj0F nb hnbBu, hnoU_F j1 hj1F nb hnbBu, hnoU_F j2 hj2F nb hnbBu,
      hnoU_c0 nb hnbBu, hnoU_c1 nb (by simp), hbU, hnoY_nb_c2, hnoB_nb_c2, decide_true, decide_false, b2n]
    omega
  have hdegN_p1 : degN N p1 = (b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
      incE2 f0.ep + incE2 f1.ep + incE2 f2.ep + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0) := by
    rw [hdegN_sum p1 hp1Bu, hsum6]
    rw [hs0_inc.2.2.1, hs1_inc.2.2.1, hs2_inc.2.2.1]
    simp only [f0, f1, f2, fStOf, hinc_j0.2.2.1, hinc_j1.2.2.1, hinc_j2.2.2.1, s0, s1, s2,
      hnoU_F j0 hj0F p1 hp1Bu, hnoU_F j1 hj1F p1 hp1Bu, hnoU_F j2 hj2F p1 hp1Bu,
      hnoU_c0 p1 hp1Bu, hnoU_c1 p1 (by simp), hnoU_c2 p1 (by simp), hnoY_p1_c0, hnoB_p1_c0, decide_false, b2n]
    omega
  have hdegN_p2 : degN N p2 = (b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
      incE3 f0.ep + incE3 f1.ep + incE3 f2.ep + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0) := by
    rw [hdegN_sum p2 hp2Bu, hsum6]
    rw [hs0_inc.2.2.2, hs1_inc.2.2.2, hs2_inc.2.2.2]
    simp only [f0, f1, f2, fStOf, hinc_j0.2.2.2, hinc_j1.2.2.2, hinc_j2.2.2.2, s0, s1, s2,
      hnoU_F j0 hj0F p2 hp2Bu, hnoU_F j1 hj1F p2 hp2Bu, hnoU_F j2 hj2F p2 hp2Bu,
      hnoU_c0 p2 hp2Bu, hnoU_c1 p2 (by simp), hnoU_c2 p2 (by simp), hnoY_p2_c0, hnoB_p2_c0, decide_false, b2n]
    omega
  -- Exact eY + eBu = dE and eY + nY ≤ 7 for each z ∈ Bu
  have heY_split : ∀ z ∈ Bu, (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N).card +
      (Bu.filter fun w => ({z, w} : Blk) ∈ E6 T N).card = dE T N z := fun z hzBu => by
    rw [← card_Enbrs z]
    have hdisj : Disjoint (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N) (Bu.filter fun w => ({z, w} : Blk) ∈ E6 T N) :=
      disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_insert_of_mem (mem_filter.mp h1).1)
    rw [← card_union_of_disjoint hdisj]; congr 1; ext w
    simp only [mem_union, mem_filter, mem_univ, true_and, Bu, mem_sdiff, mem_insert]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hzwE
      by_cases hwY : w ∈ Y; exact Or.inl ⟨hwY, hzwE⟩
      refine Or.inr ⟨fun h => ?_, hzwE⟩
      rcases h with rfl | h'
      · exact (mem_sdiff.mp hzBu).2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, by rwa [pair_comm]⟩))
      · exact hwY h'
  have heY_nY_le7 : ∀ z ∈ Bu, (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N).card +
      ∑ i : Fin 6, b2n (decide (∃ w ∈ Y, ({z, w} : Blk) ∈ N i)) ≤ 7 := fun z _ => by
    let YE := Y.filter fun w => ({z, w} : Blk) ∈ E6 T N
    let YN := Y.filter fun w => ∃ i : Fin 6, ({z, w} : Blk) ∈ N i
    have hdisj : Disjoint YE YN := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, i, hNi⟩ := mem_filter.mp h2
      exact (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_biUnion.mpr ⟨i, mem_univ _, hNi⟩)
    have hsub : YE ∪ YN ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    have hle7 : YE.card + YN.card ≤ 7 := by rw [← card_union_of_disjoint hdisj, ← hY7]; exact card_le_card hsub
    -- Inject {i | ∃ w ∈ Y, {z,w} ∈ N i} into YN
    let S := (univ : Finset (Fin 6)).filter fun i => ∃ w ∈ Y, ({z, w} : Blk) ∈ N i
    have hpick : ∀ i ∈ S, ∃ w ∈ Y, ({z, w} : Blk) ∈ N i := fun i hi => (mem_filter.mp hi).2
    choose g hg using hpick
    let fn : Fin 6 → Pt := fun i => if h : i ∈ S then g i h else u
    have hinj : Set.InjOn fn S := fun i1 h1 i2 h2 heq => by
      have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
      dsimp only [fn] at heq; rw [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      exact disjoint_left.mp (hN.hunique i1 i2 hne) (hg i1 h1').2 (heq ▸ (hg i2 h2').2)
    have himg : S.image fn ⊆ YN := fun w hw => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw; simp only [fn, dif_pos hi]
      exact mem_filter.mpr ⟨(hg i hi).1, i, (hg i hi).2⟩
    have hS_eq : S.card = ∑ i : Fin 6, b2n (decide (∃ w ∈ Y, ({z, w} : Blk) ∈ N i)) := by
      rw [card_eq_sum_ones, sum_filter]; refine sum_congr rfl fun i _ => ?_
      by_cases h : ∃ w ∈ Y, ({z, w} : Blk) ∈ N i <;> simp [b2n, h]
    have hS_le : S.card ≤ YN.card := by rw [← card_image_of_injOn hinj]; exact card_le_card himg
    change YE.card + _ ≤ 7; omega
  -- Exact eBu values
  have hnoE_self : ∀ z : Pt, ({z, z} : Blk) ∉ E6 T N := fun z h => by
    have h2 := (mem_filter.mp (mem_sdiff.mp h).1).2; rw [pair_eq_singleton, card_singleton] at h2; omega
  have hnoE_p12 : ({p1, p2} : Blk) ∉ E6 T N := fun h =>
    ((pair_mem_P_iff hT hp12).mp (mem_sdiff.mp h).1) t0 ht0T ⟨hp1t0, hp2t0⟩
  have heBu_na : (Bu.filter fun w => ({na, w} : Blk) ∈ E6 T N).card = b2n e1 + b2n e2 + b2n e3 := by
    rw [hBu_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [hnab, hna_p1, hna_p2]),
        sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]
    simp only [hnoE_self na, ↓reduceIte, zero_add]
    by_cases h1 : ({na, nb} : Blk) ∈ E6 T N <;> by_cases h2 : ({na, p1} : Blk) ∈ E6 T N <;> by_cases h3 : ({na, p2} : Blk) ∈ E6 T N <;>
    simp [e1, e2, e3, b2n, h1, h2, h3]
  have heBu_nb : (Bu.filter fun w => ({nb, w} : Blk) ∈ E6 T N).card = b2n e1 + b2n e4 + b2n e5 := by
    rw [hBu_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [hnab, hna_p1, hna_p2]),
        sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]
    simp only [hnoE_self nb, ↓reduceIte, zero_add]
    have hcomm : ({nb, na} : Blk) ∈ E6 T N ↔ ({na, nb} : Blk) ∈ E6 T N := by rw [pair_comm]
    by_cases h1 : ({na, nb} : Blk) ∈ E6 T N <;> by_cases h4 : ({nb, p1} : Blk) ∈ E6 T N <;> by_cases h5 : ({nb, p2} : Blk) ∈ E6 T N <;>
    simp [e1, e4, e5, b2n, hcomm, h1, h4, h5]
  have heBu_p1 : (Bu.filter fun w => ({p1, w} : Blk) ∈ E6 T N).card = b2n e2 + b2n e4 := by
    rw [hBu_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [hnab, hna_p1, hna_p2]),
        sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]
    simp only [hnoE_self p1, hnoE_p12, ↓reduceIte, add_zero]
    have hc2 : ({p1, na} : Blk) ∈ E6 T N ↔ ({na, p1} : Blk) ∈ E6 T N := by rw [pair_comm]
    have hc4 : ({p1, nb} : Blk) ∈ E6 T N ↔ ({nb, p1} : Blk) ∈ E6 T N := by rw [pair_comm]
    by_cases h2 : ({na, p1} : Blk) ∈ E6 T N <;> by_cases h4 : ({nb, p1} : Blk) ∈ E6 T N <;>
    simp [e2, e4, b2n, hc2, hc4, h2, h4]
  have heBu_p2 : (Bu.filter fun w => ({p2, w} : Blk) ∈ E6 T N).card = b2n e3 + b2n e5 := by
    rw [hBu_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [hnab, hna_p1, hna_p2]),
        sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]
    simp only [hnoE_self p2, ↓reduceIte, add_zero]
    have hnp : ({p2, p1} : Blk) ∉ E6 T N := by rw [pair_comm]; exact hnoE_p12
    have hc3 : ({p2, na} : Blk) ∈ E6 T N ↔ ({na, p2} : Blk) ∈ E6 T N := by rw [pair_comm]
    have hc5 : ({p2, nb} : Blk) ∈ E6 T N ↔ ({nb, p2} : Blk) ∈ E6 T N := by rw [pair_comm]
    by_cases h3 : ({na, p2} : Blk) ∈ E6 T N <;> by_cases h5 : ({nb, p2} : Blk) ∈ E6 T N <;>
    simp [e3, e5, b2n, hnp, hc3, hc5, h3, h5]
  -- Exact r(z) = b2n f0.y_z + b2n f1.y_z + b2n f2.y_z and Move-3 bound (r(z) ≥ 1 → 6 ≤ dE z)
  have hr_eq : ∀ z : Pt, (F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card =
      b2n (decide (∃ w ∈ Y, ({z, w} : Blk) ∈ N j0)) + b2n (decide (∃ w ∈ Y, ({z, w} : Blk) ∈ N j1)) +
      b2n (decide (∃ w ∈ Y, ({z, w} : Blk) ∈ N j2)) := fun z => by
    rw [hF_eq, card_eq_sum_ones, sum_filter, sum_insert (by simp [hj01, hj02]), sum_pair hj12]
    by_cases h0 : ∃ w ∈ Y, ({z, w} : Blk) ∈ N j0 <;> by_cases h1 : ∃ w ∈ Y, ({z, w} : Blk) ∈ N j1 <;>
    by_cases h2 : ∃ w ∈ Y, ({z, w} : Blk) ∈ N j2 <;> simp [b2n, h0, h1, h2]
  have hr_ge1_dE6 : ∀ z : Pt, 1 ≤ (F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card → 6 ≤ dE T N z := fun z h => by
    obtain ⟨j, hj⟩ := card_pos.mp h
    obtain ⟨hjF, w, hwY, hzw⟩ := mem_filter.mp hj
    exact min_M3_over7 hN hmin (by omega) (mem_filter.mp hwY).2 hjF (by rwa [pair_comm])
  -- Collect dE_eq + Packing.full for na, nb, p1, p2
  have hdE_na := dE_eq hT hN na; have hdE_nb := dE_eq hT hN nb; have hdE_p1 := dE_eq hT hN p1; have hdE_p2 := dE_eq hT hN p2
  have hf_na := Packing.full hT na; have hf_nb := Packing.full hT nb
  have hsp_na := heY_split na hnaBu; rw [heBu_na] at hsp_na
  have hsp_nb := heY_split nb hnbBu; rw [heBu_nb] at hsp_nb
  have hsp_p1 := heY_split p1 hp1Bu; rw [heBu_p1] at hsp_p1
  have hsp_p2 := heY_split p2 hp2Bu; rw [heBu_p2] at hsp_p2
  have hb0 : b2n false = 0 := rfl
  have h7_na := heY_nY_le7 na hnaBu; rw [hsum6] at h7_na; simp only [hnoY_na_c1, decide_false, hb0] at h7_na
  have h7_nb := heY_nY_le7 nb hnbBu; rw [hsum6] at h7_nb; simp only [hnoY_nb_c2, decide_false, hb0] at h7_nb
  have h7_p1 := heY_nY_le7 p1 hp1Bu; rw [hsum6] at h7_p1; simp only [hnoY_p1_c0, decide_false, hb0] at h7_p1
  have h7_p2 := heY_nY_le7 p2 hp2Bu; rw [hsum6] at h7_p2; simp only [hnoY_p2_c0, decide_false, hb0] at h7_p2
  -- Apply checkEbs_sound with fast rewritten arithmetic proofs (avoiding omega on let-expanded structs!)
  have hLB := checkEbs_sound e1 e2 e3 e4 e5 f0 f1 f2 s0 s1 s2
    (hfSt_mem j0 hj0F) (hfSt_mem j1 hj1F) (hfSt_mem j2 hj2F) hs0_mem hs1_mem hs2_mem
    (hfSt_ok j0 hj0F) (hfSt_ok j1 hj1F) (hfSt_ok j2 hj2F) hs0_ok hs1_ok hs2_ok
    (hep_disj j0 hj0F j1 hj1F hj01) (hep_disj j2 hj2F j0 hj0F hj02.symm) (hep_disj j2 hj2F j1 hj1F hj12.symm)
    rfl rfl rfl rfl (by dsimp only [s0, s0_cov]; split_ifs <;> simp [incE2]) (by dsimp only [s0, s0_cov]; split_ifs <;> simp [incE3])
    rfl rfl (by dsimp only [s1, s1_cov]; split_ifs <;> simp [incE0])
    rfl rfl (by dsimp only [s2, s2_cov]; split_ifs <;> simp [incE1])
    hcov0 hcov1 hcov2 hn23 hn45
    (hdT_na ▸ hf_na) (hdT_nb ▸ hf_nb)
    (by rw [← hdT_na, ← hdegN_na]; linarith only [hdE_na])
    (by rw [← hdT_nb, ← hdegN_nb]; linarith only [hdE_nb])
    (by rw [← hdT_p1, ← hdegN_p1]; linarith only [hdE_p1])
    (by rw [← hdT_p2, ← hdegN_p2]; linarith only [hdE_p2])
    (fun h => by rw [← hdT_na, ← hdegN_na]; have := hr_ge1_dE6 na (by rw [hr_eq na]; exact h); linarith only [hdE_na, this])
    (fun h => by rw [← hdT_nb, ← hdegN_nb]; have := hr_ge1_dE6 nb (by rw [hr_eq nb]; exact h); linarith only [hdE_nb, this])
    (fun h => by rw [← hdT_p1, ← hdegN_p1]; have := hr_ge1_dE6 p1 (by rw [hr_eq p1]; exact h); linarith only [hdE_p1, this])
    (fun h => by rw [← hdT_p2, ← hdegN_p2]; have := hr_ge1_dE6 p2 (by rw [hr_eq p2]; exact h); linarith only [hdE_p2, this])
    (by rw [← hdT_na, ← hdegN_na]; have h1 : 11 - (2 * d T na + degN N na) = dE T N na := by omega
        rw [h1]; linarith only [hsp_na])
    (by rw [← hdT_nb, ← hdegN_nb]; have h1 : 11 - (2 * d T nb + degN N nb) = dE T N nb := by omega
        rw [h1]; linarith only [hsp_nb])
    (by rw [← hdT_p1, ← hdegN_p1]; have h1 : 11 - (2 * d T p1 + degN N p1) = dE T N p1 := by omega
        rw [h1]; linarith only [hsp_p1])
    (by rw [← hdT_p2, ← hdegN_p2]; have h1 : 11 - (2 * d T p2 + degN N p2) = dE T N p2 := by omega
        rw [h1]; linarith only [hsp_p2])
    (by rw [← hdT_na, ← hdegN_na]; have h1 : 11 - (2 * d T na + degN N na) - (b2n e1 + b2n e2 + b2n e3) = (Y.filter fun w => ({na, w} : Blk) ∈ E6 T N).card := by omega
        rw [h1]; change _ + (b2n (decide (∃ w ∈ Y, ({na, w} : Blk) ∈ N j0)) + b2n (decide (∃ w ∈ Y, ({na, w} : Blk) ∈ N j1)) + b2n (decide (∃ w ∈ Y, ({na, w} : Blk) ∈ N j2)) + b2n (decide (∃ w ∈ Y, ({na, w} : Blk) ∈ N c0)) + 0 + b2n (decide (∃ w ∈ Y, ({na, w} : Blk) ∈ N c2))) ≤ 7; linarith only [h7_na])
    (by rw [← hdT_nb, ← hdegN_nb]; have h1 : 11 - (2 * d T nb + degN N nb) - (b2n e1 + b2n e4 + b2n e5) = (Y.filter fun w => ({nb, w} : Blk) ∈ E6 T N).card := by omega
        rw [h1]; change _ + (b2n (decide (∃ w ∈ Y, ({nb, w} : Blk) ∈ N j0)) + b2n (decide (∃ w ∈ Y, ({nb, w} : Blk) ∈ N j1)) + b2n (decide (∃ w ∈ Y, ({nb, w} : Blk) ∈ N j2)) + b2n (decide (∃ w ∈ Y, ({nb, w} : Blk) ∈ N c0)) + b2n (decide (∃ w ∈ Y, ({nb, w} : Blk) ∈ N c1)) + 0) ≤ 7; linarith only [h7_nb])
    (by rw [← hdT_p1, ← hdegN_p1]; have h1 : 11 - (2 * d T p1 + degN N p1) - (b2n e2 + b2n e4) = (Y.filter fun w => ({p1, w} : Blk) ∈ E6 T N).card := by omega
        rw [h1]; change _ + (b2n (decide (∃ w ∈ Y, ({p1, w} : Blk) ∈ N j0)) + b2n (decide (∃ w ∈ Y, ({p1, w} : Blk) ∈ N j1)) + b2n (decide (∃ w ∈ Y, ({p1, w} : Blk) ∈ N j2)) + 0 + b2n (decide (∃ w ∈ Y, ({p1, w} : Blk) ∈ N c1)) + b2n (decide (∃ w ∈ Y, ({p1, w} : Blk) ∈ N c2))) ≤ 7; linarith only [h7_p1])
    (by rw [← hdT_p2, ← hdegN_p2]; have h1 : 11 - (2 * d T p2 + degN N p2) - (b2n e3 + b2n e5) = (Y.filter fun w => ({p2, w} : Blk) ∈ E6 T N).card := by omega
        rw [h1]; change _ + (b2n (decide (∃ w ∈ Y, ({p2, w} : Blk) ∈ N j0)) + b2n (decide (∃ w ∈ Y, ({p2, w} : Blk) ∈ N j1)) + b2n (decide (∃ w ∈ Y, ({p2, w} : Blk) ∈ N j2)) + 0 + b2n (decide (∃ w ∈ Y, ({p2, w} : Blk) ∈ N c1)) + b2n (decide (∃ w ∈ Y, ({p2, w} : Blk) ∈ N c2))) ≤ 7; linarith only [h7_p2])
  dsimp only at hLB
  -- Apply dE7_master_ineq with K(c_k) = k_k from checkEbs_sound!
  let ey_v (z : Pt) : ℕ := (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N).card
  let r_v (z : Pt) : ℕ := (F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card
  let K_fn (ci : Fin 6) : ℕ :=
    max2 (if ci ∈ freeCols c N na then ey_v na + r_v na else 0)
    (max2 (if ci ∈ freeCols c N nb then ey_v nb + r_v nb else 0)
    (max2 (if ci ∈ freeCols c N p1 then ey_v p1 + r_v p1 else 0)
          (if ci ∈ freeCols c N p2 then ey_v p2 + r_v p2 else 0)))
  have hmax2_le : ∀ a b m : ℕ, a ≤ m → b ≤ m → max2 a b ≤ m := fun a b m ha hb => by
    unfold max2; split_ifs; exact hb; exact ha
  have hK_valid : ∀ ci ∈ univ \ F, K_fn ci ≤ (Y.filter fun w => ci ∉ freeCols c N w).card := fun ci _ => by
    refine hmax2_le _ _ _ ?_ (hmax2_le _ _ _ ?_ (hmax2_le _ _ _ ?_ ?_))
    · split_ifs with h; exact dE7_K_bound hN hmin h; exact Nat.zero_le _
    · split_ifs with h; exact dE7_K_bound hN hmin h; exact Nat.zero_le _
    · split_ifs with h; exact dE7_K_bound hN hmin h; exact Nat.zero_le _
    · split_ifs with h; exact dE7_K_bound hN hmin h; exact Nat.zero_le _
  have hM := dE7_master_ineq hT hc hpair hN hmin hu7 K_fn hK_valid
  dsimp only at hM
  -- Rewrite the Bu sums and univ \ F sums explicitly
  have hsum_eY : ∑ z ∈ Bu, (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N).card = ey_v na + ey_v nb + ey_v p1 + ey_v p2 := by
    rw [hBu_eq, sum_insert (by simp [hnab, hna_p1, hna_p2]), sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]; ring
  have hsum_r : ∑ z ∈ Bu, (F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card = r_v na + r_v nb + r_v p1 + r_v p2 := by
    rw [hBu_eq, sum_insert (by simp [hnab, hna_p1, hna_p2]), sum_insert (by simp [hnb_p1, hnb_p2]), sum_pair hp12]; ring
  have hsum_a : s0.a + s1.a + s2.a ≤ ∑ ci ∈ univ \ F, (Y ∩ tVerts c ci).card := by
    rw [hF_compl, sum_insert (by simp [hc01, hc02]), sum_pair hc12]; linarith only [hs0_a, hs1_a, hs2_a]
  have hsum_K : ∑ ci ∈ univ \ F, K_fn ci = K_fn c0 + K_fn c1 + K_fn c2 := by
    rw [hF_compl, sum_insert (by simp [hc01, hc02]), sum_pair hc12]; ring
  -- Match K_fn c0, K_fn c1, K_fn c2 with k0, k1, k2 in hLB!
  have hnoF_p1_c0 : c0 ∉ freeCols c N p1 := fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hp1t0, rfl⟩))
  have hnoF_p2_c0 : c0 ∉ freeCols c N p2 := fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hp2t0, rfl⟩))
  have hnoF_na_c1 : c1 ∉ freeCols c N na := fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{u, na}, hea_N, by simp⟩))
  have hnoF_nb_c2 : c2 ∉ freeCols c N nb := fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{u, nb}, heb_N, by simp⟩))
  have hdegN_na' : degN N na = 1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
      (incE0 f0.ep + incE0 f1.ep + incE0 f2.ep) + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0) := by
    rw [hdegN_na]; ring
  have hdegN_nb' : degN N nb = 1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
      (incE1 f0.ep + incE1 f1.ep + incE1 f2.ep) + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0) := by
    rw [hdegN_nb]; ring
  have hdegN_p1' : degN N p1 = (b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
      (incE2 f0.ep + incE2 f1.ep + incE2 f2.ep) + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0) := by
    rw [hdegN_p1]; ring
  have hdegN_p2' : degN N p2 = (b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
      (incE3 f0.ep + incE3 f1.ep + incE3 f2.ep) + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0) := by
    rw [hdegN_p2]; ring
  have hey_eq0 : ey_v na = 11 - (2 * (b2n f0.t0 + b2n f1.t0 + b2n f2.t0 + b2n s0.t0 + b2n s1.t0 + b2n s2.t0) +
      (1 + (b2n f0.y0 + b2n f1.y0 + b2n f2.y0 + b2n s0.y0 + b2n s1.y0 + b2n s2.y0) +
        (incE0 f0.ep + incE0 f1.ep + incE0 f2.ep) + (if s0.isN then incE0 s0.cov else 0) + (if s1.isN then incE0 s1.cov else 0) + (if s2.isN then incE0 s2.cov else 0))) - (b2n e1 + b2n e2 + b2n e3) := by
    rw [← hdT_na, ← hdegN_na']; change (Y.filter fun w => ({na, w} : Blk) ∈ E6 T N).card = _; omega
  have hey_eq1 : ey_v nb = 11 - (2 * (b2n f0.t1 + b2n f1.t1 + b2n f2.t1 + b2n s0.t1 + b2n s1.t1 + b2n s2.t1) +
      (1 + (b2n f0.y1 + b2n f1.y1 + b2n f2.y1 + b2n s0.y1 + b2n s1.y1 + b2n s2.y1) +
        (incE1 f0.ep + incE1 f1.ep + incE1 f2.ep) + (if s0.isN then incE1 s0.cov else 0) + (if s1.isN then incE1 s1.cov else 0) + (if s2.isN then incE1 s2.cov else 0))) - (b2n e1 + b2n e4 + b2n e5) := by
    rw [← hdT_nb, ← hdegN_nb']; change (Y.filter fun w => ({nb, w} : Blk) ∈ E6 T N).card = _; omega
  have hey_eq2 : ey_v p1 = 11 - (2 * (b2n f0.t2 + b2n f1.t2 + b2n f2.t2 + b2n s0.t2 + b2n s1.t2 + b2n s2.t2) +
      ((b2n f0.y2 + b2n f1.y2 + b2n f2.y2 + b2n s0.y2 + b2n s1.y2 + b2n s2.y2) +
        (incE2 f0.ep + incE2 f1.ep + incE2 f2.ep) + (if s0.isN then incE2 s0.cov else 0) + (if s1.isN then incE2 s1.cov else 0) + (if s2.isN then incE2 s2.cov else 0))) - (b2n e2 + b2n e4) := by
    rw [← hdT_p1, ← hdegN_p1']; change (Y.filter fun w => ({p1, w} : Blk) ∈ E6 T N).card = _; omega
  have hey_eq3 : ey_v p2 = 11 - (2 * (b2n f0.t3 + b2n f1.t3 + b2n f2.t3 + b2n s0.t3 + b2n s1.t3 + b2n s2.t3) +
      ((b2n f0.y3 + b2n f1.y3 + b2n f2.y3 + b2n s0.y3 + b2n s1.y3 + b2n s2.y3) +
        (incE3 f0.ep + incE3 f1.ep + incE3 f2.ep) + (if s0.isN then incE3 s0.cov else 0) + (if s1.isN then incE3 s1.cov else 0) + (if s2.isN then incE3 s2.cov else 0))) - (b2n e3 + b2n e5) := by
    rw [← hdT_p2, ← hdegN_p2']; change (Y.filter fun w => ({p2, w} : Blk) ∈ E6 T N).card = _; omega
  have hr_eq0 : r_v na = b2n f0.y0 + b2n f1.y0 + b2n f2.y0 := hr_eq na
  have hr_eq1 : r_v nb = b2n f0.y1 + b2n f1.y1 + b2n f2.y1 := hr_eq nb
  have hr_eq2 : r_v p1 = b2n f0.y2 + b2n f1.y2 + b2n f2.y2 := hr_eq p1
  have hr_eq3 : r_v p2 = b2n f0.y3 + b2n f1.y3 + b2n f2.y3 := hr_eq p2
  rw [← hey_eq0, ← hey_eq1, ← hey_eq2, ← hey_eq3, ← hr_eq0, ← hr_eq1, ← hr_eq2, ← hr_eq3] at hLB
  have hK0_eq : max2 (if s0.f0 = true then ey_v na + r_v na else 0)
      (max2 (if s0.f1 = true then ey_v nb + r_v nb else 0)
      (max2 (if s0.f2 = true then ey_v p1 + r_v p1 else 0) (if s0.f3 = true then ey_v p2 + r_v p2 else 0))) = K_fn c0 := by
    simp [K_fn, s0, hnoF_p1_c0, hnoF_p2_c0]
  have hK1_eq : max2 (if s1.f0 = true then ey_v na + r_v na else 0)
      (max2 (if s1.f1 = true then ey_v nb + r_v nb else 0)
      (max2 (if s1.f2 = true then ey_v p1 + r_v p1 else 0) (if s1.f3 = true then ey_v p2 + r_v p2 else 0))) = K_fn c1 := by
    simp [K_fn, s1, hnoF_na_c1]
  have hK2_eq : max2 (if s2.f0 = true then ey_v na + r_v na else 0)
      (max2 (if s2.f1 = true then ey_v nb + r_v nb else 0)
      (max2 (if s2.f2 = true then ey_v p1 + r_v p1 else 0) (if s2.f3 = true then ey_v p2 + r_v p2 else 0))) = K_fn c2 := by
    simp [K_fn, s2, hnoF_nb_c2]
  rw [hK0_eq, hK1_eq, hK2_eq] at hLB
  change (∑ z ∈ Bu, (Y.filter fun w => ({z, w} : Blk) ∈ E6 T N).card) +
      (∑ c0 ∈ univ \ F, (Y ∩ tVerts c c0).card) + (∑ c0 ∈ univ \ F, K_fn c0) + 14 * F.card ≤
      70 + ∑ z ∈ Bu, (F.filter fun j => ∃ w ∈ Y, ({z, w} : Blk) ∈ N j).card at hM
  rw [hsum_eY, hsum_r, hsum_K, hF3] at hM
  linarith only [hLB, hM, hsum_a]

/- Phase 1 Complete: Every vertex has `dE T N v ≤ 6`! -/

private lemma phase1_le6 {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2)
    {N : Fin 6 → Spc} (hN : Compat6 T c N)
    (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    (u : Pt) : dE T N u ≤ 6 := by
  have hle7 := phase1_le7 hT hc hpair hN hmin u
  by_contra! h7
  have hu7 : dE T N u = 7 := by omega
  have heq := dE_eq hT hN u
  have hfull := Packing.full hT u
  have hcases : d T u = 2 ∨ d T u = 1 := by omega
  rcases hcases with h2 | h1
  · exact phase1_case20 hT hc hpair hN hmin h2 hu7
  · exact phase1_case12 hT hc hpair hN hmin h1 hu7

/- Phase 2 setup: no triangle in `B6`, shortest cycle extraction, and `L ≤ 6` -/

private lemma card_Nnbrs {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc} (hN : Compat6 T c N) (u : Pt) :
    (univ.filter fun w : Pt => ({u, w} : Blk) ∈ U6 N).card = degN N u := by
  unfold degN d
  refine card_bij (fun w _ => ({u, w} : Blk)) (fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).2, by simp⟩) ?_ ?_
  · intro w1 h1 w2 h2 heq
    have hne1 : u ≠ w1 := fun h => by
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp h1).2
      have h2' := (mem_filter.mp (hN.hpairs i hi)).2
      rw [h, pair_eq_singleton, card_singleton] at h2'; omega
    have h1in : w1 ∈ ({u, w2} : Blk) := heq ▸ (by simp)
    rcases mem_insert.mp h1in with h' | h'
    · exact absurd h'.symm hne1
    · exact mem_singleton.mp h'
  · intro e he
    obtain ⟨heU, hue⟩ := mem_filter.mp he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp heU
    have h2 := (mem_filter.mp (hN.hpairs i hi)).2
    obtain ⟨w, _, rfl⟩ := pair_other h2 hue
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, heU⟩, rfl⟩

private lemma sum_dT_eq_three_card {T : Spc} (hT : Packing T) :
    ∑ v : Pt, d T v = 3 * T.card := by
  unfold d
  have h1 : ∑ v : Pt, (T.filter fun e => v ∈ e).card =
      ∑ v : Pt, ∑ e ∈ T, if v ∈ e then 1 else 0 :=
    sum_congr rfl fun v _ => by rw [card_filter]
  rw [h1, sum_comm]
  have h2 : ∀ e ∈ T, (∑ v : Pt, if v ∈ e then 1 else 0) = 3 := fun e he => by
    rw [← card_filter, filter_mem_eq_inter, univ_inter, Packing.size hT e he]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, Nat.mul_comm]

private lemma no_triangle {T : Spc} (hT : Packing T) (h8 : 8 ≤ T.card)
    {c : ↑T → Fin 6} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin 6 → Spc} (hN : Compat6 T c N)
    (hmin : ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N')
    (hle6 : ∀ v : Pt, dE T N v ≤ 6)
    {u v w : Pt} (huB : u ∈ B6 T N) (hvB : v ∈ B6 T N) (hwB : w ∈ B6 T N)
    (huv : ({u, v} : Blk) ∈ E6 T N) (hvw : ({v, w} : Blk) ∈ E6 T N) (hwu : ({w, u} : Blk) ∈ E6 T N) :
    False := by
  have hne_of_E : ∀ a b : Pt, ({a, b} : Blk) ∈ E6 T N → a ≠ b := fun a b h heq => by
    have h2 := (mem_filter.mp (mem_sdiff.mp h).1).2
    rw [heq, pair_eq_singleton, card_singleton] at h2; omega
  have huv_ne : u ≠ v := hne_of_E u v huv
  have hvw_ne : v ≠ w := hne_of_E v w hvw
  have hwu_ne : w ≠ u := hne_of_E w u hwu
  have hF_card : ∀ x ∈ B6 T N, (freeCols c N x).card = d T x + 1 ∧ 2 * d T x + degN N x = 5 := fun x hx => by
    have hx6 : dE T N x = 6 := (mem_filter.mp hx).2
    have h1 := dE_eq hT hN x
    have h2 := card_freeCols hc hN x
    omega
  have hFu := hF_card u huB; have hFv := hF_card v hvB; have hFw := hF_card w hwB
  have hdu1 : 1 ≤ d T u := Packing.full hT u
  have hdv1 : 1 ≤ d T v := Packing.full hT v
  have hdw1 : 1 ≤ d T w := Packing.full hT w
  have hd_uv : Disjoint (freeCols c N u) (freeCols c N v) := min_M1 hN hmin huv
  have hd_vw : Disjoint (freeCols c N v) (freeCols c N w) := min_M1 hN hmin hvw
  have hd_wu : Disjoint (freeCols c N w) (freeCols c N u) := min_M1 hN hmin hwu
  have hd_uv_w : Disjoint (freeCols c N u ∪ freeCols c N v) (freeCols c N w) :=
    disjoint_union_left.mpr ⟨hd_wu.symm, hd_vw⟩
  have hunion_card : (freeCols c N u ∪ freeCols c N v ∪ freeCols c N w).card =
      (freeCols c N u).card + (freeCols c N v).card + (freeCols c N w).card := by
    rw [card_union_of_disjoint hd_uv_w, card_union_of_disjoint hd_uv]
  have hunion_le : (freeCols c N u ∪ freeCols c N v ∪ freeCols c N w).card ≤ 6 :=
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hdu : d T u = 1 := by omega
  have hdv : d T v = 1 := by omega
  have hdw : d T w = 1 := by omega
  have hdegNu : degN N u = 3 := by omega
  have hdegNv : degN N v = 3 := by omega
  have hdegNw : degN N w = 3 := by omega
  have hF_cover : freeCols c N u ∪ freeCols c N v ∪ freeCols c N w = univ :=
    eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  let C : Blk := {u, v, w}
  let R : Blk := univ \ C
  have hC_card : C.card = 3 := by
    change ({u, v, w} : Blk).card = 3
    rw [card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm]), card_pair hvw_ne]
  have hR_card : R.card = 9 := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, hC_card]
  have hC_B : ∀ x ∈ C, x ∈ B6 T N := fun x hx => by
    simp only [C, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact huB; exact hvB; exact hwB
  have hC_edge : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ({x, y} : Blk) ∈ E6 T N := fun x hx y hy hxy => by
    simp only [C, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact huv
    · rw [pair_comm]; exact hwu
    · rw [pair_comm]; exact huv
    · exact absurd rfl hxy
    · exact hvw
    · exact hwu
    · rw [pair_comm]; exact hvw
    · exact absurd rfl hxy
  have hC_F2 : ∀ x ∈ C, (freeCols c N x).card = 2 := fun x hx => by
    simp only [C, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hC_disj : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (freeCols c N x) (freeCols c N y) := fun x hx y hy hxy =>
    min_M1 hN hmin (hC_edge x hx y hy hxy)
  let CE (q : Pt) : Blk := C.filter fun x => ({x, q} : Blk) ∈ E6 T N
  let CN (q : Pt) : Blk := C.filter fun x => ({x, q} : Blk) ∈ U6 N
  let CT (q : Pt) : Blk := C.filter fun x => ∃ t ∈ T, x ∈ t ∧ q ∈ t
  have hpart_q : ∀ q ∈ R, (CE q).card + (CN q).card + (CT q).card = 3 := fun q hq => by
    have hqC : q ∉ C := (mem_sdiff.mp hq).2
    have hd1 : Disjoint (CE q) (CN q) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_filter.mp h2).2
    have hd2 : Disjoint (CE q ∪ CN q) (CT q) := disjoint_left.mpr fun x h1 h2 => by
      have hxq : x ≠ q := fun h => hqC (h ▸ (mem_filter.mp h2).1)
      obtain ⟨t, htT, hxt, hqt⟩ := (mem_filter.mp h2).2
      have hP : ({x, q} : Blk) ∈ Pairs (complete T) := by
        rcases mem_union.mp h1 with hE | hU
        · exact (mem_sdiff.mp (mem_filter.mp hE).2).1
        · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp hU).2
          exact hN.hpairs i hi
      exact (pair_mem_P_iff hT hxq).mp hP t htT ⟨hxt, hqt⟩
    have hun : CE q ∪ CN q ∪ CT q = C := by
      ext x; simp only [CE, CN, CT, mem_union, mem_filter]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hxq : x ≠ q := fun h => hqC (h ▸ hx)
        by_cases hTpair : ∃ t ∈ T, x ∈ t ∧ q ∈ t
        · exact Or.inr ⟨hx, hTpair⟩
        · have hP : ({x, q} : Blk) ∈ Pairs (complete T) :=
            (pair_mem_P_iff hT hxq).mpr fun t htT h => hTpair ⟨t, htT, h⟩
          by_cases hU : ({x, q} : Blk) ∈ U6 N
          · exact Or.inl (Or.inr ⟨hx, hU⟩)
          · exact Or.inl (Or.inl ⟨hx, mem_sdiff.mpr ⟨hP, hU⟩⟩)
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hun, hC_card]
  have hsum_CN : ∑ q ∈ R, (CN q).card = 9 := by
    have hswap : ∑ q ∈ R, (CN q).card = ∑ x ∈ C, (R.filter fun q => ({x, q} : Blk) ∈ U6 N).card := by
      simp only [CN, card_filter]; rw [sum_comm]
    rw [hswap]
    have hx3 : ∀ x ∈ C, (R.filter fun q => ({x, q} : Blk) ∈ U6 N).card = 3 := fun x hx => by
      have heq : (R.filter fun q => ({x, q} : Blk) ∈ U6 N) = univ.filter fun q => ({x, q} : Blk) ∈ U6 N := by
        ext q; simp only [R, mem_filter, mem_sdiff, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hU
          refine ⟨fun hqC => ?_, hU⟩
          by_cases hxq : x = q
          · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
            have h2 := (mem_filter.mp (hN.hpairs i hi)).2
            rw [hxq, pair_eq_singleton, card_singleton] at h2; omega
          · exact (mem_sdiff.mp (hC_edge x hx q hqC hxq)).2 hU
      rw [heq, card_Nnbrs hN x]
      simp only [C, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    rw [sum_congr rfl hx3, sum_const, hC_card, smul_eq_mul]
  have hsum_CT : ∑ q ∈ R, (CT q).card = 6 := by
    have hswap : ∑ q ∈ R, (CT q).card = ∑ x ∈ C, (R.filter fun q => ∃ t ∈ T, x ∈ t ∧ q ∈ t).card := by
      simp only [CT, card_filter]; rw [sum_comm]
    rw [hswap]
    have hx2 : ∀ x ∈ C, (R.filter fun q => ∃ t ∈ T, x ∈ t ∧ q ∈ t).card = 2 := fun x hx => by
      have hdx1 : d T x = 1 := by
        simp only [C, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      obtain ⟨tx, htx_eq⟩ := card_eq_one.mp hdx1
      have htx_mem : tx ∈ T.filter fun t => x ∈ t := htx_eq ▸ mem_singleton_self tx
      have htxT : tx ∈ T := (mem_filter.mp htx_mem).1
      have hxtx : x ∈ tx := (mem_filter.mp htx_mem).2
      have hset : (R.filter fun q => ∃ t ∈ T, x ∈ t ∧ q ∈ t) = tx.erase x := by
        ext q; simp only [R, mem_filter, mem_sdiff, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨hqC, t, htT, hxt, hqt⟩
          have hteq : t = tx := mem_singleton.mp (htx_eq ▸ mem_filter.mpr ⟨htT, hxt⟩)
          exact ⟨fun hqx => hqC (hqx ▸ hx), hteq ▸ hqt⟩
        · rintro ⟨hqx, hqtx⟩
          refine ⟨fun hqC => ?_, tx, htxT, hxtx, hqtx⟩
          exact (pair_mem_P_iff hT hqx.symm).mp (mem_sdiff.mp (hC_edge x hx q hqC hqx.symm)).1 tx htxT ⟨hxtx, hqtx⟩
      rw [hset, card_erase_of_mem hxtx, Packing.size hT tx htxT]
    rw [sum_congr rfl hx2, sum_const, hC_card, smul_eq_mul]
  let A : Blk := R.filter fun q => 1 ≤ (CN q).card
  have hA_props : ∀ q ∈ A, d T q ≤ 2 ∧ 1 ≤ (CT q).card ∧ (CN q).card ≤ 2 := fun q hqA => by
    obtain ⟨hqR, hCN1⟩ := mem_filter.mp hqA
    obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < (CN q).card)
    obtain ⟨hx0C, hx0U⟩ := mem_filter.mp hx0
    obtain ⟨i0, _, hi0⟩ := mem_biUnion.mp hx0U
    have hi0_not_x0 : i0 ∉ freeCols c N x0 := fun h =>
      (mem_sdiff.mp h).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{x0, q}, hi0, by simp⟩))
    have hex_y : ∀ x ∈ C, ∀ i : Fin 6, i ∉ freeCols c N x → ∃ y ∈ C, y ≠ x ∧ i ∈ freeCols c N y := by
      intro x hx i hnot
      have hi_un : i ∈ freeCols c N u ∪ freeCols c N v ∪ freeCols c N w := hF_cover ▸ mem_univ i
      rcases mem_union.mp hi_un with h1 | hw'
      · rcases mem_union.mp h1 with hu' | hv'
        · exact ⟨u, by simp [C], fun h => hnot (h ▸ hu'), hu'⟩
        · exact ⟨v, by simp [C], fun h => hnot (h ▸ hv'), hv'⟩
      · exact ⟨w, by simp [C], fun h => hnot (h ▸ hw'), hw'⟩
    obtain ⟨y0, hy0C, hy0x0, hi0y0⟩ := hex_y x0 hx0C i0 hi0_not_x0
    have hdEq5 : 5 ≤ dE T N q :=
      min_M3_B6 hN hmin hle6 (hC_B y0 hy0C) (hC_edge y0 hy0C x0 hx0C hy0x0) hi0y0 hi0
    have hdegNq1 : 1 ≤ degN N q := by
      have : i0 ∈ nCols N q := mem_nCols_iff.mpr ⟨{x0, q}, hi0, by simp⟩
      rw [← card_nCols hN q]; exact card_pos.mpr ⟨i0, this⟩
    have hq_eq := dE_eq hT hN q
    have hq_dT2 : d T q ≤ 2 := by omega
    have hq_F_disj : ∀ x ∈ CE q ∪ CN q, Disjoint (freeCols c N x) (freeCols c N q) := fun x hx => by
      rcases mem_union.mp hx with hE | hU
      · exact min_M1 hN hmin (mem_filter.mp hE).2
      · obtain ⟨hxC, hxU⟩ := mem_filter.mp hU
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hxU
        have hj_not : j ∉ freeCols c N x := fun h =>
          (mem_sdiff.mp h).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{x, q}, hj, by simp⟩))
        obtain ⟨y, hyC, hyx, hjy⟩ := hex_y x hxC j hj_not
        exact min_M2 hN hmin (hC_edge y hyC x hxC hyx) hjy hj
    have hdisj_bi : Disjoint ((CE q ∪ CN q).biUnion fun x => freeCols c N x) (freeCols c N q) :=
      disjoint_left.mpr fun i h1 h2 => by
        obtain ⟨x, hx, hix⟩ := mem_biUnion.mp h1
        exact disjoint_left.mp (hq_F_disj x hx) hix h2
    have hsub_C : CE q ∪ CN q ⊆ C := union_subset (filter_subset _ _) (filter_subset _ _)
    have hpw : ((CE q ∪ CN q : Blk) : Set Pt).PairwiseDisjoint (fun x => freeCols c N x) :=
      fun x hx y hy hxy => hC_disj x (hsub_C hx) y (hsub_C hy) hxy
    have hbi_card : ((CE q ∪ CN q).biUnion fun x => freeCols c N x).card = 2 * ((CE q).card + (CN q).card) := by
      rw [card_biUnion hpw, sum_congr rfl (fun x hx => hC_F2 x (hsub_C hx)), sum_const, smul_eq_mul, Nat.mul_comm]
      have hdEN : Disjoint (CE q) (CN q) := disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_filter.mp h2).2
      rw [card_union_of_disjoint hdEN]
    have htot : ((CE q ∪ CN q).biUnion fun x => freeCols c N x).card + (freeCols c N q).card ≤ 6 := by
      rw [← card_union_of_disjoint hdisj_bi]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
    have hFq := card_freeCols hc hN q
    have hq_dT1 : 1 ≤ d T q := Packing.full hT q
    have hpq := hpart_q q hqR
    refine ⟨hq_dT2, ?_, ?_⟩ <;> omega
  have hA_ge5 : 5 ≤ A.card := by
    have hsum_A : ∑ q ∈ R, (CN q).card = ∑ q ∈ A, (CN q).card := by
      symm; refine sum_subset (filter_subset _ _) fun q hqR hqnotA => ?_
      have : ¬ 1 ≤ (CN q).card := fun h => hqnotA (mem_filter.mpr ⟨hqR, h⟩)
      omega
    have hle2A : ∑ q ∈ A, (CN q).card ≤ 2 * A.card := by
      calc ∑ q ∈ A, (CN q).card ≤ ∑ _q ∈ A, 2 := sum_le_sum fun q hqA => (hA_props q hqA).2.2
        _ = 2 * A.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    omega
  have hRA_bound : ∀ q ∈ R \ A, d T q ≤ 2 + 2 * (CT q).card := fun q hq => by
    obtain ⟨hqR, hqnotA⟩ := mem_sdiff.mp hq
    have hCN0 : (CN q).card = 0 := by
      have : ¬ 1 ≤ (CN q).card := fun h => hqnotA (mem_filter.mpr ⟨hqR, h⟩)
      omega
    have hpq := hpart_q q hqR
    have hdT5 := deg_le_five hT q
    have hdE_ge : (CE q).card ≤ dE T N q := by
      rw [← card_Enbrs q]
      exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact (mem_filter.mp hx).2⟩
    have hq_eq := dE_eq hT hN q
    by_cases hCT0 : (CT q).card = 0
    · have hCE3 : (CE q).card = 3 := by omega
      have hCE_eq : CE q = C := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hC_card, hCE3])
      have hFq0 : freeCols c N q = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro i hiq
        have hi_un : i ∈ freeCols c N u ∪ freeCols c N v ∪ freeCols c N w := hF_cover ▸ mem_univ i
        have hexC : ∃ x ∈ C, i ∈ freeCols c N x := by
          rcases mem_union.mp hi_un with h1 | hw'
          · rcases mem_union.mp h1 with hu' | hv'
            · exact ⟨u, by simp [C], hu'⟩
            · exact ⟨v, by simp [C], hv'⟩
          · exact ⟨w, by simp [C], hw'⟩
        obtain ⟨x, hxC, hix⟩ := hexC
        have hxCE : x ∈ CE q := hCE_eq.symm ▸ hxC
        have hxE : ({x, q} : Blk) ∈ E6 T N := (mem_filter.mp hxCE).2
        exact disjoint_left.mp (min_M1 hN hmin hxE) hix hiq
      have hFq := card_freeCols hc hN q
      rw [hFq0, card_empty] at hFq; omega
    · by_cases hCT1 : (CT q).card = 1
      · omega
      · omega
  have hA_sub : A ⊆ R := filter_subset _ _
  have hsum_R_dT : ∑ q ∈ R, d T q ≤ 20 := by
    have hsplit : ∑ q ∈ R, d T q = (∑ q ∈ A, d T q) + ∑ q ∈ R \ A, d T q := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hA_sub]
    have h1 : ∑ q ∈ A, d T q ≤ 2 * A.card := by
      calc ∑ q ∈ A, d T q ≤ ∑ _q ∈ A, 2 := sum_le_sum fun q hqA => (hA_props q hqA).1
        _ = 2 * A.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have h2 : ∑ q ∈ R \ A, d T q ≤ 2 * (R \ A).card + 2 * ∑ q ∈ R \ A, (CT q).card := by
      calc ∑ q ∈ R \ A, d T q ≤ ∑ q ∈ R \ A, (2 + 2 * (CT q).card) := sum_le_sum hRA_bound
        _ = (∑ _q ∈ R \ A, 2) + ∑ q ∈ R \ A, 2 * (CT q).card := sum_add_distrib
        _ = 2 * (R \ A).card + 2 * ∑ q ∈ R \ A, (CT q).card := by
          rw [sum_const, smul_eq_mul, Nat.mul_comm (R \ A).card 2, ← mul_sum]
    have hCT_split : (∑ q ∈ A, (CT q).card) + ∑ q ∈ R \ A, (CT q).card = 6 := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hA_sub, hsum_CT]
    have hCT_A : A.card ≤ ∑ q ∈ A, (CT q).card := by
      calc A.card = ∑ _q ∈ A, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ q ∈ A, (CT q).card := sum_le_sum fun q hqA => (hA_props q hqA).2.1
    have hRA_card : A.card + (R \ A).card = 9 := by
      rw [card_sdiff_of_subset hA_sub, hR_card]
      have : A.card ≤ 9 := hR_card ▸ card_le_card hA_sub
      omega
    omega
  have hsum_all : ∑ q : Pt, d T q = (d T u + d T v + d T w) + ∑ q ∈ R, d T q := by
    have h1 : (univ : Blk) = C ∪ R := (union_sdiff_of_subset (subset_univ C)).symm
    rw [h1, sum_union disjoint_sdiff]
    have hCsum : ∑ q ∈ C, d T q = d T u + d T v + d T w := by
      change ∑ q ∈ ({u, v, w} : Blk), d T q = _
      rw [sum_insert (by simp [huv_ne, hwu_ne.symm]), sum_pair hvw_ne]; ring
    rw [hCsum]
  have h3T := sum_dT_eq_three_card hT
  omega

private def IsCycle (E : Spc) (B : Blk) (L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ f : Fin L → Pt, Function.Injective f ∧ (∀ i, f i ∈ B) ∧
    ∀ i : Fin L, ({f i, f ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩} : Blk) ∈ E

private lemma exists_cycle_of_min_deg2 {E : Spc}
    (hpair : ∀ e ∈ E, e.card = 2) {B : Blk} (hBne : B.Nonempty)
    (hdeg : ∀ v ∈ B, 2 ≤ (B.filter fun w => ({v, w} : Blk) ∈ E).card) :
    ∃ L, IsCycle E B L := by
  let HasPath (k : ℕ) : Prop := ∃ p : Fin k → Pt, Function.Injective p ∧ (∀ i, p i ∈ B) ∧
    ∀ i : ℕ, (hi : i + 1 < k) → ({p ⟨i, by omega⟩, p ⟨i + 1, hi⟩} : Blk) ∈ E
  have h1 : HasPath 1 := by
    obtain ⟨v0, hv0⟩ := hBne
    exact ⟨fun _ => v0, fun i j _ => Fin.ext (by omega), fun _ => hv0, fun i hi => by omega⟩
  have hle12 : ∀ k, HasPath k → k ≤ 12 := fun k ⟨p, hinj, _, _⟩ => by
    have := Fintype.card_le_of_injective p hinj
    simpa only [Fintype.card_fin] using this
  obtain ⟨k, hk_ge1, hk_path, hk_max⟩ :
      ∃ k, 1 ≤ k ∧ HasPath k ∧ ∀ m, k < m → ¬ HasPath m :=
    ⟨Nat.findGreatest HasPath 12,
      Nat.le_findGreatest (by omega) h1,
      Nat.findGreatest_spec (m := 1) (by omega) h1,
      fun m hm hp => by
        have hm12 := hle12 m hp
        have := Nat.le_findGreatest hm12 hp
        omega⟩
  obtain ⟨p, hinj, hpB, hpedge⟩ := hk_path
  let v := p ⟨k - 1, by omega⟩
  have hvB : v ∈ B := hpB ⟨k - 1, by omega⟩
  have hnbrs_in : ∀ w ∈ B, ({v, w} : Blk) ∈ E → ∃ j : Fin k, p j = w := fun w hwB hvwE => by
    by_contra hnot
    push Not at hnot
    have hnew : HasPath (k + 1) := by
      let p' : Fin (k + 1) → Pt := fun i => if h : i.val < k then p ⟨i.val, h⟩ else w
      refine ⟨p', ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only [p'] at hij
        split_ifs at hij with hi hj hj
        · exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hinj hij))
        · exact absurd hij (hnot _)
        · exact absurd hij.symm (hnot _)
        · exact Fin.ext (by omega)
      · intro i; dsimp only [p']; split_ifs with hi; exact hpB _; exact hwB
      · intro i hi
        dsimp only [p']
        by_cases hi1 : i + 1 < k
        · rw [dif_pos (by omega), dif_pos hi1]; exact hpedge i hi1
        · have hik : i = k - 1 := by omega
          rw [dif_pos (by omega), dif_neg (by omega)]
          have : p ⟨i, by omega⟩ = v := congrArg p (Fin.ext (by omega))
          rw [this]; exact hvwE
    exact hk_max (k + 1) (by omega) hnew
  have hv_ne : ∀ w, ({v, w} : Blk) ∈ E → w ≠ v := fun w h heq => by
    have h2 := hpair _ h; rw [heq, pair_eq_singleton, card_singleton] at h2; omega
  have h2nbr := hdeg v hvB
  have hex_j : ∃ j : Fin k, j.val + 2 ≤ k - 1 ∧ ({v, p j} : Blk) ∈ E := by
    by_cases hk2 : k ≤ 2
    · -- If k = 1, any neighbor w of v is in range p = {v}, impossible.
      -- If k = 2, v = p 1 has ≥ 2 neighbors in {p 0, p 1} \ {p 1} = {p 0}, impossible.
      have hsub : (B.filter fun w => ({v, w} : Blk) ∈ E) ⊆ if k = 1 then ∅ else {p ⟨0, by omega⟩} := by
        intro w hw
        obtain ⟨hwB, hvwE⟩ := mem_filter.mp hw
        obtain ⟨j, rfl⟩ := hnbrs_in w hwB hvwE
        have hjne : j.val ≠ k - 1 := fun h => hv_ne (p j) hvwE (congrArg p (Fin.ext h))
        split_ifs with hk1
        · omega
        · exact mem_singleton.mpr (congrArg p (Fin.ext (by dsimp only; omega)))
      have hc := card_le_card hsub
      split_ifs at hc
      · rw [card_empty] at hc; omega
      · rw [card_singleton] at hc; omega
    · have hsub_ex : ((B.filter fun w => ({v, w} : Blk) ∈ E).erase (p ⟨k - 2, by omega⟩)).Nonempty := by
        have hc := card_erase_le (s := B.filter fun w => ({v, w} : Blk) ∈ E) (a := p ⟨k - 2, by omega⟩)
        have : 1 ≤ ((B.filter fun w => ({v, w} : Blk) ∈ E).erase (p ⟨k - 2, by omega⟩)).card := by
          by_cases hm : p ⟨k - 2, by omega⟩ ∈ B.filter fun w => ({v, w} : Blk) ∈ E
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        exact card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hsub_ex
      obtain ⟨hw_ne_prev, hw_f⟩ := mem_erase.mp hw
      obtain ⟨hwB, hvwE⟩ := mem_filter.mp hw_f
      obtain ⟨j, rfl⟩ := hnbrs_in w hwB hvwE
      have hj1 : j.val ≠ k - 1 := fun h => hv_ne (p j) hvwE (congrArg p (Fin.ext h))
      have hj2 : j.val ≠ k - 2 := fun h => hw_ne_prev (congrArg p (Fin.ext h))
      exact ⟨j, by omega, hvwE⟩
  obtain ⟨j, hjle, hvjE⟩ := hex_j
  let L := k - j.val
  refine ⟨L, by omega, fun i : Fin L => p ⟨j.val + i.val, by omega⟩, ?_, ?_, ?_⟩
  · intro i1 i2 h; exact Fin.ext (by have := congrArg Fin.val (hinj h); dsimp only at this; omega)
  · intro i; exact hpB _
  · intro i
    dsimp only
    by_cases hlast : i.val + 1 < L
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlast
      have h1 : (⟨j.val + (i.val + 1) % L, by omega⟩ : Fin k) = ⟨(j.val + i.val) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1]; exact hpedge (j.val + i.val) (by omega)
    · have hlast_eq : i.val + 1 = L := by omega
      have hmod : (i.val + 1) % L = 0 := by rw [hlast_eq, Nat.mod_self]
      have h1 : p ⟨j.val + i.val, by omega⟩ = v := congrArg p (Fin.ext (by dsimp only; omega))
      have h2 : p ⟨j.val + (i.val + 1) % L, by omega⟩ = p j := congrArg p (Fin.ext (by dsimp only; omega))
      rw [h1, h2]; exact hvjE

private lemma shortest_cycle_induced {E : Spc} {B : Blk} {L : ℕ}
    (hL3 : 3 ≤ L) (hminL : ∀ L', L' < L → ¬ IsCycle E B L')
    {f : Fin L → Pt} (hinj : Function.Injective f) (hfB : ∀ i, f i ∈ B)
    (hfE : ∀ i : Fin L, ({f i, f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Blk) ∈ E)
    (hpair : ∀ e ∈ E, e.card = 2) :
    ∀ i j : Fin L, ({f i, f j} : Blk) ∈ E ↔ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val := by
  intro i j
  constructor
  · intro hijE
    by_contra hnot
    push Not at hnot
    have hij_ne : i ≠ j := fun h => by
      subst h; have h2 := hpair _ hijE; rw [pair_eq_singleton, card_singleton] at h2; omega
    -- Build shorter cycle along arc a -> a+1 -> ... -> b -> a for a < b
    have hchord : ∀ a b : Fin L, a.val < b.val → ({f a, f b} : Blk) ∈ E →
        (a.val + 1) % L ≠ b.val → (b.val + 1) % L ≠ a.val → False := fun a b hab habE h1 h2 => by
      let L' := b.val - a.val + 1
      have hL'3 : 3 ≤ L' := by
        have : a.val + 1 ≠ b.val := fun heq => h1 (by rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < L)]; exact heq)
        omega
      have hL'lt : L' < L := by
        have : ¬ (a.val = 0 ∧ b.val = L - 1) := fun ⟨ha0, hb1⟩ =>
          h2 (by rw [hb1, ha0, (by omega : L - 1 + 1 = L), Nat.mod_self])
        omega
      refine hminL L' hL'lt ⟨hL'3, fun r : Fin L' => f ⟨a.val + r.val, by omega⟩, ?_, ?_, ?_⟩
      · intro r1 r2 hr; exact Fin.ext (by have := congrArg Fin.val (hinj hr); dsimp only at this; omega)
      · intro r; exact hfB _
      · intro r
        dsimp only
        by_cases hrl : r.val + 1 < L'
        · have hmod : (r.val + 1) % L' = r.val + 1 := Nat.mod_eq_of_lt hrl
          have heq1 : (⟨a.val + (r.val + 1) % L', by omega⟩ : Fin L) =
              ⟨((⟨a.val + r.val, by omega⟩ : Fin L).val + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only; rw [hmod, Nat.mod_eq_of_lt (by omega)]; ring)
          rw [heq1]; exact hfE ⟨a.val + r.val, by omega⟩
        · have hmod : (r.val + 1) % L' = 0 := by
            have : r.val + 1 = L' := by omega
            rw [this, Nat.mod_self]
          have hfa : f ⟨a.val + (r.val + 1) % L', by omega⟩ = f a := congrArg f (Fin.ext (by dsimp only; omega))
          have hfb : f ⟨a.val + r.val, by omega⟩ = f b := congrArg f (Fin.ext (by dsimp only; omega))
          rw [hfa, hfb, pair_comm]; exact habE
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact hchord i j hlt hijE hnot.1 hnot.2
    · exact hchord j i hgt (pair_comm (f i) (f j) ▸ hijE) hnot.2 hnot.1
  · rintro (h | h)
    · have hj : j = ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
      rw [hj]; exact hfE i
    · have hi : i = ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
      rw [hi, pair_comm]; exact hfE j

private lemma shortest_cycle_shortcut {E : Spc} {B : Blk} {L : ℕ}
    (hL5 : 5 ≤ L) (hminL : ∀ L', L' < L → ¬ IsCycle E B L')
    {f : Fin L → Pt} (hinj : Function.Injective f) (hfB : ∀ i, f i ∈ B)
    (hfE : ∀ i : Fin L, ({f i, f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Blk) ∈ E)
    {q : Pt} (hqB : q ∈ B) (hqnot : ∀ i : Fin L, q ≠ f i) :
    (univ.filter fun i : Fin L => ({q, f i} : Blk) ∈ E).card ≤ 1 := by
  by_contra! hgt1
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hgt1
  have hiE : ({q, f i} : Blk) ∈ E := (mem_filter.mp hi).2
  have hjE : ({q, f j} : Blk) ∈ E := (mem_filter.mp hj).2
  -- General arc from a to a + d (mod L) of length d + 2 with q appended
  have hshort : ∀ (a : Fin L) (d : ℕ), 1 ≤ d → d + 2 < L →
      ({q, f a} : Blk) ∈ E → ({q, f ⟨(a.val + d) % L, Nat.mod_lt _ (by omega)⟩} : Blk) ∈ E → False := by
    intro a d hd1 hdlt haE hbE
    let L' := d + 2
    refine hminL L' hdlt ⟨by omega, fun r : Fin L' =>
      if h : r.val ≤ d then f ⟨(a.val + r.val) % L, Nat.mod_lt _ (by omega)⟩ else q, ?_, ?_, ?_⟩
    · intro r1 r2 hr
      dsimp only at hr
      split_ifs at hr with h1 h2 h2
      · have hmod := congrArg Fin.val (hinj hr)
        dsimp only at hmod
        have hsub : r1.val = r2.val := by
          have : (a.val + r1.val) % L = (a.val + r2.val) % L := hmod
          by_cases ha1 : a.val + r1.val < L <;> by_cases ha2 : a.val + r2.val < L
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at this; omega
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at this; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        exact Fin.ext hsub
      · exact absurd hr.symm (hqnot _)
      · exact absurd hr (hqnot _)
      · exact Fin.ext (by omega)
    · intro r; dsimp only; split_ifs; exact hfB _; exact hqB
    · intro r
      dsimp only
      by_cases hr1 : r.val < d
      · have hmod : (r.val + 1) % L' = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dif_pos (by omega), dif_pos (by omega)]
        have hstep : (⟨(a.val + (r.val + 1) % L') % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(((a.val + r.val) % L) + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp only; rw [hmod, Nat.add_mod ((a.val + r.val) % L) 1 L, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
        rw [hstep]; exact hfE ⟨(a.val + r.val) % L, Nat.mod_lt _ (by omega)⟩
      · by_cases hr2 : r.val = d
        · have hmod : (r.val + 1) % L' = d + 1 := by rw [hr2]; exact Nat.mod_eq_of_lt (by omega)
          rw [dif_pos (by omega), dif_neg (by omega), hr2, pair_comm]; exact hbE
        · have hr3 : r.val = d + 1 := by omega
          have hmod : (r.val + 1) % L' = 0 := by
            have : r.val + 1 = L' := by omega
            rw [this, Nat.mod_self]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have ha_eq : (⟨(a.val + (r.val + 1) % L') % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = a :=
            Fin.ext (by dsimp only; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
          rw [ha_eq]; exact haE
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · let d1 := j.val - i.val
    let d2 := L - d1
    by_cases hd : d1 + 2 < L
    · have hj_eq : (⟨(i.val + d1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j :=
        Fin.ext (by dsimp only [d1]; rw [Nat.add_sub_cancel' hlt.le, Nat.mod_eq_of_lt j.isLt])
      exact hshort i d1 (by omega) hd hiE (hj_eq ▸ hjE)
    · have hd2 : d2 + 2 < L := by omega
      have hi_eq : (⟨(j.val + d2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
        Fin.ext (by
          dsimp only [d2, d1]
          have : j.val + (L - (j.val - i.val)) = i.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      exact hshort j d2 (by omega) hd2 hjE (hi_eq ▸ hiE)
  · let d1 := i.val - j.val
    let d2 := L - d1
    by_cases hd : d1 + 2 < L
    · have hi_eq : (⟨(j.val + d1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
        Fin.ext (by dsimp only [d1]; rw [Nat.add_sub_cancel' hgt.le, Nat.mod_eq_of_lt i.isLt])
      exact hshort j d1 (by omega) hd hjE (hi_eq ▸ hiE)
    · have hd2 : d2 + 2 < L := by omega
      have hj_eq : (⟨(i.val + d2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j :=
        Fin.ext (by
          dsimp only [d2, d1]
          have : i.val + (L - (i.val - j.val)) = j.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
      exact hshort i d2 (by omega) hd2 hiE (hj_eq ▸ hjE)

private lemma shortest_cycle_le6 {T : Spc} {N : Fin 6 → Spc}
    (hle6 : ∀ v : Pt, dE T N v ≤ 6) {L : ℕ}
    (hL5 : 5 ≤ L) (hminL : ∀ L', L' < L → ¬ IsCycle (E6 T N) (B6 T N) L')
    {f : Fin L → Pt} (hinj : Function.Injective f) (hfB : ∀ i, f i ∈ B6 T N)
    (hfE : ∀ i : Fin L, ({f i, f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Blk) ∈ E6 T N) :
    L ≤ 6 := by
  have hpair : ∀ e ∈ E6 T N, e.card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2
  have hind := shortest_cycle_induced (by omega) hminL hinj hfB hfE hpair
  let C : Blk := univ.image f
  let R : Blk := univ \ C
  have hC_card : C.card = L := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hL12 : L ≤ 12 := by
    have := Fintype.card_le_of_injective f hinj; simpa only [Fintype.card_fin] using this
  have hR_card : R.card = 12 - L := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, hC_card]
  have hC_deg4 : ∀ v ∈ C, (R.filter fun q => ({v, q} : Blk) ∈ E6 T N).card = 4 := fun v hv => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    have hE6 : (univ.filter fun q => ({f i, q} : Blk) ∈ E6 T N).card = 6 := by
      rw [card_Enbrs (f i)]; exact (mem_filter.mp (hfB i)).2
    have hsplit : (univ.filter fun q => ({f i, q} : Blk) ∈ E6 T N) =
        (C.filter fun q => ({f i, q} : Blk) ∈ E6 T N) ∪ (R.filter fun q => ({f i, q} : Blk) ∈ E6 T N) := by
      ext q; simp only [R, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    have hdisj : Disjoint (C.filter fun q => ({f i, q} : Blk) ∈ E6 T N)
        (R.filter fun q => ({f i, q} : Blk) ∈ E6 T N) :=
      disjoint_left.mpr fun q h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    have hC2 : (C.filter fun q => ({f i, q} : Blk) ∈ E6 T N).card = 2 := by
      let j1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
      let j2 : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
      have hj12 : f j1 ≠ f j2 := fun h => by
        have hval := congrArg Fin.val (hinj h)
        dsimp only [j1, j2] at hval
        by_cases hi0 : i.val = 0
        · rw [hi0] at hval; simp only [Nat.zero_add] at hval
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
        · by_cases hil : i.val = L - 1
          · rw [hil] at hval
            have h1 : L - 1 + 1 = L := by omega
            have h2 : L - 1 + L - 1 = (L - 2) + L := by omega
            rw [h1, Nat.mod_self, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · have h2 : i.val + L - 1 = (i.val - 1) + L := by omega
            rw [Nat.mod_eq_of_lt (by omega), h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
      have hset : (C.filter fun q => ({f i, q} : Blk) ∈ E6 T N) = {f j1, f j2} := by
        ext q; simp only [C, mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hijE⟩
          rcases (hind i j).mp hijE with h1 | h2
          · exact Or.inl (congrArg f (Fin.ext h1.symm))
          · refine Or.inr (congrArg f (Fin.ext ?_))
            dsimp only [j2]
            by_cases hjL : j.val + 1 < L
            · rw [Nat.mod_eq_of_lt hjL] at h2
              have : i.val + L - 1 = j.val + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
            · have hj_eq : j.val = L - 1 := by omega
              rw [hj_eq, (by omega : L - 1 + 1 = L), Nat.mod_self] at h2
              rw [← h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega), hj_eq]
        · rintro (rfl | rfl)
          · exact ⟨⟨j1, rfl⟩, (hind i j1).mpr (Or.inl rfl)⟩
          · refine ⟨⟨j2, rfl⟩, (hind i j2).mpr (Or.inr ?_)⟩
            dsimp only [j2]
            by_cases hi0 : i.val = 0
            · have h1 : (i.val + L - 1) % L = L - 1 := by rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [h1, (by omega : L - 1 + 1 = L), Nat.mod_self, hi0]
            · have h1 : (i.val + L - 1) % L = i.val - 1 := by
                rw [(by omega : i.val + L - 1 = (i.val - 1) + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, (by omega : i.val - 1 + 1 = i.val), Nat.mod_eq_of_lt i.isLt]
      rw [hset, card_pair hj12]
    rw [hsplit, card_union_of_disjoint hdisj, hC2] at hE6; omega
  have hsum_eq : ∑ q ∈ R, (C.filter fun v => ({q, v} : Blk) ∈ E6 T N).card = 4 * L := by
    have h1 : ∑ q ∈ R, (C.filter fun v => ({q, v} : Blk) ∈ E6 T N).card =
        ∑ v ∈ C, (R.filter fun q => ({v, q} : Blk) ∈ E6 T N).card := by
      simp only [card_filter]; rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun q _ => by rw [pair_comm]
    rw [h1, sum_congr rfl hC_deg4, sum_const, hC_card, smul_eq_mul, Nat.mul_comm]
  have hsum_le : ∑ q ∈ R, (C.filter fun v => ({q, v} : Blk) ∈ E6 T N).card ≤ 5 * (12 - L) := by
    calc ∑ q ∈ R, (C.filter fun v => ({q, v} : Blk) ∈ E6 T N).card
        ≤ ∑ _q ∈ R, 5 := sum_le_sum fun q hqR => by
          by_cases hqB : q ∈ B6 T N
          · have hqnot : ∀ i : Fin L, q ≠ f i := fun i h =>
              (mem_sdiff.mp hqR).2 (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
            have hsh := shortest_cycle_shortcut hL5 hminL hinj hfB hfE hqB hqnot
            have hcard_eq : (C.filter fun v => ({q, v} : Blk) ∈ E6 T N).card =
                (univ.filter fun i : Fin L => ({q, f i} : Blk) ∈ E6 T N).card := by
              symm; refine card_bij (fun i _ => f i)
                (fun i hi => mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, (mem_filter.mp hi).2⟩)
                (fun _ _ _ _ h => hinj h)
                (fun v hv => by
                  obtain ⟨hvC, hvE⟩ := mem_filter.mp hv
                  obtain ⟨i, _, rfl⟩ := mem_image.mp hvC
                  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hvE⟩, rfl⟩)
            omega
          · have hqle5 : dE T N q ≤ 5 := by
              have h1 := hle6 q
              have hne6 : dE T N q ≠ 6 := fun h => hqB (mem_filter.mpr ⟨mem_univ _, h⟩)
              omega
            calc (C.filter fun v => ({q, v} : Blk) ∈ E6 T N).card
                ≤ (univ.filter fun v => ({q, v} : Blk) ∈ E6 T N).card := card_le_card (filter_subset_filter _ (subset_univ _))
              _ = dE T N q := card_Enbrs q
              _ ≤ 5 := hqle5
      _ = 5 * (12 - L) := by rw [sum_const, hR_card, smul_eq_mul, Nat.mul_comm]
  omega

private lemma exists_min_Compat6 (T : Spc) (c : ↑T → Fin 6) :
    ∃ N : Fin 6 → Spc, Compat6 T c N ∧ ∀ N', Compat6 T c N' → score6 T N ≤ score6 T N' := by
  have h0 : Compat6 T c (fun _ => ∅) := ⟨fun _ => empty_subset _, fun _ _ ha => by simp at ha,
    fun _ _ ha => by simp at ha, fun _ _ _ => disjoint_empty_left _⟩
  have hex : ∃ s : ℕ, ∃ N : Fin 6 → Spc, Compat6 T c N ∧ score6 T N = s :=
    ⟨score6 T (fun _ => ∅), fun _ => ∅, h0, rfl⟩
  obtain ⟨N, hN, hNs⟩ := Nat.find_spec hex
  refine ⟨N, hN, fun N' hN' => ?_⟩
  rw [hNs]
  exact Nat.find_min' hex ⟨N', hN', rfl⟩

private lemma saturatedRecovery_of_forest {T : Spc} (hT : Packing T)
    {c : ↑T → Fin 6} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin 6 → Spc} (hN : Compat6 T c N)
    (hle6 : ∀ v : Pt, dE T N v ≤ 6)
    (hforest : ∀ B ⊆ B6 T N, B.Nonempty → ∃ v ∈ B, (B.filter fun w => ({v, w} : Blk) ∈ E6 T N).card ≤ 1) :
    SaturatedRecovery T := by
  have htrip : Triples (complete T) = T := (complete_props hT).2.2.2.2.1
  have hmemT : ∀ a, a ∈ Triples (complete T) → a ∈ T := fun a ha => by rwa [← htrip]
  let toT : ↑(Triples (complete T)) → ↑T := fun A => ⟨A.1, hmemT A.1 A.2⟩
  let c' : ↑(Triples (complete T)) → Fin 6 := fun A => c (toT A)
  refine ⟨6, by omega, c', N, ?_, hN.hpairs, hN.hmatch, ?_, hN.hunique, ?_, ?_⟩
  · intro A B hAB hne
    exact hc (toT A) (toT B) (fun h => hAB (Subtype.ext (congrArg (Subtype.val : ↑T → Blk) h))) hne
  · intro A e he
    exact hN.havoid (toT A) e he
  · intro v; exact hle6 v
  · intro B hB hBne
    obtain ⟨v, hvB, hv1⟩ := hforest B hB hBne
    refine ⟨v, hvB, le_trans ?_ hv1⟩
    let E := Pairs (complete T) \ (univ : Finset (Fin 6)).biUnion N
    have hE_eq : E = E6 T N := rfl
    have hsub : (E.filter fun e => v ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, d T w) ≤ 6) ⊆
        (B.filter fun w => ({v, w} : Blk) ∈ E6 T N).image (fun w => ({v, w} : Blk)) := by
      intro e he
      obtain ⟨heE, hve, heB, _⟩ := mem_filter.mp he
      have h2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
      obtain ⟨w, _, rfl⟩ := pair_other h2 hve
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨heB (by simp), hE_eq ▸ heE⟩, rfl⟩
    exact (card_le_card hsub).trans card_image_le

end E19H4H3H4H2R1H4R1H1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1

open Finset E19NineStar E19H4H3H4H2R1H4R1H1

/-- No induced 4-cycle in `B6 T N` for a `score6`-minimizer `N`. -/
def H1 : Prop := ∀ (T : Finset (Finset (Fin 12))), Packing T →
  ∀ (x y : Fin 12), y ≠ x → d T x = 1 → d T y = 1 →
  8 ≤ T.card → T.card ≤ 12 →
  ∀ (c : ↑T → Fin 6),
    (∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    (∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2) →
  ∀ (N : Fin 6 → Finset (Finset (Fin 12))),
    Compat6 T c N →
    (∀ N', Compat6 T c N' → score6 T N ≤ score6 T N') →
    (∀ v : Fin 12, dE T N v ≤ 6) →
    (∀ u v w : Fin 12, u ∈ B6 T N → v ∈ B6 T N → w ∈ B6 T N →
      ({u, v} : Finset (Fin 12)) ∈ E6 T N → ({v, w} : Finset (Fin 12)) ∈ E6 T N →
      ({w, u} : Finset (Fin 12)) ∈ E6 T N → False) →
  ∀ (f : Fin 4 → Fin 12), Function.Injective f → (∀ i, f i ∈ B6 T N) →
    (∀ i j : Fin 4, ({f i, f j} : Finset (Fin 12)) ∈ E6 T N ↔
      (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val) →
    False

/-- No induced 5-cycle in `B6 T N` (with no external `B6` shortcut) for a `score6`-minimizer `N`. -/
def H2 : Prop := ∀ (T : Finset (Finset (Fin 12))), Packing T →
  ∀ (x y : Fin 12), y ≠ x → d T x = 1 → d T y = 1 →
  8 ≤ T.card → T.card ≤ 12 →
  ∀ (c : ↑T → Fin 6),
    (∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    (∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2) →
  ∀ (N : Fin 6 → Finset (Finset (Fin 12))),
    Compat6 T c N →
    (∀ N', Compat6 T c N' → score6 T N ≤ score6 T N') →
    (∀ v : Fin 12, dE T N v ≤ 6) →
    (∀ u v w : Fin 12, u ∈ B6 T N → v ∈ B6 T N → w ∈ B6 T N →
      ({u, v} : Finset (Fin 12)) ∈ E6 T N → ({v, w} : Finset (Fin 12)) ∈ E6 T N →
      ({w, u} : Finset (Fin 12)) ∈ E6 T N → False) →
  ∀ (f : Fin 5 → Fin 12), Function.Injective f → (∀ i, f i ∈ B6 T N) →
    (∀ i j : Fin 5, ({f i, f j} : Finset (Fin 12)) ∈ E6 T N ↔
      (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) →
    (∀ q ∈ B6 T N, (∀ i : Fin 5, q ≠ f i) →
      (univ.filter fun i : Fin 5 => ({q, f i} : Finset (Fin 12)) ∈ E6 T N).card ≤ 1) →
    False

/-- No induced 6-cycle in `B6 T N` (with no external `B6` shortcut) for a `score6`-minimizer `N`. -/
def H3 : Prop := ∀ (T : Finset (Finset (Fin 12))), Packing T →
  ∀ (x y : Fin 12), y ≠ x → d T x = 1 → d T y = 1 →
  8 ≤ T.card → T.card ≤ 12 →
  ∀ (c : ↑T → Fin 6),
    (∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    (∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2) →
  ∀ (N : Fin 6 → Finset (Finset (Fin 12))),
    Compat6 T c N →
    (∀ N', Compat6 T c N' → score6 T N ≤ score6 T N') →
    (∀ v : Fin 12, dE T N v ≤ 6) →
    (∀ u v w : Fin 12, u ∈ B6 T N → v ∈ B6 T N → w ∈ B6 T N →
      ({u, v} : Finset (Fin 12)) ∈ E6 T N → ({v, w} : Finset (Fin 12)) ∈ E6 T N →
      ({w, u} : Finset (Fin 12)) ∈ E6 T N → False) →
  ∀ (f : Fin 6 → Fin 12), Function.Injective f → (∀ i, f i ∈ B6 T N) →
    (∀ i j : Fin 6, ({f i, f j} : Finset (Fin 12)) ∈ E6 T N ↔
      (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val) →
    (∀ q ∈ B6 T N, (∀ i : Fin 6, q ≠ f i) →
      (univ.filter fun i : Fin 6 => ({q, f i} : Finset (Fin 12)) ∈ E6 T N).card ≤ 1) →
    False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 T hT x y hyx hx hy h8 h12 ⟨c, hc, hpair⟩
  obtain ⟨N, hN, hmin⟩ := exists_min_Compat6 T c
  have hle6 : ∀ v : Fin 12, dE T N v ≤ 6 := phase1_le6 hT hc hpair hN hmin
  have hno3 : ∀ u v w : Fin 12, u ∈ B6 T N → v ∈ B6 T N → w ∈ B6 T N →
      ({u, v} : Finset (Fin 12)) ∈ E6 T N → ({v, w} : Finset (Fin 12)) ∈ E6 T N →
      ({w, u} : Finset (Fin 12)) ∈ E6 T N → False := fun u v w huB hvB hwB huv hvw hwu =>
    no_triangle hT h8 hc hN hmin hle6 huB hvB hwB huv hvw hwu
  refine saturatedRecovery_of_forest hT hc hN hle6 ?_
  intro B hB hBne
  by_contra hdeg
  push Not at hdeg
  have hpairE : ∀ e ∈ E6 T N, e.card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2
  obtain ⟨L_any, hL_any⟩ := exists_cycle_of_min_deg2 hpairE hBne hdeg
  have hexB6 : ∃ L, IsCycle (E6 T N) (B6 T N) L := by
    obtain ⟨hL3, f, hinj, hfB, hfE⟩ := hL_any
    exact ⟨L_any, hL3, f, hinj, fun i => hB (hfB i), hfE⟩
  obtain ⟨L0, hL0, hminL⟩ :
      ∃ L0, IsCycle (E6 T N) (B6 T N) L0 ∧ ∀ L', L' < L0 → ¬ IsCycle (E6 T N) (B6 T N) L' :=
    ⟨Nat.find hexB6, Nat.find_spec hexB6, fun L' hlt => Nat.find_min hexB6 hlt⟩
  obtain ⟨hL3, f, hinj, hfB, hfE⟩ := hL0
  have hind := shortest_cycle_induced hL3 hminL hinj hfB hfE hpairE
  have hne3 : L0 ≠ 3 := by
    intro h3
    subst h3
    exact hno3 (f 0) (f 1) (f 2) (hfB 0) (hfB 1) (hfB 2) (hfE 0) (hfE 1) (hfE 2)
  by_cases h4 : L0 = 4
  · subst h4
    exact h1 T hT x y hyx hx hy h8 h12 c hc hpair N hN hmin hle6 hno3 f hinj hfB hind
  · have hL5 : 5 ≤ L0 := by omega
    have hLle6 : L0 ≤ 6 := shortest_cycle_le6 hle6 hL5 hminL hinj hfB hfE
    have hsh : ∀ q ∈ B6 T N, (∀ i : Fin L0, q ≠ f i) →
        (univ.filter fun i : Fin L0 => ({q, f i} : Finset (Fin 12)) ∈ E6 T N).card ≤ 1 :=
      fun q hqB hqnot => shortest_cycle_shortcut hL5 hminL hinj hfB hfE hqB hqnot
    by_cases h5 : L0 = 5
    · subst h5
      exact h2 T hT x y hyx hx hy h8 h12 c hc hpair N hN hmin hle6 hno3 f hinj hfB hind hsh
    · have h6 : L0 = 6 := by omega
      subst h6
      exact h3 T hT x y hyx hx hy h8 h12 c hc hpair N hN hmin hle6 hno3 f hinj hfB hind hsh

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
