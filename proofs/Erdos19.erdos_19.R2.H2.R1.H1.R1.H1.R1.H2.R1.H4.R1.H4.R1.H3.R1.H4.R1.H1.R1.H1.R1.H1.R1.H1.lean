import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-! Proof of H1.R1.H1.R1.H1.R1.H1: unique degree-1 packing with 10 ≤ |T| ≤ 12 and PairedSix at k = 6. -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace E19H4H3H4H1R1H1R1H1R1H1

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

/- Phase 1: Elementary proof that an `over6`-minimizer has `∀ v, dE T N v ≤ 6` -/

private lemma phase1_exists {T : Spc} (hT : Packing T)
    {x : Pt} (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2) :
    ∃ N : Fin 6 → Spc, Compat6 T c N ∧ ∀ v : Pt, dE T N v ≤ 6 := by
  have h0 : Compat6 T c (fun _ : Fin 6 => (∅ : Spc)) :=
    ⟨fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
      fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _⟩
  let P (m : ℕ) : Prop := ∃ N : Fin 6 → Spc, Compat6 T c N ∧ over6 T N = m
  have hEx : ∃ m, P m := ⟨over6 T (fun _ => ∅), _, h0, rfl⟩
  obtain ⟨N, hN, hm⟩ := Nat.find_spec hEx
  have hmin : ∀ N' : Fin 6 → Spc, Compat6 T c N' → over6 T N ≤ over6 T N' := fun N' hN' =>
    hm.symm ▸ Nat.find_min' hEx ⟨N', hN', rfl⟩
  refine ⟨N, hN, ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨u, hu7⟩ := hnot
  have hMove1 : ∀ w, ({u, w} : Blk) ∈ E6 T N → Disjoint (freeCols c N u) (freeCols c N w) := fun w hwE => by
    rw [disjoint_left]; intro i hiu hiw
    obtain ⟨N', hN', hdE'⟩ := move1_step hN hwE hiu hiw
    have hle := hmin N' hN'
    have hlt : over6 T N' < over6 T N := sum_lt_sum (fun v _ => by rw [hdE' v]; split_ifs <;> omega)
      ⟨u, mem_univ u, by rw [hdE' u, if_pos (by simp)]; omega⟩
    omega
  have hMove2 : ∀ w z i, ({u, w} : Blk) ∈ E6 T N → i ∈ freeCols c N u →
      ({w, z} : Blk) ∈ N i → Disjoint (freeCols c N w) (freeCols c N z) := fun w z i huwE hiu hwz => by
    rw [disjoint_left]; intro j hjw hjz
    obtain ⟨N', hN', hdE'⟩ := move2_step hN huwE hiu hwz hjw hjz
    have hle := hmin N' hN'
    have hlt : over6 T N' < over6 T N := sum_lt_sum (fun v _ => by rw [hdE' v]; split_ifs <;> omega)
      ⟨u, mem_univ u, by rw [hdE' u, if_pos (by simp)]; omega⟩
    omega
  have hMove3 : ∀ w z i, ({u, w} : Blk) ∈ E6 T N → i ∈ freeCols c N u →
      ({w, z} : Blk) ∈ N i → 6 ≤ dE T N z := fun w z i huwE hiu hwz => by
    by_contra! hz5
    obtain ⟨N', hN', hdE'⟩ := move3_step hN huwE hiu hwz
    have hle := hmin N' hN'
    have hlt : over6 T N' < over6 T N := sum_lt_sum (fun v _ => by
        rw [hdE' v]
        by_cases hvu : v = u
        · subst hvu; simp; omega
        · by_cases hvz : v = z
          · subst hvz; simp [hvu]; omega
          · simp [hvu, hvz])
      ⟨u, mem_univ u, by rw [hdE' u, if_pos rfl]; omega⟩
    omega
  have hge6_deg : ∀ v : Pt, 6 ≤ dE T N v → (v = x ∧ degN N v ≤ 3) ∨ (v ≠ x ∧ d T v = 2 ∧ degN N v ≤ 1) := fun v hv => by
    have he := dE_eq hT hN v
    by_cases hvx : v = x
    · subst hvx; left; rw [hx] at he; exact ⟨rfl, by omega⟩
    · right
      have hd2 : 2 ≤ d T v := by have := Packing.full hT v; have hne : d T v ≠ 1 := fun h => hvx (huniq v h); omega
      exact ⟨hvx, by omega, by omega⟩
  let Y : Blk := univ.filter fun w : Pt => ({u, w} : Blk) ∈ E6 T N
  let F : Finset (Fin 6) := freeCols c N u
  have hY_card : Y.card = dE T N u := by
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
  have hmatch_Y : ∀ i ∈ F, ∀ w ∈ Y \ tVerts c i, ∃ z : Pt, z ≠ w ∧ ({w, z} : Blk) ∈ N i := fun i hiF w hw => by
    obtain ⟨hwY, hwnot⟩ := mem_sdiff.mp hw
    have huwE : ({u, w} : Blk) ∈ E6 T N := (mem_filter.mp hwY).2
    have hnot_free : i ∉ freeCols c N w := fun h => disjoint_left.mp (hMove1 w huwE) hiF h
    have hused : i ∈ usedCols c N w := by
      by_contra h; exact hnot_free (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    rcases mem_union.mp hused with ht | hn
    · exact absurd (mem_tVerts_iff.mpr ht) hwnot
    · obtain ⟨e, heNi, hwe⟩ := mem_nCols_iff.mp hn
      have h2 := (mem_filter.mp (hN.hpairs i heNi)).2
      obtain ⟨z, hzw, rfl⟩ := pair_other h2 hwe
      exact ⟨z, hzw, heNi⟩
  by_cases hux : u = x
  · have heu := dE_eq hT hN u
    rw [hux, hx] at heu
    have hF_card : 3 ≤ F.card := by
      have hfc := card_freeCols hc hN u
      rw [hux, hx] at hfc
      rw [hux] at hu7
      have hFeq : F = freeCols c N x := by simp [F, hux]
      rw [hFeq]; omega
    have hlow : 3 ≤ ∑ i ∈ F, (Y \ tVerts c i).card := by
      calc 3 ≤ ∑ _i ∈ F, 1 := by rw [sum_const, smul_eq_mul, mul_one]; exact hF_card
        _ ≤ ∑ i ∈ F, (Y \ tVerts c i).card := sum_le_sum fun i _ => by
            have h1 := card_sdiff_add_card_inter Y (tVerts c i)
            have h2 := (card_le_card (inter_subset_right (s₁ := Y) (s₂ := tVerts c i))).trans (card_tVerts_le6 hT hpair i)
            rw [hY_card] at h1; omega
    let NT_u : Blk := univ.filter fun z : Pt => z ≠ u ∧ ∃ t ∈ T, u ∈ t ∧ z ∈ t
    have hNT_u_card : NT_u.card = 2 := by
      have hdu1 : (T.filter fun t => u ∈ t).card = 1 := hux ▸ hx
      obtain ⟨tu, htu⟩ := card_eq_one.mp hdu1
      have htu_in : tu ∈ T.filter fun t => u ∈ t := by rw [htu]; exact mem_singleton_self tu
      have htuT : tu ∈ T := (mem_filter.mp htu_in).1
      have hutu : u ∈ tu := (mem_filter.mp htu_in).2
      have heq : NT_u = tu.erase u := by
        ext z; simp only [NT_u, mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨hzu, t, htT, hut, hzt⟩
          have ht : t = tu := mem_singleton.mp (htu ▸ mem_filter.mpr ⟨htT, hut⟩)
          exact ⟨hzu, ht ▸ hzt⟩
        · rintro ⟨hzu, hzt⟩; exact ⟨hzu, tu, htuT, hutu, hzt⟩
      rw [heq, card_erase_of_mem hutu, Packing.size hT tu htuT]
    let Pairs_YW := F.sigma (fun i => Y \ tVerts c i)
    have hPairs_card : Pairs_YW.card = ∑ i ∈ F, (Y \ tVerts c i).card := card_sigma _ _
    have hpick : ∀ p ∈ Pairs_YW, ∃ z ∈ NT_u, ({p.2, z} : Blk) ∈ N p.1 := fun p hp => by
      obtain ⟨hiF, hw⟩ := mem_sigma.mp hp
      obtain ⟨hwY, _⟩ := mem_sdiff.mp hw
      have huwE : ({u, p.2} : Blk) ∈ E6 T N := (mem_filter.mp hwY).2
      obtain ⟨z, _, hwz⟩ := hmatch_Y p.1 hiF p.2 hw
      have hz6 : 6 ≤ dE T N z := hMove3 p.2 z p.1 huwE hiF hwz
      have hzu : z ≠ u := fun h => by
        subst h; exact (mem_sdiff.mp hiF).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{p.2, z}, hwz, by simp⟩))
      have hzR : d T z = 2 ∧ degN N z ≤ 1 := by
        rcases hge6_deg z hz6 with ⟨hzx, _⟩ | ⟨_, h2, h1⟩
        · exact absurd (hzx.trans hux.symm) hzu
        · exact ⟨h2, h1⟩
      have hznotY : z ∉ Y := fun hzY => by
        have huzE : ({u, z} : Blk) ∈ E6 T N := (mem_filter.mp hzY).2
        have hzw' : ({z, p.2} : Blk) ∈ N p.1 := by rwa [pair_comm]
        have hw6 : 6 ≤ dE T N p.2 := hMove3 z p.2 p.1 huzE hiF hzw'
        have hwu : p.2 ≠ u := fun h => by
          have h2 := (mem_filter.mp (mem_sdiff.mp huwE).1).2
          rw [h, pair_eq_singleton, card_singleton] at h2; omega
        have hwR : d T p.2 = 2 ∧ degN N p.2 ≤ 1 := by
          rcases hge6_deg p.2 hw6 with ⟨hwx, _⟩ | ⟨_, h2, h1⟩
          · exact absurd (hwx.trans hux.symm) hwu
          · exact ⟨h2, h1⟩
        have hfw : 3 ≤ (freeCols c N p.2).card := by have := card_freeCols hc hN p.2; omega
        have hfz : 3 ≤ (freeCols c N z).card := by have := card_freeCols hc hN z; omega
        have hdisj := hMove2 p.2 z p.1 huwE hiF hwz
        have hsub : freeCols c N p.2 ∪ freeCols c N z ⊆ univ.erase p.1 := by
          intro j hj; refine mem_erase.mpr ⟨?_, mem_univ _⟩
          rintro rfl
          rcases mem_union.mp hj with h | h
          · exact (mem_sdiff.mp h).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{p.2, z}, hwz, by simp⟩))
          · exact (mem_sdiff.mp h).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{p.2, z}, hwz, by simp⟩))
        have hc' := card_le_card hsub
        rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ p.1), card_univ, Fintype.card_fin] at hc'
        omega
      have hnotN_uz : ({u, z} : Blk) ∉ U6 N := fun huzU => by
        have hwu : p.2 ≠ u := fun h => by
          have h2 := (mem_filter.mp (mem_sdiff.mp huwE).1).2
          rw [h, pair_eq_singleton, card_singleton] at h2; omega
        have hwzU : ({p.2, z} : Blk) ∈ U6 N := mem_biUnion.mpr ⟨p.1, mem_univ _, hwz⟩
        have hne_e : ({u, z} : Blk) ≠ {p.2, z} := fun heq => by
          have huin : u ∈ ({p.2, z} : Blk) := heq ▸ (by simp)
          rcases mem_insert.mp huin with h' | h'; exact hwu h'.symm; exact hzu (mem_singleton.mp h').symm
        have hsub2 : ({({u, z} : Blk), {p.2, z}} : Spc) ⊆ (U6 N).filter fun e => z ∈ e := by
          intro e he; rcases mem_insert.mp he with rfl | he'
          · exact mem_filter.mpr ⟨huzU, by simp⟩
          · rw [mem_singleton.mp he']; exact mem_filter.mpr ⟨hwzU, by simp⟩
        have hc2 := card_le_card hsub2; rw [card_pair hne_e] at hc2
        change 2 ≤ degN N z at hc2; omega
      have hnotP_uz : ({u, z} : Blk) ∉ Pairs (complete T) := fun huzP =>
        hznotY (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨huzP, hnotN_uz⟩⟩)
      have hexT : ∃ t ∈ T, u ∈ t ∧ z ∈ t := by
        by_contra hno; push Not at hno
        exact hnotP_uz ((pair_mem_P_iff hT hzu.symm).mpr fun t ht h => hno t ht h.1 h.2)
      exact ⟨z, mem_filter.mpr ⟨mem_univ _, hzu, hexT⟩, hwz⟩
    choose g hg using hpick
    have hinj : Set.InjOn (fun p : Σ _ : Fin 6, Pt => if h : p ∈ Pairs_YW then g p h else u) Pairs_YW := by
      intro p1 h1 p2 h2 heq
      have h1' : p1 ∈ Pairs_YW := Finset.mem_coe.mp h1
      have h2' : p2 ∈ Pairs_YW := Finset.mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      set z := g p1 h1'
      have hz1 : ({p1.2, z} : Blk) ∈ N p1.1 := (hg p1 h1').2
      have hz2 : ({p2.2, z} : Blk) ∈ N p2.1 := by rw [heq]; exact (hg p2 h2').2
      have hz6 : 6 ≤ dE T N z := hMove3 p1.2 z p1.1 (mem_filter.mp (mem_sdiff.mp (mem_sigma.mp h1').2).1).2 (mem_sigma.mp h1').1 hz1
      have hzu : z ≠ u := (mem_filter.mp (hg p1 h1').1).2.1
      have hzdeg1 : degN N z ≤ 1 := by
        rcases hge6_deg z hz6 with ⟨hzx, _⟩ | ⟨_, _, h1'⟩
        · exact absurd (hzx.trans hux.symm) hzu
        · exact h1'
      have he_eq : ({p1.2, z} : Blk) = {p2.2, z} := by
        by_contra hne
        have hsub2 : ({({p1.2, z} : Blk), {p2.2, z}} : Spc) ⊆ (U6 N).filter fun e => z ∈ e := by
          intro e he; rcases mem_insert.mp he with rfl | he'
          · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p1.1, mem_univ _, hz1⟩, by simp⟩
          · rw [mem_singleton.mp he']; exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p2.1, mem_univ _, hz2⟩, by simp⟩
        have hc2 := card_le_card hsub2; rw [card_pair hne] at hc2
        change 2 ≤ degN N z at hc2; omega
      have hcol_eq : p1.1 = p2.1 := by
        by_contra hne
        exact disjoint_left.mp (hN.hunique p1.1 p2.1 hne) hz1 (he_eq ▸ hz2)
      have hv_eq : p1.2 = p2.2 := by
        have hne1 : p1.2 ≠ z := fun h => by
          have h2' := (mem_filter.mp (hN.hpairs p1.1 hz1)).2
          rw [h, pair_eq_singleton, card_singleton] at h2'; omega
        have hin : p1.2 ∈ ({p2.2, z} : Blk) := he_eq ▸ (by simp)
        rcases mem_insert.mp hin with h' | h'; exact h'; exact absurd (mem_singleton.mp h') hne1
      cases p1; cases p2; simp only at hcol_eq hv_eq; subst hcol_eq; subst hv_eq; rfl
    have hsub_img : Pairs_YW.image (fun p => if h : p ∈ Pairs_YW then g p h else u) ⊆ NT_u := by
      intro z hz; obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      rw [dif_pos hp]; exact (hg p hp).1
    have hle2 := card_le_card hsub_img
    rw [card_image_of_injOn hinj, hPairs_card, hNT_u_card] at hle2
    omega
  · have hdu : d T u = 2 ∧ degN N u = 0 := by
      have heu := dE_eq hT hN u
      have hd2 : 2 ≤ d T u := by have := Packing.full hT u; have hne : d T u ≠ 1 := fun h => hux (huniq u h); omega
      omega
    have hY7 : Y.card = 7 := by rw [hY_card]; have := dE_eq hT hN u; omega
    have hF4 : F.card = 4 := by
      have hfc := card_freeCols hc hN u
      change F.card + d T u + degN N u = 6 at hfc; omega
    have hpair_ge3 : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → 3 ≤ (Y \ tVerts c i).card + (Y \ tVerts c j).card := fun i _ j _ hij => by
      have hi := card_sdiff_add_card_inter Y (tVerts c i)
      have hj := card_sdiff_add_card_inter Y (tVerts c j)
      have hu := card_union_add_card_inter (Y ∩ tVerts c i) (Y ∩ tVerts c j)
      have hleY : ((Y ∩ tVerts c i) ∪ (Y ∩ tVerts c j)).card ≤ Y.card :=
        card_le_card (union_subset inter_subset_left inter_subset_left)
      have hint : ((Y ∩ tVerts c i) ∩ (Y ∩ tVerts c j)).card ≤ 4 :=
        (card_le_card (fun v hv => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2,
          (mem_inter.mp (mem_inter.mp hv).2).2⟩)).trans (inter4_tVerts hT hpair hij)
      omega
    have heach_ge1 : ∀ i ∈ F, 1 ≤ (Y \ tVerts c i).card := fun i _ => by
      have hi := card_sdiff_add_card_inter Y (tVerts c i)
      have h6 := (card_le_card (inter_subset_right (s₁ := Y) (s₂ := tVerts c i))).trans (card_tVerts_le6 hT hpair i)
      omega
    have hlow7 : 7 ≤ ∑ i ∈ F, (Y \ tVerts c i).card := by
      let Small := F.filter fun i => (Y \ tVerts c i).card ≤ 1
      have hSmall_le1 : Small.card ≤ 1 := by
        by_contra! h2
        obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h2
        have h1 := (mem_filter.mp hi).2; have h2' := (mem_filter.mp hj).2
        have h3 := hpair_ge3 i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
        omega
      have hsplit : ∑ i ∈ F, (Y \ tVerts c i).card =
          (∑ i ∈ Small, (Y \ tVerts c i).card) + ∑ i ∈ F \ Small, (Y \ tVerts c i).card := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
      have hs1 : Small.card ≤ ∑ i ∈ Small, (Y \ tVerts c i).card := by
        calc Small.card = ∑ _i ∈ Small, 1 := by simp
          _ ≤ _ := sum_le_sum fun i hi => heach_ge1 i (mem_filter.mp hi).1
      have hs2 : 2 * (F \ Small).card ≤ ∑ i ∈ F \ Small, (Y \ tVerts c i).card := by
        calc 2 * (F \ Small).card = ∑ _i ∈ F \ Small, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ _ := sum_le_sum fun i hi => by
              have hnot : ¬ (Y \ tVerts c i).card ≤ 1 := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, h⟩)
              omega
      have hc := card_sdiff_add_card_eq_card (show Small ⊆ F from filter_subset _ _)
      omega
    have hY_le5 : ∀ w ∈ Y, w ≠ x → dE T N w ≤ 5 := fun w hwY hwx => by
      have hdisj := hMove1 w (mem_filter.mp hwY).2
      have hcard := card_le_univ (freeCols c N w ∪ F)
      rw [card_union_of_disjoint hdisj.symm, hF4, Fintype.card_fin] at hcard
      have hf := card_freeCols hc hN w
      have he := dE_eq hT hN w
      have hd2 : 2 ≤ d T w := by have := Packing.full hT w; have hne : d T w ≠ 1 := fun h => hwx (huniq w h); omega
      omega
    let Bu : Blk := univ \ insert u Y
    have hu_notY : u ∉ Y := fun h => by
      have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).2).1).2
      rw [pair_eq_singleton, card_singleton] at h2; omega
    have hBu_card : Bu.card = 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hu_notY, hY7]
    let Pairs_YW := F.sigma (fun i => Y \ tVerts c i)
    have hpick : ∀ p ∈ Pairs_YW, ∃ z ∈ Bu, 6 ≤ dE T N z ∧ ({p.2, z} : Blk) ∈ N p.1 := fun p hp => by
      obtain ⟨hiF, hw⟩ := mem_sigma.mp hp
      obtain ⟨hwY, _⟩ := mem_sdiff.mp hw
      have huwE : ({u, p.2} : Blk) ∈ E6 T N := (mem_filter.mp hwY).2
      obtain ⟨z, hzw, hwz⟩ := hmatch_Y p.1 hiF p.2 hw
      have hz6 : 6 ≤ dE T N z := hMove3 p.2 z p.1 huwE hiF hwz
      have hzu : z ≠ u := fun h => by
        subst h; exact (mem_sdiff.mp hiF).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{p.2, z}, hwz, by simp⟩))
      have hznotY : z ∉ Y := fun hzY => by
        by_cases hzx : z = x
        · have hwx : p.2 ≠ x := fun h => hzw (hzx.trans h.symm)
          have hw6 : 6 ≤ dE T N p.2 := hMove3 z p.2 p.1 (mem_filter.mp hzY).2 hiF (by rwa [pair_comm])
          have hw5 := hY_le5 p.2 hwY hwx
          omega
        · have hz5 := hY_le5 z hzY hzx
          omega
      refine ⟨z, mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩, hz6, hwz⟩
      rcases mem_insert.mp h with rfl | h'; exact hzu rfl; exact hznotY h'
    choose g hg using hpick
    let GoodBu := Bu.filter fun z => 6 ≤ dE T N z
    let Target := GoodBu.sigma (fun z => nCols N z)
    have hTarget_le6 : Target.card ≤ 6 := by
      rw [card_sigma]
      have hterm : ∀ z ∈ GoodBu, (nCols N z).card ≤ if z = x then 3 else 1 := fun z hz => by
        rw [card_nCols hN z]
        rcases hge6_deg z (mem_filter.mp hz).2 with ⟨hzx, h3⟩ | ⟨hzx, _, h1⟩
        · rw [if_pos hzx]; exact h3
        · rw [if_neg hzx]; exact h1
      calc ∑ z ∈ GoodBu, (nCols N z).card
          ≤ ∑ z ∈ GoodBu, (if z = x then 3 else 1) := sum_le_sum hterm
        _ ≤ ∑ z ∈ Bu, (if z = x then 3 else 1) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
        _ ≤ 6 := by
            by_cases hxBu : x ∈ Bu
            · rw [← add_sum_erase Bu _ hxBu, if_pos rfl]
              have hrest : ∑ z ∈ Bu.erase x, (if z = x then 3 else 1) = (Bu.erase x).card := by
                rw [sum_congr rfl fun z hz => if_neg (mem_erase.mp hz).1, sum_const, smul_eq_mul, mul_one]
              rw [hrest, card_erase_of_mem hxBu, hBu_card]
            · have hall : ∑ z ∈ Bu, (if z = x then 3 else 1) = Bu.card := by
                rw [sum_congr rfl fun z hz => if_neg (fun h : z = x => hxBu (h ▸ hz)), sum_const, smul_eq_mul, mul_one]
              rw [hall, hBu_card]; omega
    let fn : (Σ _ : Fin 6, Pt) → (Σ _ : Pt, Fin 6) := fun p => if h : p ∈ Pairs_YW then ⟨g p h, p.1⟩ else ⟨u, 0⟩
    have hsub_T : Pairs_YW.image fn ⊆ Target := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      simp only [fn, dif_pos hp]
      obtain ⟨hzBu, hz6, hwz⟩ := hg p hp
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hzBu, hz6⟩, mem_nCols_iff.mpr ⟨{p.2, g p hp}, hwz, by simp⟩⟩
    have hinj : Set.InjOn fn Pairs_YW := by
      intro p1 h1 p2 h2 heq
      have h1' : p1 ∈ Pairs_YW := Finset.mem_coe.mp h1
      have h2' : p2 ∈ Pairs_YW := Finset.mem_coe.mp h2
      dsimp only [fn] at heq; rw [dif_pos h1', dif_pos h2', Sigma.mk.inj_iff] at heq
      obtain ⟨hz_eq, hi_eq⟩ := heq
      rw [heq_eq_eq] at hi_eq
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

/- Phase 2: Lex(|B6|, |U6|)-minimizer has no 3-path in B6, hence B6 is a forest -/

private lemma B6_vertex_info {T : Spc} (hT : Packing T) {x : Pt} (hx : d T x = 1)
    (huniq : ∀ y, d T y = 1 → y = x) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin 6 → Spc} (hN : Compat6 T c N) (_hle6 : ∀ v, dE T N v ≤ 6)
    {v : Pt} (hv : dE T N v = 6) :
    (v = x ∧ degN N v = 3 ∧ (freeCols c N v).card = 2) ∨
    (v ≠ x ∧ d T v = 2 ∧ degN N v = 1 ∧ (freeCols c N v).card = 3) := by
  have he := dE_eq hT hN v
  have hf := card_freeCols hc hN v
  by_cases hvx : v = x
  · subst hvx; left; rw [hx] at he hf; exact ⟨rfl, by omega, by omega⟩
  · right
    have hd2 : 2 ≤ d T v := by have := Packing.full hT v; have hne : d T v ≠ 1 := fun h => hvx (huniq v h); omega
    have hge2 : d T v = 2 := by omega
    exact ⟨hvx, hge2, by omega, by omega⟩

private lemma compl_freeCols_eq {A B : Finset (Fin 6)} (hA : A.card = 3) (hB : B.card = 3)
    (hdisj : Disjoint A B) : B = univ \ A := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro i hi; exact mem_sdiff.mpr ⟨mem_univ _, fun hiA => disjoint_left.mp hdisj hiA hi⟩
  · rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hA, hB]

private lemma unique_N_nbr {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc} (hN : Compat6 T c N)
    {v : Pt} (hd1 : degN N v = 1) :
    ∃ (n : Pt) (col : Fin 6), n ≠ v ∧ ({v, n} : Blk) ∈ N col ∧
      ∀ (w : Pt) (i : Fin 6), ({v, w} : Blk) ∈ N i → w = n ∧ i = col := by
  have hpos : 0 < (nCols N v).card := by rw [card_nCols hN v]; omega
  obtain ⟨col, hcol⟩ := card_pos.mp hpos
  obtain ⟨e, heN, hve⟩ := mem_nCols_iff.mp hcol
  have h2 := (mem_filter.mp (hN.hpairs col heN)).2
  obtain ⟨n, hnv, rfl⟩ := pair_other h2 hve
  refine ⟨n, col, hnv, heN, fun w i hwi => ?_⟩
  have hicol : i = col := by
    have hcard1 : (nCols N v).card = 1 := by rw [card_nCols hN v]; exact hd1
    obtain ⟨c0, hc0⟩ := card_eq_one.mp hcard1
    have h1 : i = c0 := mem_singleton.mp (hc0 ▸ mem_nCols_iff.mpr ⟨{v, w}, hwi, by simp⟩)
    have h2' : col = c0 := mem_singleton.mp (hc0 ▸ hcol)
    exact h1.trans h2'.symm
  subst hicol
  have heq : ({v, w} : Blk) = {v, n} := by
    by_contra hne
    exact disjoint_left.mp (hN.hmatch i _ hwi _ heN hne) (mem_insert_self v {w}) (mem_insert_self v {n})
  have hwn : w = n := by
    have hne : w ≠ v := fun h => by
      have h2' := (mem_filter.mp (hN.hpairs i hwi)).2
      rw [h, pair_eq_singleton, card_singleton] at h2'; omega
    have hin : w ∈ ({v, n} : Blk) := heq ▸ (by simp)
    rcases mem_insert.mp hin with h' | h'; exact absurd h' hne; exact mem_singleton.mp h'
  exact ⟨hwn, rfl⟩

/- Subcase 2a: 3-path v0 - v1 - v2 - v3 in B6 with v0, v1, v2 ≠ x and v3 = x is impossible -/
private lemma no_path3_x_end {T : Spc} (hT : Packing T)
    {x : Pt} (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Fin 6} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin 6 → Spc} (hN : Compat6 T c N) (hle6 : ∀ v, dE T N v ≤ 6)
    (hM1 : ∀ u ∈ B6 T N, ∀ w, ({u, w} : Blk) ∈ E6 T N → Disjoint (freeCols c N u) (freeCols c N w))
    (hM2 : ∀ u ∈ B6 T N, ∀ w z i, ({u, w} : Blk) ∈ E6 T N → i ∈ freeCols c N u →
      ({w, z} : Blk) ∈ N i → Disjoint (freeCols c N w) (freeCols c N z))
    (hM3 : ∀ u ∈ B6 T N, ∀ w z i, ({u, w} : Blk) ∈ E6 T N → i ∈ freeCols c N u →
      ({w, z} : Blk) ∈ N i → 5 ≤ dE T N z)
    {v0 v1 v2 : Pt} (h0B : v0 ∈ B6 T N) (h1B : v1 ∈ B6 T N) (h2B : v2 ∈ B6 T N) (hxB : x ∈ B6 T N)
    (h0x : v0 ≠ x) (h1x : v1 ≠ x) (h2x : v2 ≠ x) (h02 : v0 ≠ v2)
    (he01 : ({v0, v1} : Blk) ∈ E6 T N) (he12 : ({v1, v2} : Blk) ∈ E6 T N) (he2x : ({v2, x} : Blk) ∈ E6 T N) :
    False := by
  have hi0 := (B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp h0B).2).resolve_left (fun h => h0x h.1)
  have hi1 := (B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp h1B).2).resolve_left (fun h => h1x h.1)
  have hi2 := (B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp h2B).2).resolve_left (fun h => h2x h.1)
  have hix := (B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp hxB).2).resolve_right (fun h => h.1 rfl)
  set A := freeCols c N v0
  set B := freeCols c N v1
  have hAB_disj : Disjoint A B := hM1 v0 h0B v1 he01
  have hB_eq : B = univ \ A := compl_freeCols_eq hi0.2.2.2 hi1.2.2.2 hAB_disj
  have hF2_eq : freeCols c N v2 = A := by
    have hd := hM1 v1 h1B v2 he12
    have h1 := compl_freeCols_eq hi1.2.2.2 hi2.2.2.2 hd
    rw [hB_eq] at h1; ext i; simp [h1]
  have hFx_subB : freeCols c N x ⊆ B := by
    intro i hi
    have hnotA : i ∉ A := fun hiA => disjoint_left.mp (hM1 v2 h2B x he2x) (hF2_eq ▸ hiA) hi
    rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
  -- Unique N-neighbors n0, n1, n2 of v0, v1, v2
  obtain ⟨n0, c0, hn0_ne, hn0_mem, hn0_uniq⟩ := unique_N_nbr hN hi0.2.2.1
  obtain ⟨n1, c1, hn1_ne, hn1_mem, _⟩ := unique_N_nbr hN hi1.2.2.1
  obtain ⟨n2, c2, hn2_ne, hn2_mem, hn2_uniq⟩ := unique_N_nbr hN hi2.2.2.1
  have hc0B : c0 ∈ B := by
    rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
      (mem_sdiff.mp h).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{v0, n0}, hn0_mem, by simp⟩))⟩
  have hc2B : c2 ∈ B := by
    rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
      (mem_sdiff.mp (hF2_eq ▸ h)).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{v2, n2}, hn2_mem, by simp⟩))⟩
  have hc1A : c1 ∈ A := by
    by_contra hnotA
    have h1B' : c1 ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
    exact (mem_sdiff.mp h1B').2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{v1, n1}, hn1_mem, by simp⟩))
  have hn0_freeB : freeCols c N n0 ⊆ B := fun i hi => by
    have hd := hM2 v1 h1B v0 n0 c0 (by rwa [pair_comm]) hc0B hn0_mem
    rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, fun hiA => disjoint_left.mp hd hiA hi⟩
  have hn2_freeB : freeCols c N n2 ⊆ B := fun i hi => by
    have hd := hM2 v1 h1B v2 n2 c2 he12 hc2B hn2_mem
    rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, fun hiA => disjoint_left.mp hd (hF2_eq ▸ hiA) hi⟩
  have hn1_freeA : freeCols c N n1 ⊆ A := fun i hi => by
    have hd := hM2 v0 h0B v1 n1 c1 he01 hc1A hn1_mem
    by_contra hnotA
    have hiB : i ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
    exact disjoint_left.mp hd hiB hi
  have hn1_prot : 5 ≤ dE T N n1 := hM3 v0 h0B v1 n1 c1 he01 hc1A hn1_mem
  have hn1_fpos : 1 ≤ (freeCols c N n1).card := by
    have := dE_eq hT hN n1; have := card_freeCols hc hN n1; have := Packing.full hT n1; omega
  -- Helper: any w with freeCols w ∩ A ≠ ∅ and w ≠ v0, w ≠ v2 lies in NT(v0) ∩ NT(v2)
  let NT02 := univ.filter fun w : Pt => w ≠ v0 ∧ w ≠ v2 ∧
    (∃ t ∈ T, v0 ∈ t ∧ w ∈ t) ∧ (∃ t ∈ T, v2 ∈ t ∧ w ∈ t)
  have hmem_NT02 : ∀ w : Pt, w ≠ v0 → w ≠ v2 → (freeCols c N w ∩ A).Nonempty → w ∈ NT02 := fun w hw0 hw2 ⟨i, hi⟩ => by
    obtain ⟨hiw, hiA⟩ := mem_inter.mp hi
    have hnotE0 : ({v0, w} : Blk) ∉ E6 T N := fun hE => disjoint_left.mp (hM1 v0 h0B w hE) hiA hiw
    have hnotE2 : ({v2, w} : Blk) ∉ E6 T N := fun hE => disjoint_left.mp (hM1 v2 h2B w hE) (hF2_eq ▸ hiA) hiw
    have hnotN0 : ({v0, w} : Blk) ∉ U6 N := fun hU => by
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU
      have hwn0 := (hn0_uniq w j hj).1
      exact disjoint_left.mp hAB_disj hiA (hn0_freeB (hwn0 ▸ hiw))
    have hnotN2 : ({v2, w} : Blk) ∉ U6 N := fun hU => by
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU
      have hwn2 := (hn2_uniq w j hj).1
      exact disjoint_left.mp hAB_disj hiA (hn2_freeB (hwn2 ▸ hiw))
    have hT0 : ∃ t ∈ T, v0 ∈ t ∧ w ∈ t := by
      by_contra hno; push Not at hno
      exact hnotE0 (mem_sdiff.mpr ⟨(pair_mem_P_iff hT hw0.symm).mpr fun t ht h => hno t ht h.1 h.2, hnotN0⟩)
    have hT2 : ∃ t ∈ T, v2 ∈ t ∧ w ∈ t := by
      by_contra hno; push Not at hno
      exact hnotE2 (mem_sdiff.mpr ⟨(pair_mem_P_iff hT hw2.symm).mpr fun t ht h => hno t ht h.1 h.2, hnotN2⟩)
    exact mem_filter.mpr ⟨mem_univ _, hw0, hw2, hT0, hT2⟩
  -- {v0, v2} is in a common triple => |NT02| ≤ 2
  have hsh02 : ∃ t ∈ T, v0 ∈ t ∧ v2 ∈ t := by
    have hnotE : ({v0, v2} : Blk) ∉ E6 T N := fun hE => by
      obtain ⟨i, hiA⟩ := card_pos.mp (by omega : 0 < A.card)
      exact disjoint_left.mp (hM1 v0 h0B v2 hE) hiA (hF2_eq ▸ hiA)
    have hnotN : ({v0, v2} : Blk) ∉ U6 N := fun hU => by
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU
      have h2n0 := (hn0_uniq v2 j hj).1
      obtain ⟨i, hiA⟩ := card_pos.mp (by omega : 0 < A.card)
      exact disjoint_left.mp hAB_disj hiA (hn0_freeB (h2n0 ▸ (hF2_eq ▸ hiA)))
    by_contra hno; push Not at hno
    exact hnotE (mem_sdiff.mpr ⟨(pair_mem_P_iff hT h02).mpr fun t ht h => hno t ht h.1 h.2, hnotN⟩)
  have hNT02_le2 : NT02.card ≤ 2 := NT_inter_le2_of_common_triple hT h02 hi0.2.1 hi2.2.1 hsh02
  -- n1 ∈ NT02
  have hn1_ne0 : n1 ≠ v0 := fun h => (mem_sdiff.mp he01).2 (mem_biUnion.mpr ⟨c1, mem_univ _, by rwa [pair_comm, ← h]⟩)
  have hn1_ne2 : n1 ≠ v2 := fun h => (mem_sdiff.mp he12).2 (mem_biUnion.mpr ⟨c1, mem_univ _, h ▸ hn1_mem⟩)
  have hn1_NT02 : n1 ∈ NT02 := by
    obtain ⟨i, hi⟩ := card_pos.mp hn1_fpos
    exact hmem_NT02 n1 hn1_ne0 hn1_ne2 ⟨i, mem_inter.mpr ⟨hi, hn1_freeA hi⟩⟩
  -- Z = N-neighbors of x via colors in A: |Z| ≥ 2 and Z ⊆ NT02
  let colsA := nCols N x ∩ A
  have hcolsA_ge2 : 2 ≤ colsA.card := by
    have hsub : nCols N x \ colsA ⊆ B \ freeCols c N x := fun i hi => by
      obtain ⟨hin, hnotA⟩ := mem_sdiff.mp hi
      have hiB : i ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, fun h => hnotA (mem_inter.mpr ⟨hin, h⟩)⟩
      exact mem_sdiff.mpr ⟨hiB, fun hf => (mem_sdiff.mp hf).2 (mem_union_right _ hin)⟩
    have h1 := card_sdiff_add_card_eq_card (show colsA ⊆ nCols N x from inter_subset_left)
    have h2 := card_sdiff_add_card_eq_card hFx_subB
    have hle := card_le_card hsub
    rw [card_nCols hN x, hix.2.1] at h1
    rw [hix.2.2, hi1.2.2.2] at h2
    omega
  have hpickZ : ∀ i ∈ colsA, ∃ z : Pt, z ≠ x ∧ ({x, z} : Blk) ∈ N i := fun i hi => by
    obtain ⟨e, heNi, hxe⟩ := mem_nCols_iff.mp (mem_inter.mp hi).1
    have h2 := (mem_filter.mp (hN.hpairs i heNi)).2
    obtain ⟨z, hzx, rfl⟩ := pair_other h2 hxe
    exact ⟨z, hzx, heNi⟩
  choose fZ hfZ using hpickZ
  let Z := colsA.attach.image fun i => fZ i.1 i.2
  have hZ_inj : Set.InjOn (fun i : ↑colsA => fZ i.1 i.2) colsA.attach := by
    intro i1 _ i2 _ heq
    dsimp only at heq
    apply Subtype.ext
    by_contra hne
    have h2 := (hfZ i2.1 i2.2).2; rw [← heq] at h2
    exact disjoint_left.mp (hN.hunique i1.1 i2.1 hne) (hfZ i1.1 i1.2).2 h2
  have hZ_ge2 : 2 ≤ Z.card := by
    rw [card_image_of_injOn hZ_inj, card_attach]; exact hcolsA_ge2
  have hZ_sub : Z ⊆ NT02 := by
    intro z hz
    obtain ⟨⟨i, hi⟩, _, rfl⟩ := mem_image.mp hz
    have hzx := (hfZ i hi).1
    have hxz := (hfZ i hi).2
    have hiA : i ∈ A := (mem_inter.mp hi).2
    have hz_prot : 5 ≤ dE T N (fZ i hi) := hM3 v2 h2B x (fZ i hi) i he2x (hF2_eq ▸ hiA) hxz
    have hz_disj : Disjoint (freeCols c N x) (freeCols c N (fZ i hi)) :=
      hM2 v2 h2B x (fZ i hi) i he2x (hF2_eq ▸ hiA) hxz
    have hz_d2 : 2 ≤ d T (fZ i hi) := by
      have := Packing.full hT (fZ i hi); have hne : d T (fZ i hi) ≠ 1 := fun h => hzx (huniq _ h); omega
    have hz_f2 : 2 ≤ (freeCols c N (fZ i hi)).card := by
      have := dE_eq hT hN (fZ i hi); have := card_freeCols hc hN (fZ i hi); omega
    have hz_hitA : (freeCols c N (fZ i hi) ∩ A).Nonempty := by
      by_contra hno
      have hsubB : freeCols c N (fZ i hi) ⊆ B \ freeCols c N x := fun j hj => by
        have hnotA : j ∉ A := fun hjA => hno ⟨j, mem_inter.mpr ⟨hj, hjA⟩⟩
        exact mem_sdiff.mpr ⟨by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩,
          fun hjx => disjoint_left.mp hz_disj hjx hj⟩
      have hle := card_le_card hsubB
      have h2 := card_sdiff_add_card_eq_card hFx_subB
      rw [hix.2.2, hi1.2.2.2] at h2; omega
    have hz_ne0 : fZ i hi ≠ v0 := fun h =>
      (mem_sdiff.mp hiA).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{x, fZ i hi}, hxz, h ▸ by simp⟩))
    have hz_ne2 : fZ i hi ≠ v2 := fun h =>
      (mem_sdiff.mp he2x).2 (mem_biUnion.mpr ⟨i, mem_univ _, by rwa [pair_comm, ← h]⟩)
    exact hmem_NT02 (fZ i hi) hz_ne0 hz_ne2 hz_hitA
  -- Z ⊆ NT02, |Z| ≥ 2, |NT02| ≤ 2, n1 ∈ NT02 => n1 ∈ Z!
  have hZeq : Z = NT02 := eq_of_subset_of_card_le hZ_sub (by omega)
  have hn1_Z : n1 ∈ Z := hZeq.symm ▸ hn1_NT02
  obtain ⟨⟨c3, hc3⟩, _, hn1_eq⟩ := mem_image.mp hn1_Z
  have hx_n1 : ({x, n1} : Blk) ∈ N c3 := hn1_eq ▸ (hfZ c3 hc3).2
  have hn1_nex : n1 ≠ x := hn1_eq ▸ (hfZ c3 hc3).1
  have hc3A : c3 ∈ A := (mem_inter.mp hc3).2
  have hc1_ne_c3 : c1 ≠ c3 := fun heq => by
    have hsame : ({v1, n1} : Blk) = {x, n1} := by
      by_contra hne
      exact disjoint_left.mp (hN.hmatch c1 _ hn1_mem _ (heq ▸ hx_n1) hne)
        (mem_insert_of_mem (mem_singleton_self n1)) (mem_insert_of_mem (mem_singleton_self n1))
    have hv1in : v1 ∈ ({x, n1} : Blk) := hsame ▸ (by simp)
    rcases mem_insert.mp hv1in with h' | h'
    · exact h1x h'
    · exact hn1_ne (mem_singleton.mp h').symm
  -- n1 has 2 distinct N-edges in A (c1, c3), plus freeCols n1 ⊆ A => uses all 3 colors of B!
  have hn1_d2 : 2 ≤ d T n1 := by
    have := Packing.full hT n1; have hne : d T n1 ≠ 1 := fun h => hn1_nex (huniq _ h); omega
  have hdegN_n1 : 2 ≤ degN N n1 := by
    rw [← card_nCols hN n1]
    have hsub : ({c1, c3} : Finset (Fin 6)) ⊆ nCols N n1 := by
      intro j hj; rcases mem_insert.mp hj with rfl | hj'
      · exact mem_nCols_iff.mpr ⟨{v1, n1}, hn1_mem, by simp⟩
      · rw [mem_singleton.mp hj']; exact mem_nCols_iff.mpr ⟨{x, n1}, hx_n1, by simp⟩
    have hc2 := card_le_card hsub; rw [card_pair hc1_ne_c3] at hc2; exact hc2
  have hn1_exact : d T n1 = 2 ∧ degN N n1 = 2 := by have := dE_eq hT hN n1; omega
  -- So nCols N n1 = {c1, c3} ⊆ A => tCols c n1 must contain ALL of B (size 3), contradicting d T n1 = 2!
  have hnCols_eq : nCols N n1 = {c1, c3} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro j hj; rcases mem_insert.mp hj with rfl | hj'
      · exact mem_nCols_iff.mpr ⟨{v1, n1}, hn1_mem, by simp⟩
      · rw [mem_singleton.mp hj']; exact mem_nCols_iff.mpr ⟨{x, n1}, hx_n1, by simp⟩
    · rw [card_nCols hN n1, card_pair hc1_ne_c3, hn1_exact.2]
  have hB_sub_tCols : B ⊆ tCols c n1 := fun j hjB => by
    have hnotF : j ∉ freeCols c N n1 := fun hf => disjoint_left.mp hAB_disj (hn1_freeA hf) hjB
    have hused : j ∈ usedCols c N n1 := by by_contra h; exact hnotF (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    rcases mem_union.mp hused with ht | hn
    · exact ht
    · rw [hnCols_eq] at hn
      rcases mem_insert.mp hn with rfl | hn'
      · exact absurd hc1A (fun h => disjoint_left.mp hAB_disj h hjB)
      · exact absurd (mem_singleton.mp hn' ▸ hc3A) (fun h => disjoint_left.mp hAB_disj h hjB)
  have hle := card_le_card hB_sub_tCols
  rw [hi1.2.2.2, card_tCols hc n1] at hle
  omega

/- Subcase 2b: Helper for 3-path v0 - v1 - v2 - v3 in B6 (all ≠ x) when x ∈ S_A \ {v0, v2} -/
set_option maxHeartbeats 800000 in
private lemma no_path3_all_R_xSA {T : Spc} (hT : Packing T) (_hT12 : T.card ≤ 12)
    {x : Pt} (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Fin 6} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2)
    {N : Fin 6 → Spc} (hN : Compat6 T c N)
    (hMinN : ∀ i a b, ({a, b} : Blk) ∈ N i → 5 ≤ dE T N a ∨ 5 ≤ dE T N b)
    {v0 v1 v2 v3 : Pt} {A B : Finset (Fin 6)}
    (hA3 : A.card = 3) (hB3 : B.card = 3) (hAB_disj : Disjoint A B) (hB_eq : B = univ \ A)
    (hd0 : d T v0 = 2 ∧ degN N v0 = 1 ∧ freeCols c N v0 = A)
    (hd1 : d T v1 = 2 ∧ degN N v1 = 1 ∧ freeCols c N v1 = B)
    (hd2 : d T v2 = 2 ∧ degN N v2 = 1 ∧ freeCols c N v2 = A)
    (hd3 : d T v3 = 2 ∧ degN N v3 = 1 ∧ freeCols c N v3 = B)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3)
    (hSA_eq : (univ.filter fun v : Pt => (freeCols c N v ∩ A).Nonempty).card = 4)
    (hSB_eq : (univ.filter fun v : Pt => (freeCols c N v ∩ B).Nonempty).card = 4)
    (hSASB_disj : Disjoint (univ.filter fun v : Pt => (freeCols c N v ∩ A).Nonempty)
      (univ.filter fun v : Pt => (freeCols c N v ∩ B).Nonempty))
    (hSA_sub : (univ.filter fun v : Pt => (freeCols c N v ∩ A).Nonempty) \ {v0, v2} ⊆
      univ.filter fun w : Pt => w ≠ v0 ∧ w ≠ v2 ∧ (∃ t ∈ T, v0 ∈ t ∧ w ∈ t) ∧ (∃ t ∈ T, v2 ∈ t ∧ w ∈ t))
    (hprot_eq : prot6 T N = (univ.filter fun v : Pt => (freeCols c N v ∩ A).Nonempty) ∪
      (univ.filter fun v : Pt => (freeCols c N v ∩ B).Nonempty))
    (hx_in : x ∈ (univ.filter fun v : Pt => (freeCols c N v ∩ A).Nonempty) \ {v0, v2})
    {n0 n1 n2 n3 : Pt} {c0 c1 c2 c3 : Fin 6}
    (hn0 : ({v0, n0} : Blk) ∈ N c0 ∧ c0 ∈ B ∧ n0 ∈ (univ.filter fun v : Pt => (freeCols c N v ∩ B).Nonempty) \ {v1, v3})
    (hn1 : ({v1, n1} : Blk) ∈ N c1 ∧ c1 ∈ A ∧ n1 ∈ (univ.filter fun v : Pt => (freeCols c N v ∩ A).Nonempty) \ {v0, v2})
    (hn2 : ({v2, n2} : Blk) ∈ N c2 ∧ c2 ∈ B ∧ n2 ∈ (univ.filter fun v : Pt => (freeCols c N v ∩ B).Nonempty) \ {v1, v3})
    (hn3 : ({v3, n3} : Blk) ∈ N c3 ∧ c3 ∈ A ∧ n3 ∈ (univ.filter fun v : Pt => (freeCols c N v ∩ A).Nonempty) \ {v0, v2}) :
    False := by
  set SA := univ.filter fun v : Pt => (freeCols c N v ∩ A).Nonempty
  set SB := univ.filter fun v : Pt => (freeCols c N v ∩ B).Nonempty
  set Q := SA ∪ SB
  set W := univ \ Q
  have hQ8 : Q.card = 8 := by rw [card_union_of_disjoint hSASB_disj, hSA_eq, hSB_eq]
  have hW4 : W.card = 4 := by rw [card_sdiff_of_subset (subset_univ Q), card_univ, Fintype.card_fin, hQ8]
  -- Extract y from SA \ {v0, v2} = {x, y} and z1, z2 from SB \ {v1, v3} = {z1, z2}
  have hv0SA : v0 ∈ SA := mem_filter.mpr ⟨mem_univ _, by rw [hd0.2.2, inter_self]; exact card_pos.mp (by omega)⟩
  have hv2SA : v2 ∈ SA := mem_filter.mpr ⟨mem_univ _, by rw [hd2.2.2, inter_self]; exact card_pos.mp (by omega)⟩
  have hv1SB : v1 ∈ SB := mem_filter.mpr ⟨mem_univ _, by rw [hd1.2.2, inter_self]; exact card_pos.mp (by omega)⟩
  have hv3SB : v3 ∈ SB := mem_filter.mpr ⟨mem_univ _, by rw [hd3.2.2, inter_self]; exact card_pos.mp (by omega)⟩
  have hSA_rem2 : (SA \ {v0, v2}).card = 2 := by
    have hsub : ({v0, v2} : Blk) ⊆ SA := insert_subset hv0SA (singleton_subset_iff.mpr hv2SA)
    rw [card_sdiff_of_subset hsub, hSA_eq, card_pair h02]
  have hSB_rem2 : (SB \ {v1, v3}).card = 2 := by
    have hsub : ({v1, v3} : Blk) ⊆ SB := insert_subset hv1SB (singleton_subset_iff.mpr hv3SB)
    rw [card_sdiff_of_subset hsub, hSB_eq, card_pair h13]
  obtain ⟨y, hy_eq⟩ := card_eq_one.mp (show ((SA \ {v0, v2}).erase x).card = 1 by rw [card_erase_of_mem hx_in, hSA_rem2])
  have hy_mem : y ∈ (SA \ {v0, v2}).erase x := hy_eq ▸ mem_singleton_self _
  have hyx : y ≠ x := (mem_erase.mp hy_mem).1
  have hy_in : y ∈ SA \ {v0, v2} := (mem_erase.mp hy_mem).2
  have hSA_rem_eq : SA \ {v0, v2} = {x, y} := by
    ext v; simp only [mem_insert, mem_singleton]; constructor
    · intro hv; by_cases hvx : v = x; exact Or.inl hvx
      exact Or.inr (mem_singleton.mp (hy_eq ▸ mem_erase.mpr ⟨hvx, hv⟩))
    · rintro (rfl | rfl); exact hx_in; exact hy_in
  obtain ⟨z1, z2, hz12, hSB_rem_eq⟩ := card_eq_two.mp hSB_rem2
  have hz1_in : z1 ∈ SB \ {v1, v3} := hSB_rem_eq ▸ mem_insert_self _ _
  have hz2_in : z2 ∈ SB \ {v1, v3} := hSB_rem_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  -- Free sets: every v ∈ SA has freeCols v ⊆ A (uses all of B); every v ∈ SB has freeCols v ⊆ B (uses all of A)
  have hSA_useB : ∀ v ∈ SA, B ⊆ usedCols c N v := fun v hv i hiB => by
    by_contra hnot
    have hf : i ∈ freeCols c N v := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
    exact disjoint_left.mp hSASB_disj hv (mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hf, hiB⟩⟩⟩)
  have hSB_useA : ∀ v ∈ SB, A ⊆ usedCols c N v := fun v hv i hiA => by
    by_contra hnot
    have hf : i ∈ freeCols c N v := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
    exact disjoint_left.mp hSASB_disj (mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hf, hiA⟩⟩⟩) hv
  have hW_free0 : ∀ v ∈ W, usedCols c N v = univ := fun v hv => by
    ext i; simp only [mem_univ, iff_true]; by_contra hnot
    have hf : i ∈ freeCols c N v := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
    have hvQ : v ∈ Q := by
      by_cases hiA : i ∈ A
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hf, hiA⟩⟩⟩)
      · have hiB : i ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hiA⟩
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hf, hiB⟩⟩⟩)
    exact (mem_sdiff.mp hv).2 hvQ
  -- Step 1: x, y ∈ NT(v0) ∩ NT(v2) => t_x = {x, v0, v2} in some cx ∈ B, and y ∈ t0 ∩ t2 in distinct c0', c2' ∈ B \ {cx}
  have hx_NT := mem_filter.mp (hSA_sub hx_in)
  have hy_NT := mem_filter.mp (hSA_sub hy_in)
  obtain ⟨tx, htxT, hv0_tx, hx_tx⟩ := hx_NT.2.2.2.1
  obtain ⟨tx', htx'T, hv2_tx', hx_tx'⟩ := hx_NT.2.2.2.2
  have htx_eq' : tx' = tx := by
    have h1 : (T.filter fun t => x ∈ t).card = 1 := hx
    obtain ⟨t0, ht0⟩ := card_eq_one.mp h1
    exact (mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨htx'T, hx_tx'⟩)).trans
      (mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨htxT, hx_tx⟩)).symm
  have hv2_tx : v2 ∈ tx := htx_eq' ▸ hv2_tx'
  have htx_eq_set : tx = {x, v0, v2} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro q hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl; exact hx_tx; exact hv0_tx; exact hv2_tx
    · rw [card_insert_of_notMem (by simp [hx_NT.2.1, hx_NT.2.2.1]), card_insert_of_notMem (by simp [h02]),
        card_singleton, Packing.size hT tx htxT]
  set cx : Fin 6 := c ⟨tx, htxT⟩
  have hcxB : cx ∈ B := by
    by_contra hnotB
    have hcxA : cx ∈ A := by by_contra hnotA; exact hnotB (by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩)
    exact (mem_sdiff.mp (hd0.2.2.symm ▸ hcxA)).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨⟨tx, htxT⟩, hv0_tx, rfl⟩))
  obtain ⟨t0, ht0T, hv0_t0, hy_t0⟩ := hy_NT.2.2.2.1
  obtain ⟨t2, ht2T, hv2_t2, hy_t2⟩ := hy_NT.2.2.2.2
  have hy_nottx : y ∉ tx := by rw [htx_eq_set]; simp [hyx, hy_NT.2.1, hy_NT.2.2.1]
  have ht0_ne_tx : t0 ≠ tx := fun h => hy_nottx (h ▸ hy_t0)
  have ht2_ne_tx : t2 ≠ tx := fun h => hy_nottx (h ▸ hy_t2)
  have ht0_ne_t2 : t0 ≠ t2 := fun h => by
    have hsub : ({v0, v2} : Blk) ⊆ t0 ∩ tx := by
      intro q hq; rcases mem_insert.mp hq with rfl | hq'
      · exact mem_inter.mpr ⟨hv0_t0, hv0_tx⟩
      · rw [mem_singleton.mp hq']; exact mem_inter.mpr ⟨h ▸ hv2_t2, hv2_tx⟩
    have h2 := card_le_card hsub; rw [card_pair h02] at h2
    have h1 := Packing.linear hT t0 ht0T tx htxT ht0_ne_tx; omega
  set c0' : Fin 6 := c ⟨t0, ht0T⟩
  set c2' : Fin 6 := c ⟨t2, ht2T⟩
  have hc0'_ne_cx : c0' ≠ cx := hc ⟨t0, ht0T⟩ ⟨tx, htxT⟩ (fun h => ht0_ne_tx (congrArg Subtype.val h)) ⟨v0, mem_inter.mpr ⟨hv0_t0, hv0_tx⟩⟩
  have hc2'_ne_cx : c2' ≠ cx := hc ⟨t2, ht2T⟩ ⟨tx, htxT⟩ (fun h => ht2_ne_tx (congrArg Subtype.val h)) ⟨v2, mem_inter.mpr ⟨hv2_t2, hv2_tx⟩⟩
  have hc0'_ne_c2' : c0' ≠ c2' := hc ⟨t0, ht0T⟩ ⟨t2, ht2T⟩ (fun h => ht0_ne_t2 (congrArg Subtype.val h)) ⟨y, mem_inter.mpr ⟨hy_t0, hy_t2⟩⟩
  have hc0'B : c0' ∈ B := by
    by_contra hnotB
    have hA : c0' ∈ A := by by_contra hnotA; exact hnotB (by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩)
    exact (mem_sdiff.mp (hd0.2.2.symm ▸ hA)).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hv0_t0, rfl⟩))
  have hc2'B : c2' ∈ B := by
    by_contra hnotB
    have hA : c2' ∈ A := by by_contra hnotA; exact hnotB (by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩)
    exact (mem_sdiff.mp (hd2.2.2.symm ▸ hA)).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨⟨t2, ht2T⟩, hv2_t2, rfl⟩))
  have hB_eq3 : B = {cx, c0', c2'} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro i hi; simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl; exact hcxB; exact hc0'B; exact hc2'B
    · rw [card_insert_of_notMem (by simp [hc0'_ne_cx.symm, hc2'_ne_cx.symm]),
        card_insert_of_notMem (by simp [hc0'_ne_c2']), card_singleton, hB3]
  -- c0 = c2' and c2 = c0'
  have hc0_eq : c0 = c2' := by
    have hne1 : c0 ≠ cx := fun h => disjoint_left.mp (disjoint_tCols_nCols hN v0)
      (mem_tCols_iff.mpr ⟨⟨tx, htxT⟩, hv0_tx, h.symm⟩) (mem_nCols_iff.mpr ⟨{v0, n0}, hn0.1, by simp⟩)
    have hne2 : c0 ≠ c0' := fun h => disjoint_left.mp (disjoint_tCols_nCols hN v0)
      (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hv0_t0, h.symm⟩) (mem_nCols_iff.mpr ⟨{v0, n0}, hn0.1, by simp⟩)
    have hm := hn0.2.1; rw [hB_eq3] at hm
    rcases mem_insert.mp hm with h' | hm'
    · exact absurd h' hne1
    · rcases mem_insert.mp hm' with h' | hm''
      · exact absurd h' hne2
      · exact mem_singleton.mp hm''
  have hc2_eq : c2 = c0' := by
    have hne1 : c2 ≠ cx := fun h => disjoint_left.mp (disjoint_tCols_nCols hN v2)
      (mem_tCols_iff.mpr ⟨⟨tx, htxT⟩, hv2_tx, h.symm⟩) (mem_nCols_iff.mpr ⟨{v2, n2}, hn2.1, by simp⟩)
    have hne2 : c2 ≠ c2' := fun h => disjoint_left.mp (disjoint_tCols_nCols hN v2)
      (mem_tCols_iff.mpr ⟨⟨t2, ht2T⟩, hv2_t2, h.symm⟩) (mem_nCols_iff.mpr ⟨{v2, n2}, hn2.1, by simp⟩)
    have hm := hn2.2.1; rw [hB_eq3] at hm
    rcases mem_insert.mp hm with h' | hm'
    · exact absurd h' hne1
    · rcases mem_insert.mp hm' with h' | hm''
      · exact h'
      · exact absurd (mem_singleton.mp hm'') hne2
  -- Step 2: n0 ≠ n2, so {n0, n2} = {z1, z2}, and both z1, z2 have d T = 2, degN = 2, tCols ⊆ A, 1 N-edge in B, 1 in A
  have hprot_z : ∀ z ∈ SB \ {v1, v3}, 5 ≤ dE T N z ∧ z ≠ x ∧ 2 ≤ d T z := fun z hz => by
    have hzSB : z ∈ SB := (mem_sdiff.mp hz).1
    have hzp : z ∈ prot6 T N := hprot_eq.symm ▸ mem_union_right _ hzSB
    have hzx : z ≠ x := fun h => disjoint_left.mp hSASB_disj (mem_sdiff.mp hx_in).1 (h ▸ hzSB)
    have hd2 : 2 ≤ d T z := by have := Packing.full hT z; have hne : d T z ≠ 1 := fun h => hzx (huniq z h); omega
    exact ⟨(mem_filter.mp hzp).2, hzx, hd2⟩
  have hn0_ne_n2 : n0 ≠ n2 := fun heq => by
    have hp := hprot_z n0 hn0.2.2
    have hsub : insert c2' (insert c0' A) ⊆ usedCols c N n0 := by
      intro i hi; rcases mem_insert.mp hi with rfl | hi'
      · exact mem_union_right _ (mem_nCols_iff.mpr ⟨{v0, n0}, hc0_eq ▸ hn0.1, by simp⟩)
      · rcases mem_insert.mp hi' with rfl | hiA
        · exact mem_union_right _ (mem_nCols_iff.mpr ⟨{v2, n0}, hc2_eq ▸ heq ▸ hn2.1, by simp⟩)
        · exact hSB_useA n0 (mem_sdiff.mp hn0.2.2).1 hiA
    have h5 : 5 ≤ (usedCols c N n0).card := by
      have hnot1 : c0' ∉ A := fun h => disjoint_left.mp hAB_disj h hc0'B
      have hnot2 : c2' ∉ insert c0' A := fun h => by
        rcases mem_insert.mp h with h' | h'; exact hc0'_ne_c2' h'.symm; exact disjoint_left.mp hAB_disj h' hc2'B
      have hc' := card_le_card hsub
      rw [card_insert_of_notMem hnot2, card_insert_of_notMem hnot1, hA3] at hc'; exact hc'
    rw [card_usedCols hc hN n0] at h5
    have := dE_eq hT hN n0; omega
  have hz_info : ∀ z ∈ SB \ {v1, v3}, d T z = 2 ∧ degN N z = 2 ∧ tCols c z ⊆ A ∧
      cx ∉ nCols N z ∧ (nCols N z ∩ B).card = 1 ∧ (nCols N z ∩ A).card = 1 := fun z hz => by
    have hzeq : z = n0 ∨ z = n2 := by
      have hsub : ({n0, n2} : Blk) ⊆ SB \ {v1, v3} := insert_subset hn0.2.2 (singleton_subset_iff.mpr hn2.2.2)
      have heq : ({n0, n2} : Blk) = SB \ {v1, v3} := eq_of_subset_of_card_le hsub (by rw [card_pair hn0_ne_n2, hSB_rem2])
      have h := heq.symm ▸ hz; simp only [mem_insert, mem_singleton] at h; exact h
    have hp := hprot_z z hz
    have hexB : ∃ cB ∈ B, cB ≠ cx ∧ cB ∈ nCols N z := by
      rcases hzeq with hz0 | hz2
      · exact ⟨c2', hc2'B, hc2'_ne_cx, mem_nCols_iff.mpr ⟨{v0, n0}, by rw [← hc0_eq]; exact hn0.1, by simp [hz0]⟩⟩
      · exact ⟨c0', hc0'B, hc0'_ne_cx, mem_nCols_iff.mpr ⟨{v2, n2}, by rw [← hc2_eq]; exact hn2.1, by simp [hz2]⟩⟩
    obtain ⟨cB, hcBB, hcB_ne_cx, hcB_n⟩ := hexB
    have hsub4 : insert cB A ⊆ usedCols c N z := by
      intro i hi; rcases mem_insert.mp hi with rfl | hiA
      · exact mem_union_right _ hcB_n
      · exact hSB_useA z (mem_sdiff.mp hz).1 hiA
    have h4 : 4 ≤ d T z + degN N z := by
      rw [← card_usedCols hc hN z]
      have hnotA : cB ∉ A := fun h => disjoint_left.mp hAB_disj h hcBB
      have hc' := card_le_card hsub4; rw [card_insert_of_notMem hnotA, hA3] at hc'; exact hc'
    have hle4 : 2 * d T z + degN N z ≤ 6 := by have := dE_eq hT hN z; omega
    have hdz2 : d T z = 2 := by omega
    have hdn2 : degN N z = 2 := by omega
    have hused_eq : usedCols c N z = insert cB A := by
      refine (eq_of_subset_of_card_le hsub4 ?_).symm
      have hnotA : cB ∉ A := fun h => disjoint_left.mp hAB_disj h hcBB
      rw [card_usedCols hc hN z, card_insert_of_notMem hnotA, hA3]; omega
    have ht_subA : tCols c z ⊆ A := fun i hi => by
      have hu : i ∈ insert cB A := hused_eq ▸ mem_union_left _ hi
      rcases mem_insert.mp hu with rfl | hiA
      · exact absurd hcB_n (disjoint_left.mp (disjoint_tCols_nCols hN z) hi)
      · exact hiA
    have hcx_not : cx ∉ nCols N z := fun h => by
      have hu : cx ∈ insert cB A := hused_eq ▸ mem_union_right _ h
      rcases mem_insert.mp hu with h' | h'
      · exact hcB_ne_cx h'.symm
      · exact disjoint_left.mp hAB_disj h' hcxB
    have hnB_eq : nCols N z ∩ B = {cB} := by
      ext i; simp only [mem_inter, mem_singleton]; constructor
      · rintro ⟨hin, hiB⟩
        have hu : i ∈ insert cB A := hused_eq ▸ mem_union_right _ hin
        rcases mem_insert.mp hu with rfl | hiA; rfl; exact absurd hiA (fun h => disjoint_left.mp hAB_disj h hiB)
      · rintro rfl; exact ⟨hcB_n, hcBB⟩
    have hnA_card : (nCols N z ∩ A).card = 1 := by
      have hpart : nCols N z = (nCols N z ∩ A) ∪ (nCols N z ∩ B) := by
        ext i; simp only [mem_union, mem_inter, hB_eq, mem_sdiff, mem_univ, true_and]
        exact ⟨fun hi => by by_cases hiA : i ∈ A; exact Or.inl ⟨hi, hiA⟩; exact Or.inr ⟨hi, hiA⟩, fun h => h.elim And.left And.left⟩
      have hd : Disjoint (nCols N z ∩ A) (nCols N z ∩ B) :=
        disjoint_left.mpr fun i h1 h2 => disjoint_left.mp hAB_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
      have hc' := congrArg Finset.card hpart
      rw [card_union_of_disjoint hd, card_nCols hN z, hnB_eq, card_singleton, hdn2] at hc'; omega
    exact ⟨hdz2, hdn2, ht_subA, hcx_not, by rw [hnB_eq, card_singleton], hnA_card⟩
  -- Step 3: Info on x and y
  have hy_prot : 5 ≤ dE T N y := by
    have hyP : y ∈ prot6 T N := by rw [hprot_eq]; exact mem_union_left SB (mem_sdiff.mp hy_in).1
    exact (mem_filter.mp hyP).2
  have hx_prot : 5 ≤ dE T N x := by
    have hxP : x ∈ prot6 T N := by rw [hprot_eq]; exact mem_union_left SB (mem_sdiff.mp hx_in).1
    exact (mem_filter.mp hxP).2
  have hy_d_bounds : d T y = 2 ∨ (d T y = 3 ∧ degN N y = 0) := by
    have hd2 : 2 ≤ d T y := by have := Packing.full hT y; have hne : d T y ≠ 1 := fun h => hyx (huniq y h); omega
    have hle := dE_eq hT hN y
    by_cases h2 : d T y = 2; exact Or.inl h2; exact Or.inr ⟨by omega, by omega⟩
  have hy_tColsB : tCols c y ⊆ B := by
    rcases hy_d_bounds with h2 | ⟨h3, h0⟩
    · have hsub : ({c0', c2'} : Finset (Fin 6)) ⊆ tCols c y := by
        intro i hi; rcases mem_insert.mp hi with rfl | hi'
        · exact mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hy_t0, rfl⟩
        · rw [mem_singleton.mp hi']; exact mem_tCols_iff.mpr ⟨⟨t2, ht2T⟩, hy_t2, rfl⟩
      have heq : ({c0', c2'} : Finset (Fin 6)) = tCols c y :=
        eq_of_subset_of_card_le hsub (by rw [card_pair hc0'_ne_c2', card_tCols hc y, h2])
      rw [← heq]; intro i hi; rcases mem_insert.mp hi with rfl | hi'; exact hc0'B; exact (mem_singleton.mp hi') ▸ hc2'B
    · have hn0' : nCols N y = ∅ := card_eq_zero.mp (by rw [card_nCols hN y, h0])
      have hsubB := hSA_useB y (mem_sdiff.mp hy_in).1
      rw [usedCols, hn0', union_empty] at hsubB
      have heq : B = tCols c y := eq_of_subset_of_card_le hsubB (by rw [card_tCols hc y, h3, hB3])
      exact heq ▸ Subset.refl B
  -- Helper: counting N-edges between W and P' = Q \ {v0, v1, v2, v3} = {x, y, z1, z2} in a color subset S_col
  have hW_edge_to_P' : ∀ (i : Fin 6) (w : Pt), w ∈ W → i ∈ nCols N w →
      ∃ u ∈ ({x, y, z1, z2} : Blk), ({w, u} : Blk) ∈ N i := fun i w hw hin => by
    obtain ⟨e, heNi, hwe⟩ := mem_nCols_iff.mp hin
    have h2 := (mem_filter.mp (hN.hpairs i heNi)).2
    obtain ⟨u, _, rfl⟩ := pair_other h2 hwe
    have hw_notprot : ¬ 5 ≤ dE T N w := fun h => (mem_sdiff.mp hw).2 (hprot_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩)
    have hu_prot : 5 ≤ dE T N u := (hMinN i w u heNi).resolve_left hw_notprot
    have huQ : u ∈ Q := hprot_eq ▸ mem_filter.mpr ⟨mem_univ _, hu_prot⟩
    -- u ∉ {v0, v1, v2, v3} because their unique N-neighbors are n0, n1, n2, n3 ∈ Q (whereas w ∈ W = univ \ Q)
    have hu_ne : u ≠ v0 ∧ u ≠ v1 ∧ u ≠ v2 ∧ u ≠ v3 := by
      have hcheck : ∀ v n_v c_v, degN N v = 1 → ({v, n_v} : Blk) ∈ N c_v → n_v ∈ Q → u ≠ v := fun v nv cv hdv hnv hnvQ huv => by
        subst huv
        obtain ⟨n', c', _, hn', huniq'⟩ := unique_N_nbr hN hdv
        have h1 := (huniq' nv cv hnv).1
        have h2 := (huniq' w i (by rwa [pair_comm])).1
        exact (mem_sdiff.mp hw).2 (h2 ▸ h1.symm ▸ hnvQ)
      exact ⟨hcheck v0 n0 c0 hd0.2.1 hn0.1 (mem_union_right _ (mem_sdiff.mp hn0.2.2).1),
        hcheck v1 n1 c1 hd1.2.1 hn1.1 (mem_union_left _ (mem_sdiff.mp hn1.2.2).1),
        hcheck v2 n2 c2 hd2.2.1 hn2.1 (mem_union_right _ (mem_sdiff.mp hn2.2.2).1),
        hcheck v3 n3 c3 hd3.2.1 hn3.1 (mem_union_left _ (mem_sdiff.mp hn3.2.2).1)⟩
    have huP' : u ∈ ({x, y, z1, z2} : Blk) := by
      rcases mem_union.mp huQ with huSA | huSB
      · have : u ∈ SA \ {v0, v2} := mem_sdiff.mpr ⟨huSA, by simp [hu_ne.1, hu_ne.2.2.1]⟩
        rw [hSA_rem_eq] at this; rcases mem_insert.mp this with rfl | h'
        · simp
        · rw [mem_singleton.mp h']; simp
      · have : u ∈ SB \ {v1, v3} := mem_sdiff.mpr ⟨huSB, by simp [hu_ne.2.1, hu_ne.2.2.2]⟩
        rw [hSB_rem_eq] at this; rcases mem_insert.mp this with rfl | h'
        · simp
        · rw [mem_singleton.mp h']; simp
    exact ⟨u, huP', heNi⟩
  -- Count A-edges from W to {x, y, z1, z2}: at most 3!
  have hW_nA_le3 : ∑ w ∈ W, (nCols N w ∩ A).card ≤ 3 := by
    let P_WA := W.sigma (fun w => nCols N w ∩ A)
    have hpick : ∀ p ∈ P_WA, ∃ u ∈ ({x, y, z1, z2} : Blk), ({p.1, u} : Blk) ∈ N p.2 := fun p hp =>
      hW_edge_to_P' p.2 p.1 (mem_sigma.mp hp).1 (mem_inter.mp (mem_sigma.mp hp).2).1
    choose g hg using hpick
    let P' : Blk := {x, y, z1, z2}
    -- Target = {(u, i) : u ∈ P', i ∈ nCols N u ∩ A, and NOT (u = n1 ∧ i = c1) and NOT (u = n3 ∧ i = c3)}
    let GoodT := (P'.sigma fun u => nCols N u ∩ A).filter fun q =>
      ¬ (q.1 = n1 ∧ q.2 = c1) ∧ ¬ (q.1 = n3 ∧ q.2 = c3)
    let fn : (Σ _ : Pt, Fin 6) → (Σ _ : Pt, Fin 6) := fun p => if h : p ∈ P_WA then ⟨g p h, p.2⟩ else ⟨x, 0⟩
    have hsubT : P_WA.image fn ⊆ GoodT := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      simp only [fn, dif_pos hp]
      have huP' := (hg p hp).1
      have hpu := (hg p hp).2
      have hiA : p.2 ∈ A := (mem_inter.mp (mem_sigma.mp hp).2).2
      refine mem_filter.mpr ⟨mem_sigma.mpr ⟨huP', mem_inter.mpr ⟨mem_nCols_iff.mpr ⟨{p.1, g p hp}, hpu, by simp⟩, hiA⟩⟩, ?_, ?_⟩
      · rintro ⟨hg1, hc1'⟩
        have hsame : ({p.1, n1} : Blk) = {v1, n1} := by
          by_contra hne
          exact disjoint_left.mp (hN.hmatch c1 _ (hc1' ▸ hg1 ▸ hpu) _ hn1.1 hne)
            (mem_insert_of_mem (mem_singleton_self n1)) (mem_insert_of_mem (mem_singleton_self n1))
        have hpin : p.1 ∈ ({v1, n1} : Blk) := hsame ▸ (by simp)
        rcases mem_insert.mp hpin with h' | h'
        · exact (mem_sdiff.mp (mem_sigma.mp hp).1).2 (mem_union_right _ (h' ▸ hv1SB))
        · exact (mem_sdiff.mp (mem_sigma.mp hp).1).2 (mem_union_left _ ((mem_singleton.mp h') ▸ (mem_sdiff.mp hn1.2.2).1))
      · rintro ⟨hg3, hc3'⟩
        have hsame : ({p.1, n3} : Blk) = {v3, n3} := by
          by_contra hne
          exact disjoint_left.mp (hN.hmatch c3 _ (hc3' ▸ hg3 ▸ hpu) _ hn3.1 hne)
            (mem_insert_of_mem (mem_singleton_self n3)) (mem_insert_of_mem (mem_singleton_self n3))
        have hpin : p.1 ∈ ({v3, n3} : Blk) := hsame ▸ (by simp)
        rcases mem_insert.mp hpin with h' | h'
        · exact (mem_sdiff.mp (mem_sigma.mp hp).1).2 (mem_union_right _ (h' ▸ hv3SB))
        · exact (mem_sdiff.mp (mem_sigma.mp hp).1).2 (mem_union_left _ ((mem_singleton.mp h') ▸ (mem_sdiff.mp hn3.2.2).1))
    have hinj : Set.InjOn fn P_WA := by
      intro p1 h1 p2 h2 heq
      have h1' : p1 ∈ P_WA := Finset.mem_coe.mp h1
      have h2' : p2 ∈ P_WA := Finset.mem_coe.mp h2
      dsimp only [fn] at heq; rw [dif_pos h1', dif_pos h2', Sigma.mk.inj_iff] at heq
      obtain ⟨hu_eq, hi_eq⟩ := heq
      rw [heq_eq_eq] at hi_eq
      have h1e := (hg p1 h1').2; have h2e : ({p2.1, g p1 h1'} : Blk) ∈ N p1.2 := by rw [hi_eq, hu_eq]; exact (hg p2 h2').2
      have he_eq : ({p1.1, g p1 h1'} : Blk) = {p2.1, g p1 h1'} := by
        by_contra hne; exact disjoint_left.mp (hN.hmatch p1.2 _ h1e _ h2e hne)
          (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      have hv_eq : p1.1 = p2.1 := by
        have hne1 : p1.1 ≠ g p1 h1' := fun h => by
          have h2'' := (mem_filter.mp (hN.hpairs p1.2 h1e)).2; rw [h, pair_eq_singleton, card_singleton] at h2''; omega
        have hin : p1.1 ∈ ({p2.1, g p1 h1'} : Blk) := he_eq ▸ (by simp)
        rcases mem_insert.mp hin with h' | h'; exact h'; exact absurd (mem_singleton.mp h') hne1
      cases p1; cases p2; simp only at hi_eq hv_eq; subst hi_eq; subst hv_eq; rfl
    -- Bound GoodT.card ≤ 3: total (P'.sigma (nCols ∩ A)).card ≤ 2 + 1 + 1 + 1 = 5, minus 2 distinct pairs ⟨n1, c1⟩, ⟨n3, c3⟩!
    have hq1_in : (⟨n1, c1⟩ : Σ _ : Pt, Fin 6) ∈ P'.sigma fun u => nCols N u ∩ A := by
      have hn1P' : n1 ∈ P' := by
        have h := hn1.2.2; rw [hSA_rem_eq] at h; rcases mem_insert.mp h with h' | h'; simp [P', h']; simp [P', mem_singleton.mp h']
      exact mem_sigma.mpr ⟨hn1P', mem_inter.mpr ⟨mem_nCols_iff.mpr ⟨{v1, n1}, hn1.1, by simp⟩, hn1.2.1⟩⟩
    have hq3_in : (⟨n3, c3⟩ : Σ _ : Pt, Fin 6) ∈ P'.sigma fun u => nCols N u ∩ A := by
      have hn3P' : n3 ∈ P' := by
        have h := hn3.2.2; rw [hSA_rem_eq] at h; rcases mem_insert.mp h with h' | h'; simp [P', h']; simp [P', mem_singleton.mp h']
      exact mem_sigma.mpr ⟨hn3P', mem_inter.mpr ⟨mem_nCols_iff.mpr ⟨{v3, n3}, hn3.1, by simp⟩, hn3.2.1⟩⟩
    have hq13_ne : (⟨n1, c1⟩ : Σ _ : Pt, Fin 6) ≠ ⟨n3, c3⟩ := fun h => by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      have hsame : ({v1, n1} : Blk) = {v3, n1} := by
        by_contra hne
        exact disjoint_left.mp (hN.hmatch c1 _ hn1.1 _ (h.2 ▸ h.1 ▸ hn3.1) hne)
          (mem_insert_of_mem (mem_singleton_self n1)) (mem_insert_of_mem (mem_singleton_self n1))
      have hv1in : v1 ∈ ({v3, n1} : Blk) := hsame ▸ (by simp)
      rcases mem_insert.mp hv1in with h' | h'
      · exact h13 h'
      · exact disjoint_left.mp hSASB_disj ((mem_singleton.mp h') ▸ (mem_sdiff.mp hn1.2.2).1) hv1SB
    have hGood_le : GoodT.card + 2 ≤ (P'.sigma fun u => nCols N u ∩ A).card := by
      have hsub : insert (⟨n1, c1⟩ : Σ _ : Pt, Fin 6) (insert ⟨n3, c3⟩ GoodT) ⊆ P'.sigma fun u => nCols N u ∩ A :=
        insert_subset hq1_in (insert_subset hq3_in (filter_subset _ _))
      have h1not : (⟨n1, c1⟩ : Σ _ : Pt, Fin 6) ∉ insert ⟨n3, c3⟩ GoodT := fun h => by
        rcases mem_insert.mp h with h' | h'; exact hq13_ne h'; exact (mem_filter.mp h').2.1 ⟨rfl, rfl⟩
      have h3not : (⟨n3, c3⟩ : Σ _ : Pt, Fin 6) ∉ GoodT := fun h => (mem_filter.mp h).2.2 ⟨rfl, rfl⟩
      have hc' := card_le_card hsub
      rw [card_insert_of_notMem h1not, card_insert_of_notMem h3not] at hc'; exact hc'
    -- Bound (nCols N u ∩ A).card for u ∈ {x, y, z1, z2}: x ≤ 2, y ≤ 1, z1 = 1, z2 = 1
    have hx_nA : (nCols N x ∩ A).card ≤ 2 := by
      have hpart : nCols N x = (nCols N x ∩ A) ∪ (nCols N x ∩ B) := by
        ext i; simp only [mem_union, mem_inter, hB_eq, mem_sdiff, mem_univ, true_and]
        exact ⟨fun hi => by by_cases hiA : i ∈ A; exact Or.inl ⟨hi, hiA⟩; exact Or.inr ⟨hi, hiA⟩, fun h => h.elim And.left And.left⟩
      have hd : Disjoint (nCols N x ∩ A) (nCols N x ∩ B) :=
        disjoint_left.mpr fun i h1 h2 => disjoint_left.mp hAB_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
      have hB2 : 2 ≤ (nCols N x ∩ B).card := by
        have hsub : ({c0', c2'} : Finset (Fin 6)) ⊆ nCols N x ∩ B := by
          intro i hi
          have hiB : i ∈ B := by rcases mem_insert.mp hi with rfl | hi'; exact hc0'B; exact (mem_singleton.mp hi') ▸ hc2'B
          have hne_cx : i ≠ cx := by rcases mem_insert.mp hi with rfl | hi'; exact hc0'_ne_cx; exact (mem_singleton.mp hi') ▸ hc2'_ne_cx
          have hu := hSA_useB x (mem_sdiff.mp hx_in).1 hiB
          rcases mem_union.mp hu with ht | hn
          · have ht_eq : tCols c x = {cx} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr
              (mem_tCols_iff.mpr ⟨⟨tx, htxT⟩, hx_tx, rfl⟩)) (by rw [card_tCols hc x, hx, card_singleton])).symm
            exact absurd (mem_singleton.mp (ht_eq ▸ ht)) hne_cx
          · exact mem_inter.mpr ⟨hn, hiB⟩
        have hc' := card_le_card hsub; rw [card_pair hc0'_ne_c2'] at hc'; exact hc'
      have hc' := congrArg Finset.card hpart
      rw [card_union_of_disjoint hd, card_nCols hN x] at hc'
      have := dE_eq hT hN x; omega
    have hy_nA : (nCols N y ∩ A).card ≤ 1 := by
      rcases hy_d_bounds with h2 | ⟨_, h0⟩
      · have hpart : nCols N y = (nCols N y ∩ A) ∪ (nCols N y ∩ B) := by
          ext i; simp only [mem_union, mem_inter, hB_eq, mem_sdiff, mem_univ, true_and]
          exact ⟨fun hi => by by_cases hiA : i ∈ A; exact Or.inl ⟨hi, hiA⟩; exact Or.inr ⟨hi, hiA⟩, fun h => h.elim And.left And.left⟩
        have hd : Disjoint (nCols N y ∩ A) (nCols N y ∩ B) :=
          disjoint_left.mpr fun i h1 h2 => disjoint_left.mp hAB_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
        have hcx_n : cx ∈ nCols N y ∩ B := by
          have hu := hSA_useB y (mem_sdiff.mp hy_in).1 hcxB
          rcases mem_union.mp hu with ht | hn
          · have hsub2 : ({c0', c2'} : Finset (Fin 6)) ⊆ tCols c y := by
              intro i hi; rcases mem_insert.mp hi with rfl | hi'
              · exact mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hy_t0, rfl⟩
              · rw [mem_singleton.mp hi']; exact mem_tCols_iff.mpr ⟨⟨t2, ht2T⟩, hy_t2, rfl⟩
            have heq := (eq_of_subset_of_card_le hsub2 (by rw [card_pair hc0'_ne_c2', card_tCols hc y, h2])).symm
            rw [heq] at ht; rcases mem_insert.mp ht with h' | h'
            · exact absurd h'.symm hc0'_ne_cx
            · exact absurd (mem_singleton.mp h').symm hc2'_ne_cx
          · exact mem_inter.mpr ⟨hn, hcxB⟩
        have hB1 : 1 ≤ (nCols N y ∩ B).card := card_pos.mpr ⟨cx, hcx_n⟩
        have hc' := congrArg Finset.card hpart
        rw [card_union_of_disjoint hd, card_nCols hN y] at hc'
        have := dE_eq hT hN y; omega
      · have hle : (nCols N y ∩ A).card ≤ (nCols N y).card := card_le_card inter_subset_left
        rw [card_nCols hN y, h0] at hle; omega
    have hP'_sum : (P'.sigma fun u => nCols N u ∩ A).card ≤ 5 := by
      rw [card_sigma]
      have hxnot : x ∉ ({y, z1, z2} : Blk) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hyx.symm, (hprot_z z1 hz1_in).2.1.symm, (hprot_z z2 hz2_in).2.1.symm⟩
      have hynot : y ∉ ({z1, z2} : Blk) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => disjoint_left.mp hSASB_disj (mem_sdiff.mp hy_in).1 (h ▸ (mem_sdiff.mp hz1_in).1),
          fun h => disjoint_left.mp hSASB_disj (mem_sdiff.mp hy_in).1 (h ▸ (mem_sdiff.mp hz2_in).1)⟩
      rw [sum_insert hxnot, sum_insert hynot, sum_pair hz12, (hz_info z1 hz1_in).2.2.2.2.2, (hz_info z2 hz2_in).2.2.2.2.2]
      omega
    have hle := card_le_card hsubT
    rw [card_image_of_injOn hinj, card_sigma] at hle
    omega
  -- Count B-edges from W to {x, y, z1, z2}: at most 3 (and at most 2 if d T y = 3)!
  have hW_nB_le : ∑ w ∈ W, (nCols N w ∩ B).card ≤ if d T y = 2 then 3 else 2 := by
    let P_WB := W.sigma (fun w => nCols N w ∩ B)
    have hpick : ∀ p ∈ P_WB, ∃ u ∈ ({x, y, z1, z2} : Blk), ({p.1, u} : Blk) ∈ N p.2 := fun p hp =>
      hW_edge_to_P' p.2 p.1 (mem_sigma.mp hp).1 (mem_inter.mp (mem_sigma.mp hp).2).1
    choose g hg using hpick
    let P' : Blk := {x, y, z1, z2}
    let GoodT := (P'.sigma fun u => nCols N u ∩ B).filter fun q =>
      ¬ (q.1 = n0 ∧ q.2 = c0) ∧ ¬ (q.1 = n2 ∧ q.2 = c2)
    let fn : (Σ _ : Pt, Fin 6) → (Σ _ : Pt, Fin 6) := fun p => if h : p ∈ P_WB then ⟨g p h, p.2⟩ else ⟨x, 0⟩
    have hsubT : P_WB.image fn ⊆ GoodT := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      simp only [fn, dif_pos hp]
      have huP' := (hg p hp).1; have hpu := (hg p hp).2
      have hiB : p.2 ∈ B := (mem_inter.mp (mem_sigma.mp hp).2).2
      refine mem_filter.mpr ⟨mem_sigma.mpr ⟨huP', mem_inter.mpr ⟨mem_nCols_iff.mpr ⟨{p.1, g p hp}, hpu, by simp⟩, hiB⟩⟩, ?_, ?_⟩
      · rintro ⟨hg0, hc0'⟩
        have hsame : ({p.1, n0} : Blk) = {v0, n0} := by
          by_contra hne
          exact disjoint_left.mp (hN.hmatch c0 _ (hc0' ▸ hg0 ▸ hpu) _ hn0.1 hne)
            (mem_insert_of_mem (mem_singleton_self n0)) (mem_insert_of_mem (mem_singleton_self n0))
        have hpin : p.1 ∈ ({v0, n0} : Blk) := hsame ▸ (by simp)
        rcases mem_insert.mp hpin with h' | h'
        · exact (mem_sdiff.mp (mem_sigma.mp hp).1).2 (mem_union_left _ (h' ▸ hv0SA))
        · exact (mem_sdiff.mp (mem_sigma.mp hp).1).2 (mem_union_right _ ((mem_singleton.mp h') ▸ (mem_sdiff.mp hn0.2.2).1))
      · rintro ⟨hg2, hc2'⟩
        have hsame : ({p.1, n2} : Blk) = {v2, n2} := by
          by_contra hne
          exact disjoint_left.mp (hN.hmatch c2 _ (hc2' ▸ hg2 ▸ hpu) _ hn2.1 hne)
            (mem_insert_of_mem (mem_singleton_self n2)) (mem_insert_of_mem (mem_singleton_self n2))
        have hpin : p.1 ∈ ({v2, n2} : Blk) := hsame ▸ (by simp)
        rcases mem_insert.mp hpin with h' | h'
        · exact (mem_sdiff.mp (mem_sigma.mp hp).1).2 (mem_union_left _ (h' ▸ hv2SA))
        · exact (mem_sdiff.mp (mem_sigma.mp hp).1).2 (mem_union_right _ ((mem_singleton.mp h') ▸ (mem_sdiff.mp hn2.2.2).1))
    have hinj : Set.InjOn fn P_WB := by
      intro p1 h1 p2 h2 heq
      have h1' : p1 ∈ P_WB := Finset.mem_coe.mp h1
      have h2' : p2 ∈ P_WB := Finset.mem_coe.mp h2
      dsimp only [fn] at heq; rw [dif_pos h1', dif_pos h2', Sigma.mk.inj_iff] at heq
      obtain ⟨hu_eq, hi_eq⟩ := heq
      rw [heq_eq_eq] at hi_eq
      have h1e := (hg p1 h1').2; have h2e : ({p2.1, g p1 h1'} : Blk) ∈ N p1.2 := by rw [hi_eq, hu_eq]; exact (hg p2 h2').2
      have he_eq : ({p1.1, g p1 h1'} : Blk) = {p2.1, g p1 h1'} := by
        by_contra hne; exact disjoint_left.mp (hN.hmatch p1.2 _ h1e _ h2e hne)
          (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      have hv_eq : p1.1 = p2.1 := by
        have hne1 : p1.1 ≠ g p1 h1' := fun h => by
          have h2'' := (mem_filter.mp (hN.hpairs p1.2 h1e)).2; rw [h, pair_eq_singleton, card_singleton] at h2''; omega
        have hin : p1.1 ∈ ({p2.1, g p1 h1'} : Blk) := he_eq ▸ (by simp)
        rcases mem_insert.mp hin with h' | h'; exact h'; exact absurd (mem_singleton.mp h') hne1
      cases p1; cases p2; simp only at hi_eq hv_eq; subst hi_eq; subst hv_eq; rfl
    have hq0_in : (⟨n0, c0⟩ : Σ _ : Pt, Fin 6) ∈ P'.sigma fun u => nCols N u ∩ B := by
      have hn0P' : n0 ∈ P' := by
        have h := hn0.2.2; rw [hSB_rem_eq] at h; rcases mem_insert.mp h with h' | h'; simp [P', h']; simp [P', mem_singleton.mp h']
      exact mem_sigma.mpr ⟨hn0P', mem_inter.mpr ⟨mem_nCols_iff.mpr ⟨{v0, n0}, hn0.1, by simp⟩, hn0.2.1⟩⟩
    have hq2_in : (⟨n2, c2⟩ : Σ _ : Pt, Fin 6) ∈ P'.sigma fun u => nCols N u ∩ B := by
      have hn2P' : n2 ∈ P' := by
        have h := hn2.2.2; rw [hSB_rem_eq] at h; rcases mem_insert.mp h with h' | h'; simp [P', h']; simp [P', mem_singleton.mp h']
      exact mem_sigma.mpr ⟨hn2P', mem_inter.mpr ⟨mem_nCols_iff.mpr ⟨{v2, n2}, hn2.1, by simp⟩, hn2.2.1⟩⟩
    have hq02_ne : (⟨n0, c0⟩ : Σ _ : Pt, Fin 6) ≠ ⟨n2, c2⟩ := fun h => by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact hn0_ne_n2 h.1
    have hGood_le : GoodT.card + 2 ≤ (P'.sigma fun u => nCols N u ∩ B).card := by
      have hsub : insert (⟨n0, c0⟩ : Σ _ : Pt, Fin 6) (insert ⟨n2, c2⟩ GoodT) ⊆ P'.sigma fun u => nCols N u ∩ B :=
        insert_subset hq0_in (insert_subset hq2_in (filter_subset _ _))
      have h0not : (⟨n0, c0⟩ : Σ _ : Pt, Fin 6) ∉ insert ⟨n2, c2⟩ GoodT := fun h => by
        rcases mem_insert.mp h with h' | h'; exact hq02_ne h'; exact (mem_filter.mp h').2.1 ⟨rfl, rfl⟩
      have h2not : (⟨n2, c2⟩ : Σ _ : Pt, Fin 6) ∉ GoodT := fun h => (mem_filter.mp h).2.2 ⟨rfl, rfl⟩
      have hc' := card_le_card hsub
      rw [card_insert_of_notMem h0not, card_insert_of_notMem h2not] at hc'; exact hc'
    have hx_nB : (nCols N x ∩ B).card ≤ 2 := by
      have hsub : nCols N x ∩ B ⊆ B.erase cx := fun i hi => by
        refine mem_erase.mpr ⟨?_, (mem_inter.mp hi).2⟩
        rintro rfl
        exact disjoint_left.mp (disjoint_tCols_nCols hN x)
          (mem_tCols_iff.mpr ⟨⟨tx, htxT⟩, hx_tx, rfl⟩) (mem_inter.mp hi).1
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hcxB, hB3])
    have hy_nB : (nCols N y ∩ B).card ≤ if d T y = 2 then 1 else 0 := by
      rcases hy_d_bounds with h2 | ⟨h3, h0⟩
      · rw [if_pos h2]
        have hsub : nCols N y ∩ B ⊆ (B.erase c0').erase c2' := fun i hi => by
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, (mem_inter.mp hi).2⟩⟩
          · rintro rfl; exact disjoint_left.mp (disjoint_tCols_nCols hN y)
              (mem_tCols_iff.mpr ⟨⟨t2, ht2T⟩, hy_t2, rfl⟩) (mem_inter.mp hi).1
          · rintro rfl; exact disjoint_left.mp (disjoint_tCols_nCols hN y)
              (mem_tCols_iff.mpr ⟨⟨t0, ht0T⟩, hy_t0, rfl⟩) (mem_inter.mp hi).1
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_erase.mpr ⟨hc0'_ne_c2'.symm, hc2'B⟩), card_erase_of_mem hc0'B, hB3])
      · rw [if_neg (by omega : d T y ≠ 2)]
        have hle : (nCols N y ∩ B).card ≤ (nCols N y).card := card_le_card inter_subset_left
        rw [card_nCols hN y, h0] at hle; omega
    have hP'_sum : (P'.sigma fun u => nCols N u ∩ B).card ≤ (if d T y = 2 then 3 else 2) + 2 := by
      rw [card_sigma]
      have hxnot : x ∉ ({y, z1, z2} : Blk) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hyx.symm, (hprot_z z1 hz1_in).2.1.symm, (hprot_z z2 hz2_in).2.1.symm⟩
      have hynot : y ∉ ({z1, z2} : Blk) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => disjoint_left.mp hSASB_disj (mem_sdiff.mp hy_in).1 (h ▸ (mem_sdiff.mp hz1_in).1),
          fun h => disjoint_left.mp hSASB_disj (mem_sdiff.mp hy_in).1 (h ▸ (mem_sdiff.mp hz2_in).1)⟩
      rw [sum_insert hxnot, sum_insert hynot, sum_pair hz12, (hz_info z1 hz1_in).2.2.2.2.1, (hz_info z2 hz2_in).2.2.2.2.1]
      split_ifs at hy_nB ⊢ <;> omega
    have hle := card_le_card hsubT
    rw [card_image_of_injOn hinj, card_sigma] at hle
    omega
  -- Step 4: Triple incidence sums in A and B!
  have hW_t_plus_n : ∀ (Scol : Finset (Fin 6)), Scol.card = 3 →
      (∑ w ∈ W, (tCols c w ∩ Scol).card) + (∑ w ∈ W, (nCols N w ∩ Scol).card) = 12 := fun Scol hSc => by
    rw [← sum_add_distrib]
    have heach : ∀ w ∈ W, (tCols c w ∩ Scol).card + (nCols N w ∩ Scol).card = 3 := fun w hw => by
      have hd : Disjoint (tCols c w ∩ Scol) (nCols N w ∩ Scol) :=
        disjoint_left.mpr fun i h1 h2 => disjoint_left.mp (disjoint_tCols_nCols hN w) (mem_inter.mp h1).1 (mem_inter.mp h2).1
      rw [← card_union_of_disjoint hd, ← union_inter_distrib_right]
      change (usedCols c N w ∩ Scol).card = 3
      rw [hW_free0 w hw, univ_inter, hSc]
    rw [sum_congr rfl heach, sum_const, smul_eq_mul, hW4]
  have hW_tA_ge9 : 9 ≤ ∑ w ∈ W, (tCols c w ∩ A).card := by have := hW_t_plus_n A hA3; omega
  have hW_tB_ge : (if d T y = 2 then 9 else 10) ≤ ∑ w ∈ W, (tCols c w ∩ B).card := by
    have := hW_t_plus_n B hB3; split_ifs at hW_nB_le ⊢ <;> omega
  -- Total triple incidences in any Scol is a multiple of 3 and ≤ 3 * 2 * |Scol| = 18
  have htot_mul3 : ∀ (Scol : Finset (Fin 6)), Scol.card = 3 →
      ∃ m : ℕ, m ≤ 6 ∧ ∑ v : Pt, (tCols c v ∩ Scol).card = 3 * m := fun Scol hSc => by
    let TS := univ.filter fun A' : ↑T => c A' ∈ Scol
    have hm6 : TS.card ≤ 6 := by
      have hsub : TS ⊆ Scol.biUnion fun i => univ.filter fun A' : ↑T => c A' = i := fun A' hA' =>
        mem_biUnion.mpr ⟨c A', (mem_filter.mp hA').2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      exact (card_le_card hsub).trans (card_biUnion_le.trans (by
        calc ∑ i ∈ Scol, (univ.filter fun A' : ↑T => c A' = i).card
            ≤ ∑ _i ∈ Scol, 2 := sum_le_sum fun i _ => hpair i
          _ = 6 := by rw [sum_const, smul_eq_mul, hSc]))
    refine ⟨TS.card, hm6, ?_⟩
    have hbij : ∀ v : Pt, (tCols c v ∩ Scol).card = (TS.filter fun A' : ↑T => v ∈ A'.1).card := fun v => by
      refine (card_bij (fun (A' : ↑T) _ => c A') ?_ ?_ ?_).symm
      · intro A' hA'; obtain ⟨hA'TS, hvA'⟩ := mem_filter.mp hA'
        exact mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨A', hvA', rfl⟩, (mem_filter.mp hA'TS).2⟩
      · intro A1 h1 A2 h2 heq; by_contra hne
        exact hc A1 A2 hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
      · intro i hi; obtain ⟨ht, hiS⟩ := mem_inter.mp hi
        obtain ⟨A', hvA', hAi⟩ := mem_tCols_iff.mp ht
        exact ⟨A', mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hAi ▸ hiS⟩, hvA'⟩, hAi⟩
    calc ∑ v : Pt, (tCols c v ∩ Scol).card
        = ∑ v : Pt, (TS.filter fun A' : ↑T => v ∈ A'.1).card := sum_congr rfl fun v _ => hbij v
      _ = ∑ v : Pt, ∑ A' ∈ TS, if v ∈ A'.1 then 1 else 0 := sum_congr rfl fun v _ => by rw [← sum_filter, card_eq_sum_ones]
      _ = ∑ A' ∈ TS, ∑ v : Pt, if v ∈ A'.1 then 1 else 0 := sum_comm
      _ = ∑ A' ∈ TS, A'.1.card := sum_congr rfl fun A' _ => by
            rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp
      _ = ∑ _A' ∈ TS, 3 := sum_congr rfl fun A' _ => Packing.size hT A'.1 A'.2
      _ = 3 * TS.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  -- Partition univ = SA ∪ SB ∪ W
  have hQ_disj_W : Disjoint Q W := disjoint_sdiff
  have hQW_univ : Q ∪ W = univ := union_sdiff_of_subset (subset_univ Q)
  have hSA_sumA : ∑ v ∈ SA, (tCols c v ∩ A).card = 0 := by
    refine sum_eq_zero fun v hv => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
    have hv_cases : v = v0 ∨ v = v2 ∨ v = x ∨ v = y := by
      by_cases h02' : v ∈ ({v0, v2} : Blk)
      · rcases mem_insert.mp h02' with rfl | h'; exact Or.inl rfl; exact Or.inr (Or.inl (mem_singleton.mp h'))
      · have hrem : v ∈ SA \ {v0, v2} := mem_sdiff.mpr ⟨hv, h02'⟩
        rw [hSA_rem_eq] at hrem; rcases mem_insert.mp hrem with rfl | h'
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp h')))
    rcases hv_cases with hv0 | hv2 | hvx | hvy
    · rw [hv0] at hi; exact (mem_sdiff.mp (hd0.2.2.symm ▸ (mem_inter.mp hi).2)).2 (mem_union_left _ (mem_inter.mp hi).1)
    · rw [hv2] at hi; exact (mem_sdiff.mp (hd2.2.2.symm ▸ (mem_inter.mp hi).2)).2 (mem_union_left _ (mem_inter.mp hi).1)
    · rw [hvx] at hi
      have ht_eq : tCols c x = {cx} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (mem_tCols_iff.mpr ⟨⟨tx, htxT⟩, hx_tx, rfl⟩)) (by rw [card_tCols hc x, hx, card_singleton])).symm
      have hicx : i = cx := mem_singleton.mp (ht_eq ▸ (mem_inter.mp hi).1)
      exact disjoint_left.mp hAB_disj (mem_inter.mp hi).2 (hicx ▸ hcxB)
    · rw [hvy] at hi; exact disjoint_left.mp hAB_disj (mem_inter.mp hi).2 (hy_tColsB (mem_inter.mp hi).1)
  have hSB_sumA : ∑ v ∈ SB, (tCols c v ∩ A).card = 8 := by
    have heach : ∀ v ∈ SB, (tCols c v ∩ A).card = 2 := fun v hv => by
      have ht_subA : tCols c v ⊆ A := by
        by_cases h13' : v ∈ ({v1, v3} : Blk)
        · rcases mem_insert.mp h13' with rfl | h'
          · intro i hi; by_contra hnotA
            have hiB : i ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
            exact (mem_sdiff.mp (hd1.2.2.symm ▸ hiB)).2 (mem_union_left _ hi)
          · rw [mem_singleton.mp h']; intro i hi; by_contra hnotA
            have hiB : i ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
            exact (mem_sdiff.mp (hd3.2.2.symm ▸ hiB)).2 (mem_union_left _ hi)
        · exact (hz_info v (mem_sdiff.mpr ⟨hv, h13'⟩)).2.2.1
      rw [inter_eq_left.mpr ht_subA, card_tCols hc v]
      by_cases h13' : v ∈ ({v1, v3} : Blk)
      · rcases mem_insert.mp h13' with rfl | h'; exact hd1.1; rw [mem_singleton.mp h']; exact hd3.1
      · exact (hz_info v (mem_sdiff.mpr ⟨hv, h13'⟩)).1
    rw [sum_congr rfl heach, sum_const, smul_eq_mul, hSB_eq]
  -- So ∑_{w ∈ W} |tCols w ∩ A| = 10!
  have hW_tA_10 : ∑ w ∈ W, (tCols c w ∩ A).card = 10 := by
    obtain ⟨mA, hmA6, hmA_eq⟩ := htot_mul3 A hA3
    rw [← hQW_univ, sum_union hQ_disj_W, sum_union hSASB_disj, hSA_sumA, hSB_sumA] at hmA_eq
    omega
  -- Similarly for B:
  have hSB_sumB : ∑ v ∈ SB, (tCols c v ∩ B).card = 0 := by
    refine sum_eq_zero fun v hv => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
    have ht_subA : tCols c v ⊆ A := by
      by_cases h13' : v ∈ ({v1, v3} : Blk)
      · rcases mem_insert.mp h13' with rfl | h'
        · intro j hj; by_contra hnotA
          have hjB : j ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
          exact (mem_sdiff.mp (hd1.2.2.symm ▸ hjB)).2 (mem_union_left _ hj)
        · rw [mem_singleton.mp h']; intro j hj; by_contra hnotA
          have hjB : j ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
          exact (mem_sdiff.mp (hd3.2.2.symm ▸ hjB)).2 (mem_union_left _ hj)
      · exact (hz_info v (mem_sdiff.mpr ⟨hv, h13'⟩)).2.2.1
    exact disjoint_left.mp hAB_disj (ht_subA (mem_inter.mp hi).1) (mem_inter.mp hi).2
  have hSA_sumB : ∑ v ∈ SA, (tCols c v ∩ B).card = 5 + d T y := by
    have hSA_part : SA = insert v0 (insert v2 {x, y}) := by
      ext v; simp only [mem_insert, mem_singleton]; constructor
      · intro hv; by_cases h02' : v ∈ ({v0, v2} : Blk)
        · rcases mem_insert.mp h02' with rfl | h'; exact Or.inl rfl; exact Or.inr (Or.inl (mem_singleton.mp h'))
        · have hrem : v ∈ SA \ {v0, v2} := mem_sdiff.mpr ⟨hv, h02'⟩
          rw [hSA_rem_eq] at hrem; rcases mem_insert.mp hrem with rfl | h'
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp h')))
      · rintro (rfl | rfl | rfl | rfl)
        · exact hv0SA
        · exact hv2SA
        · exact (mem_sdiff.mp hx_in).1
        · exact (mem_sdiff.mp hy_in).1
    have ht_eq : ∀ v ∈ SA, (tCols c v ∩ B).card = d T v := fun v hv => by
      have hsub : tCols c v ⊆ B := by
        intro i hi; by_contra hnotB
        have hiA : i ∈ A := by by_contra hnotA; exact hnotB (by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩)
        have h0' : (tCols c v ∩ A).card = 0 := by
          have hs := hSA_sumA; rw [← add_sum_erase SA _ hv] at hs; omega
        have hpos : 0 < (tCols c v ∩ A).card := card_pos.mpr ⟨i, mem_inter.mpr ⟨hi, hiA⟩⟩
        omega
      rw [inter_eq_left.mpr hsub, card_tCols hc v]
    have hv0_not : v0 ∉ insert v2 ({x, y} : Blk) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨h02, hx_NT.2.1.symm, hy_NT.2.1.symm⟩
    have hv2_not : v2 ∉ ({x, y} : Blk) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hx_NT.2.2.1.symm, hy_NT.2.2.1.symm⟩
    rw [sum_congr rfl ht_eq, hSA_part, sum_insert hv0_not, sum_insert hv2_not, sum_pair hyx.symm, hd0.1, hd2.1, hx]
    omega
  -- Split on d T y = 2 vs d T y = 3!
  rcases hy_d_bounds with hy2 | ⟨hy3, hy0⟩
  · -- If d T y = 2: ∑_{w ∈ W} |tCols w ∩ B| = 11 => ∑_{w ∈ W} d T w = 21 > 20!
    have hW_tB_11 : ∑ w ∈ W, (tCols c w ∩ B).card = 11 := by
      obtain ⟨mB, hmB6, hmB_eq⟩ := htot_mul3 B hB3
      rw [← hQW_univ, sum_union hQ_disj_W, sum_union hSASB_disj, hSA_sumB, hSB_sumB, hy2] at hmB_eq
      rw [if_pos hy2] at hW_tB_ge
      omega
    have hW_dT_21 : ∑ w ∈ W, d T w = 21 := by
      have heach : ∀ w ∈ W, d T w = (tCols c w ∩ A).card + (tCols c w ∩ B).card := fun w _ => by
        rw [← card_tCols hc w]
        have hpart : tCols c w = (tCols c w ∩ A) ∪ (tCols c w ∩ B) := by
          ext i; simp only [mem_union, mem_inter, hB_eq, mem_sdiff, mem_univ, true_and]
          exact ⟨fun hi => by by_cases hiA : i ∈ A; exact Or.inl ⟨hi, hiA⟩; exact Or.inr ⟨hi, hiA⟩, fun h => h.elim And.left And.left⟩
        have hd : Disjoint (tCols c w ∩ A) (tCols c w ∩ B) :=
          disjoint_left.mpr fun i h1 h2 => disjoint_left.mp hAB_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
        conv_lhs => rw [hpart, card_union_of_disjoint hd]
      rw [sum_congr rfl heach, sum_add_distrib, hW_tA_10, hW_tB_11]
    have hW_dT_le20 : ∑ w ∈ W, d T w ≤ 20 := by
      calc ∑ w ∈ W, d T w ≤ ∑ _w ∈ W, 5 := sum_le_sum fun w _ => deg_le_five hT w
        _ = 5 * W.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ = 20 := by rw [hW4]
    omega
  · -- If d T y = 3, degN N y = 0: y has a triple ty in cx; tx = {x, v0, v2} is the other triple in cx!
    -- So tVerts c cx ∩ W has card ≤ 2 => at least 2 vertices of W need an N-edge in cx to {x, y, z1, z2} — IMPOSSIBLE!
    have hcx_ty : cx ∈ tCols c y := by
      have hu := hSA_useB y (mem_sdiff.mp hy_in).1 hcxB
      rcases mem_union.mp hu with ht | hn
      · exact ht
      · have hpos : 0 < (nCols N y).card := card_pos.mpr ⟨cx, hn⟩
        rw [card_nCols hN y, hy0] at hpos; omega
    obtain ⟨ty, hy_ty, hty_cx⟩ := mem_tCols_iff.mp hcx_ty
    have hty_ne_tx : ty ≠ ⟨tx, htxT⟩ := fun h => hy_nottx (by have h' : ty.1 = tx := congrArg Subtype.val h; exact h' ▸ hy_ty)
    have hcx_blocks : (univ.filter fun A' : ↑T => c A' = cx) = {⟨tx, htxT⟩, ty} := by
      have hsub : ({⟨tx, htxT⟩, ty} : Finset ↑T) ⊆ univ.filter fun A' : ↑T => c A' = cx := by
        intro A' hA'; rcases mem_insert.mp hA' with rfl | h'
        · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
        · rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨mem_univ _, hty_cx⟩
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hty_ne_tx.symm]; exact hpair cx)).symm
    have hW_inter_cx_le2 : (W ∩ tVerts c cx).card ≤ 2 := by
      have hsub : W ∩ tVerts c cx ⊆ ty.1.erase y := by
        intro w hw
        obtain ⟨hwW, hwt⟩ := mem_inter.mp hw
        obtain ⟨A', hA', hwA'⟩ := mem_biUnion.mp hwt
        rw [hcx_blocks] at hA'
        rcases mem_insert.mp hA' with rfl | h'
        · exfalso; dsimp only at hwA'; rw [htx_eq_set] at hwA'
          simp only [mem_insert, mem_singleton] at hwA'
          rcases hwA' with hw1 | hw2 | hw3
          · exact (mem_sdiff.mp hwW).2 (mem_union_left _ (hw1 ▸ (mem_sdiff.mp hx_in).1))
          · exact (mem_sdiff.mp hwW).2 (mem_union_left _ (hw2 ▸ hv0SA))
          · exact (mem_sdiff.mp hwW).2 (mem_union_left _ (hw3 ▸ hv2SA))
        · rw [mem_singleton.mp h'] at hwA'
          exact mem_erase.mpr ⟨fun hwy => (mem_sdiff.mp hwW).2 (mem_union_left _ (hwy ▸ (mem_sdiff.mp hy_in).1)), hwA'⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hy_ty, Packing.size hT ty.1 ty.2])
    have hex_w : (W \ tVerts c cx).Nonempty := card_pos.mp (by
      have h := card_sdiff_add_card_inter W (tVerts c cx); rw [hW4] at h; omega)
    obtain ⟨w, hw⟩ := hex_w
    obtain ⟨hwW, hwnot⟩ := mem_sdiff.mp hw
    have hcx_nw : cx ∈ nCols N w := by
      have hu : cx ∈ usedCols c N w := by rw [hW_free0 w hwW]; exact mem_univ _
      rcases mem_union.mp hu with ht | hn
      · exact absurd (mem_tVerts_iff.mpr ht) hwnot
      · exact hn
    obtain ⟨u, huP', hwu⟩ := hW_edge_to_P' cx w hwW hcx_nw
    have hcx_nu : cx ∈ nCols N u := mem_nCols_iff.mpr ⟨{w, u}, hwu, by simp⟩
    simp only [mem_insert, mem_singleton] at huP'
    rcases huP' with hu | hu | hu | hu
    · rw [hu] at hcx_nu; exact disjoint_left.mp (disjoint_tCols_nCols hN x) (mem_tCols_iff.mpr ⟨⟨tx, htxT⟩, hx_tx, rfl⟩) hcx_nu
    · rw [hu] at hcx_nu; exact disjoint_left.mp (disjoint_tCols_nCols hN y) hcx_ty hcx_nu
    · rw [hu] at hcx_nu; exact (hz_info z1 hz1_in).2.2.2.1 hcx_nu
    · rw [hu] at hcx_nu; exact (hz_info z2 hz2_in).2.2.2.1 hcx_nu

/- Subcase 2b: 3-path v0 - v1 - v2 - v3 in B6 with ALL FOUR ≠ x is impossible -/
private lemma no_path3_all_R {T : Spc} (hT : Packing T) (hT12 : T.card ≤ 12)
    {x : Pt} (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Fin 6} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2)
    {N : Fin 6 → Spc} (hN : Compat6 T c N) (hle6 : ∀ v, dE T N v ≤ 6)
    (hM1 : ∀ u ∈ B6 T N, ∀ w, ({u, w} : Blk) ∈ E6 T N → Disjoint (freeCols c N u) (freeCols c N w))
    (hM2 : ∀ u ∈ B6 T N, ∀ w z i, ({u, w} : Blk) ∈ E6 T N → i ∈ freeCols c N u →
      ({w, z} : Blk) ∈ N i → Disjoint (freeCols c N w) (freeCols c N z))
    (hM3 : ∀ u ∈ B6 T N, ∀ w z i, ({u, w} : Blk) ∈ E6 T N → i ∈ freeCols c N u →
      ({w, z} : Blk) ∈ N i → 5 ≤ dE T N z)
    (hMinN : ∀ i a b, ({a, b} : Blk) ∈ N i → 5 ≤ dE T N a ∨ 5 ≤ dE T N b)
    {v0 v1 v2 v3 : Pt} (h0B : v0 ∈ B6 T N) (h1B : v1 ∈ B6 T N) (h2B : v2 ∈ B6 T N) (h3B : v3 ∈ B6 T N)
    (h0x : v0 ≠ x) (h1x : v1 ≠ x) (h2x : v2 ≠ x) (h3x : v3 ≠ x)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3)
    (he01 : ({v0, v1} : Blk) ∈ E6 T N) (he12 : ({v1, v2} : Blk) ∈ E6 T N) (he23 : ({v2, v3} : Blk) ∈ E6 T N) :
    False := by
  have hi0 := (B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp h0B).2).resolve_left (fun h => h0x h.1)
  have hi1 := (B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp h1B).2).resolve_left (fun h => h1x h.1)
  have hi2 := (B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp h2B).2).resolve_left (fun h => h2x h.1)
  have hi3 := (B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp h3B).2).resolve_left (fun h => h3x h.1)
  set A := freeCols c N v0
  set B := freeCols c N v1
  have hAB_disj : Disjoint A B := hM1 v0 h0B v1 he01
  have hB_eq : B = univ \ A := compl_freeCols_eq hi0.2.2.2 hi1.2.2.2 hAB_disj
  have hF2_eq : freeCols c N v2 = A := by
    have h1 := compl_freeCols_eq hi1.2.2.2 hi2.2.2.2 (hM1 v1 h1B v2 he12)
    rw [hB_eq] at h1; ext i; simp [h1]
  have hF3_eq : freeCols c N v3 = B := by
    have h1 := compl_freeCols_eq hi2.2.2.2 hi3.2.2.2 (hM1 v2 h2B v3 he23)
    rw [hF2_eq] at h1; exact h1.trans hB_eq.symm
  obtain ⟨n0, c0, _, hn0_mem, hn0_uniq⟩ := unique_N_nbr hN hi0.2.2.1
  obtain ⟨n1, c1, _, hn1_mem, hn1_uniq⟩ := unique_N_nbr hN hi1.2.2.1
  obtain ⟨n2, c2, _, hn2_mem, hn2_uniq⟩ := unique_N_nbr hN hi2.2.2.1
  obtain ⟨n3, c3, _, hn3_mem, hn3_uniq⟩ := unique_N_nbr hN hi3.2.2.1
  have hc0B : c0 ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{v0, n0}, hn0_mem, by simp⟩))⟩
  have hc2B : c2 ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp (hF2_eq ▸ h)).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{v2, n2}, hn2_mem, by simp⟩))⟩
  have hc1A : c1 ∈ A := by by_contra hnotA; exact (mem_sdiff.mp (by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩ : c1 ∈ B)).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{v1, n1}, hn1_mem, by simp⟩))
  have hc3A : c3 ∈ A := by by_contra hnotA; exact (mem_sdiff.mp (hF3_eq.symm ▸ (by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩ : c3 ∈ B))).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{v3, n3}, hn3_mem, by simp⟩))
  have hn0_fB : freeCols c N n0 ⊆ B := fun i hi => by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp (hM2 v1 h1B v0 n0 c0 (by rwa [pair_comm]) hc0B hn0_mem) h hi⟩
  have hn2_fB : freeCols c N n2 ⊆ B := fun i hi => by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp (hM2 v1 h1B v2 n2 c2 he12 hc2B hn2_mem) (hF2_eq ▸ h) hi⟩
  have hn1_fA : freeCols c N n1 ⊆ A := fun i hi => by
    by_contra hnotA
    have hiB : i ∈ freeCols c N v1 := by change i ∈ B; rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
    exact disjoint_left.mp (hM2 v0 h0B v1 n1 c1 he01 hc1A hn1_mem) hiB hi
  have hn3_fA : freeCols c N n3 ⊆ A := fun i hi => by
    by_contra hnotA
    have hiB : i ∈ B := by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
    exact disjoint_left.mp (hM2 v2 h2B v3 n3 c3 he23 (hF2_eq ▸ hc3A) hn3_mem) (hF3_eq.symm ▸ hiB) hi
  have hn0_prot : 5 ≤ dE T N n0 := hM3 v1 h1B v0 n0 c0 (by rwa [pair_comm]) hc0B hn0_mem
  have hn2_prot : 5 ≤ dE T N n2 := hM3 v1 h1B v2 n2 c2 he12 hc2B hn2_mem
  have hn1_prot : 5 ≤ dE T N n1 := hM3 v0 h0B v1 n1 c1 he01 hc1A hn1_mem
  have hn3_prot : 5 ≤ dE T N n3 := hM3 v2 h2B v3 n3 c3 he23 (hF2_eq ▸ hc3A) hn3_mem
  set SA := univ.filter fun v : Pt => (freeCols c N v ∩ A).Nonempty
  set SB := univ.filter fun v : Pt => (freeCols c N v ∩ B).Nonempty
  set Q := SA ∪ SB
  set W := univ \ Q
  have hA3 : A.card = 3 := hi0.2.2.2
  have hB3 : B.card = 3 := hi1.2.2.2
  have hv0SA : v0 ∈ SA := mem_filter.mpr ⟨mem_univ _, by change (A ∩ A).Nonempty; rw [inter_self]; exact card_pos.mp (by omega)⟩
  have hv2SA : v2 ∈ SA := mem_filter.mpr ⟨mem_univ _, by rw [hF2_eq, inter_self]; exact card_pos.mp (by omega)⟩
  have hv1SB : v1 ∈ SB := mem_filter.mpr ⟨mem_univ _, by change (B ∩ B).Nonempty; rw [inter_self]; exact card_pos.mp (by omega)⟩
  have hv3SB : v3 ∈ SB := mem_filter.mpr ⟨mem_univ _, by rw [hF3_eq, inter_self]; exact card_pos.mp (by omega)⟩
  have hprot_subQ : prot6 T N ⊆ Q := fun v hv => by
    have hpos : 1 ≤ (freeCols c N v).card := by
      have := (mem_filter.mp hv).2; have := dE_eq hT hN v; have := card_freeCols hc hN v; have := Packing.full hT v; omega
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    by_cases hiA : i ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hi, hiA⟩⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hi, by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hiA⟩⟩⟩⟩)
  -- Bound |SA| ≤ 4 and |SB| ≤ 4 via NT_inter_le2
  have hSA_sub : SA \ {v0, v2} ⊆ univ.filter fun w : Pt => w ≠ v0 ∧ w ≠ v2 ∧
      (∃ t ∈ T, v0 ∈ t ∧ w ∈ t) ∧ (∃ t ∈ T, v2 ∈ t ∧ w ∈ t) := fun w hw => by
    obtain ⟨hwSA, hwnot⟩ := mem_sdiff.mp hw
    obtain ⟨i, hi⟩ := (mem_filter.mp hwSA).2
    obtain ⟨hiw, hiA⟩ := mem_inter.mp hi
    have hw0 : w ≠ v0 := fun h => hwnot (h ▸ mem_insert_self _ _)
    have hw2 : w ≠ v2 := fun h => hwnot (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hnotE0 : ({v0, w} : Blk) ∉ E6 T N := fun hE => disjoint_left.mp (hM1 v0 h0B w hE) hiA hiw
    have hnotE2 : ({v2, w} : Blk) ∉ E6 T N := fun hE => disjoint_left.mp (hM1 v2 h2B w hE) (hF2_eq ▸ hiA) hiw
    have hnotN0 : ({v0, w} : Blk) ∉ U6 N := fun hU => by
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU; exact disjoint_left.mp hAB_disj hiA (hn0_fB ((hn0_uniq w j hj).1 ▸ hiw))
    have hnotN2 : ({v2, w} : Blk) ∉ U6 N := fun hU => by
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU; exact disjoint_left.mp hAB_disj hiA (hn2_fB ((hn2_uniq w j hj).1 ▸ hiw))
    have hT0 : ∃ t ∈ T, v0 ∈ t ∧ w ∈ t := by
      by_contra hno; push Not at hno
      exact hnotE0 (mem_sdiff.mpr ⟨(pair_mem_P_iff hT hw0.symm).mpr fun t ht h => hno t ht h.1 h.2, hnotN0⟩)
    have hT2 : ∃ t ∈ T, v2 ∈ t ∧ w ∈ t := by
      by_contra hno; push Not at hno
      exact hnotE2 (mem_sdiff.mpr ⟨(pair_mem_P_iff hT hw2.symm).mpr fun t ht h => hno t ht h.1 h.2, hnotN2⟩)
    exact mem_filter.mpr ⟨mem_univ _, hw0, hw2, hT0, hT2⟩
  have hSB_sub : SB \ {v1, v3} ⊆ univ.filter fun w : Pt => w ≠ v1 ∧ w ≠ v3 ∧
      (∃ t ∈ T, v1 ∈ t ∧ w ∈ t) ∧ (∃ t ∈ T, v3 ∈ t ∧ w ∈ t) := fun w hw => by
    obtain ⟨hwSB, hwnot⟩ := mem_sdiff.mp hw
    obtain ⟨i, hi⟩ := (mem_filter.mp hwSB).2
    obtain ⟨hiw, hiB⟩ := mem_inter.mp hi
    have hw1 : w ≠ v1 := fun h => hwnot (h ▸ mem_insert_self _ _)
    have hw3 : w ≠ v3 := fun h => hwnot (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hnotE1 : ({v1, w} : Blk) ∉ E6 T N := fun hE => disjoint_left.mp (hM1 v1 h1B w hE) hiB hiw
    have hnotE3 : ({v3, w} : Blk) ∉ E6 T N := fun hE => disjoint_left.mp (hM1 v3 h3B w hE) (hF3_eq ▸ hiB) hiw
    have hnotN1 : ({v1, w} : Blk) ∉ U6 N := fun hU => by
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU; exact disjoint_left.mp hAB_disj (hn1_fA ((hn1_uniq w j hj).1 ▸ hiw)) hiB
    have hnotN3 : ({v3, w} : Blk) ∉ U6 N := fun hU => by
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU; exact disjoint_left.mp hAB_disj (hn3_fA ((hn3_uniq w j hj).1 ▸ hiw)) hiB
    have hT1 : ∃ t ∈ T, v1 ∈ t ∧ w ∈ t := by
      by_contra hno; push Not at hno
      exact hnotE1 (mem_sdiff.mpr ⟨(pair_mem_P_iff hT hw1.symm).mpr fun t ht h => hno t ht h.1 h.2, hnotN1⟩)
    have hT3 : ∃ t ∈ T, v3 ∈ t ∧ w ∈ t := by
      by_contra hno; push Not at hno
      exact hnotE3 (mem_sdiff.mpr ⟨(pair_mem_P_iff hT hw3.symm).mpr fun t ht h => hno t ht h.1 h.2, hnotN3⟩)
    exact mem_filter.mpr ⟨mem_univ _, hw1, hw3, hT1, hT3⟩
  have hSA_le4 : SA.card ≤ 4 := by
    have hsh : ∃ t ∈ T, v0 ∈ t ∧ v2 ∈ t := by
      obtain ⟨i, hiA⟩ := card_pos.mp (by omega : 0 < A.card)
      have hnotE : ({v0, v2} : Blk) ∉ E6 T N := fun hE => disjoint_left.mp (hM1 v0 h0B v2 hE) hiA (hF2_eq ▸ hiA)
      have hnotN : ({v0, v2} : Blk) ∉ U6 N := fun hU => by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU; exact disjoint_left.mp hAB_disj hiA (hn0_fB ((hn0_uniq v2 j hj).1 ▸ (hF2_eq ▸ hiA)))
      by_contra hno; push Not at hno
      exact hnotE (mem_sdiff.mpr ⟨(pair_mem_P_iff hT h02).mpr fun t ht h => hno t ht h.1 h.2, hnotN⟩)
    have h1 := card_sdiff_add_card_eq_card (show ({v0, v2} : Blk) ⊆ SA from insert_subset hv0SA (singleton_subset_iff.mpr hv2SA))
    have h2 := (card_le_card hSA_sub).trans (NT_inter_le2_of_common_triple hT h02 hi0.2.1 hi2.2.1 hsh)
    rw [card_pair h02] at h1; omega
  have hSB_le4 : SB.card ≤ 4 := by
    have hsh : ∃ t ∈ T, v1 ∈ t ∧ v3 ∈ t := by
      obtain ⟨i, hiB⟩ := card_pos.mp (by omega : 0 < B.card)
      have hnotE : ({v1, v3} : Blk) ∉ E6 T N := fun hE => disjoint_left.mp (hM1 v1 h1B v3 hE) hiB (hF3_eq ▸ hiB)
      have hnotN : ({v1, v3} : Blk) ∉ U6 N := fun hU => by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU; exact disjoint_left.mp hAB_disj (hn1_fA ((hn1_uniq v3 j hj).1 ▸ (hF3_eq ▸ hiB))) hiB
      by_contra hno; push Not at hno
      exact hnotE (mem_sdiff.mpr ⟨(pair_mem_P_iff hT h13).mpr fun t ht h => hno t ht h.1 h.2, hnotN⟩)
    have h1 := card_sdiff_add_card_eq_card (show ({v1, v3} : Blk) ⊆ SB from insert_subset hv1SB (singleton_subset_iff.mpr hv3SB))
    have h2 := (card_le_card hSB_sub).trans (NT_inter_le2_of_common_triple hT h13 hi1.2.1 hi3.2.1 hsh)
    rw [card_pair h13] at h1; omega
  have hQ_le8 : Q.card ≤ 8 := (card_union_le SA SB).trans (by omega)
  -- n0, n2 ∈ SB \ {v1, v3} and n1, n3 ∈ SA \ {v0, v2}; all four in P' = prot6 \ {v0, v1, v2, v3}
  have h4dist : ({v0, v1, v2, v3} : Blk).card = 4 := by
    have h01 : v0 ≠ v1 := fun h => by
      have h2 := (mem_filter.mp (mem_sdiff.mp he01).1).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
    have h03 : v0 ≠ v3 := fun h => by
      obtain ⟨i, hiA⟩ := card_pos.mp (by omega : 0 < A.card)
      exact disjoint_left.mp hAB_disj hiA (hF3_eq ▸ (h ▸ hiA))
    have h12 : v1 ≠ v2 := fun h => by
      have h2 := (mem_filter.mp (mem_sdiff.mp he12).1).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
    have h23 : v2 ≠ v3 := fun h => by
      have h2 := (mem_filter.mp (mem_sdiff.mp he23).1).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
    rw [card_insert_of_notMem (by simp [h01, h02, h03]), card_insert_of_notMem (by simp [h12, h13]),
      card_insert_of_notMem (by simp [h23]), card_singleton]
  have hn0_SBrem : n0 ∈ SB \ {v1, v3} := by
    have hfpos : 1 ≤ (freeCols c N n0).card := by have := dE_eq hT hN n0; have := card_freeCols hc hN n0; have := Packing.full hT n0; omega
    obtain ⟨i, hi⟩ := card_pos.mp hfpos
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hi, hn0_fB hi⟩⟩⟩, fun h => ?_⟩
    rcases mem_insert.mp h with rfl | h'
    · exact (mem_sdiff.mp he01).2 (mem_biUnion.mpr ⟨c0, mem_univ _, hn0_mem⟩)
    · rw [mem_singleton.mp h'] at hn0_mem
      exact (mem_sdiff.mp (hF3_eq.symm ▸ hc0B)).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{v0, v3}, hn0_mem, by simp⟩))
  have hn2_SBrem : n2 ∈ SB \ {v1, v3} := by
    have hfpos : 1 ≤ (freeCols c N n2).card := by have := dE_eq hT hN n2; have := card_freeCols hc hN n2; have := Packing.full hT n2; omega
    obtain ⟨i, hi⟩ := card_pos.mp hfpos
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hi, hn2_fB hi⟩⟩⟩, fun h => ?_⟩
    rcases mem_insert.mp h with rfl | h'
    · exact (mem_sdiff.mp he12).2 (mem_biUnion.mpr ⟨c2, mem_univ _, by rwa [pair_comm]⟩)
    · rw [mem_singleton.mp h'] at hn2_mem
      exact (mem_sdiff.mp he23).2 (mem_biUnion.mpr ⟨c2, mem_univ _, hn2_mem⟩)
  have hn1_SArem : n1 ∈ SA \ {v0, v2} := by
    have hfpos : 1 ≤ (freeCols c N n1).card := by have := dE_eq hT hN n1; have := card_freeCols hc hN n1; have := Packing.full hT n1; omega
    obtain ⟨i, hi⟩ := card_pos.mp hfpos
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hi, hn1_fA hi⟩⟩⟩, fun h => ?_⟩
    rcases mem_insert.mp h with rfl | h'
    · exact (mem_sdiff.mp he01).2 (mem_biUnion.mpr ⟨c1, mem_univ _, by rwa [pair_comm]⟩)
    · rw [mem_singleton.mp h'] at hn1_mem
      exact (mem_sdiff.mp he12).2 (mem_biUnion.mpr ⟨c1, mem_univ _, hn1_mem⟩)
  have hn3_SArem : n3 ∈ SA \ {v0, v2} := by
    have hfpos : 1 ≤ (freeCols c N n3).card := by have := dE_eq hT hN n3; have := card_freeCols hc hN n3; have := Packing.full hT n3; omega
    obtain ⟨i, hi⟩ := card_pos.mp hfpos
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hi, hn3_fA hi⟩⟩⟩, fun h => ?_⟩
    rcases mem_insert.mp h with h' | h'
    · rw [h'] at hn3_mem
      have hc3A' : c3 ∈ freeCols c N v0 := hc3A
      exact (mem_sdiff.mp hc3A').2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{v3, v0}, hn3_mem, by simp⟩))
    · rw [mem_singleton.mp h'] at hn3_mem
      exact (mem_sdiff.mp he23).2 (mem_biUnion.mpr ⟨c3, mem_univ _, by rwa [pair_comm]⟩)
  -- Master degree inequality: ∑_{v ∈ univ \ prot6} degN N v + 4 ≤ ∑_{u ∈ P'} degN N u
  let V4 : Blk := {v0, v1, v2, v3}
  have hV4_sub_prot : V4 ⊆ prot6 T N := by
    intro v hv; simp only [V4, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by
      first | have := (mem_filter.mp h0B).2; omega | have := (mem_filter.mp h1B).2; omega
            | have := (mem_filter.mp h2B).2; omega | have := (mem_filter.mp h3B).2; omega⟩
  let P' := prot6 T N \ V4
  have hnotV4_n : n0 ∉ V4 ∧ n1 ∉ V4 ∧ n2 ∉ V4 ∧ n3 ∉ V4 := by
    have hn0' : n0 ∉ V4 := fun h => by
      simp only [V4, mem_insert, mem_singleton] at h; rcases h with h' | h' | h' | h'
      · have h2 := (mem_filter.mp (hN.hpairs c0 hn0_mem)).2; rw [h', pair_eq_singleton, card_singleton] at h2; omega
      · exact (mem_sdiff.mp hn0_SBrem).2 (h' ▸ mem_insert_self _ _)
      · obtain ⟨i, hiA⟩ := card_pos.mp (by omega : 0 < A.card)
        exact disjoint_left.mp hAB_disj hiA (hn0_fB (h' ▸ (hF2_eq.symm ▸ hiA)))
      · exact (mem_sdiff.mp hn0_SBrem).2 (h' ▸ mem_insert_of_mem (mem_singleton_self _))
    have hn2' : n2 ∉ V4 := fun h => by
      simp only [V4, mem_insert, mem_singleton] at h; rcases h with h' | h' | h' | h'
      · obtain ⟨i, hiA⟩ := card_pos.mp (by omega : 0 < A.card)
        exact disjoint_left.mp hAB_disj hiA (hn2_fB (h' ▸ hiA))
      · exact (mem_sdiff.mp hn2_SBrem).2 (h' ▸ mem_insert_self _ _)
      · have h2 := (mem_filter.mp (hN.hpairs c2 hn2_mem)).2; rw [h', pair_eq_singleton, card_singleton] at h2; omega
      · exact (mem_sdiff.mp hn2_SBrem).2 (h' ▸ mem_insert_of_mem (mem_singleton_self _))
    have hn1' : n1 ∉ V4 := fun h => by
      simp only [V4, mem_insert, mem_singleton] at h; rcases h with h' | h' | h' | h'
      · exact (mem_sdiff.mp hn1_SArem).2 (h' ▸ mem_insert_self _ _)
      · have h2 := (mem_filter.mp (hN.hpairs c1 hn1_mem)).2; rw [h', pair_eq_singleton, card_singleton] at h2; omega
      · exact (mem_sdiff.mp hn1_SArem).2 (h' ▸ mem_insert_of_mem (mem_singleton_self _))
      · obtain ⟨i, hiB⟩ := card_pos.mp (by omega : 0 < B.card)
        exact disjoint_left.mp hAB_disj (hn1_fA (h' ▸ (hF3_eq.symm ▸ hiB))) hiB
    have hn3' : n3 ∉ V4 := fun h => by
      simp only [V4, mem_insert, mem_singleton] at h; rcases h with h' | h' | h' | h'
      · exact (mem_sdiff.mp hn3_SArem).2 (h' ▸ mem_insert_self _ _)
      · obtain ⟨i, hiB⟩ := card_pos.mp (by omega : 0 < B.card)
        exact disjoint_left.mp hAB_disj (hn3_fA (h' ▸ hiB)) hiB
      · exact (mem_sdiff.mp hn3_SArem).2 (h' ▸ mem_insert_of_mem (mem_singleton_self _))
      · have h2 := (mem_filter.mp (hN.hpairs c3 hn3_mem)).2; rw [h', pair_eq_singleton, card_singleton] at h2; omega
    exact ⟨hn0', hn1', hn2', hn3'⟩
  have hmaster_N : (∑ v ∈ univ \ prot6 T N, degN N v) + 4 ≤ ∑ u ∈ P', degN N u := by
    let NonP := (univ \ prot6 T N) ∪ V4
    have hdisj_NV : Disjoint (univ \ prot6 T N) V4 :=
      disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h1).2 (hV4_sub_prot h2)
    have hsum_NonP : ∑ v ∈ NonP, degN N v = (∑ v ∈ univ \ prot6 T N, degN N v) + 4 := by
      rw [sum_union hdisj_NV]
      have hV4_4 : ∑ v ∈ V4, degN N v = 4 := by
        have h1 : ∑ v ∈ V4, degN N v = ∑ _v ∈ V4, 1 := sum_congr rfl fun v hv => by
          simp only [V4, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl; exact hi0.2.2.1; exact hi1.2.2.1; exact hi2.2.2.1; exact hi3.2.2.1
        rw [h1, sum_const, smul_eq_mul, mul_one, h4dist]
      rw [hV4_4]
    -- Map every (v, i) with v ∈ NonP, i ∈ nCols N v injectively into P'.sigma nCols N
    let Src := NonP.sigma (fun v => nCols N v)
    let Dst := P'.sigma (fun u => nCols N u)
    have hpick : ∀ p ∈ Src, ∃ u ∈ P', ({p.1, u} : Blk) ∈ N p.2 := fun p hp => by
      obtain ⟨hvNP, hi⟩ := mem_sigma.mp hp
      obtain ⟨e, heNi, hve⟩ := mem_nCols_iff.mp hi
      have h2 := (mem_filter.mp (hN.hpairs p.2 heNi)).2
      obtain ⟨u, _, rfl⟩ := pair_other h2 hve
      rcases mem_union.mp hvNP with hvout | hv4
      · have hu_prot : 5 ≤ dE T N u := (hMinN p.2 p.1 u heNi).resolve_left
          (fun h => (mem_sdiff.mp hvout).2 (mem_filter.mpr ⟨mem_univ _, h⟩))
        have hu_notV4 : u ∉ V4 := fun hu4 => by
          simp only [V4, mem_insert, mem_singleton] at hu4
          rcases hu4 with rfl | rfl | rfl | rfl
          · have heq := (hn0_uniq p.1 p.2 (by rwa [pair_comm])).1
            exact (mem_sdiff.mp hvout).2 (heq ▸ mem_filter.mpr ⟨mem_univ _, hn0_prot⟩)
          · have heq := (hn1_uniq p.1 p.2 (by rwa [pair_comm])).1
            exact (mem_sdiff.mp hvout).2 (heq ▸ mem_filter.mpr ⟨mem_univ _, hn1_prot⟩)
          · have heq := (hn2_uniq p.1 p.2 (by rwa [pair_comm])).1
            exact (mem_sdiff.mp hvout).2 (heq ▸ mem_filter.mpr ⟨mem_univ _, hn2_prot⟩)
          · have heq := (hn3_uniq p.1 p.2 (by rwa [pair_comm])).1
            exact (mem_sdiff.mp hvout).2 (heq ▸ mem_filter.mpr ⟨mem_univ _, hn3_prot⟩)
        exact ⟨u, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu_prot⟩, hu_notV4⟩, heNi⟩
      · simp only [V4, mem_insert, mem_singleton] at hv4
        rcases hv4 with h | h | h | h
        · have hu0 := (hn0_uniq u p.2 (h ▸ heNi)).1
          exact ⟨u, hu0 ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hn0_prot⟩, hnotV4_n.1⟩, heNi⟩
        · have hu1 := (hn1_uniq u p.2 (h ▸ heNi)).1
          exact ⟨u, hu1 ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hn1_prot⟩, hnotV4_n.2.1⟩, heNi⟩
        · have hu2 := (hn2_uniq u p.2 (h ▸ heNi)).1
          exact ⟨u, hu2 ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hn2_prot⟩, hnotV4_n.2.2.1⟩, heNi⟩
        · have hu3 := (hn3_uniq u p.2 (h ▸ heNi)).1
          exact ⟨u, hu3 ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hn3_prot⟩, hnotV4_n.2.2.2⟩, heNi⟩
    choose g hg using hpick
    let fn : (Σ _ : Pt, Fin 6) → (Σ _ : Pt, Fin 6) := fun p => if h : p ∈ Src then ⟨g p h, p.2⟩ else ⟨v0, 0⟩
    have hsub : Src.image fn ⊆ Dst := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      simp only [fn, dif_pos hp]
      exact mem_sigma.mpr ⟨(hg p hp).1, mem_nCols_iff.mpr ⟨{p.1, g p hp}, (hg p hp).2, by simp⟩⟩
    have hinj : Set.InjOn fn Src := by
      intro p1 h1 p2 h2 heq
      have h1' : p1 ∈ Src := Finset.mem_coe.mp h1
      have h2' : p2 ∈ Src := Finset.mem_coe.mp h2
      dsimp only [fn] at heq; rw [dif_pos h1', dif_pos h2', Sigma.mk.inj_iff] at heq
      obtain ⟨hu_eq, hi_eq⟩ := heq
      rw [heq_eq_eq] at hi_eq
      have h1e := (hg p1 h1').2; have h2e : ({p2.1, g p1 h1'} : Blk) ∈ N p1.2 := by rw [hi_eq, hu_eq]; exact (hg p2 h2').2
      have he_eq : ({p1.1, g p1 h1'} : Blk) = {p2.1, g p1 h1'} := by
        by_contra hne; exact disjoint_left.mp (hN.hmatch p1.2 _ h1e _ h2e hne)
          (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      have hv_eq : p1.1 = p2.1 := by
        have hne1 : p1.1 ≠ g p1 h1' := fun h => by
          have h2'' := (mem_filter.mp (hN.hpairs p1.2 h1e)).2; rw [h, pair_eq_singleton, card_singleton] at h2''; omega
        have hin : p1.1 ∈ ({p2.1, g p1 h1'} : Blk) := he_eq ▸ (by simp)
        rcases mem_insert.mp hin with h' | h'; exact h'; exact absurd (mem_singleton.mp h') hne1
      cases p1; cases p2; simp only at hi_eq hv_eq; subst hi_eq; subst hv_eq; rfl
    have hle := card_le_card hsub
    rw [card_image_of_injOn hinj, card_sigma, card_sigma] at hle
    have hS1 : ∑ v ∈ NonP, (nCols N v).card = ∑ v ∈ NonP, degN N v := sum_congr rfl fun v _ => card_nCols hN v
    have hS2 : ∑ u ∈ P', (nCols N u).card = ∑ u ∈ P', degN N u := sum_congr rfl fun u _ => card_nCols hN u
    rw [hS1, hS2, hsum_NonP] at hle; exact hle
  -- Now substitute ∑_{v ∈ W} degN N v = 6 * W.card - ∑_{v ∈ W} d T v
  have hW_sub_out : W ⊆ univ \ prot6 T N := fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hp => (mem_sdiff.mp hv).2 (hprot_subQ hp)⟩
  have hout_part : univ \ prot6 T N = W ∪ (Q \ prot6 T N) := by
    ext v; simp only [W, mem_union, mem_sdiff, mem_univ, true_and]
    exact ⟨fun h => by by_cases hvQ : v ∈ Q; exact Or.inr ⟨hvQ, h⟩; exact Or.inl hvQ,
      fun h => h.elim (fun hW hp => hW (hprot_subQ hp)) (fun hQp => hQp.2)⟩
  have hdisj_WQp : Disjoint W (Q \ prot6 T N) := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  have hW_dT_add_dN : (∑ v ∈ W, d T v) + (∑ v ∈ W, degN N v) = 6 * W.card := by
    rw [← sum_add_distrib]
    have heach : ∀ v ∈ W, d T v + degN N v = 6 := fun v hv => by
      have hf0 : (freeCols c N v).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => by
        by_cases hiA : i ∈ A
        · exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hi, hiA⟩⟩⟩))
        · exact (mem_sdiff.mp hv).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hi, by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hiA⟩⟩⟩⟩)))
      have := card_freeCols hc hN v; omega
    rw [sum_congr rfl heach, sum_const, smul_eq_mul, Nat.mul_comm]
  have htot_dT : (∑ v ∈ Q, d T v) + (∑ v ∈ W, d T v) = 3 * T.card := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ Q)]
    exact E19H4R1Analytic.sum_deg_eq_three_mul T (Packing.size hT)
  have hQ_part_sum : ∑ v ∈ Q, d T v = 8 + (∑ u ∈ P', d T u) + (∑ u ∈ Q \ prot6 T N, d T u) := by
    have hQp_sub : prot6 T N ⊆ Q := hprot_subQ
    have hsplit1 : Q = prot6 T N ∪ (Q \ prot6 T N) := (union_sdiff_of_subset hQp_sub).symm
    have hsplit2 : prot6 T N = V4 ∪ P' := (union_sdiff_of_subset hV4_sub_prot).symm
    have hV4_dT : ∑ v ∈ V4, d T v = 8 := by
      have h1 : ∑ v ∈ V4, d T v = ∑ _v ∈ V4, 2 := sum_congr rfl fun v hv => by
        simp only [V4, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl; exact hi0.2.1; exact hi1.2.1; exact hi2.2.1; exact hi3.2.1
      rw [h1, sum_const, smul_eq_mul, h4dist]
    have hsp1 : ∑ v ∈ Q, d T v = (∑ v ∈ prot6 T N, d T v) + ∑ u ∈ Q \ prot6 T N, d T u := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hQp_sub]
    have hsp2 : ∑ v ∈ prot6 T N, d T v = 8 + ∑ u ∈ P', d T u := by
      rw [← hV4_dT, ← sum_union disjoint_sdiff, union_sdiff_of_subset hV4_sub_prot]
    omega
  -- Bound ∑_{u ∈ P'} degN N u vs ∑_{u ∈ P'} d T u:
  -- For u ∈ P' \ {x}: degN N u ≤ d T u; for x ∈ P': degN N x ≤ d T x + 3 (since d T x = 1, degN N x ≤ 4)
  have hP'_diff : ∑ u ∈ P', degN N u ≤ (∑ u ∈ P', d T u) + if x ∈ P' then 3 else 0 := by
    have hle_u : ∀ u ∈ P', u ≠ x → degN N u ≤ d T u := fun u hu hux => by
      have hp := (mem_filter.mp (mem_sdiff.mp hu).1).2
      have he := dE_eq hT hN u
      have hd2 : 2 ≤ d T u := by have := Packing.full hT u; have hne : d T u ≠ 1 := fun h => hux (huniq u h); omega
      omega
    by_cases hxP' : x ∈ P'
    · rw [if_pos hxP', ← add_sum_erase P' _ hxP', ← add_sum_erase P' _ hxP']
      have hxp := (mem_filter.mp (mem_sdiff.mp hxP').1).2
      have hxe := dE_eq hT hN x
      have hrest : ∑ u ∈ P'.erase x, degN N u ≤ ∑ u ∈ P'.erase x, d T u :=
        sum_le_sum fun u hu => hle_u u (mem_of_mem_erase hu) (mem_erase.mp hu).1
      omega
    · rw [if_neg hxP', add_zero]
      exact sum_le_sum fun u hu => hle_u u hu (fun h => hxP' (h ▸ hu))
  -- For every u ∈ Q \ prot6: d T u + degN N u ≥ 4!
  have hQp_ge4 : 4 * (Q \ prot6 T N).card ≤ (∑ u ∈ Q \ prot6 T N, d T u) + ∑ u ∈ Q \ prot6 T N, degN N u := by
    rw [← sum_add_distrib]
    calc 4 * (Q \ prot6 T N).card = ∑ _u ∈ Q \ prot6 T N, 4 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ u ∈ Q \ prot6 T N, (d T u + degN N u) := sum_le_sum fun u hu => by
          have hnot : ¬ 5 ≤ dE T N u := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
          have he := dE_eq hT hN u; have h5 := deg_le_five hT u; omega
  have hWcard : W.card + Q.card = 12 := by
    have := card_sdiff_add_card_eq_card (subset_univ Q); rw [card_univ, Fintype.card_fin] at this; exact this
  rw [hout_part, sum_union hdisj_WQp] at hmaster_N
  -- First eliminate x ∉ P':
  have hxP' : x ∈ P' := by
    by_contra hxnotP'
    rw [if_neg hxnotP', add_zero] at hP'_diff
    -- Gives Q.card = 8, Q \ prot6 = ∅ (so prot6 = Q and x ∈ W!), T.card = 12, and ∑_{u ∈ P'} degN u ≤ 8 => ∑_{v ∈ W} degN v ≤ 4 < 5 = degN x!
    have hQ8 : Q.card = 8 := by omega
    have hQp0 : (Q \ prot6 T N).card = 0 := by omega
    have hprot_eq : prot6 T N = Q := subset_antisymm hprot_subQ (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hQp0))
    have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun hxQ => hxnotP' (mem_sdiff.mpr ⟨hprot_eq.symm ▸ hxQ, by
      simp only [V4, mem_insert, mem_singleton, not_or]; exact ⟨h0x.symm, h1x.symm, h2x.symm, h3x.symm⟩⟩)⟩
    have hP'card : P'.card = 4 := by rw [card_sdiff_of_subset hV4_sub_prot, hprot_eq, hQ8, h4dist]
    have hP'_Nle8 : ∑ u ∈ P', degN N u ≤ 8 := by
      calc ∑ u ∈ P', degN N u ≤ ∑ _u ∈ P', 2 := sum_le_sum fun u hu => by
            have hp := (mem_filter.mp (mem_sdiff.mp hu).1).2
            have hux : u ≠ x := fun h => hxnotP' (h ▸ hu)
            have hd2 : 2 ≤ d T u := by have := Packing.full hT u; have hne : d T u ≠ 1 := fun h => hux (huniq u h); omega
            have := dE_eq hT hN u; omega
        _ = 8 := by rw [sum_const, smul_eq_mul, hP'card]
    have hx_dN5 : degN N x = 5 := by
      have hf0 : (freeCols c N x).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => by
        by_cases hiA : i ∈ A
        · exact (mem_sdiff.mp hxW).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hi, hiA⟩⟩⟩))
        · exact (mem_sdiff.mp hxW).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨i, mem_inter.mpr ⟨hi, by rw [hB_eq]; exact mem_sdiff.mpr ⟨mem_univ _, hiA⟩⟩⟩⟩)))
      have := card_freeCols hc hN x; omega
    have hW_ge5 : 5 ≤ ∑ v ∈ W, degN N v := by
      rw [← add_sum_erase W _ hxW, hx_dN5]; omega
    omega
  -- Now x ∈ P' => Q.card = 8, Q \ prot6 = ∅, SA ∩ SB = ∅, |SA| = |SB| = 4!
  rw [if_pos hxP'] at hP'_diff
  have hQ8 : Q.card = 8 := by omega
  have hQp0 : (Q \ prot6 T N).card = 0 := by omega
  have hprot_eq : prot6 T N = Q := subset_antisymm hprot_subQ (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hQp0))
  have hSA4 : SA.card = 4 := by have hu := card_union_le SA SB; change Q.card ≤ SA.card + SB.card at hu; omega
  have hSB4 : SB.card = 4 := by have hu := card_union_le SA SB; change Q.card ≤ SA.card + SB.card at hu; omega
  have hSASB_disj : Disjoint SA SB := by
    have h := card_union_add_card_inter SA SB
    rw [hSA4, hSB4, hQ8] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  -- x ∈ Q \ V4 = (SA \ {v0, v2}) ∪ (SB \ {v1, v3}): apply no_path3_all_R_xSA directly or reversed!
  have hxQ : x ∈ Q := hprot_eq ▸ (mem_sdiff.mp hxP').1
  rcases mem_union.mp hxQ with hxSA | hxSB
  · exact no_path3_all_R_xSA hT hT12 hx huniq hc hpair hN hMinN hi0.2.2.2 hi1.2.2.2 hAB_disj hB_eq
      ⟨hi0.2.1, hi0.2.2.1, rfl⟩ ⟨hi1.2.1, hi1.2.2.1, rfl⟩ ⟨hi2.2.1, hi2.2.2.1, hF2_eq⟩ ⟨hi3.2.1, hi3.2.2.1, hF3_eq⟩
      h02 h13 hSA4 hSB4 hSASB_disj hSA_sub hprot_eq
      (mem_sdiff.mpr ⟨hxSA, by simp [h0x.symm, h2x.symm]⟩)
      ⟨hn0_mem, hc0B, hn0_SBrem⟩ ⟨hn1_mem, hc1A, hn1_SArem⟩ ⟨hn2_mem, hc2B, hn2_SBrem⟩ ⟨hn3_mem, hc3A, hn3_SArem⟩
  · have hA_eq : A = univ \ B := by rw [hB_eq]; ext i; simp
    have hprot_eq' : prot6 T N = SB ∪ SA := by rw [hprot_eq, union_comm]
    exact no_path3_all_R_xSA hT hT12 hx huniq hc hpair hN hMinN hi1.2.2.2 hi0.2.2.2 hAB_disj.symm hA_eq
      ⟨hi3.2.1, hi3.2.2.1, hF3_eq⟩ ⟨hi2.2.1, hi2.2.2.1, hF2_eq⟩ ⟨hi1.2.1, hi1.2.2.1, rfl⟩ ⟨hi0.2.1, hi0.2.2.1, rfl⟩
      h13.symm h02.symm hSB4 hSA4 hSASB_disj.symm
      (by intro w hw
          have hw' : w ∈ SB \ {v1, v3} := by rw [pair_comm]; exact hw
          have hm := mem_filter.mp (hSB_sub hw')
          exact mem_filter.mpr ⟨mem_univ _, hm.2.2.1, hm.2.1, hm.2.2.2.2, hm.2.2.2.1⟩)
      hprot_eq'
      (mem_sdiff.mpr ⟨hxSB, by simp [h1x.symm, h3x.symm]⟩)
      ⟨hn3_mem, hc3A, by rw [pair_comm]; exact hn3_SArem⟩
      ⟨hn2_mem, hc2B, by rw [pair_comm]; exact hn2_SBrem⟩
      ⟨hn1_mem, hc1A, by rw [pair_comm]; exact hn1_SArem⟩
      ⟨hn0_mem, hc0B, by rw [pair_comm]; exact hn0_SBrem⟩

/- Main k = 6 recovery theorem given PairedSix -/
private lemma saturated_recovery_of_paired6 {T : Spc} (hT : Packing T) (hT12 : T.card ≤ 12)
    {x : Pt} (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Fin 6} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card ≤ 2) :
    SaturatedRecovery T := by
  obtain ⟨N0, hN0, hle0⟩ := phase1_exists hT hx huniq hc hpair
  let score (N : Fin 6 → Spc) : ℕ := 100 * (B6 T N).card + (U6 N).card
  let P (m : ℕ) : Prop := ∃ N : Fin 6 → Spc, Compat6 T c N ∧ (∀ v, dE T N v ≤ 6) ∧ score N = m
  have hEx : ∃ m, P m := ⟨score N0, N0, hN0, hle0, rfl⟩
  obtain ⟨N, hN, hle6, hsc⟩ := Nat.find_spec hEx
  have hmin : ∀ N' : Fin 6 → Spc, Compat6 T c N' → (∀ v, dE T N' v ≤ 6) → score N ≤ score N' :=
    fun N' hN' hle' => hsc.symm ▸ Nat.find_min' hEx ⟨N', hN', hle', rfl⟩
  have hU6_lt100 : ∀ N' : Fin 6 → Spc, Compat6 T c N' → (U6 N').card < 100 := fun N' hN' => by
    have hsub : U6 N' ⊆ univ.powersetCard 2 := by
      intro e he; obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp (hN'.hpairs i hi)).2⟩
    exact (card_le_card hsub).trans_lt (by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide)
  -- Move 1, Move 2, Move 3, MinN on N
  have hM1 : ∀ u ∈ B6 T N, ∀ w, ({u, w} : Blk) ∈ E6 T N → Disjoint (freeCols c N u) (freeCols c N w) := fun u hu w hwE => by
    rw [disjoint_left]; intro i hiu hiw
    obtain ⟨N', hN', hdE'⟩ := move1_step hN hwE hiu hiw
    have hle' : ∀ v, dE T N' v ≤ 6 := fun v => by rw [hdE' v]; have := hle6 v; omega
    have hsubB : B6 T N' ⊆ (B6 T N).erase u := fun v hv => by
      have h6' := (mem_filter.mp hv).2; rw [hdE' v] at h6'
      have hv6 : dE T N v = 6 := by have := hle6 v; split_ifs at h6' <;> omega
      have hvu : v ≠ u := fun h => by subst h; rw [if_pos (by simp)] at h6'; have := (mem_filter.mp hu).2; omega
      exact mem_erase.mpr ⟨hvu, mem_filter.mpr ⟨mem_univ _, hv6⟩⟩
    have hBlt : (B6 T N').card < (B6 T N).card := by
      have hc' := card_le_card hsubB; rw [card_erase_of_mem hu] at hc'
      have hpos := card_pos.mpr ⟨u, hu⟩; omega
    have hsc_le := hmin N' hN' hle'; have hUlt := hU6_lt100 N' hN'; dsimp only [score] at hsc_le; omega
  have hM2 : ∀ u ∈ B6 T N, ∀ w z i, ({u, w} : Blk) ∈ E6 T N → i ∈ freeCols c N u →
      ({w, z} : Blk) ∈ N i → Disjoint (freeCols c N w) (freeCols c N z) := fun u hu w z i huwE hiu hwz => by
    rw [disjoint_left]; intro j hjw hjz
    obtain ⟨N', hN', hdE'⟩ := move2_step hN huwE hiu hwz hjw hjz
    have hle' : ∀ v, dE T N' v ≤ 6 := fun v => by rw [hdE' v]; have := hle6 v; omega
    have hsubB : B6 T N' ⊆ (B6 T N).erase u := fun v hv => by
      have h6' := (mem_filter.mp hv).2; rw [hdE' v] at h6'
      have hv6 : dE T N v = 6 := by have := hle6 v; split_ifs at h6' <;> omega
      have hvu : v ≠ u := fun h => by subst h; rw [if_pos (by simp)] at h6'; have := (mem_filter.mp hu).2; omega
      exact mem_erase.mpr ⟨hvu, mem_filter.mpr ⟨mem_univ _, hv6⟩⟩
    have hBlt : (B6 T N').card < (B6 T N).card := by
      have hc' := card_le_card hsubB; rw [card_erase_of_mem hu] at hc'
      have hpos := card_pos.mpr ⟨u, hu⟩; omega
    have hsc_le := hmin N' hN' hle'; have hUlt := hU6_lt100 N' hN'; dsimp only [score] at hsc_le; omega
  have hM3 : ∀ u ∈ B6 T N, ∀ w z i, ({u, w} : Blk) ∈ E6 T N → i ∈ freeCols c N u →
      ({w, z} : Blk) ∈ N i → 5 ≤ dE T N z := fun u hu w z i huwE hiu hwz => by
    by_contra! hz4
    obtain ⟨N', hN', hdE'⟩ := move3_step hN huwE hiu hwz
    have hle' : ∀ v, dE T N' v ≤ 6 := fun v => by rw [hdE' v]; have := hle6 v; have := hle6 u; split_ifs <;> omega
    have hsubB : B6 T N' ⊆ (B6 T N).erase u := fun v hv => by
      have h6' := (mem_filter.mp hv).2; rw [hdE' v] at h6'
      by_cases hvu : v = u
      · rw [if_pos hvu] at h6'; have := (mem_filter.mp hu).2; omega
      · by_cases hvz : v = z
        · rw [if_neg hvu, if_pos hvz] at h6'; omega
        · rw [if_neg hvu, if_neg hvz] at h6'; exact mem_erase.mpr ⟨hvu, mem_filter.mpr ⟨mem_univ _, h6'⟩⟩
    have hBlt : (B6 T N').card < (B6 T N).card := by
      have hc' := card_le_card hsubB; rw [card_erase_of_mem hu] at hc'
      have hpos := card_pos.mpr ⟨u, hu⟩; omega
    have hsc_le := hmin N' hN' hle'; have hUlt := hU6_lt100 N' hN'; dsimp only [score] at hsc_le; omega
  have hMinN : ∀ i a b, ({a, b} : Blk) ∈ N i → 5 ≤ dE T N a ∨ 5 ≤ dE T N b := fun i a b hab => by
    by_contra hno; push Not at hno
    let N' := delEdge N i {a, b}
    have hN' : Compat6 T c N' := compat6_delEdge hN i {a, b}
    have hle' : ∀ v, dE T N' v ≤ 6 := fun v => by
      rw [dE_delEdge hN hab v]; by_cases hv : v ∈ ({a, b} : Blk)
      · rw [if_pos hv]; rcases mem_insert.mp hv with rfl | hv'; omega; rw [mem_singleton.mp hv']; omega
      · rw [if_neg hv]; have := hle6 v; omega
    have hBsub : B6 T N' ⊆ B6 T N := fun v hv => by
      have h6' := (mem_filter.mp hv).2; rw [dE_delEdge hN hab v] at h6'
      by_cases hv' : v ∈ ({a, b} : Blk)
      · rw [if_pos hv'] at h6'; rcases mem_insert.mp hv' with rfl | h' <;> [omega; (rw [mem_singleton.mp h'] at h6'; omega)]
      · rw [if_neg hv'] at h6'; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hBle : (B6 T N').card ≤ (B6 T N).card := card_le_card hBsub
    have hUlt : (U6 N').card < (U6 N).card := by
      rw [U6_delEdge hN hab]
      exact card_erase_lt_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, hab⟩)
    have hsc_le := hmin N' hN' hle'; dsimp only [score] at hsc_le; omega
  -- Package into SaturatedRecovery T at k = 6!
  have htrip : Triples (complete T) = T := (complete_props hT).2.2.2.2.1
  have htrip_mem : ∀ a : Blk, a ∈ Triples (complete T) → a ∈ T := fun a ha => htrip ▸ ha
  let c' : ↑(Triples (complete T)) → Fin 6 := fun A => c ⟨A.1, htrip_mem A.1 A.2⟩
  refine ⟨6, by decide, c', N, ?_, hN.hpairs, hN.hmatch, ?_, hN.hunique, hle6, ?_⟩
  · intro A B hne hint
    exact hc ⟨A.1, htrip_mem A.1 A.2⟩ ⟨B.1, htrip_mem B.1 B.2⟩
      (fun h => hne (Subtype.ext (congrArg (fun X : ↑T => X.1) h))) hint
  · intro A e he; exact hN.havoid ⟨A.1, htrip_mem A.1 A.2⟩ e he
  · -- Forest condition on B ⊆ B6 T N: if ∀ v ∈ B, deg_B v ≥ 2 => triangle or 3-path in B6 => False!
    intro B hB hBne
    by_contra hno; push Not at hno
    -- Helper: every v ∈ B has ≥ 2 distinct neighbors in B along E6 T N
    have hdeg2 : ∀ v ∈ B, 2 ≤ (B.filter fun w => ({v, w} : Blk) ∈ E6 T N).card := fun v hv => by
      have hge2 := hno v hv
      have hsub : (E6 T N).filter (fun e => v ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, d T w) ≤ 6) ⊆
          (B.filter fun w => ({v, w} : Blk) ∈ E6 T N).image fun w => ({v, w} : Blk) := by
        intro e he
        obtain ⟨heE, hve, heB, _⟩ := mem_filter.mp he
        have h2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
        obtain ⟨w, _, rfl⟩ := pair_other h2 hve
        exact mem_image.mpr ⟨w, mem_filter.mpr ⟨heB (by simp), heE⟩, rfl⟩
      have hle := (card_le_card hsub).trans card_image_le
      change 1 < ((E6 T N).filter (fun e => v ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, d T w) ≤ 6)).card at hge2
      omega
    obtain ⟨u0, hu0⟩ := hBne
    obtain ⟨a0, ha0, b0, hb0, hab0⟩ := one_lt_card.mp (by have := hdeg2 u0 hu0; omega : 1 < (B.filter fun w => ({u0, w} : Blk) ∈ E6 T N).card)
    have hex_v1 : ∃ v1 ∈ B, v1 ≠ x := if h : a0 = x then ⟨b0, (mem_filter.mp hb0).1, fun hb => hab0 (h.trans hb.symm)⟩
      else ⟨a0, (mem_filter.mp ha0).1, h⟩
    obtain ⟨v1, hv1B, hv1x⟩ := hex_v1
    obtain ⟨a1, ha1, b1, hb1, hab1⟩ := one_lt_card.mp (by have := hdeg2 v1 hv1B; omega : 1 < (B.filter fun w => ({v1, w} : Blk) ∈ E6 T N).card)
    have hex_v2 : ∃ v2 ∈ B, v2 ≠ x ∧ ({v1, v2} : Blk) ∈ E6 T N :=
      if h : a1 = x then ⟨b1, (mem_filter.mp hb1).1, fun hb => hab1 (h.trans hb.symm), (mem_filter.mp hb1).2⟩
      else ⟨a1, (mem_filter.mp ha1).1, h, (mem_filter.mp ha1).2⟩
    obtain ⟨v2, hv2B, hv2x, he12⟩ := hex_v2
    -- Pick v0 ∈ N_B(v1) \ {v2} and v3 ∈ N_B(v2) \ {v1}
    have hex_v0 : ∃ v0 ∈ B, v0 ≠ v2 ∧ ({v0, v1} : Blk) ∈ E6 T N := by
      have hpos : 0 < ((B.filter fun w => ({v1, w} : Blk) ∈ E6 T N).erase v2).card := by
        have h1 := hdeg2 v1 hv1B
        by_cases h2 : v2 ∈ B.filter fun w => ({v1, w} : Blk) ∈ E6 T N
        · rw [card_erase_of_mem h2]; omega
        · rw [erase_eq_of_notMem h2]; omega
      obtain ⟨v0, hv0⟩ := card_pos.mp hpos
      obtain ⟨hv02, hv0f⟩ := mem_erase.mp hv0
      exact ⟨v0, (mem_filter.mp hv0f).1, hv02, by rw [pair_comm]; exact (mem_filter.mp hv0f).2⟩
    have hex_v3 : ∃ v3 ∈ B, v3 ≠ v1 ∧ ({v2, v3} : Blk) ∈ E6 T N := by
      have hpos : 0 < ((B.filter fun w => ({v2, w} : Blk) ∈ E6 T N).erase v1).card := by
        have h1 := hdeg2 v2 hv2B
        by_cases h1' : v1 ∈ B.filter fun w => ({v2, w} : Blk) ∈ E6 T N
        · rw [card_erase_of_mem h1']; omega
        · rw [erase_eq_of_notMem h1']; omega
      obtain ⟨v3, hv3⟩ := card_pos.mp hpos
      obtain ⟨hv31, hv3f⟩ := mem_erase.mp hv3
      exact ⟨v3, (mem_filter.mp hv3f).1, hv31, (mem_filter.mp hv3f).2⟩
    obtain ⟨v0, hv0B, hv02, he01⟩ := hex_v0
    obtain ⟨v3, hv3B, hv31, he23⟩ := hex_v3
    have h0B6 : v0 ∈ B6 T N := hB hv0B
    have h1B6 : v1 ∈ B6 T N := hB hv1B
    have h2B6 : v2 ∈ B6 T N := hB hv2B
    have h3B6 : v3 ∈ B6 T N := hB hv3B
    by_cases h03 : v0 = v3
    · -- Triangle {v0, v1, v2} in B6 => pairwise disjoint freeCols of sizes ≥ 2, 3, 3 => 8 ≤ 6!
      subst h03
      have h0f : 2 ≤ (freeCols c N v0).card := by
        rcases B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp h0B6).2 with ⟨_, _, h2⟩ | ⟨_, _, _, h3⟩ <;> omega
      have h1f : (freeCols c N v1).card = 3 :=
        ((B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp h1B6).2).resolve_left (fun h => hv1x h.1)).2.2.2
      have h2f : (freeCols c N v2).card = 3 :=
        ((B6_vertex_info hT hx huniq hc hN hle6 (mem_filter.mp h2B6).2).resolve_left (fun h => hv2x h.1)).2.2.2
      have hd01 := hM1 v0 h0B6 v1 he01
      have hd12 := hM1 v1 h1B6 v2 he12
      have hd02 := hM1 v0 h0B6 v2 (by rw [pair_comm]; exact he23)
      have hu := card_le_univ (freeCols c N v0 ∪ freeCols c N v1 ∪ freeCols c N v2)
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩),
        card_union_of_disjoint hd01, Fintype.card_fin] at hu
      omega
    · by_cases hv0x : v0 = x
      · exact no_path3_x_end hT hx huniq hc hN hle6 hM1 hM2 hM3 h3B6 h2B6 h1B6 (hv0x ▸ h0B6)
          (fun h => h03 (hv0x.trans h.symm)) hv2x hv1x hv31
          (by rw [pair_comm]; exact he23) (by rw [pair_comm]; exact he12) (by rw [pair_comm, ← hv0x]; exact he01)
      · by_cases hv3x : v3 = x
        · exact no_path3_x_end hT hx huniq hc hN hle6 hM1 hM2 hM3 h0B6 h1B6 h2B6 (hv3x ▸ h3B6)
            hv0x hv1x hv2x hv02 he01 he12 (hv3x ▸ he23)
        · exact no_path3_all_R hT hT12 hx huniq hc hpair hN hle6 hM1 hM2 hM3 hMinN
            h0B6 h1B6 h2B6 h3B6 hv0x hv1x hv2x hv3x hv02 hv31.symm he01 he12 he23


end E19H4H3H4H1R1H1R1H1R1H1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro T hT x hx huniq _ hT12 _ hp6
  obtain ⟨c, hc, hpair⟩ := hp6
  exact E19H4H3H4H1R1H1R1H1R1H1.saturated_recovery_of_paired6 hT hT12 hx huniq hc hpair
