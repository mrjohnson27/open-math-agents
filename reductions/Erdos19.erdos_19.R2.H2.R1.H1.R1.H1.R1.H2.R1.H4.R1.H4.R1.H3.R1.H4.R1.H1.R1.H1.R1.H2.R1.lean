import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-! Reduction for unique degree-1 saturated packings at `|T| = 15`:
splits into `Balanced7 T`, `Colorable' (T \ {tx, B, C}) 5`, and `HasW9Split T`. -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace E19Seven15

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

private lemma seven_coloring_or_ag23 {T : Space}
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


private lemma exists_distinct_avoid {s : Block} {forb : Block} (h : forb.card < s.card) :
    ∃ x ∈ s, x ∉ forb := by
  have hne : (s \ forb).Nonempty := by
    rw [← card_pos]
    have h1 := card_sdiff_add_card_inter s forb
    have h2 : (s ∩ forb).card ≤ forb.card := card_le_card inter_subset_right
    omega
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩

private lemma pick_three_from_three {A : Block} (hA : A.card = 3)
    {p1 p2 p3 : Point} (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : p1 ∈ A → p2 ∉ A ∧ p3 ∉ A) :
    ∃ q1 q2 q3 : Point, q1 ∈ A ∧ q2 ∈ A ∧ q3 ∈ A ∧
      q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧ q1 ≠ p1 ∧ q2 ≠ p2 ∧ q3 ≠ p3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hA
  by_cases ha1 : a = p1
  · subst ha1
    have hbp2 : b ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
    have hcp2 : c ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
    have hbp3 : b ≠ p3 := fun h => (h1 (by simp)).2 (h ▸ by simp)
    have hcp3 : c ≠ p3 := fun h => (h1 (by simp)).2 (h ▸ by simp)
    exact ⟨b, c, a, by simp, by simp, by simp, hbc, hab.symm, hac.symm, hab.symm, hcp2, h13⟩
  · by_cases hb1 : b = p1
    · subst hb1
      have hap2 : a ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
      have hcp2 : c ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
      exact ⟨c, a, b, by simp, by simp, by simp, hac.symm, hbc.symm, hab, hbc.symm, hap2, h13⟩
    · by_cases hc1 : c = p1
      · subst hc1
        have hap2 : a ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
        have hbp2 : b ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
        exact ⟨a, b, c, by simp, by simp, by simp, hab, hac, hbc, hac, hbp2, h13⟩
      · -- p1 ∉ {a, b, c}
        by_cases ha2 : a = p2
        · subst ha2
          by_cases hb3 : b = p3
          · subst hb3
            exact ⟨b, c, a, by simp, by simp, by simp, hbc, hab.symm, hac.symm, hb1, hac.symm, hab⟩
          · exact ⟨c, b, a, by simp, by simp, by simp, hbc.symm, hac.symm, hab.symm, hc1, hab.symm, h23⟩
        · by_cases hb2 : b = p2
          · subst hb2
            by_cases hc3 : c = p3
            · subst hc3
              exact ⟨c, a, b, by simp, by simp, by simp, hac.symm, hbc.symm, hab, hc1, ha2, hbc⟩
            · exact ⟨a, c, b, by simp, by simp, by simp, hac, hab, hbc.symm, ha1, hbc.symm, h23⟩
          · by_cases hc3 : c = p3
            · subst hc3
              exact ⟨c, a, b, by simp, by simp, by simp, hac.symm, hbc.symm, hab, hc1, ha2, hbc⟩
            · exact ⟨a, b, c, by simp, by simp, by simp, hab, hac, hbc, ha1, hb2, hc3⟩

/-- Any `12` linear triples on at most `9` points (`AG(2,3)`) have support size `9`, uniform degree `4`,
    and partition into `4` parallel classes of `3` pairwise-disjoint triples each. -/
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

private lemma color7_of_disj_class {K C0 : Space} (_hC0K : C0 ⊆ K)
    (hdisj : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b → Disjoint a b)
    (hc : Colorable' (K \ C0) 6) : Colorable' K 7 := by
  obtain ⟨c, hc⟩ := hc
  let col : ↑K → Fin 7 := fun a =>
    if ha : a.1 ∈ C0 then ⟨6, by decide⟩
    else ⟨(c ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩).1, by have := (c ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩).2; omega⟩
  refine ⟨col, fun A B hne hmeet heq => ?_⟩
  have hv := congrArg Fin.val heq
  dsimp only [col] at hv
  by_cases hA : A.1 ∈ C0 <;> by_cases hB : B.1 ∈ C0
  · exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp
      (hdisj A.1 hA B.1 hB (fun h => hne (Subtype.ext h)))) hmeet
  · simp only [dif_pos hA, dif_neg hB] at hv
    have := (c ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩).2; omega
  · simp only [dif_neg hA, dif_pos hB] at hv
    have := (c ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩).2; omega
  · simp only [dif_neg hA, dif_neg hB] at hv
    exact hc ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩ ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext hv)

private abbrev ColorablePaired (K : Space) (k : ℕ) : Prop :=
  ∃ c : ↑K → Fin k,
    (∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
    (∀ γ : Fin k, (K.attach.filter fun A => c A = γ).card ≤ 2)

private abbrev Balanced7 (K : Space) : Prop :=
  ∃ c : ↑K → Fin 7,
    (∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
    (∃ γ0 : Fin 7, ∀ γ : Fin 7, γ ≠ γ0 → (K.attach.filter fun A => c A = γ).card ≤ 2)

private abbrev HasW9Split (K : Space) : Prop :=
  K.card = 15 ∧
  ∃ (C0_big C0 C1 C2 C3 : Finset (Finset (Fin 12))),
    C0_big ⊆ K ∧ C0_big.card = 3 ∧
    (∀ a ∈ C0_big, ∀ b ∈ C0_big, a ≠ b → Disjoint a b) ∧
    C0 ⊆ K \ C0_big ∧ C1 ⊆ K \ C0_big ∧ C2 ⊆ K \ C0_big ∧ C3 ⊆ K \ C0_big ∧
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
    (∀ a ∈ C2, ∀ b ∈ C3, (a ∩ b).Nonempty)

private lemma color6_of_disj_class {K C0 : Space} (_hC0K : C0 ⊆ K)
    (hdisj : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b → Disjoint a b)
    (hc : Colorable' (K \ C0) 5) : Colorable' K 6 := by
  obtain ⟨c, hc⟩ := hc
  let col : ↑K → Fin 6 := fun a =>
    if ha : a.1 ∈ C0 then ⟨5, by decide⟩
    else ⟨(c ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩).1, by have := (c ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩).2; omega⟩
  refine ⟨col, fun A B hne hmeet heq => ?_⟩
  have hv := congrArg Fin.val heq
  dsimp only [col] at hv
  by_cases hA : A.1 ∈ C0 <;> by_cases hB : B.1 ∈ C0
  · exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp
      (hdisj A.1 hA B.1 hB (fun h => hne (Subtype.ext h)))) hmeet
  · simp only [dif_pos hA, dif_neg hB] at hv
    have := (c ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩).2; omega
  · simp only [dif_neg hA, dif_pos hB] at hv
    have := (c ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩).2; omega
  · simp only [dif_neg hA, dif_neg hB] at hv
    exact hc ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩ ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext hv)

private lemma color7_of_disj_class_paired {K C0 : Space} (_hC0K : C0 ⊆ K)
    (hdisj : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b → Disjoint a b)
    (hc : ColorablePaired (K \ C0) 6) : Balanced7 K := by
  obtain ⟨c, hc, hpair⟩ := hc
  let col : ↑K → Fin 7 := fun a =>
    if ha : a.1 ∈ C0 then ⟨6, by decide⟩
    else ⟨(c ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩).1, by have := (c ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩).2; omega⟩
  refine ⟨col, fun A B hne hmeet heq => ?_, ⟨6, by decide⟩, fun γ hγ => ?_⟩
  · have hv := congrArg Fin.val heq
    dsimp only [col] at hv
    by_cases hA : A.1 ∈ C0 <;> by_cases hB : B.1 ∈ C0
    · exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp
        (hdisj A.1 hA B.1 hB (fun h => hne (Subtype.ext h)))) hmeet
    · simp only [dif_pos hA, dif_neg hB] at hv
      have := (c ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩).2; omega
    · simp only [dif_neg hA, dif_pos hB] at hv
      have := (c ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩).2; omega
    · simp only [dif_neg hA, dif_neg hB] at hv
      exact hc ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩ ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext hv)
  · have hlt6 : γ.1 < 6 := by have := γ.2; have hne6 : γ.1 ≠ 6 := fun h => hγ (Fin.ext h); omega
    let γ6 : Fin 6 := ⟨γ.1, hlt6⟩
    have hle : (K.attach.filter fun A => col A = γ).card ≤
        ((K \ C0).attach.filter fun A => c A = γ6).card := by
      have h1 : (K.attach.filter fun A => col A = γ).card =
          ((K.attach.filter fun A => col A = γ).image Subtype.val).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
      have h2 : ((K \ C0).attach.filter fun A => c A = γ6).card =
          (((K \ C0).attach.filter fun A => c A = γ6).image Subtype.val).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
      rw [h1, h2]
      refine card_le_card fun b hb => ?_
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hb
      have hcol := (mem_filter.mp hA).2
      have hnotC0 : A.1 ∉ C0 := fun hC0 => by
        have hv : (col A).1 = γ.1 := congrArg Fin.val hcol
        simp only [col, dif_pos hC0] at hv
        exact hγ (Fin.ext hv.symm)
      refine mem_image.mpr ⟨⟨A.1, mem_sdiff.mpr ⟨A.2, hnotC0⟩⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
      have hv : (col A).1 = γ.1 := congrArg Fin.val hcol
      simp only [col, dif_neg hnotC0] at hv
      exact Fin.ext hv
    exact hle.trans (hpair γ6)

/-- Helper: in a linear 3-uniform hypergraph, a triple `a` through `c1` (avoiding `c2`)
intersects at most `2` triples of a star `Sb` through `c2` (avoiding `c1`). -/
private lemma star_hit_le_two {T Sa Sb : Space} {c1 c2 : Point}
    (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T)
    (hSa : Sa ⊆ T) (hSb : Sb ⊆ T)
    (ha1 : ∀ a ∈ Sa, c1 ∈ a ∧ c2 ∉ a) (hb2 : ∀ b ∈ Sb, c2 ∈ b ∧ c1 ∉ b)
    {a : Block} (ha : a ∈ Sa) :
    (Sb.filter fun b => (a ∩ b).Nonempty).card ≤ 2 := by
  let Hit := Sb.filter fun b => (a ∩ b).Nonempty
  have hpick : ∀ b ∈ Hit, ∃ v ∈ a.erase c1, v ∈ b := fun b hb => by
    obtain ⟨hbS, ⟨v, hv⟩⟩ := mem_filter.mp hb
    have hva := (mem_inter.mp hv).1; have hvb := (mem_inter.mp hv).2
    have hvc1 : v ≠ c1 := fun h => (hb2 b hbS).2 (h ▸ hvb)
    exact ⟨v, mem_erase.mpr ⟨hvc1, hva⟩, hvb⟩
  choose g hg using hpick
  let f : Hit → ↑(a.erase c1) := fun b => ⟨g b.1 b.2, (hg b.1 b.2).1⟩
  have hf : Function.Injective f := by
    intro b1 b2 heq; apply Subtype.ext
    have hgx : g b1.1 b1.2 = g b2.1 b2.2 := congrArg Subtype.val heq
    have hne : g b1.1 b1.2 ≠ c2 := fun h => (ha1 a ha).2 (h ▸ mem_of_mem_erase (hg b1.1 b1.2).1)
    exact pair_eq_block hlin hne (hSb (mem_filter.mp b1.2).1) (hSb (mem_filter.mp b2.2).1)
      (hg b1.1 b1.2).2 (hb2 b1.1 (mem_filter.mp b1.2).1).1
      (hgx ▸ (hg b2.1 b2.2).2) (hb2 b2.1 (mem_filter.mp b2.2).1).1
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, card_erase_of_mem (ha1 a ha).1, h3 a (hSa ha)] at hle
  exact hle

/-- Helper: any 3-partite star union `T = S0 ∪ S1 ∪ S2` around 3 distinct points `x, y, z`
with `|Si| ≤ 4` (and `S_i` avoids the other two centers) has a paired 6-coloring via Tutte. -/
private lemma color6_of_tripartite {T S0 S1 S2 : Space} {x y z : Point}
    (hT12 : T.card ≤ 12) (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T)
    (hS01 : Disjoint S0 S1) (hS02 : Disjoint S0 S2) (hS12 : Disjoint S1 S2)
    (hTun : S0 ∪ S1 ∪ S2 = T)
    (h0_le : S0.card ≤ 4) (h1_le : S1.card ≤ 4) (h2_le : S2.card ≤ 4)
    (hS0x : ∀ a ∈ S0, x ∈ a ∧ y ∉ a ∧ z ∉ a)
    (hS1y : ∀ a ∈ S1, y ∈ a ∧ x ∉ a ∧ z ∉ a)
    (hS2z : ∀ a ∈ S2, z ∈ a ∧ x ∉ a ∧ y ∉ a) :
    ColorablePaired T 6 := by
  have hS0sub : S0 ⊆ T := by rw [← hTun]; exact subset_union_left.trans subset_union_left
  have hS1sub : S1 ⊆ T := by rw [← hTun]; exact subset_union_right.trans subset_union_left
  have hS2sub : S2 ⊆ T := by rw [← hTun]; exact subset_union_right
  obtain ⟨c, hc, hpair⟩ := paired_coloring_of_no_violator T 6 (by omega) fun H hHT => by
    let G := disjGraph H
    let Comp := G.ConnectedComponent
    let cFin (C : Comp) : Space :=
      (univ.filter fun u : ↑H => G.connectedComponentMk u = C).image Subtype.val
    have hcFin_card : ∀ C : Comp, (cFin C).card = Fintype.card C.supp := fun C => by
      rw [card_image_of_injective _ Subtype.val_injective]
      refine card_bij (fun u hu => ⟨u, (mem_filter.mp hu).2⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Subtype.mk.inj h) (fun ⟨u, hu⟩ _ => ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
    have hcFin_sub : ∀ C : Comp, cFin C ⊆ H := fun C a ha => by
      obtain ⟨u, _, rfl⟩ := mem_image.mp ha; exact u.2
    have hcFin_disj : ∀ C1 C2 : Comp, C1 ≠ C2 → Disjoint (cFin C1) (cFin C2) := fun C1 C2 hne => by
      rw [disjoint_left]; intro a h1 h2
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h1; obtain ⟨v, hv, heq⟩ := mem_image.mp h2
      exact hne ((mem_filter.mp hu).2.symm.trans ((Subtype.ext heq.symm) ▸ (mem_filter.mp hv).2))
    have hcFin_mem_of_disj : ∀ (C : Comp) {a b : Block}, a ∈ cFin C → b ∈ H → Disjoint a b → b ∈ cFin C := by
      intro C a b ha hb hdj
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      have hne : u ≠ ⟨b, hb⟩ := fun h => by
        have heq : u.1 = b := congrArg Subtype.val h
        rw [heq] at hdj
        have hemp := disjoint_self.mp hdj
        have hb3 := h3 b (hHT hb); rw [hemp] at hb3; simp at hb3
      have hadj : G.Adj u ⟨b, hb⟩ := (disjGraph_adj u ⟨b, hb⟩).mpr ⟨hne, hdj⟩
      exact mem_image.mpr ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_univ _,
        (SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).symm.trans
          (mem_filter.mp hu).2⟩, rfl⟩
    let oddComps := univ.filter fun C : Comp => Odd (cFin C).card
    have hodd_card : oddComps.card = G.oddComponents.ncard := by
      have hset : G.oddComponents =
          ((univ.filter (fun C : Comp => Odd (Fintype.card C.supp)) : Finset Comp) : Set Comp) := by
        ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_univ, true_and]
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [hset, Set.ncard_coe_finset, card_filter, card_filter]
      exact sum_congr rfl fun C _ => by rw [hcFin_card]
    have hcard_split : ∑ C : Comp, (cFin C).card = H.card := by
      have hfib := card_eq_sum_card_fiberwise (s := (univ : Finset ↑H)) (t := (univ : Finset Comp))
        (f := G.connectedComponentMk) (fun _ _ => mem_univ _)
      rw [card_univ, Fintype.card_coe] at hfib
      calc ∑ C : Comp, (cFin C).card = ∑ C : Comp, (univ.filter fun u : ↑H => G.connectedComponentMk u = C).card :=
            sum_congr rfl fun C _ => card_image_of_injective _ Subtype.val_injective
        _ = H.card := hfib.symm
    have heven : Even (H.card + G.oddComponents.ncard) := by
      rw [← hodd_card, ← hcard_split, card_filter, ← sum_add_distrib]
      refine sum_induction _ (fun n => Even n) (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ fun C _ => ?_
      rcases Nat.even_or_odd (cFin C).card with he | ho
      · rw [if_neg (Nat.not_odd_iff_even.mpr he), add_zero]; exact he
      · rw [if_pos ho]; exact ho.add_odd odd_one
    by_contra! hgt
    have h14 : 14 ≤ H.card + oddComps.card := by
      rw [← hodd_card] at heven; rcases heven with ⟨k, hk⟩; rw [← hodd_card] at hgt; omega
    let H0 := H ∩ S0; let H1 := H ∩ S1; let H2 := H ∩ S2
    have hH01 : Disjoint H0 H1 := disjoint_left.mpr fun a h1 h2 => disjoint_left.mp hS01 (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have hH02 : Disjoint H0 H2 := disjoint_left.mpr fun a h1 h2 => disjoint_left.mp hS02 (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have hH12 : Disjoint H1 H2 := disjoint_left.mpr fun a h1 h2 => disjoint_left.mp hS12 (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have hHun : H0 ∪ H1 ∪ H2 = H := by
      ext a; simp only [H0, H1, H2, mem_union, mem_inter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro ha; have haT : a ∈ S0 ∪ S1 ∪ S2 := hTun.symm ▸ hHT ha
        rcases mem_union.mp haT with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · exact Or.inl (Or.inl ⟨ha, h0⟩)
          · exact Or.inl (Or.inr ⟨ha, h1⟩)
        · exact Or.inr ⟨ha, h2⟩
    have hHcard : H0.card + H1.card + H2.card = H.card := by
      rw [← card_union_of_disjoint hH01, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hH02, hH12⟩), hHun]
    have hr0 : H0.card ≤ 4 := (card_le_card inter_subset_right).trans h0_le
    have hr1 : H1.card ≤ 4 := (card_le_card inter_subset_right).trans h1_le
    have hr2 : H2.card ≤ 4 := (card_le_card inter_subset_right).trans h2_le
    -- Cross-component lower bound: if a ∈ cFin C ∩ Hi, then (cFin C ∩ Hj).card ≥ Hj.card - 2
    have hcross : ∀ (C : Comp) (Hi Hj : Space) (ci cj : Point),
        Hi ⊆ H → Hj ⊆ H →
        (∀ a ∈ Hi, ci ∈ a ∧ cj ∉ a) → (∀ b ∈ Hj, cj ∈ b ∧ ci ∉ b) →
        (cFin C ∩ Hi).Nonempty → Hj.card - 2 ≤ (cFin C ∩ Hj).card := by
      intro C Hi Hj ci cj hHiH hHjH hci hcj ⟨a, ha⟩
      have haC := (mem_inter.mp ha).1; have haHi := (mem_inter.mp ha).2
      have hhit := star_hit_le_two h3 hlin (hHiH.trans hHT) (hHjH.trans hHT) hci hcj haHi
      have hsub : Hj \ Hj.filter (fun b => (a ∩ b).Nonempty) ⊆ cFin C ∩ Hj := by
        intro b hb; obtain ⟨hbHj, hbnot⟩ := mem_sdiff.mp hb
        have hdj : Disjoint a b := disjoint_iff_inter_eq_empty.mpr
          (not_nonempty_iff_eq_empty.mp fun hm => hbnot (mem_filter.mpr ⟨hbHj, hm⟩))
        exact mem_inter.mpr ⟨hcFin_mem_of_disj C haC (hHjH hbHj) hdj, hbHj⟩
      have hc := card_le_card hsub
      rw [card_sdiff_of_subset (filter_subset _ _)] at hc; omega
    -- Partition oddComps by first nonempty intersection with H0, H1, H2
    let O0 := oddComps.filter fun C => (cFin C ∩ H0).Nonempty
    let O1 := (oddComps \ O0).filter fun C => (cFin C ∩ H1).Nonempty
    let O2 := (oddComps \ O0) \ O1
    have hO_card : O0.card + O1.card + O2.card = oddComps.card := by
      have hsub1 : O0 ⊆ oddComps := filter_subset _ _
      have hsub2 : O1 ⊆ oddComps \ O0 := filter_subset _ _
      have h1 := card_sdiff_add_card_eq_card hsub1
      have h2 := card_sdiff_add_card_eq_card hsub2
      dsimp only [O2]; omega
    have hO2_nonemp : ∀ C ∈ O2, (cFin C ∩ H2).Nonempty := by
      intro C hC
      have hC1 := (mem_sdiff.mp hC).1; have hnot1 := (mem_sdiff.mp hC).2
      have hCodd := (mem_sdiff.mp hC1).1; have hnot0 := (mem_sdiff.mp hC1).2
      obtain ⟨a, haC⟩ := card_pos.mp (mem_filter.mp hCodd).2.pos
      have haH : a ∈ H0 ∪ H1 ∪ H2 := hHun.symm ▸ hcFin_sub C haC
      rcases mem_union.mp haH with h01 | ha2
      · rcases mem_union.mp h01 with ha0 | ha1
        · exact (hnot0 (mem_filter.mpr ⟨hCodd, ⟨a, mem_inter.mpr ⟨haC, ha0⟩⟩⟩)).elim
        · exact (hnot1 (mem_filter.mpr ⟨hC1, ⟨a, mem_inter.mpr ⟨haC, ha1⟩⟩⟩)).elim
      · exact ⟨a, mem_inter.mpr ⟨haC, ha2⟩⟩
    have hsum_part : ∀ (Hi : Space), Hi ⊆ H → ∑ C ∈ oddComps, (cFin C ∩ Hi).card ≤ Hi.card := by
      intro Hi hHiH
      have hpw : (oddComps : Set Comp).PairwiseDisjoint (fun C => cFin C ∩ Hi) := by
        intro C1 _ C2 _ h12; change Disjoint _ _
        exact disjoint_left.mpr fun a h1 h2 => disjoint_left.mp (hcFin_disj C1 C2 h12) (mem_inter.mp h1).1 (mem_inter.mp h2).1
      rw [← card_biUnion hpw]
      exact card_le_card fun a ha => by obtain ⟨_, _, ha'⟩ := mem_biUnion.mp ha; exact (mem_inter.mp ha').2
    have hO_split_sum : ∀ (f : Comp → ℕ), ∑ C ∈ oddComps, f C = ∑ C ∈ O0, f C + ∑ C ∈ O1, f C + ∑ C ∈ O2, f C := by
      intro f
      have h1 : O0 ∪ (oddComps \ O0) = oddComps := union_sdiff_of_subset (filter_subset _ _)
      have h2 : O1 ∪ O2 = oddComps \ O0 := union_sdiff_of_subset (filter_subset _ _)
      rw [← h1, sum_union disjoint_sdiff_self_right, ← h2, sum_union disjoint_sdiff_self_right, add_assoc]
    have hb0 : O0.card + (O1.card + O2.card) * (H0.card - 2) ≤ H0.card := by
      have htot := hsum_part H0 inter_subset_left
      rw [hO_split_sum] at htot
      have s0 : O0.card ≤ ∑ C ∈ O0, (cFin C ∩ H0).card := by
        calc O0.card = ∑ _C ∈ O0, 1 := by simp
          _ ≤ ∑ C ∈ O0, (cFin C ∩ H0).card := sum_le_sum fun C hC => card_pos.mpr (mem_filter.mp hC).2
      have s1 : O1.card * (H0.card - 2) ≤ ∑ C ∈ O1, (cFin C ∩ H0).card := by
        calc O1.card * (H0.card - 2) = ∑ _C ∈ O1, (H0.card - 2) := by simp
          _ ≤ ∑ C ∈ O1, (cFin C ∩ H0).card := sum_le_sum fun C hC =>
              hcross C H1 H0 y x inter_subset_left inter_subset_left
                (fun a ha => ⟨(hS1y a (mem_inter.mp ha).2).1, (hS1y a (mem_inter.mp ha).2).2.1⟩)
                (fun a ha => ⟨(hS0x a (mem_inter.mp ha).2).1, (hS0x a (mem_inter.mp ha).2).2.1⟩)
                (mem_filter.mp hC).2
      have s2 : O2.card * (H0.card - 2) ≤ ∑ C ∈ O2, (cFin C ∩ H0).card := by
        calc O2.card * (H0.card - 2) = ∑ _C ∈ O2, (H0.card - 2) := by simp
          _ ≤ ∑ C ∈ O2, (cFin C ∩ H0).card := sum_le_sum fun C hC =>
              hcross C H2 H0 z x inter_subset_left inter_subset_left
                (fun a ha => ⟨(hS2z a (mem_inter.mp ha).2).1, (hS2z a (mem_inter.mp ha).2).2.1⟩)
                (fun a ha => ⟨(hS0x a (mem_inter.mp ha).2).1, (hS0x a (mem_inter.mp ha).2).2.2⟩)
                (hO2_nonemp C hC)
      rw [add_mul]; omega
    have hb1 : O1.card + (O0.card + O2.card) * (H1.card - 2) ≤ H1.card := by
      have htot := hsum_part H1 inter_subset_left
      rw [hO_split_sum] at htot
      have s1 : O1.card ≤ ∑ C ∈ O1, (cFin C ∩ H1).card := by
        calc O1.card = ∑ _C ∈ O1, 1 := by simp
          _ ≤ ∑ C ∈ O1, (cFin C ∩ H1).card := sum_le_sum fun C hC => card_pos.mpr (mem_filter.mp hC).2
      have s0 : O0.card * (H1.card - 2) ≤ ∑ C ∈ O0, (cFin C ∩ H1).card := by
        calc O0.card * (H1.card - 2) = ∑ _C ∈ O0, (H1.card - 2) := by simp
          _ ≤ ∑ C ∈ O0, (cFin C ∩ H1).card := sum_le_sum fun C hC =>
              hcross C H0 H1 x y inter_subset_left inter_subset_left
                (fun a ha => ⟨(hS0x a (mem_inter.mp ha).2).1, (hS0x a (mem_inter.mp ha).2).2.1⟩)
                (fun a ha => ⟨(hS1y a (mem_inter.mp ha).2).1, (hS1y a (mem_inter.mp ha).2).2.1⟩)
                (mem_filter.mp hC).2
      have s2 : O2.card * (H1.card - 2) ≤ ∑ C ∈ O2, (cFin C ∩ H1).card := by
        calc O2.card * (H1.card - 2) = ∑ _C ∈ O2, (H1.card - 2) := by simp
          _ ≤ ∑ C ∈ O2, (cFin C ∩ H1).card := sum_le_sum fun C hC =>
              hcross C H2 H1 z y inter_subset_left inter_subset_left
                (fun a ha => ⟨(hS2z a (mem_inter.mp ha).2).1, (hS2z a (mem_inter.mp ha).2).2.2⟩)
                (fun a ha => ⟨(hS1y a (mem_inter.mp ha).2).1, (hS1y a (mem_inter.mp ha).2).2.2⟩)
                (hO2_nonemp C hC)
      rw [add_mul]; omega
    have hb2 : O2.card + (O0.card + O1.card) * (H2.card - 2) ≤ H2.card := by
      have htot := hsum_part H2 inter_subset_left
      rw [hO_split_sum] at htot
      have s2 : O2.card ≤ ∑ C ∈ O2, (cFin C ∩ H2).card := by
        calc O2.card = ∑ _C ∈ O2, 1 := by simp
          _ ≤ ∑ C ∈ O2, (cFin C ∩ H2).card := sum_le_sum fun C hC => card_pos.mpr (hO2_nonemp C hC)
      have s0 : O0.card * (H2.card - 2) ≤ ∑ C ∈ O0, (cFin C ∩ H2).card := by
        calc O0.card * (H2.card - 2) = ∑ _C ∈ O0, (H2.card - 2) := by simp
          _ ≤ ∑ C ∈ O0, (cFin C ∩ H2).card := sum_le_sum fun C hC =>
              hcross C H0 H2 x z inter_subset_left inter_subset_left
                (fun a ha => ⟨(hS0x a (mem_inter.mp ha).2).1, (hS0x a (mem_inter.mp ha).2).2.2⟩)
                (fun a ha => ⟨(hS2z a (mem_inter.mp ha).2).1, (hS2z a (mem_inter.mp ha).2).2.1⟩)
                (mem_filter.mp hC).2
      have s1 : O1.card * (H2.card - 2) ≤ ∑ C ∈ O1, (cFin C ∩ H2).card := by
        calc O1.card * (H2.card - 2) = ∑ _C ∈ O1, (H2.card - 2) := by simp
          _ ≤ ∑ C ∈ O1, (cFin C ∩ H2).card := sum_le_sum fun C hC =>
              hcross C H1 H2 y z inter_subset_left inter_subset_left
                (fun a ha => ⟨(hS1y a (mem_inter.mp ha).2).1, (hS1y a (mem_inter.mp ha).2).2.2⟩)
                (fun a ha => ⟨(hS2z a (mem_inter.mp ha).2).1, (hS2z a (mem_inter.mp ha).2).2.2⟩)
                (mem_filter.mp hC).2
      rw [add_mul]; omega
    -- Those 3 bounds force H0.card = 4, H1.card = 4, H2.card = 4, oddComps.card = 2!
    have h444 : H0.card = 4 ∧ H1.card = 4 ∧ H2.card = 4 ∧ oddComps.card = 2 := by
      have h0le : O0.card ≤ 4 := by omega
      have h1le : O1.card ≤ 4 := by omega
      have h2le : O2.card ≤ 4 := by omega
      interval_cases h0c : H0.card <;> interval_cases h1c : H1.card <;> interval_cases h2c : H2.card <;> omega
    obtain ⟨h40, h41, h42, hodd2⟩ := h444
    -- Every odd component C has ≥ 2 vertices in EACH of H0, H1, H2, so card ≥ 6!
    have hge6 : ∀ C ∈ oddComps, 6 ≤ (cFin C).card := by
      intro C hC
      have hne012 : (cFin C ∩ H0).Nonempty ∨ (cFin C ∩ H1).Nonempty ∨ (cFin C ∩ H2).Nonempty := by
        obtain ⟨a, ha⟩ := card_pos.mp (mem_filter.mp hC).2.pos
        have haH : a ∈ H0 ∪ H1 ∪ H2 := hHun.symm ▸ hcFin_sub C ha
        rcases mem_union.mp haH with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · exact Or.inl ⟨a, mem_inter.mpr ⟨ha, h0⟩⟩
          · exact Or.inr (Or.inl ⟨a, mem_inter.mpr ⟨ha, h1⟩⟩)
        · exact Or.inr (Or.inr ⟨a, mem_inter.mpr ⟨ha, h2⟩⟩)
      have h01 : (cFin C ∩ H0).Nonempty → 2 ≤ (cFin C ∩ H1).card := fun h => by
        have := hcross C H0 H1 x y inter_subset_left inter_subset_left
          (fun a ha => ⟨(hS0x a (mem_inter.mp ha).2).1, (hS0x a (mem_inter.mp ha).2).2.1⟩)
          (fun a ha => ⟨(hS1y a (mem_inter.mp ha).2).1, (hS1y a (mem_inter.mp ha).2).2.1⟩) h; omega
      have h02 : (cFin C ∩ H0).Nonempty → 2 ≤ (cFin C ∩ H2).card := fun h => by
        have := hcross C H0 H2 x z inter_subset_left inter_subset_left
          (fun a ha => ⟨(hS0x a (mem_inter.mp ha).2).1, (hS0x a (mem_inter.mp ha).2).2.2⟩)
          (fun a ha => ⟨(hS2z a (mem_inter.mp ha).2).1, (hS2z a (mem_inter.mp ha).2).2.1⟩) h; omega
      have h10 : (cFin C ∩ H1).Nonempty → 2 ≤ (cFin C ∩ H0).card := fun h => by
        have := hcross C H1 H0 y x inter_subset_left inter_subset_left
          (fun a ha => ⟨(hS1y a (mem_inter.mp ha).2).1, (hS1y a (mem_inter.mp ha).2).2.1⟩)
          (fun a ha => ⟨(hS0x a (mem_inter.mp ha).2).1, (hS0x a (mem_inter.mp ha).2).2.1⟩) h; omega
      have h12 : (cFin C ∩ H1).Nonempty → 2 ≤ (cFin C ∩ H2).card := fun h => by
        have := hcross C H1 H2 y z inter_subset_left inter_subset_left
          (fun a ha => ⟨(hS1y a (mem_inter.mp ha).2).1, (hS1y a (mem_inter.mp ha).2).2.2⟩)
          (fun a ha => ⟨(hS2z a (mem_inter.mp ha).2).1, (hS2z a (mem_inter.mp ha).2).2.2⟩) h; omega
      have h20 : (cFin C ∩ H2).Nonempty → 2 ≤ (cFin C ∩ H0).card := fun h => by
        have := hcross C H2 H0 z x inter_subset_left inter_subset_left
          (fun a ha => ⟨(hS2z a (mem_inter.mp ha).2).1, (hS2z a (mem_inter.mp ha).2).2.1⟩)
          (fun a ha => ⟨(hS0x a (mem_inter.mp ha).2).1, (hS0x a (mem_inter.mp ha).2).2.2⟩) h; omega
      have h21 : (cFin C ∩ H2).Nonempty → 2 ≤ (cFin C ∩ H1).card := fun h => by
        have := hcross C H2 H1 z y inter_subset_left inter_subset_left
          (fun a ha => ⟨(hS2z a (mem_inter.mp ha).2).1, (hS2z a (mem_inter.mp ha).2).2.2⟩)
          (fun a ha => ⟨(hS1y a (mem_inter.mp ha).2).1, (hS1y a (mem_inter.mp ha).2).2.2⟩) h; omega
      have hall2 : 2 ≤ (cFin C ∩ H0).card ∧ 2 ≤ (cFin C ∩ H1).card ∧ 2 ≤ (cFin C ∩ H2).card := by
        rcases hne012 with h0 | h1 | h2
        · have c1 := h01 h0; have c2 := h02 h0; exact ⟨h10 (card_pos.mp (by omega)), c1, c2⟩
        · have c0 := h10 h1; have c2 := h12 h1; exact ⟨c0, h01 (card_pos.mp (by omega)), c2⟩
        · have c0 := h20 h2; have c1 := h21 h2; exact ⟨c0, c1, h02 (card_pos.mp (by omega))⟩
      have hsub : (cFin C ∩ H0) ∪ (cFin C ∩ H1) ∪ (cFin C ∩ H2) ⊆ cFin C :=
        union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
      have d1 : Disjoint (cFin C ∩ H0) (cFin C ∩ H1) :=
        disjoint_left.mpr fun a h1 h2 => disjoint_left.mp hH01 (mem_inter.mp h1).2 (mem_inter.mp h2).2
      have d2 : Disjoint ((cFin C ∩ H0) ∪ (cFin C ∩ H1)) (cFin C ∩ H2) :=
        disjoint_union_left.mpr ⟨disjoint_left.mpr fun a h1 h2 => disjoint_left.mp hH02 (mem_inter.mp h1).2 (mem_inter.mp h2).2,
          disjoint_left.mpr fun a h1 h2 => disjoint_left.mp hH12 (mem_inter.mp h1).2 (mem_inter.mp h2).2⟩
      have hc := card_le_card hsub
      rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at hc; omega
    -- Each odd component has odd card >= 6, so card >= 7 -> 2 * 7 = 14 > 12!
    have h14' : 14 ≤ H.card := by
      calc 14 = ∑ _C ∈ oddComps, 7 := by simp [hodd2]
        _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum fun C hC => by
            have h6 := hge6 C hC; obtain ⟨k, hk⟩ := (mem_filter.mp hC).2; omega
        _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = H.card := hcard_split
    omega
  exact ⟨c, hc, hpair⟩

/-- No K_7 (7 pairwise intersecting triples) can sit outside 3 pairwise disjoint triples A, B, C. -/
private lemma no_k7_outside_ABC {K H : Space} {A B C : Block}
    (hAK : A ∈ K) (hBK : B ∈ K) (hCK : C ∈ K)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hHK : H ⊆ K) (hAnot : A ∉ H) (hBnot : B ∉ H) (hCnot : C ∉ H)
    (h3 : ∀ a ∈ K, a.card = 3) (hlin : Linear K)
    (hH7 : H.card = 7) (hcliq : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).Nonempty) : False := by
  have hW_le7 : (H.biUnion id).card ≤ 7 := by
    rcases E19H4R1Analytic.clique_five_star_or_supp_le_seven H (fun a ha => h3 a (hHK ha))
        (fun a ha b hb => hlin a (hHK ha) b (hHK hb)) hcliq (by omega) with ⟨h5, _⟩ | h7
    · omega
    · exact h7
  let W := H.biUnion id
  have hWsub : ∀ a ∈ H, a ⊆ W := fun a ha v hv => mem_biUnion.mpr ⟨a, ha, hv⟩
  have hW7 : W.card = 7 := by
    have hW_le7' : W.card ≤ 7 := hW_le7
    by_contra hne7
    have hle6 : W.card ≤ 6 := by omega
    have := six_pts_le_four_triples (fun a ha => h3 a (hHK ha))
      (fun a ha b hb => hlin a (hHK ha) b (hHK hb)) hle6 (Subset.refl W)
    omega
  have hle1 : ∀ T ∈ K, T ∉ H → (T ∩ W).card ≤ 1 := by
    intro T hTK hTnot
    by_contra! hgt1
    have hp := sum_choose_two_triples_le hlin W
    rw [hW7] at hp
    have hsub : insert T H ⊆ K := insert_subset_iff.mpr ⟨hTK, hHK⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun a => (a ∩ W).card.choose 2) hsub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hTnot] at hle
    have sH : ∑ a ∈ H, (a ∩ W).card.choose 2 = 21 := by
      calc ∑ a ∈ H, (a ∩ W).card.choose 2 = ∑ _a ∈ H, 3 := sum_congr rfl fun a ha => by
            rw [inter_eq_left.mpr (hWsub a ha), h3 a (hHK ha)]; rfl
        _ = 21 := by simp [hH7]
    have hTle3 : (T ∩ W).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3 T hTK))
    have hT1 : 1 ≤ (T ∩ W).card.choose 2 := by interval_cases (T ∩ W).card <;> decide
    have hch : Nat.choose 7 2 = 21 := by decide
    have hle2 := hle.trans hp
    rw [sH, hch] at hle2; omega
  have hABC9 : (A ∪ B ∪ C).card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAC, hBC⟩), card_union_of_disjoint hAB,
      h3 A hAK, h3 B hBK, h3 C hCK]
  have hinter3 : ((A ∪ B ∪ C) ∩ W).card ≤ 3 := by
    rw [union_inter_distrib_right, union_inter_distrib_right]
    have h1 := card_union_le ((A ∩ W) ∪ (B ∩ W)) (C ∩ W)
    have h2 := card_union_le (A ∩ W) (B ∩ W)
    have cA := hle1 A hAK hAnot; have cB := hle1 B hBK hBnot; have cC := hle1 C hCK hCnot
    omega
  have hun := card_union_add_card_inter (A ∪ B ∪ C) W
  have hle12 : ((A ∪ B ∪ C) ∪ W).card ≤ 12 := by
    have := card_le_univ ((A ∪ B ∪ C) ∪ W); rwa [Fintype.card_fin] at this
  omega

/-- No linear 3-uniform hypergraph `H` of size `≥ 10` on `Fin 12` can have two distinct blocks
that each intersect all other blocks of `H`. -/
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

/-- Wrapper around `color6_of_tripartite` from a single 3-point transversal `b`. -/
private lemma color6_of_star_cover {T : Space} {b : Block}
    (hT12 : T.card ≤ 12) (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T)
    (hb3 : b.card = 3) (hmeet : ∀ a ∈ T, (b ∩ a).Nonempty)
    (hinter1 : ∀ a ∈ T, (b ∩ a).card = 1)
    (hstar4 : ∀ v ∈ b, (T.filter fun a => v ∈ a).card ≤ 4) : ColorablePaired T 6 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hbeq⟩ := card_eq_three.mp hb3
  have hxb : x ∈ b := hbeq ▸ by simp
  have hyb : y ∈ b := hbeq ▸ by simp
  have hzb : z ∈ b := hbeq ▸ by simp
  let S0 := T.filter fun a => x ∈ a
  let S1 := T.filter fun a => y ∈ a
  let S2 := T.filter fun a => z ∈ a
  have hdisj_pt : ∀ u ∈ b, ∀ v ∈ b, u ≠ v → ∀ a ∈ T, u ∈ a → v ∉ a := fun u hu v hv huv a ha hua hva =>
    huv (card_le_one.mp (le_of_eq (hinter1 a ha)) u (mem_inter.mpr ⟨hu, hua⟩) v (mem_inter.mpr ⟨hv, hva⟩))
  have hS01 : Disjoint S0 S1 := disjoint_left.mpr fun a h0 h1 =>
    hdisj_pt x hxb y hyb hxy a (mem_filter.mp h0).1 (mem_filter.mp h0).2 (mem_filter.mp h1).2
  have hS02 : Disjoint S0 S2 := disjoint_left.mpr fun a h0 h2 =>
    hdisj_pt x hxb z hzb hxz a (mem_filter.mp h0).1 (mem_filter.mp h0).2 (mem_filter.mp h2).2
  have hS12 : Disjoint S1 S2 := disjoint_left.mpr fun a h1 h2 =>
    hdisj_pt y hyb z hzb hyz a (mem_filter.mp h1).1 (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hTun : S0 ∪ S1 ∪ S2 = T := by
    ext a; simp only [S0, S1, S2, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro ha; obtain ⟨v, hv⟩ := hmeet a ha
      have hvb : v ∈ ({x, y, z} : Block) := hbeq ▸ (mem_inter.mp hv).1
      simp only [mem_insert, mem_singleton] at hvb
      rcases hvb with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨ha, (mem_inter.mp hv).2⟩)
      · exact Or.inl (Or.inr ⟨ha, (mem_inter.mp hv).2⟩)
      · exact Or.inr ⟨ha, (mem_inter.mp hv).2⟩
  exact color6_of_tripartite hT12 h3 hlin hS01 hS02 hS12 hTun
    (hstar4 x hxb) (hstar4 y hyb) (hstar4 z hzb)
    (fun a ha => ⟨(mem_filter.mp ha).2, hdisj_pt x hxb y hyb hxy a (mem_filter.mp ha).1 (mem_filter.mp ha).2,
      hdisj_pt x hxb z hzb hxz a (mem_filter.mp ha).1 (mem_filter.mp ha).2⟩)
    (fun a ha => ⟨(mem_filter.mp ha).2, hdisj_pt y hyb x hxb hxy.symm a (mem_filter.mp ha).1 (mem_filter.mp ha).2,
      hdisj_pt y hyb z hzb hyz a (mem_filter.mp ha).1 (mem_filter.mp ha).2⟩)
    (fun a ha => ⟨(mem_filter.mp ha).2, hdisj_pt z hzb x hxb hxz.symm a (mem_filter.mp ha).1 (mem_filter.mp ha).2,
      hdisj_pt z hzb y hyb hyz.symm a (mem_filter.mp ha).1 (mem_filter.mp ha).2⟩)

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

private theorem seven_coloring_of_three_disjoint_structured {K : Space} (hK15 : K.card = 15)
    (h3 : ∀ a ∈ K, a.card = 3) (hlin : Linear K)
    {A B C : Block} (hAK : A ∈ K) (hBK : B ∈ K) (hCK : C ∈ K)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    :
    Balanced7 K ∨ HasW9Split K ∨ Colorable' (K \ {A, B, C}) 5 := by
  let C0 : Space := {A, B, C}
  have hneAB : A ≠ B := fun h => by
    rw [h, disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 B hBK] at hAB; omega
  have hneAC : A ≠ C := fun h => by
    rw [h, disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 C hCK] at hAC; omega
  have hneBC : B ≠ C := fun h => by
    rw [h, disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 C hCK] at hBC; omega
  have hC0K : C0 ⊆ K := fun x hx => by
    simp only [C0, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hC0_3 : C0.card = 3 := by
    rw [show C0 = {A, B, C} from rfl, card_insert_of_notMem (by simp [hneAB, hneAC]), card_pair hneBC]
  have hC0_disj : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b → Disjoint a b := fun a ha b hb hab => by
    simp only [C0, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hAB
    · exact hAC
    · exact hAB.symm
    · exact (hab rfl).elim
    · exact hBC
    · exact hAC.symm
    · exact hBC.symm
    · exact (hab rfl).elim
  let R := K \ C0
  have hRK : R ⊆ K := sdiff_subset
  have hR12 : R.card = 12 := by rw [card_sdiff_of_subset hC0K, hK15, hC0_3]
  by_cases hnov : ∀ H ⊆ R, H.card + (disjGraph H).oddComponents.ncard ≤ 2 * 6
  · obtain ⟨c, hc, hpair⟩ := paired_coloring_of_no_violator R 6 (by omega) hnov
    exact Or.inl (color7_of_disj_class_paired hC0K hC0_disj ⟨c, hc, hpair⟩)
  · push Not at hnov
    obtain ⟨H, hHR, hviol⟩ := hnov
    have hHK : H ⊆ K := hHR.trans hRK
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
      have hne12 : x1 ≠ x2 := fun h => hne ((mem_filter.mp hx1).2.symm.trans (h ▸ (mem_filter.mp hx2).2))
      have hreach : G.Reachable x1 x2 := SimpleGraph.Adj.reachable ⟨hne12, hdisj⟩
      exact hne ((mem_filter.mp hx1).2.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans (mem_filter.mp hx2).2))
    have hcFin_biU : (univ : Finset Comp).biUnion cFin = H := by
      ext a; simp only [mem_biUnion, mem_univ, true_and, cFin, mem_image, mem_filter]
      constructor
      · rintro ⟨_, x, _, rfl⟩; exact x.2
      · intro ha; exact ⟨G.connectedComponentMk ⟨a, ha⟩, ⟨a, ha⟩, rfl, rfl⟩
    have hcard_split : ∑ c : Comp, (cFin c).card = H.card := by
      rw [← card_biUnion (fun c1 _ c2 _ hne => hcFin_disj c1 c2 hne), hcFin_biU]
    have hH_le12 : H.card ≤ 12 := (card_le_card hHR).trans (le_of_eq hR12)
    have hodd_le_H : oddComps.card ≤ H.card := by
      calc oddComps.card = ∑ _c ∈ oddComps, 1 := by simp
        _ ≤ ∑ c ∈ oddComps, (cFin c).card := sum_le_sum fun c _ => by
            rw [hcFin_card]; exact Fintype.card_pos_iff.mpr c.nonempty_supp.coe_sort
        _ ≤ ∑ c : Comp, (cFin c).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        _ = H.card := hcard_split
    -- Parity: H.card + oddComps.card is even -> >= 14!
    have hpar_ge14 : 14 ≤ H.card + oddComps.card := by
      have heven_sum : ∀ (S : Finset Comp) (f : Comp → ℕ), (∀ c ∈ S, Even (f c)) → Even (∑ c ∈ S, f c) := by
        intro S f hf
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [sum_insert has]
          exact Even.add (hf a (mem_insert_self _ _)) (ih fun c hc => hf c (mem_insert_of_mem hc))
      have heven_diff : Even (H.card + oddComps.card) := by
        have hodd_sum : ∑ _c ∈ oddComps, 1 = oddComps.card := by simp
        rw [← hcard_split, ← hodd_sum]
        have hsplit : ∑ c : Comp, (cFin c).card =
            (∑ c ∈ oddComps, (cFin c).card) + ∑ c ∈ univ \ oddComps, (cFin c).card := by
          rw [← sum_union disjoint_sdiff]; congr 1; ext c; simp
        rw [hsplit, add_assoc, add_comm (∑ c ∈ univ \ oddComps, (cFin c).card), ← add_assoc, ← sum_add_distrib]
        refine Even.add ?_ ?_
        · exact heven_sum oddComps (fun c => (cFin c).card + 1) fun c hc => by
            obtain ⟨k, hk⟩ := (mem_filter.mp hc).2
            rw [hcFin_card, hk]; exact ⟨k + 1, by omega⟩
        · exact heven_sum (univ \ oddComps) (fun c => (cFin c).card) fun c hc => by
            have hnot : ¬ Odd (Fintype.card c.supp) := fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
            rw [hcFin_card]; exact Nat.not_odd_iff_even.mp hnot
      obtain ⟨m, hm⟩ := heven_diff
      rw [hodd_card] at hviol; omega
    have hH_ge7 : 7 ≤ H.card := by omega
    -- Subcase 1: H.card = 7 -> K_7 outside A, B, C -> impossible!
    by_cases hH7 : H.card = 7
    · have hodd7 : oddComps.card = 7 := by omega
      have hall1 : ∀ c ∈ oddComps, (cFin c).card = 1 := by
        intro c hc
        have hpos : ∀ d ∈ oddComps, 1 ≤ (cFin d).card := fun d _ => by
          rw [hcFin_card]; exact Fintype.card_pos_iff.mpr d.nonempty_supp.coe_sort
        have hle7 : ∑ d ∈ oddComps, (cFin d).card ≤ 7 := by
          calc _ ≤ ∑ d : Comp, (cFin d).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
            _ = 7 := by rw [hcard_split, hH7]
        have hrest : oddComps.card - 1 ≤ ∑ d ∈ oddComps.erase c, (cFin d).card := by
          calc oddComps.card - 1 = (oddComps.erase c).card := (card_erase_of_mem hc).symm
            _ = ∑ _d ∈ oddComps.erase c, 1 := by simp
            _ ≤ _ := sum_le_sum fun d hd => hpos d (mem_of_mem_erase hd)
        rw [← add_sum_erase _ _ hc] at hle7
        have := hpos c hc; omega
      have hcliq : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).Nonempty := by
        intro a ha b hb hab
        let ca := G.connectedComponentMk ⟨a, ha⟩
        let cb := G.connectedComponentMk ⟨b, hb⟩
        have ha_in : a ∈ cFin ca := mem_image.mpr ⟨⟨a, ha⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hb_in : b ∈ cFin cb := mem_image.mpr ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hne_c : ca ≠ cb := fun h => by
          have hodd_ca : ca ∈ oddComps := by
            have htot : oddComps = univ := eq_of_subset_of_card_le (subset_univ _) (by
              have hle : Fintype.card Comp ≤ 7 := by
                have h1 : Fintype.card Comp = ∑ _c : Comp, 1 := by simp
                have h2 : ∑ _c : Comp, 1 ≤ ∑ c : Comp, (cFin c).card := sum_le_sum fun c _ => by
                  rw [hcFin_card]; exact Fintype.card_pos_iff.mpr c.nonempty_supp.coe_sort
                omega
              rw [card_univ, hodd7]; exact hle)
            rw [htot]; exact mem_univ _
          exact hab (card_le_one.mp (le_of_eq (hall1 ca hodd_ca)) a ha_in b (h ▸ hb_in))
        exact hcFin_meet ca cb hne_c a ha_in b hb_in
      exact (no_k7_outside_ABC hAK hBK hCK hAB hAC hBC hHK
        (fun h => (mem_sdiff.mp (hHR h)).2 (by simp [C0]))
        (fun h => (mem_sdiff.mp (hHR h)).2 (by simp [C0]))
        (fun h => (mem_sdiff.mp (hHR h)).2 (by simp [C0])) h3 hlin hH7 hcliq).elim
    -- Subcase 2: H.card ∈ {8, 9} -> oddComps.card ≥ 5 -> ∀ v, deg H v ≤ 3 -> no singletons -> 3*5 ≤ 9 contradiction!
    by_cases hHle9 : H.card ≤ 9
    · have hodd5 : 5 ≤ oddComps.card := by omega
      have hcomp5 : 5 ≤ Fintype.card Comp := by
        have := card_le_card (subset_univ oddComps); rw [card_univ] at this; omega
      have hdeg3 : ∀ v : Point, deg H v ≤ 3 := by
        intro v
        by_contra! hgt3
        let star := H.filter fun b => v ∈ b
        have hstar (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) (S : Space) (hS : S ⊆ star)
            (hm : ∀ a ∈ S, (a ∩ B).Nonempty) : S.card ≤ 3 := by
          choose p hp using hm
          let f : S → ↑B := fun a => ⟨p a.1 a.2, (mem_inter.mp (hp a.1 a.2)).2⟩
          have hf : Function.Injective f := fun a b hab => by
            apply Subtype.ext
            have heq : p a.1 a.2 = p b.1 b.2 := congrArg Subtype.val hab
            exact pair_eq_block hlinH (fun h : p a.1 a.2 = v => hvB (h ▸ (mem_inter.mp (hp a.1 a.2)).2))
              (mem_filter.mp (hS a.2)).1 (mem_filter.mp (hS b.2)).1
              (mem_inter.mp (hp a.1 a.2)).1 (mem_filter.mp (hS a.2)).2
              (heq ▸ (mem_inter.mp (hp b.1 b.2)).1) (mem_filter.mp (hS b.2)).2
          simpa only [Fintype.card_coe, h3H B hBH] using Fintype.card_le_of_injective f hf
        have hhit (c : Comp) : ∃ a ∈ cFin c, v ∈ a := by
          by_contra hC
          obtain ⟨B, hB⟩ := c.nonempty_supp
          have hBC : B.1 ∈ cFin c := mem_image.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩, rfl⟩
          have hvB : v ∉ B.1 := fun h => hC ⟨_, hBC, h⟩
          have hm (a : Block) (ha : a ∈ star) : (a ∩ B.1).Nonempty := by
            let A' : ↑H := ⟨a, (mem_filter.mp ha).1⟩
            have hAC : a ∈ cFin (G.connectedComponentMk A') := mem_image.mpr ⟨A', mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            exact hcFin_meet _ c (fun heq => hC ⟨a, heq ▸ hAC, (mem_filter.mp ha).2⟩) a hAC B.1 hBC
          have h3' := hstar B.1 B.2 hvB star (Subset.refl _) hm
          change 3 < star.card at hgt3; omega
        have hstar_le5 : star.card ≤ 5 := by
          have h := E19H4R1Analytic.deg_le_of_subset h3H hlinH (fun _ _ _ _ => mem_univ _) v (mem_univ v)
          rw [card_univ, Fintype.card_fin] at h; change 2 * star.card ≤ 11 at h; omega
        obtain ⟨B0, hB0⟩ := card_pos.mp (by
          have hH8 : 8 ≤ H.card := by omega
          have := card_sdiff_of_subset (show star ⊆ H from filter_subset _ _)
          omega : 0 < (H \ star).card)
        have hB0H := (mem_sdiff.mp hB0).1
        have hvB0 : v ∉ B0 := fun h => (mem_sdiff.mp hB0).2 (mem_filter.mpr ⟨hB0H, h⟩)
        let c0 := G.connectedComponentMk ⟨B0, hB0H⟩
        let S := star \ cFin c0
        have hS_ge4 : 4 ≤ S.card := by
          let other := (univ : Finset Comp).erase c0
          have ch (c : other) : ∃ a ∈ S, a ∈ cFin c.1 := by
            obtain ⟨a, haC, hva⟩ := hhit c.1
            exact ⟨a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hcFin_sub _ haC, hva⟩,
              fun ha0 => disjoint_left.mp (hcFin_disj _ _ (mem_erase.mp c.2).1) haC ha0⟩, haC⟩
          let f : other → S := fun c => ⟨(ch c).choose, (ch c).choose_spec.1⟩
          have hf : Function.Injective f := fun c1 c2 heq => by
            apply Subtype.ext; by_contra hn
            have he : (ch c1).choose = (ch c2).choose := congrArg Subtype.val heq
            exact disjoint_left.mp (hcFin_disj _ _ hn) (ch c1).choose_spec.2 (he ▸ (ch c2).choose_spec.2)
          have hle := Fintype.card_le_of_injective f hf
          simp only [Fintype.card_coe, other, card_erase_of_mem (mem_univ c0), card_univ] at hle
          change Fintype.card Comp - 1 ≤ S.card at hle; omega
        have hS_le3 := hstar B0 hB0H hvB0 S sdiff_subset fun a ha => by
          obtain ⟨haS, ha0⟩ := mem_sdiff.mp ha
          let A' : ↑H := ⟨a, (mem_filter.mp haS).1⟩
          have hAC : a ∈ cFin (G.connectedComponentMk A') := mem_image.mpr ⟨A', mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          have hB0C : B0 ∈ cFin c0 := mem_image.mpr ⟨⟨B0, hB0H⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          exact hcFin_meet _ _ (fun h : G.connectedComponentMk A' = c0 => ha0 (h ▸ hAC)) a hAC B0 hB0C
        omega
      -- Every odd comp has size ≥ 3 (no singleton, since |H| ≥ 8 > 1 + 3*2 = 7)
      have hge3 : ∀ c ∈ oddComps, 3 ≤ (cFin c).card := fun c hc => by
        obtain ⟨k, hk⟩ := (mem_filter.mp hc).2
        rw [hcFin_card, hk]
        by_contra! hlt3
        have hc1 : (cFin c).card = 1 := by rw [hcFin_card, hk]; omega
        obtain ⟨b, hb⟩ := card_eq_one.mp hc1
        have hbC : b ∈ cFin c := hb ▸ mem_singleton_self _
        have hbH : b ∈ H := hcFin_sub c hbC
        have hcov_b : H.erase b ⊆ b.biUnion (fun v => (H.erase b).filter fun t => v ∈ t) := fun t ht => by
          have htH := mem_of_mem_erase ht; have htb := (mem_erase.mp ht).1
          let ct := G.connectedComponentMk ⟨t, htH⟩
          have htC : t ∈ cFin ct := mem_image.mpr ⟨⟨t, htH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          have hne_c : c ≠ ct := fun h => htb (mem_singleton.mp (hb ▸ h ▸ htC))
          obtain ⟨v, hv⟩ := hcFin_meet c ct hne_c b hbC t htC
          exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨ht, (mem_inter.mp hv).2⟩⟩
        have hle6 : (H.erase b).card ≤ 6 := by
          calc (H.erase b).card ≤ ∑ v ∈ b, ((H.erase b).filter fun t => v ∈ t).card := (card_le_card hcov_b).trans card_biUnion_le
            _ ≤ ∑ _v ∈ b, 2 := sum_le_sum fun v hv => by
                have h3v := hdeg3 v
                have hsub : insert b ((H.erase b).filter fun t => v ∈ t) ⊆ H.filter fun t => v ∈ t := fun t ht => by
                  rcases mem_insert.mp ht with rfl | ht'
                  · exact mem_filter.mpr ⟨hbH, hv⟩
                  · exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp ht').1, (mem_filter.mp ht').2⟩
                have hbnot : b ∉ (H.erase b).filter fun t => v ∈ t := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
                have hc' := card_le_card hsub; rw [card_insert_of_notMem hbnot] at hc'
                change _ ≤ deg H v at hc'; omega
            _ = 6 := by simp [h3H b hbH]
        rw [card_erase_of_mem hbH] at hle6; omega
      have h15 : 3 * oddComps.card ≤ H.card := by
        calc 3 * oddComps.card = ∑ _c ∈ oddComps, 3 := by simp [mul_comm]
          _ ≤ ∑ c ∈ oddComps, (cFin c).card := sum_le_sum hge3
          _ ≤ ∑ c : Comp, (cFin c).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          _ = H.card := hcard_split
      omega
    -- Now 10 ≤ H.card ≤ 12! At most 1 singleton component!
    have hHge10 : 10 ≤ H.card := by omega
    let singles : Finset Comp := oddComps.filter fun c => (cFin c).card = 1
    have hsing_le1 : singles.card ≤ 1 := card_le_one.mpr fun c1 h1 c2 h2 => by
      by_contra h12
      obtain ⟨b1, hb1⟩ := card_eq_one.mp (mem_filter.mp h1).2
      obtain ⟨b2, hb2⟩ := card_eq_one.mp (mem_filter.mp h2).2
      have hb1C : b1 ∈ cFin c1 := hb1 ▸ mem_singleton_self _
      have hb2C : b2 ∈ cFin c2 := hb2 ▸ mem_singleton_self _
      have hb12 : b1 ≠ b2 := fun h => disjoint_left.mp (hcFin_disj c1 c2 h12) hb1C (h ▸ hb2C)
      have hm_sing : ∀ (c : Comp) (b : Block), cFin c = {b} → ∀ t ∈ H, t ≠ b → (b ∩ t).Nonempty := fun c b hb t ht htb => by
        let ct := G.connectedComponentMk ⟨t, ht⟩
        have htC : t ∈ cFin ct := mem_image.mpr ⟨⟨t, ht⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hne_c : c ≠ ct := fun h => htb (mem_singleton.mp (hb ▸ h ▸ htC))
        exact hcFin_meet c ct hne_c b (hb ▸ mem_singleton_self _) t htC
      exact no_two_singletons_ge10 hHge10 h3H hlinH (hcFin_sub c1 hb1C) (hcFin_sub c2 hb2C) hb12
        (fun a ha => hm_sing c1 b1 hb1 a (mem_of_mem_erase ha) (mem_erase.mp ha).1)
        (fun a ha => hm_sing c2 b2 hb2 a (mem_of_mem_erase ha) (mem_erase.mp ha).1)
    have hodd_ge3 : ∀ c ∈ oddComps \ singles, 3 ≤ (cFin c).card := fun c hc => by
      obtain ⟨hcO, hnot⟩ := mem_sdiff.mp hc
      obtain ⟨k, hk⟩ := (mem_filter.mp hcO).2
      have hne1 : (cFin c).card ≠ 1 := fun h1 => hnot (mem_filter.mpr ⟨hcO, h1⟩)
      rw [hcFin_card, hk] at hne1 ⊢; omega
    -- Subcase 3: H.card = 10 -> oddComps.card = 4, partition [1, 3, 3, 3] -> color4_m10_1333!
    by_cases hH10 : H.card = 10
    · have hodd_ge4 : 4 ≤ oddComps.card := by omega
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
      obtain ⟨_, hpw1, hpw2, hpw3⟩ := color4_m10_1333 h3H hlinH (mem_filter.mp hc0_mem).2 (hall_ns3 c1 hc1_mem)
        (hall_ns3 c2 hc2_mem) (hall_ns3 c3 hc3_mem)
        (two_disjoint_of_comp_gt_one c1 (by rw [hall_ns3 c1 hc1_mem]; decide))
        (two_disjoint_of_comp_gt_one c2 (by rw [hall_ns3 c2 hc2_mem]; decide))
        (two_disjoint_of_comp_gt_one c3 (by rw [hall_ns3 c3 hc3_mem]; decide))
        (hcFin_disj c0 c1 h01) (hcFin_disj c0 c2 h02) (hcFin_disj c0 c3 h03)
        (hcFin_disj c1 c2 h12) (hcFin_disj c1 c3 h13) (hcFin_disj c2 c3 h23) hcov10
        (hcFin_meet c0 c1 h01) (hcFin_meet c0 c2 h02) (hcFin_meet c0 c3 h03)
        (hcFin_meet c1 c2 h12) (hcFin_meet c1 c3 h13) (hcFin_meet c2 c3 h23)
      exact Or.inr (Or.inl ⟨hK15, C0, cFin c0, cFin c1, cFin c2, cFin c3, hC0K, hC0_3, hC0_disj,
        (hcFin_sub c0).trans hHR, (hcFin_sub c1).trans hHR, (hcFin_sub c2).trans hHR, (hcFin_sub c3).trans hHR,
        (mem_filter.mp hc0_mem).2, hall_ns3 c1 hc1_mem, hall_ns3 c2 hc2_mem, hall_ns3 c3 hc3_mem,
        hcFin_disj c0 c1 h01, hcFin_disj c0 c2 h02, hcFin_disj c0 c3 h03,
        hcFin_disj c1 c2 h12, hcFin_disj c1 c3 h13, hcFin_disj c2 c3 h23,
        hpw1, hpw2, hpw3,
        hcFin_meet c0 c1 h01, hcFin_meet c0 c2 h02, hcFin_meet c0 c3 h03,
        hcFin_meet c1 c2 h12, hcFin_meet c1 c3 h13, hcFin_meet c2 c3 h23⟩)
    -- Subcase 4: H.card = 11 -> oddComps.card = 3 (cannot be 4 by parity, cannot be ≥ 5 since 1+3*4=13>11)
    by_cases hH11 : H.card = 11
    · have hodd_ge3' : 3 ≤ oddComps.card := by omega
      let ns := oddComps \ singles
      have hns_card : ns.card + singles.card = oddComps.card := card_sdiff_add_card_eq_card (filter_subset _ _)
      by_cases hsing1 : singles.card = 1
      · -- 1 singleton {b} + at least 2 non-singleton odd comps -> no_m11_singleton!
        obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hsing1
        have hc0_mem : c0 ∈ singles := hc0_eq ▸ mem_singleton_self _
        obtain ⟨b, hb⟩ := card_eq_one.mp (mem_filter.mp hc0_mem).2
        have hbC0 : b ∈ cFin c0 := hb ▸ mem_singleton_self _
        have hbH : b ∈ H := hcFin_sub c0 hbC0
        have hns_ge2 : 2 ≤ ns.card := by omega
        obtain ⟨c1, hc1_mem, c2, hc2_mem, h12⟩ := one_lt_card.mp (by omega : 1 < ns.card)
        have h01 : c0 ≠ c1 := fun h => (mem_sdiff.mp hc1_mem).2 (h ▸ hc0_mem)
        have h02 : c0 ≠ c2 := fun h => (mem_sdiff.mp hc2_mem).2 (h ▸ hc0_mem)
        let C1 := cFin c1
        let C2 := (H.erase b) \ C1
        have hC1_sub : C1 ⊆ H.erase b := fun a ha =>
          mem_erase.mpr ⟨fun h => disjoint_left.mp (hcFin_disj c0 c1 h01) hbC0 (h ▸ ha), hcFin_sub c1 ha⟩
        have hC2_sub : C2 ⊆ H.erase b := sdiff_subset
        have hc2_sub_C2 : cFin c2 ⊆ C2 := fun a ha =>
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => disjoint_left.mp (hcFin_disj c0 c2 h02) hbC0 (h ▸ ha), hcFin_sub c2 ha⟩,
            fun ha1 => disjoint_left.mp (hcFin_disj c1 c2 h12) ha1 ha⟩
        have h2_disj : ∃ a ∈ C2, ∃ c ∈ C2, Disjoint a c := by
          have hc2_gt1 : 1 < (cFin c2).card := by have := hodd_ge3 c2 hc2_mem; omega
          obtain ⟨a, ha, c, hc, hac⟩ := two_disjoint_of_comp_gt_one c2 hc2_gt1
          exact ⟨a, hc2_sub_C2 ha, c, hc2_sub_C2 hc, hac⟩
        have hc1_gt1 : 1 < (cFin c1).card := by have := hodd_ge3 c1 hc1_mem; omega
        exact (no_m11_singleton hH11 h3H hlinH hbH hC1_sub hC2_sub disjoint_sdiff (union_sdiff_of_subset hC1_sub)
          (fun a ha => by
            let ca := G.connectedComponentMk ⟨a, mem_of_mem_erase ha⟩
            have haC : a ∈ cFin ca := mem_image.mpr ⟨⟨a, mem_of_mem_erase ha⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have hne : c0 ≠ ca := fun h => (mem_erase.mp ha).1 (mem_singleton.mp (hb ▸ h ▸ haC))
            exact hcFin_meet c0 ca hne b hbC0 a haC)
          (fun a ha c hc => by
            have hcH := mem_of_mem_erase (mem_sdiff.mp hc).1
            let cc := G.connectedComponentMk ⟨c, hcH⟩
            have hcC : c ∈ cFin cc := mem_image.mpr ⟨⟨c, hcH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have hne : c1 ≠ cc := fun h => (mem_sdiff.mp hc).2 (show c ∈ cFin c1 from h ▸ hcC)
            exact hcFin_meet c1 cc hne a ha c hcC)
          (two_disjoint_of_comp_gt_one c1 hc1_gt1) h2_disj).elim
      · -- 0 singletons -> 3 odd comps all ≥ 3 summing ≤ 11 -> at least TWO have size 3! -> color4_of_two_three_comps!
        have hsing0 : singles.card = 0 := by omega
        have hns_ge3 : 3 ≤ ns.card := by omega
        have hsum_le11 : ∑ c ∈ ns, (cFin c).card ≤ 11 := by
          calc _ ≤ ∑ c : Comp, (cFin c).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
            _ = 11 := by rw [hcard_split, hH11]
        let threes := ns.filter fun c => (cFin c).card = 3
        have hthrees_ge2 : 2 ≤ threes.card := by
          by_contra! hlt2
          have hge5 : ∀ c ∈ ns \ threes, 5 ≤ (cFin c).card := fun c hc => by
            obtain ⟨hcns, hnot3⟩ := mem_sdiff.mp hc
            obtain ⟨k, hk⟩ := (mem_filter.mp (mem_sdiff.mp hcns).1).2
            have hge3 := hodd_ge3 c hcns
            have hne3 : (cFin c).card ≠ 3 := fun h => hnot3 (mem_filter.mpr ⟨hcns, h⟩)
            rw [hcFin_card, hk] at hge3 hne3 ⊢; omega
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
        have hcol5 : Colorable' R 5 := color_of_extend hHR hcol4 (by rw [card_sdiff_of_subset hHR, hR12, hH11])
        exact Or.inr (Or.inr hcol5)
    -- Subcase 5: H.card = 12 (so H = R!) and oddComps.card ≥ 2!
    have hH12 : H.card = 12 := by omega
    have hHeqR : H = R := eq_of_subset_of_card_le hHR (by rw [hH12, hR12])
    have hodd_ge2 : 2 ≤ oddComps.card := by omega
    by_cases hsing1 : singles.card = 1
    · -- [1, 11] in R: singleton {b} hits ALL 11 other triples of R!
      -- At least 2 vertices of b have deg_R = 5 (outside A ∪ B ∪ C), so b hits AT MOST 1 of A, B, C!
      obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hsing1
      have hc0_mem : c0 ∈ singles := hc0_eq ▸ mem_singleton_self _
      obtain ⟨b, hb⟩ := card_eq_one.mp (mem_filter.mp hc0_mem).2
      have hbC0 : b ∈ cFin c0 := hb ▸ mem_singleton_self _
      have hbR : b ∈ R := hHeqR ▸ hcFin_sub c0 hbC0
      have hbK : b ∈ K := hRK hbR
      have hb_notC0 : b ∉ C0 := (mem_sdiff.mp hbR).2
      have hmeet_R : ∀ t ∈ R.erase b, (b ∩ t).Nonempty := fun t ht => by
        have htH : t ∈ H := hHeqR.symm ▸ mem_of_mem_erase ht
        let ct := G.connectedComponentMk ⟨t, htH⟩
        have htC : t ∈ cFin ct := mem_image.mpr ⟨⟨t, htH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hne : c0 ≠ ct := fun h => (mem_erase.mp ht).1 (mem_singleton.mp (hb ▸ h ▸ htC))
        exact hcFin_meet c0 ct hne b hbC0 t htC
      have hdegK_le5 : ∀ v : Point, deg K v ≤ 5 := fun v => by
        have h := E19H4R1Analytic.deg_le_of_subset h3 hlin (fun _ _ _ _ => mem_univ _) v (mem_univ v)
        rw [card_univ, Fintype.card_fin] at h; change 2 * deg K v ≤ 11 at h; omega
      have hdegR_le4_ABC : ∀ v ∈ A ∪ B ∪ C, deg R v ≤ 4 := fun v hv => by
        have hex : ∃ T ∈ C0, v ∈ T := by
          rcases mem_union.mp hv with hAB' | hvC
          · rcases mem_union.mp hAB' with hvA | hvB
            · exact ⟨A, by simp [C0], hvA⟩
            · exact ⟨B, by simp [C0], hvB⟩
          · exact ⟨C, by simp [C0], hvC⟩
        obtain ⟨T, hTC0, hvT⟩ := hex
        have hsub : insert T (R.filter fun t => v ∈ t) ⊆ K.filter fun t => v ∈ t := fun t ht => by
          rcases mem_insert.mp ht with rfl | ht'
          · exact mem_filter.mpr ⟨hC0K hTC0, hvT⟩
          · exact mem_filter.mpr ⟨hRK (mem_filter.mp ht').1, (mem_filter.mp ht').2⟩
        have hTnot : T ∉ R.filter fun t => v ∈ t := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hTC0
        have hc := card_le_card hsub; rw [card_insert_of_notMem hTnot] at hc
        have h5 := hdegK_le5 v; change deg R v + 1 ≤ deg K v at hc; omega
      -- Sum of deg_R over b is 3 + 11 = 14!
      have hsum14 : ∑ v ∈ b, deg R v = 14 := by
        have hpw : (b : Set Point).PairwiseDisjoint (fun v => (R.erase b).filter fun t => v ∈ t) := fun v1 hv1 v2 hv2 h12 => by
          change Disjoint _ _; rw [disjoint_left]; intro t h1 h2
          exact (mem_erase.mp (mem_filter.mp h1).1).1
            (pair_eq_block hlin h12 (hRK (mem_of_mem_erase (mem_filter.mp h1).1)) hbK
              (mem_filter.mp h1).2 (mem_filter.mp h2).2 hv1 hv2)
        have hun : b.biUnion (fun v => (R.erase b).filter fun t => v ∈ t) = R.erase b := by
          ext t; simp only [mem_biUnion, mem_filter]
          constructor
          · rintro ⟨_, _, ht, _⟩; exact ht
          · intro ht; obtain ⟨v, hv⟩ := hmeet_R t ht; exact ⟨v, (mem_inter.mp hv).1, ht, (mem_inter.mp hv).2⟩
        have h11 : ∑ v ∈ b, ((R.erase b).filter fun t => v ∈ t).card = 11 := by
          rw [← card_biUnion hpw, hun, card_erase_of_mem hbR, hR12]
        have hadd1 : ∀ v ∈ b, deg R v = ((R.erase b).filter fun t => v ∈ t).card + 1 := fun v hv => by
          have heq : R.filter (fun t => v ∈ t) = insert b ((R.erase b).filter fun t => v ∈ t) := by
            ext t; simp only [mem_filter, mem_insert, mem_erase]
            constructor
            · rintro ⟨htR, hvt⟩; by_cases htb : t = b; exact Or.inl htb; exact Or.inr ⟨⟨htb, htR⟩, hvt⟩
            · rintro (rfl | ⟨⟨_, htR⟩, hvt⟩); exact ⟨hbR, hv⟩; exact ⟨htR, hvt⟩
          have hnb : b ∉ (R.erase b).filter fun t => v ∈ t := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
          change (R.filter fun t => v ∈ t).card = _; rw [heq, card_insert_of_notMem hnb]
        calc ∑ v ∈ b, deg R v = ∑ v ∈ b, (((R.erase b).filter fun t => v ∈ t).card + 1) := sum_congr rfl hadd1
          _ = (∑ v ∈ b, ((R.erase b).filter fun t => v ∈ t).card) + b.card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          _ = 14 := by rw [h11, h3 b hbK]
      have hb_inter_ABC : (b ∩ (A ∪ B ∪ C)).card ≤ 1 := by
        by_contra! hge2
        have hle13 : ∑ v ∈ b, deg R v ≤ 13 := by
          have hsplit : ∑ v ∈ b, deg R v = (∑ v ∈ b ∩ (A ∪ B ∪ C), deg R v) + ∑ v ∈ b \ (A ∪ B ∪ C), deg R v := by
            rw [← sum_union (disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2),
              show b ∩ (A ∪ B ∪ C) ∪ b \ (A ∪ B ∪ C) = b by ext v; simp; tauto]
          have h1 : ∑ v ∈ b ∩ (A ∪ B ∪ C), deg R v ≤ 4 * (b ∩ (A ∪ B ∪ C)).card := by
            calc _ ≤ ∑ _v ∈ b ∩ (A ∪ B ∪ C), 4 := sum_le_sum fun v hv => hdegR_le4_ABC v (mem_inter.mp hv).2
              _ = _ := by simp [mul_comm]
          have h2 : ∑ v ∈ b \ (A ∪ B ∪ C), deg R v ≤ 5 * (b \ (A ∪ B ∪ C)).card := by
            calc _ ≤ ∑ _v ∈ b \ (A ∪ B ∪ C), 5 := sum_le_sum fun v _ => (card_le_card (filter_subset_filter _ hRK)).trans (hdegK_le5 v)
              _ = _ := by simp [mul_comm]
          have hc := card_sdiff_add_card_inter b (A ∪ B ∪ C); rw [h3 b hbK] at hc
          omega
        omega
      -- Helper: if b misses two of {A, B, C} (say X, Y) and maybe hits the third (Z),
      -- then if b is disjoint from Z, C0' = {A, B, C, b}; else C0' = {X, Y, b}!
      -- Either way K \ C0' is covered by stars of b with each star ≤ 4!
      by_cases hhit_ABC : (b ∩ (A ∪ B ∪ C)).Nonempty
      · obtain ⟨v0, hv0⟩ := hhit_ABC
        have hv0b := (mem_inter.mp hv0).1; have hv0U := (mem_inter.mp hv0).2
        -- Let Z be the one of A, B, C containing v0, and C0' = insert b (C0.erase Z)
        have hexZ : ∃ Z ∈ C0, v0 ∈ Z := by
          rcases mem_union.mp hv0U with hAB' | hvC
          · rcases mem_union.mp hAB' with hvA | hvB
            · exact ⟨A, by simp [C0], hvA⟩
            · exact ⟨B, by simp [C0], hvB⟩
          · exact ⟨C, by simp [C0], hvC⟩
        obtain ⟨Z, hZC0, hv0Z⟩ := hexZ
        let C0' := insert b (C0.erase Z)
        have hC0'_sub : C0' ⊆ K := insert_subset_iff.mpr ⟨hbK, (erase_subset _ _).trans hC0K⟩
        have hC0'_disj : ∀ x ∈ C0', ∀ y ∈ C0', x ≠ y → Disjoint x y := by
          intro x hx y hy hxy
          have hT_sub : ∀ T ∈ C0, T ⊆ A ∪ B ∪ C := fun T hT => by
            simp only [C0, mem_insert, mem_singleton] at hT
            rcases hT with rfl | rfl | rfl
            · exact subset_union_left.trans subset_union_left
            · exact subset_union_right.trans subset_union_left
            · exact subset_union_right
          have hb_disj_other : ∀ T ∈ C0.erase Z, Disjoint b T := fun T hT =>
            disjoint_left.mpr fun w hwb hwT => by
              have hwv0 : w = v0 := card_le_one.mp hb_inter_ABC w (mem_inter.mpr ⟨hwb, hT_sub T (mem_of_mem_erase hT) hwT⟩) v0 hv0
              exact disjoint_left.mp (hC0_disj Z hZC0 T (mem_of_mem_erase hT) (mem_erase.mp hT).1.symm) hv0Z (hwv0 ▸ hwT)
          rcases mem_insert.mp hx with rfl | hx'
          · rcases mem_insert.mp hy with rfl | hy'
            · exact (hxy rfl).elim
            · exact hb_disj_other y hy'
          · rcases mem_insert.mp hy with rfl | hy'
            · exact (hb_disj_other x hx').symm
            · exact hC0_disj x (mem_of_mem_erase hx') y (mem_of_mem_erase hy') hxy
        have hK_sdiff : K \ C0' = insert Z (R.erase b) := by
          ext t; simp only [C0', R, mem_sdiff, mem_insert, mem_erase]
          constructor
          · rintro ⟨htK, hnot⟩
            by_cases htZ : t = Z
            · exact Or.inl htZ
            · right; refine ⟨fun h => hnot (Or.inl h), htK, fun htC0 => hnot (Or.inr ⟨htZ, htC0⟩)⟩
          · rintro (rfl | ⟨htb, htK, htC0⟩)
            · exact ⟨hC0K hZC0, fun h => by rcases h with rfl | ⟨h, _⟩; exact hb_notC0 hZC0; exact h rfl⟩
            · exact ⟨htK, fun h => by rcases h with rfl | ⟨_, hC0⟩; exact htb rfl; exact htC0 hC0⟩
        have hC0'_card : C0'.card = 3 := by
          have hbn : b ∉ C0.erase Z := fun h => hb_notC0 (mem_of_mem_erase h)
          rw [card_insert_of_notMem hbn, card_erase_of_mem hZC0, hC0_3]
        have hcol6 : ColorablePaired (K \ C0') 6 := by
          refine color6_of_star_cover (by rw [card_sdiff_of_subset hC0'_sub, hK15, hC0'_card])
            (fun a ha => h3 a (sdiff_subset ha)) (fun a ha b' hb' => hlin a (sdiff_subset ha) b' (sdiff_subset hb'))
            (h3 b hbK) ?_ ?_ ?_
          · intro a ha; rw [hK_sdiff] at ha
            rcases mem_insert.mp ha with rfl | ha'
            · exact ⟨v0, mem_inter.mpr ⟨hv0b, hv0Z⟩⟩
            · exact hmeet_R a ha'
          · intro a ha
            have haK : a ∈ K := sdiff_subset ha
            have hab_ne : b ≠ a := fun h => (mem_sdiff.mp ha).2 (h ▸ mem_insert_self _ _)
            have hpos : 1 ≤ (b ∩ a).card := card_pos.mpr (by
              rw [hK_sdiff] at ha; rcases mem_insert.mp ha with rfl | ha'
              · exact ⟨v0, mem_inter.mpr ⟨hv0b, hv0Z⟩⟩
              · exact hmeet_R a ha')
            have hle1 := hlin b hbK a haK hab_ne
            omega
          · intro v hv
            have hsub : insert b ((K \ C0').filter fun t => v ∈ t) ⊆ K.filter fun t => v ∈ t := fun t ht => by
              rcases mem_insert.mp ht with rfl | ht'
              · exact mem_filter.mpr ⟨hbK, hv⟩
              · exact mem_filter.mpr ⟨sdiff_subset (mem_filter.mp ht').1, (mem_filter.mp ht').2⟩
            have hnb : b ∉ (K \ C0').filter fun t => v ∈ t := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_self _ _)
            have hc := card_le_card hsub; rw [card_insert_of_notMem hnb] at hc
            have h5 := hdegK_le5 v; change _ ≤ deg K v at hc; omega
        exact Or.inl (color7_of_disj_class_paired hC0'_sub hC0'_disj hcol6)
      · -- b is disjoint from A ∪ B ∪ C -> C0' = {A, B, C, b}, K \ C0' = R.erase b!
        have hb_disj_U : Disjoint b (A ∪ B ∪ C) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hhit_ABC)
        let C0' := insert b C0
        have hC0'_sub : C0' ⊆ K := insert_subset_iff.mpr ⟨hbK, hC0K⟩
        have hC0'_disj : ∀ x ∈ C0', ∀ y ∈ C0', x ≠ y → Disjoint x y := fun x hx y hy hxy => by
          have hb_d : ∀ T ∈ C0, Disjoint b T := fun T hT => by
            simp only [C0, mem_insert, mem_singleton] at hT
            rcases hT with rfl | rfl | rfl
            · exact (disjoint_union_right.mp (disjoint_union_right.mp hb_disj_U).1).1
            · exact (disjoint_union_right.mp (disjoint_union_right.mp hb_disj_U).1).2
            · exact (disjoint_union_right.mp hb_disj_U).2
          rcases mem_insert.mp hx with rfl | hx'
          · rcases mem_insert.mp hy with rfl | hy'; exact (hxy rfl).elim; exact hb_d y hy'
          · rcases mem_insert.mp hy with rfl | hy'; exact (hb_d x hx').symm; exact hC0_disj x hx' y hy' hxy
        have hK_sdiff : K \ C0' = R.erase b := by
          ext t; simp only [C0', R, mem_sdiff, mem_insert, mem_erase]; tauto
        have hcol6 : ColorablePaired (K \ C0') 6 := by
          refine color6_of_star_cover (by rw [hK_sdiff, card_erase_of_mem hbR, hR12]; decide)
            (fun a ha => h3 a (sdiff_subset ha)) (fun a ha b' hb' => hlin a (sdiff_subset ha) b' (sdiff_subset hb'))
            (h3 b hbK) (fun a ha => hmeet_R a (hK_sdiff ▸ ha))
            (fun a ha => by
              have hpos : 1 ≤ (b ∩ a).card := card_pos.mpr (hmeet_R a (hK_sdiff ▸ ha))
              have hle1 := hlin b hbK a (sdiff_subset ha) (fun h => (mem_sdiff.mp ha).2 (h ▸ mem_insert_self _ _))
              omega) fun v hv => ?_
          have hsub : insert b ((K \ C0').filter fun t => v ∈ t) ⊆ K.filter fun t => v ∈ t := fun t ht => by
            rcases mem_insert.mp ht with rfl | ht'
            · exact mem_filter.mpr ⟨hbK, hv⟩
            · exact mem_filter.mpr ⟨sdiff_subset (mem_filter.mp ht').1, (mem_filter.mp ht').2⟩
          have hnb : b ∉ (K \ C0').filter fun t => v ∈ t := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_self _ _)
          have hc := card_le_card hsub; rw [card_insert_of_notMem hnb] at hc
          have h5 := hdegK_le5 v; change _ ≤ deg K v at hc; omega
        exact Or.inl (color7_of_disj_class_paired hC0'_sub hC0'_disj hcol6)
    · -- No singletons in H = R (|H| = 12, oddComps.card ≥ 2)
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
        have hcol5 : Colorable' R 5 := color_of_extend hHR hcol4 (by rw [card_sdiff_of_subset hHR, hR12, hH12]; decide)
        exact Or.inr (Or.inr hcol5)
      · -- Every odd comp has size ≥ 5! Since sum ≤ 12 and ≥ 2 odd comps, at least one has size 5!
        push Not at hex3
        have hall_ge5 : ∀ c ∈ oddComps, 5 ≤ (cFin c).card := fun c hc => by
          have hnot1 : c ∉ singles := fun h => by
            have := card_pos.mpr ⟨c, h⟩; omega
          have hge3 := hodd_ge3 c (mem_sdiff.mpr ⟨hc, hnot1⟩)
          have hne3 := hex3 c hc
          obtain ⟨k, hk⟩ := (mem_filter.mp hc).2
          rw [hcFin_card, hk] at hge3 hne3 ⊢; omega
        obtain ⟨c1, hc1, c2, hc2, h12⟩ := one_lt_card.mp (by omega : 1 < oddComps.card)
        have hsum_le12 : (cFin c1).card + (cFin c2).card ≤ 12 := by
          have hsub2 : ({c1, c2} : Finset Comp) ⊆ univ := subset_univ _
          have hs := sum_le_sum_of_subset_of_nonneg (f := fun c => (cFin c).card) hsub2 fun _ _ _ => Nat.zero_le _
          rw [sum_pair h12, hcard_split, hH12] at hs; exact hs
        have h1ge5 := hall_ge5 c1 hc1; have h2ge5 := hall_ge5 c2 hc2
        obtain ⟨k1, hk1⟩ := (mem_filter.mp hc1).2
        obtain ⟨k2, hk2⟩ := (mem_filter.mp hc2).2
        rw [← hcFin_card] at hk1 hk2
        -- One of c1, c2 MUST have card = 5!
        have hex5 : ∃ c ∈ oddComps, (cFin c).card = 5 := by
          by_cases h15 : (cFin c1).card = 5
          · exact ⟨c1, hc1, h15⟩
          · exact ⟨c2, hc2, by omega⟩
        obtain ⟨c5, _, hc5_5⟩ := hex5
        let C1 := cFin c5; let C2 := H \ C1
        have hC2_7 : C2.card = 7 := by rw [card_sdiff_of_subset (hcFin_sub c5), hH12, hc5_5]
        exact (no_m12_57 h3H hlinH hc5_5 hC2_7 disjoint_sdiff (union_sdiff_of_subset (hcFin_sub c5))
          (fun a ha b hb => by
            have hbH := (mem_sdiff.mp hb).1; let cb := G.connectedComponentMk ⟨b, hbH⟩
            have hbC : b ∈ cFin cb := mem_image.mpr ⟨⟨b, hbH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have hne : c5 ≠ cb := fun h => (mem_sdiff.mp hb).2 (show b ∈ cFin c5 from h ▸ hbC)
            exact hcFin_meet c5 cb hne a ha b hbC)
          (two_disjoint_of_comp_gt_one c5 (by rw [hc5_5]; decide))).elim



end E19Seven15


namespace E19M15Split

open E19NineStar

private abbrev Pt := Fin 12
private abbrev Blk := Finset Pt
private abbrev Spc := Finset Blk



/-- At `|T| = 15` with `d T x = 1`, there exist `B, C ∈ T` pairwise disjoint from `tx` and each other. -/
private lemma exists_three_disjoint_tx {T : Spc} (hT : Packing T) (h15 : T.card = 15)
    {x : Pt} (hx : d T x = 1) {tx : Blk} (htxT : tx ∈ T) (hxtx : x ∈ tx) :
    ∃ B ∈ T, ∃ C ∈ T, Disjoint tx B ∧ Disjoint tx C ∧ Disjoint B C := by
  have htx3 : tx.card = 3 := Packing.size hT tx htxT
  obtain ⟨a, ha_er⟩ := card_pos.mp (by rw [card_erase_of_mem hxtx, htx3]; decide)
  have hax : a ≠ x := (mem_erase.mp ha_er).1
  have hatx : a ∈ tx := (mem_erase.mp ha_er).2
  have hb_card : ((tx.erase x).erase a).card = 1 := by
    rw [card_erase_of_mem ha_er, card_erase_of_mem hxtx, htx3]
  obtain ⟨b, hb_eq⟩ := card_eq_one.mp hb_card
  have hb_in : b ∈ (tx.erase x).erase a := hb_eq ▸ mem_singleton_self b
  have hba : b ≠ a := (mem_erase.mp hb_in).1
  have hbx : b ≠ x := (mem_erase.mp (mem_erase.mp hb_in).2).1
  have hbtx : b ∈ tx := (mem_erase.mp (mem_erase.mp hb_in).2).2
  have htx_eq : tx = {x, a, b} := by
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert, mem_singleton]
      by_cases hvx : v = x
      · exact Or.inl hvx
      · by_cases hva : v = a
        · exact Or.inr (Or.inl hva)
        · right; right
          have : v ∈ (tx.erase x).erase a := mem_erase.mpr ⟨hva, mem_erase.mpr ⟨hvx, hv⟩⟩
          rw [hb_eq] at this; exact mem_singleton.mp this
    · rw [htx3, card_insert_of_notMem (by simp [hax.symm, hbx.symm]), card_pair hba.symm]
  have htx_uniq : ∀ t ∈ T, x ∈ t → t = tx := fun t ht hxt => by
    have ht1 : t ∈ T.filter fun e => x ∈ e := mem_filter.mpr ⟨ht, hxt⟩
    have ht2 : tx ∈ T.filter fun e => x ∈ e := mem_filter.mpr ⟨htxT, hxtx⟩
    exact card_le_one.mp (le_of_eq hx) t ht1 tx ht2
  let T' : Spc := T.erase tx
  have hT'14 : T'.card = 14 := by rw [card_erase_of_mem htxT, h15]
  -- Every t ∈ T' does not contain x, and if a ∈ t then b ∉ t (by linearity with tx)
  have hT'_nox : ∀ t ∈ T', x ∉ t := fun t ht hxt =>
    (mem_erase.mp ht).1 (htx_uniq t (mem_erase.mp ht).2 hxt)
  have hT'_noab : ∀ t ∈ T', a ∈ t → b ∉ t := by
    intro t ht hat hbt
    have hsub : ({a, b} : Blk) ⊆ t ∩ tx := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hat, hatx⟩
      · exact mem_inter.mpr ⟨hbt, hbtx⟩
    have h2 : 2 ≤ (t ∩ tx).card := by
      have := card_le_card hsub; rwa [card_pair hba.symm] at this
    have := Packing.linear hT t (mem_erase.mp ht).2 tx htxT (mem_erase.mp ht).1
    omega
  -- Star degree of v ∈ {a, b} in T' is at most 4 (pairs in univ \ tx, card 9)
  have hstar_le4 : ∀ v ∈ ({a, b} : Blk), (T'.filter fun t => v ∈ t).card ≤ 4 := by
    intro v hv
    have hvtx : v ∈ tx := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have hdisj : (T'.filter (fun t => v ∈ t) : Set Blk).PairwiseDisjoint (fun t => t.erase v) := by
      intro t1 ht1 t2 ht2 hne
      change Disjoint (t1.erase v) (t2.erase v)
      rw [disjoint_left]
      intro w hw1 hw2
      have h1' := mem_filter.mp (Finset.mem_coe.mp ht1)
      have h2' := mem_filter.mp (Finset.mem_coe.mp ht2)
      have hsub : ({v, w} : Blk) ⊆ t1 ∩ t2 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨h1'.2, h2'.2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
      have h2c : 2 ≤ (t1 ∩ t2).card := by
        have := card_le_card hsub; rwa [card_pair (mem_erase.mp hw1).1.symm] at this
      have := Packing.linear hT t1 (mem_erase.mp h1'.1).2 t2 (mem_erase.mp h2'.1).2 hne
      omega
    have hsub : ((T'.filter fun t => v ∈ t).biUnion fun t => t.erase v) ⊆ univ \ tx := by
      intro w hw
      obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
      have ht' := mem_filter.mp ht
      have hwt' := mem_erase.mp hwt
      refine mem_sdiff.mpr ⟨mem_univ _, fun hwtx => ?_⟩
      have hsub2 : ({v, w} : Blk) ⊆ t ∩ tx := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨ht'.2, hvtx⟩
        · exact mem_inter.mpr ⟨hwt'.2, hwtx⟩
      have h2c : 2 ≤ (t ∩ tx).card := by
        have := card_le_card hsub2; rwa [card_pair hwt'.1.symm] at this
      have := Packing.linear hT t (mem_erase.mp ht'.1).2 tx htxT (mem_erase.mp ht'.1).1
      omega
    have hc := card_le_card hsub
    rw [card_biUnion hdisj, card_sdiff_of_subset (subset_univ tx), card_univ, Fintype.card_fin, htx3] at hc
    have hsum : ∑ t ∈ T'.filter (fun t => v ∈ t), (t.erase v).card = 2 * (T'.filter fun t => v ∈ t).card := by
      calc
        ∑ t ∈ T'.filter (fun t => v ∈ t), (t.erase v).card
            = ∑ _t ∈ T'.filter (fun t => v ∈ t), 2 := sum_congr rfl fun t ht => by
                rw [card_erase_of_mem (mem_filter.mp ht).2, Packing.size hT t (mem_erase.mp (mem_filter.mp ht).1).2]
        _ = 2 * (T'.filter fun t => v ∈ t).card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  let W : Spc := T'.filter fun t => a ∉ t ∧ b ∉ t
  have hW_disj_tx : ∀ t ∈ W, Disjoint tx t := by
    intro t ht
    obtain ⟨ht', hna, hnb⟩ := mem_filter.mp ht
    rw [htx_eq, disjoint_left]
    intro v hv hvt
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hT'_nox t ht' hvt
    · exact hna hvt
    · exact hnb hvt
  have hW_sub_T : W ⊆ T := fun t ht => (mem_erase.mp (mem_filter.mp ht).1).2
  have hW_ge6 : 6 ≤ W.card := by
    have hcov : T' ⊆ W ∪ (T'.filter fun t => a ∈ t) ∪ (T'.filter fun t => b ∈ t) := by
      intro t ht
      by_cases ha : a ∈ t
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, ha⟩))
      · by_cases hb : b ∈ t
        · exact mem_union_right _ (mem_filter.mpr ⟨ht, hb⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, ha, hb⟩))
    have h1 := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have ha4 := hstar_le4 a (by simp)
    have hb4 := hstar_le4 b (by simp)
    omega
  -- Suppose for contradiction all pairs in W intersect!
  by_contra! hno
  have hW_int : ∀ t1 ∈ W, ∀ t2 ∈ W, (t1 ∩ t2).Nonempty := by
    intro t1 h1 t2 h2
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hdisj
    exact hno t1 (hW_sub_T h1) t2 (hW_sub_T h2) (hW_disj_tx t1 h1) (hW_disj_tx t2 h2) hdisj
  -- Case 1: Some v ∈ univ \ tx has d W v ≥ 4
  by_cases h4 : ∃ v : Pt, 4 ≤ d W v
  · obtain ⟨v, hv4⟩ := h4
    -- The 4 triples through v have pairwise-disjoint (t.erase v) of size 2 inside univ \ tx (size 9),
    -- so any triple C ∈ W with v ∉ C meets at most 3 of them -> contradiction!
    have hexC : ∃ C ∈ W, v ∉ C := by
      by_contra! hall
      have hdisj : (W : Set Blk).PairwiseDisjoint (fun t => t.erase v) := by
        intro t1 ht1 t2 ht2 hne
        change Disjoint (t1.erase v) (t2.erase v)
        rw [disjoint_left]
        intro w hw1 hw2
        have hsub : ({v, w} : Blk) ⊆ t1 ∩ t2 := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact mem_inter.mpr ⟨hall t1 (Finset.mem_coe.mp ht1), hall t2 (Finset.mem_coe.mp ht2)⟩
          · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
        have h2c : 2 ≤ (t1 ∩ t2).card := by
          have := card_le_card hsub; rwa [card_pair (mem_erase.mp hw1).1.symm] at this
        have := Packing.linear hT t1 (hW_sub_T (Finset.mem_coe.mp ht1)) t2 (hW_sub_T (Finset.mem_coe.mp ht2)) hne
        omega
      have hsub : (W.biUnion fun t => t.erase v) ⊆ (univ \ tx).erase v := by
        intro w hw
        obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
        exact mem_erase.mpr ⟨(mem_erase.mp hwt).1,
          mem_sdiff.mpr ⟨mem_univ _, fun hwtx => disjoint_left.mp (hW_disj_tx t ht) hwtx (mem_erase.mp hwt).2⟩⟩
      have hc := card_le_card hsub
      rw [card_biUnion hdisj] at hc
      have hsum : ∑ t ∈ W, (t.erase v).card = 2 * W.card := by
        calc
          ∑ t ∈ W, (t.erase v).card = ∑ _t ∈ W, 2 := sum_congr rfl fun t ht => by
            rw [card_erase_of_mem (hall t ht), Packing.size hT t (hW_sub_T ht)]
          _ = 2 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hle8 : ((univ \ tx).erase v).card ≤ 8 := by
        have h1 : (univ \ tx).card = 9 := by
          rw [card_sdiff_of_subset (subset_univ tx), card_univ, Fintype.card_fin, htx3]
        by_cases hv : v ∈ univ \ tx
        · rw [card_erase_of_mem hv, h1]
        · obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < W.card)
          exact (hv (mem_sdiff.mpr ⟨mem_univ _, fun hvtx =>
            disjoint_left.mp (hW_disj_tx t0 ht0) hvtx (hall t0 ht0)⟩)).elim
      omega
    obtain ⟨C, hCW, hvC⟩ := hexC
    -- Map each t ∈ W.filter (v ∈ ·) to an element of C ∩ t; injective since t1 ∩ t2 = {v} and v ∉ C!
    have hex_pt : ∀ t ∈ W.filter (fun t => v ∈ t), ∃ w ∈ C, w ∈ t := fun t ht => by
      obtain ⟨w, hw⟩ := hW_int C hCW t (mem_filter.mp ht).1
      exact ⟨w, (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩
    choose g hgC hgt using hex_pt
    have hinj : Set.InjOn (fun t => if ht : t ∈ W.filter (fun t => v ∈ t) then g t ht else x)
        (W.filter (fun t => v ∈ t) : Set Blk) := by
      intro t1 ht1 t2 ht2 heq
      have h1' := Finset.mem_coe.mp ht1
      have h2' := Finset.mem_coe.mp ht2
      simp only [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      have hgv : g t1 h1' ≠ v := fun h => hvC (h ▸ hgC t1 h1')
      have hsub : ({v, g t1 h1'} : Blk) ⊆ t1 ∩ t2 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩
        · exact mem_inter.mpr ⟨hgt t1 h1', heq ▸ hgt t2 h2'⟩
      have h2c : 2 ≤ (t1 ∩ t2).card := by
        have := card_le_card hsub; rwa [card_pair hgv.symm] at this
      have := Packing.linear hT t1 (hW_sub_T (mem_filter.mp h1').1) t2 (hW_sub_T (mem_filter.mp h2').1) hne
      omega
    have himg : ((W.filter fun t => v ∈ t).image fun t => if ht : t ∈ W.filter (fun t => v ∈ t) then g t ht else x) ⊆ C := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
      rw [dif_pos ht]; exact hgC t ht
    have hc := card_le_card himg
    rw [card_image_of_injOn hinj, Packing.size hT C (hW_sub_T hCW)] at hc
    change d W v ≤ 3 at hc
    omega
  -- Case 2: ∀ v, d W v ≤ 3!
  push Not at h4
  have hW_deg_le3 : ∀ v : Pt, d W v ≤ 3 := fun v => Nat.le_of_lt_succ (h4 v)
  -- First show ∃ v, d W v = 3 (otherwise every B ∈ W meets at most 3 other triples, |W| ≤ 4 < 6!)
  have hex3 : ∃ v : Pt, d W v = 3 := by
    by_contra! hne3
    have hle2 : ∀ v : Pt, d W v ≤ 2 := fun v => by have := hW_deg_le3 v; have := hne3 v; omega
    obtain ⟨B, hBW⟩ := card_pos.mp (by omega : 0 < W.card)
    have hcov : W.erase B ⊆ B.biUnion fun v => (W.erase B).filter fun t => v ∈ t := by
      intro t ht
      obtain ⟨v, hv⟩ := hW_int B hBW t (mem_erase.mp ht).2
      exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨ht, (mem_inter.mp hv).2⟩⟩
    have hc : (W.erase B).card ≤ ∑ v ∈ B, ((W.erase B).filter fun t => v ∈ t).card :=
      (card_le_card hcov).trans card_biUnion_le
    have hle1 : ∀ v ∈ B, ((W.erase B).filter fun t => v ∈ t).card ≤ 1 := by
      intro v hv
      have h1 : (W.erase B).filter (fun t => v ∈ t) = (W.filter fun t => v ∈ t).erase B := by
        ext t; simp only [mem_filter, mem_erase]; tauto
      rw [h1, card_erase_of_mem (mem_filter.mpr ⟨hBW, hv⟩)]
      have hv2 := hle2 v
      change d W v - 1 ≤ 1; omega
    have hsum : ∑ v ∈ B, ((W.erase B).filter fun t => v ∈ t).card ≤ 3 := by
      calc
        ∑ v ∈ B, ((W.erase B).filter fun t => v ∈ t).card ≤ ∑ _v ∈ B, 1 := sum_le_sum hle1
        _ = B.card := by rw [sum_const, smul_eq_mul, mul_one]
        _ = 3 := Packing.size hT B (hW_sub_T hBW)
    rw [card_erase_of_mem hBW] at hc
    omega
  obtain ⟨v0, hv03⟩ := hex3
  -- The 3 triples of W through v0 cover 7 points S7 ⊆ univ \ tx, and EVERY t ∈ W lies inside S7!
  let S7 : Blk := (W.filter fun t => v0 ∈ t).biUnion id
  have hS7_sub_out : S7 ⊆ univ \ tx := by
    intro w hw
    obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
    exact mem_sdiff.mpr ⟨mem_univ _, fun hwtx =>
      disjoint_left.mp (hW_disj_tx t (mem_filter.mp ht).1) hwtx hwt⟩
  have hS7_card : S7.card = 7 := by
    have heq : S7 = insert v0 ((W.filter fun t => v0 ∈ t).biUnion fun t => t.erase v0) := by
      ext w
      simp only [S7, mem_biUnion, id_eq, mem_insert, mem_erase]
      constructor
      · rintro ⟨t, ht, hwt⟩
        by_cases hwv : w = v0
        · exact Or.inl hwv
        · exact Or.inr ⟨t, ht, hwv, hwt⟩
      · rintro (hwv | ⟨t, ht, _, hwt⟩)
        · obtain ⟨t, ht⟩ := card_pos.mp (by rw [show (W.filter fun t => v0 ∈ t).card = 3 from hv03]; decide)
          exact ⟨t, ht, hwv ▸ (mem_filter.mp ht).2⟩
        · exact ⟨t, ht, hwt⟩
    have hdisj : (W.filter (fun t => v0 ∈ t) : Set Blk).PairwiseDisjoint (fun t => t.erase v0) := by
      intro t1 ht1 t2 ht2 hne
      change Disjoint (t1.erase v0) (t2.erase v0)
      rw [disjoint_left]
      intro w hw1 hw2
      have h1' := mem_filter.mp (Finset.mem_coe.mp ht1)
      have h2' := mem_filter.mp (Finset.mem_coe.mp ht2)
      have hsub : ({v0, w} : Blk) ⊆ t1 ∩ t2 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨h1'.2, h2'.2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
      have h2c : 2 ≤ (t1 ∩ t2).card := by
        have := card_le_card hsub; rwa [card_pair (mem_erase.mp hw1).1.symm] at this
      have := Packing.linear hT t1 (hW_sub_T h1'.1) t2 (hW_sub_T h2'.1) hne
      omega
    rw [heq, card_insert_of_notMem (by simp), card_biUnion hdisj]
    have hsum : ∑ t ∈ W.filter (fun t => v0 ∈ t), (t.erase v0).card = 6 := by
      calc
        ∑ t ∈ W.filter (fun t => v0 ∈ t), (t.erase v0).card
            = ∑ _t ∈ W.filter (fun t => v0 ∈ t), 2 := sum_congr rfl fun t ht => by
                rw [card_erase_of_mem (mem_filter.mp ht).2, Packing.size hT t (hW_sub_T (mem_filter.mp ht).1)]
        _ = 2 * (W.filter fun t => v0 ∈ t).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 6 := by change 2 * d W v0 = 6; omega
    omega
  -- Every t ∈ W satisfies t ⊆ S7!
  have hW_in_S7 : ∀ t ∈ W, t ⊆ S7 := by
    intro t ht
    by_cases hv0t : v0 ∈ t
    · intro w hw; exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨ht, hv0t⟩, hw⟩
    · -- t meets each of the 3 triples through v0 in distinct points of t (since v0 ∉ t), so all 3 pts of t lie in S7!
      have hex_pt : ∀ t1 ∈ W.filter (fun s => v0 ∈ s), ∃ w ∈ t ∩ S7, w ∈ t1 := by
        intro t1 ht1
        obtain ⟨w, hw⟩ := hW_int t ht t1 (mem_filter.mp ht1).1
        exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_biUnion.mpr ⟨t1, ht1, (mem_inter.mp hw).2⟩⟩,
          (mem_inter.mp hw).2⟩
      choose g hgS hgt using hex_pt
      have hinj : Set.InjOn (fun t1 => if h1 : t1 ∈ W.filter (fun s => v0 ∈ s) then g t1 h1 else v0)
          (W.filter (fun s => v0 ∈ s) : Set Blk) := by
        intro t1 ht1 t2 ht2 heq
        have h1' := Finset.mem_coe.mp ht1
        have h2' := Finset.mem_coe.mp ht2
        simp only [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        have hgv : g t1 h1' ≠ v0 := fun h => hv0t (h ▸ (mem_inter.mp (hgS t1 h1')).1)
        have hsub : ({v0, g t1 h1'} : Blk) ⊆ t1 ∩ t2 := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩
          · exact mem_inter.mpr ⟨hgt t1 h1', heq ▸ hgt t2 h2'⟩
        have h2c : 2 ≤ (t1 ∩ t2).card := by
          have := card_le_card hsub; rwa [card_pair hgv.symm] at this
        have := Packing.linear hT t1 (hW_sub_T (mem_filter.mp h1').1) t2 (hW_sub_T (mem_filter.mp h2').1) hne
        omega
      have himg : ((W.filter fun s => v0 ∈ s).image fun t1 =>
          if h1 : t1 ∈ W.filter (fun s => v0 ∈ s) then g t1 h1 else v0) ⊆ t ∩ S7 := by
        intro w hw
        obtain ⟨t1, ht1, rfl⟩ := mem_image.mp hw
        rw [dif_pos ht1]; exact hgS t1 ht1
      have h3 : 3 ≤ (t ∩ S7).card := by
        have := card_le_card himg
        rw [card_image_of_injOn hinj] at this
        change d W v0 ≤ (t ∩ S7).card at this; omega
      have heq : t ∩ S7 = t := eq_of_subset_of_card_le inter_subset_left (by rw [Packing.size hT t (hW_sub_T ht)]; exact h3)
      intro w hw; exact (mem_inter.mp (heq.symm ▸ hw)).2
  -- Now W ⊆ S7 (card 7), so ∑_{v ∈ S7} d W v = 3 * W.card ≥ 18, and max d W v ≤ 3!
  have hsumW : ∑ v ∈ S7, d W v = 3 * W.card := by
    have h1 : ∑ v ∈ S7, d W v = ∑ t ∈ W, (t ∩ S7).card := by
      simp only [d, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← card_filter]
      congr 1; ext v; simp [and_comm]
    rw [h1]
    calc
      ∑ t ∈ W, (t ∩ S7).card = ∑ _t ∈ W, 3 := sum_congr rfl fun t ht => by
        rw [inter_eq_left.mpr (hW_in_S7 t ht), Packing.size hT t (hW_sub_T ht)]
      _ = 3 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Every v ∈ S7 with d W v = 3 covers ALL 6 other points of S7!
  have hW_deg3_cov : ∀ v ∈ S7, d W v = 3 → ∀ w ∈ S7, w ≠ v → ∃ t ∈ W, v ∈ t ∧ w ∈ t := by
    intro v hvS hdv3 w hwS hwv
    let Nv : Blk := (W.filter fun t => v ∈ t).biUnion fun t => t.erase v
    have hdisj : (W.filter (fun t => v ∈ t) : Set Blk).PairwiseDisjoint (fun t => t.erase v) := by
      intro t1 ht1 t2 ht2 hne
      change Disjoint (t1.erase v) (t2.erase v)
      rw [disjoint_left]
      intro u hu1 hu2
      have h1' := mem_filter.mp (Finset.mem_coe.mp ht1)
      have h2' := mem_filter.mp (Finset.mem_coe.mp ht2)
      have hsub : ({v, u} : Blk) ⊆ t1 ∩ t2 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨h1'.2, h2'.2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩
      have h2c : 2 ≤ (t1 ∩ t2).card := by
        have := card_le_card hsub; rwa [card_pair (mem_erase.mp hu1).1.symm] at this
      have := Packing.linear hT t1 (hW_sub_T h1'.1) t2 (hW_sub_T h2'.1) hne
      omega
    have hNv_sub : Nv ⊆ S7.erase v := by
      intro u hu
      obtain ⟨t, ht, hut⟩ := mem_biUnion.mp hu
      exact mem_erase.mpr ⟨(mem_erase.mp hut).1, hW_in_S7 t (mem_filter.mp ht).1 (mem_erase.mp hut).2⟩
    have hNv_card : Nv.card = 6 := by
      rw [card_biUnion hdisj]
      calc
        ∑ t ∈ W.filter (fun t => v ∈ t), (t.erase v).card
            = ∑ _t ∈ W.filter (fun t => v ∈ t), 2 := sum_congr rfl fun t ht => by
                rw [card_erase_of_mem (mem_filter.mp ht).2, Packing.size hT t (hW_sub_T (mem_filter.mp ht).1)]
        _ = 2 * d W v := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 6 := by omega
    have hNv_eq : Nv = S7.erase v :=
      eq_of_subset_of_card_le hNv_sub (by rw [hNv_card, card_erase_of_mem hvS, hS7_card])
    have hwNv : w ∈ Nv := hNv_eq ▸ mem_erase.mpr ⟨hwv, hwS⟩
    obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hwNv
    exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2, (mem_erase.mp hwt).2⟩
  -- Number of vertices in S7 with d W v < 3 is at most 3!
  let Low : Blk := S7.filter fun v => d W v < 3
  have hLow_le3 : Low.card ≤ 3 := by
    have hle : ∑ v ∈ S7, d W v ≤ 3 * S7.card - Low.card := by
      have h1 : ∀ v ∈ S7, d W v + (if d W v < 3 then 1 else 0) ≤ 3 := fun v _ => by
        have := hW_deg_le3 v; split_ifs <;> omega
      have hs := sum_le_sum h1
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at hs
      have hl : ∑ v ∈ S7, (if d W v < 3 then 1 else 0) = Low.card := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      omega
    omega
  -- Now for each v ∈ {a, b}, every t ∈ T' with v ∈ t has t.erase v ⊆ univ \ tx = S7 ∪ U2 (|U2| = 2):
  -- At most ONE such t can lie inside S7 (because any 2 pts of t.erase v inside S7 must BOTH be in Low,
  -- and |Low| ≤ 3 so at most one 2-element disjoint subset fits in Low!), and at most 2 can hit U2!
  have hstar_le3 : ∀ v ∈ ({a, b} : Blk), (T'.filter fun t => v ∈ t).card ≤ 3 := by
    intro v hv
    let St : Spc := T'.filter fun t => v ∈ t
    let St_in : Spc := St.filter fun t => t.erase v ⊆ S7
    let St_out : Spc := St.filter fun t => ¬ t.erase v ⊆ S7
    have hvtx : v ∈ tx := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have hdisj : (St : Set Blk).PairwiseDisjoint (fun t => t.erase v) := by
      intro t1 ht1 t2 ht2 hne
      change Disjoint (t1.erase v) (t2.erase v)
      rw [disjoint_left]
      intro w hw1 hw2
      have h1' := mem_filter.mp (Finset.mem_coe.mp ht1)
      have h2' := mem_filter.mp (Finset.mem_coe.mp ht2)
      have hsub : ({v, w} : Blk) ⊆ t1 ∩ t2 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨h1'.2, h2'.2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
      have h2c : 2 ≤ (t1 ∩ t2).card := by
        have := card_le_card hsub; rwa [card_pair (mem_erase.mp hw1).1.symm] at this
      have := Packing.linear hT t1 (mem_erase.mp h1'.1).2 t2 (mem_erase.mp h2'.1).2 hne
      omega
    have hin_low : ∀ t ∈ St_in, t.erase v ⊆ Low := by
      intro t ht w hw
      have htSt := (mem_filter.mp ht).1
      have hsubS7 := (mem_filter.mp ht).2
      have hwS7 := hsubS7 hw
      refine mem_filter.mpr ⟨hwS7, ?_⟩
      by_contra! hge3
      have hdw3 : d W w = 3 := by have := hW_deg_le3 w; omega
      have h2er : (t.erase v).card = 2 := by
        rw [card_erase_of_mem (mem_filter.mp htSt).2, Packing.size hT t (mem_erase.mp (mem_filter.mp htSt).1).2]
      obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [card_erase_of_mem hw, h2er]; decide)
      have hw2_ne : w2 ≠ w := (mem_erase.mp hw2).1
      have hw2_er : w2 ∈ t.erase v := (mem_erase.mp hw2).2
      obtain ⟨tW, htWW, hwtW, hw2tW⟩ := hW_deg3_cov w hwS7 hdw3 w2 (hsubS7 hw2_er) hw2_ne
      have hne_t : t ≠ tW := fun h =>
        disjoint_left.mp (hW_disj_tx tW htWW) hvtx (h ▸ (mem_filter.mp htSt).2)
      have hsub2 : ({w, w2} : Blk) ⊆ t ∩ tW := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_erase.mp hw).2, hwtW⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hw2_er).2, hw2tW⟩
      have h2c : 2 ≤ (t ∩ tW).card := by
        have := card_le_card hsub2; rwa [card_pair hw2_ne.symm] at this
      have := Packing.linear hT t (mem_erase.mp (mem_filter.mp htSt).1).2 tW (hW_sub_T htWW) hne_t
      omega
    have hIn_le1 : St_in.card ≤ 1 := by
      have hsub : (St_in.biUnion fun t => t.erase v) ⊆ Low := by
        intro w hw; obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw; exact hin_low t ht hwt
      have hc := card_le_card hsub
      rw [card_biUnion (hdisj.subset fun t ht => (mem_filter.mp ht).1)] at hc
      have hsum : ∑ t ∈ St_in, (t.erase v).card = 2 * St_in.card := by
        calc
          ∑ t ∈ St_in, (t.erase v).card = ∑ _t ∈ St_in, 2 := sum_congr rfl fun t ht => by
            have ht' := (mem_filter.mp ht).1
            rw [card_erase_of_mem (mem_filter.mp ht').2, Packing.size hT t (mem_erase.mp (mem_filter.mp ht').1).2]
          _ = 2 * St_in.card := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [hsum] at hc
      omega
    have hOut_le2 : St_out.card ≤ 2 := by
      let U2 : Blk := (univ \ tx) \ S7
      have hU2_card : U2.card = 2 := by
        rw [card_sdiff_of_subset hS7_sub_out, card_sdiff_of_subset (subset_univ tx),
          card_univ, Fintype.card_fin, htx3, hS7_card]
      have hex_u : ∀ t ∈ St_out, ∃ u ∈ U2, u ∈ t.erase v := by
        intro t ht
        have hnsub := (mem_filter.mp ht).2
        rw [subset_iff] at hnsub; push Not at hnsub
        obtain ⟨u, hu_er, huS7⟩ := hnsub
        have ht' := (mem_filter.mp ht).1
        have hu_not_tx : u ∉ tx := by
          intro hutx
          have hsub2 : ({v, u} : Blk) ⊆ t ∩ tx := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp ht').2, hvtx⟩
            · exact mem_inter.mpr ⟨(mem_erase.mp hu_er).2, hutx⟩
          have h2c : 2 ≤ (t ∩ tx).card := by
            have := card_le_card hsub2; rwa [card_pair (mem_erase.mp hu_er).1.symm] at this
          have := Packing.linear hT t (mem_erase.mp (mem_filter.mp ht').1).2 tx htxT (mem_erase.mp (mem_filter.mp ht').1).1
          omega
        exact ⟨u, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hu_not_tx⟩, huS7⟩, hu_er⟩
      choose g hgU hgt using hex_u
      have hinj : Set.InjOn (fun t => if ht : t ∈ St_out then g t ht else x) (St_out : Set Blk) := by
        intro t1 ht1 t2 ht2 heq
        have h1' := Finset.mem_coe.mp ht1
        have h2' := Finset.mem_coe.mp ht2
        simp only [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        exact disjoint_left.mp (hdisj (mem_filter.mp h1').1 (mem_filter.mp h2').1 hne)
          (hgt t1 h1') (heq ▸ hgt t2 h2')
      have himg : (St_out.image fun t => if ht : t ∈ St_out then g t ht else x) ⊆ U2 := by
        intro u hu; obtain ⟨t, ht, rfl⟩ := mem_image.mp hu; rw [dif_pos ht]; exact hgU t ht
      have hc := card_le_card himg
      rwa [card_image_of_injOn hinj, hU2_card] at hc
    have hsp := card_filter_add_card_filter_not (s := St) (p := fun t => t.erase v ⊆ S7)
    change St_in.card + St_out.card = St.card at hsp
    change St.card ≤ 3
    omega
  -- Now W.card ≥ 14 - 3 - 3 = 8, contradicting 3 * W.card = ∑_{v ∈ S7} d W v ≤ 3 * 7 = 21!
  have hW_ge8 : 8 ≤ W.card := by
    have hcov : T' ⊆ W ∪ (T'.filter fun t => a ∈ t) ∪ (T'.filter fun t => b ∈ t) := by
      intro t ht
      by_cases ha : a ∈ t
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, ha⟩))
      · by_cases hb : b ∈ t
        · exact mem_union_right _ (mem_filter.mpr ⟨ht, hb⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, ha, hb⟩))
    have h1 := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have ha3 := hstar_le3 a (by simp)
    have hb3 := hstar_le3 b (by simp)
    omega
  have hsum_le : ∑ v ∈ S7, d W v ≤ 21 := by
    calc
      ∑ v ∈ S7, d W v ≤ ∑ _v ∈ S7, 3 := sum_le_sum fun v _ => hW_deg_le3 v
      _ = 3 * S7.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = 21 := by rw [hS7_card]
  omega


end E19M15Split

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

open Finset E19NineStar E19Seven15 E19M15Split

def H1 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → T.card = 15 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 2 →
  ((univ.filter fun y => y ≠ x ∧ d T y = 2).card = 2 →
    ∀ y, d T y = 2 → ∀ t ∈ T, x ∈ t → y ∉ t) →
  (∃ c : ↑T → Fin 7,
    (∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
    (∃ γ0 : Fin 7, ∀ γ : Fin 7, γ ≠ γ0 → (T.attach.filter fun A => c A = γ).card ≤ 2)) →
  SaturatedRecovery T

def H2 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → T.card = 15 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 2 →
  ((univ.filter fun y => y ≠ x ∧ d T y = 2).card = 2 →
    ∀ y, d T y = 2 → ∀ t ∈ T, x ∈ t → y ∉ t) →
  ∀ tx B C, tx ∈ T → x ∈ tx → B ∈ T → C ∈ T →
    Disjoint tx B → Disjoint tx C → Disjoint B C →
    (∃ c : ↑(T \ {tx, B, C}) → Fin 5, ∀ A B : ↑(T \ {tx, B, C}), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    SaturatedRecovery T

def H3 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → T.card = 15 →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 2 →
  ((univ.filter fun y => y ≠ x ∧ d T y = 2).card = 2 →
    ∀ y, d T y = 2 → ∀ t ∈ T, x ∈ t → y ∉ t) →
  (T.card = 15 ∧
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
      (∀ a ∈ C2, ∀ b ∈ C3, (a ∩ b).Nonempty)) →
  SaturatedRecovery T

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 T hT x hx huniq h15 hR2 hRout
  obtain ⟨tx, htx_mem⟩ := card_pos.mp (by rw [show (T.filter fun e => x ∈ e).card = 1 from hx]; decide)
  have htxT : tx ∈ T := (mem_filter.mp htx_mem).1
  have hxtx : x ∈ tx := (mem_filter.mp htx_mem).2
  obtain ⟨B, hBT, C, hCT, hd_txB, hd_txC, hd_BC⟩ := exists_three_disjoint_tx hT h15 hx htxT hxtx
  have hstruct := E19Seven15.seven_coloring_of_three_disjoint_structured h15
    (Packing.size hT) (Packing.linear hT) htxT hBT hCT hd_txB hd_txC hd_BC
  rcases hstruct with hbal | hw9 | hcol5
  · exact h1 T hT x hx huniq h15 hR2 hRout hbal
  · exact h3 T hT x hx huniq h15 hR2 hRout hw9
  · exact h2 T hT x hx huniq h15 hR2 hRout tx B C htxT hxtx hBT hCT hd_txB hd_txC hd_BC hcol5

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
