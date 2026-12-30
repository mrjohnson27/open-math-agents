import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1

namespace E19SevenPalette

open Finset
open scoped Classical

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block
private abbrev Triples (L : Space) := L.filter fun a => 3 ≤ a.card
private abbrev Pairs (L : Space) := L.filter fun a => a.card = 2

private abbrev Coloring (K : Space) (k : ℕ) :=
  ∃ c : K → Fin k, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private abbrev Linear (K : Space) :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1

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

set_option maxHeartbeats 1000000 in
private lemma no_tutte_violator (H : Space) (hH : H.card ≤ 12)
    (hfull : H.card = 12 → (H.biUnion id).card = 12)
    (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 14 := by
  let G := disjGraph H
  let Comp := G.ConnectedComponent
  have hcard_split : ∑ C : Comp, Fintype.card C.supp = H.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ↑H))
      (t := (Finset.univ : Finset Comp)) (f := G.connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)
    have hsum_eq : ∀ C : Comp,
        (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card =
          Fintype.card C.supp := by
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
  have hodd_split : G.oddComponents.ncard =
      ∑ C : Comp, if Odd (Fintype.card C.supp) then 1 else 0 := by
    have hset : G.oddComponents =
        ((Finset.univ.filter (fun C : Comp => Odd (Fintype.card C.supp)) : Finset Comp) : Set Comp) := by
      ext C
      simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hnc : C.supp.ncard = Fintype.card C.supp := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [hnc]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  have hG_eq : G.oddComponents.ncard = (disjGraph H).oddComponents.ncard := rfl
  by_cases hH7 : H.card ≤ 7
  · have hodd_le_H : G.oddComponents.ncard ≤ H.card := by
      rw [hodd_split, ← hcard_split]
      refine Finset.sum_le_sum fun C _ => ?_
      split_ifs with hodd
      · exact hodd.pos
      · exact Nat.zero_le _
    rw [← hG_eq]
    omega
  have hH_ge8 : 8 ≤ H.card := by omega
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
    rcases heven with ⟨k, hk⟩
    omega
  let cFin (C : Comp) : Space :=
    (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).image Subtype.val
  have hcFin_card : ∀ C : Comp, (cFin C).card = Fintype.card C.supp := by
    intro C
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ h; exact Subtype.mk.inj h
    · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hcFin_sub : ∀ C : Comp, cFin C ⊆ H := fun C b hb => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
  have hcFin_disj : ∀ C1 C2 : Comp, C1 ≠ C2 → Disjoint (cFin C1) (cFin C2) := by
    intro C1 C2 hne
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hb2
    have hxy : x = y := Subtype.ext heq.symm
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (hxy ▸ (Finset.mem_filter.mp hy).2))
  have hcFin_meet : ∀ C1 C2 : Comp, C1 ≠ C2 → ∀ a ∈ cFin C1, ∀ b ∈ cFin C2, (a ∩ b).Nonempty := by
    intro C1 C2 hne a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxC1 := (Finset.mem_filter.mp hx).2
    have hyC2 := (Finset.mem_filter.mp hy).2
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
  have hdeg (v : Fin 12) : (H.filter fun b => v ∈ b).card ≤ 5 := by
    have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (h3 a ha).ge) hlin v
    change (H.filter fun b => v ∈ b).card * 2 ≤ 11 at this
    omega
  have hsingle (C : Comp) (hC : (cFin C).card = 1) (d : ℕ)
      (hd : ∀ v, (H.filter fun b => v ∈ b).card ≤ d) : H.card - 1 ≤ 3 * (d - 1) := by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (cFin C).card)
    have hbH := hcFin_sub C hb
    have hmeet : ∀ a ∈ H.erase b, (b ∩ a).Nonempty := by
      intro a ha
      let A : ↑H := ⟨a, mem_of_mem_erase ha⟩
      have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr
        ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hne : C ≠ G.connectedComponentMk A := by
        intro heq
        have hsub : ({a, b} : Space) ⊆ cFin C := by
          rw [heq] at hb ⊢
          exact insert_subset_iff.mpr ⟨haC, singleton_subset_iff.mpr hb⟩
        have := card_le_card hsub
        rw [card_pair (mem_erase.mp ha).1, hC] at this
        omega
      exact hcFin_meet C _ hne b hb a haC
    have heq : (H.erase b).filter (fun a => (b ∩ a).Nonempty) = H.erase b :=
      filter_true_of_mem hmeet
    have hcount := E19H4R1Analytic.block_inter_deg_eq hlin hbH
    rw [heq, card_erase_of_mem hbH] at hcount
    calc
      H.card - 1 = ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) := hcount
      _ ≤ ∑ _v ∈ b, (d - 1) := sum_le_sum fun v _ => Nat.sub_le_sub_right (hd v) 1
      _ = 3 * (d - 1) := by simp [h3 b hbH]

  have hlarge (d : ℕ) (hd : ∀ C ∈ oddComps, d ≤ (cFin C).card) :
      d * oddComps.card ≤ H.card := by
    calc
      d * oddComps.card = ∑ _C ∈ oddComps, d := by simp [mul_comm]
      _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum hd
      _ ≤ ∑ C : Comp, (cFin C).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = H.card := by simpa only [hcFin_card] using hcard_split

  have hodd3 (C : Comp) (hC : C ∈ oddComps) (hn : (cFin C).card ≠ 1) :
      3 ≤ (cFin C).card := by
    have ho := (mem_filter.mp hC).2
    obtain ⟨i, hi⟩ := ho
    omega

  have hncomp : 4 ≤ Fintype.card Comp := by
    have := card_le_card (subset_univ oddComps)
    rw [card_univ, hodd_card] at this
    omega
  have hdeg3 (v : Fin 12) : (H.filter fun b => v ∈ b).card ≤ 3 := by
    by_contra hv
    let star := H.filter fun b => v ∈ b
    have hstar (B : Block) (hBH : B ∈ H) (hvB : v ∉ B)
        (S : Space) (hS : S ⊆ star) (hm : ∀ a ∈ S, (a ∩ B).Nonempty) :
        S.card ≤ (B ∩ S.biUnion id).card := by
      choose p hp using hm
      let f : S → ↑(B ∩ S.biUnion id) := fun a => ⟨p a.1 a.2, mem_inter.mpr
        ⟨(mem_inter.mp (hp a.1 a.2)).2,
          mem_biUnion.mpr ⟨a.1, a.2, (mem_inter.mp (hp a.1 a.2)).1⟩⟩⟩
      have hf : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        have heq := congrArg Subtype.val hab
        change p a.1 a.2 = p b.1 b.2 at heq
        have hva := (mem_filter.mp (hS a.2)).2
        have hvb := (mem_filter.mp (hS b.2)).2
        have hpa := mem_inter.mp (hp a.1 a.2)
        have hpb := mem_inter.mp (hp b.1 b.2)
        exact E19H4R1Analytic.pair_eq_block_of_lin hlin (fun h : p a.1 a.2 = v => hvB (h ▸ hpa.2))
          (mem_filter.mp (hS a.2)).1 (mem_filter.mp (hS b.2)).1
          hpa.1 hva (heq ▸ hpb.1) hvb
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    have hhit (C : Comp) : ∃ a ∈ cFin C, v ∈ a := by
      by_contra hC
      obtain ⟨B, hB⟩ := C.nonempty_supp
      have hBC : B.1 ∈ cFin C := mem_image.mpr
        ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩, rfl⟩
      have hvB : v ∉ B.1 := fun h => hC ⟨_, hBC, h⟩
      have hm (a : Block) (ha : a ∈ star) : (a ∩ B.1).Nonempty := by
        let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
        have hAC : a ∈ cFin (G.connectedComponentMk A) :=
          mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        exact hcFin_meet _ C (fun heq => hC ⟨a, heq ▸ hAC, (mem_filter.mp ha).2⟩)
          a hAC B.1 hBC
      have := (hstar B.1 B.2 hvB star (Subset.refl _) hm).trans (card_le_card inter_subset_left)
      rw [h3 B.1 B.2] at this
      exact hv this
    have hcover (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) :
        Fintype.card Comp ≤ 4 ∧ B ⊆ star.biUnion id := by
      let C₀ : Comp := G.connectedComponentMk (⟨B, hBH⟩ : ↑H)
      have hBC : B ∈ cFin C₀ := mem_image.mpr
        ⟨⟨B, hBH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      let other := (univ : Finset Comp).erase C₀
      let S := star \ cFin C₀
      have chooseStar (C : other) : ∃ a ∈ S, a ∈ cFin C.1 := by
        obtain ⟨a, haC, hva⟩ := hhit C.1
        have hn := (mem_erase.mp C.2).1
        exact ⟨a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hcFin_sub _ haC, hva⟩,
          fun ha₀ => disjoint_left.mp (hcFin_disj _ _ hn) haC ha₀⟩, haC⟩
      let f : other → S := fun C => ⟨(chooseStar C).choose, (chooseStar C).choose_spec.1⟩
      have hf : Function.Injective f := by
        intro C D heq
        apply Subtype.ext
        by_contra hn
        have he := congrArg Subtype.val heq
        change (chooseStar C).choose = (chooseStar D).choose at he
        exact disjoint_left.mp (hcFin_disj _ _ hn)
          (chooseStar C).choose_spec.2 (he ▸ (chooseStar D).choose_spec.2)
      have hother : other.card ≤ S.card := by simpa using Fintype.card_le_of_injective f hf
      have hother_card : other.card = Fintype.card Comp - 1 := by
        change ((univ : Finset Comp).erase C₀).card = _
        rw [card_erase_of_mem (mem_univ C₀), card_univ]
      have hm (a : Block) (ha : a ∈ S) : (a ∩ B).Nonempty := by
        obtain ⟨haS, ha₀⟩ := mem_sdiff.mp ha
        let A : ↑H := ⟨a, (mem_filter.mp haS).1⟩
        have hAC : a ∈ cFin (G.connectedComponentMk A) :=
          mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        exact hcFin_meet _ _ (fun h : G.connectedComponentMk A = C₀ => ha₀ (h ▸ hAC)) a hAC B hBC
      have hS := hstar B hBH hvB S sdiff_subset hm
      have hsub : B ∩ S.biUnion id ⊆ B := inter_subset_left
      have hs_eq : B ∩ S.biUnion id = B := eq_of_subset_of_card_le hsub (by
        rw [h3 B hBH]
        omega)
      have hB' : B ⊆ S.biUnion id := fun p hp =>
        (mem_inter.mp (hs_eq.symm ▸ hp)).2
      exact ⟨by
        have hcap := card_le_card hsub
        rw [h3 B hBH] at hcap
        omega,
        hB'.trans (fun p hp => by
          obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hp
          exact mem_biUnion.mpr ⟨a,(mem_sdiff.mp ha).1,hpa⟩)⟩
    obtain ⟨B, hB⟩ : (H \ star).Nonempty := by
      apply card_pos.mp
      have hc := card_sdiff_add_card_eq_card (show star ⊆ H from filter_subset _ _)
      have := hdeg v
      change star.card ≤ 5 at this
      omega
    obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
    have hvB : v ∉ B := fun h => hBn (mem_filter.mpr ⟨hBH, h⟩)
    have hcomp4 := (hcover B hBH hvB).1
    have hH12 : H.card = 12 := by
      have hcard := card_le_card (subset_univ oddComps)
      rw [card_univ, hodd_card] at hcard
      omega
    have hsub : H.biUnion id ⊆ insert v (star.biUnion fun a => a.erase v) := by
      intro p hp
      by_cases hpv : p = v
      · exact mem_insert.mpr (Or.inl hpv)
      obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hp
      have hpa' : p ∈ star.biUnion id := by
        by_cases hva : v ∈ a
        · exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,hva⟩,hpa⟩
        · exact (hcover a ha hva).2 hpa
      obtain ⟨b,hb,hpb⟩ := mem_biUnion.mp hpa'
      exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨b,hb,mem_erase.mpr ⟨hpv,hpb⟩⟩))
    have hstar2 : (star.biUnion fun a => a.erase v).card ≤ 2 * star.card := by
      refine card_biUnion_le.trans ?_
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro a ha
      obtain ⟨ha',hva⟩ := mem_filter.mp ha
      rw [card_erase_of_mem hva, h3 a ha']
    have hcap := (card_le_card hsub).trans (card_insert_le _ _)
    rw [hfull hH12] at hcap
    have h5 : star.card ≤ 5 := hdeg v
    omega
  have h3odd := hlarge 3 fun C hC =>
    hodd3 C hC (fun hn => by have := hsingle C hn 3 hdeg3; omega)
  obtain hsmall | h12 : H.card ≤ 11 ∨ H.card = 12 := by omega
  · omega
  have h5odd := hlarge 5 fun C hC => by
    have hthree := hodd3 C hC (fun hn => by have := hsingle C hn 3 hdeg3; omega)
    by_contra! hsmall
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (cFin C).card by omega)
    have hbH := hcFin_sub C hb
    have hs : H \ cFin C ⊆ (H.erase b).filter (fun a => (b ∩ a).Nonempty) := by
      intro a ha
      obtain ⟨haH,haC⟩ := mem_sdiff.mp ha
      let A : ↑H := ⟨a,haH⟩
      have hAmem : a ∈ cFin (G.connectedComponentMk A) :=
        mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
      have hCn : C ≠ G.connectedComponentMk A := fun h => haC (h.symm ▸ hAmem)
      exact mem_filter.mpr
        ⟨mem_erase.mpr ⟨fun h => haC (h.symm ▸ hb),haH⟩,hcFin_meet _ _ hCn _ hb _ hAmem⟩
    have hcount := E19H4R1Analytic.block_inter_deg_eq hlin hbH
    have hbound : ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) ≤ 6 := by
      calc
        _ ≤ ∑ _v ∈ b, 2 := sum_le_sum fun v _ => by have := hdeg3 v; omega
        _ = 6 := by simp [h3 b hbH]
    have hn := card_le_card hs
    rw [hcount, card_sdiff_of_subset (hcFin_sub C)] at hn
    have hle := hn.trans hbound
    omega
  omega

theorem seven_coloring (K : Space) (hK : K.card ≤ 12)
    (hfull : K.card = 12 → (K.biUnion id).card = 12)
    (h3 : ∀ a ∈ K, a.card = 3) (hlin : Linear K) :
    ∃ c3 : ↑K → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 7, (K.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  let d := 14 - K.card
  let W := ↑K ⊕ Fin d
  let Gaux : SimpleGraph W :=
    { Adj := gauxAdj K d
      symm := ⟨fun u v h => by
        rcases u with A | i <;> rcases v with B | j <;> dsimp only [gauxAdj] at h ⊢
        all_goals first
          | (rw [disjGraph_adj] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩)
          | exact h.symm
          ⟩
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
      have hadj_all : ∀ w : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          w ≠ w0 → GU.Adj w w0 := by
        intro w hne
        refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨by simp, w.2.2, by simp, w0.2.2, ?_⟩)
        change gauxAdj K d w.1 (Sum.inr j0)
        cases hw : w.1 with
        | inl A => simp only [gauxAdj]
        | inr i =>
          simp only [gauxAdj]
          intro heq
          apply hne; apply Subtype.ext; rw [hw, heq]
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
          refine ⟨7, by omega⟩
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := fun ho =>
          Nat.not_odd_iff_even.mpr heven_verts ((SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho)
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
        omega
      · have hpos : 1 ≤ U.ncard := Nat.pos_of_ne_zero hU0
        exact hle1.trans hpos
    · push Not at hex_apex
      let S : Finset ↑K := Finset.univ.filter fun x => Sum.inl x ∈ U
      let H : Space := K \ S.image Subtype.val
      have hH_sub : H ⊆ K := Finset.sdiff_subset
      have hU_card : U.ncard = S.card + d := by
        have hU_eq : U = ((S.image Sum.inl ∪ Finset.univ.image Sum.inr : Finset W) : Set W) := by
          ext w
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and]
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
            rcases x with ⟨w, hw⟩
            rcases w with A | j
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
                  dsimp only [Gaux, gauxAdj]
                  rw [disjGraph_adj]
                  refine ⟨fun h => hne (Subtype.ext ?_), ?_⟩
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact congrArg Subtype.val h
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy] at hdisj; exact hdisj
                · intro hadj
                  have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj (Sum.inl A1) (Sum.inl A2) := hadj
                  have hgadj : Gaux.Adj (Sum.inl A1) (Sum.inl A2) :=
                    (SimpleGraph.Subgraph.deleteVerts_adj.mp hsub_adj).2.2.2.2
                  dsimp only [Gaux, gauxAdj] at hgadj
                  rw [disjGraph_adj] at hgadj
                  refine ⟨fun h => hgadj.1 (Subtype.ext ?_), ?_⟩
                  · have hval := congrArg Subtype.val h
                    rwa [heFun_inl A1 hx, heFun_inl A2 hy] at hval
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]
                    exact hgadj.2
              · exact False.elim (hV_notU ⟨Sum.inr j2, hy⟩ (hex_apex j2))
            · exact False.elim (hV_notU ⟨Sum.inr j1, hx⟩ (hex_apex j1)) }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent ≃ (disjGraph H).ConnectedComponent :=
          iso.connectedComponentEquiv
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
      have hfullH (h12 : H.card = 12) : (H.biUnion id).card = 12 := by
        have hEq : H = K := eq_of_subset_of_card_le hH_sub (by omega)
        rw [hEq] at h12 ⊢
        exact hfull h12
      have hntv := no_tutte_violator H ((card_le_card hH_sub).trans hK) hfullH (fun a ha => h3 a (hH_sub ha))
        (fun a ha b hb => hlin a (hH_sub ha) b (hH_sub hb))
      rw [hodd_eq, hU_card]
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : W) : W := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
    have h' := hpart_adj v
    rw [h] at h'
    exact Gaux.loopless.irrefl v (M.adj_sub h')
  let eq14 : W ≃ Fin 14 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  let reps : Finset W := Finset.univ.filter fun v => eq14 v < eq14 (partner v)
  let nonreps : Finset W := Finset.univ.filter fun v => eq14 (partner v) < eq14 v
  have hreps_disj : Disjoint reps nonreps := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hreps_union : reps ∪ nonreps = Finset.univ := by
    ext v; simp only [reps, nonreps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hne : eq14 v ≠ eq14 (partner v) := fun h => hpart_ne v (eq14.injective h).symm
      omega
  have hbij : reps.card = nonreps.card := by
    refine Finset.card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]; exact hlt
    · intro v1 _ v2 _ h
      have := congrArg partner h; rwa [hpart_inv, hpart_inv] at this
    · intro w hw
      have hlt := (Finset.mem_filter.mp hw).2
      refine ⟨partner w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpart_inv]⟩, hpart_inv w⟩
  have hreps7 : reps.card = 7 := by
    have hsum := Finset.card_union_of_disjoint hreps_disj
    rw [hreps_union, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  let eReps : reps ≃ Fin 7 := Finset.equivFinOfCardEq hreps7
  let rep (v : W) : W := if eq14 v < eq14 (partner v) then v else partner v
  have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
    dsimp [rep]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]
      have hne : eq14 v ≠ eq14 (partner v) := fun h => hpart_ne v (eq14.injective h).symm
      omega
  have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
    dsimp [rep] at heq
    split_ifs at heq with hu hv
    · exact Or.inl heq
    · right; rw [heq, hpart_inv v]
    · right; exact heq
    · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
  let c3 : ↑K → Fin 7 := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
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
    have hcard_le2 : ({r, partner r} : Finset W).card ≤ 2 := Finset.card_le_two
    rw [← Finset.card_image_of_injective (K.attach.filter fun A => c3 A = γ)
      (Sum.inl_injective : Function.Injective (Sum.inl : ↑K → W))]
    exact (Finset.card_le_card hsub).trans hcard_le2


end E19SevenPalette


/- Balance the residual degrees by exchanging pairs in an eight-color palette. -/

namespace E19SevenPairedAbsorption

open Finset
open scoped Classical

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B
private abbrev I := Fin 7
private abbrev Entry := B × I
private abbrev Assign := Finset Entry
private abbrev Pairs (M : S) := M.filter fun e => e.card = 2
private abbrev Triples (M : S) := M.filter fun e => 3 ≤ e.card
private abbrev PairDegree (E : S) (x : V) := (E.filter fun e => x ∈ e).card
private abbrev Paint (M : S) (k : ℕ) := ↑(Triples M) → Fin k
private abbrev Proper {M : S} {k : ℕ} (c : Paint M k) :=
  ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b
private abbrev Linear (E : S) := ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).card ≤ 1

open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

private abbrev pd (M : S) := PairDegree (Pairs M)
private abbrev td (M : S) := PairDegree (Triples M)

private def Valid {M : S} (c : Paint M 7) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def ti {M : S} (x : V) := (Triples M).attach.filter fun T => x ∈ T.1
private def ai (A : Assign) (x : V) := A.filter fun p => x ∈ p.1
private def ac (A : Assign) (x : V) := (ai A x).card
private def tc {M : S} (c : Paint M 7) (x : V) := (ti (M := M) x).image c
private def pc (A : Assign) (x : V) := (ai A x).image Prod.snd
private def used {M : S} (c : Paint M 7) (A : Assign) (x : V) := tc c x ∪ pc A x

private lemma mem_tc {M : S} {c : Paint M 7} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

private lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

private lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT
    exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

private lemma used_card {M : S} {c : Paint M 7} {A : Assign} (hc : Proper c)
    (hA : Valid c A) (x : V) : (used c A x).card = td M x + ac A x := by
  have ht : (tc c x).card = td M x := by
    rw [tc, card_image_of_injOn, ti_card]
    intro a ha b hb he
    by_contra hn
    exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
  have hp : (pc A x).card = ac A x := by
    unfold pc
    exact (card_image_of_injOn (by
      intro a ha b hb he
      by_contra hn
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2)).trans rfl
  rw [used, card_union_of_disjoint, ht, hp]
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨T, hxT, hTi⟩ := mem_tc.mp hi
  obtain ⟨p, hp, hxp, hpi⟩ := mem_pc.mp hj
  exact disjoint_left.mp ((hA.1 p hp).2 T (hTi.trans hpi.symm)) hxT hxp

private lemma valid_sub {M : S} {c : Paint M 7} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

private lemma valid_ins {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (he : e ∈ Pairs M) (hn : e ∉ A.image Prod.fst)
    (hf : ∀ x ∈ e, i ∉ used c A x) : Valid c (insert (e,i) A) := by
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · refine ⟨he, fun T hT => disjoint_left.mpr ?_⟩
      intro x hx hxe
      exact hf x hxe (mem_union_left _ (mem_tc.mpr ⟨T, hx, hT⟩))
    · exact hA.1 p hp
  · intro p hp q hq hpq
    have hnew (p : Entry) (hp : p ∈ A) : e ≠ p.1 ∧ (i = p.2 → Disjoint e p.1) := by
      refine ⟨fun eq => hn (mem_image.mpr ⟨p, hp, eq.symm⟩), fun eq => disjoint_left.mpr ?_⟩
      intro x hx hxp
      exact hf x hx (mem_union_right _ (mem_pc.mpr ⟨p, hp, hxp, eq.symm⟩))
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact (hpq rfl).elim
    · exact hnew q hq
    · exact ⟨(hnew p hp).1.symm, fun eq => ((hnew p hp).2 eq.symm).symm⟩
    · exact hA.2 p hp q hq hpq

private lemma used_sub {M : S} {c : Paint M 7} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

private lemma erase_free {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) :
    p.2 ∉ used c (A.erase p) x := by
  intro hi
  rcases mem_union.mp hi with ht | ha
  · obtain ⟨T, hTx, hT⟩ := mem_tc.mp ht
    exact disjoint_left.mp ((hA.1 p hp).2 T hT) hTx hx
  · obtain ⟨q, hq, hqx, hqi⟩ := mem_pc.mp ha
    obtain ⟨hn, hq⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hq p hp hn).2 hqi) hqx hx

private lemma erase_card_inc {A : Assign} {p : Entry} (hp : p ∈ A) (x : V) :
    ac (A.erase p) x + (if x ∈ p.1 then 1 else 0) = ac A x := by
  change ((A.erase p).filter _).card + _ = _
  rw [filter_erase]
  split_ifs with hx
  · have h := card_erase_add_one (mem_filter.mpr ⟨hp, hx⟩ : p ∈ ai A x)
    exact h
  · change ((ai A x).erase p).card + 0 = (ai A x).card
    rw [erase_eq_of_notMem (show p ∉ ai A x by simp [ai, hx]), add_zero]

private lemma insert_card_inc {A : Assign} {p : Entry} (hp : p ∉ A) (x : V) :
    ac (insert p A) x = ac A x + (if x ∈ p.1 then 1 else 0) := by
  unfold ac ai
  rw [filter_insert]
  split_ifs with hx
  · rw [card_insert_of_notMem (fun h => hp (mem_filter.mp h).1)]
  · rw [add_zero]

private lemma ends {e : B} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x,y} := by
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, by ext z; simp [or_comm]⟩

private lemma pair_comm (x y : V) : ({x,y} : B) = {y,x} := by
  ext z; simp [or_comm]

private def nb (E : S) (x : V) : B := univ.filter fun y => ({x,y} : B) ∈ E

private lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x,y} : B) ∈ E := by
  simp [nb]

private lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
    (nb E x).card = PairDegree E x := by
  refine card_bij (fun y _ => ({x,y} : B)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z _ heq
    have hyn : y ≠ x := by
      intro h; subst y
      simpa using h2 _ (mem_nb.mp hy)
    have hyz : y ∈ ({x,z} : B) := heq ▸ (by simp : y ∈ ({x,y} : B))
    exact (show y = x ∨ y = z by simpa using hyz).resolve_left hyn
  · intro e he
    obtain ⟨y, _, hy⟩ := ends (h2 e (mem_filter.mp he).1) (mem_filter.mp he).2
    exact ⟨y, mem_nb.mpr (hy ▸ (mem_filter.mp he).1), hy.symm⟩

private lemma not_self_nb {M : S} (x : V) : x ∉ nb (Pairs M) x := by
  intro h
  have := (mem_filter.mp (mem_nb.mp h)).2
  simp at this

private lemma mem_pair_ne {M : S} {x y : V} (h : ({x,y} : B) ∈ Pairs M) : x ≠ y := by
  intro he
  subst y
  exact not_self_nb x (mem_nb.mpr h)

private lemma pair2 {M : S} {e : B} (h : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp h).2

private lemma Ldegree {L M : S} (hC : Core L M) (x : V) : pd L x + 2 * td M x = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L (Core.size hC) (Core.linear hC) (Core.cover hC) x
  have ht : ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ x ∈ b), (a.card - 1) =
      2 * td M x := by
    change _ = 2 * ((Triples M).filter fun b => x ∈ b).card
    have hTm : Triples M = Triples L := Core.triples hC
    rw [hTm, show (Triples L).filter (fun b => x ∈ b) =
      L.filter (fun b => 3 ≤ b.card ∧ x ∈ b) by ext b; simp [Triples, and_assoc]]
    rw [← mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    have := (mem_filter.mp ha).2.1
    have := (Core.maxSize hC) a (mem_filter.mp ha).1
    omega
  rw [ht] at h
  change ((Pairs L).filter fun b => x ∈ b).card + 2 * td M x = 11
  simpa only [Pairs, filter_filter, and_assoc] using h

private lemma d_bound {L M : S} (hC : Core L M) (x : V) : pd M x + 2 * td M x ≤ 11 := by
  have hh := Ldegree hC x
  have hd : pd M x ≤ pd L x := card_le_card
    (filter_subset_filter _ (filter_subset_filter _ (Core.subset hC)))
  omega

private lemma swap_counts {A : Assign} {x y z : V} {i : I}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : (({y,z} : B),i) ∈ A) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    D.card = A.card ∧ ac D x = ac A x + 1 ∧ ac D z + 1 = ac A z ∧
      ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
  let p : Entry := ({y,z},i)
  let q : Entry := ({x,y},i)
  have hq : q ∉ A.erase p := fun h => hf (mem_image.mpr ⟨q, mem_of_mem_erase h, rfl⟩)
  change (insert q (A.erase p)).card = _ ∧ _ ∧ _ ∧ _
  refine ⟨by rw [card_insert_of_notMem hq, card_erase_add_one hp], ?_, ?_, ?_⟩
  · have h := erase_card_inc hp x
    rw [insert_card_inc hq]
    simp [hxy, hxz] at h
    simpa [q, hxy, h]
  · have h := erase_card_inc hp z
    rw [insert_card_inc hq]
    simpa [p, q, hxz.symm, hyz.symm] using h
  · intro w hwx hwz
    rw [insert_card_inc hq]
    simpa [p, q, hwx, hwz] using erase_card_inc hp w

private lemma swap_valid {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hp : (({y,z} : B),i) ∈ A) (hn : i ∉ used c A x)
    (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    Valid c (insert (({x,y} : B),i) (A.erase (({y,z} : B),i))) := by
  refine valid_ins (valid_sub hA (erase_subset _ _)) he
    (fun h => hf (image_subset_image (erase_subset _ _) h)) ?_
  intro w hw
  rcases (show w = x ∨ w = y by simpa using hw) with hwx | hwy
  · subst w
    exact fun h => hn (used_sub (erase_subset (({y,z} : B),i) A) x h)
  · subst w
    exact erase_free hA hp (by simp)


private def remaining (M : S) (A : Assign) := Pairs M \ A.image Prod.fst

private lemma residual_split {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
    PairDegree (remaining M A) x + ac A x = pd M x := by
  let F := (Pairs M).filter fun e => x ∈ e
  have he : F ∩ A.image Prod.fst = (ai A x).image Prod.fst := by
    ext e
    constructor
    · rintro h
      obtain ⟨hF,himg⟩ := mem_inter.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp himg
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(mem_filter.mp hF).2⟩,rfl⟩
    · rintro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have ⟨ha,hxp⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(hA.1 p ha).1,hxp⟩,mem_image.mpr ⟨p,ha,rfl⟩⟩
  have hc : (F ∩ A.image Prod.fst).card = ac A x := by
    rw [he]
    exact (card_image_of_injOn (by
      intro p hp q hq heq
      by_contra hne
      exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).1 heq)).trans rfl
  have hres : F \ A.image Prod.fst = (remaining M A).filter (fun e => x ∈ e) := by
    ext e
    simp only [F, remaining, mem_sdiff, mem_filter]
    tauto
  have h := card_sdiff_add_card_inter F (A.image Prod.fst)
  rw [hc, hres] at h
  exact h


private abbrev rd (M : S) (A : Assign) (x : V) := PairDegree (remaining M A) x

private def weight (M : S) (A : Assign) (x : V) := 49 - rd M A x ^ 2
private def score (M : S) (A : Assign) := ∑ x : V, weight M A x

private lemma best {M : S} (c : Paint M 7) :
    ∃ A, Valid c A ∧ (∀ D, Valid c D → score M D ≤ score M A) ∧
      (∀ D, Valid c D → score M D = score M A → D.card ≤ A.card) := by
  classical
  let cand := ((Pairs M).product (univ : Finset I)).powerset.filter (Valid c)
  have hm (A : Assign) : A ∈ cand ↔ Valid c A := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
    exact fun p hp => mem_product.mpr ⟨(h.1 p hp).1, mem_univ _⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image cand (score M) ⟨∅, (hm _).mpr (by simp [Valid])⟩
  let wins := cand.filter fun A => score M A = score M D
  obtain ⟨A, hA, hcard⟩ := exists_max_image wins card ⟨D, mem_filter.mpr ⟨hD,rfl⟩⟩
  have ha := (mem_filter.mp hA).2
  exact ⟨A, (hm _).mp (mem_filter.mp hA).1,
    fun E hE => ha ▸ hmax E ((hm _).mpr hE),
    fun E hE hs => hcard E (mem_filter.mpr ⟨(hm _).mpr hE, hs.trans ha⟩)⟩

private lemma no_add {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmax : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    (used c A x ∪ used c A y) = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra hi
  let p : Entry := ({x,y},i)
  have hp : p ∉ A := fun h => hf (mem_image.mpr ⟨p, h, rfl⟩)
  have hv : Valid c (insert p A) := valid_ins hA he hf (by
    intro z hz hj
    rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
    · exact hi (mem_union_left _ hj)
    · exact hi (mem_union_right _ hj))
  have hle : score M A ≤ score M (insert p A) := by
    apply sum_le_sum
    intro z _
    have h₁ := residual_split hA z
    have h₂ := residual_split hv z
    have h₃ := insert_card_inc hp z
    have hle : rd M (insert p A) z ≤ rd M A z := by
      change rd M A z + ac A z = pd M z at h₁
      change rd M (insert p A) z + ac (insert p A) z = pd M z at h₂
      omega
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_left hle 2) _
  have hn := hcard _ hv (le_antisymm (hmax _ hv) hle)
  rw [card_insert_of_notMem hp] at hn
  omega

private lemma no_add_gt {M : S} {c : Paint M 7} {A : Assign}
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    7 ≤ (used c A x).card + (used c A y).card := by
  have := card_union_le (used c A x) (used c A y)
  rw [hfull x y he hf, card_univ, Fintype.card_fin] at this
  exact this


private lemma score_swap {M : S} {A D : Assign} {x z : V} (hxz : x ≠ z)
    (hs : ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) :
    score M D + weight M A x + weight M A z =
      score M A + weight M D x + weight M D z := by
  let R := ((univ : B).erase x).erase z
  have hz : z ∈ (univ : B).erase x := mem_erase.mpr ⟨hxz.symm, mem_univ _⟩
  have split (C : Assign) : (∑ v ∈ R, weight M C v) + weight M C z + weight M C x = score M C := by
    unfold score
    rw [show (∑ v ∈ R, weight M C v) + weight M C z = ∑ v ∈ (univ : B).erase x, weight M C v
      from sum_erase_add _ _ hz, sum_erase_add _ _ (mem_univ x)]
  have he : ∑ v ∈ R, weight M D v = ∑ v ∈ R, weight M A v := by
    apply sum_congr rfl
    intro w hw
    simp [weight, hs w (mem_erase.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1]
  have h₁ := split A
  have h₂ := split D
  omega

private lemma sum_group_colors {α : Type*} (K : Finset α) (F : Finset I)
    (g : α → I) (w : α → ℕ) :
    ∑ i ∈ F, ∑ a ∈ K.filter (fun a => g a = i), w a =
      ∑ a ∈ K.filter (fun a => g a ∈ F), w a := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [eq_comm (a := g a)]
  rw [sum_ite_eq']

/-- Two triples per color can account for at most two neighbors plus their internal pairs. -/
private lemma color_count {L M : S} {A : Assign} {c : Paint M 7} (hC : Core L M)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    (Y : B) (hY : Y.card ≤ 7) (F : Finset I)
    (hcover : ∀ y ∈ Y, ∀ i ∈ F, i ∈ used c A y) :
    Y.card * F.card ≤ 2 * F.card + Y.card.choose 2 +
      ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card := by
  let T := (Triples M).attach
  let f (a : ↑(Triples M)) := (a.1 ∩ Y).card.choose 2
  let w (p : Entry) := (p.1 ∩ Y).card
  have hc (i : I) (hi : i ∈ F) : Y.card ≤
      2 + (∑ a ∈ T.filter (fun a => c a = i), f a) +
        ∑ p ∈ A.filter (fun p => p.2 = i), w p := by
    have hy : Y ⊆ ((T.filter fun a => c a = i).biUnion fun a => a.1 ∩ Y) ∪
        ((A.filter fun p => p.2 = i).biUnion fun p => p.1 ∩ Y) := by
      intro y hy
      rcases mem_union.mp (hcover y hy i hi) with h | h
      · obtain ⟨a, ha, hci⟩ := mem_tc.mp h
        exact mem_union_left _ (mem_biUnion.mpr
          ⟨a, mem_filter.mpr ⟨mem_attach _ _, hci⟩, mem_inter.mpr ⟨ha, hy⟩⟩)
      · obtain ⟨p, hp, hyp, hci⟩ := mem_pc.mp h
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_filter.mpr ⟨hp, hci⟩, mem_inter.mpr ⟨hyp, hy⟩⟩)
    have hbound :=
      (card_le_card hy).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_biUnion_le) (card_biUnion_le)))
    have ht : ∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card ≤
        2 + ∑ a ∈ T.filter (fun a => c a = i), f a := by
      calc
        _ ≤ ∑ a ∈ T.filter (fun a => c a = i), (1 + f a) := by
          apply sum_le_sum
          intro a ha
          have h := card_le_card (inter_subset_right : a.1 ∩ Y ⊆ Y)
          have h := h.trans hY
          unfold f
          interval_cases (a.1 ∩ Y).card <;> decide
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          exact Nat.add_le_add_right (hpaired i) _
    change Y.card ≤ (∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 = i), w p at hbound
    omega
  have sum := sum_le_sum hc
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, sum_group_colors, sum_group_colors] at sum
  have hlin : Linear (Triples M) := fun a ha b hb hn =>
    (Core.linear hC) a ((Core.subset hC) (mem_filter.mp ha).1) b ((Core.subset hC) (mem_filter.mp hb).1) hn
  have hmass := E19H4R1Analytic.sum_choose_two_inter_le hlin Y
  have hmass' : ∑ a ∈ T.filter (fun a => c a ∈ F), f a ≤ Y.card.choose 2 := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun a => c a ∈ F) T) (fun a _ _ => Nat.zero_le (f a))
    have heq : ∑ a ∈ T, f a = ∑ a ∈ Triples M, (a ∩ Y).card.choose 2 := by
      unfold T f
      exact sum_attach (Triples M) (fun a : B => (a ∩ Y).card.choose 2)
    exact hsub.trans (heq.symm ▸ hmass)
  change F.card * Y.card ≤ F.card * 2 + _ + _ at sum
  rw [Nat.mul_comm F.card Y.card, Nat.mul_comm F.card 2] at sum
  exact sum.trans (by dsimp [w]; omega)

private lemma sum_inter_incidences {α : Type*} (P : Finset α) (Y : B) (f : α → B) :
    ∑ p ∈ P, (f p ∩ Y).card = ∑ y ∈ Y, (P.filter fun p => y ∈ f p).card := by
  simp only [card_filter]
  have heq (p : α) : (f p ∩ Y).card = ∑ y ∈ Y, if y ∈ f p then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext y; simp [and_comm]
  simp only [heq, sum_comm (s := P) (t := Y)]

private lemma cross_count {E : S} (Y Z : B) :
    ∑ z ∈ Z, ((nb E z) ∩ Y).card =
      ∑ y ∈ Y, ((nb E y) ∩ Z).card := by
  rw [sum_inter_incidences]
  apply sum_congr rfl
  intro y _
  congr 1
  ext z
  simp [mem_nb, pair_comm y z, and_comm]

/-- An uncovered degree-five point would force five distinct singly covered points outside its neighborhood. Their cross pairs exceed the local degree budget. -/
private def classes (A : Assign) (i : I) : S := (A.filter fun p => p.2 = i).image Prod.fst

private lemma class_mem {A : Assign} {i : I} {e : B} : e ∈ classes A i ↔ (e,i) ∈ A := by
  constructor
  · intro he
    obtain ⟨⟨a,j⟩,hp,hpe⟩ := mem_image.mp he
    have hpi := (mem_filter.mp hp).2
    cases hpe
    cases hpi
    exact (mem_filter.mp hp).1
  · intro h
    exact mem_image.mpr ⟨(e,i),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

private lemma absorbed_eq (A : Assign) : (univ : Finset I).biUnion (classes A) = A.image Prod.fst := by
  ext e
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact mem_image.mpr ⟨(e,i),class_mem.mp hi,rfl⟩
  · intro h
    obtain ⟨⟨a,i⟩,ha,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨i,mem_univ _,class_mem.mpr ha⟩

private lemma load_bound {L M : S} (_hC : Core L M) (hload : ∀ x, pd M x + td M x ≤ 8)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A) (x : V) :
    (used c A x).card + rd M A x ≤ 8 := by
  rw [used_card hc hA]
  have h₁ := residual_split hA x
  have h₃ := hload x
  change rd M A x + ac A x = pd M x at h₁
  omega

private lemma edge_bound {L M : S} (hC : Core L M) (hload : ∀ x, pd M x + td M x ≤ 8)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A)
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ remaining M A) : rd M A x + rd M A y ≤ 9 := by
  obtain ⟨hp,hf⟩ := mem_sdiff.mp he
  have := no_add_gt hfull hp hf
  have := load_bound hC hload hc hA x
  have := load_bound hC hload hc hA y
  omega

private lemma swap_residual {M : S} {c : Paint M 7} {A D : Assign}
    (hA : Valid c A) (hD : Valid c D) {x z : V}
    (hx : ac D x = ac A x + 1) (hz : ac D z + 1 = ac A z)
    (hr : ∀ w, w ≠ x → w ≠ z → ac D w = ac A w) :
    rd M D x + 1 = rd M A x ∧ rd M D z = rd M A z + 1 ∧
      ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w := by
  have hs (w : V) (hw : Valid c D) : rd M D w + ac D w = rd M A w + ac A w :=
    (residual_split hw w).trans (residual_split hA w).symm
  refine ⟨?_,?_,?_⟩
  · have := hs x hD
    omega
  · have := hs z hD
    omega
  · intro w hwx hwz
    have := hr w hwx hwz
    have := hs w hD
    omega

private lemma score_transfer {M : S} {c : Paint M 7} {A D : Assign}
    (h7 : ∀ w, pd M w ≤ 7) (hA : Valid c A) (hD : Valid c D) {x z : V}
    (hxz : x ≠ z) (hx : rd M D x + 1 = rd M A x)
    (hz : rd M D z = rd M A z + 1)
    (hr : ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) :
    (score M D ≤ score M A → rd M A x ≤ rd M A z + 1) ∧
      (rd M A x = rd M A z + 1 → score M D = score M A) := by
  have hcap (G : Assign) (hG : Valid c G) (w : V) : rd M G w ^ 2 ≤ 49 := by
    have h : rd M G w + ac G w = pd M w := residual_split hG w
    exact Nat.pow_le_pow_left (show rd M G w ≤ 7 by have := h7 w; omega) _
  have h := score_swap (M := M) hxz hr
  simp only [weight] at h
  have h₁ := hcap A hA x
  have h₂ := hcap A hA z
  have h₃ := hcap D hD x
  have h₄ := hcap D hD z
  have ha : rd M A x ^ 2 = rd M D x ^ 2 + 2 * rd M D x + 1 := by rw [← hx]; ring
  have hb : rd M D z ^ 2 = rd M A z ^ 2 + 2 * rd M A z + 1 := by rw [hz]; ring
  exact ⟨by omega, by omega⟩

set_option maxHeartbeats 1600000 in
private lemma degree_five_bound {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    (hload : ∀ x, pd M x + td M x ≤ 8)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 5 := by
  by_contra! hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hYlo : 6 ≤ Y.card := by omega
  have hYhi : Y.card ≤ 7 := by
    have h : rd M A x + ac A x = pd M x := residual_split hA x
    have := h7 x
    omega
  have hxY : x ∉ Y := fun hx => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hx)).1)
  have hF : 5 ≤ F.card := by
    have hloadx := load_bound hC hload hc hA x
    rw [show F.card = 7 - (used c A x).card by
      simp [F, card_sdiff_of_subset (subset_univ _)]]
    omega
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨hp,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have heq := no_add hA hm hcard hp hf
    have hi' : i ∈ used c A x ∪ used c A y := by rw [heq]; exact mem_univ _
    exact (mem_union.mp hi').resolve_left (hFx i hi)
  have hstep (y z : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F)
      (hp : (({y,z} : B),i) ∈ A) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have hxy := mem_pair_ne he
    have hyz := mem_pair_ne (hA.1 _ hp).1
    have hxz : x ≠ z := by
      intro h
      exact hFx i hi (mem_union_right _ (mem_pc.mpr ⟨_,hp,by simp [h],rfl⟩))
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hp (hFx i hi) he hf
    obtain ⟨hDcard,hDx,hDz,hrest⟩ := swap_counts hxy hxz hyz hp hf
    obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h7 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    refine ⟨hxz.symm, ?_, hdeg, fun heq => ⟨D, hD, ht.2 heq, hDcard, hzD, hrD, ?_⟩⟩
    · intro hz
      have := edge_bound hC hload hc hA (fun _ _ => no_add hA hm hcard) (mem_nb.mp hz)
      omega
    · intro w hw
      obtain ⟨hwM,hwF⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨hwM, ?_⟩
      intro hwD
      obtain ⟨p,hpD,hpeq⟩ := mem_image.mp hwD
      rcases mem_insert.mp hpD with rfl | hrem
      · change ({x,y} : B) = {z,w} at hpeq
        have : z ∈ ({x,y} : B) := hpeq.symm ▸ (by simp : z ∈ ({z,w} : B))
        exact (show z = x ∨ z = y by simpa using this).elim hxz.symm hyz.symm
      · exact hwF (mem_image.mpr ⟨p,mem_of_mem_erase hrem,hpeq⟩)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hends (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∉ Y, z ≠ x ∧ p.1 = {y,z} ∧ rd M A x ≤ rd M A z + 1 := by
    obtain ⟨ha,hi,y,hy⟩ := mem_filter.mp hp
    obtain ⟨hye,hyY⟩ := mem_inter.mp hy
    obtain ⟨z,_,he⟩ := ends (pair2 (hA.1 p ha).1) hye
    have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← he] using ha
    obtain ⟨hzx,hzY,hdeg,_⟩ := hstep y z hyY p.2 hi hp'
    exact ⟨y,hyY,z,hzY,hzx,he,hdeg⟩
  let Z := P.biUnion fun p => p.1 \ Y
  have hZinfo (z : V) (hz : z ∈ Z) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,w,_,_,he,_⟩ := hends p hp
    have hz' := (mem_sdiff.mp hzp).1
    rw [he] at hz'
    have hzw := (show z = y ∨ z = w by simpa using hz').resolve_left
      (fun h => (mem_sdiff.mp hzp).2 (h ▸ hy))
    subst w
    obtain ⟨ha,hi,_⟩ := mem_filter.mp hp
    exact hstep y z hy p.2 hi (by simpa [← he] using ha)
  have hr (p : Entry) (hp : p ∈ P) :
      (p.1 ∩ Y).card = 1 ∧ (p.1 \ Y).card = 1 := by
    obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p hp
    have h₁ : p.1 ∩ Y = {y} := by ext v; simp [he, hy, hz]
    have h₂ : p.1 \ Y = {z} := by
      ext v
      simp only [he, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h, hn⟩
        · exact (hn hy).elim
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, hz⟩
    simp [h₁,h₂]
  have hsumP : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∈ F),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        apply sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by rw [sum_congr rfl (fun p hp => (hr p hp).1)]; simp
  have hP : 5 ≤ P.card := by
    have hcnt := color_count hC hpaired Y hYhi F hcover
    rw [hsumP] at hcnt
    rcases (show Y.card = 6 ∨ Y.card = 7 by omega) with he | he
    · rw [he, show Nat.choose 6 2 = 15 by decide] at hcnt
      omega
    · rw [he, show Nat.choose 7 2 = 21 by decide] at hcnt
      have hloadx := load_bound hC hload hc hA x
      have heF : F.card = 7 - (used c A x).card := by
        simp [F, card_sdiff_of_subset (subset_univ _)]
      omega
  have hPcap : P.card ≤ 2 * Z.card := by
    have hsum : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
      rw [← sum_inter_incidences P Z Prod.fst]
      rw [show (∑ p ∈ P, (p.1 ∩ Z).card) = ∑ _p ∈ P, 1 from ?_]
      · simp
      apply sum_congr rfl
      intro p hp
      have heq : p.1 ∩ Z = p.1 \ Y := by
        ext z
        constructor
        · intro h
          exact mem_sdiff.mpr ⟨(mem_inter.mp h).1, (hZinfo z (mem_inter.mp h).2).2.1⟩
        · intro h
          exact mem_inter.mpr ⟨(mem_sdiff.mp h).1, mem_biUnion.mpr ⟨p,hp,h⟩⟩
      rw [heq]
      exact (hr p hp).2
    rw [hsum, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hres : rd M A z + ac A z = pd M z := residual_split hA z
    have hdeg := (hZinfo z hz).2.2.1
    have := h7 z
    omega
  have hZlo : 3 ≤ Z.card := by omega
  have hZno (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) : ({z,w} : B) ∉ remaining M A := by
    intro he
    have hn := mem_pair_ne (mem_sdiff.mp he).1
    have hzo := hZinfo z hz
    have hwo := hZinfo w hw
    by_cases hzd : rd M A x = rd M A z + 1
    · obtain ⟨D,hD,hscore,hDc,hDz,hrest,hkeep⟩ := hzo.2.2.2 hzd
      have hm' (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hscore.symm ▸ hm E hE
      have hc' (E : Assign) (hE : Valid c E) (hs : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (hs.trans hscore)
      have hb := edge_bound hC hload hc hD (fun _ _ => no_add hD hm' hc') (hkeep w he)
      have hwD := hrest w hwo.1 hn.symm
      have := hwo.2.2.1
      omega
    · have hb := edge_bound hC hload hc hA (fun _ _ => no_add hA hm hcard) he
      have := hzo.2.2.1
      have := hwo.2.2.1
      omega
  have hYZ : Disjoint Y Z := disjoint_left.mpr fun z hy hz => (hZinfo z hz).2.1 hy
  have hxYZ : x ∉ Y ∪ Z := fun hx => (mem_union.mp hx).elim hxY
    (fun hz => (hZinfo x hz).1 rfl)
  let O := (univ : B) \ insert x (Y ∪ Z)
  have hO : O.card ≤ 2 := by
    have hsize : (insert x (Y ∪ Z)).card + O.card = 12 := by
      dsimp [O]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have h := card_le_univ (insert x (Y ∪ Z))
      rw [Fintype.card_fin] at h
      omega
    rw [card_insert_of_notMem hxYZ, card_union_of_disjoint hYZ] at hsize
    omega
  have hrYZ : 3 * Z.card ≤ ∑ z ∈ Z, ((nb (remaining M A) z) ∩ Y).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    let R := nb (remaining M A) z
    have hR : R.card = rd M A z := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) z
    have hsub : R \ Y ⊆ O := by
      intro w hw
      obtain ⟨hwR,hwY⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hh
      rcases mem_insert.mp hh with rfl | hwYZ
      · have he := mem_nb.mp hwR
        rw [pair_comm] at he
        exact (hZinfo z hz).2.1 (mem_nb.mpr he)
      · exact (mem_union.mp hwYZ).elim hwY (fun hwZ => hZno z w hz hwZ (mem_nb.mp hwR))
    have h₁ := (card_le_card hsub).trans hO
    have h₂ := card_sdiff_add_card_inter R Y
    have h₃ := (hZinfo z hz).2.2.1
    change 3 ≤ (R ∩ Y).card
    omega
  have hpair_cross : P.card ≤
      ∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card) := by
    let G := Y.biUnion fun y => (((nb (Pairs M) y) ∩ Z) \ nb (remaining M A) y).image
      (fun z => (y,z))
    have hin (p : P) : ∃ yz ∈ G, p.1.1 = {yz.1,yz.2} := by
      obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p.1 p.2
      have hp := (mem_filter.mp p.2).1
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p.1,p.2,mem_sdiff.mpr ⟨by simp [he],hz⟩⟩
      have hpM := (hA.1 _ hp).1
      rw [he] at hpM
      have hnot : z ∉ nb (remaining M A) y := fun hh =>
        (mem_sdiff.mp (mem_nb.mp hh)).2 (mem_image.mpr ⟨p.1,hp,he⟩)
      exact ⟨(y,z),mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_nb.mpr hpM,hzZ⟩,hnot⟩,rfl⟩⟩,he⟩
    let f : P → G := fun p => ⟨(hin p).choose,(hin p).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      by_contra hn
      have hval : (hin p).choose = (hin q).choose := congrArg Subtype.val he
      exact (hA.2 _ (mem_filter.mp p.2).1 _ (mem_filter.mp q.2).1 hn).1
        ((hin p).choose_spec.2.trans (hval.symm ▸ (hin q).choose_spec.2.symm))
    have hcard : P.card ≤ G.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    refine hcard.trans ?_
    refine card_biUnion_le.trans (sum_le_sum (fun y _ => ?_))
    refine card_image_le.trans (le_of_eq ?_)
    have hs : (nb (remaining M A) y) ∩ Z ⊆ (nb (Pairs M) y) ∩ Z := fun z hz =>
      mem_inter.mpr ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩
    rw [← card_sdiff_of_subset hs]
    congr 1
    ext z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hpair_sum : P.card + (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) ≤
      ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
    have hle (y : V) : ((nb (remaining M A) y) ∩ Z).card ≤ ((nb (Pairs M) y) ∩ Z).card :=
      card_le_card (fun z hz => mem_inter.mpr
        ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩)
    have heq (y : V) : ((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card +
        ((nb (remaining M A) y) ∩ Z).card = ((nb (Pairs M) y) ∩ Z).card :=
      Nat.sub_add_cancel (hle y)
    calc
      _ ≤ (∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card)) +
          (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) := Nat.add_le_add_right hpair_cross _
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl (fun y _ => heq y)
  rw [← cross_count Y Z] at hpair_sum
  have hyb (y : V) (hy : y ∈ Y) : 1 + ((nb (Pairs M) y) ∩ Z).card + 2 * td M y ≤ 11 := by
    let R := nb (Pairs M) y
    have hs : insert x (R ∩ Z) ⊆ R := by
      refine insert_subset_iff.mpr ⟨mem_nb.mpr ?_, inter_subset_left⟩
      rw [pair_comm]
      exact (mem_sdiff.mp (mem_nb.mp hy)).1
    have h := card_le_card hs
    rw [card_insert_of_notMem (fun hz => hxYZ (mem_union_right _ (mem_inter.mp hz).2)),
      nb_card (fun _ => pair2)] at h
    have := d_bound hC y
    change _ ≤ pd M y at h
    change 1 + (R ∩ Z).card + 2 * td M y ≤ 11
    omega
  have hu' (y : V) (hy : y ∈ Y) :
      5 ≤ td M y + ((A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1).card := by
    let Ay := (A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1
    have hs : F ⊆ tc c y ∪ Ay.image Prod.snd := by
      intro i hi
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨p,hp,hyp,hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpi.symm ▸ hi⟩, hyp⟩, hpi⟩)
    have ht : (tc c y).card ≤ td M y := by
      have := card_image_le (s := ti (M := M) y) (f := c)
      rwa [ti_card] at this
    exact hF.trans ((card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add ht card_image_le)))
  have hub := sum_le_sum hu'
  rw [sum_add_distrib, sum_const, smul_eq_mul,
    ← sum_inter_incidences (A.filter fun p => p.2 ∈ F) Y Prod.fst, hsumP] at hub
  have hbb := sum_le_sum hyb
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum,
    smul_eq_mul, smul_eq_mul] at hbb
  omega

/-- A paired seven-color palette yields a seed when the pair degree is at most seven
and the combined pair and triple degree is at most eight. -/
theorem certificate_of_paired_seven_small_load {L M : S} (hC : Core L M)
    (h7 : ∀ x, pd M x ≤ 7) (hload : ∀ x, pd M x + td M x ≤ 8)
    (c : Paint M 7) (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2) :
    ∃ N : Fin 7 → S, Seed M c N := by
  obtain ⟨A,hA,hm,hcard⟩ := best c
  refine ⟨classes A,Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he
    exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf)
      (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he
    exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn
    apply disjoint_left.mpr
    intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj)
      (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]
    exact degree_five_bound hC h7 hload hc hpaired hA hm hcard x
  · intro W hW hn
    obtain ⟨x,hx⟩ := hn
    refine ⟨x,hx,?_⟩
    change W ⊆ (univ.filter fun v => PairDegree (Pairs M \
      (univ : Finset I).biUnion (classes A)) v = 5) at hW
    change (((Pairs M \ (univ : Finset I).biUnion (classes A)).filter fun e =>
      7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5))).filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
    rw [absorbed_eq] at hW ⊢
    have hem : ((remaining M A).filter (fun e =>
        7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5)))).filter
        (fun e => x ∈ e ∧ e ⊆ W) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨⟨heR,heload⟩,_,heW⟩ := (mem_filter.mp he).imp mem_filter.mp id
      obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (pair2 (mem_sdiff.mp heR).1)
      have hu : rd M A u = 5 := (mem_filter.mp (hW (heW (by simp)))).2
      have hv : rd M A v = 5 := (mem_filter.mp (hW (heW (by simp)))).2
      have hsu : rd M A u + ac A u = pd M u := residual_split hA u
      have hsv : rd M A v + ac A v = pd M v := residual_split hA v
      have hbu := load_bound hC hload hc hA u
      have hbv := load_bound hC hload hc hA v
      rw [used_card hc hA, hu] at hbu
      rw [used_card hc hA, hv] at hbv
      rw [sum_insert (by simp [huv]),sum_singleton] at heload
      omega
    dsimp only [remaining] at hem
    rw [hem,card_empty]
    decide

private lemma load_bound_nine {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A) (x : V) :
    (used c A x).card + rd M A x ≤ 9 := by
  rw [used_card hc hA]
  have h₁ := residual_split hA x
  have h₂ := d_bound hC x
  have h₃ := h7 x
  change rd M A x + ac A x = pd M x at h₁
  omega

private lemma edge_bound_nine {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A)
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ remaining M A) : rd M A x + rd M A y ≤ 11 := by
  obtain ⟨hp,hf⟩ := mem_sdiff.mp he
  have := no_add_gt hfull hp hf
  have := load_bound_nine hC h7 hc hA x
  have := load_bound_nine hC h7 hc hA y
  omega

set_option maxHeartbeats 1600000 in
private lemma degree_six_bound {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 6 := by
  by_contra! hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hYlo : 7 ≤ Y.card := by omega
  have hYhi : Y.card ≤ 7 := by
    have h : rd M A x + ac A x = pd M x := residual_split hA x
    have := h7 x
    omega
  have hxY : x ∉ Y := fun hx => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hx)).1)
  have hF : 5 ≤ F.card := by
    have hloadx := load_bound_nine hC h7 hc hA x
    rw [show F.card = 7 - (used c A x).card by
      simp [F, card_sdiff_of_subset (subset_univ _)]]
    omega
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨hp,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have heq := no_add hA hm hcard hp hf
    have hi' : i ∈ used c A x ∪ used c A y := by rw [heq]; exact mem_univ _
    exact (mem_union.mp hi').resolve_left (hFx i hi)
  have hstep (y z : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F)
      (hp : (({y,z} : B),i) ∈ A) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have hxy := mem_pair_ne he
    have hyz := mem_pair_ne (hA.1 _ hp).1
    have hxz : x ≠ z := by
      intro h
      exact hFx i hi (mem_union_right _ (mem_pc.mpr ⟨_,hp,by simp [h],rfl⟩))
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hp (hFx i hi) he hf
    obtain ⟨hDcard,hDx,hDz,hrest⟩ := swap_counts hxy hxz hyz hp hf
    obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h7 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    refine ⟨hxz.symm, ?_, hdeg, fun heq => ⟨D, hD, ht.2 heq, hDcard, hzD, hrD, ?_⟩⟩
    · intro hz
      have := edge_bound_nine hC h7 hc hA (fun _ _ => no_add hA hm hcard) (mem_nb.mp hz)
      omega
    · intro w hw
      obtain ⟨hwM,hwF⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨hwM, ?_⟩
      intro hwD
      obtain ⟨p,hpD,hpeq⟩ := mem_image.mp hwD
      rcases mem_insert.mp hpD with rfl | hrem
      · change ({x,y} : B) = {z,w} at hpeq
        have : z ∈ ({x,y} : B) := hpeq.symm ▸ (by simp : z ∈ ({z,w} : B))
        exact (show z = x ∨ z = y by simpa using this).elim hxz.symm hyz.symm
      · exact hwF (mem_image.mpr ⟨p,mem_of_mem_erase hrem,hpeq⟩)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hends (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∉ Y, z ≠ x ∧ p.1 = {y,z} ∧ rd M A x ≤ rd M A z + 1 := by
    obtain ⟨ha,hi,y,hy⟩ := mem_filter.mp hp
    obtain ⟨hye,hyY⟩ := mem_inter.mp hy
    obtain ⟨z,_,he⟩ := ends (pair2 (hA.1 p ha).1) hye
    have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← he] using ha
    obtain ⟨hzx,hzY,hdeg,_⟩ := hstep y z hyY p.2 hi hp'
    exact ⟨y,hyY,z,hzY,hzx,he,hdeg⟩
  let Z := P.biUnion fun p => p.1 \ Y
  have hZinfo (z : V) (hz : z ∈ Z) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,w,_,_,he,_⟩ := hends p hp
    have hz' := (mem_sdiff.mp hzp).1
    rw [he] at hz'
    have hzw := (show z = y ∨ z = w by simpa using hz').resolve_left
      (fun h => (mem_sdiff.mp hzp).2 (h ▸ hy))
    subst w
    obtain ⟨ha,hi,_⟩ := mem_filter.mp hp
    exact hstep y z hy p.2 hi (by simpa [← he] using ha)
  have hr (p : Entry) (hp : p ∈ P) :
      (p.1 ∩ Y).card = 1 ∧ (p.1 \ Y).card = 1 := by
    obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p hp
    have h₁ : p.1 ∩ Y = {y} := by ext v; simp [he, hy, hz]
    have h₂ : p.1 \ Y = {z} := by
      ext v
      simp only [he, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h, hn⟩
        · exact (hn hy).elim
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, hz⟩
    simp [h₁,h₂]
  have hsumP : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∈ F),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        apply sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by rw [sum_congr rfl (fun p hp => (hr p hp).1)]; simp
  have hP : 4 ≤ P.card := by
    have hcnt := color_count hC hpaired Y hYhi F hcover
    rw [hsumP, show Y.card = 7 by omega, show Nat.choose 7 2 = 21 by decide] at hcnt
    omega
  have hPcap : P.card ≤ Z.card := by
    have hsum : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
      rw [← sum_inter_incidences P Z Prod.fst]
      rw [show (∑ p ∈ P, (p.1 ∩ Z).card) = ∑ _p ∈ P, 1 from ?_]
      · simp
      apply sum_congr rfl
      intro p hp
      have heq : p.1 ∩ Z = p.1 \ Y := by
        ext z
        constructor
        · intro h
          exact mem_sdiff.mpr ⟨(mem_inter.mp h).1, (hZinfo z (mem_inter.mp h).2).2.1⟩
        · intro h
          exact mem_inter.mpr ⟨(mem_sdiff.mp h).1, mem_biUnion.mpr ⟨p,hp,h⟩⟩
      rw [heq]
      exact (hr p hp).2
    rw [hsum, show Z.card = ∑ _z ∈ Z, 1 by simp]
    apply sum_le_sum
    intro z hz
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hres : rd M A z + ac A z = pd M z := residual_split hA z
    have hdeg := (hZinfo z hz).2.2.1
    have := h7 z
    omega
  have hZlo : 4 ≤ Z.card := by omega
  have hZno (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) : ({z,w} : B) ∉ remaining M A := by
    intro he
    have hb := edge_bound_nine hC h7 hc hA (fun _ _ => no_add hA hm hcard) he
    have hz' := (hZinfo z hz).2.2.1
    have hw' := (hZinfo w hw).2.2.1
    omega
  have hYZ : Disjoint Y Z := disjoint_left.mpr fun z hy hz => (hZinfo z hz).2.1 hy
  have hxYZ : x ∉ Y ∪ Z := fun hx => (mem_union.mp hx).elim hxY
    (fun hz => (hZinfo x hz).1 rfl)
  let O := (univ : B) \ insert x (Y ∪ Z)
  have hO : O.card ≤ 0 := by
    have hsize : (insert x (Y ∪ Z)).card + O.card = 12 := by
      dsimp [O]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have h := card_le_univ (insert x (Y ∪ Z))
      rw [Fintype.card_fin] at h
      omega
    rw [card_insert_of_notMem hxYZ, card_union_of_disjoint hYZ] at hsize
    omega
  have hrYZ : 6 * Z.card ≤ ∑ z ∈ Z, ((nb (remaining M A) z) ∩ Y).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    let R := nb (remaining M A) z
    have hR : R.card = rd M A z := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) z
    have hsub : R \ Y ⊆ O := by
      intro w hw
      obtain ⟨hwR,hwY⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hh
      rcases mem_insert.mp hh with rfl | hwYZ
      · have he := mem_nb.mp hwR
        rw [pair_comm] at he
        exact (hZinfo z hz).2.1 (mem_nb.mpr he)
      · exact (mem_union.mp hwYZ).elim hwY (fun hwZ => hZno z w hz hwZ (mem_nb.mp hwR))
    have h₁ := (card_le_card hsub).trans hO
    have h₂ := card_sdiff_add_card_inter R Y
    have h₃ := (hZinfo z hz).2.2.1
    change 6 ≤ (R ∩ Y).card
    omega
  have hpair_cross : P.card ≤
      ∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card) := by
    let G := Y.biUnion fun y => (((nb (Pairs M) y) ∩ Z) \ nb (remaining M A) y).image
      (fun z => (y,z))
    have hin (p : P) : ∃ yz ∈ G, p.1.1 = {yz.1,yz.2} := by
      obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p.1 p.2
      have hp := (mem_filter.mp p.2).1
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p.1,p.2,mem_sdiff.mpr ⟨by simp [he],hz⟩⟩
      have hpM := (hA.1 _ hp).1
      rw [he] at hpM
      have hnot : z ∉ nb (remaining M A) y := fun hh =>
        (mem_sdiff.mp (mem_nb.mp hh)).2 (mem_image.mpr ⟨p.1,hp,he⟩)
      exact ⟨(y,z),mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_nb.mpr hpM,hzZ⟩,hnot⟩,rfl⟩⟩,he⟩
    let f : P → G := fun p => ⟨(hin p).choose,(hin p).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      by_contra hn
      have hval : (hin p).choose = (hin q).choose := congrArg Subtype.val he
      exact (hA.2 _ (mem_filter.mp p.2).1 _ (mem_filter.mp q.2).1 hn).1
        ((hin p).choose_spec.2.trans (hval.symm ▸ (hin q).choose_spec.2.symm))
    have hcard : P.card ≤ G.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    refine hcard.trans ?_
    refine card_biUnion_le.trans (sum_le_sum (fun y _ => ?_))
    refine card_image_le.trans (le_of_eq ?_)
    have hs : (nb (remaining M A) y) ∩ Z ⊆ (nb (Pairs M) y) ∩ Z := fun z hz =>
      mem_inter.mpr ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩
    rw [← card_sdiff_of_subset hs]
    congr 1
    ext z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hpair_sum : P.card + (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) ≤
      ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
    have hle (y : V) : ((nb (remaining M A) y) ∩ Z).card ≤ ((nb (Pairs M) y) ∩ Z).card :=
      card_le_card (fun z hz => mem_inter.mpr
        ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩)
    have heq (y : V) : ((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card +
        ((nb (remaining M A) y) ∩ Z).card = ((nb (Pairs M) y) ∩ Z).card :=
      Nat.sub_add_cancel (hle y)
    calc
      _ ≤ (∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card)) +
          (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) := Nat.add_le_add_right hpair_cross _
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl (fun y _ => heq y)
  rw [← cross_count Y Z] at hpair_sum
  have hyb (y : V) (hy : y ∈ Y) : 1 + ((nb (Pairs M) y) ∩ Z).card + 2 * td M y ≤ 11 := by
    let R := nb (Pairs M) y
    have hs : insert x (R ∩ Z) ⊆ R := by
      refine insert_subset_iff.mpr ⟨mem_nb.mpr ?_, inter_subset_left⟩
      rw [pair_comm]
      exact (mem_sdiff.mp (mem_nb.mp hy)).1
    have h := card_le_card hs
    rw [card_insert_of_notMem (fun hz => hxYZ (mem_union_right _ (mem_inter.mp hz).2)),
      nb_card (fun _ => pair2)] at h
    have := d_bound hC y
    change _ ≤ pd M y at h
    change 1 + (R ∩ Z).card + 2 * td M y ≤ 11
    omega
  have hu' (y : V) (hy : y ∈ Y) :
      5 ≤ td M y + ((A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1).card := by
    let Ay := (A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1
    have hs : F ⊆ tc c y ∪ Ay.image Prod.snd := by
      intro i hi
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨p,hp,hyp,hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpi.symm ▸ hi⟩, hyp⟩, hpi⟩)
    have ht : (tc c y).card ≤ td M y := by
      have := card_image_le (s := ti (M := M) y) (f := c)
      rwa [ti_card] at this
    exact hF.trans ((card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add ht card_image_le)))
  have hub := sum_le_sum hu'
  rw [sum_add_distrib, sum_const, smul_eq_mul,
    ← sum_inter_incidences (A.filter fun p => p.2 ∈ F) Y Prod.fst, hsumP] at hub
  have hbb := sum_le_sum hyb
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum,
    smul_eq_mul, smul_eq_mul] at hbb
  omega

private lemma color_count_sharp {L M : S} {A : Assign} {c : Paint M 7} (hC : Core L M)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    (Y : B) (F : Finset I)
    (hcover : ∀ y ∈ Y, ∀ i ∈ F, i ∈ used c A y) :
    2 * (Y.card * F.card) ≤ 6 * F.card + Y.card.choose 2 +
      2 * ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card := by
  let T := (Triples M).attach
  let f (a : ↑(Triples M)) := (a.1 ∩ Y).card.choose 2
  let w (p : Entry) := (p.1 ∩ Y).card
  have hc (i : I) (hi : i ∈ F) : 2 * Y.card ≤
      6 + (∑ a ∈ T.filter (fun a => c a = i), f a) +
        2 * ∑ p ∈ A.filter (fun p => p.2 = i), w p := by
    have hy : Y ⊆ ((T.filter fun a => c a = i).biUnion fun a => a.1 ∩ Y) ∪
        ((A.filter fun p => p.2 = i).biUnion fun p => p.1 ∩ Y) := by
      intro y hy
      rcases mem_union.mp (hcover y hy i hi) with h | h
      · obtain ⟨a, ha, hci⟩ := mem_tc.mp h
        exact mem_union_left _ (mem_biUnion.mpr
          ⟨a, mem_filter.mpr ⟨mem_attach _ _, hci⟩, mem_inter.mpr ⟨ha, hy⟩⟩)
      · obtain ⟨p, hp, hyp, hci⟩ := mem_pc.mp h
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_filter.mpr ⟨hp, hci⟩, mem_inter.mpr ⟨hyp, hy⟩⟩)
    have hbound :=
      (card_le_card hy).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_biUnion_le) (card_biUnion_le)))
    have ht : 2 * (∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card) ≤
        6 + ∑ a ∈ T.filter (fun a => c a = i), f a := by
      rw [mul_sum]
      calc
        _ ≤ ∑ a ∈ T.filter (fun a => c a = i), (3 + f a) := by
          apply sum_le_sum
          intro a _
          have ha := Core.maxSize hC a.1 (Core.subset hC (mem_filter.mp a.2).1)
          have h := (card_le_card (inter_subset_left : a.1 ∩ Y ⊆ a.1)).trans ha
          unfold f
          interval_cases (a.1 ∩ Y).card <;> decide
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
          have hb := hpaired i
          change (T.filter fun a => c a = i).card ≤ 2 at hb
          omega
    change Y.card ≤ (∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 = i), w p at hbound
    omega
  have sum := sum_le_sum hc
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, ← mul_sum, sum_group_colors, sum_group_colors] at sum
  have hlin : Linear (Triples M) := fun a ha b hb hn =>
    (Core.linear hC) a ((Core.subset hC) (mem_filter.mp ha).1) b ((Core.subset hC) (mem_filter.mp hb).1) hn
  have hmass := E19H4R1Analytic.sum_choose_two_inter_le hlin Y
  have hmass' : ∑ a ∈ T.filter (fun a => c a ∈ F), f a ≤ Y.card.choose 2 := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun a => c a ∈ F) T) (fun a _ _ => Nat.zero_le (f a))
    have heq : ∑ a ∈ T, f a = ∑ a ∈ Triples M, (a ∩ Y).card.choose 2 := by
      unfold T f
      exact sum_attach (Triples M) (fun a : B => (a ∩ Y).card.choose 2)
    exact hsub.trans (heq.symm ▸ hmass)
  change 2 * (F.card * Y.card) ≤ F.card * 6 + _ + _ at sum
  rw [Nat.mul_comm F.card Y.card, Nat.mul_comm F.card 6] at sum
  exact sum.trans (by dsimp [w]; omega)


set_option maxHeartbeats 1600000 in
private lemma degree_five_at_low_load {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) (hxload : pd M x + td M x ≤ 8) : rd M A x ≤ 5 := by
  by_contra! hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hYlo : 6 ≤ Y.card := by omega
  have hYhi : Y.card ≤ 7 := by
    have h : rd M A x + ac A x = pd M x := residual_split hA x
    have := h7 x
    omega
  have hYeq : Y.card = 6 := by
    have := degree_six_bound hC h7 hc hpaired hA hm hcard x
    omega
  have hxY : x ∉ Y := fun hx => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hx)).1)
  have hF : 5 ≤ F.card := by
    have hs : rd M A x + ac A x = pd M x := residual_split hA x
    have hloadx := hxload

    rw [show F.card = 7 - (used c A x).card by
      simp [F, card_sdiff_of_subset (subset_univ _)], used_card hc hA]
    omega
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨hp,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have heq := no_add hA hm hcard hp hf
    have hi' : i ∈ used c A x ∪ used c A y := by rw [heq]; exact mem_univ _
    exact (mem_union.mp hi').resolve_left (hFx i hi)
  have hstep (y z : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F)
      (hp : (({y,z} : B),i) ∈ A) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have hxy := mem_pair_ne he
    have hyz := mem_pair_ne (hA.1 _ hp).1
    have hxz : x ≠ z := by
      intro h
      exact hFx i hi (mem_union_right _ (mem_pc.mpr ⟨_,hp,by simp [h],rfl⟩))
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hp (hFx i hi) he hf
    obtain ⟨hDcard,hDx,hDz,hrest⟩ := swap_counts hxy hxz hyz hp hf
    obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h7 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    refine ⟨hxz.symm, ?_, hdeg, fun heq => ⟨D, hD, ht.2 heq, hDcard, hzD, hrD, ?_⟩⟩
    · intro hz
      obtain ⟨hzM,hzf⟩ := mem_sdiff.mp (mem_nb.mp hz)
      have hcov := no_add_gt (fun _ _ => no_add hA hm hcard) hzM hzf
      rw [used_card hc hA] at hcov
      have hs : rd M A x + ac A x = pd M x := residual_split hA x
      have hzbound := load_bound_nine hC h7 hc hA z
      omega
    · intro w hw
      obtain ⟨hwM,hwF⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨hwM, ?_⟩
      intro hwD
      obtain ⟨p,hpD,hpeq⟩ := mem_image.mp hwD
      rcases mem_insert.mp hpD with rfl | hrem
      · change ({x,y} : B) = {z,w} at hpeq
        have : z ∈ ({x,y} : B) := hpeq.symm ▸ (by simp : z ∈ ({z,w} : B))
        exact (show z = x ∨ z = y by simpa using this).elim hxz.symm hyz.symm
      · exact hwF (mem_image.mpr ⟨p,mem_of_mem_erase hrem,hpeq⟩)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hends (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∉ Y, z ≠ x ∧ p.1 = {y,z} ∧ rd M A x ≤ rd M A z + 1 := by
    obtain ⟨ha,hi,y,hy⟩ := mem_filter.mp hp
    obtain ⟨hye,hyY⟩ := mem_inter.mp hy
    obtain ⟨z,_,he⟩ := ends (pair2 (hA.1 p ha).1) hye
    have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← he] using ha
    obtain ⟨hzx,hzY,hdeg,_⟩ := hstep y z hyY p.2 hi hp'
    exact ⟨y,hyY,z,hzY,hzx,he,hdeg⟩
  let Z := P.biUnion fun p => p.1 \ Y
  have hZinfo (z : V) (hz : z ∈ Z) :
      z ≠ x ∧ z ∉ Y ∧ rd M A x ≤ rd M A z + 1 ∧
      (rd M A x = rd M A z + 1 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = rd M A z + 1 ∧
          (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,w,_,_,he,_⟩ := hends p hp
    have hz' := (mem_sdiff.mp hzp).1
    rw [he] at hz'
    have hzw := (show z = y ∨ z = w by simpa using hz').resolve_left
      (fun h => (mem_sdiff.mp hzp).2 (h ▸ hy))
    subst w
    obtain ⟨ha,hi,_⟩ := mem_filter.mp hp
    exact hstep y z hy p.2 hi (by simpa [← he] using ha)
  have hr (p : Entry) (hp : p ∈ P) :
      (p.1 ∩ Y).card = 1 ∧ (p.1 \ Y).card = 1 := by
    obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p hp
    have h₁ : p.1 ∩ Y = {y} := by ext v; simp [he, hy, hz]
    have h₂ : p.1 \ Y = {z} := by
      ext v
      simp only [he, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h, hn⟩
        · exact (hn hy).elim
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, hz⟩
    simp [h₁,h₂]
  have hsumP : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∈ F),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        apply sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by rw [sum_congr rfl (fun p hp => (hr p hp).1)]; simp
  have hP : 8 ≤ P.card := by
    have hcnt := color_count_sharp hC hpaired Y F hcover
    rw [hsumP, hYeq, show Nat.choose 6 2 = 15 by decide] at hcnt
    omega
  have count_eq : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
    rw [← sum_inter_incidences P Z Prod.fst]
    rw [show (∑ p ∈ P, (p.1 ∩ Z).card) = ∑ _p ∈ P, 1 from ?_]
    · simp
    apply sum_congr rfl
    intro p hp
    have heq : p.1 ∩ Z = p.1 \ Y := by
      ext z
      constructor
      · intro h
        exact mem_sdiff.mpr ⟨(mem_inter.mp h).1, (hZinfo z (mem_inter.mp h).2).2.1⟩
      · intro h
        exact mem_inter.mpr ⟨(mem_sdiff.mp h).1, mem_biUnion.mpr ⟨p,hp,h⟩⟩
    rw [heq]
    exact (hr p hp).2
  have cap_z (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ 2 := by
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hres : rd M A z + ac A z = pd M z := residual_split hA z
    have hdeg := (hZinfo z hz).2.2.1
    have := h7 z
    omega
  have hPcap : P.card ≤ 2 * Z.card := by
    rw [count_eq, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum cap_z
  have hZlo : 4 ≤ Z.card := by omega
  have hYZ : Disjoint Y Z := disjoint_left.mpr fun z hy hz => (hZinfo z hz).2.1 hy
  have hxYZ : x ∉ Y ∪ Z := fun hx => (mem_union.mp hx).elim hxY
    (fun hz => (hZinfo x hz).1 rfl)
  let O := (univ : B) \ insert x (Y ∪ Z)
  have hsize : (insert x (Y ∪ Z)).card + O.card = 12 := by
    dsimp [O]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have h := card_le_univ (insert x (Y ∪ Z))
    rw [Fintype.card_fin] at h
    omega
  rw [card_insert_of_notMem hxYZ, card_union_of_disjoint hYZ, hYeq] at hsize
  have hO : O.card ≤ 1 := by omega
  let Z₁ := Z.filter fun z => (P.filter fun p => z ∈ p.1).card ≤ 1
  have hZ₁ : Z₁.card ≤ 2 := by
    have hsub : Z₁ ⊆ Z := filter_subset _ _
    have hcardZ := card_sdiff_add_card_eq_card hsub
    let f := fun z => (P.filter fun p => z ∈ p.1).card
    have hleft : ∑ z ∈ Z₁, f z ≤ Z₁.card := by
      rw [show Z₁.card = ∑ _z ∈ Z₁, 1 by simp]
      exact sum_le_sum fun _ hz => (mem_filter.mp hz).2
    have hright : ∑ z ∈ Z \ Z₁, f z ≤ 2 * (Z \ Z₁).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun z hz => cap_z z (mem_sdiff.mp hz).1
    have hn : (∑ z ∈ Z \ Z₁, f z) + (∑ z ∈ Z₁, f z) = P.card := by
      rw [sum_sdiff hsub]
      exact count_eq.symm
    omega
  have edge_color (z w : V) (hz : z ∈ Z) (hw : w ∈ Z)
      (hzw : ({z,w} : B) ∈ remaining M A) :
      ∃ i ∈ used c A z ∩ used c A w,
        ∀ p ∈ P, z ∈ p.1 → p.2 = i := by
    have hn := mem_pair_ne (mem_sdiff.mp hzw).1
    have hzx := (hZinfo z hz).1
    have hwx := (hZinfo w hw).1
    have hzdeg := (hZinfo z hz).2.2.1
    have hwdeg := (hZinfo w hw).2.2.1
    have hz6 := degree_six_bound hC h7 hc hpaired hA hm hcard z
    have hw6 := degree_six_bound hC h7 hc hpaired hA hm hcard w
    have hN := edge_bound_nine hC h7 hc hA (fun _ _ => no_add hA hm hcard) hzw
    have no_six (a b : V) (ha : a ∈ Z) (hb : b ∈ Z)
        (he : ({a,b} : B) ∈ remaining M A) : rd M A a ≤ 5 := by
      by_contra! hab
      have he' := edge_bound_nine hC h7 hc hA (fun _ _ => no_add hA hm hcard) he
      have hb' := (hZinfo b hb).2.2.1
      obtain ⟨D,hD,hs,hDc,hDb,hrest,hkeep⟩ := (hZinfo b hb).2.2.2 (by omega)
      have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
      have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (hh.trans hs)
      rw [pair_comm] at he
      have heD := edge_bound_nine hC h7 hc hD (fun _ _ => no_add hD hDmax hDcard) (hkeep a he)
      have hane := mem_pair_ne (mem_sdiff.mp he).1
      have hd := hrest a (hZinfo a ha).1 hane.symm
      omega
    have hz5 := no_six z w hz hw hzw
    have hw5 := no_six w z hw hz (by rwa [pair_comm])
    have swap (p : Entry) (hp : p ∈ P) (hzp : z ∈ p.1) :
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          ({z,w} : B) ∈ remaining M D ∧
          rd M D z = rd M A z + 1 ∧ rd M D w = rd M A w ∧
          (∀ i, i ≠ p.2 → i ∈ used c A z → i ∈ used c D z) ∧
          used c A w ⊆ used c D w := by
      obtain ⟨y,hy,t,htY,_,heq,_⟩ := hends p hp
      have hzt : z = t := by
        have hh : z ∈ ({y,t} : B) := heq ▸ hzp
        exact (show z = y ∨ z = t by simpa using hh).resolve_left
          (fun eq => (hZinfo z hz).2.1 (eq.symm ▸ hy))
      subst t
      obtain ⟨hpA,hpF,_⟩ := mem_filter.mp hp
      have hpA' : (({y,z} : B),p.2) ∈ A := by simpa [← heq] using hpA
      obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
      have hxy := mem_pair_ne he
      have hyz := mem_pair_ne (hA.1 _ hpA').1
      let D := insert (({x,y} : B),p.2) (A.erase (({y,z} : B),p.2))
      have hD : Valid c D := swap_valid hA hpA' (hFx _ hpF) he hf
      obtain ⟨hDc,hDx,hDz,hr⟩ := swap_counts hxy hzx.symm hyz hpA' hf
      obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hr
      have ht := score_transfer h7 hA hD hzx.symm hxD hzD hrD
      have hzfin : rd M A x = rd M A z + 1 := by
        have hy' := hN
        omega
      -- A transfer can only raise the degree at the vertex that loses a pair.
      refine ⟨D,hD,ht.2 hzfin,hDc,?_,hzD,hrD w hwx hn.symm,?_,?_⟩
      · obtain ⟨hwM,hwF⟩ := mem_sdiff.mp hzw
        refine mem_sdiff.mpr ⟨hwM, ?_⟩
        rintro hh
        obtain ⟨q,hq,heq⟩ := mem_image.mp hh
        rcases mem_insert.mp hq with rfl | hq
        · change ({x,y} : B) = {z,w} at heq
          have : z ∈ ({x,y} : B) := heq.symm ▸ (by simp : z ∈ ({z,w} : B))
          exact (show z = x ∨ z = y by simpa using this).elim hzx hyz.symm
        · exact hwF (mem_image.mpr ⟨q,mem_of_mem_erase hq,heq⟩)
      · intro i hni hi
        rcases mem_union.mp hi with hi | hi
        · exact mem_union_left _ hi
        · obtain ⟨q,hq,hzq,hqi⟩ := mem_pc.mp hi
          have hqp : q ≠ (({y,z} : B),p.2) := by
            intro hh
            have hsnd : q.2 = ((({y,z} : B),p.2) : Entry).2 := congrArg Prod.snd hh
            exact hni (hqi.symm.trans hsnd)
          exact mem_union_right _ (mem_pc.mpr ⟨q,mem_insert_of_mem (mem_erase.mpr ⟨hqp,hq⟩),
            hzq,hqi⟩)
      · intro i hi
        rcases mem_union.mp hi with hi | hi
        · exact mem_union_left _ hi
        · obtain ⟨q,hq,hwq,hqi⟩ := mem_pc.mp hi
          by_cases hqp : q = (({y,z} : B),p.2)
          · have hwy : w = y := by
              rw [hqp] at hwq
              exact (show w = y ∨ w = z by simpa using hwq).resolve_right hn.symm
            exact mem_union_right _ (mem_pc.mpr ⟨_,mem_insert_self _ _,by simp [hwy],
              (congrArg Prod.snd hqp).symm.trans hqi⟩)
          · exact mem_union_right _ (mem_pc.mpr ⟨q,mem_insert_of_mem (mem_erase.mpr ⟨hqp,hq⟩),
              hwq,hqi⟩)
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hz
    obtain ⟨D,hD,hs,hDc,hzwD,hzD,hwD,_,_⟩ := swap p hp (mem_sdiff.mp hzp).1
    have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
    have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
      hDc.symm ▸ hcard E hE (hh.trans hs)
    have hb := edge_bound_nine hC h7 hc hD (fun _ _ => no_add hD hDmax hDcard) hzwD
    have huz := load_bound_nine hC h7 hc hD z
    have huw := load_bound_nine hC h7 hc hD w
    obtain ⟨hpM,hfM⟩ := mem_sdiff.mp hzwD
    have hu := no_add_gt (fun _ _ => no_add hD hDmax hDcard) hpM hfM
    have hzold : (used c A z).card = 4 := by
      rw [used_card hc hA]
      simp only [used_card hc hD] at hu huz huw
      have hsz : rd M A z + ac A z = pd M z := residual_split hA z
      have hsz' : rd M D z + ac D z = pd M z := residual_split hD z
      omega
    have hwold : (used c A w).card = 4 := by
      rw [used_card hc hA]
      simp only [used_card hc hD] at hu huz huw
      have hsw : rd M A w + ac A w = pd M w := residual_split hA w
      have hsw' : rd M D w + ac D w = pd M w := residual_split hD w
      omega
    obtain ⟨i,hi⟩ : (used c A z ∩ used c A w).Nonempty := by
      by_contra! h
      have hdis := disjoint_iff_inter_eq_empty.mpr h
      have bound := card_le_univ (used c A z ∪ used c A w)
      rw [card_union_of_disjoint hdis,hzold,hwold,Fintype.card_fin] at bound
      omega
    refine ⟨i,hi,fun q hq hzq => ?_⟩
    by_contra hineq
    obtain ⟨D,hD,hs,hDc,hzwD,hzD,hwD,huz,huw⟩ := swap q hq hzq
    have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
    have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
      hDc.symm ▸ hcard E hE (hh.trans hs)
    obtain ⟨hpM,hfM⟩ := mem_sdiff.mp hzwD
    have hcover := no_add hD hDmax hDcard hpM hfM
    have hDsz := load_bound_nine hC h7 hc hD z
    have hDsw := load_bound_nine hC h7 hc hD w
    have hinter : i ∈ used c D z ∩ used c D w := mem_inter.mpr
      ⟨huz i (fun hh => hineq hh.symm) (mem_inter.mp hi).1,huw (mem_inter.mp hi).2⟩
    have hcnt := card_union_add_card_inter (used c D z) (used c D w)
    rw [hcover,card_univ,Fintype.card_fin] at hcnt
    have hi' := card_pos.mpr ⟨i,hinter⟩
    omega
  have low_of_edge (z w : V) (hz : z ∈ Z) (hw : w ∈ Z)
      (he : ({z,w} : B) ∈ remaining M A) : z ∈ Z₁ := by
    obtain ⟨i,_,h⟩ := edge_color z w hz hw he
    refine mem_filter.mpr ⟨hz, Finset.card_le_one.mpr ?_⟩
    intro p hp q hq
    obtain ⟨hpP,hpz⟩ := mem_filter.mp hp
    obtain ⟨hqP,hqz⟩ := mem_filter.mp hq
    by_contra hpq
    exact disjoint_left.mp ((hA.2 _ (mem_filter.mp hpP).1 _ (mem_filter.mp hqP).1 hpq).2
      ((h p hpP hpz).trans (h q hqP hqz).symm)) hpz hqz
  have hrYZ : 3 * Z.card ≤ ∑ z ∈ Z, ((nb (remaining M A) z) ∩ Y).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    let R := nb (remaining M A) z
    have hR : R.card = rd M A z := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) z
    have hsub : R \ Y ⊆ O ∪ (Z₁.erase z) := by
      intro w hw
      obtain ⟨hwR,hwY⟩ := mem_sdiff.mp hw
      by_cases hwO : w ∈ O
      · exact mem_union_left _ hwO
      · apply mem_union_right
        have hh : w ∈ insert x (Y ∪ Z) := by
          by_contra hneg
          exact hwO (mem_sdiff.mpr ⟨mem_univ _, hneg⟩)
        rcases mem_insert.mp hh with rfl | hh
        · have he := mem_nb.mp hwR
          rw [pair_comm] at he
          exact ((hZinfo z hz).2.1 (mem_nb.mpr he)).elim
        · have hwZ := (mem_union.mp hh).resolve_left hwY
          have hwe := mem_nb.mp hwR
          have hne := mem_pair_ne (mem_sdiff.mp hwe).1
          rw [pair_comm] at hwe
          exact mem_erase.mpr ⟨hne.symm,low_of_edge w z hwZ hz hwe⟩
    have hdiff : (R \ Y).card ≤ 2 := by
      by_cases hz₁ : z ∈ Z₁
      · have hu := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hz₁] at hu
        omega
      · have hsub' : R \ Y ⊆ O := by
          intro w hw
          rcases mem_union.mp (hsub hw) with h | h
          · exact h
          · exact (hz₁ (low_of_edge z w hz (mem_filter.mp (mem_of_mem_erase h)).1
              (mem_nb.mp (mem_sdiff.mp hw).1))).elim
        exact (card_le_card hsub').trans (by omega)
    have h₂ := card_sdiff_add_card_inter R Y
    have h₃ := (hZinfo z hz).2.2.1
    change 3 ≤ (R ∩ Y).card
    omega
  have hpair_cross : P.card ≤
      ∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card) := by
    let G := Y.biUnion fun y => (((nb (Pairs M) y) ∩ Z) \ nb (remaining M A) y).image
      (fun z => (y,z))
    have hin (p : P) : ∃ yz ∈ G, p.1.1 = {yz.1,yz.2} := by
      obtain ⟨y,hy,z,hz,_,he,_⟩ := hends p.1 p.2
      have hp := (mem_filter.mp p.2).1
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p.1,p.2,mem_sdiff.mpr ⟨by simp [he],hz⟩⟩
      have hpM := (hA.1 _ hp).1
      rw [he] at hpM
      have hnot : z ∉ nb (remaining M A) y := fun hh =>
        (mem_sdiff.mp (mem_nb.mp hh)).2 (mem_image.mpr ⟨p.1,hp,he⟩)
      exact ⟨(y,z),mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_nb.mpr hpM,hzZ⟩,hnot⟩,rfl⟩⟩,he⟩
    let f : P → G := fun p => ⟨(hin p).choose,(hin p).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      by_contra hn
      have hval : (hin p).choose = (hin q).choose := congrArg Subtype.val he
      exact (hA.2 _ (mem_filter.mp p.2).1 _ (mem_filter.mp q.2).1 hn).1
        ((hin p).choose_spec.2.trans (hval.symm ▸ (hin q).choose_spec.2.symm))
    have hcard : P.card ≤ G.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    refine hcard.trans ?_
    refine card_biUnion_le.trans (sum_le_sum (fun y _ => ?_))
    refine card_image_le.trans (le_of_eq ?_)
    have hs : (nb (remaining M A) y) ∩ Z ⊆ (nb (Pairs M) y) ∩ Z := fun z hz =>
      mem_inter.mpr ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩
    rw [← card_sdiff_of_subset hs]
    congr 1
    ext z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hpair_sum : P.card + (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) ≤
      ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
    have hle (y : V) : ((nb (remaining M A) y) ∩ Z).card ≤ ((nb (Pairs M) y) ∩ Z).card :=
      card_le_card (fun z hz => mem_inter.mpr
        ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩)
    have heq (y : V) : ((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card +
        ((nb (remaining M A) y) ∩ Z).card = ((nb (Pairs M) y) ∩ Z).card :=
      Nat.sub_add_cancel (hle y)
    calc
      _ ≤ (∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card)) +
          (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) := Nat.add_le_add_right hpair_cross _
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl (fun y _ => heq y)
  rw [← cross_count Y Z] at hpair_sum
  have hyb (y : V) (hy : y ∈ Y) : 1 + ((nb (Pairs M) y) ∩ Z).card + 2 * td M y ≤ 11 := by
    let R := nb (Pairs M) y
    have hs : insert x (R ∩ Z) ⊆ R := by
      refine insert_subset_iff.mpr ⟨mem_nb.mpr ?_, inter_subset_left⟩
      rw [pair_comm]
      exact (mem_sdiff.mp (mem_nb.mp hy)).1
    have h := card_le_card hs
    rw [card_insert_of_notMem (fun hz => hxYZ (mem_union_right _ (mem_inter.mp hz).2)),
      nb_card (fun _ => pair2)] at h
    have := d_bound hC y
    change _ ≤ pd M y at h
    change 1 + (R ∩ Z).card + 2 * td M y ≤ 11
    omega
  have hu' (y : V) (hy : y ∈ Y) :
      5 ≤ td M y + ((A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1).card := by
    let Ay := (A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1
    have hs : F ⊆ tc c y ∪ Ay.image Prod.snd := by
      intro i hi
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨p,hp,hyp,hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpi.symm ▸ hi⟩, hyp⟩, hpi⟩)
    have ht : (tc c y).card ≤ td M y := by
      have := card_image_le (s := ti (M := M) y) (f := c)
      rwa [ti_card] at this
    exact hF.trans ((card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add ht card_image_le)))
  have hub := sum_le_sum hu'
  rw [sum_add_distrib, sum_const, smul_eq_mul,
    ← sum_inter_incidences (A.filter fun p => p.2 ∈ F) Y Prod.fst, hsumP] at hub
  have hbb := sum_le_sum hyb
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum,
    smul_eq_mul, smul_eq_mul] at hbb
  omega


private abbrev high (M : S) : B := univ.filter fun x => 9 ≤ pd M x + td M x

private lemma degree_five_of_one_high {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    (hone : (high M).card ≤ 1) {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 5 := by
  by_contra! hbad
  have hx6 := degree_six_bound hC h7 hc hpaired hA hm hcard x
  have high_of_six {D : Assign} (hD : Valid c D)
      (hm' : ∀ E, Valid c E → score M E ≤ score M D)
      (hc' : ∀ E, Valid c E → score M E = score M D → E.card ≤ D.card)
      {z : V} (hz : 6 ≤ rd M D z) : z ∈ high M := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! h
    have := degree_five_at_low_load hC h7 hc hpaired hD hm' hc' z (by omega)
    omega
  have hx := high_of_six hA hm hcard hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = 6 := by
    have he : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
    omega
  have hF : 4 ≤ F.card := by
    have ha := load_bound_nine hC h7 hc hA x
    rw [show F.card = 7 - (used c A x).card by simp [F, card_sdiff_of_subset (subset_univ _)]]
    omega
  have covers (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have h := no_add hA hm hcard he hf
    have hi' : i ∈ used c A x ∪ used c A y := by rw [h]; exact mem_univ _
    exact (mem_union.mp hi').resolve_left (mem_sdiff.mp hi).2
  have hbound := color_count_sharp hC hpaired Y F covers
  rw [hY, show Nat.choose 6 2 = 15 by decide] at hbound
  have hs : 0 < ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card := by omega
  obtain ⟨p,hp,hpos⟩ : ∃ p ∈ A.filter (fun p => p.2 ∈ F), 0 < (p.1 ∩ Y).card := by
    by_contra! hn
    have heq : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = 0 :=
      sum_eq_zero fun p hp => Nat.eq_zero_of_le_zero (hn p hp)
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hpos
  obtain ⟨hyp,hyY⟩ := mem_inter.mp hy
  obtain ⟨hpA,hpc⟩ := mem_filter.mp hp
  obtain ⟨z,hyz,hep⟩ := ends (pair2 (hA.1 _ hpA).1) hyp
  have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← hep] using hpA
  have hi := (mem_sdiff.mp hpc).2
  have hxz : x ≠ z := fun hh =>
    hi (mem_union_right _ (mem_pc.mpr ⟨p,hpA,by simp [hep,hh],rfl⟩))
  obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hyY)
  let D := insert (({x,y} : B),p.2) (A.erase (({y,z} : B),p.2))
  have hD : Valid c D := swap_valid hA hp' hi he hf
  obtain ⟨hDc,hDx,hDz,hrest⟩ := swap_counts (mem_pair_ne he) hxz hyz.symm hp' hf
  obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
  have ht := score_transfer h7 hA hD hxz hxD hzD hrD
  have hdeg := ht.1 (hm _ hD)
  have hz : z ∈ high M := by
    by_cases hab : 6 ≤ rd M A z
    · exact high_of_six hA hm hcard hab
    · have heq : score M D = score M A := ht.2 (by omega)
      have hm' (E : Assign) (hE : Valid c E) : score M E ≤ score M D := heq.symm ▸ hm E hE
      have hc' (E : Assign) (hE : Valid c E) (h : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (h.trans heq)
      exact high_of_six hD hm' hc' (by omega)
  exact hxz (Finset.card_le_one.mp hone x hx z hz)

/-- A residual degree-six vertex requires at least three other load-nine
vertices. Charge each covered neighbor incidence to the opposite endpoint
of its assigned pair. -/
private lemma degree_five_of_three_high {L M : S} (hC : Core L M) (h7 : ∀ x, pd M x ≤ 7)
    (hthree : (high M).card ≤ 3) {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 5 := by
  by_contra! hbad
  have hx6 := degree_six_bound hC h7 hc hpaired hA hm hcard x
  have high_of_six {D : Assign} (hD : Valid c D)
      (hm' : ∀ E, Valid c E → score M E ≤ score M D)
      (hc' : ∀ E, Valid c E → score M E = score M D → E.card ≤ D.card)
      {z : V} (hz : 6 ≤ rd M D z) : z ∈ high M := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! h
    have := degree_five_at_low_load hC h7 hc hpaired hD hm' hc' z (by omega)
    omega
  have hx := high_of_six hA hm hcard hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  let Z := (high M).filter fun z => z ≠ x ∧ 5 ≤ rd M A z
  let P := A.filter fun p => p.2 ∈ F
  have hY : Y.card = 6 := by
    have he : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
    omega
  have hF : 4 ≤ F.card := by
    have ha := load_bound_nine hC h7 hc hA x
    rw [show F.card = 7 - (used c A x).card by simp [F, card_sdiff_of_subset (subset_univ _)]] 
    omega
  have covers (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have h := no_add hA hm hcard he hf
    have hi' : i ∈ used c A x ∪ used c A y := by rw [h]; exact mem_univ _
    exact (mem_union.mp hi').resolve_left (mem_sdiff.mp hi).2
  have hbound := color_count_sharp hC hpaired Y F covers
  rw [hY, show Nat.choose 6 2 = 15 by decide] at hbound
  change _ ≤ 6 * F.card + 15 + 2 * ∑ p ∈ P, (p.1 ∩ Y).card at hbound
  have hmove (y z : V) (hy : y ∈ Y) (i : I) (hp : (({y,z} : B),i) ∈ P) : z ∈ Z := by
    obtain ⟨hpA,hpc⟩ := mem_filter.mp hp
    have hi := (mem_sdiff.mp hpc).2
    have hxz : x ≠ z := fun hh =>
      hi (mem_union_right _ (mem_pc.mpr ⟨_,hpA,by simp [hh],rfl⟩))
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hpA hi he hf
    obtain ⟨hDc,hDx,hDz,hrest⟩ := swap_counts (mem_pair_ne he) hxz
      (mem_pair_ne (hA.1 _ hpA).1) hpA hf
    obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h7 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    refine mem_filter.mpr ⟨?_,hxz.symm,by omega⟩
    by_cases hab : 6 ≤ rd M A z
    · exact high_of_six hA hm hcard hab
    · have heq : score M D = score M A := ht.2 (by omega)
      have hm' (E : Assign) (hE : Valid c E) : score M E ≤ score M D := heq.symm ▸ hm E hE
      have hc' (E : Assign) (hE : Valid c E) (h : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (h.trans heq)
      exact high_of_six hD hm' hc' (by omega)
  have hcross : ∑ p ∈ P, (p.1 ∩ Y).card ≤ ∑ p ∈ P, (p.1 ∩ Z).card := by
    apply sum_le_sum
    intro p hp
    obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (pair2 (hA.1 p (mem_filter.mp hp).1).1)
    have huvP : (({u,v} : B),p.2) ∈ P := by simpa only [← he, Prod.eta] using hp
    have hvuP : (({v,u} : B),p.2) ∈ P := by rwa [pair_comm]
    have hu : u ∈ Y → v ∈ Z := fun h => hmove u v h p.2 huvP
    have hv : v ∈ Y → u ∈ Z := fun h => hmove v u h p.2 hvuP
    rw [he]
    by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y
    · simp [huY,hvY,hu huY,hv hvY]
    · have hsub : ({v} : B) ⊆ {u,v} ∩ Z := by simp [hu huY]
      have hle := card_le_card hsub
      simpa [huY,hvY,huv] using hle
    · have hsub : ({u} : B) ⊆ {u,v} ∩ Z := by simp [hv hvY]
      have hle := card_le_card hsub
      simpa [huY,hvY,huv] using hle
    · simp [huY,hvY]
  rw [sum_inter_incidences P Z Prod.fst] at hcross
  have hcardZ : Z.card ≤ 2 := by
    have hs : Z ⊆ (high M).erase x := fun z hz => by
      obtain ⟨hzH,hzx,_⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨hzx,hzH⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hx] at h
    omega
  have hcap : ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card ≤ 2 * Z.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hsplit := residual_split hA z
    change rd M A z + ac A z = pd M z at hsplit
    have hr := (mem_filter.mp hz).2.2
    have := h7 z
    omega
  omega

/-- The original pair graph bounds the hard graph for any residual assignment
with degree at most five. -/
def SevenPotentialForest (M : S) : Prop :=
  ∀ W : B, W.Nonempty →
    ∃ x ∈ W, (((Pairs M).filter fun e => 17 ≤ ∑ v ∈ e, (pd M v + td M v)).filter
      fun e => x ∈ e ∧ e ⊆ W).card ≤ 1

theorem certificate_of_paired_seven_three_high {L M : S} (hC : Core L M)
    (h7 : ∀ x, pd M x ≤ 7) (hthree : (high M).card ≤ 3)
    (hforest : SevenPotentialForest M) (c : Paint M 7) (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2) :
    ∃ N : Fin 7 → S, Seed M c N := by
  obtain ⟨A,hA,hm,hcard⟩ := best c
  refine ⟨classes A,Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he
    exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf)
      (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he
    exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn
    apply disjoint_left.mpr
    intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj)
      (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]
    exact degree_five_of_three_high hC h7 hthree hc hpaired hA hm hcard x
  · intro W hW hne
    obtain ⟨x,hxW,hx⟩ := hforest W hne
    refine ⟨x,hxW,?_⟩
    change W ⊆ (univ.filter fun v => PairDegree (Pairs M \
      (univ : Finset I).biUnion (classes A)) v = 5) at hW
    change (((Pairs M \ (univ : Finset I).biUnion (classes A)).filter fun e =>
      7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5))).filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
    rw [absorbed_eq] at hW ⊢
    apply (card_le_card (t := ((Pairs M).filter fun e =>
      17 ≤ ∑ v ∈ e, (pd M v + td M v)).filter fun e => x ∈ e ∧ e ⊆ W) ?_).trans hx
    intro e he
    obtain ⟨⟨her,hel⟩,hxe,heW⟩ := (mem_filter.mp he).imp mem_filter.mp id
    have heM := (mem_sdiff.mp her).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨heM,?_⟩,hxe,heW⟩
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (pair2 heM)
    have hu : rd M A u = 5 := (mem_filter.mp (hW (heW (by simp)))).2
    have hv : rd M A v = 5 := (mem_filter.mp (hW (heW (by simp)))).2
    have hsu : rd M A u + ac A u = pd M u := residual_split hA u
    have hsv : rd M A v + ac A v = pd M v := residual_split hA v
    rw [sum_insert (by simp [huv]),sum_singleton] at hel ⊢
    omega

/-- A paired seven-color palette gives a full certificate if at most one point
has combined pair and triple degree nine. -/
theorem certificate_of_paired_seven_one_high {L M : S} (hC : Core L M)
    (h7 : ∀ x, pd M x ≤ 7) (hone : (high M).card ≤ 1)
    (c : Paint M 7) (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2) :
    ∃ N : Fin 7 → S, Seed M c N := by
  obtain ⟨A,hA,hm,hcard⟩ := best c
  refine ⟨classes A,Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he
    exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf)
      (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he
    exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn
    apply disjoint_left.mpr
    intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj)
      (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]
    exact degree_five_of_one_high hC h7 hone hc hpaired hA hm hcard x
  · intro W hW hne
    change W ⊆ (univ.filter fun v => PairDegree (Pairs M \
      (univ : Finset I).biUnion (classes A)) v = 5) at hW
    simp only [absorbed_eq] at hW
    let E := (remaining M A).filter fun e => 7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5))
    have hard (e : B) (he : e ∈ E) (hsub : e ⊆ W) : (e ∩ high M).Nonempty := by
      obtain ⟨her,hel⟩ := mem_filter.mp he
      obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (pair2 (mem_sdiff.mp her).1)
      have hu : rd M A u = 5 := (mem_filter.mp (hW (hsub (by simp)))).2
      have hv : rd M A v = 5 := (mem_filter.mp (hW (hsub (by simp)))).2
      have hsu : rd M A u + ac A u = pd M u := residual_split hA u
      have hsv : rd M A v + ac A v = pd M v := residual_split hA v
      rw [sum_insert (by simp [huv]),sum_singleton] at hel
      by_contra h
      have hu' : u ∉ high M := fun hp => h ⟨u,mem_inter.mpr ⟨by simp,hp⟩⟩
      have hv' : v ∉ high M := fun hp => h ⟨v,mem_inter.mpr ⟨by simp,hp⟩⟩
      simp only [high, mem_filter, mem_univ, true_and] at hu' hv'
      omega
    by_cases hlow : (W \ high M).Nonempty
    · obtain ⟨x,hx⟩ := hlow
      obtain ⟨hxW,hxlo⟩ := mem_sdiff.mp hx
      refine ⟨x,hxW,?_⟩
      change (((Pairs M \ (univ : Finset I).biUnion (classes A)).filter fun e =>
        7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5))).filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
      rw [absorbed_eq]
      change (E.filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
      apply Finset.card_le_one.mpr
      intro e he f hf
      obtain ⟨heE,hxe,heW⟩ := mem_filter.mp he
      obtain ⟨hfE,hxf,hfW⟩ := mem_filter.mp hf
      obtain ⟨a,ha⟩ := hard e heE heW
      obtain ⟨b,hb⟩ := hard f hfE hfW
      have hab := Finset.card_le_one.mp hone a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
      subst b
      have hxa : x ≠ a := fun h => hxlo (h.symm ▸ (mem_inter.mp ha).2)
      have he2 := pair2 (mem_sdiff.mp (mem_filter.mp heE).1).1
      have hf2 := pair2 (mem_sdiff.mp (mem_filter.mp hfE).1).1
      have hea : ({x,a} : B) = e := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hxe,singleton_subset_iff.mpr (mem_inter.mp ha).1⟩)
        (by rw [card_pair hxa,he2])
      have hfa : ({x,a} : B) = f := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hxf,singleton_subset_iff.mpr (mem_inter.mp hb).1⟩)
        (by rw [card_pair hxa,hf2])
      exact hea.symm.trans hfa
    · obtain ⟨x,hxW⟩ := hne
      refine ⟨x,hxW,?_⟩
      have hW' : W ⊆ high M := fun _ ha => by
        by_contra hh
        exact hlow ⟨_,mem_sdiff.mpr ⟨ha,hh⟩⟩
      change (((Pairs M \ (univ : Finset I).biUnion (classes A)).filter fun e =>
        7 ≤ ∑ v ∈ e, (td M v + (pd M v - 5))).filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
      rw [absorbed_eq]
      change (E.filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1
      have hem : (E.filter fun e => x ∈ e ∧ e ⊆ W) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨heE,_,heW⟩ := mem_filter.mp he
        have htwo := pair2 (mem_sdiff.mp (mem_filter.mp heE).1).1
        have := card_le_card (heW.trans hW')
        omega
      rw [hem,card_empty]
      decide
end E19SevenPairedAbsorption



/-! Paired seven-coloring for linear triple packings of size 13 or 14 on Fin 12
with a degree-1 vertex and no proper 5-coloring. -/

namespace E19SevenPalette14

open Finset
open scoped Classical

private abbrev V := Fin 12
private abbrev Block := Finset V
private abbrev Space := Finset Block
private abbrev Linear (K : Space) := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1


private lemma k22_card_le4 {H Q : Space} (hQH : Q ⊆ H) (hlin : Linear H)
    {A B : Block} (hA : A.card ≤ 2) (hB : B.card ≤ 2) (hAB : Disjoint A B)
    (hmeet : ∀ t ∈ Q, (t ∩ A).Nonempty ∧ (t ∩ B).Nonempty) : Q.card ≤ 4 := by
  have hex : ∀ t : ↑Q, ∃ p : V × V, p ∈ A ×ˢ B ∧ p.1 ∈ t.1 ∧ p.2 ∈ t.1 := fun t => by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hmeet t.1 t.2
    exact ⟨(x, y), mem_product.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hy).2⟩,
      (mem_inter.mp hx).1, (mem_inter.mp hy).1⟩
  choose f hf1 hf2 hf3 using hex
  have hinj : Function.Injective f := fun t1 t2 heq => Subtype.ext <| by
    by_contra hne
    have hxy : (f t1).1 ≠ (f t1).2 := fun h =>
      disjoint_left.mp hAB (mem_product.mp (hf1 t1)).1 (h ▸ (mem_product.mp (hf1 t1)).2)
    have hsub : ({(f t1).1, (f t1).2} : Block) ⊆ t1.1 ∩ t2.1 := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hf2 t1, heq ▸ hf2 t2⟩
      · exact mem_inter.mpr ⟨hf3 t1, heq ▸ hf3 t2⟩
    have hc := (card_le_card hsub).trans (hlin t1.1 (hQH t1.2) t2.1 (hQH t2.2) hne)
    rw [card_pair hxy] at hc; omega
  have hle : (univ.image f).card ≤ (A ×ˢ B).card := card_le_card fun p hp => by
    obtain ⟨t, _, rfl⟩ := mem_image.mp hp; exact hf1 t
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, card_product] at hle
  have : A.card * B.card ≤ 4 := Nat.mul_le_mul hA hB
  omega

private lemma deg_le_5 {H : Space} (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H) (v : V) :
    (H.filter (v ∈ ·)).card ≤ 5 := by
  let st := H.filter (v ∈ ·)
  have hdisj : (st : Set Block).PairwiseDisjoint fun a => a.erase v := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]; intro x hxa hxb
    have hsub : ({v, x} : Block) ⊆ a ∩ b := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
    have hc := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hc; omega
  have hbi : (st.biUnion fun a => a.erase v).card = 2 * st.card := by
    rw [card_biUnion hdisj]
    calc ∑ a ∈ st, (a.erase v).card
        = ∑ _a ∈ st, 2 := sum_congr rfl fun a ha => by
            rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
      _ = 2 * st.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsub : st.biUnion (fun a => a.erase v) ⊆ (univ : Block).erase v := fun x hx => by
    obtain ⟨a, _, hxa⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, mem_univ _⟩
  have hle := card_le_card hsub
  rw [hbi, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hle
  change st.card ≤ 5; omega

set_option maxHeartbeats 1600000 in
/-- Any linear triple packing on Fin 12 whose disjointness graph has at least 3 components
has size at most 12, and if size = 12 then its vertex support has size 9. -/
theorem no_three_comps_or_ag23 (H : Space) (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (h3c : 3 ≤ Fintype.card (E19SevenPalette.disjGraph H).ConnectedComponent) :
    H.card ≤ 12 ∧ (H.card = 12 → (H.biUnion id).card = 9) := by
  let G := E19SevenPalette.disjGraph H
  let Comp := G.ConnectedComponent
  let cFin (C : Comp) : Space := (univ.filter fun x : ↑H => G.connectedComponentMk x = C).image Subtype.val
  have hcFin_sub (C : Comp) : cFin C ⊆ H := fun a ha => by
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha; exact x.2
  have hcFin_ne (C : Comp) : (cFin C).Nonempty := by
    obtain ⟨x, hx⟩ := C.nonempty_supp
    exact ⟨x.1, mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩⟩
  have hcFin_disj : ((univ : Finset Comp) : Set Comp).PairwiseDisjoint cFin := by
    intro C1 _ C2 _ h12
    rw [Function.onFun, disjoint_left]; intro a ha1 ha2
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp ha1
    obtain ⟨x2, hx2, hx12⟩ := mem_image.mp ha2
    have hxeq : x1 = x2 := Subtype.ext hx12.symm
    exact h12 ((mem_filter.mp hx1).2.symm.trans (hxeq ▸ (mem_filter.mp hx2).2))
  have hcFin_union : (univ : Finset Comp).biUnion cFin = H := by
    ext a; simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨C, hC⟩ => hcFin_sub C hC, fun ha =>
      ⟨G.connectedComponentMk ⟨a, ha⟩, mem_image.mpr ⟨⟨a, ha⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩⟩
  have hcFin_meet (C1 C2 : Comp) (h12 : C1 ≠ C2) (a : Block) (ha : a ∈ cFin C1) (b : Block) (hb : b ∈ cFin C2) :
      (a ∩ b).Nonempty := by
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp ha
    obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hb
    by_contra hne
    have hdj : Disjoint x1.1 x2.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
    have hneq : x1 ≠ x2 := fun h => h12 ((mem_filter.mp hx1).2.symm.trans (h ▸ (mem_filter.mp hx2).2))
    have hadj : G.Adj x1 x2 := ⟨hneq, hdj⟩
    exact h12 ((mem_filter.mp hx1).2.symm.trans ((SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).trans (mem_filter.mp hx2).2))
  -- Split by whether some vertex v belongs to triples in at least 3 distinct components!
  by_cases hexv : ∃ v : V, 3 ≤ (univ.filter fun C : Comp => (cFin C ∩ H.filter (v ∈ ·)).Nonempty).card
  · obtain ⟨v, hv3⟩ := hexv
    let star := H.filter (v ∈ ·)
    change 3 ≤ (univ.filter fun C : Comp => (cFin C ∩ star).Nonempty).card at hv3
    have hstar_le5 : star.card ≤ 5 := deg_le_5 h3 hlin v
    have hstar_ge3 : 3 ≤ star.card := by
      let hitC := univ.filter fun C : Comp => (cFin C ∩ star).Nonempty
      have hex (C : ↑hitC) : ∃ t ∈ cFin C.1 ∩ star, True := by
        obtain ⟨t, ht⟩ := (mem_filter.mp C.2).2; exact ⟨t, ht, trivial⟩
      choose f hf _ using hex
      have hinj : Function.Injective f := fun C1 C2 heq => Subtype.ext <| by
        by_contra hne
        exact disjoint_left.mp (hcFin_disj (mem_univ C1.1) (mem_univ C2.1) hne)
          (mem_inter.mp (hf C1)).1 (heq ▸ (mem_inter.mp (hf C2)).1)
      have hsub : univ.image f ⊆ star := fun t ht => by
        obtain ⟨C, _, rfl⟩ := mem_image.mp ht; exact (mem_inter.mp (hf C)).2
      have hle := card_le_card hsub
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe] at hle; exact hv3.trans hle
    -- Helper: for any component D, Q(D) := cFin D \ star!
    let Q (D : Comp) : Space := cFin D \ star
    have hQ_disj_union : H \ star = (univ : Finset Comp).biUnion Q := by
      ext t; simp only [Q, mem_sdiff, mem_biUnion, mem_univ, true_and]
      constructor
      · intro ⟨htH, htS⟩
        obtain ⟨D, hD⟩ := by
          have : t ∈ (univ : Finset Comp).biUnion cFin := hcFin_union.symm ▸ htH
          exact mem_biUnion.mp this
        exact ⟨D, hD.2, htS⟩
      · rintro ⟨D, htD, htS⟩; exact ⟨hcFin_sub D htD, htS⟩
    have hQ_pw : ((univ : Finset Comp) : Set Comp).PairwiseDisjoint Q := fun C1 h1 C2 h2 h12 =>
      (hcFin_disj h1 h2 h12).mono sdiff_subset sdiff_subset
    have hH_split : H.card = star.card + ∑ D : Comp, (Q D).card := by
      have hs := card_sdiff_add_card_eq_card (filter_subset (v ∈ ·) H)
      change (H \ star).card + star.card = H.card at hs
      rw [hQ_disj_union, card_biUnion hQ_pw] at hs; omega
    -- Any t ∈ Q D misses v and meets every s ∈ star \ cFin D!
    have hQ_hits (D : Comp) (t : Block) (ht : t ∈ Q D) (s : Block) (hs : s ∈ star \ cFin D) :
        (t ∩ s.erase v).Nonempty := by
      have htD := (mem_sdiff.mp ht).1
      have htv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub D htD, h⟩)
      have hsH := (mem_filter.mp (mem_sdiff.mp hs).1).1
      let Cs := G.connectedComponentMk ⟨s, hsH⟩
      have hsCs : s ∈ cFin Cs := mem_image.mpr ⟨⟨s, hsH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hne : D ≠ Cs := fun h => (mem_sdiff.mp hs).2 (h ▸ hsCs)
      obtain ⟨w, hw⟩ := hcFin_meet D Cs hne t htD s hsCs
      exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_erase.mpr ⟨fun h => htv (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩⟩⟩
    -- Pairwise disjointness of s.erase v for s ∈ star!
    have hstar_er_disj : (star : Set Block).PairwiseDisjoint fun s => s.erase v := by
      intro s1 hs1 s2 hs2 h12
      rw [Function.onFun, disjoint_left]; intro w hw1 hw2
      have hsub : ({v, w} : Block) ⊆ s1 ∩ s2 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp hs1).2, (mem_filter.mp hs2).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
      have hc := (card_le_card hsub).trans (hlin s1 (mem_filter.mp hs1).1 s2 (mem_filter.mp hs2).1 h12)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hc; omega
    -- If (star \ cFin D).card ≥ 4 then Q D = ∅!
    have hQ_empty_of_4 (D : Comp) (h4 : 4 ≤ (star \ cFin D).card) : (Q D).card = 0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro t ht
      have hex (s : ↑(star \ cFin D)) : ∃ w ∈ t ∩ s.1.erase v, True := by
        obtain ⟨w, hw⟩ := hQ_hits D t ht s.1 s.2; exact ⟨w, hw, trivial⟩
      choose f hf _ using hex
      have hinj : Function.Injective f := fun s1 s2 heq => Subtype.ext <| by
        by_contra hne
        exact disjoint_left.mp (hstar_er_disj (mem_sdiff.mp s1.2).1 (mem_sdiff.mp s2.2).1 hne)
          (mem_inter.mp (hf s1)).2 (heq ▸ (mem_inter.mp (hf s2)).2)
      have hle := card_le_card (show univ.image f ⊆ t from fun w hw => by
        obtain ⟨s, _, rfl⟩ := mem_image.mp hw; exact (mem_inter.mp (hf s)).1)
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, h3 t (hcFin_sub D (mem_sdiff.mp ht).1)] at hle
      omega
    -- If (star \ cFin D).card = 3 then every t ∈ Q D is ⊆ (star \ cFin D).biUnion (·.erase v) ⊆ star.biUnion id!
    have hQ_sub_star_of_3 (D : Comp) (h3s : (star \ cFin D).card = 3) (t : Block) (ht : t ∈ Q D) :
        t ⊆ (star \ cFin D).biUnion fun s => s.erase v := by
      have hex (s : ↑(star \ cFin D)) : ∃ w ∈ t ∩ s.1.erase v, True := by
        obtain ⟨w, hw⟩ := hQ_hits D t ht s.1 s.2; exact ⟨w, hw, trivial⟩
      choose f hf _ using hex
      have hinj : Function.Injective f := fun s1 s2 heq => Subtype.ext <| by
        by_contra hne
        exact disjoint_left.mp (hstar_er_disj (mem_sdiff.mp s1.2).1 (mem_sdiff.mp s2.2).1 hne)
          (mem_inter.mp (hf s1)).2 (heq ▸ (mem_inter.mp (hf s2)).2)
      have hsub : univ.image f ⊆ t := fun w hw => by obtain ⟨s, _, rfl⟩ := mem_image.mp hw; exact (mem_inter.mp (hf s)).1
      have heq : univ.image f = t := eq_of_subset_of_card_le hsub
        (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, h3 t (hcFin_sub D (mem_sdiff.mp ht).1), h3s])
      intro w hw; rw [← heq] at hw; obtain ⟨s, _, rfl⟩ := mem_image.mp hw
      exact mem_biUnion.mpr ⟨s.1, s.2, (mem_inter.mp (hf s)).2⟩
    -- If (star \ cFin D).card ≥ 2 then (Q D).card ≤ 4!
    have hQ_le4_of_2 (D : Comp) (h2 : 2 ≤ (star \ cFin D).card) : (Q D).card ≤ 4 := by
      obtain ⟨s1, hs1, s2, hs2, h12⟩ := one_lt_card.mp (by omega : 1 < (star \ cFin D).card)
      exact k22_card_le4 (sdiff_subset.trans (hcFin_sub D)) hlin
        (by rw [card_erase_of_mem (mem_filter.mp (mem_sdiff.mp hs1).1).2, h3 s1 (mem_filter.mp (mem_sdiff.mp hs1).1).1])
        (by rw [card_erase_of_mem (mem_filter.mp (mem_sdiff.mp hs2).1).2, h3 s2 (mem_filter.mp (mem_sdiff.mp hs2).1).1])
        (hstar_er_disj (mem_sdiff.mp hs1).1 (mem_sdiff.mp hs2).1 h12)
        (fun t ht => ⟨hQ_hits D t ht s1 hs1, hQ_hits D t ht s2 hs2⟩)
    -- Helper: (star ∩ cFin D).card + (star \ cFin D).card = star.card!
    have hstar_part (D : Comp) : (star ∩ cFin D).card + (star \ cFin D).card = star.card := by
      have := card_sdiff_add_card_inter star (cFin D); omega
    have hstar_sum : ∑ D : Comp, (star ∩ cFin D).card = star.card := by
      have hu : (univ : Finset Comp).biUnion (fun D => star ∩ cFin D) = star := by
        ext s; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
        constructor
        · rintro ⟨_, h1, _⟩; exact h1
        · intro hs; have hsH := (mem_filter.mp hs).1
          exact ⟨G.connectedComponentMk ⟨s, hsH⟩, hs, mem_image.mpr ⟨⟨s, hsH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
      rw [← card_biUnion (fun C1 h1 C2 h2 h12 => (hcFin_disj h1 h2 h12).mono inter_subset_right inter_subset_right), hu]
    -- Now split on star.card ∈ {3, 4, 5}!
    by_cases hst5 : star.card = 5
    · -- star.card = 5: every D with (star ∩ cFin D).card ≤ 1 has Q D = ∅!
      -- Since ≥ 3 components hit star, either ONE comp has size 3 (rest ≤ 1 -> H.card ≤ 9),
      -- OR AT MOST TWO comps have size 2 (rest ≤ 1 -> Q(Da), Q(Db) share only a 2-set t0.erase v -> H.card ≤ 9),
      -- OR ALL comps have size ≤ 1 (H.card = 5)!
      let Big := univ.filter fun D : Comp => 2 ≤ (star ∩ cFin D).card
      have hBig_le2 : Big.card ≤ 2 := by
        by_contra! h3b
        have h1 : 2 * Big.card ≤ ∑ D ∈ Big, (star ∩ cFin D).card := by
          calc 2 * Big.card = ∑ _D ∈ Big, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun D hD => (mem_filter.mp hD).2
        have h2 : ∑ D ∈ Big, (star ∩ cFin D).card ≤ star.card := by
          rw [← hstar_sum]; exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        omega
      have hsumQ_Big : ∑ D : Comp, (Q D).card = ∑ D ∈ Big, (Q D).card := by
        rw [← sum_subset (subset_univ Big)]
        intro D _ hnot
        have hle1 : (star ∩ cFin D).card ≤ 1 := by simp only [Big, mem_filter, mem_univ, true_and] at hnot; omega
        exact hQ_empty_of_4 D (by have := hstar_part D; omega)
      have hH_le9 : H.card ≤ 9 := by
        by_cases hB2 : Big.card = 2
        · obtain ⟨Da, Db, hne_ab, hBeq⟩ := card_eq_two.mp hB2
          have ha2 : 2 ≤ (star ∩ cFin Da).card := (mem_filter.mp (hBeq.symm ▸ by simp : Da ∈ Big)).2
          have hb2 : 2 ≤ (star ∩ cFin Db).card := (mem_filter.mp (hBeq.symm ▸ by simp : Db ∈ Big)).2
          have hsum_ab : (star ∩ cFin Da).card + (star ∩ cFin Db).card ≤ 4 := by
            -- Since ≥ 3 components hit star, there is a 3rd component Dc ∉ {Da, Db} with (star ∩ cFin Dc).card ≥ 1!
            have h3rd : ((univ.filter fun C : Comp => (cFin C ∩ star).Nonempty) \ {Da, Db}).Nonempty := by
              apply card_pos.mp
              have hs := card_sdiff_add_card_inter (univ.filter fun C : Comp => (cFin C ∩ star).Nonempty) {Da, Db}
              have hle2 : ((univ.filter fun C : Comp => (cFin C ∩ star).Nonempty) ∩ {Da, Db}).card ≤ 2 :=
                (card_le_card inter_subset_right).trans (by rw [card_pair hne_ab])
              omega
            obtain ⟨Dc, hDc⟩ := h3rd
            have hDc_ne_a : Dc ≠ Da := fun h => (mem_sdiff.mp hDc).2 (by simp [h])
            have hDc_ne_b : Dc ≠ Db := fun h => (mem_sdiff.mp hDc).2 (by simp [h])
            have hc1 : 1 ≤ (star ∩ cFin Dc).card := by
              have := (mem_filter.mp (mem_sdiff.mp hDc).1).2; rw [inter_comm]; exact card_pos.mpr this
            have hsub3 : ({Da, Db, Dc} : Finset Comp) ⊆ univ := subset_univ _
            have hle := sum_le_sum_of_subset (f := fun D => (star ∩ cFin D).card) hsub3
            rw [hstar_sum, sum_insert (by simp [hne_ab, hDc_ne_a.symm]), sum_pair hDc_ne_b.symm] at hle; omega
          have ha_eq2 : (star ∩ cFin Da).card = 2 := by omega
          have hb_eq2 : (star ∩ cFin Db).card = 2 := by omega
          have hDa_out3 : (star \ cFin Da).card = 3 := by have := hstar_part Da; omega
          have hDb_out3 : (star \ cFin Db).card = 3 := by have := hstar_part Db; omega
          -- The unique 5th triple t0 ∈ star \ (cFin Da ∪ cFin Db) has t0.erase v = {x1, x2}!
          have h5th : (star \ (cFin Da ∪ cFin Db)).card = 1 := by
            have hsub : (star ∩ cFin Da) ∪ (star ∩ cFin Db) ⊆ star := union_subset inter_subset_left inter_subset_left
            have hdj : Disjoint (star ∩ cFin Da) (star ∩ cFin Db) :=
              (hcFin_disj (mem_univ Da) (mem_univ Db) hne_ab).mono inter_subset_right inter_subset_right
            have heq : star \ (cFin Da ∪ cFin Db) = star \ ((star ∩ cFin Da) ∪ (star ∩ cFin Db)) := by
              ext s; simp only [mem_sdiff, mem_union, mem_inter]; tauto
            rw [heq, card_sdiff_of_subset hsub, card_union_of_disjoint hdj, ha_eq2, hb_eq2, hst5]
          obtain ⟨t0, ht0_eq⟩ := card_eq_one.mp h5th
          have ht0_mem : t0 ∈ star \ (cFin Da ∪ cFin Db) := ht0_eq.symm ▸ mem_singleton_self t0
          have ht0_star : t0 ∈ star := (mem_sdiff.mp ht0_mem).1
          -- Every t ∈ Q Da and u ∈ Q Db satisfy t ∩ u ⊆ t0.erase v!
          have hinter_sub (t u : Block) (ht : t ∈ Q Da) (hu : u ∈ Q Db) : t ∩ u ⊆ t0.erase v := fun w hw => by
            have hwt := hQ_sub_star_of_3 Da hDa_out3 t ht (mem_inter.mp hw).1
            have hwu := hQ_sub_star_of_3 Db hDb_out3 u hu (mem_inter.mp hw).2
            obtain ⟨s1, hs1, hws1⟩ := mem_biUnion.mp hwt
            obtain ⟨s2, hs2, hws2⟩ := mem_biUnion.mp hwu
            have hs12 : s1 = s2 := by
              by_contra hne
              exact disjoint_left.mp (hstar_er_disj (mem_sdiff.mp hs1).1 (mem_sdiff.mp hs2).1 hne) hws1 hws2
            have hs1_in : s1 ∈ star \ (cFin Da ∪ cFin Db) := mem_sdiff.mpr ⟨(mem_sdiff.mp hs1).1,
              fun hu' => (mem_union.mp hu').elim (mem_sdiff.mp hs1).2 (fun hb' => (mem_sdiff.mp hs2).2 (hs12 ▸ hb'))⟩
            rw [ht0_eq] at hs1_in; rwa [mem_singleton.mp hs1_in] at hws1
          -- Either Q Da = ∅ or Q Db = ∅ or some single vertex x ∈ t0.erase v lies in ALL of Q Da ∪ Q Db!
          by_cases hQa0 : (Q Da).card = 0
          · have hQb4 := hQ_le4_of_2 Db (by omega)
            rw [hsumQ_Big, hBeq, sum_pair hne_ab] at hH_split; omega
          · by_cases hQb0 : (Q Db).card = 0
            · have hQa4 := hQ_le4_of_2 Da (by omega)
              rw [hsumQ_Big, hBeq, sum_pair hne_ab] at hH_split; omega
            · obtain ⟨x1, x2, hx12, ht0_er⟩ := card_eq_two.mp (by
                rw [card_erase_of_mem (mem_filter.mp ht0_star).2, h3 t0 (mem_filter.mp ht0_star).1] : (t0.erase v).card = 2)
              -- No t ∈ Q Da can contain both x1 and x2 (linearity with t0)!
              have hnot_both (D : Comp) (t : Block) (ht : t ∈ Q D) : ¬ (x1 ∈ t ∧ x2 ∈ t) := fun ⟨h1, h2⟩ => by
                have htH := hcFin_sub D (mem_sdiff.mp ht).1
                have hne : t ≠ t0 := fun h => (mem_sdiff.mp ht).2 (h ▸ ht0_star)
                have hsub : ({x1, x2} : Block) ⊆ t ∩ t0 := fun w hw => by
                  simp only [mem_insert, mem_singleton] at hw
                  rcases hw with hw | hw
                  · rw [hw]; exact mem_inter.mpr ⟨h1, (mem_erase.mp (ht0_er.symm ▸ by simp : x1 ∈ t0.erase v)).2⟩
                  · rw [hw]; exact mem_inter.mpr ⟨h2, (mem_erase.mp (ht0_er.symm ▸ by simp : x2 ∈ t0.erase v)).2⟩
                have hc := (card_le_card hsub).trans (hlin t htH t0 (mem_filter.mp ht0_star).1 hne)
                rw [card_pair hx12] at hc; omega
              -- Pick u0 ∈ Q Db; u0 hits t0.erase v in a unique x ∈ {x1, x2}! Then ALL t ∈ Q Da contain x, and ALL u ∈ Q Db contain x!
              obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < (Q Db).card)
              obtain ⟨t0', ht0'⟩ := card_pos.mp (by omega : 0 < (Q Da).card)
              obtain ⟨x, hx⟩ := hcFin_meet Da Db hne_ab t0' (mem_sdiff.mp ht0').1 u0 (mem_sdiff.mp hu0).1
              have hxt0 := hinter_sub t0' u0 ht0' hu0 hx
              have hx_u0 : x ∈ u0 := (mem_inter.mp hx).2
              have hx_all_Da (t : Block) (ht : t ∈ Q Da) : x ∈ t := by
                obtain ⟨w, hw⟩ := hcFin_meet Da Db hne_ab t (mem_sdiff.mp ht).1 u0 (mem_sdiff.mp hu0).1
                have hwt0 := hinter_sub t u0 ht hu0 hw
                rw [ht0_er] at hxt0 hwt0; simp only [mem_insert, mem_singleton] at hxt0 hwt0
                rcases hxt0 with rfl | rfl <;> rcases hwt0 with rfl | rfl
                · exact (mem_inter.mp hw).1
                · exact (hnot_both Db u0 hu0 ⟨hx_u0, (mem_inter.mp hw).2⟩).elim
                · exact (hnot_both Db u0 hu0 ⟨(mem_inter.mp hw).2, hx_u0⟩).elim
                · exact (mem_inter.mp hw).1
              have hx_all_Db (u : Block) (hu : u ∈ Q Db) : x ∈ u := by
                obtain ⟨w, hw⟩ := hcFin_meet Da Db hne_ab t0' (mem_sdiff.mp ht0').1 u (mem_sdiff.mp hu).1
                have hwt0 := hinter_sub t0' u ht0' hu hw
                rw [ht0_er] at hxt0 hwt0; simp only [mem_insert, mem_singleton] at hxt0 hwt0
                rcases hxt0 with rfl | rfl <;> rcases hwt0 with rfl | rfl
                · exact (mem_inter.mp hw).2
                · exact (hnot_both Da t0' ht0' ⟨(mem_inter.mp hx).1, (mem_inter.mp hw).1⟩).elim
                · exact (hnot_both Da t0' ht0' ⟨(mem_inter.mp hw).1, (mem_inter.mp hx).1⟩).elim
                · exact (mem_inter.mp hw).2
              -- Since x ∈ t0.erase v, every t ∈ Q Da hits {x} and any sb ∈ star ∩ cFin Db (card 2) → (Q Da).card ≤ 2!
              have hQa_le2 : (Q Da).card ≤ 2 := by
                obtain ⟨sb, hsb⟩ := card_pos.mp (by omega : 0 < (star ∩ cFin Db).card)
                have hsb_out : sb ∈ star \ cFin Da := mem_sdiff.mpr ⟨(mem_inter.mp hsb).1,
                  fun ha => disjoint_left.mp (hcFin_disj (mem_univ Da) (mem_univ Db) hne_ab) ha (mem_inter.mp hsb).2⟩
                have hdj : Disjoint ({x} : Block) (sb.erase v) := disjoint_singleton_left.mpr fun h =>
                  disjoint_left.mp (hstar_er_disj ht0_star (mem_inter.mp hsb).1
                    (fun heq => (mem_sdiff.mp ht0_mem).2 (mem_union_right _ (heq ▸ (mem_inter.mp hsb).2)))) hxt0 h
                have hle := k22_card_le4 (sdiff_subset.trans (hcFin_sub Da)) hlin
                  (by rw [card_singleton]; decide)
                  (by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hsb).1).2, h3 sb (mem_filter.mp (mem_inter.mp hsb).1).1])
                  hdj (fun t ht => ⟨⟨x, mem_inter.mpr ⟨hx_all_Da t ht, mem_singleton_self x⟩⟩, hQ_hits Da t ht sb hsb_out⟩)
                -- Even simpler: map t ∈ Q Da to w ∈ t ∩ sb.erase v (injective into 2-set sb.erase v)!
                have hex (t : ↑(Q Da)) : ∃ w ∈ t.1 ∩ sb.erase v, True := by
                  obtain ⟨w, hw⟩ := hQ_hits Da t.1 t.2 sb hsb_out; exact ⟨w, hw, trivial⟩
                choose g hg _ using hex
                have hinj : Function.Injective g := fun t1 t2 heq => Subtype.ext <| by
                  by_contra hne
                  have hxw : x ≠ g t1 := fun h => disjoint_left.mp hdj (mem_singleton_self x) (h ▸ (mem_inter.mp (hg t1)).2)
                  have hsub : ({x, g t1} : Block) ⊆ t1.1 ∩ t2.1 := by
                    intro z hz; simp only [mem_insert, mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact mem_inter.mpr ⟨hx_all_Da t1.1 t1.2, hx_all_Da t2.1 t2.2⟩
                    · exact mem_inter.mpr ⟨(mem_inter.mp (hg t1)).1, heq ▸ (mem_inter.mp (hg t2)).1⟩
                  have hc := (card_le_card hsub).trans (hlin t1.1 (hcFin_sub Da (mem_sdiff.mp t1.2).1)
                    t2.1 (hcFin_sub Da (mem_sdiff.mp t2.2).1) hne)
                  rw [card_pair hxw] at hc; omega
                have hc := card_le_card (show univ.image g ⊆ sb.erase v from fun w hw => by
                  obtain ⟨t, _, rfl⟩ := mem_image.mp hw; exact (mem_inter.mp (hg t)).2)
                rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe,
                    card_erase_of_mem (mem_filter.mp (mem_inter.mp hsb).1).2,
                    h3 sb (mem_filter.mp (mem_inter.mp hsb).1).1] at hc; exact hc
              have hQb_le2 : (Q Db).card ≤ 2 := by
                obtain ⟨sa, hsa⟩ := card_pos.mp (by omega : 0 < (star ∩ cFin Da).card)
                have hsa_out : sa ∈ star \ cFin Db := mem_sdiff.mpr ⟨(mem_inter.mp hsa).1,
                  fun hb => disjoint_left.mp (hcFin_disj (mem_univ Da) (mem_univ Db) hne_ab) (mem_inter.mp hsa).2 hb⟩
                have hdj : Disjoint ({x} : Block) (sa.erase v) := disjoint_singleton_left.mpr fun h =>
                  disjoint_left.mp (hstar_er_disj ht0_star (mem_inter.mp hsa).1
                    (fun heq => (mem_sdiff.mp ht0_mem).2 (mem_union_left _ (heq ▸ (mem_inter.mp hsa).2)))) hxt0 h
                have hex (u : ↑(Q Db)) : ∃ w ∈ u.1 ∩ sa.erase v, True := by
                  obtain ⟨w, hw⟩ := hQ_hits Db u.1 u.2 sa hsa_out; exact ⟨w, hw, trivial⟩
                choose g hg _ using hex
                have hinj : Function.Injective g := fun u1 u2 heq => Subtype.ext <| by
                  by_contra hne
                  have hxw : x ≠ g u1 := fun h => disjoint_left.mp hdj (mem_singleton_self x) (h ▸ (mem_inter.mp (hg u1)).2)
                  have hsub : ({x, g u1} : Block) ⊆ u1.1 ∩ u2.1 := by
                    intro z hz; simp only [mem_insert, mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact mem_inter.mpr ⟨hx_all_Db u1.1 u1.2, hx_all_Db u2.1 u2.2⟩
                    · exact mem_inter.mpr ⟨(mem_inter.mp (hg u1)).1, heq ▸ (mem_inter.mp (hg u2)).1⟩
                  have hc := (card_le_card hsub).trans (hlin u1.1 (hcFin_sub Db (mem_sdiff.mp u1.2).1)
                    u2.1 (hcFin_sub Db (mem_sdiff.mp u2.2).1) hne)
                  rw [card_pair hxw] at hc; omega
                have hc := card_le_card (show univ.image g ⊆ sa.erase v from fun w hw => by
                  obtain ⟨u, _, rfl⟩ := mem_image.mp hw; exact (mem_inter.mp (hg u)).2)
                rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe,
                    card_erase_of_mem (mem_filter.mp (mem_inter.mp hsa).1).2,
                    h3 sa (mem_filter.mp (mem_inter.mp hsa).1).1] at hc; exact hc
              rw [hsumQ_Big, hBeq, sum_pair hne_ab] at hH_split; omega
        · -- Big.card ≤ 1! At most one component has (star ∩ cFin D).card ≥ 2 (and ≤ 3 since ≥ 3 comps hit star -> ≥ 2 outside)!
          have hB1 : Big.card ≤ 1 := by omega
          have hsum4 : ∑ D ∈ Big, (Q D).card ≤ 4 := by
            calc ∑ D ∈ Big, (Q D).card
                ≤ ∑ _D ∈ Big, 4 := sum_le_sum fun D hD => hQ_le4_of_2 D (by
                    have hle3 : (star ∩ cFin D).card ≤ 3 := by
                      -- At least 2 other components hit star!
                      have h2o : 2 ≤ ((univ.filter fun C : Comp => (cFin C ∩ star).Nonempty).erase D).card := by
                        have := card_erase_le (a := D) (s := univ.filter fun C : Comp => (cFin C ∩ star).Nonempty)
                        by_cases hm : D ∈ univ.filter fun C : Comp => (cFin C ∩ star).Nonempty
                        · rw [card_erase_of_mem hm]; omega
                        · rw [erase_eq_of_notMem hm]; omega
                      have hsum_o : 2 ≤ ∑ C ∈ (univ.filter fun C : Comp => (cFin C ∩ star).Nonempty).erase D, (star ∩ cFin C).card := by
                        calc 2 ≤ ((univ.filter fun C : Comp => (cFin C ∩ star).Nonempty).erase D).card := h2o
                          _ = ∑ _C ∈ (univ.filter fun C : Comp => (cFin C ∩ star).Nonempty).erase D, 1 := by simp
                          _ ≤ _ := sum_le_sum fun C hC => by
                                have := (mem_filter.mp (mem_erase.mp hC).2).2; rw [inter_comm]; exact card_pos.mpr this
                      have hle := sum_le_sum_of_subset (f := fun C => (star ∩ cFin C).card)
                        (insert_subset_iff.mpr ⟨mem_univ D, subset_univ ((univ.filter fun C : Comp => (cFin C ∩ star).Nonempty).erase D)⟩)
                      rw [hstar_sum, sum_insert (notMem_erase D _)] at hle; omega
                    have := hstar_part D; omega)
              _ = 4 * Big.card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ 4 := by omega
          omega
      exact ⟨by omega, fun h12 => by omega⟩
    · by_cases hst4 : star.card = 4
      · -- star.card = 4! Every vertex of star.biUnion id has size 1 + 2*4 = 9!
        have hV9_card : (star.biUnion id).card = 9 := by
          have heq : star.biUnion id = insert v (star.biUnion fun s => s.erase v) := by
            ext w; simp only [mem_biUnion, id, mem_insert, mem_erase]
            constructor
            · rintro ⟨s, hs, hws⟩; by_cases h : w = v; exact Or.inl h; exact Or.inr ⟨s, hs, h, hws⟩
            · rintro (rfl | ⟨s, hs, _, hws⟩)
              · obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < star.card); exact ⟨s, hs, (mem_filter.mp hs).2⟩
              · exact ⟨s, hs, hws⟩
          rw [heq, card_insert_of_notMem (by simp), card_biUnion hstar_er_disj]
          calc (∑ s ∈ star, (s.erase v).card) + 1
              = (∑ _s ∈ star, 2) + 1 := by
                  congr 1; exact sum_congr rfl fun s hs => by rw [card_erase_of_mem (mem_filter.mp hs).2, h3 s (mem_filter.mp hs).1]
            _ = 9 := by rw [sum_const, smul_eq_mul, hst4]
        -- Split by whether star hits 4 components or 3 components!
        let hitC := univ.filter fun C : Comp => (cFin C ∩ star).Nonempty
        by_cases hhit4 : hitC.card = 4
        · -- 4 components each have 1 triple in star; all other comps have Q = ∅!
          obtain ⟨D1, hD1⟩ := card_pos.mp (by omega : 0 < hitC.card)
          obtain ⟨D2, hD2⟩ := card_pos.mp (by rw [card_erase_of_mem hD1, hhit4]; omega : 0 < (hitC.erase D1).card)
          obtain ⟨D3, hD3⟩ := card_pos.mp (by rw [card_erase_of_mem hD2, card_erase_of_mem hD1, hhit4]; omega :
            0 < ((hitC.erase D1).erase D2).card)
          obtain ⟨D4, hD4⟩ := card_pos.mp (by rw [card_erase_of_mem hD3, card_erase_of_mem hD2, card_erase_of_mem hD1, hhit4]; omega :
            0 < (((hitC.erase D1).erase D2).erase D3).card)
          have h12 : D1 ≠ D2 := (mem_erase.mp hD2).1.symm
          have h13 : D1 ≠ D3 := (mem_erase.mp (mem_erase.mp hD3).2).1.symm
          have h23 : D2 ≠ D3 := (mem_erase.mp hD3).1.symm
          have h14 : D1 ≠ D4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hD4).2).2).1.symm
          have h24 : D2 ≠ D4 := (mem_erase.mp (mem_erase.mp hD4).2).1.symm
          have h34 : D3 ≠ D4 := (mem_erase.mp hD4).1.symm
          have hhit_eq : hitC = {D1, D2, D3, D4} := (eq_of_subset_of_card_le
            (by simp [insert_subset_iff, hD1, (mem_erase.mp hD2).2, (mem_erase.mp (mem_erase.mp hD3).2).2,
                      (mem_erase.mp (mem_erase.mp (mem_erase.mp hD4).2).2).2])
            (by rw [card_insert_of_notMem (by simp [h12, h13, h14]),
                    card_insert_of_notMem (by simp [h23, h24]), card_pair h34, hhit4])).symm
          have h1_each (D : Comp) (hD : D ∈ hitC) : (star ∩ cFin D).card = 1 := by
            have hge1 : ∀ C ∈ hitC, 1 ≤ (star ∩ cFin C).card := fun C hC => by
              have := (mem_filter.mp hC).2; rw [inter_comm]; exact card_pos.mpr this
            have hsum := sum_le_sum_of_subset (f := fun C => (star ∩ cFin C).card) (subset_univ hitC)
            rw [hstar_sum, hst4] at hsum
            rw [← add_sum_erase _ _ hD] at hsum
            have hrest : 3 ≤ ∑ C ∈ hitC.erase D, (star ∩ cFin C).card := by
              calc 3 = (hitC.erase D).card := by rw [card_erase_of_mem hD, hhit4]
                _ = ∑ _C ∈ hitC.erase D, 1 := by simp
                _ ≤ _ := sum_le_sum fun C hC => hge1 C (mem_erase.mp hC).2
            have := hge1 D hD; omega
          have hQ_out0 (D : Comp) (hD : D ∉ hitC) : (Q D).card = 0 := hQ_empty_of_4 D (by
            have h0 : (star ∩ cFin D).card = 0 := card_eq_zero.mpr (by
              rw [inter_comm]; exact not_nonempty_iff_eq_empty.mp (by simpa [hitC] using hD))
            have := hstar_part D; omega)
          have get_s (D : Comp) (hD : D ∈ hitC) : ∃ s, s ∈ star ∩ cFin D := card_pos.mp (by rw [h1_each D hD]; omega)
          obtain ⟨s1, hs1⟩ := get_s D1 (by rw [hhit_eq]; simp)
          obtain ⟨s2, hs2⟩ := get_s D2 (by rw [hhit_eq]; simp)
          obtain ⟨s3, hs3⟩ := get_s D3 (by rw [hhit_eq]; simp)
          obtain ⟨s4, hs4⟩ := get_s D4 (by rw [hhit_eq]; simp)
          -- Q D1 ∪ Q D4 both hit s2.erase v and s3.erase v -> card ≤ 4!
          have h14_le4 : (Q D1).card + (Q D4).card ≤ 4 := by
            rw [← card_union_of_disjoint (hQ_pw (mem_univ D1) (mem_univ D4) h14)]
            have hs23 : s2 ≠ s3 := fun h => disjoint_left.mp (hcFin_disj (mem_univ D2) (mem_univ D3) h23) (mem_inter.mp hs2).2 (h ▸ (mem_inter.mp hs3).2)
            exact k22_card_le4 (union_subset (sdiff_subset.trans (hcFin_sub D1)) (sdiff_subset.trans (hcFin_sub D4))) hlin
              (by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hs2).1).2, h3 s2 (mem_filter.mp (mem_inter.mp hs2).1).1])
              (by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hs3).1).2, h3 s3 (mem_filter.mp (mem_inter.mp hs3).1).1])
              (hstar_er_disj (mem_inter.mp hs2).1 (mem_inter.mp hs3).1 hs23)
              (fun t ht => (mem_union.mp ht).elim
                (fun h1 => ⟨hQ_hits D1 t h1 s2 (mem_sdiff.mpr ⟨(mem_inter.mp hs2).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D1) (mem_univ D2) h12) h (mem_inter.mp hs2).2⟩),
                            hQ_hits D1 t h1 s3 (mem_sdiff.mpr ⟨(mem_inter.mp hs3).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D1) (mem_univ D3) h13) h (mem_inter.mp hs3).2⟩)⟩)
                (fun h4 => ⟨hQ_hits D4 t h4 s2 (mem_sdiff.mpr ⟨(mem_inter.mp hs2).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D4) (mem_univ D2) h24.symm) h (mem_inter.mp hs2).2⟩),
                            hQ_hits D4 t h4 s3 (mem_sdiff.mpr ⟨(mem_inter.mp hs3).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D4) (mem_univ D3) h34.symm) h (mem_inter.mp hs3).2⟩)⟩))
          have h23_le4 : (Q D2).card + (Q D3).card ≤ 4 := by
            rw [← card_union_of_disjoint (hQ_pw (mem_univ D2) (mem_univ D3) h23)]
            have hs14 : s1 ≠ s4 := fun h => disjoint_left.mp (hcFin_disj (mem_univ D1) (mem_univ D4) h14) (mem_inter.mp hs1).2 (h ▸ (mem_inter.mp hs4).2)
            exact k22_card_le4 (union_subset (sdiff_subset.trans (hcFin_sub D2)) (sdiff_subset.trans (hcFin_sub D3))) hlin
              (by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hs1).1).2, h3 s1 (mem_filter.mp (mem_inter.mp hs1).1).1])
              (by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hs4).1).2, h3 s4 (mem_filter.mp (mem_inter.mp hs4).1).1])
              (hstar_er_disj (mem_inter.mp hs1).1 (mem_inter.mp hs4).1 hs14)
              (fun t ht => (mem_union.mp ht).elim
                (fun h2 => ⟨hQ_hits D2 t h2 s1 (mem_sdiff.mpr ⟨(mem_inter.mp hs1).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D2) (mem_univ D1) h12.symm) h (mem_inter.mp hs1).2⟩),
                            hQ_hits D2 t h2 s4 (mem_sdiff.mpr ⟨(mem_inter.mp hs4).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D2) (mem_univ D4) h24) h (mem_inter.mp hs4).2⟩)⟩)
                (fun h3' => ⟨hQ_hits D3 t h3' s1 (mem_sdiff.mpr ⟨(mem_inter.mp hs1).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D3) (mem_univ D1) h13.symm) h (mem_inter.mp hs1).2⟩),
                             hQ_hits D3 t h3' s4 (mem_sdiff.mpr ⟨(mem_inter.mp hs4).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D3) (mem_univ D4) h34) h (mem_inter.mp hs4).2⟩)⟩))
          have hsumQ : ∑ D : Comp, (Q D).card = (Q D1).card + (Q D2).card + (Q D3).card + (Q D4).card := by
            rw [← sum_subset (subset_univ hitC) (fun D _ hD => hQ_out0 D hD), hhit_eq,
                sum_insert (by simp [h12, h13, h14]), sum_insert (by simp [h23, h24]), sum_pair h34]; ring
          refine ⟨by omega, fun _ => ?_⟩
          -- Every t ∈ H is ⊆ star.biUnion id (size 9)!
          have hH_sub_V9 : H.biUnion id = star.biUnion id := by
            apply subset_antisymm _ (biUnion_subset_biUnion_of_subset_left id (filter_subset _ _))
            intro w hw; obtain ⟨t, htH, hwt⟩ := mem_biUnion.mp hw
            by_cases hts : t ∈ star
            · exact mem_biUnion.mpr ⟨t, hts, hwt⟩
            · have htQ : t ∈ (univ : Finset Comp).biUnion Q := hQ_disj_union ▸ mem_sdiff.mpr ⟨htH, hts⟩
              obtain ⟨D, _, htD⟩ := mem_biUnion.mp htQ
              have hD_hit : D ∈ hitC := by by_contra h; exact (card_eq_zero.mp (hQ_out0 D h) ▸ htD : t ∈ ∅) |> notMem_empty t
              have h3s : (star \ cFin D).card = 3 := by have := hstar_part D; have := h1_each D hD_hit; omega
              obtain ⟨s, hs, hws⟩ := mem_biUnion.mp (hQ_sub_star_of_3 D h3s t htD hwt)
              exact mem_biUnion.mpr ⟨s, (mem_sdiff.mp hs).1, (mem_erase.mp hws).2⟩
          rw [hH_sub_V9, hV9_card]
        · -- star hits 3 components (2, 1, 1)!
          have hhit3 : hitC.card = 3 := by
            have hle4 : hitC.card ≤ 4 := by
              calc hitC.card = ∑ _C ∈ hitC, 1 := by simp
                _ ≤ ∑ C ∈ hitC, (star ∩ cFin C).card := sum_le_sum fun C hC => by
                      have := (mem_filter.mp hC).2; rw [inter_comm]; exact card_pos.mpr this
                _ ≤ star.card := by rw [← hstar_sum]; exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                _ = 4 := hst4
            have hge3 : 3 ≤ hitC.card := hv3
            omega
          obtain ⟨C1, C2, C3, h12, h13, h23, hhit_eq⟩ := card_eq_three.mp hhit3
          have hsum3 : (star ∩ cFin C1).card + (star ∩ cFin C2).card + (star ∩ cFin C3).card = 4 := by
            have h0 (D : Comp) (hD : D ∉ hitC) : (star ∩ cFin D).card = 0 := card_eq_zero.mpr (by
              rw [inter_comm]; exact not_nonempty_iff_eq_empty.mp (by simpa [hitC] using hD))
            have := hstar_sum
            rw [← sum_subset (subset_univ hitC) (fun D _ hD => h0 D hD), hhit_eq,
                sum_insert (by simp [h12, h13]), sum_pair h23] at this; omega
          have hpos (C : Comp) (hC : C ∈ hitC) : 1 ≤ (star ∩ cFin C).card := by
            have := (mem_filter.mp hC).2; rw [inter_comm]; exact card_pos.mpr this
          have hp1 := hpos C1 (by rw [hhit_eq]; simp)
          have hp2 := hpos C2 (by rw [hhit_eq]; simp)
          have hp3 := hpos C3 (by rw [hhit_eq]; simp)
          -- WLOG name them (Da, Db, Dc) with sizes (1, 1, 2)!
          have hex_211 : ∃ Da Db Dc : Comp, Da ≠ Db ∧ Da ≠ Dc ∧ Db ≠ Dc ∧ hitC = {Da, Db, Dc} ∧
              (star ∩ cFin Da).card = 1 ∧ (star ∩ cFin Db).card = 1 ∧ (star ∩ cFin Dc).card = 2 := by
            by_cases hc3 : (star ∩ cFin C3).card = 2
            · exact ⟨C1, C2, C3, h12, h13, h23, hhit_eq, by omega, by omega, hc3⟩
            · by_cases hc2 : (star ∩ cFin C2).card = 2
              · exact ⟨C1, C3, C2, h13, h12, h23.symm, by rw [hhit_eq]; ext x; simp; tauto, by omega, by omega, hc2⟩
              · exact ⟨C2, C3, C1, h23, h12.symm, h13.symm, by rw [hhit_eq]; ext x; simp; tauto, by omega, by omega, by omega⟩
          obtain ⟨Da, Db, Dc, hab, hac, hbc, hhit_eq', ha1, hb1, hc2⟩ := hex_211
          have hQ_out0 (D : Comp) (hD : D ∉ hitC) : (Q D).card = 0 := hQ_empty_of_4 D (by
            have h0 : (star ∩ cFin D).card = 0 := card_eq_zero.mpr (by
              rw [inter_comm]; exact not_nonempty_iff_eq_empty.mp (by simpa [hitC] using hD))
            have := hstar_part D; omega)
          obtain ⟨sa, hsa_eq⟩ := card_eq_one.mp ha1
          obtain ⟨sb, hsb_eq⟩ := card_eq_one.mp hb1
          obtain ⟨sc1, sc2, hsc12, hsc_eq⟩ := card_eq_two.mp hc2
          have hsa : sa ∈ star ∩ cFin Da := hsa_eq.symm ▸ mem_singleton_self sa
          have hsb : sb ∈ star ∩ cFin Db := hsb_eq.symm ▸ mem_singleton_self sb
          have hsc1 : sc1 ∈ star ∩ cFin Dc := hsc_eq.symm ▸ by simp
          have hsc2 : sc2 ∈ star ∩ cFin Dc := hsc_eq.symm ▸ by simp
          -- Q Da ∪ Q Db hits sc1.erase v and sc2.erase v -> card ≤ 4!
          have hab_le4 : (Q Da).card + (Q Db).card ≤ 4 := by
            rw [← card_union_of_disjoint (hQ_pw (mem_univ Da) (mem_univ Db) hab)]
            exact k22_card_le4 (union_subset (sdiff_subset.trans (hcFin_sub Da)) (sdiff_subset.trans (hcFin_sub Db))) hlin
              (by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hsc1).1).2, h3 sc1 (mem_filter.mp (mem_inter.mp hsc1).1).1])
              (by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hsc2).1).2, h3 sc2 (mem_filter.mp (mem_inter.mp hsc2).1).1])
              (hstar_er_disj (mem_inter.mp hsc1).1 (mem_inter.mp hsc2).1 hsc12)
              (fun t ht => (mem_union.mp ht).elim
                (fun ha => ⟨hQ_hits Da t ha sc1 (mem_sdiff.mpr ⟨(mem_inter.mp hsc1).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ Da) (mem_univ Dc) hac) h (mem_inter.mp hsc1).2⟩),
                            hQ_hits Da t ha sc2 (mem_sdiff.mpr ⟨(mem_inter.mp hsc2).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ Da) (mem_univ Dc) hac) h (mem_inter.mp hsc2).2⟩)⟩)
                (fun hb => ⟨hQ_hits Db t hb sc1 (mem_sdiff.mpr ⟨(mem_inter.mp hsc1).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ Db) (mem_univ Dc) hbc) h (mem_inter.mp hsc1).2⟩),
                            hQ_hits Db t hb sc2 (mem_sdiff.mpr ⟨(mem_inter.mp hsc2).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ Db) (mem_univ Dc) hbc) h (mem_inter.mp hsc2).2⟩)⟩))
          have hc_le4 : (Q Dc).card ≤ 4 := hQ_le4_of_2 Dc (by have := hstar_part Dc; omega)
          have hsumQ : ∑ D : Comp, (Q D).card = (Q Da).card + (Q Db).card + (Q Dc).card := by
            rw [← sum_subset (subset_univ hitC) (fun D _ hD => hQ_out0 D hD), hhit_eq',
                sum_insert (by simp [hab, hac]), sum_pair hbc]; ring
          refine ⟨by omega, fun h12 => ?_⟩
          -- Equality H.card = 12 forces |Q Da ∪ Q Db| = 4 and |Q Dc| = 4!
          have hab4 : (Q Da).card + (Q Db).card = 4 := by omega
          have hc4 : (Q Dc).card = 4 := by omega
          -- Every t ∈ Q Da ∪ Q Db lies in star.biUnion id!
          have hab_sub_V9 (t : Block) (ht : t ∈ Q Da ∪ Q Db) : t ⊆ star.biUnion id := fun w hw => by
            rcases mem_union.mp ht with ha | hb
            · obtain ⟨s, hs, hws⟩ := mem_biUnion.mp (hQ_sub_star_of_3 Da (by have := hstar_part Da; omega) t ha hw)
              exact mem_biUnion.mpr ⟨s, (mem_sdiff.mp hs).1, (mem_erase.mp hws).2⟩
            · obtain ⟨s, hs, hws⟩ := mem_biUnion.mp (hQ_sub_star_of_3 Db (by have := hstar_part Db; omega) t hb hw)
              exact mem_biUnion.mpr ⟨s, (mem_sdiff.mp hs).1, (mem_erase.mp hws).2⟩
          -- Prove every u ∈ Q Dc also lies in star.biUnion id!
          have hQab_pairs : ∀ x ∈ sa.erase v, ∀ y ∈ sb.erase v, ∃ u ∈ Q Dc, x ∈ u ∧ y ∈ u := by
            -- The map u ∈ Q Dc ↦ (x ∈ u ∩ sa.erase v, y ∈ u ∩ sb.erase v) is injective into (sa.erase v) ×ˢ (sb.erase v) (size 4), so surjective!
            have hex (u : ↑(Q Dc)) : ∃ p : V × V, p ∈ (sa.erase v) ×ˢ (sb.erase v) ∧ p.1 ∈ u.1 ∧ p.2 ∈ u.1 := by
              obtain ⟨x, hx⟩ := hQ_hits Dc u.1 u.2 sa (mem_sdiff.mpr ⟨(mem_inter.mp hsa).1,
                fun h => disjoint_left.mp (hcFin_disj (mem_univ Da) (mem_univ Dc) hac) (mem_inter.mp hsa).2 h⟩)
              obtain ⟨y, hy⟩ := hQ_hits Dc u.1 u.2 sb (mem_sdiff.mpr ⟨(mem_inter.mp hsb).1,
                fun h => disjoint_left.mp (hcFin_disj (mem_univ Db) (mem_univ Dc) hbc) (mem_inter.mp hsb).2 h⟩)
              exact ⟨(x, y), mem_product.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hy).2⟩, (mem_inter.mp hx).1, (mem_inter.mp hy).1⟩
            choose f hf1 hf2 hf3 using hex
            have hdj_ab : Disjoint (sa.erase v) (sb.erase v) := hstar_er_disj (mem_inter.mp hsa).1 (mem_inter.mp hsb).1
              (fun h => disjoint_left.mp (hcFin_disj (mem_univ Da) (mem_univ Db) hab) (mem_inter.mp hsa).2 (h ▸ (mem_inter.mp hsb).2))
            have hinj : Function.Injective f := fun u1 u2 heq => Subtype.ext <| by
              by_contra hne
              have hxy : (f u1).1 ≠ (f u1).2 := fun h =>
                disjoint_left.mp hdj_ab (mem_product.mp (hf1 u1)).1 (h ▸ (mem_product.mp (hf1 u1)).2)
              have hsub : ({(f u1).1, (f u1).2} : Block) ⊆ u1.1 ∩ u2.1 := by
                intro w hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl; exact mem_inter.mpr ⟨hf2 u1, heq ▸ hf2 u2⟩; exact mem_inter.mpr ⟨hf3 u1, heq ▸ hf3 u2⟩
              have hc := (card_le_card hsub).trans (hlin u1.1 (hcFin_sub Dc (mem_sdiff.mp u1.2).1)
                u2.1 (hcFin_sub Dc (mem_sdiff.mp u2.2).1) hne)
              rw [card_pair hxy] at hc; omega
            have hcard4 : ((sa.erase v) ×ˢ (sb.erase v)).card = 4 := by
              rw [card_product, card_erase_of_mem (mem_filter.mp (mem_inter.mp hsa).1).2,
                  h3 sa (mem_filter.mp (mem_inter.mp hsa).1).1,
                  card_erase_of_mem (mem_filter.mp (mem_inter.mp hsb).1).2,
                  h3 sb (mem_filter.mp (mem_inter.mp hsb).1).1]
            have hsurj : univ.image f = (sa.erase v) ×ˢ (sb.erase v) := eq_of_subset_of_card_le
              (fun p hp => by obtain ⟨u, _, rfl⟩ := mem_image.mp hp; exact hf1 u)
              (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hc4, hcard4])
            intro x hx y hy
            have hp : (x, y) ∈ univ.image f := hsurj.symm ▸ mem_product.mpr ⟨hx, hy⟩
            obtain ⟨u, _, hu⟩ := mem_image.mp hp
            have h1 : (f u).1 = x := congrArg Prod.fst hu
            have h2 : (f u).2 = y := congrArg Prod.snd hu
            exact ⟨u.1, u.2, h1 ▸ hf2 u, h2 ▸ hf3 u⟩
          have hc_sub_V9 (u : Block) (hu : u ∈ Q Dc) : u ⊆ star.biUnion id := by
            by_contra hnot
            obtain ⟨w, hwu, hw_notV9⟩ := not_subset.mp hnot
            -- u hits sa.erase v at a1, sb.erase v at b1, so u = {a1, b1, w}!
            obtain ⟨a1, ha1u⟩ := hQ_hits Dc u hu sa (mem_sdiff.mpr ⟨(mem_inter.mp hsa).1,
              fun h => disjoint_left.mp (hcFin_disj (mem_univ Da) (mem_univ Dc) hac) (mem_inter.mp hsa).2 h⟩)
            obtain ⟨b1, hb1u⟩ := hQ_hits Dc u hu sb (mem_sdiff.mpr ⟨(mem_inter.mp hsb).1,
              fun h => disjoint_left.mp (hcFin_disj (mem_univ Db) (mem_univ Dc) hbc) (mem_inter.mp hsb).2 h⟩)
            have ha1_V9 : a1 ∈ star.biUnion id := mem_biUnion.mpr ⟨sa, (mem_inter.mp hsa).1, (mem_erase.mp (mem_inter.mp ha1u).2).2⟩
            have hb1_V9 : b1 ∈ star.biUnion id := mem_biUnion.mpr ⟨sb, (mem_inter.mp hsb).1, (mem_erase.mp (mem_inter.mp hb1u).2).2⟩
            have ha1_ne_b1 : a1 ≠ b1 := fun h => disjoint_left.mp
              (hstar_er_disj (mem_inter.mp hsa).1 (mem_inter.mp hsb).1
                (fun heq => disjoint_left.mp (hcFin_disj (mem_univ Da) (mem_univ Db) hab) (mem_inter.mp hsa).2 (heq ▸ (mem_inter.mp hsb).2)))
              (mem_inter.mp ha1u).2 (h ▸ (mem_inter.mp hb1u).2)
            have ha1_ne_w : a1 ≠ w := fun h => hw_notV9 (h ▸ ha1_V9)
            have hb1_ne_w : b1 ≠ w := fun h => hw_notV9 (h ▸ hb1_V9)
            have hu_eq : u = {a1, b1, w} := (eq_of_subset_of_card_le
              (by simp [insert_subset_iff, (mem_inter.mp ha1u).1, (mem_inter.mp hb1u).1, hwu])
              (by rw [card_insert_of_notMem (by simp [ha1_ne_b1, ha1_ne_w]), card_pair hb1_ne_w,
                      h3 u (hcFin_sub Dc (mem_sdiff.mp hu).1)])).symm
            -- Every t ∈ Q Da ∪ Q Db lies in V9 (so w ∉ t!) and meets u = {a1, b1, w}, hence meets {a1, b1}!
            -- Specifically: t ∈ Q Da hits sb.erase v (not sa.erase v!) so b1 ∈ t; t ∈ Q Db hits sa.erase v (not sb.erase v!) so a1 ∈ t!
            have hQab_in (t : Block) (ht : t ∈ Q Da ∪ Q Db) : a1 ∈ t ∨ b1 ∈ t := by
              have hmeet : (t ∩ u).Nonempty := (mem_union.mp ht).elim
                (fun ha => hcFin_meet Da Dc hac t (mem_sdiff.mp ha).1 u (mem_sdiff.mp hu).1)
                (fun hb => hcFin_meet Db Dc hbc t (mem_sdiff.mp hb).1 u (mem_sdiff.mp hu).1)
              obtain ⟨z, hz⟩ := hmeet
              have hzt := (mem_inter.mp hz).1; have hzu := (mem_inter.mp hz).2
              rw [hu_eq] at hzu; simp only [mem_insert, mem_singleton] at hzu
              rcases hzu with rfl | rfl | rfl
              · exact Or.inl hzt
              · exact Or.inr hzt
              · exact (hw_notV9 (hab_sub_V9 t ht hzt)).elim
            -- Pick the OTHER vertices a2 ∈ (sa.erase v).erase a1 and b2 ∈ (sb.erase v).erase b1!
            obtain ⟨a2, ha2⟩ := card_pos.mp (by
              rw [card_erase_of_mem (mem_inter.mp ha1u).2, card_erase_of_mem (mem_filter.mp (mem_inter.mp hsa).1).2,
                  h3 sa (mem_filter.mp (mem_inter.mp hsa).1).1]; decide : 0 < ((sa.erase v).erase a1).card)
            obtain ⟨b2, hb2⟩ := card_pos.mp (by
              rw [card_erase_of_mem (mem_inter.mp hb1u).2, card_erase_of_mem (mem_filter.mp (mem_inter.mp hsb).1).2,
                  h3 sb (mem_filter.mp (mem_inter.mp hsb).1).1]; decide : 0 < ((sb.erase v).erase b1).card)
            obtain ⟨u2, hu2, ha2_u2, hb2_u2⟩ := hQab_pairs a2 (mem_erase.mp ha2).2 b2 (mem_erase.mp hb2).2
            -- Notice a2, b2 appear in ZERO triples of Q Da ∪ Q Db (since a1, b1 already appear in all of them and linearity with sa, sb)!
            have hnot_ab2 (t : Block) (ht : t ∈ Q Da ∪ Q Db) : a2 ∉ t ∧ b2 ∉ t := by
              have htH : t ∈ H := (mem_union.mp ht).elim (fun h => hcFin_sub Da (mem_sdiff.mp h).1) (fun h => hcFin_sub Db (mem_sdiff.mp h).1)
              have htv : v ∉ t := (mem_union.mp ht).elim (fun h h' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨htH, h'⟩))
                (fun h h' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨htH, h'⟩))
              have hnot_both_s (s : Block) (hs : s ∈ star) (x y : V) (hx : x ∈ s.erase v) (hy : y ∈ s.erase v) (hxy : x ≠ y)
                  (hxt : x ∈ t) (hyt : y ∈ t) : False := by
                have hne : t ≠ s := fun h => htv (h ▸ (mem_filter.mp hs).2)
                have hsub : ({x, y} : Block) ⊆ t ∩ s := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl; exact mem_inter.mpr ⟨hxt, (mem_erase.mp hx).2⟩; exact mem_inter.mpr ⟨hyt, (mem_erase.mp hy).2⟩
                have hc := (card_le_card hsub).trans (hlin t htH s (mem_filter.mp hs).1 hne)
                rw [card_pair hxy] at hc; omega
              -- Also Q Da cannot hit sa.erase v at all (since t ⊆ sb.erase v ∪ sc1.erase v ∪ sc2.erase v), and Q Db cannot hit sb.erase v at all!
              have hDa_no_sa (t : Block) (ht : t ∈ Q Da) (x : V) (hx : x ∈ sa.erase v) : x ∉ t := fun hxt => by
                obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp (hQ_sub_star_of_3 Da (by have := hstar_part Da; omega) t ht hxt)
                have hne : s ≠ sa := fun h => (mem_sdiff.mp hs).2 (h ▸ (mem_inter.mp hsa).2)
                exact disjoint_left.mp (hstar_er_disj (mem_sdiff.mp hs).1 (mem_inter.mp hsa).1 hne) hxs hx
              have hDb_no_sb (t : Block) (ht : t ∈ Q Db) (x : V) (hx : x ∈ sb.erase v) : x ∉ t := fun hxt => by
                obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp (hQ_sub_star_of_3 Db (by have := hstar_part Db; omega) t ht hxt)
                have hne : s ≠ sb := fun h => (mem_sdiff.mp hs).2 (h ▸ (mem_inter.mp hsb).2)
                exact disjoint_left.mp (hstar_er_disj (mem_sdiff.mp hs).1 (mem_inter.mp hsb).1 hne) hxs hx
              rcases mem_union.mp ht with hta | htb
              · have hb1t : b1 ∈ t := (hQab_in t ht).resolve_left (hDa_no_sa t hta a1 (mem_inter.mp ha1u).2)
                exact ⟨hDa_no_sa t hta a2 (mem_erase.mp ha2).2,
                  fun hb2t => hnot_both_s sb (mem_inter.mp hsb).1 b1 b2 (mem_inter.mp hb1u).2 (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm hb1t hb2t⟩
              · have ha1t : a1 ∈ t := (hQab_in t ht).resolve_right (hDb_no_sb t htb b1 (mem_inter.mp hb1u).2)
                exact ⟨fun ha2t => hnot_both_s sa (mem_inter.mp hsa).1 a1 a2 (mem_inter.mp ha1u).2 (mem_erase.mp ha2).2 (mem_erase.mp ha2).1.symm ha1t ha2t,
                  hDb_no_sb t htb b2 (mem_erase.mp hb2).2⟩
            -- Therefore the 3rd vertex w2 of u2 = {a2, b2, w2} must lie in EVERY t ∈ Q Da ∪ Q Db (4 triples)!
            -- Contradiction: w2 ∈ t for 4 triples in Q Da ∪ Q Db (each has 1 pair from sc1.erase v × sc2.erase v), so w2 has ≥ 4 distinct pairs in Q Da ∪ Q Db,
            -- wait: even simpler, u2 = {a2, b2, w2} meets all 4 triples of Q Da ∪ Q Db at w2, so w2 ∈ sc1.erase v ∪ sc2.erase v,
            -- and each of sc1.erase v, sc2.erase v has only 2 vertices, so w2 can be in AT MOST 2 triples of Q Da ∪ Q Db!
            have ha2_ne_b2 : a2 ≠ b2 := fun h => disjoint_left.mp
              (hstar_er_disj (mem_inter.mp hsa).1 (mem_inter.mp hsb).1
                (fun heq => disjoint_left.mp (hcFin_disj (mem_univ Da) (mem_univ Db) hab) (mem_inter.mp hsa).2 (heq ▸ (mem_inter.mp hsb).2)))
              (mem_erase.mp ha2).2 (h ▸ (mem_erase.mp hb2).2)
            obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp (by
              rw [card_erase_of_mem (mem_erase.mpr ⟨ha2_ne_b2.symm, hb2_u2⟩), card_erase_of_mem ha2_u2,
                  h3 u2 (hcFin_sub Dc (mem_sdiff.mp hu2).1)] : ((u2.erase a2).erase b2).card = 1)
            have hw2_mem : w2 ∈ u2 := (mem_erase.mp (mem_erase.mp (hw2_eq.symm ▸ mem_singleton_self w2)).2).2
            have hw2_in_all (t : Block) (ht : t ∈ Q Da ∪ Q Db) : w2 ∈ t := by
              have hmeet : (t ∩ u2).Nonempty := (mem_union.mp ht).elim
                (fun ha => hcFin_meet Da Dc hac t (mem_sdiff.mp ha).1 u2 (mem_sdiff.mp hu2).1)
                (fun hb => hcFin_meet Db Dc hbc t (mem_sdiff.mp hb).1 u2 (mem_sdiff.mp hu2).1)
              obtain ⟨z, hz⟩ := hmeet
              have hz_er : z ∈ (u2.erase a2).erase b2 := mem_erase.mpr ⟨fun h => (hnot_ab2 t ht).2 (h ▸ (mem_inter.mp hz).1),
                mem_erase.mpr ⟨fun h => (hnot_ab2 t ht).1 (h ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩⟩
              rw [hw2_eq] at hz_er; exact (mem_singleton.mp hz_er) ▸ (mem_inter.mp hz).1
            -- Since Q Da ∪ Q Db has card 4 > 0, pick t1 ∈ Q Da ∪ Q Db: w2 ∈ t1 ⊆ star.biUnion id, and w2 ∈ sc1.erase v ∪ sc2.erase v (since t1 hits a1/b1, sc1.erase v, sc2.erase v)!
            -- Actually EVERY t ∈ Q Da ∪ Q Db contains w2 AND hits sc1.erase v AND hits sc2.erase v!
            -- Since sc1.erase v and sc2.erase v are disjoint 2-sets, w2 CANNOT be in both; pick the one NOT containing w2 (card 2) → (Q Da ∪ Q Db).card ≤ 2, contradicting 4!
            have hsc_dj : Disjoint (sc1.erase v) (sc2.erase v) := hstar_er_disj (mem_inter.mp hsc1).1 (mem_inter.mp hsc2).1 hsc12
            have hex_s : ∃ s ∈ ({sc1, sc2} : Space), w2 ∉ s.erase v := by
              by_cases h1 : w2 ∈ sc1.erase v
              · exact ⟨sc2, by simp, fun h2 => disjoint_left.mp hsc_dj h1 h2⟩
              · exact ⟨sc1, by simp, h1⟩
            obtain ⟨sc, hsc_m, hw2_not⟩ := hex_s
            have hsc_in : sc ∈ star ∩ cFin Dc := by
              rcases mem_insert.mp hsc_m with rfl | h2'; exact hsc1; rw [mem_singleton.mp h2']; exact hsc2
            have hex (t : ↑(Q Da ∪ Q Db)) : ∃ y ∈ t.1 ∩ sc.erase v, True := by
              rcases mem_union.mp t.2 with ha | hb
              · obtain ⟨y, hy⟩ := hQ_hits Da t.1 ha sc (mem_sdiff.mpr ⟨(mem_inter.mp hsc_in).1,
                  fun h => disjoint_left.mp (hcFin_disj (mem_univ Da) (mem_univ Dc) hac) h (mem_inter.mp hsc_in).2⟩)
                exact ⟨y, hy, trivial⟩
              · obtain ⟨y, hy⟩ := hQ_hits Db t.1 hb sc (mem_sdiff.mpr ⟨(mem_inter.mp hsc_in).1,
                  fun h => disjoint_left.mp (hcFin_disj (mem_univ Db) (mem_univ Dc) hbc) h (mem_inter.mp hsc_in).2⟩)
                exact ⟨y, hy, trivial⟩
            choose g hg _ using hex
            have hinj : Function.Injective g := fun t1 t2 heq => Subtype.ext <| by
              by_contra hne
              have hwy : w2 ≠ g t1 := fun h => hw2_not (h ▸ (mem_inter.mp (hg t1)).2)
              have hsub : ({w2, g t1} : Block) ⊆ t1.1 ∩ t2.1 := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact mem_inter.mpr ⟨hw2_in_all t1.1 t1.2, hw2_in_all t2.1 t2.2⟩
                · exact mem_inter.mpr ⟨(mem_inter.mp (hg t1)).1, heq ▸ (mem_inter.mp (hg t2)).1⟩
              have ht1H : t1.1 ∈ H := (mem_union.mp t1.2).elim (fun h => hcFin_sub Da (mem_sdiff.mp h).1) (fun h => hcFin_sub Db (mem_sdiff.mp h).1)
              have ht2H : t2.1 ∈ H := (mem_union.mp t2.2).elim (fun h => hcFin_sub Da (mem_sdiff.mp h).1) (fun h => hcFin_sub Db (mem_sdiff.mp h).1)
              have hc := (card_le_card hsub).trans (hlin t1.1 ht1H t2.1 ht2H hne)
              rw [card_pair hwy] at hc; omega
            have hc := card_le_card (show univ.image g ⊆ sc.erase v from fun y hy => by
              obtain ⟨t, _, rfl⟩ := mem_image.mp hy; exact (mem_inter.mp (hg t)).2)
            rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe,
                card_union_of_disjoint (hQ_pw (mem_univ Da) (mem_univ Db) hab),
                card_erase_of_mem (mem_filter.mp (mem_inter.mp hsc_in).1).2,
                h3 sc (mem_filter.mp (mem_inter.mp hsc_in).1).1] at hc
            omega
          have hH_sub_V9 : H.biUnion id = star.biUnion id := by
            apply subset_antisymm _ (biUnion_subset_biUnion_of_subset_left id (filter_subset _ _))
            intro w hw; obtain ⟨t, htH, hwt⟩ := mem_biUnion.mp hw
            by_cases hts : t ∈ star
            · exact mem_biUnion.mpr ⟨t, hts, hwt⟩
            · have htQ : t ∈ (univ : Finset Comp).biUnion Q := hQ_disj_union ▸ mem_sdiff.mpr ⟨htH, hts⟩
              obtain ⟨D, _, htD⟩ := mem_biUnion.mp htQ
              have hD_hit : D ∈ hitC := by by_contra h; exact (card_eq_zero.mp (hQ_out0 D h) ▸ htD : t ∈ ∅) |> notMem_empty t
              rw [hhit_eq'] at hD_hit; simp only [mem_insert, mem_singleton] at hD_hit
              rcases hD_hit with rfl | rfl | rfl
              · exact hab_sub_V9 t (mem_union_left _ htD) hwt
              · exact hab_sub_V9 t (mem_union_right _ htD) hwt
              · exact hc_sub_V9 t htD hwt
          rw [hH_sub_V9, hV9_card]
      · -- star.card = 3: 3 components Ca, Cb, Cc each get 1 triple sa, sb, sc in star!
        -- Prove H.card ≤ 11 (actually ≤ 10)!
        have hst3 : star.card = 3 := by omega
        let hitC := univ.filter fun C : Comp => (cFin C ∩ star).Nonempty
        have hhit3 : hitC.card = 3 := by
          have hle3 : hitC.card ≤ 3 := by
            calc hitC.card = ∑ _C ∈ hitC, 1 := by simp
              _ ≤ ∑ C ∈ hitC, (star ∩ cFin C).card := sum_le_sum fun C hC => by
                    have := (mem_filter.mp hC).2; rw [inter_comm]; exact card_pos.mpr this
              _ ≤ star.card := by rw [← hstar_sum]; exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              _ = 3 := hst3
          have hge3 : 3 ≤ hitC.card := hv3
          omega
        obtain ⟨Ca, Cb, Cc, hab, hac, hbc, hhit_eq⟩ := card_eq_three.mp hhit3
        have h1_each (D : Comp) (hD : D ∈ hitC) : (star ∩ cFin D).card = 1 := by
          have hge1 : ∀ C ∈ hitC, 1 ≤ (star ∩ cFin C).card := fun C hC => by
            have := (mem_filter.mp hC).2; rw [inter_comm]; exact card_pos.mpr this
          have hsum := sum_le_sum_of_subset (f := fun C => (star ∩ cFin C).card) (subset_univ hitC)
          rw [hstar_sum, hst3, ← add_sum_erase _ _ hD] at hsum
          have hrest : 2 ≤ ∑ C ∈ hitC.erase D, (star ∩ cFin C).card := by
            calc 2 = (hitC.erase D).card := by rw [card_erase_of_mem hD, hhit3]
              _ = ∑ _C ∈ hitC.erase D, 1 := by simp
              _ ≤ _ := sum_le_sum fun C hC => hge1 C (mem_erase.mp hC).2
          have := hge1 D hD; omega
        obtain ⟨sa, hsa_eq⟩ := card_eq_one.mp (h1_each Ca (by rw [hhit_eq]; simp))
        obtain ⟨sb, hsb_eq⟩ := card_eq_one.mp (h1_each Cb (by rw [hhit_eq]; simp))
        obtain ⟨sc, hsc_eq⟩ := card_eq_one.mp (h1_each Cc (by rw [hhit_eq]; simp))
        have hsa : sa ∈ star ∩ cFin Ca := hsa_eq.symm ▸ mem_singleton_self sa
        have hsb : sb ∈ star ∩ cFin Cb := hsb_eq.symm ▸ mem_singleton_self sb
        have hsc : sc ∈ star ∩ cFin Cc := hsc_eq.symm ▸ mem_singleton_self sc
        let A' := sa.erase v; let B' := sb.erase v; let C' := sc.erase v
        have hA'2 : A'.card = 2 := by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hsa).1).2, h3 sa (mem_filter.mp (mem_inter.mp hsa).1).1]
        have hB'2 : B'.card = 2 := by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hsb).1).2, h3 sb (mem_filter.mp (mem_inter.mp hsb).1).1]
        have hC'2 : C'.card = 2 := by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hsc).1).2, h3 sc (mem_filter.mp (mem_inter.mp hsc).1).1]
        have hAB_dj : Disjoint A' B' := hstar_er_disj (mem_inter.mp hsa).1 (mem_inter.mp hsb).1
          (fun h => disjoint_left.mp (hcFin_disj (mem_univ Ca) (mem_univ Cb) hab) (mem_inter.mp hsa).2 (h ▸ (mem_inter.mp hsb).2))
        have hAC_dj : Disjoint A' C' := hstar_er_disj (mem_inter.mp hsa).1 (mem_inter.mp hsc).1
          (fun h => disjoint_left.mp (hcFin_disj (mem_univ Ca) (mem_univ Cc) hac) (mem_inter.mp hsa).2 (h ▸ (mem_inter.mp hsc).2))
        have hBC_dj : Disjoint B' C' := hstar_er_disj (mem_inter.mp hsb).1 (mem_inter.mp hsc).1
          (fun h => disjoint_left.mp (hcFin_disj (mem_univ Cb) (mem_univ Cc) hbc) (mem_inter.mp hsb).2 (h ▸ (mem_inter.mp hsc).2))
        -- Let X := (H \ star).filter (· ⊆ A' ∪ B' ∪ C')! Every t ∈ X uses 3 cross-pairs, every t ∈ (H \ star) \ X uses ≥ 1 cross-pair!
        let U6 := A' ∪ B' ∪ C'
        let X := (H \ star).filter fun t => t ⊆ U6
        let CP := (A' ×ˢ B') ∪ (A' ×ˢ C') ∪ (B' ×ˢ C')
        -- Wait: count unordered cross-pairs as 2-sets in U6.powersetCard 2 \ (A'.powersetCard 2 ∪ B'.powersetCard 2 ∪ C'.powersetCard 2) (size 15 - 3 = 12)!
        let Cross := U6.powersetCard 2 \ ({A', B', C'} : Space)
        have hCross12 : Cross.card = 12 := by
          have hU6 : U6.card = 6 := by
            rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAC_dj, hBC_dj⟩), card_union_of_disjoint hAB_dj, hA'2, hB'2, hC'2]
          have hsub3 : ({A', B', C'} : Space) ⊆ U6.powersetCard 2 := by
            simp only [insert_subset_iff, singleton_subset_iff, mem_powersetCard]
            exact ⟨⟨subset_union_left.trans subset_union_left, hA'2⟩,
                   ⟨subset_union_right.trans subset_union_left, hB'2⟩, ⟨subset_union_right, hC'2⟩⟩
          have hne_ab' : A' ≠ B' := fun h => by
            obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < A'.card); exact disjoint_left.mp hAB_dj hw (h ▸ hw)
          have hne_ac' : A' ≠ C' := fun h => by
            obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < A'.card); exact disjoint_left.mp hAC_dj hw (h ▸ hw)
          have hne_bc' : B' ≠ C' := fun h => by
            obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < B'.card); exact disjoint_left.mp hBC_dj hw (h ▸ hw)
          rw [card_sdiff_of_subset hsub3, card_powersetCard, hU6,
              card_insert_of_notMem (by simp [hne_ab', hne_ac']), card_pair hne_bc']; decide
        -- For every t ∈ H \ star, (t ∩ U6).powersetCard 2 ⊆ Cross (no pair inside A', B', C' by linearity with sa, sb, sc)!
        have hpair_in_Cross (t : Block) (ht : t ∈ H \ star) : (t ∩ U6).powersetCard 2 ⊆ Cross := fun e he => by
          obtain ⟨he_sub, he2⟩ := mem_powersetCard.mp he
          refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨he_sub.trans inter_subset_right, he2⟩, fun h3' => ?_⟩
          have htH := (mem_sdiff.mp ht).1
          have htv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨htH, h⟩)
          have hcontra (s : Block) (hs : s ∈ star) (heq : e = s.erase v) : False := by
            have hne : t ≠ s := fun h => htv (h ▸ (mem_filter.mp hs).2)
            have hsub : e ⊆ t ∩ s := subset_inter (he_sub.trans inter_subset_left) (heq ▸ erase_subset v s)
            have hc := (card_le_card hsub).trans (hlin t htH s (mem_filter.mp hs).1 hne)
            omega
          simp only [mem_insert, mem_singleton] at h3'
          rcases h3' with h | h | h
          · exact hcontra sa (mem_inter.mp hsa).1 h
          · exact hcontra sb (mem_inter.mp hsb).1 h
          · exact hcontra sc (mem_inter.mp hsc).1 h
        have hpw_cross : (((H \ star : Space) : Set Block)).PairwiseDisjoint fun t => (t ∩ U6).powersetCard 2 := by
          intro t1 ht1 t2 ht2 h12
          rw [Function.onFun, disjoint_left]; intro e he1 he2
          have h1 := mem_powersetCard.mp he1; have h2 := mem_powersetCard.mp he2
          have hsub : e ⊆ t1 ∩ t2 := subset_inter (h1.1.trans inter_subset_left) (h2.1.trans inter_subset_left)
          have hc := (card_le_card hsub).trans (hlin t1 (mem_sdiff.mp ht1).1 t2 (mem_sdiff.mp ht2).1 h12)
          omega
        -- Every t ∈ H \ star has (t ∩ U6).card ≥ 2 (meets at least 2 of A', B', C')!
        have ht_U6_ge2 (t : Block) (ht : t ∈ H \ star) : 2 ≤ (t ∩ U6).card := by
          have htQ : t ∈ (univ : Finset Comp).biUnion Q := hQ_disj_union ▸ ht
          obtain ⟨D, _, htD⟩ := mem_biUnion.mp htQ
          by_cases hDa : D = Ca
          · rw [hDa] at htD
            obtain ⟨b, hb⟩ := hQ_hits Ca t htD sb (mem_sdiff.mpr ⟨(mem_inter.mp hsb).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ Ca) (mem_univ Cb) hab) h (mem_inter.mp hsb).2⟩)
            obtain ⟨c, hc⟩ := hQ_hits Ca t htD sc (mem_sdiff.mpr ⟨(mem_inter.mp hsc).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ Ca) (mem_univ Cc) hac) h (mem_inter.mp hsc).2⟩)
            have hbc' : b ≠ c := fun h => disjoint_left.mp hBC_dj (mem_inter.mp hb).2 (h ▸ (mem_inter.mp hc).2)
            have hsub : ({b, c} : Block) ⊆ t ∩ U6 := by
              simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
              exact ⟨⟨(mem_inter.mp hb).1, mem_union_left _ (mem_union_right _ (mem_inter.mp hb).2)⟩,
                     ⟨(mem_inter.mp hc).1, mem_union_right _ (mem_inter.mp hc).2⟩⟩
            have h := card_le_card hsub; rwa [card_pair hbc'] at h
          · obtain ⟨a, ha⟩ := hQ_hits D t htD sa (mem_sdiff.mpr ⟨(mem_inter.mp hsa).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D) (mem_univ Ca) hDa) h (mem_inter.mp hsa).2⟩)
            by_cases hDb : D = Cb
            · rw [hDb] at htD
              obtain ⟨c, hc⟩ := hQ_hits Cb t htD sc (mem_sdiff.mpr ⟨(mem_inter.mp hsc).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ Cb) (mem_univ Cc) hbc) h (mem_inter.mp hsc).2⟩)
              have hac' : a ≠ c := fun h => disjoint_left.mp hAC_dj (mem_inter.mp ha).2 (h ▸ (mem_inter.mp hc).2)
              have hsub : ({a, c} : Block) ⊆ t ∩ U6 := by
                simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
                exact ⟨⟨(mem_inter.mp ha).1, mem_union_left _ (mem_union_left _ (mem_inter.mp ha).2)⟩,
                       ⟨(mem_inter.mp hc).1, mem_union_right _ (mem_inter.mp hc).2⟩⟩
              have h := card_le_card hsub; rwa [card_pair hac'] at h
            · obtain ⟨b, hb⟩ := hQ_hits D t htD sb (mem_sdiff.mpr ⟨(mem_inter.mp hsb).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D) (mem_univ Cb) hDb) h (mem_inter.mp hsb).2⟩)
              have hab' : a ≠ b := fun h => disjoint_left.mp hAB_dj (mem_inter.mp ha).2 (h ▸ (mem_inter.mp hb).2)
              have hsub : ({a, b} : Block) ⊆ t ∩ U6 := by
                simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
                exact ⟨⟨(mem_inter.mp ha).1, mem_union_left _ (mem_union_left _ (mem_inter.mp ha).2)⟩,
                       ⟨(mem_inter.mp hb).1, mem_union_left _ (mem_union_right _ (mem_inter.mp hb).2)⟩⟩
              have h := card_le_card hsub; rwa [card_pair hab'] at h
        have hcross_bound : 2 * X.card + (H \ star).card ≤ 12 := by
          have hle := card_le_card (biUnion_subset.mpr hpair_in_Cross)
          rw [card_biUnion hpw_cross, hCross12] at hle
          have hsp := (sum_filter_add_sum_filter_not (H \ star) (fun t => t ⊆ U6) (fun t => ((t ∩ U6).powersetCard 2).card)).symm
          have hX3 : 3 * X.card ≤ ∑ t ∈ X, ((t ∩ U6).powersetCard 2).card := by
            calc 3 * X.card = ∑ _t ∈ X, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum fun t ht => by
                    rw [inter_eq_left.mpr (mem_filter.mp ht).2, card_powersetCard, h3 t (mem_sdiff.mp (mem_filter.mp ht).1).1]; decide
          have hNX1 : ((H \ star).filter fun t => ¬ t ⊆ U6).card ≤ ∑ t ∈ (H \ star).filter (fun t => ¬ t ⊆ U6), ((t ∩ U6).powersetCard 2).card := by
            calc _ = ∑ _t ∈ (H \ star).filter (fun t => ¬ t ⊆ U6), 1 := by simp
              _ ≤ _ := sum_le_sum fun t ht => by
                    have hge2 := ht_U6_ge2 t (mem_filter.mp ht).1
                    rw [card_powersetCard]
                    have : 2 ≤ (t ∩ U6).card := hge2
                    have : (t ∩ U6).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3 t (mem_sdiff.mp (mem_filter.mp ht).1).1))
                    interval_cases (t ∩ U6).card <;> decide
          have hcf := card_filter_add_card_filter_not (s := H \ star) (p := fun t => t ⊆ U6)
          change X.card + ((H \ star).filter fun t => ¬ t ⊆ U6).card = (H \ star).card at hcf
          change ∑ t ∈ H \ star, ((t ∩ U6).powersetCard 2).card =
            (∑ t ∈ X, ((t ∩ U6).powersetCard 2).card) +
            ∑ t ∈ (H \ star).filter (fun t => ¬ t ⊆ U6), ((t ∩ U6).powersetCard 2).card at hsp
          omega
        -- Any D ∉ {Ca, Cb, Cc} has Q D ⊆ X (since (star \ cFin D).card = 3)!
        have hQ_out_sub_X (D : Comp) (hD : D ∉ hitC) : Q D ⊆ X := fun t ht => by
          have h0 : (star ∩ cFin D).card = 0 := card_eq_zero.mpr (by
            rw [inter_comm]; exact not_nonempty_iff_eq_empty.mp (by simpa [hitC] using hD))
          have h3s : (star \ cFin D).card = 3 := by have := hstar_part D; omega
          have htU : t ⊆ U6 := fun w hw => by
            obtain ⟨s, hs, hws⟩ := mem_biUnion.mp (hQ_sub_star_of_3 D h3s t ht hw)
            have hs_m : s ∈ ({sa, sb, sc} : Space) := by
              have hsub3 : ({sa, sb, sc} : Space) ⊆ star := by
                simp [insert_subset_iff, (mem_inter.mp hsa).1, (mem_inter.mp hsb).1, (mem_inter.mp hsc).1]
              have hne1 : sa ≠ sb := fun h => disjoint_left.mp (hcFin_disj (mem_univ Ca) (mem_univ Cb) hab) (mem_inter.mp hsa).2 (h ▸ (mem_inter.mp hsb).2)
              have hne2 : sa ≠ sc := fun h => disjoint_left.mp (hcFin_disj (mem_univ Ca) (mem_univ Cc) hac) (mem_inter.mp hsa).2 (h ▸ (mem_inter.mp hsc).2)
              have hne3 : sb ≠ sc := fun h => disjoint_left.mp (hcFin_disj (mem_univ Cb) (mem_univ Cc) hbc) (mem_inter.mp hsb).2 (h ▸ (mem_inter.mp hsc).2)
              have heq3 : ({sa, sb, sc} : Space) = star := eq_of_subset_of_card_le hsub3
                (by rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3, hst3])
              exact heq3.symm ▸ (mem_sdiff.mp hs).1
            simp only [mem_insert, mem_singleton] at hs_m
            rcases hs_m with rfl | rfl | rfl
            · exact mem_union_left _ (mem_union_left _ hws)
            · exact mem_union_left _ (mem_union_right _ hws)
            · exact mem_union_right _ hws
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hcFin_sub D (mem_sdiff.mp ht).1, (mem_sdiff.mp ht).2⟩, htU⟩
        -- Pairwise bound for (Q D1 \ X, Q D2 \ X) for any permutation (D1, D2, D3) of {Ca, Cb, Cc}: their sum is ≤ 4!
        have hstar_eq3 : ({sa, sb, sc} : Space) = star := by
          have hne1 : sa ≠ sb := fun h => disjoint_left.mp (hcFin_disj (mem_univ Ca) (mem_univ Cb) hab) (mem_inter.mp hsa).2 (h ▸ (mem_inter.mp hsb).2)
          have hne2 : sa ≠ sc := fun h => disjoint_left.mp (hcFin_disj (mem_univ Ca) (mem_univ Cc) hac) (mem_inter.mp hsa).2 (h ▸ (mem_inter.mp hsc).2)
          have hne3 : sb ≠ sc := fun h => disjoint_left.mp (hcFin_disj (mem_univ Cb) (mem_univ Cc) hbc) (mem_inter.mp hsb).2 (h ▸ (mem_inter.mp hsc).2)
          exact eq_of_subset_of_card_le
            (by simp [insert_subset_iff, (mem_inter.mp hsa).1, (mem_inter.mp hsb).1, (mem_inter.mp hsc).1])
            (by rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3, hst3])
        have hser_sub_U6 (s : Block) (hs : s ∈ star) : s.erase v ⊆ U6 := by
          have hsm : s ∈ ({sa, sb, sc} : Space) := hstar_eq3.symm ▸ hs
          simp only [mem_insert, mem_singleton] at hsm
          rcases hsm with rfl | rfl | rfl
          · exact subset_union_left.trans subset_union_left
          · exact subset_union_right.trans subset_union_left
          · exact subset_union_right
        have hpair_out (D1 D2 D3 : Comp) (h12 : D1 ≠ D2) (h13 : D1 ≠ D3) (h23 : D2 ≠ D3)
            (s1 s2 s3 : Block) (hs1 : s1 ∈ star ∩ cFin D1) (hs2 : s2 ∈ star ∩ cFin D2) (hs3 : s3 ∈ star ∩ cFin D3) :
            (Q D1 \ X).card + (Q D2 \ X).card ≤ 4 := by
          let S1 := s1.erase v; let S2 := s2.erase v; let S3 := s3.erase v
          have hS1_2 : S1.card = 2 := by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hs1).1).2, h3 s1 (mem_filter.mp (mem_inter.mp hs1).1).1]
          have hS2_2 : S2.card = 2 := by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hs2).1).2, h3 s2 (mem_filter.mp (mem_inter.mp hs2).1).1]
          have hS3_2 : S3.card = 2 := by rw [card_erase_of_mem (mem_filter.mp (mem_inter.mp hs3).1).2, h3 s3 (mem_filter.mp (mem_inter.mp hs3).1).1]
          obtain ⟨c1, c2, hc12, hS3_eq⟩ := card_eq_two.mp hS3_2
          have hdj12 : Disjoint S1 S2 := hstar_er_disj (mem_inter.mp hs1).1 (mem_inter.mp hs2).1
            (fun h => disjoint_left.mp (hcFin_disj (mem_univ D1) (mem_univ D2) h12) (mem_inter.mp hs1).2 (h ▸ (mem_inter.mp hs2).2))
          have hdj13 : Disjoint S1 S3 := hstar_er_disj (mem_inter.mp hs1).1 (mem_inter.mp hs3).1
            (fun h => disjoint_left.mp (hcFin_disj (mem_univ D1) (mem_univ D3) h13) (mem_inter.mp hs1).2 (h ▸ (mem_inter.mp hs3).2))
          have hdj23 : Disjoint S2 S3 := hstar_er_disj (mem_inter.mp hs2).1 (mem_inter.mp hs3).1
            (fun h => disjoint_left.mp (hcFin_disj (mem_univ D2) (mem_univ D3) h23) (mem_inter.mp hs2).2 (h ▸ (mem_inter.mp hs3).2))
          have hdecomp (Da' Db' : Comp) (hab' : Da' ≠ Db') (hac' : Da' ≠ D3) (hbc' : Db' ≠ D3) (sb' : Block)
              (hsb' : sb' ∈ star ∩ cFin Db') (t : Block) (ht : t ∈ Q Da' \ X) :
              ∃ b ∈ sb'.erase v, ∃ c ∈ S3, ∃ w ∉ U6, t = {b, c, w} := by
            have htQ := (mem_sdiff.mp ht).1
            have htH := hcFin_sub Da' (mem_sdiff.mp htQ).1
            have ht_notX : ¬ t ⊆ U6 := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htH, (mem_sdiff.mp htQ).2⟩, h⟩)
            obtain ⟨b, hb⟩ := hQ_hits Da' t htQ sb' (mem_sdiff.mpr ⟨(mem_inter.mp hsb').1, fun h => disjoint_left.mp (hcFin_disj (mem_univ Da') (mem_univ Db') hab') h (mem_inter.mp hsb').2⟩)
            obtain ⟨c, hc⟩ := hQ_hits Da' t htQ s3 (mem_sdiff.mpr ⟨(mem_inter.mp hs3).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ Da') (mem_univ D3) hac') h (mem_inter.mp hs3).2⟩)
            obtain ⟨w, hwt, hw_nU⟩ := not_subset.mp ht_notX
            have hbc_ne : b ≠ c := fun h => disjoint_left.mp
              (hstar_er_disj (mem_inter.mp hsb').1 (mem_inter.mp hs3).1
                (fun heq => disjoint_left.mp (hcFin_disj (mem_univ Db') (mem_univ D3) hbc') (mem_inter.mp hsb').2 (heq ▸ (mem_inter.mp hs3).2)))
              (mem_inter.mp hb).2 (h ▸ (mem_inter.mp hc).2)
            have hbw : b ≠ w := fun h => hw_nU (hser_sub_U6 sb' (mem_inter.mp hsb').1 (h ▸ (mem_inter.mp hb).2))
            have hcw : c ≠ w := fun h => hw_nU (hser_sub_U6 s3 (mem_inter.mp hs3).1 (h ▸ (mem_inter.mp hc).2))
            refine ⟨b, (mem_inter.mp hb).2, c, (mem_inter.mp hc).2, w, hw_nU, (eq_of_subset_of_card_le ?_ ?_).symm⟩
            · simp [insert_subset_iff, (mem_inter.mp hb).1, (mem_inter.mp hc).1, hwt]
            · rw [card_insert_of_notMem (by simp [hbc_ne, hbw]), card_pair hcw, h3 t htH]
          -- Split Q D1 \ X by whether c1 ∈ t or c2 ∈ t (and similarly Q D2 \ X)!
          have hnot_both_c (D : Comp) (t : Block) (ht : t ∈ Q D \ X) : ¬ (c1 ∈ t ∧ c2 ∈ t) := fun ⟨h1, h2⟩ => by
            have htQ := (mem_sdiff.mp ht).1
            have htH := hcFin_sub D (mem_sdiff.mp htQ).1
            have hne : t ≠ s3 := fun h => (mem_sdiff.mp htQ).2 (h ▸ (mem_inter.mp hs3).1)
            have hsub : ({c1, c2} : Block) ⊆ t ∩ s3 := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with hz | hz
              · rw [hz]; exact mem_inter.mpr ⟨h1, (mem_erase.mp (hS3_eq.symm ▸ by simp : c1 ∈ S3)).2⟩
              · rw [hz]; exact mem_inter.mpr ⟨h2, (mem_erase.mp (hS3_eq.symm ▸ by simp : c2 ∈ S3)).2⟩
            have hc := (card_le_card hsub).trans (hlin t htH s3 (mem_filter.mp (mem_inter.mp hs3).1).1 hne)
            rw [card_pair hc12] at hc; omega
          have hpart_c (Da' Db' : Comp) (hab' : Da' ≠ Db') (hac' : Da' ≠ D3) (hbc' : Db' ≠ D3) (sb' : Block)
              (hsb' : sb' ∈ star ∩ cFin Db') :
              ((Q Da' \ X).filter (c1 ∈ ·)).card + ((Q Da' \ X).filter (c2 ∈ ·)).card = (Q Da' \ X).card := by
            rw [← card_union_of_disjoint (disjoint_left.mpr fun t h1 h2 => hnot_both_c Da' t (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)]
            congr 1; ext t; simp only [mem_union, mem_filter]
            refine ⟨fun h => h.elim And.left And.left, fun ht => ?_⟩
            obtain ⟨b, _, c, hc, w, _, hteq⟩ := hdecomp Da' Db' hab' hac' hbc' sb' hsb' t ht
            rw [hS3_eq] at hc; rcases mem_insert.mp hc with rfl | hc'
            · exact Or.inl ⟨ht, by rw [hteq]; simp⟩
            · rw [mem_singleton.mp hc'] at hteq; exact Or.inr ⟨ht, by rw [hteq]; simp⟩
          -- For opp pair (x, y) ∈ {(c1, c2), (c2, c1)}: |Q1_x| + |Q2_y| ≤ 2!
          have hopp (x y : V) (hxy : x ≠ y) (hxS : x ∈ S3) (hyS : y ∈ S3) :
              ((Q D1 \ X).filter (x ∈ ·)).card + ((Q D2 \ X).filter (y ∈ ·)).card ≤ 2 := by
            -- Each side has size ≤ 2 (hits x and 2-set S2, or hits y and 2-set S1)!
            have h1_le2 : ((Q D1 \ X).filter (x ∈ ·)).card ≤ 2 := by
              have hex (t : ↑((Q D1 \ X).filter (x ∈ ·))) : ∃ b ∈ S2, b ∈ t.1 := by
                obtain ⟨b, hb⟩ := hQ_hits D1 t.1 (mem_sdiff.mp (mem_filter.mp t.2).1).1 s2
                  (mem_sdiff.mpr ⟨(mem_inter.mp hs2).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D1) (mem_univ D2) h12) h (mem_inter.mp hs2).2⟩)
                exact ⟨b, (mem_inter.mp hb).2, (mem_inter.mp hb).1⟩
              choose g hg1 hg2 using hex
              have hinj : Function.Injective g := fun t1 t2 heq => Subtype.ext <| by
                by_contra hne
                have hxb : x ≠ g t1 := fun h => disjoint_left.mp hdj23 (h ▸ hg1 t1) hxS
                have hsub : ({x, g t1} : Block) ⊆ t1.1 ∩ t2.1 := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact mem_inter.mpr ⟨(mem_filter.mp t1.2).2, (mem_filter.mp t2.2).2⟩
                  · exact mem_inter.mpr ⟨hg2 t1, heq ▸ hg2 t2⟩
                have hc := (card_le_card hsub).trans (hlin t1.1 (hcFin_sub D1 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp t1.2).1).1).1)
                  t2.1 (hcFin_sub D1 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp t2.2).1).1).1) hne)
                rw [card_pair hxb] at hc; omega
              have h := card_le_card (show univ.image g ⊆ S2 from fun b hb => by obtain ⟨t, _, rfl⟩ := mem_image.mp hb; exact hg1 t)
              rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hS2_2] at h; exact h
            have h2_le2 : ((Q D2 \ X).filter (y ∈ ·)).card ≤ 2 := by
              have hex (u : ↑((Q D2 \ X).filter (y ∈ ·))) : ∃ a ∈ S1, a ∈ u.1 := by
                obtain ⟨a, ha⟩ := hQ_hits D2 u.1 (mem_sdiff.mp (mem_filter.mp u.2).1).1 s1
                  (mem_sdiff.mpr ⟨(mem_inter.mp hs1).1, fun h => disjoint_left.mp (hcFin_disj (mem_univ D2) (mem_univ D1) h12.symm) h (mem_inter.mp hs1).2⟩)
                exact ⟨a, (mem_inter.mp ha).2, (mem_inter.mp ha).1⟩
              choose g hg1 hg2 using hex
              have hinj : Function.Injective g := fun u1 u2 heq => Subtype.ext <| by
                by_contra hne
                have hya : y ≠ g u1 := fun h => disjoint_left.mp hdj13 (h ▸ hg1 u1) hyS
                have hsub : ({y, g u1} : Block) ⊆ u1.1 ∩ u2.1 := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact mem_inter.mpr ⟨(mem_filter.mp u1.2).2, (mem_filter.mp u2.2).2⟩
                  · exact mem_inter.mpr ⟨hg2 u1, heq ▸ hg2 u2⟩
                have hc := (card_le_card hsub).trans (hlin u1.1 (hcFin_sub D2 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp u1.2).1).1).1)
                  u2.1 (hcFin_sub D2 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp u2.2).1).1).1) hne)
                rw [card_pair hya] at hc; omega
              have h := card_le_card (show univ.image g ⊆ S1 from fun a ha => by obtain ⟨u, _, rfl⟩ := mem_image.mp ha; exact hg1 u)
              rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hS1_2] at h; exact h
            -- If BOTH sides are nonempty, they CANNOT have sum ≥ 3: any t in side 1 and u in side 2 MUST share their unique outside-U6 vertex w!
            -- So if side 1 has 2 distinct triples t1, t2 (both containing x), they share the SAME w as u (side 2) → {x, w} ⊆ t1 ∩ t2, contradicting linearity!
            by_contra! hge3
            have hside (t u : Block) (ht : t ∈ (Q D1 \ X).filter (x ∈ ·)) (hu : u ∈ (Q D2 \ X).filter (y ∈ ·)) :
                ∃ w ∉ U6, w ∈ t ∧ w ∈ u := by
              obtain ⟨b, hbS, c, hcS, w1, hw1, hteq⟩ := hdecomp D1 D2 h12 h13 h23 s2 hs2 t (mem_filter.mp ht).1
              obtain ⟨a, haS, c', hc'S, w2, hw2, hueq⟩ := hdecomp D2 D1 h12.symm h23 h13 s1 hs1 u (mem_filter.mp hu).1
              have hcx : c = x := by
                have hxt : x ∈ ({b, c, w1} : Block) := hteq ▸ (mem_filter.mp ht).2
                simp only [mem_insert, mem_singleton] at hxt
                rcases hxt with h | h | h
                · exact (disjoint_left.mp hdj23 (h ▸ hbS) hxS).elim
                · exact h.symm
                · exact (hw1 (hser_sub_U6 s3 (mem_inter.mp hs3).1 (h ▸ hxS))).elim
              have hc'y : c' = y := by
                have hyu : y ∈ ({a, c', w2} : Block) := hueq ▸ (mem_filter.mp hu).2
                simp only [mem_insert, mem_singleton] at hyu
                rcases hyu with h | h | h
                · exact (disjoint_left.mp hdj13 (h ▸ haS) hyS).elim
                · exact h.symm
                · exact (hw2 (hser_sub_U6 s3 (mem_inter.mp hs3).1 (h ▸ hyS))).elim
              obtain ⟨z, hz⟩ := hcFin_meet D1 D2 h12 t (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp ht).1).1).1
                u (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hu).1).1).1
              have hzt := (mem_inter.mp hz).1; have hzu := (mem_inter.mp hz).2
              rw [hteq, hcx] at hzt; rw [hueq, hc'y] at hzu
              simp only [mem_insert, mem_singleton] at hzt hzu
              rcases hzt with rfl | rfl | rfl <;> rcases hzu with h' | h' | h'
              · exact (disjoint_left.mp hdj12 (h' ▸ haS) hbS).elim
              · exact (disjoint_left.mp hdj23 hbS (h' ▸ hyS)).elim
              · exact (hw2 (hser_sub_U6 s2 (mem_inter.mp hs2).1 (h' ▸ hbS))).elim
              · exact (disjoint_left.mp hdj13 (h' ▸ haS) hxS).elim
              · exact (hxy h').elim
              · exact (hw2 (hser_sub_U6 s3 (mem_inter.mp hs3).1 (h' ▸ hxS))).elim
              · exact (hw1 (hser_sub_U6 s1 (mem_inter.mp hs1).1 (h' ▸ haS))).elim
              · exact (hw1 (hser_sub_U6 s3 (mem_inter.mp hs3).1 (h' ▸ hyS))).elim
              · exact ⟨z, hw1, by rw [hteq]; simp, by rw [hueq, ← h']; simp⟩
            by_cases h12' : 2 ≤ ((Q D1 \ X).filter (x ∈ ·)).card
            · obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < ((Q D1 \ X).filter (x ∈ ·)).card)
              obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((Q D2 \ X).filter (y ∈ ·)).card)
              obtain ⟨a, haS, c', hc'S, wu, hwu, hueq⟩ := hdecomp D2 D1 h12.symm h23 h13 s1 hs1 u (mem_filter.mp hu).1
              have hwu_in (t : Block) (ht : t ∈ (Q D1 \ X).filter (x ∈ ·)) : wu ∈ t := by
                obtain ⟨w, hw_nU, hwt, hwu'⟩ := hside t u ht hu
                rw [hueq] at hwu'; simp only [mem_insert, mem_singleton] at hwu'
                rcases hwu' with h | h | h
                · exact (hw_nU (hser_sub_U6 s1 (mem_inter.mp hs1).1 (h ▸ haS))).elim
                · exact (hw_nU (hser_sub_U6 s3 (mem_inter.mp hs3).1 (h ▸ hc'S))).elim
                · rwa [← h]
              have hxwu : x ≠ wu := fun h => hwu (hser_sub_U6 s3 (mem_inter.mp hs3).1 (h ▸ hxS))
              have hsub : ({x, wu} : Block) ⊆ t1 ∩ t2 := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
                · exact mem_inter.mpr ⟨hwu_in t1 ht1, hwu_in t2 ht2⟩
              have hc := (card_le_card hsub).trans (hlin t1 (hcFin_sub D1 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp ht1).1).1).1)
                t2 (hcFin_sub D1 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp ht2).1).1).1) ht12)
              rw [card_pair hxwu] at hc; omega
            · obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < ((Q D2 \ X).filter (y ∈ ·)).card)
              obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < ((Q D1 \ X).filter (x ∈ ·)).card)
              obtain ⟨b, hbS, c, hcS, wt, hwt, hteq⟩ := hdecomp D1 D2 h12 h13 h23 s2 hs2 t (mem_filter.mp ht).1
              have hwt_in (u : Block) (hu : u ∈ (Q D2 \ X).filter (y ∈ ·)) : wt ∈ u := by
                obtain ⟨w, hw_nU, hwt', hwu⟩ := hside t u ht hu
                rw [hteq] at hwt'; simp only [mem_insert, mem_singleton] at hwt'
                rcases hwt' with h | h | h
                · exact (hw_nU (hser_sub_U6 s2 (mem_inter.mp hs2).1 (h ▸ hbS))).elim
                · exact (hw_nU (hser_sub_U6 s3 (mem_inter.mp hs3).1 (h ▸ hcS))).elim
                · rwa [← h]
              have hywt : y ≠ wt := fun h => hwt (hser_sub_U6 s3 (mem_inter.mp hs3).1 (h ▸ hyS))
              have hsub : ({y, wt} : Block) ⊆ u1 ∩ u2 := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact mem_inter.mpr ⟨(mem_filter.mp hu1).2, (mem_filter.mp hu2).2⟩
                · exact mem_inter.mpr ⟨hwt_in u1 hu1, hwt_in u2 hu2⟩
              have hc := (card_le_card hsub).trans (hlin u1 (hcFin_sub D2 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hu1).1).1).1)
                u2 (hcFin_sub D2 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hu2).1).1).1) hu12)
              rw [card_pair hywt] at hc; omega
          have hp1 := hpart_c D1 D2 h12 h13 h23 s2 hs2
          have hp2 := hpart_c D2 D1 h12.symm h23 h13 s1 hs1
          have ho1 := hopp c1 c2 hc12 (hS3_eq.symm ▸ by simp) (hS3_eq.symm ▸ by simp)
          have ho2 := hopp c2 c1 hc12.symm (hS3_eq.symm ▸ by simp) (hS3_eq.symm ▸ by simp)
          omega
        -- Apply hpair_out to all 3 pairs of (Ca, Cb, Cc): sum ≤ 6, plus X.card + 3, AND 2*X.card + (H \ star).card ≤ 12!
        have hp_ab := hpair_out Ca Cb Cc hab hac hbc sa sb sc hsa hsb hsc
        have hp_ac := hpair_out Ca Cc Cb hac hab hbc.symm sa sc sb hsa hsc hsb
        have hp_bc := hpair_out Cb Cc Ca hbc hab.symm hac.symm sb sc sa hsb hsc hsa
        have hNX_eq : (H \ star) \ X = (Q Ca \ X) ∪ (Q Cb \ X) ∪ (Q Cc \ X) := by
          ext t; simp only [mem_sdiff, mem_union]
          constructor
          · intro ⟨htS, htNX⟩
            have htQ : t ∈ (univ : Finset Comp).biUnion Q := hQ_disj_union ▸ mem_sdiff.mpr htS
            obtain ⟨D, _, htD⟩ := mem_biUnion.mp htQ
            have hD_hit : D ∈ hitC := by by_contra h; exact htNX (hQ_out_sub_X D h htD)
            rw [hhit_eq] at hD_hit; simp only [mem_insert, mem_singleton] at hD_hit
            rcases hD_hit with rfl | rfl | rfl
            · exact Or.inl (Or.inl ⟨htD, htNX⟩)
            · exact Or.inl (Or.inr ⟨htD, htNX⟩)
            · exact Or.inr ⟨htD, htNX⟩
          · rintro ((⟨ht, hn⟩ | ⟨ht, hn⟩) | ⟨ht, hn⟩)
            · exact ⟨⟨hcFin_sub Ca (mem_sdiff.mp ht).1, (mem_sdiff.mp ht).2⟩, hn⟩
            · exact ⟨⟨hcFin_sub Cb (mem_sdiff.mp ht).1, (mem_sdiff.mp ht).2⟩, hn⟩
            · exact ⟨⟨hcFin_sub Cc (mem_sdiff.mp ht).1, (mem_sdiff.mp ht).2⟩, hn⟩
        have hNX_le6 : ((H \ star) \ X).card ≤ 6 := by
          rw [hNX_eq, card_union_of_disjoint (disjoint_union_left.mpr ⟨(hQ_pw (mem_univ Ca) (mem_univ Cc) hac).mono sdiff_subset sdiff_subset,
                (hQ_pw (mem_univ Cb) (mem_univ Cc) hbc).mono sdiff_subset sdiff_subset⟩),
              card_union_of_disjoint ((hQ_pw (mem_univ Ca) (mem_univ Cb) hab).mono sdiff_subset sdiff_subset)]
          omega
        have hsp_X := card_sdiff_add_card_eq_card (filter_subset (fun t => t ⊆ U6) (H \ star))
        change ((H \ star) \ X).card + X.card = (H \ star).card at hsp_X
        have hHs := card_sdiff_add_card_eq_card (filter_subset (v ∈ ·) H)
        change (H \ star).card + star.card = H.card at hHs
        -- From 2*X + (H\star) ≤ 12 and (H\star) = ((H\star)\X) + X ≤ 6 + X:
        -- 3*(H\star) = 2*(H\star) + (H\star) ≤ 2*(6 + X) + (12 - 2*X) = 24 -> (H\star) ≤ 8 -> H.card ≤ 11!
        exact ⟨by omega, fun h12 => by omega⟩
  · -- Case 2: NO vertex v belongs to triples in ≥ 3 distinct components! Prove H.card ≤ 10!
    push Not at hexv
    have hno3v (v : V) : (univ.filter fun C : Comp => (cFin C ∩ H.filter (v ∈ ·)).Nonempty).card ≤ 2 := by
      have := hexv v; omega
    -- Pick 3 distinct components Ca, Cb, Cc and A ∈ Ca, B ∈ Cb, C ∈ Cc!
    have hC3 : 3 ≤ (univ : Finset Comp).card := by rw [card_univ]; exact h3c
    obtain ⟨Ca, hCa⟩ := card_pos.mp (by omega : 0 < (univ : Finset Comp).card)
    obtain ⟨Cb, hCb⟩ := card_pos.mp (by rw [card_erase_of_mem hCa]; omega : 0 < ((univ : Finset Comp).erase Ca).card)
    obtain ⟨Cc, hCc⟩ := card_pos.mp (by rw [card_erase_of_mem hCb, card_erase_of_mem hCa]; omega :
      0 < (((univ : Finset Comp).erase Ca).erase Cb).card)
    have hab : Ca ≠ Cb := (mem_erase.mp hCb).1.symm
    have hac : Ca ≠ Cc := (mem_erase.mp (mem_erase.mp hCc).2).1.symm
    have hbc : Cb ≠ Cc := (mem_erase.mp hCc).1.symm
    obtain ⟨A, hA⟩ := hcFin_ne Ca; obtain ⟨B, hB⟩ := hcFin_ne Cb; obtain ⟨C, hC'⟩ := hcFin_ne Cc
    obtain ⟨z, hz⟩ := hcFin_meet Ca Cb hab A hA B hB
    obtain ⟨x, hx⟩ := hcFin_meet Cb Cc hbc B hB C hC'
    obtain ⟨y, hy⟩ := hcFin_meet Ca Cc hac A hA C hC'
    -- No vertex lies in all 3 of Ca, Cb, Cc!
    have hnot_in_3 (D1 D2 D3 : Comp) (h12 : D1 ≠ D2) (h13 : D1 ≠ D3) (h23 : D2 ≠ D3)
        (v : V) (t1 : Block) (ht1 : t1 ∈ cFin D1) (hv1 : v ∈ t1)
        (t2 : Block) (ht2 : t2 ∈ cFin D2) (hv2 : v ∈ t2)
        (t3 : Block) (ht3 : t3 ∈ cFin D3) (hv3 : v ∈ t3) : False := by
      have hsub : ({D1, D2, D3} : Finset Comp) ⊆ univ.filter fun D : Comp => (cFin D ∩ H.filter (v ∈ ·)).Nonempty := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ, true_and]
        exact ⟨⟨t1, mem_inter.mpr ⟨ht1, mem_filter.mpr ⟨hcFin_sub D1 ht1, hv1⟩⟩⟩,
               ⟨t2, mem_inter.mpr ⟨ht2, mem_filter.mpr ⟨hcFin_sub D2 ht2, hv2⟩⟩⟩,
               ⟨t3, mem_inter.mpr ⟨ht3, mem_filter.mpr ⟨hcFin_sub D3 ht3, hv3⟩⟩⟩⟩
      have h := (card_le_card hsub).trans (hno3v v)
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] at h; omega
    have hxy : x ≠ y := fun h => hnot_in_3 Ca Cb Cc hab hac hbc y A hA (mem_inter.mp hy).1 B hB (h ▸ (mem_inter.mp hx).1) C hC' (mem_inter.mp hy).2
    have hxz : x ≠ z := fun h => hnot_in_3 Ca Cb Cc hab hac hbc z A hA (mem_inter.mp hz).1 B hB (mem_inter.mp hz).2 C hC' (h ▸ (mem_inter.mp hx).2)
    have hyz : y ≠ z := fun h => hnot_in_3 Ca Cb Cc hab hac hbc z A hA (mem_inter.mp hz).1 B hB (mem_inter.mp hz).2 C hC' (h ▸ (mem_inter.mp hy).2)
    obtain ⟨a, ha_eq⟩ := card_eq_one.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hyz.symm, (mem_inter.mp hz).1⟩), card_erase_of_mem (mem_inter.mp hy).1,
          h3 A (hcFin_sub Ca hA)] : ((A.erase y).erase z).card = 1)
    obtain ⟨b, hb_eq⟩ := card_eq_one.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxz, (mem_inter.mp hx).1⟩), card_erase_of_mem (mem_inter.mp hz).2,
          h3 B (hcFin_sub Cb hB)] : ((B.erase z).erase x).card = 1)
    obtain ⟨c, hc_eq⟩ := card_eq_one.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, (mem_inter.mp hy).2⟩), card_erase_of_mem (mem_inter.mp hx).2,
          h3 C (hcFin_sub Cc hC')] : ((C.erase x).erase y).card = 1)
    have hA_eq : A = {y, z, a} := by
      have haA : a ∈ A := (mem_erase.mp (mem_erase.mp (ha_eq.symm ▸ mem_singleton_self a)).2).2
      have hay : a ≠ y := (mem_erase.mp (mem_erase.mp (ha_eq.symm ▸ mem_singleton_self a)).2).1
      have haz : a ≠ z := (mem_erase.mp (ha_eq.symm ▸ mem_singleton_self a)).1
      exact (eq_of_subset_of_card_le (by simp [insert_subset_iff, (mem_inter.mp hy).1, (mem_inter.mp hz).1, haA])
        (by rw [card_insert_of_notMem (by simp [hyz, hay.symm]), card_pair haz.symm, h3 A (hcFin_sub Ca hA)])).symm
    have hB_eq : B = {z, x, b} := by
      have hbB : b ∈ B := (mem_erase.mp (mem_erase.mp (hb_eq.symm ▸ mem_singleton_self b)).2).2
      have hbz : b ≠ z := (mem_erase.mp (mem_erase.mp (hb_eq.symm ▸ mem_singleton_self b)).2).1
      have hbx : b ≠ x := (mem_erase.mp (hb_eq.symm ▸ mem_singleton_self b)).1
      exact (eq_of_subset_of_card_le (by simp [insert_subset_iff, (mem_inter.mp hz).2, (mem_inter.mp hx).1, hbB])
        (by rw [card_insert_of_notMem (by simp [hxz.symm, hbz.symm]), card_pair hbx.symm, h3 B (hcFin_sub Cb hB)])).symm
    have hC_eq : C = {x, y, c} := by
      have hcC : c ∈ C := (mem_erase.mp (mem_erase.mp (hc_eq.symm ▸ mem_singleton_self c)).2).2
      have hcx : c ≠ x := (mem_erase.mp (mem_erase.mp (hc_eq.symm ▸ mem_singleton_self c)).2).1
      have hcy : c ≠ y := (mem_erase.mp (hc_eq.symm ▸ mem_singleton_self c)).1
      exact (eq_of_subset_of_card_le (by simp [insert_subset_iff, (mem_inter.mp hx).2, (mem_inter.mp hy).2, hcC])
        (by rw [card_insert_of_notMem (by simp [hxy, hcx.symm]), card_pair hcy.symm, h3 C (hcFin_sub Cc hC')])).symm
    have hdisj_6 : a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ c ≠ x ∧ c ≠ y ∧ c ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      have haA : a ∈ A := by rw [hA_eq]; simp
      have hbB : b ∈ B := by rw [hB_eq]; simp
      have hcC : c ∈ C := by rw [hC_eq]; simp
      have hax : a ≠ x := fun h => hnot_in_3 Ca Cb Cc hab hac hbc x A hA (h ▸ haA) B hB (mem_inter.mp hx).1 C hC' (mem_inter.mp hx).2
      have hay : a ≠ y := (mem_erase.mp (mem_erase.mp (ha_eq.symm ▸ mem_singleton_self a)).2).1
      have haz : a ≠ z := (mem_erase.mp (ha_eq.symm ▸ mem_singleton_self a)).1
      have hbx : b ≠ x := (mem_erase.mp (hb_eq.symm ▸ mem_singleton_self b)).1
      have hby : b ≠ y := fun h => hnot_in_3 Ca Cb Cc hab hac hbc y A hA (mem_inter.mp hy).1 B hB (h ▸ hbB) C hC' (mem_inter.mp hy).2
      have hbz : b ≠ z := (mem_erase.mp (mem_erase.mp (hb_eq.symm ▸ mem_singleton_self b)).2).1
      have hcx : c ≠ x := (mem_erase.mp (mem_erase.mp (hc_eq.symm ▸ mem_singleton_self c)).2).1
      have hcy : c ≠ y := (mem_erase.mp (hc_eq.symm ▸ mem_singleton_self c)).1
      have hcz : c ≠ z := fun h => hnot_in_3 Ca Cb Cc hab hac hbc z A hA (mem_inter.mp hz).1 B hB (mem_inter.mp hz).2 C hC' (h ▸ hcC)
      have hab_v : a ≠ b := fun h => by
        have hsub : ({z, a} : Block) ⊆ A ∩ B := by rw [hA_eq, hB_eq, ← h]; intro w hw; simp at hw ⊢; tauto
        have hc := (card_le_card hsub).trans (hlin A (hcFin_sub Ca hA) B (hcFin_sub Cb hB) (fun heq => disjoint_left.mp (hcFin_disj (mem_univ Ca) (mem_univ Cb) hab) hA (heq ▸ hB)))
        rw [card_pair haz.symm] at hc; omega
      have hac_v : a ≠ c := fun h => by
        have hsub : ({y, a} : Block) ⊆ A ∩ C := by rw [hA_eq, hC_eq, ← h]; intro w hw; simp at hw ⊢; tauto
        have hc := (card_le_card hsub).trans (hlin A (hcFin_sub Ca hA) C (hcFin_sub Cc hC') (fun heq => disjoint_left.mp (hcFin_disj (mem_univ Ca) (mem_univ Cc) hac) hA (heq ▸ hC')))
        rw [card_pair hay.symm] at hc; omega
      have hbc_v : b ≠ c := fun h => by
        have hsub : ({x, b} : Block) ⊆ B ∩ C := by rw [hB_eq, hC_eq, ← h]; intro w hw; simp at hw ⊢; tauto
        have hc := (card_le_card hsub).trans (hlin B (hcFin_sub Cb hB) C (hcFin_sub Cc hC') (fun heq => disjoint_left.mp (hcFin_disj (mem_univ Cb) (mem_univ Cc) hbc) hB (heq ▸ hC')))
        rw [card_pair hbx.symm] at hc; omega
      exact ⟨hax, hay, haz, hbx, hby, hbz, hcx, hcy, hcz, hab_v, hac_v, hbc_v⟩
    -- Map EVERY triple t ∈ H \ {A, B, C} injectively into 2-subsets of {x, y, z, a, b, c} NOT already in A, B, C!
    -- Even cleaner: every t ∈ cFin Ca \ {A} avoids x, meets {z, b} and {y, c} (and ≠ {y, z} since A = {y, z, a}) → uses one of {z, c}, {b, y}, {b, c}!
    -- And every t ∈ H \ (cFin Ca ∪ cFin Cb ∪ cFin Cc) avoids x, y, z, hence MUST equal {a, b, c}!
    -- Count pairs in P9 := {{z,c}, {b,y}, {b,c}, {x,a}, {c,z}, {c,a}, {y,b}, {a,x}, {a,b}} — wait, those are ONLY 6 DISTINCT UNORDERED PAIRS:
    --   {z, c}, {y, b}, {x, a}, {b, c}, {a, c}, {a, b}!!
    -- OH!! LOOK AT THAT: {z, c} IS SHARED BY Ca AND Cb, {y, b} IS SHARED BY Ca AND Cc, {x, a} IS SHARED BY Cb AND Cc!!
    -- EVERY SINGLE TRIPLE IN H \ {A, B, C} MUST CONTAIN AT LEAST ONE OF THOSE **6** PAIRS:
    --   P6 := {{z, c}, {y, b}, {x, a}, {b, c}, {a, c}, {a, b}}!!
    -- BY LINEARITY, AT MOST ONE TRIPLE IN H \ {A, B, C} CAN CONTAIN EACH PAIR OF P6!!
    -- SO |(H \ {A, B, C})| ≤ 6 → H.card ≤ 3 + 6 = 9!!
    let P6 : Space := {{z, c}, {y, b}, {x, a}, {b, c}, {a, c}, {a, b}}
    have hP6_le6 : P6.card ≤ 6 := by
      have h2 : ({({a, c} : Block), {a, b}} : Space).card ≤ 2 := card_le_two
      refine (card_insert_le _ _).trans ?_
      have h3 : ({({y, b} : Block), {x, a}, {b, c}, {a, c}, {a, b}} : Space).card ≤ 5 := by
        refine (card_insert_le _ _).trans ?_
        have h4 : ({({x, a} : Block), {b, c}, {a, c}, {a, b}} : Space).card ≤ 4 := by
          refine (card_insert_le _ _).trans ?_
          have h5 : ({({b, c} : Block), {a, c}, {a, b}} : Space).card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right h2 1)
          omega
        omega
      omega
    have hex_p (t : ↑(H \ ({A, B, C} : Space))) : ∃ e ∈ P6, e ⊆ t.1 := by
      have htH := (mem_sdiff.mp t.2).1; have ht_not3 := (mem_sdiff.mp t.2).2
      have hneA : t.1 ≠ A := fun h => ht_not3 (by simp [h])
      have hneB : t.1 ≠ B := fun h => ht_not3 (by simp [h])
      have hneC : t.1 ≠ C := fun h => ht_not3 (by simp [h])
      let D := G.connectedComponentMk ⟨t.1, htH⟩
      have htD : t.1 ∈ cFin D := mem_image.mpr ⟨⟨t.1, htH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      by_cases hDa : D = Ca
      · rw [hDa] at htD
        have hnx : x ∉ t.1 := fun h => hnot_in_3 Ca Cb Cc hab hac hbc x t.1 htD h B hB (mem_inter.mp hx).1 C hC' (mem_inter.mp hx).2
        obtain ⟨u, hu⟩ := hcFin_meet Ca Cb hab t.1 htD B hB
        obtain ⟨w, hw⟩ := hcFin_meet Ca Cc hac t.1 htD C hC'
        have huB := (mem_inter.mp hu).2; rw [hB_eq] at huB; simp only [mem_insert, mem_singleton] at huB
        have hwC := (mem_inter.mp hw).2; rw [hC_eq] at hwC; simp only [mem_insert, mem_singleton] at hwC
        rcases huB with hu' | hu' | hu'
        · rw [hu'] at hu
          rcases hwC with hw' | hw' | hw'
          · rw [hw'] at hw; exact (hnx (mem_inter.mp hw).1).elim
          · rw [hw'] at hw; exfalso; have hsub : ({y, z} : Block) ⊆ t.1 ∩ A := by
              intro q hq; simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl
              · exact mem_inter.mpr ⟨(mem_inter.mp hw).1, by rw [hA_eq]; simp⟩
              · exact mem_inter.mpr ⟨(mem_inter.mp hu).1, by rw [hA_eq]; simp⟩
            have hc := (card_le_card hsub).trans (hlin t.1 htH A (hcFin_sub Ca hA) hneA)
            rw [card_pair hyz] at hc; omega
          · rw [hw'] at hw; exact ⟨{z, c}, by simp [P6], by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hw).1]⟩
        · rw [hu'] at hu; exact (hnx (mem_inter.mp hu).1).elim
        · rw [hu'] at hu
          rcases hwC with hw' | hw' | hw'
          · rw [hw'] at hw; exact (hnx (mem_inter.mp hw).1).elim
          · rw [hw'] at hw; exact ⟨{y, b}, by simp [P6], by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hw).1]⟩
          · rw [hw'] at hw; exact ⟨{b, c}, by simp [P6], by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hw).1]⟩
      · by_cases hDb : D = Cb
        · rw [hDb] at htD
          have hny : y ∉ t.1 := fun h => hnot_in_3 Ca Cb Cc hab hac hbc y A hA (mem_inter.mp hy).1 t.1 htD h C hC' (mem_inter.mp hy).2
          obtain ⟨u, hu⟩ := hcFin_meet Cb Ca hab.symm t.1 htD A hA
          obtain ⟨w, hw⟩ := hcFin_meet Cb Cc hbc t.1 htD C hC'
          have huA := (mem_inter.mp hu).2; rw [hA_eq] at huA; simp only [mem_insert, mem_singleton] at huA
          have hwC := (mem_inter.mp hw).2; rw [hC_eq] at hwC; simp only [mem_insert, mem_singleton] at hwC
          rcases huA with hu' | hu' | hu'
          · rw [hu'] at hu; exact (hny (mem_inter.mp hu).1).elim
          · rw [hu'] at hu
            rcases hwC with hw' | hw' | hw'
            · rw [hw'] at hw; exfalso; have hsub : ({z, x} : Block) ⊆ t.1 ∩ B := by
                intro q hq; simp only [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact mem_inter.mpr ⟨(mem_inter.mp hu).1, by rw [hB_eq]; simp⟩
                · exact mem_inter.mpr ⟨(mem_inter.mp hw).1, by rw [hB_eq]; simp⟩
              have hc := (card_le_card hsub).trans (hlin t.1 htH B (hcFin_sub Cb hB) hneB)
              rw [card_pair hxz.symm] at hc; omega
            · rw [hw'] at hw; exact (hny (mem_inter.mp hw).1).elim
            · rw [hw'] at hw; exact ⟨{z, c}, by simp [P6], by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hw).1]⟩
          · rw [hu'] at hu
            rcases hwC with hw' | hw' | hw'
            · rw [hw'] at hw; exact ⟨{x, a}, by simp [P6], by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hw).1]⟩
            · rw [hw'] at hw; exact (hny (mem_inter.mp hw).1).elim
            · rw [hw'] at hw; exact ⟨{a, c}, by simp [P6], by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hw).1]⟩
        · by_cases hDc : D = Cc
          · rw [hDc] at htD
            have hnz : z ∉ t.1 := fun h => hnot_in_3 Ca Cb Cc hab hac hbc z A hA (mem_inter.mp hz).1 B hB (mem_inter.mp hz).2 t.1 htD h
            obtain ⟨u, hu⟩ := hcFin_meet Cc Ca hac.symm t.1 htD A hA
            obtain ⟨w, hw⟩ := hcFin_meet Cc Cb hbc.symm t.1 htD B hB
            have huA := (mem_inter.mp hu).2; rw [hA_eq] at huA; simp only [mem_insert, mem_singleton] at huA
            have hwB := (mem_inter.mp hw).2; rw [hB_eq] at hwB; simp only [mem_insert, mem_singleton] at hwB
            rcases huA with hu' | hu' | hu'
            · rw [hu'] at hu
              rcases hwB with hw' | hw' | hw'
              · rw [hw'] at hw; exact (hnz (mem_inter.mp hw).1).elim
              · rw [hw'] at hw; exfalso; have hsub : ({x, y} : Block) ⊆ t.1 ∩ C := by
                  intro q hq; simp only [mem_insert, mem_singleton] at hq
                  rcases hq with rfl | rfl
                  · exact mem_inter.mpr ⟨(mem_inter.mp hw).1, by rw [hC_eq]; simp⟩
                  · exact mem_inter.mpr ⟨(mem_inter.mp hu).1, by rw [hC_eq]; simp⟩
                have hc := (card_le_card hsub).trans (hlin t.1 htH C (hcFin_sub Cc hC') hneC)
                rw [card_pair hxy] at hc; omega
              · rw [hw'] at hw; exact ⟨{y, b}, by simp [P6], by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hw).1]⟩
            · rw [hu'] at hu; exact (hnz (mem_inter.mp hu).1).elim
            · rw [hu'] at hu
              rcases hwB with hw' | hw' | hw'
              · rw [hw'] at hw; exact (hnz (mem_inter.mp hw).1).elim
              · rw [hw'] at hw; exact ⟨{x, a}, by simp [P6], by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hw).1]⟩
              · rw [hw'] at hw; exact ⟨{a, b}, by simp [P6], by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hw).1]⟩
          · -- D ∉ {Ca, Cb, Cc}: t.1 avoids x, y, z, meets A at a and B at b -> contains {a, b}!
            have hny : y ∉ t.1 := fun h => hnot_in_3 D Ca Cc hDa hDc hac y t.1 htD h A hA (mem_inter.mp hy).1 C hC' (mem_inter.mp hy).2
            have hnz : z ∉ t.1 := fun h => hnot_in_3 D Ca Cb hDa hDb hab z t.1 htD h A hA (mem_inter.mp hz).1 B hB (mem_inter.mp hz).2
            have hnx : x ∉ t.1 := fun h => hnot_in_3 D Cb Cc hDb hDc hbc x t.1 htD h B hB (mem_inter.mp hx).1 C hC' (mem_inter.mp hx).2
            obtain ⟨u, hu⟩ := hcFin_meet D Ca hDa t.1 htD A hA
            obtain ⟨w, hw⟩ := hcFin_meet D Cb hDb t.1 htD B hB
            have huA := (mem_inter.mp hu).2; rw [hA_eq] at huA; simp only [mem_insert, mem_singleton] at huA
            have hwB := (mem_inter.mp hw).2; rw [hB_eq] at hwB; simp only [mem_insert, mem_singleton] at hwB
            have hat : a ∈ t.1 := by rcases huA with rfl | rfl | rfl; exact (hny (mem_inter.mp hu).1).elim; exact (hnz (mem_inter.mp hu).1).elim; exact (mem_inter.mp hu).1
            have hbt : b ∈ t.1 := by rcases hwB with rfl | rfl | rfl; exact (hnz (mem_inter.mp hw).1).elim; exact (hnx (mem_inter.mp hw).1).elim; exact (mem_inter.mp hw).1
            exact ⟨{a, b}, by simp [P6], by simp [insert_subset_iff, hat, hbt]⟩
    choose f hf1 hf2 using hex_p
    have hf_card2 (e : Block) (he : e ∈ P6) : e.card = 2 := by
      simp only [P6, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact card_pair hdisj_6.2.2.2.2.2.2.2.2.1.symm
      · exact card_pair hdisj_6.2.2.2.2.1.symm
      · exact card_pair hdisj_6.1.symm
      · exact card_pair hdisj_6.2.2.2.2.2.2.2.2.2.2.2
      · exact card_pair hdisj_6.2.2.2.2.2.2.2.2.2.2.1
      · exact card_pair hdisj_6.2.2.2.2.2.2.2.2.2.1
    have hinj : Function.Injective f := fun t1 t2 heq => Subtype.ext <| by
      by_contra hne
      have hsub : f t1 ⊆ t1.1 ∩ t2.1 := subset_inter (hf2 t1) (heq ▸ hf2 t2)
      have hc := (card_le_card hsub).trans (hlin t1.1 (mem_sdiff.mp t1.2).1 t2.1 (mem_sdiff.mp t2.2).1 hne)
      rw [hf_card2 (f t1) (hf1 t1)] at hc; omega
    have hrem_le6 : (H \ ({A, B, C} : Space)).card ≤ 6 := by
      have h := (card_le_card (show univ.image f ⊆ P6 from fun e he => by obtain ⟨t, _, rfl⟩ := mem_image.mp he; exact hf1 t)).trans hP6_le6
      rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_coe] at h
    have hsub3 : ({A, B, C} : Space) ⊆ H := by simp [insert_subset_iff, hcFin_sub Ca hA, hcFin_sub Cb hB, hcFin_sub Cc hC']
    have hsp := card_sdiff_add_card_eq_card hsub3
    have h3_le : ({A, B, C} : Space).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
    exact ⟨by omega, fun h12 => by omega⟩

/-- If a linear triple packing T of size ≤ 14 contains AG(2, 3) (12 triples on 9 points),
then T is properly 5-colorable. -/
theorem five_color_of_ag23 (T H : Space) (hHT : H ⊆ T) (hT14 : T.card ≤ 14)
    (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T) (hH12 : H.card = 12) (hV9 : (H.biUnion id).card = 9) :
    ∃ c : ↑T → Fin 5, ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b := by
  let V9 := H.biUnion id
  have hsub_V9 (t : Block) (ht : t ∈ H) : t ⊆ V9 := fun w hw => mem_biUnion.mpr ⟨t, ht, hw⟩
  -- Every pair of V9 is covered by a unique triple of H (12 * 3 = 36 = C(9, 2))!
  have hcov_V9 : H.biUnion (fun t => t.powersetCard 2) = V9.powersetCard 2 := by
    have hdisj : (H : Set Block).PairwiseDisjoint fun t => t.powersetCard 2 := by
      intro t1 ht1 t2 ht2 h12
      rw [Function.onFun, disjoint_left]; intro e he1 he2
      have h1 := mem_powersetCard.mp he1; have h2 := mem_powersetCard.mp he2
      have hc := (card_le_card (subset_inter h1.1 h2.1)).trans (hlin t1 (hHT ht1) t2 (hHT ht2) h12)
      omega
    apply eq_of_subset_of_card_le
    · refine biUnion_subset.mpr fun t ht e he => ?_
      have h := mem_powersetCard.mp he; exact mem_powersetCard.mpr ⟨h.1.trans (hsub_V9 t ht), h.2⟩
    · rw [card_biUnion hdisj, card_powersetCard, hV9]
      exact le_of_eq <| calc (9 : ℕ).choose 2 = 36 := by decide
        _ = 3 * H.card := by omega
        _ = ∑ _t ∈ H, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ t ∈ H, (t.powersetCard 2).card := sum_congr rfl fun t ht => by
              rw [card_powersetCard, h3 t (hHT ht)]; decide
  -- Every v ∈ V9 has degree 4 in H!
  have htdH4 (v : V) (hv : v ∈ V9) : (H.filter (v ∈ ·)).card = 4 := by
    let st := H.filter (v ∈ ·)
    have hdisj : (st : Set Block).PairwiseDisjoint fun t => t.erase v := by
      intro t1 ht1 t2 ht2 h12
      rw [Function.onFun, disjoint_left]; intro w hw1 hw2
      have hsub : ({v, w} : Block) ⊆ t1 ∩ t2 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
      have hc := (card_le_card hsub).trans (hlin t1 (hHT (mem_filter.mp ht1).1) t2 (hHT (mem_filter.mp ht2).1) h12)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hc; omega
    have heq : st.biUnion (fun t => t.erase v) = V9.erase v := by
      apply subset_antisymm
      · intro w hw; obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
        exact mem_erase.mpr ⟨(mem_erase.mp hwt).1, hsub_V9 t (mem_filter.mp ht).1 (mem_erase.mp hwt).2⟩
      · intro w hw
        have hp : ({v, w} : Block) ∈ H.biUnion (fun t => t.powersetCard 2) :=
          hcov_V9.symm ▸ mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hv, (mem_erase.mp hw).2], card_pair (mem_erase.mp hw).1.symm⟩
        obtain ⟨t, htH, hpt⟩ := mem_biUnion.mp hp
        have hsub := (mem_powersetCard.mp hpt).1
        exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨htH, hsub (by simp)⟩, mem_erase.mpr ⟨(mem_erase.mp hw).1, hsub (by simp)⟩⟩
    have hc := congrArg card heq
    rw [card_biUnion hdisj, card_erase_of_mem hv, hV9] at hc
    have h2 : ∑ t ∈ st, (t.erase v).card = 2 * st.card := by
      calc _ = ∑ _t ∈ st, 2 := sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, h3 t (hHT (mem_filter.mp ht).1)]
        _ = 2 * st.card := by rw [sum_const, smul_eq_mul, mul_comm]
    change st.card = 4; omega
  -- For every t ∈ H, the set P(t) := insert t (H.filter (Disjoint · t)) has card 3 and is pairwise disjoint!
  have hpar (t : Block) (ht : t ∈ H) :
      (H.filter (Disjoint · t)).card = 2 ∧
      ∀ a ∈ H.filter (Disjoint · t), ∀ b ∈ H.filter (Disjoint · t), a ≠ b → Disjoint a b := by
    -- Count triples meeting t: 1 (t itself) + 3 * (4 - 1) = 10, leaving 2 disjoint from t!
    have hmeet_eq : (H.erase t).filter (fun u => (t ∩ u).Nonempty) =
        t.biUnion fun v => (H.erase t).filter (v ∈ ·) := by
      ext u; simp only [mem_filter, mem_biUnion, Finset.Nonempty, mem_inter]; tauto
    have hdisj_t : (t : Set V).PairwiseDisjoint fun v => (H.erase t).filter (v ∈ ·) := by
      intro v1 hv1 v2 hv2 h12
      rw [Function.onFun, disjoint_left]; intro u hu1 hu2
      have hsub : ({v1, v2} : Block) ⊆ t ∩ u := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hv1, (mem_filter.mp hu1).2⟩
        · exact mem_inter.mpr ⟨hv2, (mem_filter.mp hu2).2⟩
      have hc := (card_le_card hsub).trans (hlin t (hHT ht) u (hHT (mem_erase.mp (mem_filter.mp hu1).1).2) (mem_erase.mp (mem_filter.mp hu1).1).1.symm)
      rw [card_pair h12] at hc; omega
    have hmeet9 : ((H.erase t).filter fun u => (t ∩ u).Nonempty).card = 9 := by
      rw [hmeet_eq, card_biUnion hdisj_t]
      calc ∑ v ∈ t, ((H.erase t).filter (v ∈ ·)).card
          = ∑ _v ∈ t, 3 := sum_congr rfl fun v hv => by
              have heq : (H.erase t).filter (v ∈ ·) = (H.filter (v ∈ ·)).erase t := by ext u; simp only [mem_filter, mem_erase]; tauto
              rw [heq, card_erase_of_mem (mem_filter.mpr ⟨ht, hv⟩), htdH4 v (hsub_V9 t ht hv)]
        _ = 9 := by rw [sum_const, smul_eq_mul, h3 t (hHT ht)]
    have hdisj_eq : H.filter (Disjoint · t) = (H.erase t).filter fun u => ¬ (t ∩ u).Nonempty := by
      ext u; simp only [mem_filter, mem_erase, disjoint_iff_inter_eq_empty, inter_comm u t, not_nonempty_iff_eq_empty]
      exact ⟨fun ⟨huH, hd⟩ => ⟨⟨fun h => by subst h; rw [inter_self] at hd; have := h3 u (hHT huH); rw [hd] at this; simp at this, huH⟩, hd⟩,
             fun ⟨⟨_, huH⟩, hd⟩ => ⟨huH, hd⟩⟩
    have hcf := card_filter_add_card_filter_not (s := H.erase t) (p := fun u => (t ∩ u).Nonempty)
    rw [card_erase_of_mem ht, hH12, hmeet9, ← hdisj_eq] at hcf
    refine ⟨by omega, fun a ha b hb hab => ?_⟩
    -- If a and b intersected, |a ∪ b| ≤ 5 inside V9 \ t (card 6), so ∃ z ∈ V9 \ (t ∪ a ∪ b);
    -- z has 4 triples in H, at most 3 can hit t (card 3), so ∃ c ∈ H disjoint from t containing z (hence c ∉ {a, b}), giving ≥ 3 triples in H.filter (Disjoint · t)!
    by_contra hnot
    have hint : (a ∩ b).Nonempty := not_disjoint_iff_nonempty_inter.mp hnot
    have hab_le5 : (a ∪ b).card ≤ 5 := by
      have hu := card_union_add_card_inter a b
      have h1 := h3 a (hHT (mem_filter.mp ha).1); have h2 := h3 b (hHT (mem_filter.mp hb).1)
      have hge1 : 1 ≤ (a ∩ b).card := card_pos.mpr hint; omega
    have hsub_rem : a ∪ b ⊆ V9 \ t := union_subset
      (fun w hw => mem_sdiff.mpr ⟨hsub_V9 a (mem_filter.mp ha).1 hw, disjoint_left.mp (mem_filter.mp ha).2 hw⟩)
      (fun w hw => mem_sdiff.mpr ⟨hsub_V9 b (mem_filter.mp hb).1 hw, disjoint_left.mp (mem_filter.mp hb).2 hw⟩)
    have hV9t6 : (V9 \ t).card = 6 := by rw [card_sdiff_of_subset (hsub_V9 t ht), hV9, h3 t (hHT ht)]
    obtain ⟨z, hz⟩ := card_pos.mp (by rw [card_sdiff_of_subset hsub_rem, hV9t6]; omega : 0 < ((V9 \ t) \ (a ∪ b)).card)
    have hzV9 := (mem_sdiff.mp (mem_sdiff.mp hz).1).1
    have hzt : z ∉ t := (mem_sdiff.mp (mem_sdiff.mp hz).1).2
    have hza : z ∉ a := fun h => (mem_sdiff.mp hz).2 (mem_union_left _ h)
    have hzb : z ∉ b := fun h => (mem_sdiff.mp hz).2 (mem_union_right _ h)
    -- Among z's 4 triples in H, at most 3 can meet t (each meeting t covers ≥ 1 vertex of t, and distinct triples through z are disjoint outside z)!
    have hdisj_z : ((H.filter (z ∈ ·)).filter (fun u => (u ∩ t).Nonempty)).card ≤ 3 := by
      have hex (u : ↑((H.filter (z ∈ ·)).filter (fun u => (u ∩ t).Nonempty))) : ∃ w ∈ t, w ∈ u.1 := by
        obtain ⟨w, hw⟩ := (mem_filter.mp u.2).2; exact ⟨w, (mem_inter.mp hw).2, (mem_inter.mp hw).1⟩
      choose g hg1 hg2 using hex
      have hinj : Function.Injective g := fun u1 u2 heq => Subtype.ext <| by
        by_contra hne
        have hzw : z ≠ g u1 := fun h => hzt (h ▸ hg1 u1)
        have hsub : ({z, g u1} : Block) ⊆ u1.1 ∩ u2.1 := by
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp u1.2).1).2, (mem_filter.mp (mem_filter.mp u2.2).1).2⟩
          · exact mem_inter.mpr ⟨hg2 u1, heq ▸ hg2 u2⟩
        have hc := (card_le_card hsub).trans (hlin u1.1 (hHT (mem_filter.mp (mem_filter.mp u1.2).1).1)
          u2.1 (hHT (mem_filter.mp (mem_filter.mp u2.2).1).1) hne)
        rw [card_pair hzw] at hc; omega
      have h := card_le_card (show univ.image g ⊆ t from fun w hw => by obtain ⟨u, _, rfl⟩ := mem_image.mp hw; exact hg1 u)
      rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, h3 t (hHT ht)] at h
    have hex_c : ((H.filter (z ∈ ·)).filter fun u => ¬ (u ∩ t).Nonempty).Nonempty := card_pos.mp (by
      have hsp := card_filter_add_card_filter_not (s := H.filter (z ∈ ·)) (p := fun u => (u ∩ t).Nonempty)
      rw [htdH4 z hzV9] at hsp; omega)
    obtain ⟨c, hc⟩ := hex_c
    have hc_in : c ∈ H.filter (Disjoint · t) := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1,
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hc).2)⟩
    have hca : c ≠ a := fun h => hza (h ▸ (mem_filter.mp (mem_filter.mp hc).1).2)
    have hcb : c ≠ b := fun h => hzb (h ▸ (mem_filter.mp (mem_filter.mp hc).1).2)
    have hsub3 : ({a, b, c} : Space) ⊆ H.filter (Disjoint · t) := by
      simp [insert_subset_iff, ha, hb, hc_in]
    have hle := card_le_card hsub3
    rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hcb.symm] at hle; omega
  -- Construct a proper 4-coloring c4 : ↑H → Fin 4 using the 4 parallel classes through any fixed vertex v0 ∈ V9!
  obtain ⟨v0, hv0⟩ := card_pos.mp (by change 0 < (H.biUnion id).card; omega : 0 < V9.card)
  let st0 := H.filter (v0 ∈ ·)
  have hst0_4 : st0.card = 4 := htdH4 v0 hv0
  -- Each s ∈ st0 defines a parallel class P(s) = insert s (H.filter (Disjoint · s)) of size 3!
  -- Every t ∈ H belongs to a UNIQUE P(s) (s ∈ st0): if v0 ∈ t then s = t; else ∃! s ∈ st0 disjoint from t!
  have hex_par (t : Block) (ht : t ∈ H) : ∃ s ∈ st0, t = s ∨ Disjoint t s := by
    by_cases hv : v0 ∈ t
    · exact ⟨t, mem_filter.mpr ⟨ht, hv⟩, Or.inl rfl⟩
    · -- Among st0 (card 4), at most 3 triples meet t (since t has card 3 and triples of st0 are disjoint outside v0)!
      have hle3 : (st0.filter fun s => (s ∩ t).Nonempty).card ≤ 3 := by
        have hex (s : ↑(st0.filter fun s => (s ∩ t).Nonempty)) : ∃ w ∈ t, w ∈ s.1 := by
          obtain ⟨w, hw⟩ := (mem_filter.mp s.2).2; exact ⟨w, (mem_inter.mp hw).2, (mem_inter.mp hw).1⟩
        choose g hg1 hg2 using hex
        have hinj : Function.Injective g := fun s1 s2 heq => Subtype.ext <| by
          by_contra hne
          have hv0w : v0 ≠ g s1 := fun h => hv (h ▸ hg1 s1)
          have hsub : ({v0, g s1} : Block) ⊆ s1.1 ∩ s2.1 := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp s1.2).1).2, (mem_filter.mp (mem_filter.mp s2.2).1).2⟩
            · exact mem_inter.mpr ⟨hg2 s1, heq ▸ hg2 s2⟩
          have hc := (card_le_card hsub).trans (hlin s1.1 (hHT (mem_filter.mp (mem_filter.mp s1.2).1).1)
            s2.1 (hHT (mem_filter.mp (mem_filter.mp s2.2).1).1) hne)
          rw [card_pair hv0w] at hc; omega
        have h := card_le_card (show univ.image g ⊆ t from fun w hw => by obtain ⟨s, _, rfl⟩ := mem_image.mp hw; exact hg1 s)
        rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, h3 t (hHT ht)] at h
      obtain ⟨s, hs⟩ := card_pos.mp (by
        have hsp := card_filter_add_card_filter_not (s := st0) (p := fun s => (s ∩ t).Nonempty)
        rw [hst0_4] at hsp; omega : 0 < (st0.filter fun s => ¬ (s ∩ t).Nonempty).card)
      exact ⟨s, (mem_filter.mp hs).1, Or.inr (disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm]; exact not_nonempty_iff_eq_empty.mp (mem_filter.mp hs).2))⟩
  have hpar_class_disj (s : Block) (hs : s ∈ st0) (a b : Block) (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
      (hsa : a = s ∨ Disjoint a s) (hsb : b = s ∨ Disjoint b s) : Disjoint a b := by
    rcases hsa with rfl | hda <;> rcases hsb with rfl | hdb
    · exact (hab rfl).elim
    · exact hdb.symm
    · exact hda
    · exact (hpar s (mem_filter.mp hs).1).2 a (mem_filter.mpr ⟨ha, hda⟩) b (mem_filter.mpr ⟨hb, hdb⟩) hab
  -- Enumerate st0 by Fin 4!
  have hcard_eq : Fintype.card ↑st0 = 4 := by rw [Fintype.card_coe, hst0_4]
  let e4 : ↑st0 ≃ Fin 4 := Fintype.equivFinOfCardEq hcard_eq
  choose parOf hpar_st0 hpar_rel using fun (t : ↑H) => hex_par t.1 t.2
  let c4 : ↑H → Fin 4 := fun t => e4 ⟨parOf t, hpar_st0 t⟩
  have hc4_prop (a b : ↑H) (hab : a ≠ b) (hm : (a.1 ∩ b.1).Nonempty) : c4 a ≠ c4 b := fun heq => by
    have hpeq : parOf a = parOf b := congrArg Subtype.val (e4.injective heq)
    have hdj := hpar_class_disj (parOf a) (hpar_st0 a) a.1 b.1 a.2 b.2 (fun h => hab (Subtype.ext h))
      (hpar_rel a) (hpeq ▸ hpar_rel b)
    exact not_disjoint_iff_nonempty_inter.mpr hm hdj
  -- Also: for ANY v1 ≠ v2 in V9, there exists a color γ0 : Fin 4 whose class separates v1 and v2!
  -- Now extend c4 to a proper 5-coloring of T (since (T \ H).card ≤ 2)!
  have hTH_le2 : (T \ H).card ≤ 2 := by have := card_sdiff_add_card_eq_card hHT; omega
  by_cases hTH2 : (T \ H).card = 2
  · obtain ⟨t1, t2, ht12, hTH_eq⟩ := card_eq_two.mp hTH2
    have ht1T : t1 ∈ T := (mem_sdiff.mp (hTH_eq.symm ▸ by simp : t1 ∈ T \ H)).1
    have ht1_nH : t1 ∉ H := (mem_sdiff.mp (hTH_eq.symm ▸ by simp : t1 ∈ T \ H)).2
    have ht2T : t2 ∈ T := (mem_sdiff.mp (hTH_eq.symm ▸ by simp : t2 ∈ T \ H)).1
    have ht2_nH : t2 ∉ H := (mem_sdiff.mp (hTH_eq.symm ▸ by simp : t2 ∈ T \ H)).2
    -- Every t ∈ T \ H has (t ∩ V9).card ≤ 1 (since H covers all pairs of V9)!
    have hout_V9_le1 (t : Block) (ht : t ∈ T \ H) : (t ∩ V9).card ≤ 1 := by
      by_contra! hge2
      obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.mp hge2
      have hp : ({u, w} : Block) ∈ H.biUnion (fun s => s.powersetCard 2) :=
        hcov_V9.symm ▸ mem_powersetCard.mpr ⟨by simp [insert_subset_iff, (mem_inter.mp hu).2, (mem_inter.mp hw).2], card_pair huw⟩
      obtain ⟨s, hsH, hps⟩ := mem_biUnion.mp hp
      have hne : t ≠ s := fun h => (mem_sdiff.mp ht).2 (h ▸ hsH)
      have hsub : ({u, w} : Block) ⊆ t ∩ s := subset_inter
        (by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hw).1]) (mem_powersetCard.mp hps).1
      have hc := (card_le_card hsub).trans (hlin t (mem_sdiff.mp ht).1 s (hHT hsH) hne)
      rw [card_pair huw] at hc; omega
    -- Subcase A: Disjoint t1 t2 -> give both color 4!
    by_cases hdj12 : Disjoint t1 t2
    · refine ⟨fun t => if ht : t.1 ∈ H then (c4 ⟨t.1, ht⟩).castSucc else 4, fun a b hab hm heq => ?_⟩
      by_cases ha : a.1 ∈ H <;> by_cases hb : b.1 ∈ H
      · simp only [dif_pos ha, dif_pos hb] at heq
        exact hc4_prop ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Subtype.ext (congrArg (Subtype.val : ↑H → Block) h))) hm (Fin.castSucc_inj.mp heq)
      · simp only [dif_pos ha, dif_neg hb] at heq; exact Fin.castSucc_ne_last _ heq
      · simp only [dif_neg ha, dif_pos hb] at heq; exact Fin.castSucc_ne_last _ heq.symm
      · have ha' : a.1 ∈ T \ H := mem_sdiff.mpr ⟨a.2, ha⟩
        have hb' : b.1 ∈ T \ H := mem_sdiff.mpr ⟨b.2, hb⟩
        rw [hTH_eq] at ha' hb'; simp only [mem_insert, mem_singleton] at ha' hb'
        rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2
        · exact hab (Subtype.ext (ha1.trans hb1.symm))
        · exact not_disjoint_iff_nonempty_inter.mpr (ha1 ▸ hb2 ▸ hm) hdj12
        · exact not_disjoint_iff_nonempty_inter.mpr (ha2 ▸ hb1 ▸ hm) hdj12.symm
        · exact hab (Subtype.ext (ha2.trans hb2.symm))
    -- Subcase B: t1 ∩ V9 = ∅ -> put t1 in color 0, t2 in color 4!
    · by_cases h10 : (t1 ∩ V9).card = 0
      · have hdj1V : Disjoint t1 V9 := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h10)
        refine ⟨fun t => if ht : t.1 ∈ H then (c4 ⟨t.1, ht⟩).castSucc else if t.1 = t1 then 0 else 4, fun a b hab hm heq => ?_⟩
        by_cases ha : a.1 ∈ H <;> by_cases hb : b.1 ∈ H
        · simp only [dif_pos ha, dif_pos hb] at heq
          exact hc4_prop ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Subtype.ext (congrArg (Subtype.val : ↑H → Block) h))) hm (Fin.castSucc_inj.mp heq)
        · simp only [dif_pos ha, dif_neg hb] at heq
          split_ifs at heq with hb1
          · exact not_disjoint_iff_nonempty_inter.mpr hm ((hdj1V.mono_left (hb1 ▸ Subset.rfl)).mono_right (hsub_V9 a.1 ha)).symm
          · exact Fin.castSucc_ne_last _ heq
        · simp only [dif_neg ha, dif_pos hb] at heq
          split_ifs at heq with ha1
          · exact not_disjoint_iff_nonempty_inter.mpr hm ((hdj1V.mono_left (ha1 ▸ Subset.rfl)).mono_right (hsub_V9 b.1 hb))
          · exact Fin.castSucc_ne_last _ heq.symm
        · have ha' : a.1 ∈ T \ H := mem_sdiff.mpr ⟨a.2, ha⟩; have hb' : b.1 ∈ T \ H := mem_sdiff.mpr ⟨b.2, hb⟩
          rw [hTH_eq] at ha' hb'; simp only [mem_insert, mem_singleton] at ha' hb'
          simp only [dif_neg ha, dif_neg hb] at heq
          rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2
          · exact hab (Subtype.ext (ha1.trans hb1.symm))
          · rw [if_pos ha1, if_neg (hb2.trans_ne ht12.symm)] at heq; exact absurd heq (by decide)
          · rw [if_neg (ha2.trans_ne ht12.symm), if_pos hb1] at heq; exact absurd heq (by decide)
          · exact hab (Subtype.ext (ha2.trans hb2.symm))
      -- Subcase C: t2 ∩ V9 = ∅ -> symmetric (put t2 in color 0, t1 in color 4)!
      · by_cases h20 : (t2 ∩ V9).card = 0
        · have hdj2V : Disjoint t2 V9 := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h20)
          refine ⟨fun t => if ht : t.1 ∈ H then (c4 ⟨t.1, ht⟩).castSucc else if t.1 = t2 then 0 else 4, fun a b hab hm heq => ?_⟩
          by_cases ha : a.1 ∈ H <;> by_cases hb : b.1 ∈ H
          · simp only [dif_pos ha, dif_pos hb] at heq
            exact hc4_prop ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Subtype.ext (congrArg (Subtype.val : ↑H → Block) h))) hm (Fin.castSucc_inj.mp heq)
          · simp only [dif_pos ha, dif_neg hb] at heq
            split_ifs at heq with hb2
            · exact not_disjoint_iff_nonempty_inter.mpr hm ((hdj2V.mono_left (hb2 ▸ Subset.rfl)).mono_right (hsub_V9 a.1 ha)).symm
            · exact Fin.castSucc_ne_last _ heq
          · simp only [dif_neg ha, dif_pos hb] at heq
            split_ifs at heq with ha2
            · exact not_disjoint_iff_nonempty_inter.mpr hm ((hdj2V.mono_left (ha2 ▸ Subset.rfl)).mono_right (hsub_V9 b.1 hb))
            · exact Fin.castSucc_ne_last _ heq.symm
          · have ha' : a.1 ∈ T \ H := mem_sdiff.mpr ⟨a.2, ha⟩; have hb' : b.1 ∈ T \ H := mem_sdiff.mpr ⟨b.2, hb⟩
            rw [hTH_eq] at ha' hb'; simp only [mem_insert, mem_singleton] at ha' hb'
            simp only [dif_neg ha, dif_neg hb] at heq
            rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2
            · exact hab (Subtype.ext (ha1.trans hb1.symm))
            · rw [if_neg (ha1.trans_ne ht12), if_pos hb2] at heq; exact absurd heq (by decide)
            · rw [if_pos ha2, if_neg (hb1.trans_ne ht12)] at heq; exact absurd heq (by decide)
            · exact hab (Subtype.ext (ha2.trans hb2.symm))
        -- Subcase D: t1 ∩ V9 = {v1}, t2 ∩ V9 = {v2}!
        · obtain ⟨v1, hv1_eq⟩ := card_eq_one.mp (by have := hout_V9_le1 t1 (hTH_eq.symm ▸ by simp); omega : (t1 ∩ V9).card = 1)
          obtain ⟨v2, hv2_eq⟩ := card_eq_one.mp (by have := hout_V9_le1 t2 (hTH_eq.symm ▸ by simp); omega : (t2 ∩ V9).card = 1)
          have hv1_m : v1 ∈ t1 ∩ V9 := hv1_eq.symm ▸ mem_singleton_self v1
          have hv2_m : v2 ∈ t2 ∩ V9 := hv2_eq.symm ▸ mem_singleton_self v2
          have hv12 : v1 ≠ v2 := fun h => by
            -- If v1 = v2, then t1 \ V9 (card 2) and t2 \ V9 (card 2) are disjoint inside univ \ V9 (card 3), impossible!
            have h1 : (t1 \ V9).card = 2 := by
              have := card_sdiff_add_card_inter t1 V9; rw [h3 t1 ht1T, hv1_eq, card_singleton] at this; omega
            have h2 : (t2 \ V9).card = 2 := by
              have := card_sdiff_add_card_inter t2 V9; rw [h3 t2 ht2T, hv2_eq, card_singleton] at this; omega
            have hdj : Disjoint (t1 \ V9) (t2 \ V9) := disjoint_left.mpr fun w hw1 hw2 => by
              have hvw : v1 ≠ w := fun heq => (mem_sdiff.mp hw1).2 (heq ▸ (mem_inter.mp hv1_m).2)
              have hsub : ({v1, w} : Block) ⊆ t1 ∩ t2 := by
                intro q hq; simp only [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact mem_inter.mpr ⟨(mem_inter.mp hv1_m).1, h ▸ (mem_inter.mp hv2_m).1⟩
                · exact mem_inter.mpr ⟨(mem_sdiff.mp hw1).1, (mem_sdiff.mp hw2).1⟩
              have hc := (card_le_card hsub).trans (hlin t1 ht1T t2 ht2T ht12)
              rw [card_pair hvw] at hc; omega
            have hsub : (t1 \ V9) ∪ (t2 \ V9) ⊆ (univ : Block) \ V9 :=
              union_subset (fun w hw => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩)
                (fun w hw => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩)
            have hc := card_le_card hsub
            rw [card_union_of_disjoint hdj, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hV9] at hc; omega
          -- Among v1's 4 triples in H, at most 1 contains v2 (by linearity), so pick T0 ∈ H with v1 ∈ T0 and v2 ∉ T0!
          have hex_T0 : ((H.filter (v1 ∈ ·)).filter (v2 ∉ ·)).Nonempty := card_pos.mp (by
            have hsp := card_filter_add_card_filter_not (s := H.filter (v1 ∈ ·)) (p := fun s => v2 ∈ s)
            have hle1 : ((H.filter (v1 ∈ ·)).filter (v2 ∈ ·)).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
              by_contra hne
              have hsub : ({v1, v2} : Block) ⊆ a ∩ b := by
                intro q hq; simp only [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).2, (mem_filter.mp (mem_filter.mp hb).1).2⟩
                · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
              have hc := (card_le_card hsub).trans (hlin a (hHT (mem_filter.mp (mem_filter.mp ha).1).1) b (hHT (mem_filter.mp (mem_filter.mp hb).1).1) hne)
              rw [card_pair hv12] at hc; omega
            rw [htdH4 v1 (mem_inter.mp hv1_m).2] at hsp; omega)
          obtain ⟨T0, hT0⟩ := hex_T0
          have hT0H : T0 ∈ H := (mem_filter.mp (mem_filter.mp hT0).1).1
          have hv1_T0 : v1 ∈ T0 := (mem_filter.mp (mem_filter.mp hT0).1).2
          have hv2_nT0 : v2 ∉ T0 := (mem_filter.mp hT0).2
          let γ0 : Fin 4 := c4 ⟨T0, hT0H⟩
          -- Color: T0 -> 4, other H -> (c4 t).castSucc, t1 -> γ0.castSucc, t2 -> 4!
          refine ⟨fun t => if ht : t.1 ∈ H then (if t.1 = T0 then 4 else (c4 ⟨t.1, ht⟩).castSucc)
                           else if t.1 = t1 then γ0.castSucc else 4, fun a b hab hm heq => ?_⟩
          have hT0_dj_t2 : Disjoint T0 t2 := disjoint_left.mpr fun w hw0 hw2 => by
            have hw_in : w ∈ t2 ∩ V9 := mem_inter.mpr ⟨hw2, hsub_V9 T0 hT0H hw0⟩
            rw [hv2_eq] at hw_in; exact hv2_nT0 (mem_singleton.mp hw_in ▸ hw0)
          have hH_dj_t1 (u : Block) (huH : u ∈ H) (hneq : u ≠ T0) (hc_eq : c4 ⟨u, huH⟩ = γ0) : Disjoint u t1 :=
            disjoint_left.mpr fun w hwu hw1 => by
              have hw_in : w ∈ t1 ∩ V9 := mem_inter.mpr ⟨hw1, hsub_V9 u huH hwu⟩
              rw [hv1_eq] at hw_in
              have hweq : w = v1 := mem_singleton.mp hw_in
              exact hc4_prop ⟨u, huH⟩ ⟨T0, hT0H⟩ (fun h => hneq (congrArg Subtype.val h))
                ⟨v1, mem_inter.mpr ⟨hweq ▸ hwu, hv1_T0⟩⟩ hc_eq
          by_cases ha : a.1 ∈ H <;> by_cases hb : b.1 ∈ H
          · simp only [dif_pos ha, dif_pos hb] at heq
            split_ifs at heq with ha0 hb0 hb0'
            · exact hab (Subtype.ext (ha0.trans hb0.symm))
            · exact Fin.castSucc_ne_last _ heq.symm
            · exact Fin.castSucc_ne_last _ heq
            · exact hc4_prop ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Subtype.ext (congrArg (Subtype.val : ↑H → Block) h))) hm (Fin.castSucc_inj.mp heq)
          · simp only [dif_pos ha, dif_neg hb] at heq
            have hb' : b.1 ∈ T \ H := mem_sdiff.mpr ⟨b.2, hb⟩; rw [hTH_eq] at hb'
            split_ifs at heq with ha0 hb1 hb1'
            · exact Fin.castSucc_ne_last _ heq.symm
            · have hb2 : b.1 = t2 := mem_singleton.mp ((mem_insert.mp hb').resolve_left hb1)
              rw [ha0, hb2] at hm
              exact not_disjoint_iff_nonempty_inter.mpr hm hT0_dj_t2
            · rw [hb1'] at hm
              exact not_disjoint_iff_nonempty_inter.mpr hm (hH_dj_t1 a.1 ha ha0 (Fin.castSucc_inj.mp heq))
            · exact Fin.castSucc_ne_last _ heq
          · simp only [dif_neg ha, dif_pos hb] at heq
            have ha' : a.1 ∈ T \ H := mem_sdiff.mpr ⟨a.2, ha⟩; rw [hTH_eq] at ha'
            split_ifs at heq with ha1 hb0 hb0'
            · exact Fin.castSucc_ne_last _ heq
            · rw [ha1] at hm
              exact not_disjoint_iff_nonempty_inter.mpr hm (hH_dj_t1 b.1 hb hb0 (Fin.castSucc_inj.mp heq.symm)).symm
            · have ha2 : a.1 = t2 := mem_singleton.mp ((mem_insert.mp ha').resolve_left ha1)
              rw [hb0', ha2] at hm
              exact not_disjoint_iff_nonempty_inter.mpr hm hT0_dj_t2.symm
            · exact Fin.castSucc_ne_last _ heq.symm
          · simp only [dif_neg ha, dif_neg hb] at heq
            have ha' : a.1 ∈ T \ H := mem_sdiff.mpr ⟨a.2, ha⟩; have hb' : b.1 ∈ T \ H := mem_sdiff.mpr ⟨b.2, hb⟩
            rw [hTH_eq] at ha' hb'; simp only [mem_insert, mem_singleton] at ha' hb'
            rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2
            · exact hab (Subtype.ext (ha1.trans hb1.symm))
            · rw [if_pos ha1, if_neg (hb2.trans_ne ht12.symm)] at heq; exact Fin.castSucc_ne_last _ heq
            · rw [if_neg (ha2.trans_ne ht12.symm), if_pos hb1] at heq; exact Fin.castSucc_ne_last _ heq.symm
            · exact hab (Subtype.ext (ha2.trans hb2.symm))
  · -- (T \ H).card ≤ 1: give all of T \ H color 4!
    have hTH_le1 : (T \ H).card ≤ 1 := by omega
    refine ⟨fun t => if ht : t.1 ∈ H then (c4 ⟨t.1, ht⟩).castSucc else 4, fun a b hab hm heq => ?_⟩
    by_cases ha : a.1 ∈ H <;> by_cases hb : b.1 ∈ H
    · simp only [dif_pos ha, dif_pos hb] at heq
      exact hc4_prop ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Subtype.ext (congrArg (Subtype.val : ↑H → Block) h))) hm (Fin.castSucc_inj.mp heq)
    · simp only [dif_pos ha, dif_neg hb] at heq; exact Fin.castSucc_ne_last _ heq
    · simp only [dif_neg ha, dif_pos hb] at heq; exact Fin.castSucc_ne_last _ heq.symm
    · exact hab (Subtype.ext (card_le_one.mp hTH_le1 a.1 (mem_sdiff.mpr ⟨a.2, ha⟩) b.1 (mem_sdiff.mpr ⟨b.2, hb⟩)))

/-- Any 14-triple linear packing on Fin 12 with a vertex of degree 1 has a connected disjointness graph. -/
theorem connected_of_card14_td1 (T : Space) (hT14 : T.card = 14)
    (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T) (v9 : V) (hv9 : (T.filter (v9 ∈ ·)).card = 1) :
    Fintype.card (E19SevenPalette.disjGraph T).ConnectedComponent = 1 := by
  let G := E19SevenPalette.disjGraph T
  let Comp := G.ConnectedComponent
  obtain ⟨t0, ht0_eq⟩ := card_eq_one.mp hv9
  have ht0_m : t0 ∈ T.filter (v9 ∈ ·) := ht0_eq.symm ▸ mem_singleton_self t0
  have ht0T : t0 ∈ T := (mem_filter.mp ht0_m).1
  have hv9_t0 : v9 ∈ t0 := (mem_filter.mp ht0_m).2
  let C0 : Comp := G.connectedComponentMk ⟨t0, ht0T⟩
  have hpos : 0 < Fintype.card Comp := Fintype.card_pos_iff.mpr ⟨C0⟩
  by_contra hne1
  have hge2 : 2 ≤ Fintype.card Comp := by change Fintype.card Comp ≠ 1 at hne1; omega
  let cFin (C : Comp) : Space := (univ.filter fun x : ↑T => G.connectedComponentMk x = C).image Subtype.val
  have hcFin_sub (C : Comp) : cFin C ⊆ T := fun a ha => by obtain ⟨x, _, rfl⟩ := mem_image.mp ha; exact x.2
  have ht0_C0 : t0 ∈ cFin C0 := mem_image.mpr ⟨⟨t0, ht0T⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  let D := T \ cFin C0
  -- D is nonempty since there is a component C ≠ C0!
  have hD_ne : D.Nonempty := by
    obtain ⟨C1, hC1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_univ C0), card_univ]; omega : 0 < ((univ : Finset Comp).erase C0).card)
    obtain ⟨x, hx⟩ := C1.nonempty_supp
    refine ⟨x.1, mem_sdiff.mpr ⟨x.2, fun h0 => ?_⟩⟩
    obtain ⟨y, hy, hyx⟩ := mem_image.mp h0
    have heq : y = x := Subtype.ext hyx
    exact (mem_erase.mp hC1).1 ((mem_filter.mp hy).2.symm.trans (heq ▸ hx)).symm
  -- Every u ∈ D meets EVERY t ∈ cFin C0!
  have hD_meet (u : Block) (hu : u ∈ D) (t : Block) (ht : t ∈ cFin C0) : (u ∩ t).Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    by_contra hne
    have hdj : Disjoint u x.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
    have hneq : (⟨u, (mem_sdiff.mp hu).1⟩ : ↑T) ≠ x := fun h => (mem_sdiff.mp hu).2 (by
      exact mem_image.mpr ⟨x, hx, congrArg Subtype.val h.symm⟩)
    have hCeq : G.connectedComponentMk ⟨u, (mem_sdiff.mp hu).1⟩ = C0 :=
      (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (⟨hneq, hdj⟩ : G.Adj ⟨u, (mem_sdiff.mp hu).1⟩ x))).trans (mem_filter.mp hx).2
    exact (mem_sdiff.mp hu).2 (mem_image.mpr ⟨⟨u, (mem_sdiff.mp hu).1⟩, mem_filter.mpr ⟨mem_univ _, hCeq⟩, rfl⟩)
  -- T_out := T.filter (Disjoint · t0) ⊆ cFin C0 and has card ≥ 5!
  let T_out := T.filter (Disjoint · t0)
  have hTout_sub : T_out ⊆ cFin C0 := fun t ht => by
    have htT := (mem_filter.mp ht).1; have hdj := (mem_filter.mp ht).2
    have hne : (⟨t, htT⟩ : ↑T) ≠ ⟨t0, ht0T⟩ := fun h => by
      have heq : t = t0 := congrArg Subtype.val h
      rw [heq] at hdj; exact disjoint_left.mp hdj hv9_t0 hv9_t0
    have hCeq : G.connectedComponentMk ⟨t, htT⟩ = C0 :=
      SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (⟨hne, hdj⟩ : G.Adj ⟨t, htT⟩ ⟨t0, ht0T⟩))
    exact mem_image.mpr ⟨⟨t, htT⟩, mem_filter.mpr ⟨mem_univ _, hCeq⟩, rfl⟩
  have hTout_ge5 : 5 ≤ T_out.card := by
    obtain ⟨a, b, hab, ht0_er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hv9_t0, h3 t0 ht0T] : (t0.erase v9).card = 2)
    have ha_t0 : a ∈ t0 := (mem_erase.mp (ht0_er.symm ▸ by simp : a ∈ t0.erase v9)).2
    have hb_t0 : b ∈ t0 := (mem_erase.mp (ht0_er.symm ▸ by simp : b ∈ t0.erase v9)).2
    have hmeet_sub : T \ T_out ⊆ insert t0 (((T.filter (a ∈ ·)).erase t0) ∪ ((T.filter (b ∈ ·)).erase t0)) := fun t ht => by
      have htT := (mem_sdiff.mp ht).1
      by_cases hteq : t = t0
      · exact mem_insert.mpr (Or.inl hteq)
      · obtain ⟨w, hw⟩ := not_disjoint_iff_nonempty_inter.mp (fun hd => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨htT, hd⟩))
        have hwt0 := (mem_inter.mp hw).2
        have hwv9 : w ≠ v9 := fun h => hteq (mem_singleton.mp (ht0_eq ▸ mem_filter.mpr ⟨htT, h ▸ (mem_inter.mp hw).1⟩))
        have hw_er : w ∈ t0.erase v9 := mem_erase.mpr ⟨hwv9, hwt0⟩
        rw [ht0_er] at hw_er; rcases mem_insert.mp hw_er with rfl | hb'
        · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hteq, mem_filter.mpr ⟨htT, (mem_inter.mp hw).1⟩⟩))
        · rw [mem_singleton.mp hb'] at hw
          exact mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨hteq, mem_filter.mpr ⟨htT, (mem_inter.mp hw).1⟩⟩))
    have hle9 : (T \ T_out).card ≤ 9 := by
      have h := card_le_card hmeet_sub
      have ha4 : ((T.filter (a ∈ ·)).erase t0).card ≤ 4 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨ht0T, ha_t0⟩)]; have := deg_le_5 h3 hlin a; omega
      have hb4 : ((T.filter (b ∈ ·)).erase t0).card ≤ 4 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨ht0T, hb_t0⟩)]; have := deg_le_5 h3 hlin b; omega
      exact h.trans ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (by omega)) 1))
    have hsp := card_sdiff_add_card_eq_card (filter_subset (Disjoint · t0) T)
    change (T \ T_out).card + T_out.card = T.card at hsp; omega
  -- Case 1: D.card = 1 -> unique u ∈ D meets all 13 other triples, contradicting ∑_{w ∈ u} (td w - 1) ≤ 12!
  by_cases hD1 : D.card = 1
  · obtain ⟨u, hu_eq⟩ := card_eq_one.mp hD1
    have huD : u ∈ D := hu_eq.symm ▸ mem_singleton_self u
    have huT : u ∈ T := (mem_sdiff.mp huD).1
    have hC0_13 : (cFin C0).card = 13 := by
      have hsp := card_sdiff_add_card_eq_card (hcFin_sub C0); change D.card + (cFin C0).card = T.card at hsp; omega
    have hsub : cFin C0 ⊆ u.biUnion fun w => (T.filter (w ∈ ·)).erase u := fun t ht => by
      obtain ⟨w, hw⟩ := hD_meet u huD t ht
      have hne : t ≠ u := fun h => (mem_sdiff.mp huD).2 (h ▸ ht)
      exact mem_biUnion.mpr ⟨w, (mem_inter.mp hw).1, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hcFin_sub C0 ht, (mem_inter.mp hw).2⟩⟩⟩
    have hle12 : (cFin C0).card ≤ 12 := by
      calc (cFin C0).card ≤ (u.biUnion fun w => (T.filter (w ∈ ·)).erase u).card := card_le_card hsub
        _ ≤ ∑ w ∈ u, ((T.filter (w ∈ ·)).erase u).card := card_biUnion_le
        _ ≤ ∑ _w ∈ u, 4 := sum_le_sum fun w hw => by
              rw [card_erase_of_mem (mem_filter.mpr ⟨huT, hw⟩)]; have := deg_le_5 h3 hlin w; omega
        _ = 12 := by rw [sum_const, smul_eq_mul, h3 u huT]
    omega
  -- Case 2: D.card ≥ 2 -> pick distinct u1, u2 ∈ D! Let A1 = u1 \ t0, A2 = u2 \ t0 (both card 2)!
  · obtain ⟨u1, hu1, u2, hu2, h12⟩ := one_lt_card.mp (by have := card_pos.mpr hD_ne; omega : 1 < D.card)
    have hA_card (u : Block) (hu : u ∈ D) : (u \ t0).card = 2 := by
      have huT := (mem_sdiff.mp hu).1
      have hne : u ≠ t0 := fun h => (mem_sdiff.mp hu).2 (h ▸ ht0_C0)
      have h1 : 1 ≤ (u ∩ t0).card := card_pos.mpr (hD_meet u hu t0 ht0_C0)
      have hle1 : (u ∩ t0).card ≤ 1 := hlin u huT t0 ht0T hne
      have hsp := card_sdiff_add_card_inter u t0; rw [h3 u huT] at hsp; omega
    let A1 := u1 \ t0; let A2 := u2 \ t0
    have hA1_2 : A1.card = 2 := hA_card u1 hu1
    have hA2_2 : A2.card = 2 := hA_card u2 hu2
    have hTout_hits (u : Block) (hu : u ∈ D) (t : Block) (ht : t ∈ T_out) : (t ∩ (u \ t0)).Nonempty := by
      obtain ⟨w, hw⟩ := hD_meet u hu t (hTout_sub ht)
      exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).2, mem_sdiff.mpr ⟨(mem_inter.mp hw).1,
        disjoint_left.mp (mem_filter.mp ht).2 (mem_inter.mp hw).2⟩⟩⟩
    by_cases hdj : Disjoint A1 A2
    · have hle4 := k22_card_le4 (filter_subset (Disjoint · t0) T) hlin (le_of_eq hA1_2) (le_of_eq hA2_2) hdj
        (fun t ht => ⟨hTout_hits u1 hu1 t ht, hTout_hits u2 hu2 t ht⟩)
      change T_out.card ≤ 4 at hle4; omega
    · -- A1 ∩ A2 has card 1 (cannot be 2 by linearity of u1 ≠ u2)!
      have hint1 : (A1 ∩ A2).card = 1 := by
        have hpos' : 1 ≤ (A1 ∩ A2).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hdj)
        have hle1 : (A1 ∩ A2).card ≤ 1 := (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans
          (hlin u1 (mem_sdiff.mp hu1).1 u2 (mem_sdiff.mp hu2).1 h12)
        omega
      obtain ⟨z, hz_eq⟩ := card_eq_one.mp hint1
      have hz1 : z ∈ A1 := (mem_inter.mp (hz_eq.symm ▸ mem_singleton_self z)).1
      have hz2 : z ∈ A2 := (mem_inter.mp (hz_eq.symm ▸ mem_singleton_self z)).2
      obtain ⟨x1, hx1_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hz1, hA1_2] : (A1.erase z).card = 1)
      obtain ⟨x2, hx2_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hz2, hA2_2] : (A2.erase z).card = 1)
      have hx1_m : x1 ∈ A1.erase z := hx1_eq.symm ▸ mem_singleton_self x1
      have hx2_m : x2 ∈ A2.erase z := hx2_eq.symm ▸ mem_singleton_self x2
      have hx12 : x1 ≠ x2 := fun h => by
        have h1 : x1 ∈ A1 ∩ A2 := mem_inter.mpr ⟨(mem_erase.mp hx1_m).2, h ▸ (mem_erase.mp hx2_m).2⟩
        rw [hz_eq] at h1; exact (mem_erase.mp hx1_m).1 (mem_singleton.mp h1)
      -- Split T_out into triples containing z (at most 3, since each uses 2 verts from (univ \ t0) \ {z, x1, x2} of size 6!)
      -- and triples not containing z (must contain both x1 and x2 -> at most 1 by linearity)!
      have hz_le3 : (T_out.filter (z ∈ ·)).card ≤ 3 := by
        let stz := T_out.filter (z ∈ ·)
        have hdisj_z : (stz : Set Block).PairwiseDisjoint fun t => t.erase z := by
          intro t1 ht1 t2 ht2 h12'
          rw [Function.onFun, disjoint_left]; intro w hw1 hw2
          have hsub : ({z, w} : Block) ⊆ t1 ∩ t2 := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
            · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
          have hc := (card_le_card hsub).trans (hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1 h12')
          rw [card_pair (mem_erase.mp hw1).1.symm] at hc; omega
        have hsub6 : stz.biUnion (fun t => t.erase z) ⊆ ((univ : Block) \ t0) \ {z, x1, x2} := fun w hw => by
          obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
          have htT := (mem_filter.mp (mem_filter.mp ht).1).1
          have htdj := (mem_filter.mp (mem_filter.mp ht).1).2
          have hzt := (mem_filter.mp ht).2
          have hw_nt0 : w ∉ t0 := disjoint_left.mp htdj (mem_erase.mp hwt).2
          have hwx1 : w ≠ x1 := fun h => by
            have hne : t ≠ u1 := fun heq => (mem_sdiff.mp hu1).2 (heq ▸ hTout_sub (mem_filter.mp ht).1)
            have hsub : ({z, x1} : Block) ⊆ t ∩ u1 := by
              intro q hq; simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl
              · exact mem_inter.mpr ⟨hzt, (mem_sdiff.mp hz1).1⟩
              · exact mem_inter.mpr ⟨h ▸ (mem_erase.mp hwt).2, (mem_sdiff.mp (mem_erase.mp hx1_m).2).1⟩
            have hc := (card_le_card hsub).trans (hlin t htT u1 (mem_sdiff.mp hu1).1 hne)
            rw [card_pair (mem_erase.mp hx1_m).1.symm] at hc; omega
          have hwx2 : w ≠ x2 := fun h => by
            have hne : t ≠ u2 := fun heq => (mem_sdiff.mp hu2).2 (heq ▸ hTout_sub (mem_filter.mp ht).1)
            have hsub : ({z, x2} : Block) ⊆ t ∩ u2 := by
              intro q hq; simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl
              · exact mem_inter.mpr ⟨hzt, (mem_sdiff.mp hz2).1⟩
              · exact mem_inter.mpr ⟨h ▸ (mem_erase.mp hwt).2, (mem_sdiff.mp (mem_erase.mp hx2_m).2).1⟩
            have hc := (card_le_card hsub).trans (hlin t htT u2 (mem_sdiff.mp hu2).1 hne)
            rw [card_pair (mem_erase.mp hx2_m).1.symm] at hc; omega
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hw_nt0⟩, by simp [(mem_erase.mp hwt).1, hwx1, hwx2]⟩
        have hsub3 : ({z, x1, x2} : Block) ⊆ (univ : Block) \ t0 := by
          simp [insert_subset_iff, (mem_sdiff.mp hz1).2, (mem_sdiff.mp (mem_erase.mp hx1_m).2).2, (mem_sdiff.mp (mem_erase.mp hx2_m).2).2]
        have hbi : (stz.biUnion fun t => t.erase z).card = 2 * stz.card := by
          rw [card_biUnion hdisj_z]
          calc _ = ∑ _t ∈ stz, 2 := sum_congr rfl fun t ht => by
                    rw [card_erase_of_mem (mem_filter.mp ht).2, h3 t (mem_filter.mp (mem_filter.mp ht).1).1]
            _ = 2 * stz.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hc := card_le_card hsub6
        rw [hbi, card_sdiff_of_subset hsub3, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h3 t0 ht0T,
            card_insert_of_notMem (by simp [(mem_erase.mp hx1_m).1.symm, (mem_erase.mp hx2_m).1.symm]), card_pair hx12] at hc
        change stz.card ≤ 3; omega
      have hnz_le1 : (T_out.filter (z ∉ ·)).card ≤ 1 := card_le_one.mpr fun t1 ht1 t2 ht2 => by
        by_contra hne
        have hboth (t : Block) (ht : t ∈ T_out.filter (z ∉ ·)) : x1 ∈ t ∧ x2 ∈ t := by
          obtain ⟨w1, hw1⟩ := hTout_hits u1 hu1 t (mem_filter.mp ht).1
          obtain ⟨w2, hw2⟩ := hTout_hits u2 hu2 t (mem_filter.mp ht).1
          have h1' : w1 ∈ A1.erase z := mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2 (h ▸ (mem_inter.mp hw1).1), (mem_inter.mp hw1).2⟩
          have h2' : w2 ∈ A2.erase z := mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2 (h ▸ (mem_inter.mp hw2).1), (mem_inter.mp hw2).2⟩
          rw [hx1_eq] at h1'; rw [hx2_eq] at h2'
          exact ⟨(mem_singleton.mp h1') ▸ (mem_inter.mp hw1).1, (mem_singleton.mp h2') ▸ (mem_inter.mp hw2).1⟩
        have hsub : ({x1, x2} : Block) ⊆ t1 ∩ t2 := by
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact mem_inter.mpr ⟨(hboth t1 ht1).1, (hboth t2 ht2).1⟩
          · exact mem_inter.mpr ⟨(hboth t1 ht1).2, (hboth t2 ht2).2⟩
        have hc := (card_le_card hsub).trans (hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1 hne)
        rw [card_pair hx12] at hc; omega
      have hsp := card_filter_add_card_filter_not (s := T_out) (p := fun t => z ∈ t)
      omega

set_option maxHeartbeats 1200000 in
/-- Every linear triple packing T on Fin 12 of size ≤ 14 with a degree-1 vertex and no 5-coloring
admits a paired 7-coloring. -/
theorem seven_coloring_14 (T : Space) (hT14 : T.card ≤ 14)
    (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T)
    (hv9 : ∃ v9 : V, (T.filter (v9 ∈ ·)).card = 1)
    (hno5 : ¬ ∃ c : ↑T → Fin 5, ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b) :
    ∃ c : ↑T → Fin 7,
      (∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b) ∧
      (∀ γ : Fin 7, (T.attach.filter fun a => c a = γ).card ≤ 2) := by
  let d := 14 - T.card
  let W := ↑T ⊕ Fin d
  let Gaux : SimpleGraph W :=
    { Adj := E19SevenPalette.gauxAdj T d
      symm := ⟨fun u v h => by
        rcases u with A | i <;> rcases v with B | j <;> dsimp only [E19SevenPalette.gauxAdj] at h ⊢
        all_goals first
          | (rw [E19SevenPalette.disjGraph_adj] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩)
          | exact h.symm
          | trivial⟩
      loopless := ⟨fun u h => by
        rcases u with A | i <;> dsimp only [E19SevenPalette.gauxAdj] at h
        · exact (E19SevenPalette.disjGraph T).loopless.irrefl A h
        · exact h rfl⟩ }
  have hmatch : ∃ M : Gaux.Subgraph, M.IsPerfectMatching := by
    refine SimpleGraph.tutte.mpr fun U hU => ?_
    rw [SimpleGraph.IsTutteViolator] at hU
    suffices hle : ((⊤ : Gaux.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard by omega
    by_cases hall_apex : ∀ j : Fin d, Sum.inr j ∈ U
    · let S : Finset ↑T := univ.filter fun x : ↑T => Sum.inl x ∈ U
      let H : Space := T \ S.image Subtype.val
      have hH_sub : H ⊆ T := sdiff_subset
      have hU_ncard : U.ncard = S.card + d := by
        have hU_eq : U = ((S.image Sum.inl ∪ univ.image Sum.inr : Finset W) : Set W) := by
          ext w; simp only [mem_coe, mem_union, mem_image, mem_univ, true_and]
          cases w with
          | inl x =>
            constructor
            · intro hx; exact Or.inl ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
            · rintro (⟨y, hy, heq⟩ | ⟨j, heq⟩); cases heq; exact (mem_filter.mp hy).2; cases heq
          | inr j =>
            exact ⟨fun _ => Or.inr ⟨j, rfl⟩, fun h => h.elim (fun ⟨_, _, heq⟩ => by cases heq) (fun _ => hall_apex j)⟩
        have hdisj : Disjoint (S.image Sum.inl : Finset W) (univ.image Sum.inr : Finset W) := by
          rw [disjoint_left]; intro w h1 h2
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2; cases heq
        rw [hU_eq, Set.ncard_coe_finset, card_union_of_disjoint hdisj,
          card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
      have hH_card : H.card + S.card = T.card := by
        have hsub : S.image Subtype.val ⊆ T := fun b hb => by obtain ⟨x, _, rfl⟩ := mem_image.mp hb; exact x.2
        rw [card_sdiff_of_subset hsub, card_image_of_injective _ Subtype.val_injective]
        have : S.card ≤ T.card := by have := card_le_univ S; rwa [Fintype.card_coe] at this
        omega
      let GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
      have hV_notU : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, x.1 ∉ U := fun x => x.2.2
      let eFun : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → ↑H := fun x =>
        match hw : x.1 with
        | Sum.inl A => ⟨A.1, mem_sdiff.mpr ⟨A.2, fun himg => by
            obtain ⟨y, hy, hyx⟩ := mem_image.mp himg
            exact hV_notU x (hw ▸ (Subtype.ext hyx : y = A) ▸ (mem_filter.mp hy).2)⟩⟩
        | Sum.inr j => False.elim (hV_notU x (hw ▸ hall_apex j))
      let eInv : ↑H → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun ⟨b, hb⟩ =>
        ⟨Sum.inl ⟨b, (mem_sdiff.mp hb).1⟩, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          refine ⟨trivial, fun hU' => (mem_sdiff.mp hb).2 ?_⟩
          exact mem_image.mpr ⟨⟨b, (mem_sdiff.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, hU'⟩, rfl⟩⟩
      let iso : GU ≃g E19SevenPalette.disjGraph H :=
        { toFun := eFun, invFun := eInv
          left_inv := fun ⟨w, hw⟩ => Subtype.ext <| by
            cases w with
            | inl A => rfl
            | inr j => exact False.elim (hw.2 (hall_apex j))
          right_inv := fun ⟨b, hb⟩ => Subtype.ext rfl
          map_rel_iff' := fun {x y} => by
            rcases x with ⟨wx, hwx⟩; rcases y with ⟨wy, hwy⟩
            cases wx with
            | inr j => exact False.elim (hwx.2 (hall_apex j))
            | inl A =>
              cases wy with
              | inr j => exact False.elim (hwy.2 (hall_apex j))
              | inl B =>
                constructor
                · intro h
                  refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                    ⟨by simp, hwx.2, by simp, hwy.2, ?_⟩)
                  exact ⟨fun he => h.1 (Subtype.ext (congrArg (Subtype.val : ↑T → Block) he)), h.2⟩
                · intro h
                  have h1 := SimpleGraph.Subgraph.deleteVerts_adj.mp h
                  exact ⟨fun he => h1.2.2.2.2.1 (Subtype.ext (congrArg (Subtype.val : ↑H → Block) he)), h1.2.2.2.2.2⟩ }
      have hodd_eq : GU.oddComponents.ncard = (E19SevenPalette.disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent ≃ (E19SevenPalette.disjGraph H).ConnectedComponent :=
          { toFun := Quot.lift (fun x => (E19SevenPalette.disjGraph H).connectedComponentMk (iso x))
              (fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr (h.map iso.toHom))
            invFun := Quot.lift (fun y => GU.connectedComponentMk (iso.symm y))
              (fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr (h.map iso.symm.toHom))
            left_inv := fun C => Quot.inductionOn C fun x => by change GU.connectedComponentMk (iso.symm (iso x)) = _; simp; rfl
            right_inv := fun C => Quot.inductionOn C fun y => by
              change (E19SevenPalette.disjGraph H).connectedComponentMk (iso (iso.symm y)) = _; simp; rfl }
        have hf_card : ∀ C : GU.ConnectedComponent, Fintype.card C.supp = Fintype.card (f C).supp := fun C =>
          Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨iso x, by
                change (E19SevenPalette.disjGraph H).connectedComponentMk (iso x) = f C
                rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx]; rfl⟩
              invFun := fun ⟨y, hy⟩ => ⟨iso.symm y, by
                have hy' : (E19SevenPalette.disjGraph H).connectedComponentMk y = f C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff (f C) y).mp hy
                change GU.connectedComponentMk (iso.symm y) = C
                apply f.injective
                have : f (GU.connectedComponentMk (iso.symm y)) = (E19SevenPalette.disjGraph H).connectedComponentMk (iso (iso.symm y)) := rfl
                rw [this, iso.apply_symm_apply, hy']⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (iso.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (iso.apply_symm_apply y) }
        have h1 : GU.oddComponents.ncard = ∑ C : GU.ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : GU.oddComponents =
              ((univ.filter (fun C : GU.ConnectedComponent => Odd (Fintype.card C.supp)) : Finset _) : Set _) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, card_filter]
        have h2 : (E19SevenPalette.disjGraph H).oddComponents.ncard =
            ∑ C : (E19SevenPalette.disjGraph H).ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : (E19SevenPalette.disjGraph H).oddComponents =
              ((univ.filter (fun C : (E19SevenPalette.disjGraph H).ConnectedComponent => Odd (Fintype.card C.supp)) : Finset _) : Set _) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, card_filter]
        rw [h1, h2]; exact Fintype.sum_equiv f _ _ fun C => by rw [hf_card C]
      -- Need H.card + (disjGraph H).oddComponents.ncard ≤ 14!
      have hH_bound : H.card + (E19SevenPalette.disjGraph H).oddComponents.ncard ≤ 14 := by
        have h3H : ∀ a ∈ H, a.card = 3 := fun a ha => h3 a (hH_sub ha)
        have hlinH : Linear H := fun a ha b hb => hlin a (hH_sub ha) b (hH_sub hb)
        have hodd_le_comp : (E19SevenPalette.disjGraph H).oddComponents.ncard ≤
            Fintype.card (E19SevenPalette.disjGraph H).ConnectedComponent := by
          have hsub : (E19SevenPalette.disjGraph H).oddComponents ⊆ Set.univ := Set.subset_univ _
          calc _ ≤ (Set.univ : Set (E19SevenPalette.disjGraph H).ConnectedComponent).ncard := Set.ncard_le_ncard hsub
            _ = _ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        have heven : Even (H.card + (E19SevenPalette.disjGraph H).oddComponents.ncard) := by
          have h1 : Even (Nat.card ↑H + (E19SevenPalette.disjGraph H).oddComponents.ncard) := by
            rcases Nat.even_or_odd (Nat.card ↑H) with h | h
            · exact h.add (Nat.not_odd_iff_even.mp ((SimpleGraph.odd_ncard_oddComponents (G := E19SevenPalette.disjGraph H)).not.mpr (Nat.not_odd_iff_even.mpr h)))
            · exact h.add_odd ((SimpleGraph.odd_ncard_oddComponents (G := E19SevenPalette.disjGraph H)).mpr h)
          simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h1
        have hH14 : H.card ≤ 14 := (card_le_card hH_sub).trans hT14
        by_cases hH11 : H.card ≤ 11
        · exact E19SevenPalette.no_tutte_violator H (by omega) (fun h => by omega) h3H hlinH
        · by_cases hH12 : H.card = 12
          · by_contra! hgt
            rcases heven with ⟨m, hm⟩
            have hodd4 : 4 ≤ (E19SevenPalette.disjGraph H).oddComponents.ncard := by omega
            have hV9 := (no_three_comps_or_ag23 H h3H hlinH (by omega)).2 hH12
            exact hno5 (five_color_of_ag23 T H hH_sub hT14 h3 hlin hH12 hV9)
          · by_cases hH13 : H.card = 13
            · by_contra! hgt
              rcases heven with ⟨m, hm⟩
              have hodd3 : 3 ≤ (E19SevenPalette.disjGraph H).oddComponents.ncard := by omega
              have hle12 := (no_three_comps_or_ag23 H h3H hlinH (by omega)).1
              omega
            · have hH14' : H.card = 14 := by omega
              have hHT_eq : H = T := eq_of_subset_of_card_le hH_sub (by omega)
              obtain ⟨v9, hv9'⟩ := hv9
              have hc1 := connected_of_card14_td1 T (by omega) h3 hlin v9 hv9'
              rw [hHT_eq] at hodd_le_comp heven ⊢
              rcases heven with ⟨m, hm⟩; omega
      rw [hodd_eq, hU_ncard]; omega
    · push Not at hall_apex
      obtain ⟨j0, hj0⟩ := hall_apex
      have hconn : ((⊤ : Gaux.Subgraph).deleteVerts U).coe.Connected := by
        have : Nonempty ((⊤ : Gaux.Subgraph).deleteVerts U).verts := ⟨⟨Sum.inr j0, trivial, hj0⟩⟩
        refine SimpleGraph.Connected.mk fun x y => ?_
        let z : ((⊤ : Gaux.Subgraph).deleteVerts U).verts := ⟨Sum.inr j0, trivial, hj0⟩
        have hxz : ((⊤ : Gaux.Subgraph).deleteVerts U).coe.Reachable x z := by
          by_cases heq : x = z
          · rw [heq]
          · refine SimpleGraph.Adj.reachable (SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x.2.2, by simp, hj0, ?_⟩))
            change E19SevenPalette.gauxAdj T d x.1 (Sum.inr j0)
            cases hx' : x.1 with
            | inl A => simp only [E19SevenPalette.gauxAdj]
            | inr j => simp only [E19SevenPalette.gauxAdj]; exact fun h => heq (Subtype.ext (by rw [hx', h]))
        have hyz : ((⊤ : Gaux.Subgraph).deleteVerts U).coe.Reachable y z := by
          by_cases heq : y = z
          · rw [heq]
          · refine SimpleGraph.Adj.reachable (SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, y.2.2, by simp, hj0, ?_⟩))
            change E19SevenPalette.gauxAdj T d y.1 (Sum.inr j0)
            cases hy' : y.1 with
            | inl A => simp only [E19SevenPalette.gauxAdj]
            | inr j => simp only [E19SevenPalette.gauxAdj]; exact fun h => heq (Subtype.ext (by rw [hy', h]))
        exact hxz.trans hyz.symm
      have hodd_le1 : ((⊤ : Gaux.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ 1 := by
        have h1 : Fintype.card ((⊤ : Gaux.Subgraph).deleteVerts U).coe.ConnectedComponent = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨hconn.nonempty.some |> ((⊤ : Gaux.Subgraph).deleteVerts U).coe.connectedComponentMk,
            fun C => Quot.inductionOn C fun x => SimpleGraph.ConnectedComponent.eq.mpr (hconn x _)⟩
        calc _ ≤ (Set.univ : Set ((⊤ : Gaux.Subgraph).deleteVerts U).coe.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = 1 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, h1]
      by_cases hU0 : U.ncard = 0
      · have hUe : U = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite U)).mp hU0
        have heven : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          have hcard : Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts = 14 := by
            rw [Nat.card_eq_fintype_card, Fintype.card_congr
              { toFun := fun x => x.1
                invFun := fun w => ⟨w, trivial, by rw [hUe]; exact Set.notMem_empty w⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }]
            simp [W, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, d]; omega
          rw [hcard]; exact ⟨7, rfl⟩
        have hodd0 : ((⊤ : Gaux.Subgraph).deleteVerts U).coe.oddComponents.ncard = 0 := by
          have := (SimpleGraph.odd_ncard_oddComponents (G := ((⊤ : Gaux.Subgraph).deleteVerts U).coe)).not.mpr (Nat.not_odd_iff_even.mpr heven)
          rcases Nat.not_odd_iff_even.mp this with ⟨m, hm⟩; omega
        omega
      · omega
  -- Convert the perfect matching M of Gaux (14 vertices -> 7 matched pairs) into a paired 7-coloring of T!
  obtain ⟨M, hM⟩ := hmatch
  have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : W) : W := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
    have h' := hpart_adj v; rw [h] at h'
    exact Gaux.loopless.irrefl v (M.adj_sub h')
  let eq14 : W ≃ Fin 14 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  let reps : Finset W := univ.filter fun v => eq14 v < eq14 (partner v)
  let nonreps : Finset W := univ.filter fun v => eq14 (partner v) < eq14 v
  have hreps_disj : Disjoint reps nonreps := by
    rw [disjoint_left]; intro v h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hreps_union : reps ∪ nonreps = univ := by
    ext v; simp only [reps, nonreps, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hne : eq14 v ≠ eq14 (partner v) := fun h => hpart_ne v (eq14.injective h).symm
      omega
  have hbij : reps.card = nonreps.card := by
    refine card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt := (mem_filter.mp hv).2
      rw [mem_filter]; refine ⟨mem_univ _, ?_⟩; rw [hpart_inv]; exact hlt
    · intro v1 _ v2 _ h; have := congrArg partner h; rwa [hpart_inv, hpart_inv] at this
    · intro w hw
      have hlt := (mem_filter.mp hw).2
      refine ⟨partner w, mem_filter.mpr ⟨mem_univ _, by rwa [hpart_inv]⟩, hpart_inv w⟩
  have hreps7 : reps.card = 7 := by
    have hsum := card_union_of_disjoint hreps_disj
    rw [hreps_union, card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  let eReps : reps ≃ Fin 7 := equivFinOfCardEq hreps7
  let rep (v : W) : W := if eq14 v < eq14 (partner v) then v else partner v
  have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
    dsimp [rep]; split_ifs with h
    · exact mem_filter.mpr ⟨mem_univ _, h⟩
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩; rw [hpart_inv]
      have hne : eq14 v ≠ eq14 (partner v) := fun h => hpart_ne v (eq14.injective h).symm
      omega
  have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
    dsimp [rep] at heq; split_ifs at heq with hu hv
    · exact Or.inl heq
    · right; rw [heq, hpart_inv v]
    · right; exact heq
    · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
  let c7 : ↑T → Fin 7 := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
  refine ⟨c7, ?_, ?_⟩
  · intro A B hAB hinter heq
    have hrep : rep (Sum.inl A) = rep (Sum.inl B) := by
      have := congrArg eReps.symm heq
      simp only [c7, Equiv.symm_apply_apply, Subtype.mk.injEq] at this; exact this
    rcases hrep_eq _ _ hrep with h | h
    · exact hAB (Sum.inl.inj h)
    · have hadj : Gaux.Adj (Sum.inl A) (Sum.inl B) := M.adj_sub (h ▸ hpart_adj (Sum.inl A))
      dsimp only [Gaux, E19SevenPalette.gauxAdj] at hadj
      have hdisj : Disjoint A.1 B.1 := ((E19SevenPalette.disjGraph_adj A B).mp hadj).2
      exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hdisj) hinter
  · intro γ
    let r : W := (eReps.symm γ).1
    have hsub : (T.attach.filter fun A => c7 A = γ).image (fun A : ↑T => (Sum.inl A : W)) ⊆ {r, partner r} := by
      intro w hw
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hw
      have hc : c7 A = γ := (mem_filter.mp hA).2
      have hrep_r : rep (Sum.inl A) = r := by
        have := congrArg (fun x => x.1) (congrArg eReps.symm hc); simpa [c7, r] using this
      have hrep_rr : rep r = r := by
        dsimp [rep]; rw [if_pos (mem_filter.mp (eReps.symm γ).2).2]
      rcases hrep_eq r (Sum.inl A) (hrep_rr.trans hrep_r.symm) with h | h
      · rw [← h]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton.mpr h.symm)
    have hcard_le2 : ({r, partner r} : Finset W).card ≤ 2 := card_le_two
    rw [← card_image_of_injective (T.attach.filter fun A => c7 A = γ)
      (Sum.inl_injective : Function.Injective (Sum.inl : ↑T → W))]
    exact (card_le_card hsub).trans hcard_le2

end E19SevenPalette14



/-! Close H2.R1.H2.R1.H1: maximum pair degree at most 7 with 13 or 14 triples. -/

namespace E19T1314Cert

open Finset
open scoped Classical

open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples
  Core.full Core.degreeNine Core.noFive Compatible Compatible.mk Absorbed Seed Seed.mk
  MatchCertificate Load HardEdges Tight ForestOn
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

open E19SevenPairedAbsorption


private lemma rd_add_ac {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
    rd M A x + ac A x = pd M x := residual_split hA x

private lemma td_v9_eq1 {L M : S} (hC : Core L M) : ∃ v9 : V, td M v9 = 1 := by
  obtain ⟨v9, hv9L⟩ := Core.degreeNine hC
  have hLd := Ldegree hC v9
  have hpL : pd L v9 = 9 := by
    change ((L.filter fun e => e.card = 2).filter fun e => v9 ∈ e).card = 9
    have heq : (L.filter fun e => e.card = 2).filter (fun e => v9 ∈ e) =
        L.filter fun e => e.card = 2 ∧ v9 ∈ e := by
      ext e; simp only [mem_filter]; tauto
    rw [heq, hv9L]
  exact ⟨v9, by omega⟩

private lemma td_pos_of_full {L M : S} (hC : Core L M) (v : V) : 1 ≤ td M v := by
  have hfull : (Triples M).biUnion id = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    have htr : Triples M = Triples L := Core.triples hC
    rw [htr, Core.full hC, card_univ, Fintype.card_fin]
  have hv : v ∈ (Triples M).biUnion id := hfull.symm ▸ mem_univ v
  obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv
  exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩

private lemma td_le_5 {L M : S} (hC : Core L M) (v : V) : td M v ≤ 5 := by
  have := d_bound hC v; omega

private lemma h3_triples {L M : S} (hC : Core L M) : ∀ a ∈ Triples M, a.card = 3 := fun a ha => by
  have hge := (mem_filter.mp ha).2
  have hle := Core.maxSize hC a (Core.subset hC (mem_filter.mp ha).1)
  omega

private lemma hlin_triples {L M : S} (hC : Core L M) : Linear (Triples M) := fun a ha b hb =>
  Core.linear hC a (Core.subset hC (mem_filter.mp ha).1) b (Core.subset hC (mem_filter.mp hb).1)

private lemma no_five_triples {L M : S} (hC : Core L M) :
    ¬ ∃ c : ↑(Triples M) → Fin 5, ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b :=
  Core.noFive hC

private lemma sum_td_all {L M : S} (hC : Core L M) : ∑ v : V, td M v = 3 * (Triples M).card := by
  have h1 : ∑ v : V, td M v = ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card := by
    simp only [td, card_filter]; rw [Finset.sum_comm]
  rw [h1]
  calc ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card
      = ∑ _a ∈ Triples M, 3 := sum_congr rfl fun a ha => by
          have : univ.filter (fun v : V => v ∈ a) = a := by ext v; simp
          rw [this, h3_triples hC a ha]
    _ = 3 * (Triples M).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Swap optimality for k = 7. -/
private lemma swap_rd_le7 {M : S} (h7 : ∀ v, pd M v ≤ 7) {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    rd M A x ≤ rd M A z + 1 := by
  obtain ⟨heP, heN⟩ := mem_sdiff.mp he
  have hxy : x ≠ y := mem_pair_ne heP
  have hyz : y ≠ z := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h => hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
  have hD : Valid c D := swap_valid hA hp hix heP heN
  obtain ⟨_, hDx, hDz, hrest⟩ := swap_counts hxy hxz hyz hp heN
  obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
  exact (score_transfer h7 hA hD hxz hxD hzD hrD).1 (hm D hD)

/-- Recolor-and-Add lemma for k = 7. -/
private lemma recolor_no_common_free7 {M : S} (h7 : ∀ v, pd M v ≤ 7) {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    used c A y ∪ used c A z = univ := by
  by_contra hne
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (s := used c A y ∪ used c A z) (t := (univ : Finset I))
    (lt_of_le_of_ne (card_le_univ _) (fun h => hne (eq_of_subset_of_card_le (subset_univ _) (by omega))))
  have hjy : j ∉ used c A y := fun h => hj (mem_union_left _ h)
  have hjz : j ∉ used c A z := fun h => hj (mem_union_right _ h)
  have hji : j ≠ i := fun h => hjy (h ▸ mem_union_right _ (mem_pc.mpr ⟨({y, z}, i), hp, by simp, rfl⟩))
  obtain ⟨heP, heN⟩ := mem_sdiff.mp he
  let A1 := A.erase ({y, z}, i)
  have hA1 : Valid c A1 := valid_sub hA (erase_subset _ _)
  have hnot_yz : ({y, z} : B) ∉ A1.image Prod.fst := fun h => by
    obtain ⟨q, hq, hq1⟩ := mem_image.mp h
    obtain ⟨hqne, hqA⟩ := mem_erase.mp hq
    exact (hA.2 q hqA ({y, z}, i) hp hqne).1 hq1
  let A2 := insert (({y, z} : B), j) A1
  have hA2 : Valid c A2 :=
    valid_ins hA1 (hA.1 _ hp).1 hnot_yz fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact fun h => hjy (used_sub (erase_subset _ _) w h)
      · exact fun h => hjz (used_sub (erase_subset _ _) w h)
  have hnot_xy : ({x, y} : B) ∉ A2.image Prod.fst := by
    intro h; rw [image_insert] at h
    rcases mem_insert.mp h with heq | h1
    · exact heN (mem_image.mpr ⟨({y, z}, i), hp, heq.symm⟩)
    · obtain ⟨q, hq, hq1⟩ := mem_image.mp h1
      exact heN (mem_image.mpr ⟨q, (mem_erase.mp hq).2, hq1⟩)
  have hi_not_A2 (w : V) (hw1 : i ∉ used c A1 w) : i ∉ used c A2 w := by
    intro hu
    rcases mem_union.mp hu with ht | hq
    · exact hw1 (mem_union_left _ ht)
    · obtain ⟨q, hq, hqw, hqi⟩ := mem_pc.mp hq
      rcases mem_insert.mp hq with rfl | hq1
      · exact hji hqi
      · exact hw1 (mem_union_right _ (mem_pc.mpr ⟨q, hq1, hqw, hqi⟩))
  let A3 := insert (({x, y} : B), i) A2
  have hA3 : Valid c A3 :=
    valid_ins hA2 heP hnot_xy fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hi_not_A2 w fun h => hix (used_sub (erase_subset _ _) w h)
      · exact hi_not_A2 w (erase_free hA hp (by simp))
  have himg : A3.image Prod.fst = insert {x, y} (A.image Prod.fst) := by
    ext e; simp only [A3, A2, A1, image_insert, mem_insert, mem_image, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨q, ⟨_, hqA⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨({y, z}, i), hp, rfl⟩
      · exact Or.inr ⟨q, hqA, rfl⟩
    · rintro (rfl | ⟨q, hqA, rfl⟩)
      · exact Or.inl rfl
      · by_cases hqp : q = ({y, z}, i)
        · subst hqp; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q, ⟨hqp, hqA⟩, rfl⟩)
  have hrem : remaining M A3 = (remaining M A).erase {x, y} := by
    ext e; simp only [remaining, himg, mem_sdiff, mem_insert, mem_erase]; tauto
  have hrd (w : V) : rd M A3 w = if w = x ∨ w = y then rd M A w - 1 else rd M A w := by
    change PairDegree (remaining M A3) w = _
    rw [hrem]
    by_cases hw : w = x ∨ w = y
    · rw [if_pos hw]
      have hmem : ({x, y} : B) ∈ (remaining M A).filter (w ∈ ·) :=
        mem_filter.mpr ⟨he, by rcases hw with rfl | rfl <;> simp⟩
      have heq : ((remaining M A).erase {x, y}).filter (w ∈ ·) =
          ((remaining M A).filter (w ∈ ·)).erase {x, y} := by
        ext e; simp only [mem_filter, mem_erase]; tauto
      change (((remaining M A).erase {x, y}).filter (w ∈ ·)).card = ((remaining M A).filter (w ∈ ·)).card - 1
      rw [heq, card_erase_of_mem hmem]
    · rw [if_neg hw]
      have hnot : w ∉ ({x, y} : B) := by simp [hw]
      have heq : ((remaining M A).erase {x, y}).filter (w ∈ ·) =
          (remaining M A).filter (w ∈ ·) := by
        ext e; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hnot (h ▸ h2), h1⟩, h2⟩⟩
      change (((remaining M A).erase {x, y}).filter (w ∈ ·)).card = ((remaining M A).filter (w ∈ ·)).card
      rw [heq]
  have hrx : 1 ≤ rd M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hrd_le7 (w : V) : rd M A w ≤ 7 := by have := rd_add_ac hA w; have := h7 w; omega
  have hsc : score M A < score M A3 := by
    unfold score weight
    refine sum_lt_sum (fun w _ => ?_) ⟨x, mem_univ x, ?_⟩
    · rw [hrd w]; split_ifs with h
      · have hsq : (rd M A w - 1) ^ 2 ≤ rd M A w ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
        omega
      · exact le_rfl
    · rw [hrd x, if_pos (Or.inl rfl)]
      have h7x := hrd_le7 x
      have hsq : (rd M A x - 1) ^ 2 < rd M A x ^ 2 :=
        Nat.pow_lt_pow_left (by omega : rd M A x - 1 < rd M A x) (by decide)
      have h49 : rd M A x ^ 2 ≤ 49 := by nlinarith
      omega
  have := hm A3 hA3
  omega

/-- Universal high-vertex count bound and exact equality structure at |Triples M| = 13, |high M| = 4. -/
private lemma high_bound_and_exact {L M : S} (hC : Core L M) (h7 : ∀ v, pd M v ≤ 7)
    (v9 : V) (hv9 : td M v9 = 1) :
    let O := insert v9 (high M)
    let R := (univ : B) \ O
    v9 ∉ high M ∧
    (∀ x ∈ high M, td M x = 2 ∧ pd M x = 7) ∧
    3 * (high M).card + 3 * (Triples M).card ≤ 56 ∧
    3 * (Triples M).card ≤ (R.card).choose 2 + 4 * (high M).card + 2 ∧
    (3 * (Triples M).card = (R.card).choose 2 + 4 * (high M).card + 2 →
      (∀ u ∈ R, ∀ v ∈ R, ({u, v} : B) ∉ Pairs M) ∧
      (∀ v ∈ R, pd M v ≤ O.card) ∧
      (∀ t ∈ Triples M, (t ∩ O).card ≤ 1)) := by
  intro O R
  have hv9_nh : v9 ∉ high M := fun h => by
    have := (mem_filter.mp h).2; have := h7 v9; omega
  have hhi_prop (x : V) (hx : x ∈ high M) : td M x = 2 ∧ pd M x = 7 := by
    have := (mem_filter.mp hx).2; have := h7 x; have := d_bound hC x; omega
  have hO_card : O.card = (high M).card + 1 := card_insert_of_notMem hv9_nh
  have hR_card : R.card + O.card = 12 := by
    dsimp [R]; rw [card_sdiff_of_subset (subset_univ O), card_univ, Fintype.card_fin]
    have := card_le_univ O; rw [Fintype.card_fin] at this; omega
  -- Pairwise disjointness of (t ∩ R).powersetCard 2 for t ∈ Triples M:
  have hdisj : ((Triples M : S) : Set B).PairwiseDisjoint fun t => (t ∩ R).powersetCard 2 := by
    intro t1 ht1 t2 ht2 h12
    rw [Function.onFun, disjoint_left]; intro e he1 he2
    have h1 := mem_powersetCard.mp he1; have h2 := mem_powersetCard.mp he2
    have hsub : e ⊆ t1 ∩ t2 := subset_inter (h1.1.trans inter_subset_left) (h2.1.trans inter_subset_left)
    have hc := (card_le_card hsub).trans (hlin_triples hC t1 ht1 t2 ht2 h12)
    omega
  have hsub_R2 : (Triples M).biUnion (fun t => (t ∩ R).powersetCard 2) ⊆ R.powersetCard 2 :=
    biUnion_subset.mpr fun t _ e he => by
      have h := mem_powersetCard.mp he; exact mem_powersetCard.mpr ⟨h.1.trans inter_subset_right, h.2⟩
  have hcov_le : ∑ t ∈ Triples M, ((t ∩ R).powersetCard 2).card ≤ (R.card).choose 2 := by
    rw [← card_biUnion hdisj, ← card_powersetCard]; exact card_le_card hsub_R2
  -- Pointwise inequality: 2 * |t ∩ R| ≤ 3 + C(|t ∩ R|, 2), with strict inequality iff |t ∩ R| ≤ 1:
  have hpt (t : B) (ht : t ∈ Triples M) : 2 * (t ∩ R).card ≤ 3 + ((t ∩ R).powersetCard 2).card := by
    rw [card_powersetCard]
    have hle3 : (t ∩ R).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC t ht))
    interval_cases (t ∩ R).card <;> decide
  have hsum_O : ∑ v ∈ O, td M v = 1 + 2 * (high M).card := by
    dsimp [O]; rw [sum_insert hv9_nh, hv9]
    have hhi : ∑ x ∈ high M, td M x = 2 * (high M).card := by
      calc _ = ∑ _x ∈ high M, 2 := sum_congr rfl fun x hx => (hhi_prop x hx).1
        _ = 2 * (high M).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [hhi]
  have hsum_R : ∑ v ∈ R, td M v + (1 + 2 * (high M).card) = 3 * (Triples M).card := by
    rw [← hsum_O]; dsimp [R]; rw [sum_sdiff (subset_univ O)]; exact sum_td_all hC
  have hsum_R_le : ∑ v ∈ R, td M v ≤ 5 * R.card := by
    calc _ ≤ ∑ _v ∈ R, 5 := sum_le_sum fun v _ => td_le_5 hC v
      _ = 5 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_inc : ∑ t ∈ Triples M, (t ∩ R).card = ∑ v ∈ R, td M v := by
    have h1 (t : B) : (t ∩ R).card = (R.filter (· ∈ t)).card := by congr 1; ext v; simp [and_comm]
    simp only [h1, card_filter]; rw [Finset.sum_comm]
  have hsum_pt : 2 * ∑ t ∈ Triples M, (t ∩ R).card ≤ 3 * (Triples M).card + ∑ t ∈ Triples M, ((t ∩ R).powersetCard 2).card := by
    rw [mul_sum]
    calc ∑ t ∈ Triples M, 2 * (t ∩ R).card
        ≤ ∑ t ∈ Triples M, (3 + ((t ∩ R).powersetCard 2).card) := sum_le_sum hpt
      _ = 3 * (Triples M).card + ∑ t ∈ Triples M, ((t ∩ R).powersetCard 2).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  refine ⟨hv9_nh, hhi_prop, by omega, by omega, fun heq => ?_⟩
  have hcov_eq : ∑ t ∈ Triples M, ((t ∩ R).powersetCard 2).card = (R.card).choose 2 := by omega
  have hbi_eq : (Triples M).biUnion (fun t => (t ∩ R).powersetCard 2) = R.powersetCard 2 :=
    eq_of_subset_of_card_le hsub_R2 (by rw [card_biUnion hdisj, card_powersetCard, hcov_eq])
  have hno_pair (u : V) (hu : u ∈ R) (v : V) (hv : v ∈ R) : ({u, v} : B) ∉ Pairs M := fun hp => by
    have huv := mem_pair_ne hp
    have hmem : ({u, v} : B) ∈ (Triples M).biUnion fun t => (t ∩ R).powersetCard 2 :=
      hbi_eq.symm ▸ mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hu, hv], card_pair huv⟩
    obtain ⟨t, ht, het⟩ := mem_biUnion.mp hmem
    have hne : ({u, v} : B) ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t ht; rw [h] at c1; omega
    have hsub : ({u, v} : B) ⊆ ({u, v} : B) ∩ t := subset_inter Subset.rfl ((mem_powersetCard.mp het).1.trans inter_subset_left)
    have hc := (card_le_card hsub).trans
      (Core.linear hC {u, v} (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp ht).1) hne)
    rw [card_pair huv] at hc; omega
  have hpd_R (v : V) (hv : v ∈ R) : pd M v ≤ O.card := by
    have hsub : nb (Pairs M) v ⊆ O := fun w hw => by
      by_contra hnot
      exact hno_pair v hv w (mem_sdiff.mpr ⟨mem_univ _, hnot⟩) (mem_nb.mp hw)
    have h := card_le_card hsub
    rwa [nb_card (E := Pairs M) (fun _ he => pair2 he) v] at h
  have ht_O_le1 (t : B) (ht : t ∈ Triples M) : (t ∩ O).card ≤ 1 := by
    have hpt_eq : 2 * (t ∩ R).card = 3 + ((t ∩ R).powersetCard 2).card := by
      have htot : ∑ s ∈ Triples M, 2 * (s ∩ R).card =
          ∑ s ∈ Triples M, (3 + ((s ∩ R).powersetCard 2).card) := by
        rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]; omega
      by_contra hne
      have hlt : 2 * (t ∩ R).card < 3 + ((t ∩ R).powersetCard 2).card := lt_of_le_of_ne (hpt t ht) hne
      have hlt_sum : ∑ s ∈ Triples M, 2 * (s ∩ R).card <
          ∑ s ∈ Triples M, (3 + ((s ∩ R).powersetCard 2).card) := sum_lt_sum hpt ⟨t, ht, hlt⟩
      omega
    have hge2 : 2 ≤ (t ∩ R).card := by
      rw [card_powersetCard] at hpt_eq
      have hle3 : (t ∩ R).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC t ht))
      interval_cases (t ∩ R).card <;> simp_all
    have hsp : (t ∩ R).card + (t ∩ O).card = 3 := by
      have hd : Disjoint (t ∩ R) (t ∩ O) := disjoint_left.mpr fun w h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hu : (t ∩ R) ∪ (t ∩ O) = t := by
        ext w; simp only [R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      rw [← card_union_of_disjoint hd, hu, h3_triples hC t ht]
    omega
  exact ⟨hno_pair, hpd_R, ht_O_le1⟩

/-- Helper: a subset W ⊆ high M of size 3 cannot have min hard degree ≥ 2 (3 + 3 + 3 = 9 > 7). -/
private lemma no_triangle_high {L M : S} (hC : Core L M) (h7 : ∀ v, pd M v ≤ 7)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A) (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {W : B} (hW : W ⊆ Tight (remaining M A) 5) (hWhigh : W ⊆ high M)
    (hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card)
    (hW3 : W.card = 3) : False := by
  obtain ⟨a, b, c', hab, hac, hbc, hWeq⟩ := card_eq_three.mp hW3
  have haW : a ∈ W := by rw [hWeq]; simp
  have hbW : b ∈ W := by rw [hWeq]; simp
  have hcW : c' ∈ W := by rw [hWeq]; simp
  have hF3 (x : V) (hx : x ∈ W) : ((univ : Finset I) \ used c A x).card = 3 := by
    have hrx : rd M A x = 5 := (mem_filter.mp (hW hx)).2
    have hxh : x ∈ high M := hWhigh hx
    have := (mem_filter.mp hxh).2; have := h7 x; have := d_bound hC x; have := rd_add_ac hA x
    have huc := used_card hc hA x
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hadj_all (x y : V) (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) : ({x, y} : B) ∈ remaining M A := by
    have hex := hdeg2 x hx
    have hsub : ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W) ⊆
        (W.erase x).image fun z => ({x, z} : B) := fun e he => by
      obtain ⟨heH, hxe, heW⟩ := mem_filter.mp he
      obtain ⟨z, hxz, rfl⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp heH).1).1) hxe
      exact mem_image.mpr ⟨z, mem_erase.mpr ⟨hxz, heW (by simp)⟩, rfl⟩
    have hcard2 : ((W.erase x).image fun z => ({x, z} : B)).card ≤ 2 :=
      card_image_le.trans (by rw [card_erase_of_mem hx, hW3])
    have heq := eq_of_subset_of_card_le hsub (by omega)
    have hmem : ({x, y} : B) ∈ (HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W :=
      heq.symm ▸ mem_image.mpr ⟨y, mem_erase.mpr ⟨hxy.symm, hy⟩, rfl⟩
    exact (mem_filter.mp (mem_filter.mp hmem).1).1
  have hFdisj (x y : V) (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
      Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) := by
    rw [disjoint_left]; intro i hi1 hi2
    obtain ⟨heP, heN⟩ := mem_sdiff.mp (hadj_all x y hx hy hxy)
    have hu := no_add hA hm hcard heP heN
    have hmem : i ∈ used c A x ∪ used c A y := hu.symm ▸ mem_univ i
    exact (mem_union.mp hmem).elim (mem_sdiff.mp hi1).2 (mem_sdiff.mp hi2).2
  have h9 : (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A c')).card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hFdisj a c' haW hcW hac, hFdisj b c' hbW hcW hbc⟩),
        card_union_of_disjoint (hFdisj a b haW hbW hab), hF3 a haW, hF3 b hbW, hF3 c' hcW]
  have hle7 := card_le_univ (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A c'))
  rw [Fintype.card_fin] at hle7; omega

/-- Helper: extract the two high hard neighbors h1, h2 and their mate pairs Z12, Z34 for any v ∈ W \ high M. -/
private lemma nonhigh_mates {L M : S} (hC : Core L M) (h7 : ∀ v, pd M v ≤ 7)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A) (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {W : B} (hW : W ⊆ Tight (remaining M A) 5)
    (hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card)
    {v : V} (hvW : v ∈ W) (hv_nh : v ∉ high M) :
    ∃ h1 h2 : V, ∃ Z12 Z34 : B,
      h1 ∈ W ∧ h2 ∈ W ∧ h1 ∈ high M ∧ h2 ∈ high M ∧ h1 ≠ h2 ∧ v ≠ h1 ∧ v ≠ h2 ∧
      ({v, h1} : B) ∈ remaining M A ∧ ({v, h2} : B) ∈ remaining M A ∧
      ({h1, h2} : B) ∉ remaining M A ∧
      (used c A v).card = 3 ∧ used c A h1 = univ \ used c A v ∧ used c A h2 = univ \ used c A v ∧
      td M v ≤ 3 ∧
      Z12.card = 2 ∧ Z34.card = 2 ∧
      (∀ z ∈ Z12, (∃ i, (({h1, z} : B), i) ∈ A) ∧ rd M A z ≥ 4 ∧ ac A z ≥ 1 ∧ td M z ≤ 3 ∧
        used c A v ⊆ used c A z ∧ z ∉ nb (remaining M A) v ∧ z ≠ v ∧ z ≠ h1 ∧ z ≠ h2) ∧
      (∀ z ∈ Z34, (∃ i, (({h2, z} : B), i) ∈ A) ∧ rd M A z ≥ 4 ∧ ac A z ≥ 1 ∧ td M z ≤ 3 ∧
        used c A v ⊆ used c A z ∧ z ∉ nb (remaining M A) v ∧ z ≠ v ∧ z ≠ h1 ∧ z ≠ h2) ∧
      (∀ z ∈ Z12 ∩ Z34, z ∈ high M ∧ rd M A z = 4) := by
  have hload_le4 (u : V) (huW : u ∈ W) : Load M (12 - 7) u ≤ 4 := by
    have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
    have := rd_add_ac hA u; have := h7 u; have := d_bound hC u; change td M u + (pd M u - 5) ≤ 4; omega
  have hload_eq4 (u : V) (huW : u ∈ W) : Load M (12 - 7) u = 4 ↔ u ∈ high M := by
    have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
    have := rd_add_ac hA u; have := h7 u; have := d_bound hC u
    change td M u + (pd M u - 5) = 4 ↔ u ∈ univ.filter fun x => 9 ≤ pd M x + td M x
    simp only [mem_filter, mem_univ, true_and]; omega
  have hrv5 : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
  have hdv_pos := hdeg2 v hvW
  obtain ⟨e1, he1, e2, he2, he12⟩ := one_lt_card.mp (by omega : 1 < ((HardEdges M (remaining M A) 7).filter fun e => v ∈ e ∧ e ⊆ W).card)
  obtain ⟨he1H, hv1, he1W⟩ := mem_filter.mp he1
  obtain ⟨he2H, hv2, he2W⟩ := mem_filter.mp he2
  obtain ⟨h1, hvh1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hv1
  obtain ⟨h2, hvh2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hv2
  have hh12 : h1 ≠ h2 := fun h => he12 (he1_eq.trans (h ▸ he2_eq.symm))
  have hh1W : h1 ∈ W := he1W (by rw [he1_eq]; simp)
  have hh2W : h2 ∈ W := he2W (by rw [he2_eq]; simp)
  have hrem1 : ({v, h1} : B) ∈ remaining M A := he1_eq ▸ (mem_filter.mp he1H).1
  have hrem2 : ({v, h2} : B) ∈ remaining M A := he2_eq ▸ (mem_filter.mp he2H).1
  have hv_load3 : Load M (12 - 7) v = 3 ∧ h1 ∈ high M ∧ h2 ∈ high M := by
    have hlv_le3 : Load M (12 - 7) v ≤ 3 := by
      have := hload_le4 v hvW; have := (hload_eq4 v hvW).not.mpr hv_nh; omega
    have h7_1 := (mem_filter.mp he1H).2; rw [he1_eq, sum_pair hvh1.symm] at h7_1
    have h7_2 := (mem_filter.mp he2H).2; rw [he2_eq, sum_pair hvh2.symm] at h7_2
    have h14 := hload_le4 h1 hh1W; have h24 := hload_le4 h2 hh2W
    exact ⟨by omega, (hload_eq4 h1 hh1W).mp (by omega), (hload_eq4 h2 hh2W).mp (by omega)⟩
  have huv3 : (used c A v).card = 3 := by
    have := hv_load3.1; change td M v + (pd M v - 5) = 3 at this
    have := rd_add_ac hA v; rw [used_card hc hA v]; omega
  have htdv3 : td M v ≤ 3 := by
    have := hv_load3.1; change td M v + (pd M v - 5) = 3 at this; omega
  have hh_props (h : V) (hhW : h ∈ W) (hhh : h ∈ high M) (hrem : ({v, h} : B) ∈ remaining M A) :
      ac A h = 2 ∧ (used c A h).card = 4 ∧ used c A h = univ \ used c A v := by
    have hrh : rd M A h = 5 := (mem_filter.mp (hW hhW)).2
    have := (mem_filter.mp hhh).2; have := h7 h; have := d_bound hC h; have := rd_add_ac hA h
    have huc := used_card hc hA h
    have h4 : (used c A h).card = 4 := by omega
    obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
    have hu := no_add hA hm hcard heP heN
    have hdisj : Disjoint (used c A v) (used c A h) := by
      have hc' := card_union_add_card_inter (used c A v) (used c A h)
      rw [hu, card_univ, Fintype.card_fin, huv3, h4] at hc'
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    refine ⟨by omega, h4, ?_⟩
    ext i; simp only [mem_sdiff, mem_univ, true_and]
    exact ⟨fun hi hv => disjoint_left.mp hdisj hv hi, fun hnv => (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left hnv⟩
  have hp1 := hh_props h1 hh1W hv_load3.2.1 hrem1
  have hp2 := hh_props h2 hh2W hv_load3.2.2 hrem2
  have hnot_h12 : ({h1, h2} : B) ∉ remaining M A := fun h => by
    obtain ⟨heP, heN⟩ := mem_sdiff.mp h
    have hu := no_add hA hm hcard heP heN
    rw [hp1.2.2, hp2.2.2, union_idempotent] at hu
    have hc' := congrArg card hu
    rw [← hp1.2.2, hp1.2.1, card_univ, Fintype.card_fin] at hc'; omega
  have hmate_set (h : V) (hhW : h ∈ W) (hhh : h ∈ high M) (hrem : ({v, h} : B) ∈ remaining M A)
      (hac2 : ac A h = 2) (hused_eq : used c A h = univ \ used c A v) :
      ∃ Z : B, Z.card = 2 ∧
        ∀ z ∈ Z, (∃ i, (({h, z} : B), i) ∈ A) ∧ rd M A z ≥ 4 ∧ ac A z ≥ 1 ∧ td M z ≤ 3 ∧
          used c A v ⊆ used c A z ∧ z ∉ nb (remaining M A) v ∧ z ≠ v ∧ z ≠ h1 ∧ z ≠ h2 := by
    obtain ⟨q1, q2, hq12, hai_eq⟩ := card_eq_two.mp hac2
    have hq1_ai : q1 ∈ ai A h := by rw [hai_eq]; simp
    have hq2_ai : q2 ∈ ai A h := by rw [hai_eq]; simp
    obtain ⟨z1, hhz1, hq1_eq⟩ := ends (pair2 (hA.1 q1 (mem_filter.mp hq1_ai).1).1) (mem_filter.mp hq1_ai).2
    obtain ⟨z2, hhz2, hq2_eq⟩ := ends (pair2 (hA.1 q2 (mem_filter.mp hq2_ai).1).1) (mem_filter.mp hq2_ai).2
    have hz12 : z1 ≠ z2 := fun h' => (hA.2 q1 (mem_filter.mp hq1_ai).1 q2 (mem_filter.mp hq2_ai).1 hq12).1
      (hq1_eq.trans (h' ▸ hq2_eq.symm))
    refine ⟨{z1, z2}, card_pair hz12, fun z hz => ?_⟩
    have hex_q : ∃ q ∈ ai A h, q.1 = {h, z} := by
      rcases mem_insert.mp hz with rfl | h'
      · exact ⟨q1, hq1_ai, hq1_eq⟩
      · exact ⟨q2, hq2_ai, (mem_singleton.mp h') ▸ hq2_eq⟩
    obtain ⟨q, hq_ai, hq_eq⟩ := hex_q
    have hqA := (mem_filter.mp hq_ai).1
    have hq_pair : (({h, z} : B), q.2) ∈ A := by rcases q with ⟨e, i⟩; dsimp at hq_eq ⊢; rwa [← hq_eq]
    have hiq_h : q.2 ∈ used c A h := mem_union_right _ (mem_pc.mpr ⟨_, hq_pair, by simp, rfl⟩)
    have hiq_not_v : q.2 ∉ used c A v := by rw [hused_eq] at hiq_h; exact (mem_sdiff.mp hiq_h).2
    have hrz4 : 4 ≤ rd M A z := by have := swap_rd_le7 h7 hA hm hrem hq_pair hiq_not_v; omega
    have hrec := recolor_no_common_free7 h7 hA hm hrem hq_pair hiq_not_v
    have hv_sub_z : used c A v ⊆ used c A z := fun j hj => by
      have hnot_h : j ∉ used c A h := by rw [hused_eq]; simp [hj]
      exact (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_left hnot_h
    have hacz1 : 1 ≤ ac A z := card_pos.mpr ⟨_, mem_filter.mpr ⟨hq_pair, by simp⟩⟩
    have htdz3 : td M z ≤ 3 := by have := rd_add_ac hA z; have := d_bound hC z; omega
    have hz_not_nb : z ∉ nb (remaining M A) v := fun hnb => by
      obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hnb)
      have hu := no_add hA hm hcard heP heN
      have hzu : used c A z = univ := by rw [← union_eq_right.mpr hv_sub_z, hu]
      have h7z : (used c A z).card = 7 := by rw [hzu, card_univ, Fintype.card_fin]
      have := load_bound_nine hC h7 hc hA z; omega
    have hzv : z ≠ v := fun h' => (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hq_pair, by rw [h', pair_comm]⟩)
    have hzh1 : z ≠ h1 := fun h' => by
      have hsub := hv_sub_z
      rw [h', hp1.2.2] at hsub
      obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < (used c A v).card)
      exact (mem_sdiff.mp (hsub hj)).2 hj
    have hzh2 : z ≠ h2 := fun h' => by
      have hsub := hv_sub_z
      rw [h', hp2.2.2] at hsub
      obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < (used c A v).card)
      exact (mem_sdiff.mp (hsub hj)).2 hj
    exact ⟨⟨q.2, hq_pair⟩, hrz4, hacz1, htdz3, hv_sub_z, hz_not_nb, hzv, hzh1, hzh2⟩
  obtain ⟨Z12, hZ12_card, hZ12⟩ := hmate_set h1 hh1W hv_load3.2.1 hrem1 hp1.1 hp1.2.2
  obtain ⟨Z34, hZ34_card, hZ34⟩ := hmate_set h2 hh2W hv_load3.2.2 hrem2 hp2.1 hp2.2.2
  refine ⟨h1, h2, Z12, Z34, hh1W, hh2W, hv_load3.2.1, hv_load3.2.2, hh12, hvh1.symm, hvh2.symm,
    hrem1, hrem2, hnot_h12, huv3, hp1.2.2, hp2.2.2, htdv3, hZ12_card, hZ34_card, hZ12, hZ34, ?_⟩
  intro z hz
  obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
  obtain ⟨⟨i1, hi1⟩, hrz4, _, _, hv_sub_z, _, _, _, _⟩ := hZ12 z hz1
  obtain ⟨⟨i2, hi2⟩, _, _, _, _, _, _, _, _⟩ := hZ34 z hz2
  have hi1_nv : i1 ∉ used c A v := by
    have : i1 ∈ used c A h1 := mem_union_right _ (mem_pc.mpr ⟨_, hi1, by simp, rfl⟩)
    rw [hp1.2.2] at this; exact (mem_sdiff.mp this).2
  have hi2_nv : i2 ∉ used c A v := by
    have : i2 ∈ used c A h2 := mem_union_right _ (mem_pc.mpr ⟨_, hi2, by simp, rfl⟩)
    rw [hp2.2.2] at this; exact (mem_sdiff.mp this).2
  have hi12_ne : i1 ≠ i2 := fun h' => by
    have hne : (({h1, z} : B), i1) ≠ (({h2, z} : B), i2) := fun heq => by
      have hfst : ({h1, z} : B) = ({h2, z} : B) := congrArg Prod.fst heq
      have h1in : h1 ∈ ({h2, z} : B) := hfst ▸ by simp
      rcases mem_insert.mp h1in with h | h
      · exact hh12 h
      · exact (hZ12 z hz1).2.2.2.2.2.2.2.1 (mem_singleton.mp h).symm
    have hdisj := (hA.2 _ hi1 _ hi2 hne).2 h'
    exact disjoint_left.mp hdisj (by simp : z ∈ ({h1, z} : B)) (by simp : z ∈ ({h2, z} : B))
  have hi1_z : i1 ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨_, hi1, by simp, rfl⟩)
  have hi2_z : i2 ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨_, hi2, by simp, rfl⟩)
  have huz5 : 5 ≤ (used c A z).card := by
    have hsub : insert i1 (insert i2 (used c A v)) ⊆ used c A z :=
      insert_subset_iff.mpr ⟨hi1_z, insert_subset_iff.mpr ⟨hi2_z, hv_sub_z⟩⟩
    have hc' := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hi12_ne, hi1_nv]), card_insert_of_notMem hi2_nv, huv3] at hc'; exact hc'
  have hlb := load_bound_nine hC h7 hc hA z
  have huc := used_card hc hA z
  have hrac := rd_add_ac hA z
  exact ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, by omega⟩

/-- Helper: extract a second hard neighbor v2 ∈ W \ {v0} of h1. -/
private lemma second_hard_nb {M : S} {A : Assign} {W : B} {h1 v0 : V}
    (hh1W : h1 ∈ W) (hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card) :
    ∃ v2 ∈ W, v2 ≠ v0 ∧ v2 ≠ h1 ∧ ({h1, v2} : B) ∈ remaining M A := by
  have h2 := hdeg2 h1 hh1W
  obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (by omega : 1 < ((HardEdges M (remaining M A) 7).filter fun e => h1 ∈ e ∧ e ⊆ W).card)
  obtain ⟨he1H, hh1, he1W⟩ := mem_filter.mp he1
  obtain ⟨he2H, hh2, he2W⟩ := mem_filter.mp he2
  obtain ⟨u1, h1u1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hh1
  obtain ⟨u2, h1u2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hh2
  have hu12 : u1 ≠ u2 := fun h => h12 (he1_eq.trans (h ▸ he2_eq.symm))
  by_cases h : u1 = v0
  · exact ⟨u2, he2W (by rw [he2_eq]; simp), fun h' => hu12 (h.trans h'.symm), h1u2, he2_eq ▸ (mem_filter.mp he2H).1⟩
  · exact ⟨u1, he1W (by rw [he1_eq]; simp), h, h1u1, he1_eq ▸ (mem_filter.mp he1H).1⟩

/-- Helper: bound ∑ v : V, td M v given a partition into a high-subset H (td = 2), a low-subset L3 (td ≤ 3),
a medium-subset L4 (td ≤ 4), and the rest (td ≤ 5), accounting for v9 ∉ H (td v9 = 1). -/
private lemma sum_td_bound_v9 {L M : S} (hC : Core L M) (v9 : V) (hv9 : td M v9 = 1)
    (H L3 L4 : B) (hdHL3 : Disjoint H L3) (hdHL4 : Disjoint H L4) (hdL34 : Disjoint L3 L4)
    (hH : ∀ x ∈ H, td M x = 2) (hL3 : ∀ x ∈ L3, td M x ≤ 3) (hL4 : ∀ x ∈ L4, td M x ≤ 4)
    (hv9_nH : v9 ∉ H) :
    ∑ v : V, td M v ≤ 60 - 3 * H.card - 2 * L3.card - L4.card - 2 := by
  let f : V → ℕ := fun v =>
    if v ∈ H then 2 else if v ∈ L3 then 3 else if v ∈ L4 then 4 else 5
  have hle : ∀ v ∈ (univ : B), td M v ≤ f v := fun v _ => by
    dsimp [f]; split_ifs with h1 h2 h3
    · exact le_of_eq (hH v h1)
    · exact hL3 v h2
    · exact hL4 v h3
    · exact td_le_5 hC v
  have hv9_drop : td M v9 + 2 ≤ f v9 := by
    dsimp [f]; rw [if_neg hv9_nH]; split_ifs <;> omega
  have hsum_drop : (∑ v : V, td M v) + 2 ≤ ∑ v : V, f v := by
    rw [← add_sum_erase _ _ (mem_univ v9), ← add_sum_erase _ f (mem_univ v9)]
    have hrest := sum_le_sum fun v (hv : v ∈ univ.erase v9) => hle v (mem_univ v)
    omega
  have hsum_f : ∑ v : V, f v + 3 * H.card + 2 * L3.card + L4.card = 60 := by
    have hsplit : ∑ v : V, (f v + (if v ∈ H then 3 else 0) + (if v ∈ L3 then 2 else 0) + (if v ∈ L4 then 1 else 0)) = 60 := by
      calc _ = ∑ _v : V, 5 := sum_congr rfl fun v _ => by
                dsimp [f]
                by_cases h1 : v ∈ H
                · have h2 : v ∉ L3 := disjoint_left.mp hdHL3 h1
                  have h3 : v ∉ L4 := disjoint_left.mp hdHL4 h1
                  simp [h1, h2, h3]
                · by_cases h2 : v ∈ L3
                  · have h3 : v ∉ L4 := disjoint_left.mp hdL34 h2
                    simp [h1, h2, h3]
                  · by_cases h3 : v ∈ L4 <;> simp [h1, h2, h3]
        _ = 60 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at hsplit
    have sH : ∑ v : V, (if v ∈ H then 3 else 0) = 3 * H.card := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_comm]
    have s3 : ∑ v : V, (if v ∈ L3 then 2 else 0) = 2 * L3.card := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_comm]
    have s4 : ∑ v : V, (if v ∈ L4 then 1 else 0) = L4.card := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_one]
    rw [sH, s3, s4] at hsplit; omega
  omega

/-- Helper: if W has min hard degree ≥ 2 and is nonempty, then W.card ≥ 3. -/
private lemma card_ge_three_of_deg2 {M : S} {A : Assign} {W : B} (hWne : W.Nonempty)
    (hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card) :
    3 ≤ W.card := by
  obtain ⟨u, hu⟩ := hWne
  obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (by have := hdeg2 u hu; omega :
    1 < ((HardEdges M (remaining M A) 7).filter fun e => u ∈ e ∧ e ⊆ W).card)
  obtain ⟨he1H, hu1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hu2, he2W⟩ := mem_filter.mp he2
  obtain ⟨v1, huv1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hu1
  obtain ⟨v2, huv2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hu2
  have hv12 : v1 ≠ v2 := fun h => h12 (he1_eq.trans (h ▸ he2_eq.symm))
  have hv1W : v1 ∈ W := he1W (by rw [he1_eq]; simp)
  have hv2W : v2 ∈ W := he2W (by rw [he2_eq]; simp)
  have h := card_le_card (show ({u, v1, v2} : B) ⊆ W by simp [insert_subset_iff, hu, hv1W, hv2W])
  rw [card_insert_of_notMem (by simp [huv1.symm, huv2.symm]), card_pair hv12] at h; exact h

/-- Helper: assemble a MatchCertificate from Valid c A, rd ≤ 5, and ForestOn. -/
private lemma cert_of_deg5_forest {M : S} {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hdeg5 : ∀ x, rd M A x ≤ 5)
    (hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5)) :
    MatchCertificate M := by
  refine ⟨7, by decide, c, classes A, hc, Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he; exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn; exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf) (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he; exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn; apply disjoint_left.mpr; intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj) (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]; exact hdeg5 x
  · change ForestOn (HardEdges M (Pairs M \ (univ : Finset I).biUnion (classes A)) 7)
      (Tight (Pairs M \ (univ : Finset I).biUnion (classes A)) 5)
    rw [absorbed_eq]; exact hforest

/-- Helper: if v2 ∈ W and ({h, v2}, _) ∈ A, then v2 ∈ high M. -/
private lemma tight_with_mate_high {M : S}
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {W : B} (hW : W ⊆ Tight (remaining M A) 5)
    {v0 h2 v2 : V} (hv2W : v2 ∈ W) (hv0_u3 : (used c A v0).card = 3)
    (hh2_used : used c A h2 = univ \ used c A v0)
    (hv0_sub : used c A v0 ⊆ used c A v2) {i : I} (hp : (({h2, v2} : B), i) ∈ A) :
    v2 ∈ high M := by
  have hi_h2 : i ∈ used c A h2 := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
  have hi_nv0 : i ∉ used c A v0 := by rw [hh2_used] at hi_h2; exact (mem_sdiff.mp hi_h2).2
  have hi_v2 : i ∈ used c A v2 := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
  have hu4 : 4 ≤ (used c A v2).card := by
    have := card_le_card (insert_subset_iff.mpr ⟨hi_v2, hv0_sub⟩)
    rw [card_insert_of_notMem hi_nv0, hv0_u3] at this; exact this
  have hrv2 : rd M A v2 = 5 := (mem_filter.mp (hW hv2W)).2
  have huc := used_card hc hA v2
  have hrac := rd_add_ac hA v2
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

set_option maxHeartbeats 1200000 in
/-- Case 1: |Triples M| = 14 (forces |high M| ≤ 3). -/
private theorem certificate_of_14 {L M : S} (hC : Core L M) (h7 : ∀ v, pd M v ≤ 7)
    (h14 : (Triples M).card = 14) : MatchCertificate M := by
  obtain ⟨v9, hv9⟩ := td_v9_eq1 hC
  obtain ⟨hv9_nh, hhi_prop, hhi_lin, hbound, _⟩ := high_bound_and_exact hC h7 v9 hv9
  have hhi_le3 : (high M).card ≤ 3 := by
    have hle4 : (high M).card ≤ 4 := by omega
    by_contra! hgt3
    have h4 : (high M).card = 4 := by omega
    have hO : (insert v9 (high M)).card = 5 := by rw [card_insert_of_notMem hv9_nh, h4]
    have hR : ((univ : B) \ insert v9 (high M)).card = 7 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hO]
    rw [hR, h14, h4] at hbound
    have h72 : (7 : ℕ).choose 2 = 21 := by decide
    omega
  obtain ⟨c, hc, hpaired⟩ := E19SevenPalette14.seven_coloring_14 (Triples M) (by omega)
    (h3_triples hC) (hlin_triples hC) ⟨v9, hv9⟩ (no_five_triples hC)
  obtain ⟨A, hA, hm, hcard⟩ := best c
  have hdeg5 : ∀ x, rd M A x ≤ 5 := degree_five_of_three_high hC h7 hhi_le3 hc hpaired hA hm hcard
  have hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
    intro W hW hWne
    by_contra hno; push Not at hno
    have hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card :=
      fun x hx => by have := hno x hx; omega
    by_cases hWhigh : W ⊆ high M
    · have hWge3 : 3 ≤ W.card := card_ge_three_of_deg2 hWne hdeg2
      have hW3 : W.card = 3 := by have := card_le_card hWhigh; omega
      exact no_triangle_high hC h7 hc hA hm hcard hW hWhigh hdeg2 hW3
    · obtain ⟨v0, hv0W, hv0_nh⟩ : ∃ v ∈ W, v ∉ high M := by by_contra! hall; exact hWhigh hall
      obtain ⟨h1, h2, Z12, Z34, hh1W, hh2W, hh1h, hh2h, hh12, hv0h1, hv0h2, hrem1, hrem2, hnot12,
        huv0, hh1_used, hh2_used, htdv0, hZ12_c, hZ34_c, hZ12, hZ34, hZinter⟩ :=
        nonhigh_mates hC h7 hc hA hm hcard hW hdeg2 hv0W hv0_nh
      obtain ⟨v2, hv2W, hv2_nv0, hv2_nh1, hrem_v2⟩ := second_hard_nb hh1W hdeg2 (v0 := v0)
      have hv2_nh2 : v2 ≠ h2 := fun h => hnot12 (h ▸ hrem_v2)
      have hv2_nZ12 : v2 ∉ Z12 := fun h => by
        obtain ⟨⟨i, hi⟩, _⟩ := hZ12 v2 h
        exact (mem_sdiff.mp hrem_v2).2 (mem_image.mpr ⟨_, hi, rfl⟩)
      have htdv2 : td M v2 ≤ 3 := by
        have hrv2 : rd M A v2 = 5 := (mem_filter.mp (hW hv2W)).2
        have := rd_add_ac hA v2; have := d_bound hC v2; omega
      have hsum42 : ∑ v : V, td M v = 42 := by rw [sum_td_all hC, h14]
      by_cases hv2Z : v2 ∈ Z34
      · -- v2 ∈ Z34 -> v2 ∈ high M, high M = {h1, h2, v2}, Z12 ∩ Z34 = ∅!
        obtain ⟨⟨i, hi⟩, _, _, _, hv0_sub, _⟩ := hZ34 v2 hv2Z
        have hv2h : v2 ∈ high M := tight_with_mate_high hc hA hW hv2W huv0 hh2_used hv0_sub hi
        have hhi_eq : high M = {h1, h2, v2} := (eq_of_subset_of_card_le
          (by simp [insert_subset_iff, hh1h, hh2h, hv2h])
          (by rw [card_insert_of_notMem (by simp [hh12, hv2_nh1.symm]), card_pair hv2_nh2.symm]; omega)).symm
        have hZdj : Disjoint Z12 Z34 := disjoint_left.mpr fun z hz1 hz2 => by
          have hzh := (hZinter z (mem_inter.mpr ⟨hz1, hz2⟩)).1
          rw [hhi_eq] at hzh; simp only [mem_insert, mem_singleton] at hzh
          rcases hzh with rfl | rfl | rfl
          · exact (hZ12 _ hz1).2.2.2.2.2.2.2.1 rfl
          · exact (hZ12 _ hz1).2.2.2.2.2.2.2.2 rfl
          · exact hv2_nZ12 hz1
        let H := ({h1, h2, v2} : B)
        let L3 := insert v0 (Z12 ∪ Z34.erase v2)
        have hH3 : H.card = 3 := by rw [card_insert_of_notMem (by simp [hh12, hv2_nh1.symm]), card_pair hv2_nh2.symm]
        have hL3_4 : L3.card = 4 := by
          have hv0_n : v0 ∉ Z12 ∪ Z34.erase v2 := fun h => (mem_union.mp h).elim
            (fun h1' => (hZ12 v0 h1').2.2.2.2.2.2.1 rfl) (fun h2' => (hZ34 v0 (mem_erase.mp h2').2).2.2.2.2.2.2.1 rfl)
          rw [card_insert_of_notMem hv0_n, card_union_of_disjoint (hZdj.mono_right (erase_subset _ _)),
              hZ12_c, card_erase_of_mem hv2Z, hZ34_c]
        have hdHL3 : Disjoint H L3 := disjoint_left.mpr fun z hzH hzL => by
          simp only [H, mem_insert, mem_singleton] at hzH
          rcases mem_insert.mp hzL with rfl | hzU
          · rcases hzH with rfl | rfl | rfl; exact hv0h1 rfl; exact hv0h2 rfl; exact hv2_nv0.symm rfl
          · rcases mem_union.mp hzU with hz1 | hz2
            · rcases hzH with rfl | rfl | rfl
              · exact (hZ12 _ hz1).2.2.2.2.2.2.2.1 rfl
              · exact (hZ12 _ hz1).2.2.2.2.2.2.2.2 rfl
              · exact hv2_nZ12 hz1
            · rcases hzH with rfl | rfl | rfl
              · exact (hZ34 _ (mem_erase.mp hz2).2).2.2.2.2.2.2.2.1 rfl
              · exact (hZ34 _ (mem_erase.mp hz2).2).2.2.2.2.2.2.2.2 rfl
              · exact (mem_erase.mp hz2).1 rfl
        have hbd := sum_td_bound_v9 hC v9 hv9 H L3 ∅ hdHL3 (disjoint_empty_right _) (disjoint_empty_right _)
          (fun x hx => (hhi_prop x (hhi_eq.symm ▸ hx)).1)
          (fun x hx => by
            rcases mem_insert.mp hx with rfl | hxU
            · exact htdv0
            · exact (mem_union.mp hxU).elim (fun h => (hZ12 x h).2.2.2.1) (fun h => (hZ34 x (mem_erase.mp h).2).2.2.2.1))
          (fun _ h => (notMem_empty _ h).elim) (fun h => hv9_nh (hhi_eq.symm ▸ h))
        rw [hH3, hL3_4, card_empty] at hbd; omega
      · -- v2 ∉ Z34 (so v2 ∉ {v0, h1, h2} ∪ Z12 ∪ Z34)!
        by_cases hZdj : Disjoint Z12 Z34
        · let H := ({h1, h2} : B)
          let L3 := insert v0 (insert v2 (Z12 ∪ Z34))
          have hH2 : H.card = 2 := card_pair hh12
          have hL3_6 : L3.card = 6 := by
            have hv2_n : v2 ∉ Z12 ∪ Z34 := fun h => (mem_union.mp h).elim hv2_nZ12 hv2Z
            have hv0_n : v0 ∉ insert v2 (Z12 ∪ Z34) := fun h => by
              rcases mem_insert.mp h with rfl | hu
              · exact hv2_nv0 rfl
              · exact (mem_union.mp hu).elim (fun h1' => (hZ12 v0 h1').2.2.2.2.2.2.1 rfl) (fun h2' => (hZ34 v0 h2').2.2.2.2.2.2.1 rfl)
            rw [card_insert_of_notMem hv0_n, card_insert_of_notMem hv2_n, card_union_of_disjoint hZdj, hZ12_c, hZ34_c]
          have hdHL3 : Disjoint H L3 := disjoint_left.mpr fun z hzH hzL => by
            simp only [H, mem_insert, mem_singleton] at hzH
            rcases mem_insert.mp hzL with rfl | hzL'
            · rcases hzH with rfl | rfl; exact hv0h1 rfl; exact hv0h2 rfl
            · rcases mem_insert.mp hzL' with rfl | hzU
              · rcases hzH with rfl | rfl; exact hv2_nh1 rfl; exact hv2_nh2 rfl
              · rcases mem_union.mp hzU with hz1 | hz2
                · rcases hzH with rfl | rfl; exact (hZ12 _ hz1).2.2.2.2.2.2.2.1 rfl; exact (hZ12 _ hz1).2.2.2.2.2.2.2.2 rfl
                · rcases hzH with rfl | rfl; exact (hZ34 _ hz2).2.2.2.2.2.2.2.1 rfl; exact (hZ34 _ hz2).2.2.2.2.2.2.2.2 rfl
          have hbd := sum_td_bound_v9 hC v9 hv9 H L3 ∅ hdHL3 (disjoint_empty_right _) (disjoint_empty_right _)
            (fun x hx => by
              simp only [H, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact (hhi_prop _ hh1h).1; exact (hhi_prop _ hh2h).1)
            (fun x hx => by
              rcases mem_insert.mp hx with rfl | hx'
              · exact htdv0
              · rcases mem_insert.mp hx' with rfl | hxU
                · exact htdv2
                · exact (mem_union.mp hxU).elim (fun h => (hZ12 x h).2.2.2.1) (fun h => (hZ34 x h).2.2.2.1))
            (fun _ h => (notMem_empty _ h).elim) (fun h => by
              simp only [H, mem_insert, mem_singleton] at h
              rcases h with rfl | rfl; exact hv9_nh hh1h; exact hv9_nh hh2h)
          rw [hH2, hL3_6, card_empty] at hbd; omega
        · obtain ⟨h3, hh3⟩ := not_disjoint_iff_nonempty_inter.mp hZdj
          have hh3h : h3 ∈ high M := (hZinter h3 hh3).1
          have hh3_1 : h3 ∈ Z12 := (mem_inter.mp hh3).1
          have hh3_2 : h3 ∈ Z34 := (mem_inter.mp hh3).2
          have hh3_nh1 : h3 ≠ h1 := (hZ12 h3 hh3_1).2.2.2.2.2.2.2.1
          have hh3_nh2 : h3 ≠ h2 := (hZ12 h3 hh3_1).2.2.2.2.2.2.2.2
          have hhi_eq : high M = {h1, h2, h3} := (eq_of_subset_of_card_le
            (by simp [insert_subset_iff, hh1h, hh2h, hh3h])
            (by rw [card_insert_of_notMem (by simp [hh12, hh3_nh1.symm]), card_pair hh3_nh2.symm]; omega)).symm
          have hinter_eq : Z12 ∩ Z34 = {h3} := (eq_of_subset_of_card_le
            (singleton_subset_iff.mpr hh3) (by
              have hsub : Z12 ∩ Z34 ⊆ {h3} := fun z hz => by
                have hzh := (hZinter z hz).1
                rw [hhi_eq] at hzh; simp only [mem_insert, mem_singleton] at hzh
                rcases hzh with rfl | rfl | rfl
                · exact ((hZ12 _ (mem_inter.mp hz).1).2.2.2.2.2.2.2.1 rfl).elim
                · exact ((hZ12 _ (mem_inter.mp hz).1).2.2.2.2.2.2.2.2 rfl).elim
                · exact mem_singleton_self _
              exact (card_le_card hsub).trans (by rw [card_singleton]))).symm
          have hv2_nh3 : v2 ≠ h3 := fun h => hv2_nZ12 (h ▸ hh3_1)
          let H := ({h1, h2, h3} : B)
          let L3 := insert v0 (insert v2 ((Z12.erase h3) ∪ (Z34.erase h3)))
          have hH3 : H.card = 3 := by rw [card_insert_of_notMem (by simp [hh12, hh3_nh1.symm]), card_pair hh3_nh2.symm]
          have hZ_er_dj : Disjoint (Z12.erase h3) (Z34.erase h3) := disjoint_left.mpr fun z h1' h2' => by
            have hm' : z ∈ Z12 ∩ Z34 := mem_inter.mpr ⟨(mem_erase.mp h1').2, (mem_erase.mp h2').2⟩
            rw [hinter_eq] at hm'; exact (mem_erase.mp h1').1 (mem_singleton.mp hm')
          have hL3_4 : L3.card = 4 := by
            have hv2_n : v2 ∉ Z12.erase h3 ∪ Z34.erase h3 := fun h => (mem_union.mp h).elim
              (fun h1' => hv2_nZ12 (mem_erase.mp h1').2) (fun h2' => hv2Z (mem_erase.mp h2').2)
            have hv0_n : v0 ∉ insert v2 (Z12.erase h3 ∪ Z34.erase h3) := fun h => by
              rcases mem_insert.mp h with rfl | hu
              · exact hv2_nv0 rfl
              · exact (mem_union.mp hu).elim (fun h1' => (hZ12 v0 (mem_erase.mp h1').2).2.2.2.2.2.2.1 rfl)
                  (fun h2' => (hZ34 v0 (mem_erase.mp h2').2).2.2.2.2.2.2.1 rfl)
            rw [card_insert_of_notMem hv0_n, card_insert_of_notMem hv2_n, card_union_of_disjoint hZ_er_dj,
                card_erase_of_mem hh3_1, card_erase_of_mem hh3_2, hZ12_c, hZ34_c]
          have hdHL3 : Disjoint H L3 := disjoint_left.mpr fun z hzH hzL => by
            simp only [H, mem_insert, mem_singleton] at hzH
            rcases mem_insert.mp hzL with rfl | hzL'
            · rcases hzH with rfl | rfl | rfl; exact hv0h1 rfl; exact hv0h2 rfl; exact (hZ12 _ hh3_1).2.2.2.2.2.2.1 rfl
            · rcases mem_insert.mp hzL' with rfl | hzU
              · rcases hzH with rfl | rfl | rfl; exact hv2_nh1 rfl; exact hv2_nh2 rfl; exact hv2_nh3 rfl
              · rcases mem_union.mp hzU with hz1 | hz2
                · rcases hzH with rfl | rfl | rfl
                  · exact (hZ12 _ (mem_erase.mp hz1).2).2.2.2.2.2.2.2.1 rfl
                  · exact (hZ12 _ (mem_erase.mp hz1).2).2.2.2.2.2.2.2.2 rfl
                  · exact (mem_erase.mp hz1).1 rfl
                · rcases hzH with rfl | rfl | rfl
                  · exact (hZ34 _ (mem_erase.mp hz2).2).2.2.2.2.2.2.2.1 rfl
                  · exact (hZ34 _ (mem_erase.mp hz2).2).2.2.2.2.2.2.2.2 rfl
                  · exact (mem_erase.mp hz2).1 rfl
          have hbd := sum_td_bound_v9 hC v9 hv9 H L3 ∅ hdHL3 (disjoint_empty_right _) (disjoint_empty_right _)
            (fun x hx => (hhi_prop x (hhi_eq.symm ▸ hx)).1)
            (fun x hx => by
              rcases mem_insert.mp hx with rfl | hx'
              · exact htdv0
              · rcases mem_insert.mp hx' with rfl | hxU
                · exact htdv2
                · exact (mem_union.mp hxU).elim (fun h => (hZ12 x (mem_erase.mp h).2).2.2.2.1) (fun h => (hZ34 x (mem_erase.mp h).2).2.2.2.1))
            (fun _ h => (notMem_empty _ h).elim) (fun h => hv9_nh (hhi_eq.symm ▸ h))
          rw [hH3, hL3_4, card_empty] at hbd; omega
  exact cert_of_deg5_forest hc hA hdeg5 hforest

set_option maxHeartbeats 1600000 in
/-- Case 2: |Triples M| = 13 and |high M| ≤ 3. -/
private theorem certificate_of_13_hi3 {L M : S} (hC : Core L M) (h7 : ∀ v, pd M v ≤ 7)
    (h13 : (Triples M).card = 13) (hhi_le3 : (high M).card ≤ 3) : MatchCertificate M := by
  obtain ⟨v9, hv9⟩ := td_v9_eq1 hC
  obtain ⟨hv9_nh, hhi_prop, _, _, _⟩ := high_bound_and_exact hC h7 v9 hv9
  obtain ⟨c, hc, hpaired⟩ := E19SevenPalette14.seven_coloring_14 (Triples M) (by omega)
    (h3_triples hC) (hlin_triples hC) ⟨v9, hv9⟩ (no_five_triples hC)
  obtain ⟨A, hA, hm, hcard⟩ := best c
  have hdeg5 : ∀ x, rd M A x ≤ 5 := degree_five_of_three_high hC h7 hhi_le3 hc hpaired hA hm hcard
  have hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
    intro W hW hWne
    by_contra hno; push Not at hno
    have hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card :=
      fun x hx => by have := hno x hx; omega
    by_cases hWhigh : W ⊆ high M
    · have hWge3 : 3 ≤ W.card := card_ge_three_of_deg2 hWne hdeg2
      have hW3 : W.card = 3 := by have := card_le_card hWhigh; omega
      exact no_triangle_high hC h7 hc hA hm hcard hW hWhigh hdeg2 hW3
    · obtain ⟨v0, hv0W, hv0_nh⟩ : ∃ v ∈ W, v ∉ high M := by by_contra! hall; exact hWhigh hall
      obtain ⟨h1, h2, Z12, Z34, hh1W, hh2W, hh1h, hh2h, hh12, hv0h1, hv0h2, hrem1, hrem2, hnot12,
        huv0, hh1_used, hh2_used, htdv0, hZ12_c, hZ34_c, hZ12, hZ34, hZinter⟩ :=
        nonhigh_mates hC h7 hc hA hm hcard hW hdeg2 hv0W hv0_nh
      let Y3 := (nb (remaining M A) v0).erase h1 |>.erase h2
      have hh1_nb0 : h1 ∈ nb (remaining M A) v0 := mem_nb.mpr hrem1
      have hh2_nb0 : h2 ∈ nb (remaining M A) v0 := mem_nb.mpr hrem2
      have hY3_card : Y3.card = 3 := by
        dsimp [Y3]
        rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, hh2_nb0⟩), card_erase_of_mem hh1_nb0,
            nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) v0]
        change E19SevenPairedAbsorption.PairDegree (remaining M A) v0 - 1 - 1 = 3
        have h5 : E19SevenPairedAbsorption.PairDegree (remaining M A) v0 = 5 := (mem_filter.mp (hW hv0W)).2
        rw [h5]
      have hY3_disj_base : Disjoint Y3 ({v0, h1, h2} ∪ Z12 ∪ Z34) := disjoint_left.mpr fun y hy1 hy2 => by
        have hy_nb : y ∈ nb (remaining M A) v0 := (mem_erase.mp (mem_erase.mp hy1).2).2
        have hy_nh1 : y ≠ h1 := (mem_erase.mp (mem_erase.mp hy1).2).1
        have hy_nh2 : y ≠ h2 := (mem_erase.mp hy1).1
        have hy_nv0 : y ≠ v0 := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hy_nb)).1 h.symm
        rcases mem_union.mp hy2 with hy2' | hyZ2
        · rcases mem_union.mp hy2' with hy3 | hyZ1
          · simp only [mem_insert, mem_singleton] at hy3
            rcases hy3 with rfl | rfl | rfl; exact hy_nv0 rfl; exact hy_nh1 rfl; exact hy_nh2 rfl
          · exact (hZ12 y hyZ1).2.2.2.2.2.1 hy_nb
        · exact (hZ34 y hyZ2).2.2.2.2.2.1 hy_nb
      -- Key lemma: any y ∈ Y3 adjacent in remaining M A to h1 or h2 satisfies y ∈ high M ∧ rd M A y = 2!
      have hY3_adj_high (y : V) (hy : y ∈ Y3)
          (hadj : ({h1, y} : B) ∈ remaining M A ∨ ({h2, y} : B) ∈ remaining M A) :
          y ∈ high M ∧ rd M A y = 2 := by
        have hy_nb0 : ({v0, y} : B) ∈ remaining M A := mem_nb.mp (mem_erase.mp (mem_erase.mp hy).2).2
        obtain ⟨heP0, heN0⟩ := mem_sdiff.mp hy_nb0
        have hu0 := no_add hA hm hcard heP0 heN0
        have hu_full : used c A y = univ := by
          ext i; simp only [mem_univ, iff_true]
          by_cases hiv : i ∈ used c A v0
          · rcases hadj with h1' | h2'
            · obtain ⟨heP, heN⟩ := mem_sdiff.mp h1'
              have hu1 := no_add hA hm hcard heP heN
              have hnot1 : i ∉ used c A h1 := by rw [hh1_used]; simp [hiv]
              exact (mem_union.mp (hu1.symm ▸ mem_univ i)).resolve_left hnot1
            · obtain ⟨heP, heN⟩ := mem_sdiff.mp h2'
              have hu2 := no_add hA hm hcard heP heN
              have hnot2 : i ∉ used c A h2 := by rw [hh2_used]; simp [hiv]
              exact (mem_union.mp (hu2.symm ▸ mem_univ i)).resolve_left hnot2
          · exact (mem_union.mp (hu0.symm ▸ mem_univ i)).resolve_left hiv
        have h7y : (used c A y).card = 7 := by rw [hu_full, card_univ, Fintype.card_fin]
        have hlb := load_bound_nine hC h7 hc hA y
        have hrd2 : 2 ≤ rd M A y := by
          rcases hadj with h1' | h2'
          · have hsub : ({v0, h1} : B) ⊆ nb (remaining M A) y :=
              insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact hy_nb0),
                singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact h1'))⟩
            have h := card_le_card hsub
            rw [card_pair hv0h1, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) y] at h; exact h
          · have hsub : ({v0, h2} : B) ⊆ nb (remaining M A) y :=
              insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact hy_nb0),
                singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact h2'))⟩
            have h := card_le_card hsub
            rw [card_pair hv0h2, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) y] at h; exact h
        have huc := used_card hc hA y; have hrac := rd_add_ac hA y
        exact ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, by omega⟩
      -- Helper: if u ∈ W \ high M and {h1, u} ∈ remaining M A, then used c A u = used c A v0,
      -- so nb (remaining M A) u is disjoint from {v0} ∪ Z12 ∪ Z34!
      have hsame_used (u : V) (huW : u ∈ W) (hu_nh : u ∉ high M) (hrem_u : ({h1, u} : B) ∈ remaining M A) :
          used c A u = used c A v0 ∧ ∀ z ∈ insert v0 (Z12 ∪ Z34), ({u, z} : B) ∉ remaining M A := by
        have hru5 : rd M A u = 5 := (mem_filter.mp (hW huW)).2
        have hu_u3 : (used c A u).card = 3 := by
          have := h7 u; have := d_bound hC u; have := rd_add_ac hA u; have huc := used_card hc hA u
          have hnot9 : ¬ 9 ≤ pd M u + td M u := fun h => hu_nh (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hge3 : 3 ≤ (used c A u).card := by
            obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem_u
            have hu := no_add hA hm hcard heP heN
            have hc' := card_union_add_card_inter (used c A h1) (used c A u)
            have h4 : (used c A h1).card = 4 := by rw [hh1_used, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, huv0]
            rw [hu, card_univ, Fintype.card_fin, h4] at hc'; omega
          omega
        have hu_eq : used c A u = used c A v0 := by
          obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem_u
          have hu := no_add hA hm hcard heP heN
          have hsub : used c A v0 ⊆ used c A u := fun i hi => by
            have hnot1 : i ∉ used c A h1 := by rw [hh1_used]; simp [hi]
            exact (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left hnot1
          exact (eq_of_subset_of_card_le hsub (by omega)).symm
        refine ⟨hu_eq, fun z hz hrem => ?_⟩
        obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
        have hun := no_add hA hm hcard heP heN
        rw [hu_eq] at hun
        rcases mem_insert.mp hz with rfl | hzU
        · rw [union_idempotent] at hun
          have hc' := congrArg card hun; rw [huv0, card_univ, Fintype.card_fin] at hc'; omega
        · have hv_sub : used c A v0 ⊆ used c A z := (mem_union.mp hzU).elim (fun h => (hZ12 z h).2.2.2.2.1) (fun h => (hZ34 z h).2.2.2.2.1)
          have hrz4 : 4 ≤ rd M A z := (mem_union.mp hzU).elim (fun h => (hZ12 z h).2.1) (fun h => (hZ34 z h).2.1)
          rw [union_eq_right.mpr hv_sub] at hun
          have h7z : (used c A z).card = 7 := by rw [hun, card_univ, Fintype.card_fin]
          have := load_bound_nine hC h7 hc hA z; omega
      have hsum39 : ∑ v : V, td M v = 39 := by rw [sum_td_all hC, h13]
      obtain ⟨v2, hv2W, hv2_nv0, hv2_nh1, hrem_v2⟩ := second_hard_nb hh1W hdeg2 (v0 := v0)
      have hv2_nh2 : v2 ≠ h2 := fun h => hnot12 (h ▸ hrem_v2)
      have hv2_nZ12 : v2 ∉ Z12 := fun h => by
        obtain ⟨⟨i, hi⟩, _⟩ := hZ12 v2 h
        exact (mem_sdiff.mp hrem_v2).2 (mem_image.mpr ⟨_, hi, rfl⟩)
      have hv2_nY3 : v2 ∉ Y3 := fun h => by
        have h2 := (hY3_adj_high v2 h (Or.inl hrem_v2)).2
        have h5 : rd M A v2 = 5 := (mem_filter.mp (hW hv2W)).2; omega
      have htdv2 : td M v2 ≤ 3 := by
        have hrv2 : rd M A v2 = 5 := (mem_filter.mp (hW hv2W)).2
        have := rd_add_ac hA v2; have := d_bound hC v2; omega
      let R := (univ : B) \ ({v0, h1, h2} ∪ Z12 ∪ Z34 ∪ Y3)
      by_cases hZdj : Disjoint Z12 Z34
      · -- Subcase 2b: Z12 ∩ Z34 = ∅, R.card = 2!
        have hbase_card : ({v0, h1, h2} ∪ Z12 ∪ Z34 ∪ Y3 : B).card = 10 := by
          have hd3Z1 : Disjoint ({v0, h1, h2} : B) Z12 := disjoint_left.mpr fun z h1' h2' => by
            simp only [mem_insert, mem_singleton] at h1'
            rcases h1' with rfl | rfl | rfl
            · exact (hZ12 _ h2').2.2.2.2.2.2.1 rfl
            · exact (hZ12 _ h2').2.2.2.2.2.2.2.1 rfl
            · exact (hZ12 _ h2').2.2.2.2.2.2.2.2 rfl
          have hd3Z2 : Disjoint ({v0, h1, h2} ∪ Z12 : B) Z34 := disjoint_union_left.mpr
            ⟨disjoint_left.mpr fun z h1' h2' => by
              simp only [mem_insert, mem_singleton] at h1'
              rcases h1' with rfl | rfl | rfl
              · exact (hZ34 _ h2').2.2.2.2.2.2.1 rfl
              · exact (hZ34 _ h2').2.2.2.2.2.2.2.1 rfl
              · exact (hZ34 _ h2').2.2.2.2.2.2.2.2 rfl, hZdj⟩
          rw [card_union_of_disjoint hY3_disj_base.symm, card_union_of_disjoint hd3Z2,
              card_union_of_disjoint hd3Z1, card_insert_of_notMem (by simp [hv0h1, hv0h2]),
              card_pair hh12, hZ12_c, hZ34_c, hY3_card]
        have hR2 : R.card = 2 := by
          dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hbase_card]
        by_cases hYhi : (Y3 ∩ high M).Nonempty
        · -- Subcase 2b(i): ∃ y* ∈ Y3 ∩ high M -> high M = {h1, h2, y*}!
          obtain ⟨ys, hys⟩ := hYhi
          have hysY := (mem_inter.mp hys).1; have hysh := (mem_inter.mp hys).2
          have hys_nh1 : ys ≠ h1 := (mem_erase.mp (mem_erase.mp hysY).2).1
          have hys_nh2 : ys ≠ h2 := (mem_erase.mp hysY).1
          have hhi_eq : high M = {h1, h2, ys} := (eq_of_subset_of_card_le
            (by simp [insert_subset_iff, hh1h, hh2h, hysh])
            (by rw [card_insert_of_notMem (by simp [hh12, hys_nh1.symm]), card_pair hys_nh2.symm]; omega)).symm
          have hv2_nZ34 : v2 ∉ Z34 := fun h => by
            obtain ⟨⟨i, hi⟩, _, _, _, hv0_sub, _⟩ := hZ34 v2 h
            have hv2h := tight_with_mate_high hc hA hW hv2W huv0 hh2_used hv0_sub hi
            rw [hhi_eq] at hv2h; simp only [mem_insert, mem_singleton] at hv2h
            rcases hv2h with rfl | rfl | rfl
            · exact hv2_nh1 rfl
            · exact hv2_nh2 rfl
            · exact hv2_nY3 hysY
          let H := ({h1, h2, ys} : B)
          let L3 := insert v0 (insert v2 (Z12 ∪ Z34))
          have hH3 : H.card = 3 := by rw [card_insert_of_notMem (by simp [hh12, hys_nh1.symm]), card_pair hys_nh2.symm]
          have hL3_6 : L3.card = 6 := by
            have hv2_n : v2 ∉ Z12 ∪ Z34 := fun h => (mem_union.mp h).elim hv2_nZ12 hv2_nZ34
            have hv0_n : v0 ∉ insert v2 (Z12 ∪ Z34) := fun h => by
              rcases mem_insert.mp h with rfl | hu
              · exact hv2_nv0 rfl
              · exact (mem_union.mp hu).elim (fun h1' => (hZ12 v0 h1').2.2.2.2.2.2.1 rfl) (fun h2' => (hZ34 v0 h2').2.2.2.2.2.2.1 rfl)
            rw [card_insert_of_notMem hv0_n, card_insert_of_notMem hv2_n, card_union_of_disjoint hZdj, hZ12_c, hZ34_c]
          have hdHL3 : Disjoint H L3 := disjoint_left.mpr fun z hzH hzL => by
            simp only [H, mem_insert, mem_singleton] at hzH
            rcases mem_insert.mp hzL with rfl | hzL'
            · rcases hzH with rfl | rfl | rfl; exact hv0h1 rfl; exact hv0h2 rfl; exact disjoint_left.mp hY3_disj_base hysY (by simp)
            · rcases mem_insert.mp hzL' with rfl | hzU
              · rcases hzH with rfl | rfl | rfl; exact hv2_nh1 rfl; exact hv2_nh2 rfl; exact hv2_nY3 hysY
              · rcases mem_union.mp hzU with hz1 | hz2
                · rcases hzH with rfl | rfl | rfl
                  · exact (hZ12 _ hz1).2.2.2.2.2.2.2.1 rfl
                  · exact (hZ12 _ hz1).2.2.2.2.2.2.2.2 rfl
                  · exact disjoint_left.mp hY3_disj_base hysY (mem_union_left _ (mem_union_right _ hz1))
                · rcases hzH with rfl | rfl | rfl
                  · exact (hZ34 _ hz2).2.2.2.2.2.2.2.1 rfl
                  · exact (hZ34 _ hz2).2.2.2.2.2.2.2.2 rfl
                  · exact disjoint_left.mp hY3_disj_base hysY (mem_union_right _ hz2)
          have hbd := sum_td_bound_v9 hC v9 hv9 H L3 ∅ hdHL3 (disjoint_empty_right _) (disjoint_empty_right _)
            (fun x hx => (hhi_prop x (hhi_eq.symm ▸ hx)).1)
            (fun x hx => by
              rcases mem_insert.mp hx with rfl | hx'
              · exact htdv0
              · rcases mem_insert.mp hx' with rfl | hxU
                · exact htdv2
                · exact (mem_union.mp hxU).elim (fun h => (hZ12 x h).2.2.2.1) (fun h => (hZ34 x h).2.2.2.1))
            (fun _ h => (notMem_empty _ h).elim) (fun h => hv9_nh (hhi_eq.symm ▸ h))
          rw [hH3, hL3_6, card_empty] at hbd; omega
        · -- Subcase 2b(ii): Y3 ∩ high M = ∅!
          have hY3_nh : ∀ y ∈ Y3, y ∉ high M := fun y hy yh => hYhi ⟨y, mem_inter.mpr ⟨hy, yh⟩⟩
          -- nb h1 = {v0} ∪ Z34 ∪ R and nb h2 = {v0} ∪ Z12 ∪ R!
          have hnb1_eq : nb (remaining M A) h1 = insert v0 (Z34 ∪ R) := by
            apply eq_of_subset_of_card_le
            · intro w hw
              have hrem := mem_nb.mp hw
              have hwh1 : w ≠ h1 := fun h => mem_pair_ne (mem_sdiff.mp hrem).1 h.symm
              have hwh2 : w ≠ h2 := fun h => hnot12 (h ▸ hrem)
              have hwZ1 : w ∉ Z12 := fun h => by
                obtain ⟨⟨i, hi⟩, _⟩ := hZ12 w h
                exact (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hi, rfl⟩)
              have hwY3 : w ∉ Y3 := fun h => hY3_nh w h (hY3_adj_high w h (Or.inl hrem)).1
              by_cases hwv0 : w = v0
              · exact mem_insert.mpr (Or.inl hwv0)
              · by_cases hwZ2 : w ∈ Z34
                · exact mem_insert_of_mem (mem_union_left _ hwZ2)
                · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun hu => by
                    simp only [mem_union, mem_insert, mem_singleton] at hu
                    rcases hu with (((rfl | rfl | rfl) | h1') | h2') | h3' <;>
                      first | exact hwv0 rfl | exact hwh1 rfl | exact hwh2 rfl | exact hwZ1 h1' | exact hwZ2 h2' | exact hwY3 h3'⟩))
            · rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) h1]
              have hrh1 : E19SevenPairedAbsorption.PairDegree (remaining M A) h1 = 5 := (mem_filter.mp (hW hh1W)).2
              rw [hrh1]
              exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (by rw [hZ34_c, hR2])) 1)
          have hnb2_eq : nb (remaining M A) h2 = insert v0 (Z12 ∪ R) := by
            apply eq_of_subset_of_card_le
            · intro w hw
              have hrem := mem_nb.mp hw
              have hwh2 : w ≠ h2 := fun h => mem_pair_ne (mem_sdiff.mp hrem).1 h.symm
              have hwh1 : w ≠ h1 := fun h => hnot12 (by rw [pair_comm, ← h]; exact hrem)
              have hwZ2 : w ∉ Z34 := fun h => by
                obtain ⟨⟨i, hi⟩, _⟩ := hZ34 w h
                exact (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hi, rfl⟩)
              have hwY3 : w ∉ Y3 := fun h => hY3_nh w h (hY3_adj_high w h (Or.inr hrem)).1
              by_cases hwv0 : w = v0
              · exact mem_insert.mpr (Or.inl hwv0)
              · by_cases hwZ1 : w ∈ Z12
                · exact mem_insert_of_mem (mem_union_left _ hwZ1)
                · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun hu => by
                    simp only [mem_union, mem_insert, mem_singleton] at hu
                    rcases hu with (((rfl | rfl | rfl) | h1') | h2') | h3' <;>
                      first | exact hwv0 rfl | exact hwh1 rfl | exact hwh2 rfl | exact hwZ1 h1' | exact hwZ2 h2' | exact hwY3 h3'⟩))
            · rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) h2]
              have hrh2 : E19SevenPairedAbsorption.PairDegree (remaining M A) h2 = 5 := (mem_filter.mp (hW hh2W)).2
              rw [hrh2]
              exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (by rw [hZ12_c, hR2])) 1)
          have hR_td4 (r : V) (hr : r ∈ R) : td M r ≤ 4 := by
            have h1' : ({h1, r} : B) ∈ remaining M A := mem_nb.mp (hnb1_eq.symm ▸ mem_insert_of_mem (mem_union_right _ hr))
            have h2' : ({h2, r} : B) ∈ remaining M A := mem_nb.mp (hnb2_eq.symm ▸ mem_insert_of_mem (mem_union_right _ hr))
            have hsub : ({h1, h2} : B) ⊆ nb (remaining M A) r :=
              insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact h1'),
                singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact h2'))⟩
            have h2rd : 2 ≤ rd M A r := by
              have h := card_le_card hsub
              rwa [card_pair hh12, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) r] at h
            have := rd_add_ac hA r; have := d_bound hC r; omega
          by_cases hv2Z : v2 ∈ Z34
          · -- v2 ∈ Z34 -> high M = {h1, h2, v2}; h2's 2nd hard neighbor v3 ∈ R!
            obtain ⟨⟨i, hi⟩, _, _, _, hv0_sub, _⟩ := hZ34 v2 hv2Z
            have hv2h := tight_with_mate_high hc hA hW hv2W huv0 hh2_used hv0_sub hi
            have hhi_eq : high M = {h1, h2, v2} := (eq_of_subset_of_card_le
              (by simp [insert_subset_iff, hh1h, hh2h, hv2h])
              (by rw [card_insert_of_notMem (by simp [hh12, hv2_nh1.symm]), card_pair hv2_nh2.symm]; omega)).symm
            obtain ⟨v3, hv3W, hv3_nv0, hv3_nh2, hrem_v3⟩ := second_hard_nb hh2W hdeg2 (v0 := v0)
            have hv3_in_nb2 : v3 ∈ insert v0 (Z12 ∪ R) := hnb2_eq ▸ mem_nb.mpr hrem_v3
            have hv3_nZ12 : v3 ∉ Z12 := fun h => by
              obtain ⟨⟨j, hj⟩, _, _, _, hv0_sub', _⟩ := hZ12 v3 h
              have hv3h := tight_with_mate_high hc hA hW hv3W huv0 hh1_used hv0_sub' hj
              rw [hhi_eq] at hv3h; simp only [mem_insert, mem_singleton] at hv3h
              rcases hv3h with rfl | rfl | rfl
              · exact (hZ12 _ h).2.2.2.2.2.2.2.1 rfl
              · exact (hZ12 _ h).2.2.2.2.2.2.2.2 rfl
              · exact hv2_nZ12 h
            have hv3R : v3 ∈ R := (mem_union.mp ((mem_insert.mp hv3_in_nb2).resolve_left hv3_nv0)).resolve_left hv3_nZ12
            have htdv3 : td M v3 ≤ 3 := by
              have hrv3 : rd M A v3 = 5 := (mem_filter.mp (hW hv3W)).2
              have := rd_add_ac hA v3; have := d_bound hC v3; omega
            let H := ({h1, h2, v2} : B)
            let L3 := insert v0 (insert v3 (Z12 ∪ Z34.erase v2))
            let L4 := R.erase v3
            have hH3 : H.card = 3 := by rw [card_insert_of_notMem (by simp [hh12, hv2_nh1.symm]), card_pair hv2_nh2.symm]
            have hL4_1 : L4.card = 1 := by dsimp [L4]; rw [card_erase_of_mem hv3R, hR2]
            have hv3_not_base : v3 ∉ ({v0, h1, h2} ∪ Z12 ∪ Z34 ∪ Y3 : B) := (mem_sdiff.mp hv3R).2
            have hL3_5 : L3.card = 5 := by
              have hv3_n : v3 ∉ Z12 ∪ Z34.erase v2 := fun h => hv3_not_base ((mem_union.mp h).elim
                (fun h1' => mem_union_left _ (mem_union_left _ (mem_union_right _ h1')))
                (fun h2' => mem_union_left _ (mem_union_right _ (mem_erase.mp h2').2)))
              have hv0_n : v0 ∉ insert v3 (Z12 ∪ Z34.erase v2) := fun h => by
                rcases mem_insert.mp h with rfl | hu
                · exact hv3_nv0 rfl
                · exact (mem_union.mp hu).elim (fun h1' => (hZ12 v0 h1').2.2.2.2.2.2.1 rfl)
                    (fun h2' => (hZ34 v0 (mem_erase.mp h2').2).2.2.2.2.2.2.1 rfl)
              rw [card_insert_of_notMem hv0_n, card_insert_of_notMem hv3_n,
                  card_union_of_disjoint (hZdj.mono_right (erase_subset _ _)),
                  hZ12_c, card_erase_of_mem hv2Z, hZ34_c]
            have hdHL3 : Disjoint H L3 := disjoint_left.mpr fun z hzH hzL => by
              simp only [H, mem_insert, mem_singleton] at hzH
              rcases mem_insert.mp hzL with rfl | hzL'
              · rcases hzH with rfl | rfl | rfl; exact hv0h1 rfl; exact hv0h2 rfl; exact hv2_nv0.symm rfl
              · rcases mem_insert.mp hzL' with rfl | hzU
                · rcases hzH with rfl | rfl | rfl
                  · exact hv3_not_base (by simp)
                  · exact hv3_not_base (by simp)
                  · exact hv3_not_base (mem_union_left _ (mem_union_right _ hv2Z))
                · rcases mem_union.mp hzU with hz1 | hz2
                  · rcases hzH with rfl | rfl | rfl
                    · exact (hZ12 _ hz1).2.2.2.2.2.2.2.1 rfl
                    · exact (hZ12 _ hz1).2.2.2.2.2.2.2.2 rfl
                    · exact hv2_nZ12 hz1
                  · rcases hzH with rfl | rfl | rfl
                    · exact (hZ34 _ (mem_erase.mp hz2).2).2.2.2.2.2.2.2.1 rfl
                    · exact (hZ34 _ (mem_erase.mp hz2).2).2.2.2.2.2.2.2.2 rfl
                    · exact (mem_erase.mp hz2).1 rfl
            have hdHL4 : Disjoint H L4 := disjoint_left.mpr fun z hzH hzL4 => by
              have hzn := (mem_sdiff.mp (mem_erase.mp hzL4).2).2
              simp only [H, mem_insert, mem_singleton] at hzH
              rcases hzH with rfl | rfl | rfl
              · exact hzn (by simp)
              · exact hzn (by simp)
              · exact hzn (mem_union_left _ (mem_union_right _ hv2Z))
            have hdL34 : Disjoint L3 L4 := disjoint_left.mpr fun z hzL3 hzL4 => by
              have hzn := (mem_sdiff.mp (mem_erase.mp hzL4).2).2
              rcases mem_insert.mp hzL3 with rfl | hzL'
              · exact hzn (by simp)
              · rcases mem_insert.mp hzL' with rfl | hzU
                · exact (mem_erase.mp hzL4).1 rfl
                · exact (mem_union.mp hzU).elim
                    (fun h1' => hzn (mem_union_left _ (mem_union_left _ (mem_union_right _ h1'))))
                    (fun h2' => hzn (mem_union_left _ (mem_union_right _ (mem_erase.mp h2').2)))
            have hbd := sum_td_bound_v9 hC v9 hv9 H L3 L4 hdHL3 hdHL4 hdL34
              (fun x hx => (hhi_prop x (hhi_eq.symm ▸ hx)).1)
              (fun x hx => by
                rcases mem_insert.mp hx with rfl | hx'
                · exact htdv0
                · rcases mem_insert.mp hx' with rfl | hxU
                  · exact htdv3
                  · exact (mem_union.mp hxU).elim (fun h => (hZ12 x h).2.2.2.1) (fun h => (hZ34 x (mem_erase.mp h).2).2.2.2.1))
              (fun x hx => hR_td4 x (mem_erase.mp hx).2) (fun h => hv9_nh (hhi_eq.symm ▸ h))
            rw [hH3, hL3_5, hL4_1] at hbd; omega
          · -- v2 ∈ R!
            have hv2R : v2 ∈ R := (mem_union.mp ((mem_insert.mp (hnb1_eq ▸ mem_nb.mpr hrem_v2)).resolve_left hv2_nv0)).resolve_left hv2Z
            have hv2_not_base : v2 ∉ ({v0, h1, h2} ∪ Z12 ∪ Z34 ∪ Y3 : B) := (mem_sdiff.mp hv2R).2
            by_cases hv2h : v2 ∈ high M
            · -- high M = {h1, h2, v2}!
              have hhi_eq : high M = {h1, h2, v2} := (eq_of_subset_of_card_le
                (by simp [insert_subset_iff, hh1h, hh2h, hv2h])
                (by rw [card_insert_of_notMem (by simp [hh12, hv2_nh1.symm]), card_pair hv2_nh2.symm]; omega)).symm
              let H := ({h1, h2, v2} : B)
              let L3 := insert v0 (Z12 ∪ Z34)
              let L4 := R.erase v2
              have hH3 : H.card = 3 := by rw [card_insert_of_notMem (by simp [hh12, hv2_nh1.symm]), card_pair hv2_nh2.symm]
              have hL4_1 : L4.card = 1 := by dsimp [L4]; rw [card_erase_of_mem hv2R, hR2]
              have hL3_5 : L3.card = 5 := by
                have hv0_n : v0 ∉ Z12 ∪ Z34 := fun h => (mem_union.mp h).elim
                  (fun h1' => (hZ12 v0 h1').2.2.2.2.2.2.1 rfl) (fun h2' => (hZ34 v0 h2').2.2.2.2.2.2.1 rfl)
                rw [card_insert_of_notMem hv0_n, card_union_of_disjoint hZdj, hZ12_c, hZ34_c]
              have hdHL3 : Disjoint H L3 := disjoint_left.mpr fun z hzH hzL => by
                simp only [H, mem_insert, mem_singleton] at hzH
                rcases mem_insert.mp hzL with rfl | hzU
                · rcases hzH with rfl | rfl | rfl; exact hv0h1 rfl; exact hv0h2 rfl; exact hv2_nv0.symm rfl
                · rcases mem_union.mp hzU with hz1 | hz2
                  · rcases hzH with rfl | rfl | rfl
                    · exact (hZ12 _ hz1).2.2.2.2.2.2.2.1 rfl
                    · exact (hZ12 _ hz1).2.2.2.2.2.2.2.2 rfl
                    · exact hv2_nZ12 hz1
                  · rcases hzH with rfl | rfl | rfl
                    · exact (hZ34 _ hz2).2.2.2.2.2.2.2.1 rfl
                    · exact (hZ34 _ hz2).2.2.2.2.2.2.2.2 rfl
                    · exact hv2Z hz2
              have hdHL4 : Disjoint H L4 := disjoint_left.mpr fun z hzH hzL4 => by
                have hzn := (mem_sdiff.mp (mem_erase.mp hzL4).2).2
                simp only [H, mem_insert, mem_singleton] at hzH
                rcases hzH with rfl | rfl | rfl
                · exact hzn (by simp)
                · exact hzn (by simp)
                · exact (mem_erase.mp hzL4).1 rfl
              have hdL34 : Disjoint L3 L4 := disjoint_left.mpr fun z hzL3 hzL4 => by
                have hzn := (mem_sdiff.mp (mem_erase.mp hzL4).2).2
                rcases mem_insert.mp hzL3 with rfl | hzU
                · exact hzn (by simp)
                · exact (mem_union.mp hzU).elim
                    (fun h1' => hzn (mem_union_left _ (mem_union_left _ (mem_union_right _ h1'))))
                    (fun h2' => hzn (mem_union_left _ (mem_union_right _ h2')))
              have hbd := sum_td_bound_v9 hC v9 hv9 H L3 L4 hdHL3 hdHL4 hdL34
                (fun x hx => (hhi_prop x (hhi_eq.symm ▸ hx)).1)
                (fun x hx => by
                  rcases mem_insert.mp hx with rfl | hxU
                  · exact htdv0
                  · exact (mem_union.mp hxU).elim (fun h => (hZ12 x h).2.2.2.1) (fun h => (hZ34 x h).2.2.2.1))
                (fun x hx => hR_td4 x (mem_erase.mp hx).2) (fun h => hv9_nh (hhi_eq.symm ▸ h))
              rw [hH3, hL3_5, hL4_1] at hbd; omega
            · -- v2 ∈ R \ high M -> used v2 = used v0 -> nb v2 \ {h1, h2} (size 3) ⊆ (R.erase v2) ∪ Y3 -> hits Y3 in ≥ 2!
              have hsu := hsame_used v2 hv2W hv2h hrem_v2
              have hrem_v2_h2 : ({h2, v2} : B) ∈ remaining M A := mem_nb.mp (hnb2_eq.symm ▸ mem_insert_of_mem (mem_union_right _ hv2R))
              let Nv2 := ((nb (remaining M A) v2).erase h1).erase h2
              have hNv2_3 : Nv2.card = 3 := by
                dsimp [Nv2]
                rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, mem_nb.mpr (by rw [pair_comm]; exact hrem_v2_h2)⟩),
                    card_erase_of_mem (mem_nb.mpr (by rw [pair_comm]; exact hrem_v2)),
                    nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) v2]
                have h5 : E19SevenPairedAbsorption.PairDegree (remaining M A) v2 = 5 := (mem_filter.mp (hW hv2W)).2
                rw [h5]
              have hNv2_sub : Nv2 ⊆ (R.erase v2) ∪ Y3 := fun w hw => by
                have hw_nb := (mem_erase.mp (mem_erase.mp hw).2).2
                have hw_nh1 := (mem_erase.mp (mem_erase.mp hw).2).1
                have hw_nh2 := (mem_erase.mp hw).1
                have hw_nv2 : w ≠ v2 := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hw_nb)).1 h.symm
                have hw_nz : w ∉ insert v0 (Z12 ∪ Z34) := fun h => hsu.2 w h (mem_nb.mp hw_nb)
                by_cases hwY : w ∈ Y3
                · exact mem_union_right _ hwY
                · exact mem_union_left _ (mem_erase.mpr ⟨hw_nv2, mem_sdiff.mpr ⟨mem_univ _, fun hu => by
                    simp only [mem_union, mem_insert, mem_singleton] at hw_nz hu
                    rcases hu with (((rfl | rfl | rfl) | h1') | h2') | h3'
                    · exact hw_nz (Or.inl rfl)
                    · exact hw_nh1 rfl
                    · exact hw_nh2 rfl
                    · exact hw_nz (Or.inr (Or.inl h1'))
                    · exact hw_nz (Or.inr (Or.inr h2'))
                    · exact hwY h3'⟩⟩)
              have hhit_ge2 : 2 ≤ (Nv2 ∩ Y3).card := by
                have hsub : Nv2 ⊆ (R.erase v2) ∪ (Nv2 ∩ Y3) := fun w hw =>
                  (mem_union.mp (hNv2_sub hw)).elim (fun h => mem_union_left _ h) (fun h => mem_union_right _ (mem_inter.mpr ⟨hw, h⟩))
                have hc' := (card_le_card hsub).trans (card_union_le _ _)
                rw [hNv2_3, card_erase_of_mem hv2R, hR2] at hc'; omega
              have hYhit_td4 (y : V) (hy : y ∈ Nv2 ∩ Y3) : td M y ≤ 4 := by
                have hy1 : ({v0, y} : B) ∈ remaining M A := mem_nb.mp (mem_erase.mp (mem_erase.mp (mem_inter.mp hy).2).2).2
                have hy2 : ({v2, y} : B) ∈ remaining M A := mem_nb.mp (mem_erase.mp (mem_erase.mp (mem_inter.mp hy).1).2).2
                have hsub : ({v0, v2} : B) ⊆ nb (remaining M A) y :=
                  insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact hy1),
                    singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact hy2))⟩
                have h2rd : 2 ≤ rd M A y := by
                  have h := card_le_card hsub
                  rwa [card_pair hv2_nv0.symm, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) y] at h
                have := rd_add_ac hA y; have := d_bound hC y; omega
              let H := ({h1, h2} : B)
              let L3 := insert v0 (insert v2 (Z12 ∪ Z34))
              let L4 := (R.erase v2) ∪ (Nv2 ∩ Y3)
              have hH2 : H.card = 2 := card_pair hh12
              have hL3_6 : L3.card = 6 := by
                have hv2_n : v2 ∉ Z12 ∪ Z34 := fun h => (mem_union.mp h).elim hv2_nZ12 hv2Z
                have hv0_n : v0 ∉ insert v2 (Z12 ∪ Z34) := fun h => by
                  rcases mem_insert.mp h with rfl | hu; exact hv2_nv0 rfl
                  exact (mem_union.mp hu).elim (fun h1' => (hZ12 v0 h1').2.2.2.2.2.2.1 rfl) (fun h2' => (hZ34 v0 h2').2.2.2.2.2.2.1 rfl)
                rw [card_insert_of_notMem hv0_n, card_insert_of_notMem hv2_n, card_union_of_disjoint hZdj, hZ12_c, hZ34_c]
              have hL4_ge3 : 3 ≤ L4.card := by
                have hd : Disjoint (R.erase v2) (Nv2 ∩ Y3) := disjoint_left.mpr fun z h1' h2' =>
                  (mem_sdiff.mp (mem_erase.mp h1').2).2 (mem_union_right _ (mem_inter.mp h2').2)
                dsimp [L4]; rw [card_union_of_disjoint hd, card_erase_of_mem hv2R, hR2]; omega
              have hdHL3 : Disjoint H L3 := disjoint_left.mpr fun z hzH hzL => by
                simp only [H, mem_insert, mem_singleton] at hzH
                rcases mem_insert.mp hzL with rfl | hzL'
                · rcases hzH with rfl | rfl; exact hv0h1 rfl; exact hv0h2 rfl
                · rcases mem_insert.mp hzL' with rfl | hzU
                  · rcases hzH with rfl | rfl; exact hv2_nh1 rfl; exact hv2_nh2 rfl
                  · rcases mem_union.mp hzU with hz1 | hz2
                    · rcases hzH with rfl | rfl; exact (hZ12 _ hz1).2.2.2.2.2.2.2.1 rfl; exact (hZ12 _ hz1).2.2.2.2.2.2.2.2 rfl
                    · rcases hzH with rfl | rfl; exact (hZ34 _ hz2).2.2.2.2.2.2.2.1 rfl; exact (hZ34 _ hz2).2.2.2.2.2.2.2.2 rfl
              have hdHL4 : Disjoint H L4 := disjoint_left.mpr fun z hzH hzL4 => by
                simp only [H, mem_insert, mem_singleton] at hzH
                rcases mem_union.mp hzL4 with hR' | hY'
                · have hzn := (mem_sdiff.mp (mem_erase.mp hR').2).2
                  rcases hzH with rfl | rfl; exact hzn (by simp); exact hzn (by simp)
                · rcases hzH with rfl | rfl
                  · exact (mem_erase.mp (mem_erase.mp (mem_inter.mp hY').2).2).1 rfl
                  · exact (mem_erase.mp (mem_inter.mp hY').2).1 rfl
              have hdL34 : Disjoint L3 L4 := disjoint_left.mpr fun z hzL3 hzL4 => by
                rcases mem_union.mp hzL4 with hR' | hY'
                · have hzn := (mem_sdiff.mp (mem_erase.mp hR').2).2
                  rcases mem_insert.mp hzL3 with rfl | hzL'
                  · exact hzn (by simp)
                  · rcases mem_insert.mp hzL' with rfl | hzU
                    · exact (mem_erase.mp hR').1 rfl
                    · exact (mem_union.mp hzU).elim
                        (fun h1' => hzn (mem_union_left _ (mem_union_left _ (mem_union_right _ h1'))))
                        (fun h2' => hzn (mem_union_left _ (mem_union_right _ h2')))
                · have hyY := (mem_inter.mp hY').2
                  rcases mem_insert.mp hzL3 with rfl | hzL'
                  · exact disjoint_left.mp hY3_disj_base hyY (by simp)
                  · rcases mem_insert.mp hzL' with rfl | hzU
                    · exact hv2_nY3 hyY
                    · exact (mem_union.mp hzU).elim
                        (fun h1' => disjoint_left.mp hY3_disj_base hyY (mem_union_left _ (mem_union_right _ h1')))
                        (fun h2' => disjoint_left.mp hY3_disj_base hyY (mem_union_right _ h2'))
              have hbd := sum_td_bound_v9 hC v9 hv9 H L3 L4 hdHL3 hdHL4 hdL34
                (fun x hx => by simp only [H, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact (hhi_prop _ hh1h).1; exact (hhi_prop _ hh2h).1)
                (fun x hx => by
                  rcases mem_insert.mp hx with rfl | hx'
                  · exact htdv0
                  · rcases mem_insert.mp hx' with rfl | hxU
                    · exact htdv2
                    · exact (mem_union.mp hxU).elim (fun h => (hZ12 x h).2.2.2.1) (fun h => (hZ34 x h).2.2.2.1))
                (fun x hx => (mem_union.mp hx).elim (fun h => hR_td4 x (mem_erase.mp h).2) (fun h => hYhit_td4 x h))
                (fun h => by simp only [H, mem_insert, mem_singleton] at h; rcases h with rfl | rfl; exact hv9_nh hh1h; exact hv9_nh hh2h)
              rw [hH2, hL3_6] at hbd; omega
      · -- Subcase 2a: Z12 ∩ Z34 = {h3}, high M = {h1, h2, h3}, R.card = 3!
        obtain ⟨h3, hh3⟩ := not_disjoint_iff_nonempty_inter.mp hZdj
        have hh3h : h3 ∈ high M := (hZinter h3 hh3).1
        have hh3_1 : h3 ∈ Z12 := (mem_inter.mp hh3).1
        have hh3_2 : h3 ∈ Z34 := (mem_inter.mp hh3).2
        have hh3_nh1 : h3 ≠ h1 := (hZ12 h3 hh3_1).2.2.2.2.2.2.2.1
        have hh3_nh2 : h3 ≠ h2 := (hZ12 h3 hh3_1).2.2.2.2.2.2.2.2
        have hhi_eq : high M = {h1, h2, h3} := (eq_of_subset_of_card_le
          (by simp [insert_subset_iff, hh1h, hh2h, hh3h])
          (by rw [card_insert_of_notMem (by simp [hh12, hh3_nh1.symm]), card_pair hh3_nh2.symm]; omega)).symm
        have hinter_eq : Z12 ∩ Z34 = {h3} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr hh3) (by
            have hsub : Z12 ∩ Z34 ⊆ {h3} := fun z hz => by
              have hzh := (hZinter z hz).1
              rw [hhi_eq] at hzh; simp only [mem_insert, mem_singleton] at hzh
              rcases hzh with rfl | rfl | rfl
              · exact ((hZ12 _ (mem_inter.mp hz).1).2.2.2.2.2.2.2.1 rfl).elim
              · exact ((hZ12 _ (mem_inter.mp hz).1).2.2.2.2.2.2.2.2 rfl).elim
              · exact mem_singleton_self _
            exact (card_le_card hsub).trans (by rw [card_singleton]))).symm
        have hY3_nh : ∀ y ∈ Y3, y ∉ high M := fun y hy yh => by
          rw [hhi_eq] at yh; simp only [mem_insert, mem_singleton] at yh
          rcases yh with rfl | rfl | rfl
          · exact (mem_erase.mp (mem_erase.mp hy).2).1 rfl
          · exact (mem_erase.mp hy).1 rfl
          · exact disjoint_left.mp hY3_disj_base hy (mem_union_left _ (mem_union_right _ hh3_1))
        have hZ_union_card : (Z12 ∪ Z34).card = 3 := by
          have := card_union_add_card_inter Z12 Z34; rw [hZ12_c, hZ34_c, hinter_eq, card_singleton] at this; omega
        have hbase_card : ({v0, h1, h2} ∪ Z12 ∪ Z34 ∪ Y3 : B).card = 9 := by
          have hd3Z : Disjoint ({v0, h1, h2} : B) (Z12 ∪ Z34) := disjoint_left.mpr fun z h1' h2' => by
            simp only [mem_insert, mem_singleton] at h1'
            rcases mem_union.mp h2' with hz1 | hz2
            · rcases h1' with rfl | rfl | rfl
              · exact (hZ12 _ hz1).2.2.2.2.2.2.1 rfl
              · exact (hZ12 _ hz1).2.2.2.2.2.2.2.1 rfl
              · exact (hZ12 _ hz1).2.2.2.2.2.2.2.2 rfl
            · rcases h1' with rfl | rfl | rfl
              · exact (hZ34 _ hz2).2.2.2.2.2.2.1 rfl
              · exact (hZ34 _ hz2).2.2.2.2.2.2.2.1 rfl
              · exact (hZ34 _ hz2).2.2.2.2.2.2.2.2 rfl
          rw [card_union_of_disjoint hY3_disj_base.symm, union_assoc, card_union_of_disjoint hd3Z,
              card_insert_of_notMem (by simp [hv0h1, hv0h2]), card_pair hh12, hZ_union_card, hY3_card]
        have hR3 : R.card = 3 := by
          dsimp [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hbase_card]
        -- nb h1 = {v0} ∪ (Z34.erase h3) ∪ R and nb h2 = {v0} ∪ (Z12.erase h3) ∪ R!
        have hnb1_eq : nb (remaining M A) h1 = insert v0 ((Z34.erase h3) ∪ R) := by
          apply eq_of_subset_of_card_le
          · intro w hw
            have hrem := mem_nb.mp hw
            have hwh1 : w ≠ h1 := fun h => mem_pair_ne (mem_sdiff.mp hrem).1 h.symm
            have hwh2 : w ≠ h2 := fun h => hnot12 (h ▸ hrem)
            have hwZ1 : w ∉ Z12 := fun h => by
              obtain ⟨⟨i, hi⟩, _⟩ := hZ12 w h
              exact (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hi, rfl⟩)
            have hwY3 : w ∉ Y3 := fun h => hY3_nh w h (hY3_adj_high w h (Or.inl hrem)).1
            by_cases hwv0 : w = v0
            · exact mem_insert.mpr (Or.inl hwv0)
            · by_cases hwZ2 : w ∈ Z34
              · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨fun h => hwZ1 (h ▸ hh3_1), hwZ2⟩))
              · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun hu => by
                  simp only [mem_union, mem_insert, mem_singleton] at hu
                  rcases hu with (((rfl | rfl | rfl) | h1') | h2') | h3' <;>
                    first | exact hwv0 rfl | exact hwh1 rfl | exact hwh2 rfl | exact hwZ1 h1' | exact hwZ2 h2' | exact hwY3 h3'⟩))
          · rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) h1]
            have hrh1 : E19SevenPairedAbsorption.PairDegree (remaining M A) h1 = 5 := (mem_filter.mp (hW hh1W)).2
            rw [hrh1]
            exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (by rw [card_erase_of_mem hh3_2, hZ34_c, hR3])) 1)
        have hnb2_eq : nb (remaining M A) h2 = insert v0 ((Z12.erase h3) ∪ R) := by
          apply eq_of_subset_of_card_le
          · intro w hw
            have hrem := mem_nb.mp hw
            have hwh2 : w ≠ h2 := fun h => mem_pair_ne (mem_sdiff.mp hrem).1 h.symm
            have hwh1 : w ≠ h1 := fun h => hnot12 (by rw [pair_comm, ← h]; exact hrem)
            have hwZ2 : w ∉ Z34 := fun h => by
              obtain ⟨⟨i, hi⟩, _⟩ := hZ34 w h
              exact (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hi, rfl⟩)
            have hwY3 : w ∉ Y3 := fun h => hY3_nh w h (hY3_adj_high w h (Or.inr hrem)).1
            by_cases hwv0 : w = v0
            · exact mem_insert.mpr (Or.inl hwv0)
            · by_cases hwZ1 : w ∈ Z12
              · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨fun h => hwZ2 (h ▸ hh3_2), hwZ1⟩))
              · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun hu => by
                  simp only [mem_union, mem_insert, mem_singleton] at hu
                  rcases hu with (((rfl | rfl | rfl) | h1') | h2') | h3' <;>
                    first | exact hwv0 rfl | exact hwh1 rfl | exact hwh2 rfl | exact hwZ1 h1' | exact hwZ2 h2' | exact hwY3 h3'⟩))
          · rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) h2]
            have hrh2 : E19SevenPairedAbsorption.PairDegree (remaining M A) h2 = 5 := (mem_filter.mp (hW hh2W)).2
            rw [hrh2]
            exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (by rw [card_erase_of_mem hh3_1, hZ12_c, hR3])) 1)
        have hR_td4 (r : V) (hr : r ∈ R) : td M r ≤ 4 := by
          have h1' : ({h1, r} : B) ∈ remaining M A := mem_nb.mp (hnb1_eq.symm ▸ mem_insert_of_mem (mem_union_right _ hr))
          have h2' : ({h2, r} : B) ∈ remaining M A := mem_nb.mp (hnb2_eq.symm ▸ mem_insert_of_mem (mem_union_right _ hr))
          have hsub : ({h1, h2} : B) ⊆ nb (remaining M A) r :=
            insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact h1'),
              singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact h2'))⟩
          have h2rd : 2 ≤ rd M A r := by
            have h := card_le_card hsub
            rwa [card_pair hh12, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) r] at h
          have := rd_add_ac hA r; have := d_bound hC r; omega
        have hv2_nh3 : v2 ≠ h3 := fun h => hv2_nZ12 (h ▸ hh3_1)
        have hv2_nZ34 : v2 ∉ Z34 := fun h => by
          obtain ⟨⟨i, hi⟩, _, _, _, hv0_sub, _⟩ := hZ34 v2 h
          have hv2h := tight_with_mate_high hc hA hW hv2W huv0 hh2_used hv0_sub hi
          rw [hhi_eq] at hv2h; simp only [mem_insert, mem_singleton] at hv2h
          rcases hv2h with rfl | rfl | rfl; exact hv2_nh1 rfl; exact hv2_nh2 rfl; exact hv2_nh3 rfl
        have hv2R : v2 ∈ R := (mem_union.mp ((mem_insert.mp (hnb1_eq ▸ mem_nb.mpr hrem_v2)).resolve_left hv2_nv0)).resolve_left
          (fun h => hv2_nZ34 (mem_erase.mp h).2)
        have hv2_nh : v2 ∉ high M := fun h => by
          rw [hhi_eq] at h; simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl; exact hv2_nh1 rfl; exact hv2_nh2 rfl; exact hv2_nh3 rfl
        have hsu := hsame_used v2 hv2W hv2_nh hrem_v2
        have hrem_v2_h2 : ({h2, v2} : B) ∈ remaining M A := mem_nb.mp (hnb2_eq.symm ▸ mem_insert_of_mem (mem_union_right _ hv2R))
        let Nv2 := ((nb (remaining M A) v2).erase h1).erase h2
        have hNv2_3 : Nv2.card = 3 := by
          dsimp [Nv2]
          rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, mem_nb.mpr (by rw [pair_comm]; exact hrem_v2_h2)⟩),
              card_erase_of_mem (mem_nb.mpr (by rw [pair_comm]; exact hrem_v2)),
              nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) v2]
          have h5 : E19SevenPairedAbsorption.PairDegree (remaining M A) v2 = 5 := (mem_filter.mp (hW hv2W)).2
          rw [h5]
        have hNv2_sub : Nv2 ⊆ (R.erase v2) ∪ Y3 := fun w hw => by
          have hw_nb := (mem_erase.mp (mem_erase.mp hw).2).2
          have hw_nh1 := (mem_erase.mp (mem_erase.mp hw).2).1
          have hw_nh2 := (mem_erase.mp hw).1
          have hw_nv2 : w ≠ v2 := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hw_nb)).1 h.symm
          have hw_nz : w ∉ insert v0 (Z12 ∪ Z34) := fun h => hsu.2 w h (mem_nb.mp hw_nb)
          by_cases hwY : w ∈ Y3
          · exact mem_union_right _ hwY
          · exact mem_union_left _ (mem_erase.mpr ⟨hw_nv2, mem_sdiff.mpr ⟨mem_univ _, fun hu => by
              simp only [mem_union, mem_insert, mem_singleton] at hw_nz hu
              rcases hu with (((rfl | rfl | rfl) | h1') | h2') | h3'
              · exact hw_nz (Or.inl rfl)
              · exact hw_nh1 rfl
              · exact hw_nh2 rfl
              · exact hw_nz (Or.inr (Or.inl h1'))
              · exact hw_nz (Or.inr (Or.inr h2'))
              · exact hwY h3'⟩⟩)
        have hhit_ge1 : 1 ≤ (Nv2 ∩ Y3).card := by
          have hsub : Nv2 ⊆ (R.erase v2) ∪ (Nv2 ∩ Y3) := fun w hw =>
            (mem_union.mp (hNv2_sub hw)).elim (fun h => mem_union_left _ h) (fun h => mem_union_right _ (mem_inter.mpr ⟨hw, h⟩))
          have hc' := (card_le_card hsub).trans (card_union_le _ _)
          rw [hNv2_3, card_erase_of_mem hv2R, hR3] at hc'; omega
        have hYhit_td4 (y : V) (hy : y ∈ Nv2 ∩ Y3) : td M y ≤ 4 := by
          have hy1 : ({v0, y} : B) ∈ remaining M A := mem_nb.mp (mem_erase.mp (mem_erase.mp (mem_inter.mp hy).2).2).2
          have hy2 : ({v2, y} : B) ∈ remaining M A := mem_nb.mp (mem_erase.mp (mem_erase.mp (mem_inter.mp hy).1).2).2
          have hsub : ({v0, v2} : B) ⊆ nb (remaining M A) y :=
            insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact hy1),
              singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact hy2))⟩
          have h2rd : 2 ≤ rd M A y := by
            have h := card_le_card hsub
            rwa [card_pair hv2_nv0.symm, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) y] at h
          have := rd_add_ac hA y; have := d_bound hC y; omega
        let H := ({h1, h2, h3} : B)
        let L3 := insert v0 (insert v2 ((Z12.erase h3) ∪ (Z34.erase h3)))
        let L4 := (R.erase v2) ∪ (Nv2 ∩ Y3)
        have hH3 : H.card = 3 := by rw [card_insert_of_notMem (by simp [hh12, hh3_nh1.symm]), card_pair hh3_nh2.symm]
        have hZ_er_dj : Disjoint (Z12.erase h3) (Z34.erase h3) := disjoint_left.mpr fun z h1' h2' => by
          have hm' : z ∈ Z12 ∩ Z34 := mem_inter.mpr ⟨(mem_erase.mp h1').2, (mem_erase.mp h2').2⟩
          rw [hinter_eq] at hm'; exact (mem_erase.mp h1').1 (mem_singleton.mp hm')
        have hL3_4 : L3.card = 4 := by
          have hv2_n : v2 ∉ Z12.erase h3 ∪ Z34.erase h3 := fun h => (mem_union.mp h).elim
            (fun h1' => hv2_nZ12 (mem_erase.mp h1').2) (fun h2' => hv2_nZ34 (mem_erase.mp h2').2)
          have hv0_n : v0 ∉ insert v2 (Z12.erase h3 ∪ Z34.erase h3) := fun h => by
            rcases mem_insert.mp h with rfl | hu; exact hv2_nv0 rfl
            exact (mem_union.mp hu).elim (fun h1' => (hZ12 v0 (mem_erase.mp h1').2).2.2.2.2.2.2.1 rfl)
              (fun h2' => (hZ34 v0 (mem_erase.mp h2').2).2.2.2.2.2.2.1 rfl)
          rw [card_insert_of_notMem hv0_n, card_insert_of_notMem hv2_n, card_union_of_disjoint hZ_er_dj,
              card_erase_of_mem hh3_1, card_erase_of_mem hh3_2, hZ12_c, hZ34_c]
        have hL4_ge3 : 3 ≤ L4.card := by
          have hd : Disjoint (R.erase v2) (Nv2 ∩ Y3) := disjoint_left.mpr fun z h1' h2' =>
            (mem_sdiff.mp (mem_erase.mp h1').2).2 (mem_union_right _ (mem_inter.mp h2').2)
          dsimp [L4]; rw [card_union_of_disjoint hd, card_erase_of_mem hv2R, hR3]; omega
        have hdHL3 : Disjoint H L3 := disjoint_left.mpr fun z hzH hzL => by
          simp only [H, mem_insert, mem_singleton] at hzH
          rcases mem_insert.mp hzL with rfl | hzL'
          · rcases hzH with rfl | rfl | rfl; exact hv0h1 rfl; exact hv0h2 rfl; exact (hZ12 _ hh3_1).2.2.2.2.2.2.1 rfl
          · rcases mem_insert.mp hzL' with rfl | hzU
            · rcases hzH with rfl | rfl | rfl; exact hv2_nh1 rfl; exact hv2_nh2 rfl; exact hv2_nh3 rfl
            · rcases mem_union.mp hzU with hz1 | hz2
              · rcases hzH with rfl | rfl | rfl
                · exact (hZ12 _ (mem_erase.mp hz1).2).2.2.2.2.2.2.2.1 rfl
                · exact (hZ12 _ (mem_erase.mp hz1).2).2.2.2.2.2.2.2.2 rfl
                · exact (mem_erase.mp hz1).1 rfl
              · rcases hzH with rfl | rfl | rfl
                · exact (hZ34 _ (mem_erase.mp hz2).2).2.2.2.2.2.2.2.1 rfl
                · exact (hZ34 _ (mem_erase.mp hz2).2).2.2.2.2.2.2.2.2 rfl
                · exact (mem_erase.mp hz2).1 rfl
        have hdHL4 : Disjoint H L4 := disjoint_left.mpr fun z hzH hzL4 => by
          simp only [H, mem_insert, mem_singleton] at hzH
          rcases mem_union.mp hzL4 with hR' | hY'
          · have hzn := (mem_sdiff.mp (mem_erase.mp hR').2).2
            rcases hzH with rfl | rfl | rfl
            · exact hzn (by simp)
            · exact hzn (by simp)
            · exact hzn (mem_union_left _ (mem_union_left _ (mem_union_right _ hh3_1)))
          · exact hY3_nh z (mem_inter.mp hY').2 (hhi_eq.symm ▸ by simp [hzH])
        have hdL34 : Disjoint L3 L4 := disjoint_left.mpr fun z hzL3 hzL4 => by
          rcases mem_union.mp hzL4 with hR' | hY'
          · have hzn := (mem_sdiff.mp (mem_erase.mp hR').2).2
            rcases mem_insert.mp hzL3 with rfl | hzL'
            · exact hzn (by simp)
            · rcases mem_insert.mp hzL' with rfl | hzU
              · exact (mem_erase.mp hR').1 rfl
              · exact (mem_union.mp hzU).elim
                  (fun h1' => hzn (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_erase.mp h1').2))))
                  (fun h2' => hzn (mem_union_left _ (mem_union_right _ (mem_erase.mp h2').2)))
          · have hyY := (mem_inter.mp hY').2
            rcases mem_insert.mp hzL3 with rfl | hzL'
            · exact disjoint_left.mp hY3_disj_base hyY (by simp)
            · rcases mem_insert.mp hzL' with rfl | hzU
              · exact hv2_nY3 hyY
              · exact (mem_union.mp hzU).elim
                  (fun h1' => disjoint_left.mp hY3_disj_base hyY (mem_union_left _ (mem_union_right _ (mem_erase.mp h1').2)))
                  (fun h2' => disjoint_left.mp hY3_disj_base hyY (mem_union_right _ (mem_erase.mp h2').2))
        have hbd := sum_td_bound_v9 hC v9 hv9 H L3 L4 hdHL3 hdHL4 hdL34
          (fun x hx => (hhi_prop x (hhi_eq.symm ▸ hx)).1)
          (fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'
            · exact htdv0
            · rcases mem_insert.mp hx' with rfl | hxU
              · exact htdv2
              · exact (mem_union.mp hxU).elim (fun h => (hZ12 x (mem_erase.mp h).2).2.2.2.1) (fun h => (hZ34 x (mem_erase.mp h).2).2.2.2.1))
          (fun x hx => (mem_union.mp hx).elim (fun h => hR_td4 x (mem_erase.mp h).2) (fun h => hYhit_td4 x h))
          (fun h => hv9_nh (hhi_eq.symm ▸ h))
        rw [hH3, hL3_4] at hbd; omega
  exact cert_of_deg5_forest hc hA hdeg5 hforest

set_option maxHeartbeats 1600000 in
/-- Case 3: |Triples M| = 13 and |high M| = 4 (exact V7 equality). -/
private theorem certificate_of_13_hi4 {L M : S} (hC : Core L M) (h7 : ∀ v, pd M v ≤ 7)
    (h13 : (Triples M).card = 13) (hhi4 : (high M).card = 4) : MatchCertificate M := by
  obtain ⟨v9, hv9⟩ := td_v9_eq1 hC
  obtain ⟨hv9_nh, hhi_prop, _, _, hexact⟩ := high_bound_and_exact hC h7 v9 hv9
  let O := insert v9 (high M)
  let V7 := (univ : B) \ O
  have hO5 : O.card = 5 := by dsimp [O]; rw [card_insert_of_notMem hv9_nh, hhi4]
  have hV7_card : V7.card = 7 := by dsimp [V7]; rw [card_sdiff_of_subset (subset_univ O), card_univ, Fintype.card_fin, hO5]
  obtain ⟨hno_pair_V7, hpd_V7, ht_O_le1⟩ := hexact (by dsimp [O, V7] at hV7_card ⊢; rw [h13, hhi4, hV7_card]; decide)
  rw [hO5] at hpd_V7
  obtain ⟨c, hc, hpaired⟩ := E19SevenPalette14.seven_coloring_14 (Triples M) (by omega)
    (h3_triples hC) (hlin_triples hC) ⟨v9, hv9⟩ (no_five_triples hC)
  obtain ⟨A, hA, hm, hcard⟩ := best c
  -- PART 1: ∀ x, rd M A x ≤ 5!
  have hdeg5 : ∀ x, rd M A x ≤ 5 := by
    intro x
    by_cases hxh : x ∈ high M
    · by_contra! hgt5
      have hrx6 : rd M A x = 6 := by have := degree_six_bound hC h7 hc hpaired hA hm hcard x; omega
      have hpx7 : pd M x = 7 := (hhi_prop x hxh).2
      have htdx2 : td M x = 2 := (hhi_prop x hxh).1
      have hacx1 : ac A x = 1 := by have := rd_add_ac hA x; omega
      have hux3 : (used c A x).card = 3 := by rw [used_card hc hA x]; omega
      have hxO : x ∈ O := mem_insert_of_mem hxh
      let Fx := (univ : Finset I) \ used c A x
      have hFx4 : Fx.card = 4 := by dsimp [Fx]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
      let Y := nb (remaining M A) x
      have hY6 : Y.card = 6 := by dsimp [Y]; rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x]; exact hrx6
      have hxY : x ∉ Y := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
      let YV := Y ∩ V7; let YO := Y ∩ O
      have hY_split : YV.card + YO.card = 6 := by
        have hu : YV ∪ YO = Y := by ext y; simp only [YV, YO, V7, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
        have hd : Disjoint YV YO := disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        rw [← card_union_of_disjoint hd, hu, hY6]
      -- x's 2 triples cover 4 distinct vertices of V7 (none in YV), so YV.card ≤ 3!
      have hYV_le3 : YV.card ≤ 3 := by
        let Tx := (Triples M).filter (x ∈ ·)
        have hdisj : (Tx : Set B).PairwiseDisjoint fun t => t.erase x := by
          intro t1 ht1 t2 ht2 h12
          rw [Function.onFun, disjoint_left]; intro w hw1 hw2
          have hsub : ({x, w} : B) ⊆ t1 ∩ t2 := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
            · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
          have hc' := (card_le_card hsub).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 h12)
          rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
        let Cov := Tx.biUnion fun t => t.erase x
        have hCov_sub : Cov ⊆ V7 := fun w hw => by
          obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
          refine mem_sdiff.mpr ⟨mem_univ _, fun hwO => ?_⟩
          have hsub : ({x, w} : B) ⊆ t ∩ O := by
            simp [insert_subset_iff, (mem_filter.mp ht).2, hxO, (mem_erase.mp hwt).2, hwO]
          have hc' := (card_le_card hsub).trans (ht_O_le1 t (mem_filter.mp ht).1)
          rw [card_pair (mem_erase.mp hwt).1.symm] at hc'; omega
        have hCov4 : Cov.card = 4 := by
          dsimp [Cov]; rw [card_biUnion hdisj]
          calc _ = ∑ _t ∈ Tx, 2 := sum_congr rfl fun t ht => by
                    rw [card_erase_of_mem (mem_filter.mp ht).2, h3_triples hC t (mem_filter.mp ht).1]
            _ = 4 := by rw [sum_const, smul_eq_mul, mul_comm]; change 2 * td M x = 4; omega
        have hdj_CY : Disjoint Cov YV := disjoint_left.mpr fun w hwC hwY => by
          obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hwC
          have hp := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hwY).1)).1
          have hne : ({x, w} : B) ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t (mem_filter.mp ht).1; rw [h] at c1; omega
          have hsub : ({x, w} : B) ⊆ ({x, w} : B) ∩ t := by
            simp [insert_subset_iff, (mem_filter.mp ht).2, (mem_erase.mp hwt).2]
          have hc' := (card_le_card hsub).trans
            (Core.linear hC {x, w} (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp (mem_filter.mp ht).1).1) hne)
          rw [card_pair (mem_pair_ne hp)] at hc'; omega
        have hle := card_le_card (union_subset hCov_sub (inter_subset_right : YV ⊆ V7))
        rw [card_union_of_disjoint hdj_CY, hCov4, hV7_card] at hle; omega
      have hYO_sub : YO ⊆ O.erase x := fun w hw =>
        mem_erase.mpr ⟨fun h => hxY (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
      have hYO_le4 : YO.card ≤ 4 := (card_le_card hYO_sub).trans (by rw [card_erase_of_mem hxO, hO5])
      -- Incidence count on Y × Fx:
      let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
      let TF := (Triples M).attach.filter fun T => c T ∈ Fx
      have hinc : 24 ≤ (∑ T ∈ TF, (T.1 ∩ Y).card) + ∑ p ∈ P, (p.1 ∩ Y).card := by
        have hpt (y : V) (hy : y ∈ Y) :
            4 ≤ (TF.filter fun T => y ∈ T.1).card + (P.filter fun p => y ∈ p.1).card := by
          have hcov : Fx ⊆ ((TF.filter fun T => y ∈ T.1).image c) ∪ ((P.filter fun p => y ∈ p.1).image Prod.snd) := by
            intro i hi
            obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy)
            have hu := no_add hA hm hcard heP heN
            have hiy : i ∈ used c A y := (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
            rcases mem_union.mp hiy with ht | hp
            · obtain ⟨T, hyT, hTi⟩ := mem_tc.mp ht
              exact mem_union_left _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTi.symm ▸ hi⟩, hyT⟩, hTi⟩)
            · obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hp
              exact mem_union_right _ (mem_image.mpr ⟨p,
                mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpi.symm ▸ hi, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, hpi⟩)
          have hle := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
          omega
        have hsum := sum_le_sum hpt
        rw [sum_const, smul_eq_mul, hY6, sum_add_distrib] at hsum
        have hsw1 : ∑ y ∈ Y, (TF.filter fun T => y ∈ T.1).card = ∑ T ∈ TF, (T.1 ∩ Y).card := by
          simp only [card_filter]; rw [Finset.sum_comm]
          refine sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
        have hsw2 : ∑ y ∈ Y, (P.filter fun p => y ∈ p.1).card = ∑ p ∈ P, (p.1 ∩ Y).card := by
          simp only [card_filter]; rw [Finset.sum_comm]
          refine sum_congr rfl fun p _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
        rw [hsw1, hsw2] at hsum; omega
      -- Bound ∑ T ∈ TF, (T.1 ∩ Y).card = ∑ (T.1 ∩ YV) + ∑ (T.1 ∩ YO) ≤ 4 * YV.card + ∑_{w ∈ YO} td M w!
      have hTF_bound : ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 4 * YV.card + ∑ w ∈ YO, td M w := by
        have hsplit (T : ↑(Triples M)) : (T.1 ∩ Y).card = (T.1 ∩ YV).card + (T.1 ∩ YO).card := by
          have hd : Disjoint (T.1 ∩ YV) (T.1 ∩ YO) := disjoint_left.mpr fun w h1 h2 =>
            (mem_sdiff.mp (mem_inter.mp (mem_inter.mp h1).2).2).2 (mem_inter.mp (mem_inter.mp h2).2).2
          have hu : (T.1 ∩ YV) ∪ (T.1 ∩ YO) = T.1 ∩ Y := by
            ext w; simp only [YV, YO, V7, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          rw [← card_union_of_disjoint hd, hu]
        rw [sum_congr rfl (fun T _ => hsplit T), sum_add_distrib]
        have h1 : ∑ T ∈ TF, (T.1 ∩ YV).card ≤ 4 * YV.card := by
          have hby : ∑ T ∈ TF, (T.1 ∩ YV).card = ∑ i ∈ Fx, ∑ T ∈ TF.filter (fun T => c T = i), (T.1 ∩ YV).card := by
            rw [← sum_biUnion]
            · congr 1; ext T; simp only [TF, mem_biUnion, mem_filter, mem_attach, true_and]
              exact ⟨fun h => ⟨c T, h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
            · intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro T h1' h2'
              exact hij ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2').2)
          rw [hby]
          calc ∑ i ∈ Fx, ∑ T ∈ TF.filter (fun T => c T = i), (T.1 ∩ YV).card
              ≤ ∑ _i ∈ Fx, YV.card := sum_le_sum fun i _ => by
                  have hdj : ((TF.filter fun T => c T = i) : Set ↑(Triples M)).PairwiseDisjoint fun T => T.1 ∩ YV := by
                    intro T1 hT1 T2 hT2 h12
                    rw [Function.onFun, disjoint_left]; intro w hw1 hw2
                    exact hc T1 T2 h12 ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩⟩
                      ((mem_filter.mp hT1).2.trans (mem_filter.mp hT2).2.symm)
                  rw [← card_biUnion hdj]
                  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
            _ = 4 * YV.card := by rw [sum_const, smul_eq_mul, hFx4]
        have h2 : ∑ T ∈ TF, (T.1 ∩ YO).card ≤ ∑ w ∈ YO, td M w := by
          have hsw : ∑ T ∈ TF, (T.1 ∩ YO).card = ∑ w ∈ YO, (TF.filter fun T => w ∈ T.1).card := by
            have ha (T : ↑(Triples M)) : (T.1 ∩ YO).card = (YO.filter (· ∈ T.1)).card := by congr 1; ext w; simp [and_comm]
            simp only [ha, card_filter]; rw [Finset.sum_comm]
          rw [hsw]
          refine sum_le_sum fun w _ => ?_
          have hsub : (TF.filter fun T => w ∈ T.1).image Subtype.val ⊆ (Triples M).filter (w ∈ ·) := fun t ht => by
            obtain ⟨T, hT, rfl⟩ := mem_image.mp ht; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
          have h := card_le_card hsub; rwa [card_image_of_injective _ Subtype.val_injective] at h
        exact Nat.add_le_add h1 h2
      -- Every p ∈ P has (p.1 ∩ Y).card = 1 and its other endpoint lies in O_out := (O.erase x) \ YO with rd ≥ 5 (ac ≤ 2)!
      let O_out := (O.erase x) \ YO
      have hP_bound : ∑ p ∈ P, (p.1 ∩ Y).card ≤ 2 * O_out.card := by
        have hP_pt (p : Entry) (hp : p ∈ P) : (p.1 ∩ Y).card ≤ (p.1 ∩ O_out).card := by
          obtain ⟨hpA, hiFx, ⟨y, hy⟩⟩ := mem_filter.mp hp
          obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
          obtain ⟨z, hyz, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
          have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
          have hrz5 : 5 ≤ rd M A z := by
            have := swap_rd_le7 h7 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2; omega
          have hacz1 : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩⟩
          have hzO : z ∈ O := by
            by_contra hnot
            have := hpd_V7 z (mem_sdiff.mpr ⟨mem_univ _, hnot⟩); have := rd_add_ac hA z; omega
          have hzx : z ≠ x := fun h =>
            (mem_sdiff.mp hiFx).2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, by rw [hp1, h]; simp, rfl⟩))
          have hz_notY : z ∉ Y := fun hzY => by
            have hp_pair' : (({z, y} : B), p.2) ∈ A := by rwa [pair_comm]
            have hry5 : 5 ≤ rd M A y := by
              have := swap_rd_le7 h7 hA hm (mem_nb.mp hzY) hp_pair' (mem_sdiff.mp hiFx).2; omega
            have hrec := recolor_no_common_free7 h7 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2
            have hFx_y : Fx ⊆ used c A y := fun j hj => by
              obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hyY)
              exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
            have hFx_z : Fx ⊆ used c A z := fun j hj => by
              obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hzY)
              exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
            have hint4 : 4 ≤ (used c A y ∩ used c A z).card := by
              rw [← hFx4]; exact card_le_card (subset_inter hFx_y hFx_z)
            have hun := card_union_add_card_inter (used c A y) (used c A z)
            rw [hrec, card_univ, Fintype.card_fin] at hun
            have hly := load_bound_nine hC h7 hc hA y; have hlz := load_bound_nine hC h7 hc hA z; omega
          have h1 : (p.1 ∩ Y).card = 1 := by
            have heq : p.1 ∩ Y = {y} := by
              ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hz_notY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
            rw [heq, card_singleton]
          have hge1 : 1 ≤ (p.1 ∩ O_out).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨by rw [hp1]; simp,
            mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzx, hzO⟩, fun h => hz_notY (mem_inter.mp h).1⟩⟩⟩
          omega
        calc ∑ p ∈ P, (p.1 ∩ Y).card
            ≤ ∑ p ∈ P, (p.1 ∩ O_out).card := sum_le_sum hP_pt
          _ = ∑ z ∈ O_out, (P.filter fun p => z ∈ p.1).card := by
                have h2 (p : Entry) : (p.1 ∩ O_out).card = (O_out.filter (· ∈ p.1)).card := by congr 1; ext z; simp [and_comm]
                simp only [h2, card_filter]; rw [Finset.sum_comm]
          _ ≤ ∑ _z ∈ O_out, 2 := sum_le_sum fun z hz => by
                by_cases hpos : (P.filter fun p => z ∈ p.1).Nonempty
                · obtain ⟨p, hp⟩ := hpos
                  have hpP := (mem_filter.mp hp).1; have hzp := (mem_filter.mp hp).2
                  obtain ⟨hpA, hiFx, ⟨y, hy⟩⟩ := mem_filter.mp hpP
                  obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
                  have hz_notY : z ∉ Y := fun hzY =>
                    (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨hzY, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)
                  have hzy : z ≠ y := fun h => hz_notY (h ▸ hyY)
                  have hpyz : p.1 = {y, z} := (eq_of_subset_of_card_le
                    (insert_subset_iff.mpr ⟨hyp, singleton_subset_iff.mpr hzp⟩)
                    (by rw [card_pair hzy.symm, pair2 (hA.1 p hpA).1])).symm
                  have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hpyz ⊢; rwa [← hpyz]
                  have hrz5 : 5 ≤ rd M A z := by
                    have := swap_rd_le7 h7 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2; omega
                  have hle : (P.filter fun q => z ∈ q.1).card ≤ ac A z :=
                    card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
                  have := rd_add_ac hA z; have := h7 z; omega
                · rw [not_nonempty_iff_eq_empty.mp hpos, card_empty]; omega
          _ = 2 * O_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hOout_c : O_out.card + YO.card = 4 := by
        have := card_sdiff_add_card_eq_card hYO_sub; rw [card_erase_of_mem hxO, hO5] at this; exact this
      have hsum_Oex : ∑ w ∈ O.erase x, td M w = 7 := by
        have hO9 : ∑ w ∈ O, td M w = 9 := by
          dsimp [O]; rw [sum_insert hv9_nh, hv9]
          have hhi8 : ∑ w ∈ high M, td M w = 8 := by
            calc _ = ∑ _w ∈ high M, 2 := sum_congr rfl fun w hw => (hhi_prop w hw).1
              _ = 8 := by rw [sum_const, smul_eq_mul, hhi4]
          rw [hhi8]
        rw [← add_sum_erase _ _ hxO, htdx2] at hO9; omega
      have hsum_YO : ∑ w ∈ YO, td M w + O_out.card ≤ 7 := by
        rw [← hsum_Oex, ← sum_sdiff hYO_sub]
        have hge : O_out.card ≤ ∑ w ∈ O_out, td M w := by
          calc _ = ∑ _w ∈ O_out, 1 := by simp
            _ ≤ _ := sum_le_sum fun w _ => td_pos_of_full hC w
        change ∑ w ∈ YO, td M w + O_out.card ≤ ∑ w ∈ O_out, td M w + ∑ w ∈ YO, td M w
        omega
      omega
    · exact degree_five_at_low_load hC h7 hc hpaired hA hm hcard x (by
        by_contra! h9; exact hxh (mem_filter.mpr ⟨mem_univ _, h9⟩))
  -- Helper: any v ∈ V7 ∩ (W \ high M) contradicts ∑_{w ∈ V7} td M w = 30!
  have hno_V7_in_W : ∀ W : B, W ⊆ Tight (remaining M A) 5 →
      (∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card) →
      ∀ v ∈ W, v ∉ high M → v ∈ V7 → False := by
    intro W hW hdeg2 v hvW hv_nh hvV7
    obtain ⟨h1, h2, Z12, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htdv, hZ12_c, _, hZ12, _, _⟩ :=
      nonhigh_mates hC h7 hc hA hm hcard hW hdeg2 hvW hv_nh
    have hnb_eq_O : nb (remaining M A) v = O := by
      apply eq_of_subset_of_card_le
      · intro w hw; by_contra hnot; exact hno_pair_V7 v hvV7 w (mem_sdiff.mpr ⟨mem_univ _, hnot⟩) (mem_sdiff.mp (mem_nb.mp hw)).1
      · rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) v, hO5]
        have h5 : E19SevenPairedAbsorption.PairDegree (remaining M A) v = 5 := (mem_filter.mp (hW hvW)).2
        rw [h5]
    have hZ12_sub : Z12 ⊆ V7 := fun z hz => mem_sdiff.mpr ⟨mem_univ _, fun hzO =>
      (hZ12 z hz).2.2.2.2.2.1 (hnb_eq_O.symm ▸ hzO)⟩
    have hv_nZ12 : v ∉ Z12 := fun h => (hZ12 v h).2.2.2.2.2.2.1 rfl
    have hsum_V7 : ∑ w ∈ V7, td M w = 30 := by
      have hO9 : ∑ w ∈ O, td M w = 9 := by
        dsimp [O]; rw [sum_insert hv9_nh, hv9]
        have hhi8 : ∑ w ∈ high M, td M w = 8 := by
          calc _ = ∑ _w ∈ high M, 2 := sum_congr rfl fun w hw => (hhi_prop w hw).1
            _ = 8 := by rw [sum_const, smul_eq_mul, hhi4]
        rw [hhi8]
      have htot := sum_td_all hC; rw [h13] at htot
      have hsp : ∑ w ∈ V7, td M w + ∑ w ∈ O, td M w = ∑ w : V, td M w := sum_sdiff (subset_univ O)
      omega
    let S3 := insert v Z12
    have hS3_sub : S3 ⊆ V7 := insert_subset_iff.mpr ⟨hvV7, hZ12_sub⟩
    have hS3_3 : S3.card = 3 := by dsimp [S3]; rw [card_insert_of_notMem hv_nZ12, hZ12_c]
    have hle29 : ∑ w ∈ V7, td M w ≤ 29 := by
      rw [← sum_sdiff hS3_sub]
      have h1 : ∑ w ∈ S3, td M w ≤ 9 := by
        calc _ ≤ ∑ _w ∈ S3, 3 := sum_le_sum fun w hw => by
                rcases mem_insert.mp hw with rfl | hwZ; exact htdv; exact (hZ12 w hwZ).2.2.2.1
          _ = 9 := by rw [sum_const, smul_eq_mul, hS3_3]
      have h2 : ∑ w ∈ V7 \ S3, td M w ≤ 20 := by
        calc _ ≤ ∑ _w ∈ V7 \ S3, 5 := sum_le_sum fun w _ => td_le_5 hC w
          _ = 5 * (V7 \ S3).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = 20 := by rw [card_sdiff_of_subset hS3_sub, hV7_card, hS3_3]
      omega
    omega
  -- PART 2: Prove ForestOn!
  have hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
    intro W hW hWne
    by_contra hno; push Not at hno
    have hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card :=
      fun x hx => by have := hno x hx; omega
    by_cases hWhigh : W ⊆ high M
    · have hWge3 : 3 ≤ W.card := card_ge_three_of_deg2 hWne hdeg2
      by_cases hW3 : W.card = 3
      · exact no_triangle_high hC h7 hc hA hm hcard hW hWhigh hdeg2 hW3
      · -- W.card = 4 -> W = high M!
        have hW_eq : W = high M := eq_of_subset_of_card_le hWhigh (by have := card_le_card hWhigh; omega)
        -- Every pair {x, y} with x ∈ high M, y ∈ O, x ≠ y lies in Pairs M!
        have hpair_O (x : V) (hx : x ∈ high M) (y : V) (hy : y ∈ O) (hxy : x ≠ y) : ({x, y} : B) ∈ Pairs M := by
          -- x has pd M x = 7 and td M x = 2, so x's 2 triples cover 4 verts of V7 and nb (Pairs M) x covers all remaining 7 verts of univ.erase x!
          let Tx := (Triples M).filter (x ∈ ·)
          have hdisj : (Tx : Set B).PairwiseDisjoint fun t => t.erase x := by
            intro t1 ht1 t2 ht2 h12
            rw [Function.onFun, disjoint_left]; intro w hw1 hw2
            have hsub : ({x, w} : B) ⊆ t1 ∩ t2 := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
              · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
            have hc' := (card_le_card hsub).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 h12)
            rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
          let Cov := Tx.biUnion fun t => t.erase x
          have hCov4 : Cov.card = 4 := by
            dsimp [Cov]; rw [card_biUnion hdisj]
            calc _ = ∑ _t ∈ Tx, 2 := sum_congr rfl fun t ht => by
                      rw [card_erase_of_mem (mem_filter.mp ht).2, h3_triples hC t (mem_filter.mp ht).1]
              _ = 4 := by rw [sum_const, smul_eq_mul, mul_comm]; change 2 * td M x = 4; rw [(hhi_prop x hx).1]
          have hnb7 : (nb (Pairs M) x).card = 7 := by
            rw [nb_card (E := Pairs M) (fun _ he => pair2 he) x]; exact (hhi_prop x hx).2
          have hdj : Disjoint Cov (nb (Pairs M) x) := disjoint_left.mpr fun w hwC hwP => by
            obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hwC
            have hp := mem_nb.mp hwP
            have hne : ({x, w} : B) ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t (mem_filter.mp ht).1; rw [h] at c1; omega
            have hsub : ({x, w} : B) ⊆ ({x, w} : B) ∩ t := by simp [insert_subset_iff, (mem_filter.mp ht).2, (mem_erase.mp hwt).2]
            have hc' := (card_le_card hsub).trans
              (Core.linear hC {x, w} (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp (mem_filter.mp ht).1).1) hne)
            rw [card_pair (mem_pair_ne hp)] at hc'; omega
          have hsub11 : Cov ∪ nb (Pairs M) x ⊆ (univ : B).erase x := union_subset
            (fun w hw => by obtain ⟨_, _, hwt⟩ := mem_biUnion.mp hw; exact mem_erase.mpr ⟨(mem_erase.mp hwt).1, mem_univ _⟩)
            (fun w hw => mem_erase.mpr ⟨(mem_pair_ne (mem_nb.mp hw)).symm, mem_univ _⟩)
          have heq11 : Cov ∪ nb (Pairs M) x = (univ : B).erase x :=
            eq_of_subset_of_card_le hsub11 (by rw [card_union_of_disjoint hdj, hCov4, hnb7, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin])
          have hy_nCov : y ∉ Cov := fun h => by
            obtain ⟨t, ht, hyt⟩ := mem_biUnion.mp h
            have hsub : ({x, y} : B) ⊆ t ∩ O :=
              insert_subset_iff.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp ht).2, mem_insert_of_mem hx⟩,
                singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hyt).2, hy⟩)⟩
            have hc' := (card_le_card hsub).trans (ht_O_le1 t (mem_filter.mp ht).1)
            rw [card_pair hxy] at hc'; omega
          have hy_in : y ∈ nb (Pairs M) x := (mem_union.mp (heq11.symm ▸ mem_erase.mpr ⟨hxy.symm, mem_univ y⟩)).resolve_left hy_nCov
          exact mem_nb.mp hy_in
        -- No triangle of hard edges in W (else 3 + 3 + 3 = 9 > 7)!
        have hF3 (x : V) (hx : x ∈ W) : ((univ : Finset I) \ used c A x).card = 3 := by
          have hrx : rd M A x = 5 := (mem_filter.mp (hW hx)).2
          have hxh := hWhigh hx
          have := (hhi_prop x hxh).1; have := (hhi_prop x hxh).2; have := rd_add_ac hA x
          have huc := used_card hc hA x
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hno_tri (a b c' : V) (ha : a ∈ W) (hb : b ∈ W) (hc' : c' ∈ W)
            (hab : ({a, b} : B) ∈ remaining M A) (hac : ({a, c'} : B) ∈ remaining M A)
            (hbc : ({b, c'} : B) ∈ remaining M A) : False := by
          have hdj (x y : V) (hrem : ({x, y} : B) ∈ remaining M A) :
              Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) := by
            rw [disjoint_left]; intro i h1 h2
            obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
            exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).elim (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).2
          have h9 : (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A c')).card = 9 := by
            rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj a c' hac, hdj b c' hbc⟩),
                card_union_of_disjoint (hdj a b hab), hF3 a ha, hF3 b hb, hF3 c' hc']
          have hle7 := card_le_univ (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A c'))
          rw [Fintype.card_fin] at hle7; omega
        -- Every h ∈ W has ∃! non-hard-neighbor h' ∈ W.erase h, with {h, h'} ∈ A.image Prod.fst, AND its OTHER absorbed edge is {h, v9}!
        have hkey (h : V) (hhW : h ∈ W) : ∃ i, (({h, v9} : B), i) ∈ A ∧ 4 ≤ rd M A v9 := by
          have h2 := hdeg2 h hhW
          obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (by omega : 1 < ((HardEdges M (remaining M A) 7).filter fun e => h ∈ e ∧ e ⊆ W).card)
          obtain ⟨he1H, hh1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hh2, he2W⟩ := mem_filter.mp he2
          obtain ⟨b1, hb1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hh1
          obtain ⟨b2, hb2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hh2
          have hb12 : b1 ≠ b2 := fun h' => h12 (he1_eq.trans (h' ▸ he2_eq.symm))
          have hb1W : b1 ∈ W := he1W (by rw [he1_eq]; simp)
          have hb2W : b2 ∈ W := he2W (by rw [he2_eq]; simp)
          have hrem1 : ({h, b1} : B) ∈ remaining M A := he1_eq ▸ (mem_filter.mp he1H).1
          have hrem2 : ({h, b2} : B) ∈ remaining M A := he2_eq ▸ (mem_filter.mp he2H).1
          -- Pick the unique 4th vertex d ∈ W \ {h, b1, b2}!
          have hsub3 : ({h, b1, b2} : B) ⊆ W := by simp [insert_subset_iff, hhW, hb1W, hb2W]
          have hcard3 : ({h, b1, b2} : B).card = 3 := by
            rw [card_insert_of_notMem (by simp [hb1.symm, hb2.symm]), card_pair hb12]
          obtain ⟨d, hd_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hsub3, hW_eq, hhi4, hcard3] : (W \ {h, b1, b2}).card = 1)
          have hd_m : d ∈ W \ {h, b1, b2} := hd_eq.symm ▸ mem_singleton_self d
          have hdW : d ∈ W := (mem_sdiff.mp hd_m).1
          have hdh : d ≠ h := fun h' => (mem_sdiff.mp hd_m).2 (by simp [h'])
          have hdb1 : d ≠ b1 := fun h' => (mem_sdiff.mp hd_m).2 (by simp [h'])
          have hdb2 : d ≠ b2 := fun h' => (mem_sdiff.mp hd_m).2 (by simp [h'])
          -- Since deg_W(b1) ≥ 2 and {b1, b2} ∉ rem (no triangle with h!), we MUST have {b1, d} ∈ rem!
          have hnot_b1b2 : ({b1, b2} : B) ∉ remaining M A := fun h' => hno_tri h b1 b2 hhW hb1W hb2W hrem1 hrem2 h'
          have hrem_b1d : ({b1, d} : B) ∈ remaining M A := by
            obtain ⟨u, huW, hu_nh, hu_nb1, hrem_u⟩ := second_hard_nb hb1W hdeg2 (v0 := h)
            have hu_nb2 : u ≠ b2 := fun h' => hnot_b1b2 (h' ▸ hrem_u)
            have hu_d : u ∈ W \ {h, b1, b2} := mem_sdiff.mpr ⟨huW, by simp [hu_nh, hu_nb1, hu_nb2]⟩
            rw [hd_eq] at hu_d; exact (mem_singleton.mp hu_d) ▸ hrem_u
          -- Therefore {h, d} ∉ rem (else triangle h-b1-d!), so {h, d} ∈ A.image Prod.fst!
          have hnot_hd : ({h, d} : B) ∉ remaining M A := fun h' => hno_tri h b1 d hhW hb1W hdW hrem1 h' hrem_b1d
          have hhdP : ({h, d} : B) ∈ Pairs M := hpair_O h (hWhigh hhW) d (mem_insert_of_mem (hWhigh hdW)) hdh.symm
          have hhd_img : ({h, d} : B) ∈ A.image Prod.fst := by
            by_contra hnot; exact hnot_hd (mem_sdiff.mpr ⟨hhdP, hnot⟩)
          obtain ⟨q1, hq1A, hq1_fst⟩ := mem_image.mp hhd_img
          have hq1_pair : (({h, d} : B), q1.2) ∈ A := by rcases q1 with ⟨e, i⟩; dsimp at hq1_fst ⊢; rwa [← hq1_fst]
          -- Show q1.2 ∈ used c A b1 (else recolor gives used h ∪ used d = univ, so F h, F b1, F d are 3 disjoint 3-sets in Fin 7)!
          have hq1_in_b1 : q1.2 ∈ used c A b1 := by
            by_contra hnot
            have hrec := recolor_no_common_free7 h7 hA hm (by rw [pair_comm]; exact hrem1) hq1_pair hnot
            have hdj_hd : Disjoint ((univ : Finset I) \ used c A h) ((univ : Finset I) \ used c A d) := by
              rw [disjoint_left]; intro i h1' h2'
              exact (mem_union.mp (hrec.symm ▸ mem_univ i)).elim (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').2
            have hdj_hb1 : Disjoint ((univ : Finset I) \ used c A h) ((univ : Finset I) \ used c A b1) := by
              rw [disjoint_left]; intro i h1' h2'
              obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem1
              exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).elim (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').2
            have hdj_db1 : Disjoint ((univ : Finset I) \ used c A d) ((univ : Finset I) \ used c A b1) := by
              rw [disjoint_left]; intro i h1' h2'
              obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem_b1d
              exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).elim (mem_sdiff.mp h2').2 (mem_sdiff.mp h1').2
            have h9 : (((univ : Finset I) \ used c A h) ∪ ((univ : Finset I) \ used c A d) ∪ ((univ : Finset I) \ used c A b1)).card = 9 := by
              rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_hb1, hdj_db1⟩),
                  card_union_of_disjoint hdj_hd, hF3 h hhW, hF3 d hdW, hF3 b1 hb1W]
            have hle7 := card_le_univ (((univ : Finset I) \ used c A h) ∪ ((univ : Finset I) \ used c A d) ∪ ((univ : Finset I) \ used c A b1))
            rw [Fintype.card_fin] at hle7; omega
          -- Extract h's SECOND absorbed edge q2 ∈ ai A h with q2 ≠ q1!
          have hach2 : ac A h = 2 := by
            have h5 : rd M A h = 5 := (mem_filter.mp (hW hhW)).2
            have := (hhi_prop h (hWhigh hhW)).2; have := rd_add_ac hA h; omega
          have hq1_ai : q1 ∈ ai A h := mem_filter.mpr ⟨hq1A, by rw [hq1_fst]; simp⟩
          obtain ⟨q2, hq2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hq1_ai]; change 0 < ac A h - 1; omega : 0 < ((ai A h).erase q1).card)
          have hq2_ne : q2 ≠ q1 := (mem_erase.mp hq2_er).1
          have hq2_ai : q2 ∈ ai A h := (mem_erase.mp hq2_er).2
          have hq2A : q2 ∈ A := (mem_filter.mp hq2_ai).1
          obtain ⟨z, hhz, hq2_eq⟩ := ends (pair2 (hA.1 q2 hq2A).1) (mem_filter.mp hq2_ai).2
          have hq2_pair : (({h, z} : B), q2.2) ∈ A := by rcases q2 with ⟨e, i⟩; dsimp at hq2_eq ⊢; rwa [← hq2_eq]
          have hq2_ne_c : q2.2 ≠ q1.2 := fun heq =>
            disjoint_left.mp ((hA.2 q2 hq2A q1 hq1A hq2_ne).2 heq) (mem_filter.mp hq2_ai).2 (mem_filter.mp hq1_ai).2
          -- Since F b1 ⊆ used h (card 3 inside card 4) and q1.2 ∈ used h \ F b1, we have q2.2 ∈ F b1 (so q2.2 ∉ used b1)!
          have hq2_nb1 : q2.2 ∉ used c A b1 := by
            have hFb1_sub : (univ : Finset I) \ used c A b1 ⊆ used c A h := fun i hi => by
              obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem1
              exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
            have h4h : (used c A h).card = 4 := by
              have h3 := hF3 h hhW; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h3; omega
            have heq_h : used c A h = insert q1.2 ((univ : Finset I) \ used c A b1) :=
              (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hq1_pair, by simp, rfl⟩), hFb1_sub⟩)
                (by change (used c A h).card ≤ _; rw [h4h, card_insert_of_notMem (by simp [hq1_in_b1]), hF3 b1 hb1W])).symm
            have hq2_uh : q2.2 ∈ used c A h := mem_union_right _ (mem_pc.mpr ⟨_, hq2_pair, by simp, rfl⟩)
            rw [heq_h] at hq2_uh
            exact (mem_sdiff.mp ((mem_insert.mp hq2_uh).resolve_left hq2_ne_c)).2
          have hrz4 : 4 ≤ rd M A z := by
            have hrb1 : rd M A b1 = 5 := (mem_filter.mp (hW hb1W)).2
            have := swap_rd_le7 h7 hA hm (by rw [pair_comm]; exact hrem1) hq2_pair hq2_nb1; omega
          -- Prove z = v9! (First z ∉ W, then z ∉ V7!)
          have hz_nW : z ∉ W := fun hzW => by
            have hzd : z ≠ d := fun h' => (hA.2 q2 hq2A q1 hq1A hq2_ne).1 (hq2_eq.trans (h' ▸ hq1_fst.symm))
            have hzb1 : z ≠ b1 := fun h' => (mem_sdiff.mp hrem1).2 (mem_image.mpr ⟨q2, hq2A, h' ▸ hq2_eq⟩)
            have hzb2 : z ≠ b2 := fun h' => (mem_sdiff.mp hrem2).2 (mem_image.mpr ⟨q2, hq2A, h' ▸ hq2_eq⟩)
            have hz_in : z ∈ W \ {h, b1, b2} := mem_sdiff.mpr ⟨hzW, by simp [hhz, hzb1, hzb2]⟩
            rw [hd_eq] at hz_in; exact hzd (mem_singleton.mp hz_in)
          have hz_nV7 : z ∉ V7 := fun hzV7 => by
            have hacz1 : ac A z = 1 := by
              have hpos : 1 ≤ ac A z := card_pos.mpr ⟨q2, mem_filter.mpr ⟨hq2A, by rw [hq2_eq]; simp⟩⟩
              have := hpd_V7 z hzV7; have := rd_add_ac hA z; omega
            have hpdz5 : pd M z = 5 := by have := hpd_V7 z hzV7; have := rd_add_ac hA z; omega
            have hnb_z : nb (Pairs M) z = O := eq_of_subset_of_card_le
              (fun w hw => by by_contra hnot; exact hno_pair_V7 z hzV7 w (mem_sdiff.mpr ⟨mem_univ _, hnot⟩) (mem_nb.mp hw))
              (by rw [nb_card (E := Pairs M) (fun _ he => pair2 he) z, hO5]; change 5 ≤ pd M z; omega)
            have hb1z_P : ({b1, z} : B) ∈ Pairs M := by
              rw [pair_comm]; exact mem_nb.mp (hnb_z.symm ▸ mem_insert_of_mem (hWhigh hb1W))
            have hb1z_rem : ({b1, z} : B) ∈ remaining M A := by
              refine mem_sdiff.mpr ⟨hb1z_P, fun himg => ?_⟩
              obtain ⟨q, hqA, hqf⟩ := mem_image.mp himg
              have hq_eq : q = q2 := card_le_one.mp (le_of_eq hacz1) q (mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩)
                q2 (mem_filter.mpr ⟨hq2A, by rw [hq2_eq]; simp⟩)
              have hb1_in : b1 ∈ ({h, z} : B) := by rw [← hq2_eq, ← hq_eq, hqf]; simp
              rcases mem_insert.mp hb1_in with h' | h'
              · exact hb1 h'
              · exact hz_nW (mem_singleton.mp h' ▸ hb1W)
            have hrec := recolor_no_common_free7 h7 hA hm (by rw [pair_comm]; exact hrem1) hq2_pair hq2_nb1
            have hFh_z : (univ : Finset I) \ used c A h ⊆ used c A z := fun i hi =>
              (mem_union.mp (hrec.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
            have hFb1_z : (univ : Finset I) \ used c A b1 ⊆ used c A z := fun i hi => by
              obtain ⟨heP, heN⟩ := mem_sdiff.mp hb1z_rem
              exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
            have hdj : Disjoint ((univ : Finset I) \ used c A h) ((univ : Finset I) \ used c A b1) := by
              rw [disjoint_left]; intro i h1' h2'
              obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem1
              exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).elim (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').2
            have huz6 : 6 ≤ (used c A z).card := by
              have := card_le_card (union_subset hFh_z hFb1_z)
              rw [card_union_of_disjoint hdj, hF3 h hhW, hF3 b1 hb1W] at this; exact this
            have := load_bound_nine hC h7 hc hA z; omega
          have hz_eq_v9 : z = v9 := by
            have hzO : z ∈ O := by by_contra hnot; exact hz_nV7 (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
            exact (mem_insert.mp hzO).resolve_right (fun h => hz_nW (hW_eq.symm ▸ h))
          exact ⟨q2.2, hz_eq_v9 ▸ hq2_pair, hz_eq_v9 ▸ hrz4⟩
        -- Now all 4 vertices h ∈ W have ({h, v9}, i_h) ∈ A -> ac A v9 ≥ 4, AND rd M A v9 ≥ 4 -> pd M v9 ≥ 8 > 7!
        choose f hf_mem hf_rd using fun (h : ↑W) => hkey h.1 h.2
        have hsub : univ.image (fun h : ↑W => (({h.1, v9} : B), f h)) ⊆ ai A v9 := fun q hq => by
          obtain ⟨h, _, rfl⟩ := mem_image.mp hq; exact mem_filter.mpr ⟨hf_mem h, by simp⟩
        have hinj : Function.Injective (fun h : ↑W => (({h.1, v9} : B), f h)) := fun h1 h2 heq => Subtype.ext <| by
          have hfst : ({h1.1, v9} : B) = ({h2.1, v9} : B) := congrArg Prod.fst heq
          have h1in : h1.1 ∈ ({h2.1, v9} : B) := hfst ▸ by simp
          exact (mem_insert.mp h1in).resolve_right (fun h => hv9_nh (mem_singleton.mp h ▸ hWhigh h1.2))
        have hac4 : 4 ≤ ac A v9 := by
          have h := card_le_card hsub
          rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hW_eq, hhi4] at h
        obtain ⟨u0, hu0⟩ := hWne
        have hrd4 := hf_rd ⟨u0, hu0⟩
        have := rd_add_ac hA v9; have := h7 v9; omega
    · -- ∃ v ∈ W \ high M!
      obtain ⟨v, hvW, hv_nh⟩ : ∃ v ∈ W, v ∉ high M := by by_contra! hall; exact hWhigh hall
      by_cases hvV7 : v ∈ V7
      · exact hno_V7_in_W W hW hdeg2 v hvW hv_nh hvV7
      · -- v = v9!
        have hv_eq : v = v9 := by
          have hvO : v ∈ O := by by_contra hnot; exact hvV7 (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          exact (mem_insert.mp hvO).resolve_right hv_nh
        rw [hv_eq] at hvW hv_nh
        obtain ⟨h1, h2, Z12, Z34, hh1W, hh2W, hh1h, hh2h, hh12, hv9h1, hv9h2, hrem1, hrem2, hnot12,
          _, _, _, _, hZ12_c, hZ34_c, hZ12, hZ34, hZinter⟩ :=
          nonhigh_mates hC h7 hc hA hm hcard hW hdeg2 hvW hv_nh
        -- Every z ∈ Z12 ∪ Z34 avoids V7 (else pd z = 5, ac z = 1, nb(Pairs) z = O -> {v9, z} ∈ rem, contradicting z ∉ nb v9)!
        have hnot_V7 (h : V) (hh : h ∈ high M) (z : V) (hz_pair : ∃ i, (({h, z} : B), i) ∈ A)
            (hrz4 : rd M A z ≥ 4) (hacz1 : ac A z ≥ 1) (hz_not_nb : z ∉ nb (remaining M A) v9) : z ∉ V7 := fun hzV7 => by
          obtain ⟨i, hi⟩ := hz_pair
          have hacz_eq1 : ac A z = 1 := by have := hpd_V7 z hzV7; have := rd_add_ac hA z; omega
          have hpdz5 : pd M z = 5 := by have := hpd_V7 z hzV7; have := rd_add_ac hA z; omega
          have hnb_z : nb (Pairs M) z = O := eq_of_subset_of_card_le
            (fun w hw => by by_contra hnot; exact hno_pair_V7 z hzV7 w (mem_sdiff.mpr ⟨mem_univ _, hnot⟩) (mem_nb.mp hw))
            (by rw [nb_card (E := Pairs M) (fun _ he => pair2 he) z, hO5]; change 5 ≤ pd M z; omega)
          have hv9z_P : ({v9, z} : B) ∈ Pairs M := by
            rw [pair_comm]; exact mem_nb.mp (hnb_z.symm ▸ mem_insert_self _ _)
          have hv9z_rem : ({v9, z} : B) ∈ remaining M A := by
            refine mem_sdiff.mpr ⟨hv9z_P, fun himg => ?_⟩
            obtain ⟨q, hqA, hqf⟩ := mem_image.mp himg
            have hq_eq : q = ({h, z}, i) := card_le_one.mp (le_of_eq hacz_eq1) q (mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩)
              ({h, z}, i) (mem_filter.mpr ⟨hi, by simp⟩)
            have hq_fst : q.1 = {h, z} := congrArg Prod.fst hq_eq
            have hv9_in : v9 ∈ ({h, z} : B) := by rw [← hq_fst, hqf]; simp
            rcases mem_insert.mp hv9_in with h' | h'
            · exact hv9_nh (h' ▸ hh)
            · exact (mem_sdiff.mp hzV7).2 (mem_singleton.mp h' ▸ mem_insert_self _ _)
          exact hz_not_nb (mem_nb.mpr hv9z_rem)
        have hZ12_sub : Z12 ⊆ ((high M).erase h1).erase h2 := fun z hz => by
          have hz_nV7 := hnot_V7 h1 hh1h z (hZ12 z hz).1 (hZ12 z hz).2.1 (hZ12 z hz).2.2.1 (hZ12 z hz).2.2.2.2.2.1
          have hzO : z ∈ O := by by_contra hnot; exact hz_nV7 (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          have hzh : z ∈ high M := (mem_insert.mp hzO).resolve_left (hZ12 z hz).2.2.2.2.2.2.1
          exact mem_erase.mpr ⟨(hZ12 z hz).2.2.2.2.2.2.2.2, mem_erase.mpr ⟨(hZ12 z hz).2.2.2.2.2.2.2.1, hzh⟩⟩
        have hZ34_sub : Z34 ⊆ ((high M).erase h1).erase h2 := fun z hz => by
          have hz_nV7 := hnot_V7 h2 hh2h z (hZ34 z hz).1 (hZ34 z hz).2.1 (hZ34 z hz).2.2.1 (hZ34 z hz).2.2.2.2.2.1
          have hzO : z ∈ O := by by_contra hnot; exact hz_nV7 (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          have hzh : z ∈ high M := (mem_insert.mp hzO).resolve_left (hZ34 z hz).2.2.2.2.2.2.1
          exact mem_erase.mpr ⟨(hZ34 z hz).2.2.2.2.2.2.2.2, mem_erase.mpr ⟨(hZ34 z hz).2.2.2.2.2.2.2.1, hzh⟩⟩
        have her2 : (((high M).erase h1).erase h2).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, hh2h⟩), card_erase_of_mem hh1h, hhi4]
        have hZ12_eq : Z12 = ((high M).erase h1).erase h2 := eq_of_subset_of_card_le hZ12_sub (by rw [her2, hZ12_c])
        have hZ34_eq : Z34 = ((high M).erase h1).erase h2 := eq_of_subset_of_card_le hZ34_sub (by rw [her2, hZ34_c])
        -- Pick h1's 2nd hard neighbor u ∈ W \ {v9}: u ∉ O (not v9, not h1, not h2, not in Z12 ∩ Z34 since rd = 4!), so u ∈ V7!
        obtain ⟨u, huW, hu_nv9, hu_nh1, hrem_u⟩ := second_hard_nb hh1W hdeg2 (v0 := v9)
        have hu_nh2 : u ≠ h2 := fun h => hnot12 (h ▸ hrem_u)
        have hu_nh : u ∉ high M := fun huh => by
          have hu_in : u ∈ Z12 ∩ Z34 := by rw [hZ12_eq, hZ34_eq, inter_self]; exact mem_erase.mpr ⟨hu_nh2, mem_erase.mpr ⟨hu_nh1, huh⟩⟩
          have h4 := (hZinter u hu_in).2
          have h5 : rd M A u = 5 := (mem_filter.mp (hW huW)).2; omega
        have huV7 : u ∈ V7 := mem_sdiff.mpr ⟨mem_univ _, fun huO => (mem_insert.mp huO).elim hu_nv9 hu_nh⟩
        exact hno_V7_in_W W hW hdeg2 u huW hu_nh huV7
  exact cert_of_deg5_forest hc hA hdeg5 hforest

/-- Main theorem closing H2.R1.H2.R1.H1. -/
theorem solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro L M hC _ h7 _ h13 h14
  change 13 ≤ (Triples M).card at h13
  change (Triples M).card ≤ 14 at h14
  change ∀ v, pd M v ≤ 7 at h7
  by_cases heq14 : (Triples M).card = 14
  · exact certificate_of_14 hC h7 heq14
  · have heq13 : (Triples M).card = 13 := by omega
    obtain ⟨v9, hv9⟩ := td_v9_eq1 hC
    obtain ⟨hv9_nh, _, hhi_lin, hbound, _⟩ := high_bound_and_exact hC h7 v9 hv9
    have hhi_le4 : (high M).card ≤ 4 := by
      have hle5 : (high M).card ≤ 5 := by omega
      by_contra! hgt4
      have h5 : (high M).card = 5 := by omega
      have hO : (insert v9 (high M)).card = 6 := by rw [card_insert_of_notMem hv9_nh, h5]
      have hR : ((univ : B) \ insert v9 (high M)).card = 6 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hO]
      rw [hR, heq13, h5] at hbound
      have h62 : (6 : ℕ).choose 2 = 15 := by decide
      omega
    by_cases hhi4 : (high M).card = 4
    · exact certificate_of_13_hi4 hC h7 heq13 hhi4
    · exact certificate_of_13_hi3 hC h7 heq13 (by omega)

end E19T1314Cert

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 :=
  E19T1314Cert.solution
