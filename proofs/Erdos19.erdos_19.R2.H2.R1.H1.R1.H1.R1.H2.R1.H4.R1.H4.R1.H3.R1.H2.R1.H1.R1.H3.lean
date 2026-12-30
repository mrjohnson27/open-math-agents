import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1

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


namespace E19SixPalette
open Finset
open scoped Classical
private def FanoIn (K : Finset (Finset (Fin 12))) : Prop :=
  ∃ F ⊆ K, F.card = 7 ∧ (F.biUnion id).card = 7 ∧ ∀ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card = 3
private def NineHighTd (K : Finset (Finset (Fin 12))) : Prop :=
  ∃ H ⊆ K, (K \ H).card ≤ 2 ∧ (H.biUnion id).card = 9 ∧ ∀ v ∈ H.biUnion id, 3 ≤ (H.filter (v ∈ ·)).card
private def OneEleven (K : Finset (Finset (Fin 12))) : Prop :=
  K.card = 12 ∧ ∃ t ∈ K, ∀ u ∈ K.erase t, (t ∩ u).Nonempty
end E19SixPalette

/-! Close the three Tutte-6 violator families (NineHighTd, FanoIn, OneEleven) using
the paired seven-coloring from E19SevenPalette and optimal pair absorption from
E19SevenPairedAbsorption, then assemble OMA.solution for H2.R1.H1. -/

namespace E19SevenViolators

open Finset
open scoped Classical

open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples
  Core.full Core.degreeNine Core.noFive Compatible Compatible.mk Absorbed Seed Seed.mk
  MatchCertificate Load HardEdges Tight ForestOn
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

open E19SevenPairedAbsorption

private lemma rd_add_ac {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
    rd M A x + ac A x = pd M x := residual_split hA x

private lemma td_v9_le1 {L M : S} (hC : Core L M) : ∃ v9 : V, td M v9 = 1 := by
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

private lemma h3_triples {L M : S} (hC : Core L M) : ∀ a ∈ Triples M, a.card = 3 := fun a ha => by
  have hge := (mem_filter.mp ha).2
  have hle := Core.maxSize hC a (Core.subset hC (mem_filter.mp ha).1)
  omega

private lemma hlin_triples {L M : S} (hC : Core L M) : Linear (Triples M) := fun a ha b hb =>
  Core.linear hC a (Core.subset hC (mem_filter.mp ha).1) b (Core.subset hC (mem_filter.mp hb).1)

private lemma sum_td_all {L M : S} (hC : Core L M) : ∑ v : V, td M v = 3 * (Triples M).card := by
  have h1 : ∑ v : V, td M v = ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card := by
    simp only [td, card_filter]; rw [Finset.sum_comm]
  rw [h1]
  calc ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card
      = ∑ _a ∈ Triples M, 3 := sum_congr rfl fun a ha => by
          have : univ.filter (fun v : V => v ∈ a) = a := by ext v; simp
          rw [this, h3_triples hC a ha]
    _ = 3 * (Triples M).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Swap optimality for k = 7: if `{x, y} ∈ remaining M A`, `({y, z}, i) ∈ A`, `i ∉ used c A x`,
then `rd M A x ≤ rd M A z + 1`. -/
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

/-- Recolor-and-Add lemma for k = 7: if `{x, y} ∈ remaining M A`, `({y, z}, i) ∈ A`,
and `i ∉ used c A x`, then `used c A y ∪ used c A z = univ`. -/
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
  have hxy : x ≠ y := mem_pair_ne heP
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

/-- Case 2B: NineHighTd (Triples M) forces (high M).card ≤ 1, closing via certificate_of_paired_seven_one_high. -/
theorem certificate_of_nine_high_td {L M : S} (hC : Core L M) (h7 : ∀ v, pd M v ≤ 7)
    (h12 : (Triples M).card ≤ 12) (h9 : E19SixPalette.NineHighTd (Triples M)) : MatchCertificate M := by
  obtain ⟨H, hHT, hTH_le2, hV9_card, htdH3⟩ := h9
  let V9 := H.biUnion id
  let O := (univ : B) \ V9
  have hO3 : O.card = 3 := by
    dsimp [O]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; dsimp [V9]; omega
  have hhigh_sub : high M ⊆ O := fun x hx => by
    have h9x := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨mem_univ _, fun hxV => ?_⟩
    have htd3 : 3 ≤ td M x := (htdH3 x hxV).trans (card_le_card (filter_subset_filter _ hHT))
    have hdb := d_bound hC x
    omega
  -- Sum of td M over O equals ∑_{t ∈ Triples M \ H} (t ∩ O).card!
  have hsum_O : ∑ x ∈ O, td M x = ∑ t ∈ Triples M \ H, (t ∩ O).card := by
    have h1 : ∑ x ∈ O, td M x = ∑ t ∈ Triples M, (t ∩ O).card := by
      simp only [td, card_filter]; rw [Finset.sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← card_filter]; congr 1; ext x; simp [and_comm]
    rw [h1, ← sum_sdiff hHT]
    have hzero : ∑ t ∈ H, (t ∩ O).card = 0 := sum_eq_zero fun t ht => card_eq_zero.mpr <| by
      apply eq_empty_iff_forall_notMem.mpr; intro x hx
      exact (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_biUnion.mpr ⟨t, ht, (mem_inter.mp hx).1⟩)
    rw [hzero, add_zero]
  -- For ≤ 2 linear triples in Triples M \ H, ∑_{t ∈ Triples M \ H} (t ∩ O).card ≤ 4!
  have hsum_le4 : ∑ t ∈ Triples M \ H, (t ∩ O).card ≤ 4 := by
    have hcard_le3 (t : B) (ht : t ∈ Triples M \ H) : (t ∩ O).card ≤ 3 :=
      (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC t (mem_sdiff.mp ht).1))
    by_cases h2 : (Triples M \ H).card = 2
    · obtain ⟨t1, t2, h12', heq⟩ := card_eq_two.mp h2
      rw [heq, sum_pair h12']
      have ht1 : t1 ∈ Triples M := (mem_sdiff.mp (heq.symm ▸ by simp : t1 ∈ Triples M \ H)).1
      have ht2 : t2 ∈ Triples M := (mem_sdiff.mp (heq.symm ▸ by simp : t2 ∈ Triples M \ H)).1
      have h1 := hcard_le3 t1 (by rw [heq]; simp)
      have h2' := hcard_le3 t2 (by rw [heq]; simp)
      by_contra! hge5
      have hi : (t1 ∩ t2).card ≤ 1 := hlin_triples hC t1 ht1 t2 ht2 h12'
      have hun := card_union_add_card_inter (t1 ∩ O) (t2 ∩ O)
      have hle3 : ((t1 ∩ O) ∪ (t2 ∩ O)).card ≤ 3 := (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (le_of_eq hO3)
      have hsub : (t1 ∩ O) ∩ (t2 ∩ O) ⊆ t1 ∩ t2 := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩
      have hi' := (card_le_card hsub).trans hi
      omega
    · have hle1 : (Triples M \ H).card ≤ 1 := by omega
      calc ∑ t ∈ Triples M \ H, (t ∩ O).card
          ≤ ∑ _t ∈ Triples M \ H, 3 := sum_le_sum hcard_le3
        _ = 3 * (Triples M \ H).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 4 := by omega
  have hone : (high M).card ≤ 1 := by
    by_contra! hge2
    have hsum_ge : 3 + (high M).card ≤ ∑ x ∈ O, td M x := by
      rw [← sum_sdiff hhigh_sub]
      have hhi : 2 * (high M).card ≤ ∑ x ∈ high M, td M x := by
        calc 2 * (high M).card = ∑ _x ∈ high M, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ high M, td M x := sum_le_sum fun x hx => by
                have := (mem_filter.mp hx).2; have := h7 x; omega
      have hlo : (O \ high M).card ≤ ∑ x ∈ O \ high M, td M x := by
        calc (O \ high M).card = ∑ _x ∈ O \ high M, 1 := by simp
          _ ≤ ∑ x ∈ O \ high M, td M x := sum_le_sum fun x _ => td_pos_of_full hC x
      have hsd := card_sdiff_add_card_eq_card hhigh_sub
      omega
    omega
  have hfull12 : (Triples M).card = 12 → ((Triples M).biUnion id).card = 12 := fun _ => by
    have htr : Triples M = Triples L := Core.triples hC; rw [htr]; exact Core.full hC
  obtain ⟨c, hc, hpaired⟩ := E19SevenPalette.seven_coloring (Triples M) h12 hfull12 (h3_triples hC) (hlin_triples hC)
  obtain ⟨N, hN⟩ := E19SevenPairedAbsorption.certificate_of_paired_seven_one_high hC h7 hone c hc hpaired
  exact ⟨7, by decide, c, N, hc, hN⟩

set_option maxHeartbeats 1600000 in
/-- Case 2A: FanoIn (Triples M) yields a MatchCertificate via k = 7 paired coloring. -/
theorem certificate_of_fano {L M : S} (hC : Core L M) (h7 : ∀ v, pd M v ≤ 7)
    (h12 : (Triples M).card ≤ 12) (hfano : E19SixPalette.FanoIn (Triples M)) : MatchCertificate M := by
  obtain ⟨F, hFT, hF7, hVF7, htdF3⟩ := hfano
  let VF := F.biUnion id
  let O := (univ : B) \ VF
  have hO5 : O.card = 5 := by
    dsimp [O]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; dsimp [VF]; omega
  -- Every pair of distinct vertices in VF is covered by a Fano line in F!
  have hfano_cov {u v : V} (hu : u ∈ VF) (hv : v ∈ VF) (huv : u ≠ v) :
      ∃ t ∈ F, u ∈ t ∧ v ∈ t := by
    let st := F.filter (u ∈ ·)
    have hst3 : st.card = 3 := htdF3 u hu
    have hdisj : (st : Set B).PairwiseDisjoint fun t => t.erase u := by
      intro t1 ht1 t2 ht2 h12'
      rw [Function.onFun, disjoint_left]; intro w hw1 hw2
      have hwne := (mem_erase.mp hw1).1
      have hsub : ({u, w} : B) ⊆ t1 ∩ t2 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
      have hc := (card_le_card hsub).trans (hlin_triples hC t1 (hFT (mem_filter.mp ht1).1) t2 (hFT (mem_filter.mp ht2).1) h12')
      rw [card_pair hwne.symm] at hc; omega
    have hsub : st.biUnion (fun t => t.erase u) ⊆ VF.erase u := by
      intro w hw; obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwt).1, mem_biUnion.mpr ⟨t, (mem_filter.mp ht).1, (mem_erase.mp hwt).2⟩⟩
    have hcard6 : (st.biUnion fun t => t.erase u).card = 6 := by
      rw [card_biUnion hdisj]
      calc ∑ t ∈ st, (t.erase u).card
          = ∑ _t ∈ st, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2, h3_triples hC t (hFT (mem_filter.mp ht).1)]
        _ = 6 := by rw [sum_const, smul_eq_mul, hst3]
    have heq : st.biUnion (fun t => t.erase u) = VF.erase u :=
      eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu, hVF7, hcard6])
    have hv_in : v ∈ st.biUnion (fun t => t.erase u) := heq.symm ▸ mem_erase.mpr ⟨huv.symm, hv⟩
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv_in
    exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2, (mem_erase.mp hvt).2⟩
  -- Consequence 1: NO pair of Pairs M lies inside VF!
  have hno_pair_VF {u v : V} (hu : u ∈ VF) (hv : v ∈ VF) : ({u, v} : B) ∉ Pairs M := by
    intro hp
    have huv := mem_pair_ne hp
    obtain ⟨t, htF, hut, hvt⟩ := hfano_cov hu hv huv
    have hne : ({u, v} : B) ≠ t := fun h => by
      have c1 := pair2 hp; have c2 := h3_triples hC t (hFT htF); rw [h] at c1; omega
    have hsub : ({u, v} : B) ⊆ ({u, v} : B) ∩ t := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl; exact mem_inter.mpr ⟨by simp, hut⟩; exact mem_inter.mpr ⟨by simp, hvt⟩
    have hc := (card_le_card hsub).trans
      (Core.linear hC {u, v} (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp (hFT htF)).1) hne)
    rw [card_pair huv] at hc; omega
  -- Consequence 2: every triple outside F meets VF in ≤ 1 vertex (hence meets O in ≥ 2 vertices)!
  have hout_VF_le1 {t : B} (ht : t ∈ Triples M \ F) : (t ∩ VF).card ≤ 1 := by
    by_contra! hgt1
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt1
    obtain ⟨f, hfF, huf, hvf⟩ := hfano_cov (mem_inter.mp hu).2 (mem_inter.mp hv).2 huv
    have hne : t ≠ f := fun h => (mem_sdiff.mp ht).2 (h ▸ hfF)
    have hsub : ({u, v} : B) ⊆ t ∩ f := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_inter.mp hu).1, huf⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hv).1, hvf⟩
    have hc := (card_le_card hsub).trans (hlin_triples hC t (mem_sdiff.mp ht).1 f (hFT hfF) hne)
    rw [card_pair huv] at hc; omega
  have hout_O_ge2 {t : B} (ht : t ∈ Triples M \ F) : 2 ≤ (t ∩ O).card := by
    have hsp := card_sdiff_add_card_inter t VF
    have heq : t \ VF = t ∩ O := by ext x; simp [O]
    rw [heq, h3_triples hC t (mem_sdiff.mp ht).1] at hsp
    have := hout_VF_le1 ht; omega
  -- Consequence 3: every v ∈ VF has td M v ≥ 3, pd M v ≤ 5, v ∉ high M!
  have hVF_td (v : V) (hv : v ∈ VF) : 3 ≤ td M v :=
    (le_of_eq (htdF3 v hv).symm).trans (card_le_card (filter_subset_filter _ hFT))
  have hVF_pd (v : V) (hv : v ∈ VF) : pd M v ≤ 5 := by
    have := hVF_td v hv; have := d_bound hC v; omega
  have hVF_not_high (v : V) (hv : v ∈ VF) : v ∉ high M := fun h => by
    have := (mem_filter.mp h).2; have := hVF_td v hv; have := d_bound hC v; omega
  -- Consequence 4: v9 ∈ O, v9 ∉ high M, so high M ⊆ O.erase v9 (card 4)!
  obtain ⟨v9, hv9_td1⟩ := td_v9_le1 hC
  have hv9O : v9 ∈ O := mem_sdiff.mpr ⟨mem_univ _, fun hv => by have := hVF_td v9 hv; omega⟩
  have hv9_not_high : v9 ∉ high M := fun h => by have := (mem_filter.mp h).2; have := h7 v9; omega
  have hhigh_sub : high M ⊆ O.erase v9 := fun x hx =>
    mem_erase.mpr ⟨fun h => hv9_not_high (h ▸ hx), mem_sdiff.mpr ⟨mem_univ _, fun hv => hVF_not_high x hv hx⟩⟩
  have hhigh_le4 : (high M).card ≤ 4 :=
    (card_le_card hhigh_sub).trans (by rw [card_erase_of_mem hv9O, hO5])
  -- Get paired 7-coloring c and optimal absorption A!
  have hfull12 : (Triples M).card = 12 → ((Triples M).biUnion id).card = 12 := fun _ => by
    have htr : Triples M = Triples L := Core.triples hC; rw [htr]; exact Core.full hC
  obtain ⟨c, hc, hpaired⟩ := E19SevenPalette.seven_coloring (Triples M) h12 hfull12 (h3_triples hC) (hlin_triples hC)
  obtain ⟨A, hA, hm, hcard⟩ := best c
  -- Every two Fano lines intersect, so c is bijective on F!
  have hfano_meet {t1 t2 : B} (h1 : t1 ∈ F) (h2 : t2 ∈ F) : (t1 ∩ t2).Nonempty := by
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hdisj
    -- Every vertex of t1 meets t2 in 3 Fano lines — count! Or simpler: 3 + 3 = 6 ≤ 7, so ∃ w ∈ VF \ (t1 ∪ t2),
    -- and w has 3 Fano lines covering all 6 vertices of t1 ∪ t2, while t1's 3 vertices each have 2 other lines = 6 > 4...
    -- Even simpler: pick u ∈ t1; u has 3 Fano lines covering VF, and by hfano_cov, for each v ∈ t2 (3 vertices),
    -- there is a Fano line through {u, v}. By linearity those 3 lines are distinct from each other (since t2 ≠ line through u),
    -- and distinct from t1 (since u ∈ t1 and t1 ∩ t2 = ∅)! That gives 4 Fano lines through u, contradicting td_F u = 3!
    obtain ⟨u, hut1⟩ := card_pos.mp (by rw [h3_triples hC t1 (hFT h1)]; decide : 0 < t1.card)
    have huVF : u ∈ VF := mem_biUnion.mpr ⟨t1, h1, hut1⟩
    have hex (v : ↑t2) : ∃ f ∈ (F.filter (u ∈ ·)).erase t1, v.1 ∈ f := by
      have hvVF : v.1 ∈ VF := mem_biUnion.mpr ⟨t2, h2, v.2⟩
      have huv : u ≠ v.1 := fun h => disjoint_left.mp hdisj hut1 (h ▸ v.2)
      obtain ⟨f, hfF, huf, hvf⟩ := hfano_cov huVF hvVF huv
      have hft1 : f ≠ t1 := fun h => disjoint_left.mp hdisj (h ▸ hvf) v.2
      exact ⟨f, mem_erase.mpr ⟨hft1, mem_filter.mpr ⟨hfF, huf⟩⟩, hvf⟩
    choose g hg1 hg2 using hex
    have hinj : Function.Injective g := by
      intro v1 v2 heq; apply Subtype.ext; by_contra hne
      have hgt2 : g v1 ≠ t2 := fun h => disjoint_left.mp hdisj hut1 (h ▸ (mem_filter.mp (mem_erase.mp (hg1 v1)).2).2)
      have hsub : ({v1.1, v2.1} : B) ⊆ g v1 ∩ t2 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨hg2 v1, v1.2⟩
        · exact mem_inter.mpr ⟨heq ▸ hg2 v2, v2.2⟩
      have hc' := (card_le_card hsub).trans (hlin_triples hC (g v1) (hFT (mem_filter.mp (mem_erase.mp (hg1 v1)).2).1) t2 (hFT h2) hgt2)
      rw [card_pair hne] at hc'; omega
    have hle : t2.card ≤ ((F.filter (u ∈ ·)).erase t1).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (fun v : ↑t2 => (⟨g v, hg1 v⟩ : ↑((F.filter (u ∈ ·)).erase t1)))
        (fun v1 v2 h => hinj (congrArg Subtype.val h))
    rw [card_erase_of_mem (mem_filter.mpr ⟨h1, hut1⟩), htdF3 u huVF, h3_triples hC t2 (hFT h2)] at hle
    omega
  have hc_F_inj : Set.InjOn c ((Triples M).attach.filter fun T => T.1 ∈ F) := fun T1 hT1 T2 hT2 heq => by
    by_contra hne
    exact hc T1 T2 hne (hfano_meet (mem_filter.mp hT1).2 (mem_filter.mp hT2).2) heq
  have hc_F_surj : ∀ i : I, ∃ T : ↑(Triples M), T.1 ∈ F ∧ c T = i := by
    let Fa := (Triples M).attach.filter fun T => T.1 ∈ F
    have hFa7 : Fa.card = 7 := by
      rw [← hF7]
      refine card_bij (fun T _ => T.1) (fun T hT => (mem_filter.mp hT).2) (fun _ _ _ _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, hFT ht⟩, mem_filter.mpr ⟨mem_attach _ _, ht⟩, rfl⟩)
    have himg : Fa.image c = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injOn hc_F_inj, hFa7, card_univ, Fintype.card_fin])
    intro i
    obtain ⟨T, hT, hTi⟩ := mem_image.mp (himg.symm ▸ mem_univ i)
    exact ⟨T, (mem_filter.mp hT).2, hTi⟩
  -- Helper: when |high M| = 4, Triples M \ F has EXACTLY 4 triples: 1 inside O (tO) and 3 with |t ∩ O| = 2!
  have hfour_out (hhi4 : (high M).card = 4) :
      (Triples M \ F).card = 4 ∧ ∃ tO ∈ Triples M \ F, tO ⊆ O ∧
      ∀ t ∈ (Triples M \ F).erase tO, (t ∩ O).card = 2 ∧ (t ∩ VF).card = 1 := by
    have hhi_eq : high M = O.erase v9 := eq_of_subset_of_card_le hhigh_sub (by rw [card_erase_of_mem hv9O, hO5, hhi4])
    have hsumO : ∑ v ∈ O, td M v = 9 := by
      rw [← add_sum_erase O (td M) hv9O, hv9_td1, ← hhi_eq]
      have h2 : ∑ v ∈ high M, td M v = 8 := by
        calc ∑ v ∈ high M, td M v
            = ∑ _v ∈ high M, 2 := sum_congr rfl fun v hv => by
                have := (mem_filter.mp hv).2; have := h7 v; have := d_bound hC v; omega
          _ = 8 := by rw [sum_const, smul_eq_mul, hhi4]
      omega
    have hsum_out : ∑ t ∈ Triples M \ F, (t ∩ O).card = 9 := by
      rw [← hsumO]
      have h1 : ∑ v ∈ O, td M v = ∑ t ∈ Triples M, (t ∩ O).card := by
        simp only [td, card_filter]; rw [Finset.sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← card_filter]; congr 1; ext v; simp [and_comm]
      rw [h1, ← sum_sdiff hFT]
      have hz : ∑ t ∈ F, (t ∩ O).card = 0 := sum_eq_zero fun t ht => card_eq_zero.mpr <|
        eq_empty_iff_forall_notMem.mpr fun x hx =>
          (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_biUnion.mpr ⟨t, ht, (mem_inter.mp hx).1⟩)
      rw [hz, add_zero]
    let A3 := (Triples M \ F).filter fun t => (t ∩ O).card = 3
    let A2 := (Triples M \ F).filter fun t => (t ∩ O).card = 2
    have hpart : Triples M \ F = A3 ∪ A2 := by
      ext t; simp only [A3, A2, mem_union, mem_filter]
      constructor
      · intro ht
        have hge2 := hout_O_ge2 ht
        have hle3 : (t ∩ O).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC t (mem_sdiff.mp ht).1))
        by_cases h3' : (t ∩ O).card = 3; exact Or.inl ⟨ht, h3'⟩; exact Or.inr ⟨ht, by omega⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hdisj : Disjoint A3 A2 := disjoint_left.mpr fun t h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsum_ab : 3 * A3.card + 2 * A2.card = 9 := by
      rw [hpart, sum_union hdisj] at hsum_out
      have h3s : ∑ t ∈ A3, (t ∩ O).card = 3 * A3.card := by
        calc _ = ∑ _t ∈ A3, 3 := sum_congr rfl fun t ht => (mem_filter.mp ht).2
          _ = 3 * A3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2s : ∑ t ∈ A2, (t ∩ O).card = 2 * A2.card := by
        calc _ = ∑ _t ∈ A2, 2 := sum_congr rfl fun t ht => (mem_filter.mp ht).2
          _ = 2 * A2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    -- At most 2 linear triples can lie inside the 5-set O (3 pairs each → 3 triples need 9 pairs, leaving 1 edge in K_5,
    -- or simpler: any 2 triples inside O share a vertex x and cover all 5 vertices of O, leaving K_{2,2} which has no triangle)!
    have hA3_le2 : A3.card ≤ 2 := by
      by_contra! hge3
      obtain ⟨t1, ht1, t2, ht2, h12'⟩ := one_lt_card.mp (by omega : 1 < A3.card)
      obtain ⟨t3, ht3⟩ := card_pos.mp (by
        have hle := card_le_card (show ({t1, t2} : S) ⊆ A3 by simp [insert_subset_iff, ht1, ht2])
        rw [card_pair h12'] at hle
        have := card_sdiff_add_card_eq_card (show ({t1, t2} : S) ⊆ A3 by simp [insert_subset_iff, ht1, ht2])
        rw [card_pair h12'] at this; omega : 0 < (A3 \ {t1, t2}).card)
      have ht3A := (mem_sdiff.mp ht3).1
      have h31 : t3 ≠ t1 := fun h => (mem_sdiff.mp ht3).2 (by simp [h])
      have h32 : t3 ≠ t2 := fun h => (mem_sdiff.mp ht3).2 (by simp [h])
      have hsubO (t : B) (ht : t ∈ A3) : t ⊆ O := by
        have heq : t ∩ O = t := eq_of_subset_of_card_le inter_subset_left
          (by rw [(mem_filter.mp ht).2, h3_triples hC t (mem_sdiff.mp (mem_filter.mp ht).1).1])
        intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
      -- Count pairs in t1, t2, t3 (pairwise disjoint 3-sets of pairs inside O.powersetCard 2 of size 10):
      -- Actually even simpler: t1, t2, t3 are 3-subsets of 5-set O, so |t1 ∩ t2| = 1, |t1 ∩ t3| = 1, |t2 ∩ t3| = 1!
      have hmeet1 (a b : B) (ha : a ∈ A3) (hb : b ∈ A3) (hab : a ≠ b) : (a ∩ b).card = 1 := by
        have hle := hlin_triples hC a (mem_sdiff.mp (mem_filter.mp ha).1).1 b (mem_sdiff.mp (mem_filter.mp hb).1).1 hab
        have hun := card_union_add_card_inter a b
        have hu5 : (a ∪ b).card ≤ 5 := (card_le_card (union_subset (hsubO a ha) (hsubO b hb))).trans (le_of_eq hO5)
        rw [h3_triples hC a (mem_sdiff.mp (mem_filter.mp ha).1).1, h3_triples hC b (mem_sdiff.mp (mem_filter.mp hb).1).1] at hun
        omega
      -- Every vertex of O has deg ≤ 2 in {t1, t2, t3} (since 2*deg ≤ 5 - 1 = 4!), so total pairs = 3+3+3 = 9 ≤ 10,
      -- wait: check t1 ∪ t2 = O! Since |t1 ∪ t2| = 3 + 3 - 1 = 5 = |O|, t1 ∪ t2 = O!
      -- Let {x} = t1 ∩ t2. Then t3 cannot contain x (else |t3 ∩ t1| = 1, |t3 ∩ t2| = 1 → t3 ⊆ {x} since t1 ∪ t2 = O, impossible!).
      -- Wait: if x ∉ t3, then t3 ⊆ (t1 \ {x}) ∪ (t2 \ {x}) (size 4), so |t3 ∩ (t1\{x})| + |t3 ∩ (t2\{x})| = 3,
      -- forcing one of |t3 ∩ t1|, |t3 ∩ t2| to be ≥ 2, CONTRADICTION!
      have hu_eq : t1 ∪ t2 = O := eq_of_subset_of_card_le (union_subset (hsubO t1 ht1) (hsubO t2 ht2)) (by
        have hun := card_union_add_card_inter t1 t2
        rw [h3_triples hC t1 (mem_sdiff.mp (mem_filter.mp ht1).1).1,
            h3_triples hC t2 (mem_sdiff.mp (mem_filter.mp ht2).1).1, hmeet1 t1 t2 ht1 ht2 h12'] at hun
        omega)
      have hcov : t3 ⊆ (t3 ∩ t1) ∪ (t3 ∩ t2) := fun x hx => by
        have : x ∈ t1 ∪ t2 := hu_eq.symm ▸ hsubO t3 ht3A hx
        rcases mem_union.mp this with h1 | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hx, h2⟩)
      have hc := (card_le_card hcov).trans (card_union_le _ _)
      rw [h3_triples hC t3 (mem_sdiff.mp (mem_filter.mp ht3A).1).1,
          hmeet1 t3 t1 ht3A ht1 h31, hmeet1 t3 t2 ht3A ht2 h32] at hc
      omega
    have hA3_eq1 : A3.card = 1 := by omega
    have hA2_eq3 : A2.card = 3 := by omega
    obtain ⟨tO, htO_eq⟩ := card_eq_one.mp hA3_eq1
    have htO_A3 : tO ∈ A3 := by rw [htO_eq]; simp
    have htO_out : tO ∈ Triples M \ F := (mem_filter.mp htO_A3).1
    have htO_sub : tO ⊆ O := by
      have heq : tO ∩ O = tO := eq_of_subset_of_card_le inter_subset_left
        (by rw [(mem_filter.mp htO_A3).2, h3_triples hC tO (mem_sdiff.mp htO_out).1])
      intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
    refine ⟨by rw [hpart, card_union_of_disjoint hdisj]; omega, tO, htO_out, htO_sub, fun t ht => ?_⟩
    have ht_out := (mem_erase.mp ht).2
    have ht_ne := (mem_erase.mp ht).1
    have ht_A2 : t ∈ A2 := by
      have hmem : t ∈ A3 ∪ A2 := hpart ▸ ht_out
      exact (mem_union.mp hmem).resolve_left fun h => ht_ne (mem_singleton.mp (htO_eq ▸ h))
    have hc2 : (t ∩ O).card = 2 := (mem_filter.mp ht_A2).2
    have hsp := card_sdiff_add_card_inter t VF
    have heq : t \ VF = t ∩ O := by ext x; simp [O]
    rw [heq, hc2, h3_triples hC t (mem_sdiff.mp ht_out).1] at hsp
    exact ⟨hc2, by omega⟩
  -- PART 1: Prove ∀ x : V, rd M A x ≤ 5!
  have hrd5 : ∀ x : V, rd M A x ≤ 5 := by
    by_cases hhi3 : (high M).card ≤ 3
    · exact degree_five_of_three_high hC h7 hhi3 hc hpaired hA hm hcard
    have hhi4 : (high M).card = 4 := by omega
    have hhi_eq : high M = O.erase v9 := eq_of_subset_of_card_le hhigh_sub (by rw [card_erase_of_mem hv9O, hO5, hhi4])
    obtain ⟨hout4, tO, htO_out, htO_sub, htO_rest⟩ := hfour_out hhi4
    intro x
    by_cases hxh : x ∈ high M
    · by_contra! hgt5
      have hrx6 : rd M A x = 6 := by have := degree_six_bound hC h7 hc hpaired hA hm hcard x; omega
      have hpx7 : pd M x = 7 := by have := (mem_filter.mp hxh).2; have := h7 x; have := d_bound hC x; omega
      have htdx2 : td M x = 2 := by have := (mem_filter.mp hxh).2; have := h7 x; have := d_bound hC x; omega
      have hacx1 : ac A x = 1 := by have := rd_add_ac hA x; omega
      have hux3 : (used c A x).card = 3 := by rw [used_card hc hA x]; omega
      have hxO : x ∈ O := (mem_erase.mp (hhi_eq ▸ hxh)).2
      let Fx := (univ : Finset I) \ used c A x
      have hFx4 : Fx.card = 4 := by
        dsimp [Fx]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
      let Y := nb (remaining M A) x
      have hY6 : Y.card = 6 := by dsimp [Y]; rw [nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) x]; exact hrx6
      have hxY : x ∉ Y := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
      let YF := Y ∩ VF
      let YO := Y ∩ O
      have hY_split : YF.card + YO.card = 6 := by
        have hu : YF ∪ YO = Y := by ext y; simp only [YF, YO, O, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
        have hd : Disjoint YF YO := disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        rw [← card_union_of_disjoint hd, hu, hY6]
      -- x has td M x = 2 triples in Triples M \ F, covering disjoint subsets of O.erase x!
      have hYO_le2 : YO.card ≤ 2 ∧ (YO.card = 2 → x ∉ tO) := by
        let Tx := (Triples M \ F).filter (x ∈ ·)
        have hTx2 : Tx.card = 2 := by
          have heq : Tx = (Triples M).filter (x ∈ ·) := by
            ext t; simp only [Tx, mem_filter, mem_sdiff]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ =>
              ⟨⟨h1, fun hf => (mem_sdiff.mp hxO).2 (mem_biUnion.mpr ⟨t, hf, h2⟩)⟩, h2⟩⟩
          rw [heq]; exact htdx2
        have hdisj : (Tx : Set B).PairwiseDisjoint fun t => (t ∩ O).erase x := by
          intro t1 ht1 t2 ht2 h12'
          rw [Function.onFun, disjoint_left]; intro w hw1 hw2
          have hsub : ({x, w} : B) ⊆ t1 ∩ t2 := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
            · exact mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hw1).2).1, (mem_inter.mp (mem_erase.mp hw2).2).1⟩
          have hc' := (card_le_card hsub).trans
            (hlin_triples hC t1 (mem_sdiff.mp (mem_filter.mp ht1).1).1 t2 (mem_sdiff.mp (mem_filter.mp ht2).1).1 h12')
          rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
        let Cov := Tx.biUnion fun t => (t ∩ O).erase x
        have hCov_sub : Cov ⊆ O.erase x := by
          intro w hw; obtain ⟨t, _, hwt⟩ := mem_biUnion.mp hw
          exact mem_erase.mpr ⟨(mem_erase.mp hwt).1, (mem_inter.mp (mem_erase.mp hwt).2).2⟩
        have hYO_sub : YO ⊆ (O.erase x) \ Cov := by
          intro y hy
          obtain ⟨hyY, hyO⟩ := mem_inter.mp hy
          refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hxY (h ▸ hyY), hyO⟩, fun hyC => ?_⟩
          obtain ⟨t, htTx, hyt⟩ := mem_biUnion.mp hyC
          have htT := (mem_sdiff.mp (mem_filter.mp htTx).1).1
          have hp := (mem_sdiff.mp (mem_nb.mp hyY)).1
          have hne : ({x, y} : B) ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t htT; rw [h] at c1; omega
          have hsub : ({x, y} : B) ⊆ ({x, y} : B) ∩ t := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_inter.mpr ⟨by simp, (mem_filter.mp htTx).2⟩
            · exact mem_inter.mpr ⟨by simp, (mem_inter.mp (mem_erase.mp hyt).2).1⟩
          have hc' := (card_le_card hsub).trans
            (Core.linear hC {x, y} (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp htT).1) hne)
          rw [card_pair (mem_pair_ne hp)] at hc'; omega
        have hCov_ge2 : 2 ≤ Cov.card := by
          dsimp [Cov]; rw [card_biUnion hdisj]
          calc 2 = Tx.card := hTx2.symm
            _ = ∑ _t ∈ Tx, 1 := by simp
            _ ≤ ∑ t ∈ Tx, ((t ∩ O).erase x).card := sum_le_sum fun t ht => by
                  rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp ht).2, hxO⟩)]
                  have := hout_O_ge2 (mem_filter.mp ht).1; omega
        have h1 := card_le_card hYO_sub
        rw [card_sdiff_of_subset hCov_sub, card_erase_of_mem hxO, hO5] at h1
        refine ⟨by omega, fun h2 hxtO => ?_⟩
        have htO_Tx : tO ∈ Tx := mem_filter.mpr ⟨htO_out, hxtO⟩
        have hCov_ge3 : 3 ≤ Cov.card := by
          dsimp [Cov]; rw [card_biUnion hdisj, ← add_sum_erase _ _ htO_Tx]
          have hc1 : ((tO ∩ O).erase x).card = 2 := by
            have heq : tO ∩ O = tO := inter_eq_left.mpr htO_sub
            rw [heq, card_erase_of_mem hxtO, h3_triples hC tO (mem_sdiff.mp htO_out).1]
          have hc2 : 1 ≤ ∑ t ∈ Tx.erase tO, ((t ∩ O).erase x).card := by
            calc 1 = (Tx.erase tO).card := by rw [card_erase_of_mem htO_Tx, hTx2]
              _ = ∑ _t ∈ Tx.erase tO, 1 := by simp
              _ ≤ _ := sum_le_sum fun t ht => by
                    rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp (mem_erase.mp ht).2).2, hxO⟩)]
                    have := hout_O_ge2 (mem_filter.mp (mem_erase.mp ht).2).1; omega
          omega
        omega
      -- Count color incidences on Y × Fx:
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
      -- Upper bound ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 14!
      have hTF_le14 : ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 14 := by
        let TF_in := TF.filter fun T => T.1 ∈ F
        let TF_out := TF.filter fun T => T.1 ∉ F
        have hTF_part : TF = TF_in ∪ TF_out := by ext T; simp only [TF_in, TF_out, mem_union, mem_filter]; tauto
        have hTF_disj : Disjoint TF_in TF_out := disjoint_left.mpr fun T h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        rw [hTF_part, sum_union hTF_disj]
        -- 1. Bound TF_out (at most 2 triples, none containing x!):
        have hTF_out_le2 : TF_out.card ≤ 2 := by
          let OutNoX := (Triples M \ F).filter (x ∉ ·)
          have hsub : TF_out.image Subtype.val ⊆ OutNoX := fun t ht => by
            obtain ⟨T, hT, rfl⟩ := mem_image.mp ht
            have hT_Fx := (mem_filter.mp (mem_filter.mp hT).1).2
            have hT_notF := (mem_filter.mp hT).2
            refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨T.2, hT_notF⟩, fun hxt => ?_⟩
            exact (mem_sdiff.mp hT_Fx).2 (mem_union_left _ (mem_tc.mpr ⟨T, hxt, rfl⟩))
          have hOutNoX_card : OutNoX.card = 2 := by
            have hsp := card_filter_add_card_filter_not (s := Triples M \ F) (p := fun t => x ∈ t)
            have heq : (Triples M \ F).filter (x ∈ ·) = (Triples M).filter (x ∈ ·) := by
              ext t; simp only [mem_filter, mem_sdiff]
              exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ =>
                ⟨⟨h1, fun hf => (mem_sdiff.mp hxO).2 (mem_biUnion.mpr ⟨t, hf, h2⟩)⟩, h2⟩⟩
            rw [heq, hout4] at hsp
            change td M x + OutNoX.card = 4 at hsp; omega
          have hle := card_le_card hsub
          rw [card_image_of_injective _ Subtype.val_injective, hOutNoX_card] at hle
          exact hle
        -- 2. Bound TF_in on YF (using the 3 Fano lines in used c A x!):
        let F_used := ((Triples M).attach.filter fun T => T.1 ∈ F ∧ c T ∈ used c A x)
        have hF_in_card : TF_in.card = 4 := by
          rw [← hFx4]
          refine card_bij (fun T _ => c T) (fun T hT => (mem_filter.mp (mem_filter.mp hT).1).2)
            (fun T1 hT1 T2 hT2 h => hc_F_inj (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT1).2⟩)
              (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT2).2⟩) h)
            (fun i hi => by
              obtain ⟨T, hTF, hTi⟩ := hc_F_surj i
              exact ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTi.symm ▸ hi⟩, hTF⟩, hTi⟩)
        have hF_used_card : F_used.card = 3 := by
          rw [← hux3]
          refine card_bij (fun T _ => c T) (fun T hT => (mem_filter.mp hT).2.2)
            (fun T1 hT1 T2 hT2 h => hc_F_inj (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT1).2.1⟩)
              (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT2).2.1⟩) h)
            (fun i hi => by
              obtain ⟨T, hTF, hTi⟩ := hc_F_surj i
              exact ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTF, hTi.symm ▸ hi⟩, hTi⟩)
        have hF_sum_all : (∑ T ∈ TF_in, (T.1 ∩ Y).card) + (∑ T ∈ F_used, (T.1 ∩ YF).card) = 3 * YF.card := by
          have h1 : ∑ T ∈ TF_in, (T.1 ∩ Y).card = ∑ T ∈ TF_in, (T.1 ∩ YF).card := sum_congr rfl fun T hT => by
            congr 1; ext y; simp only [YF, mem_inter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, mem_biUnion.mpr ⟨T.1, (mem_filter.mp hT).2, h1⟩⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
          rw [h1]
          have hdisj' : Disjoint TF_in F_used := disjoint_left.mpr fun T h1 h2 =>
            (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1).1).2).2 (mem_filter.mp h2).2.2
          have hun' : TF_in ∪ F_used = (Triples M).attach.filter fun T => T.1 ∈ F := by
            ext T; simp only [TF_in, F_used, TF, Fx, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
          rw [← sum_union hdisj', hun']
          have hbij : ∑ T ∈ (Triples M).attach.filter (fun T => T.1 ∈ F), (T.1 ∩ YF).card =
              ∑ t ∈ F, (t ∩ YF).card :=
            sum_bij (fun T _ => T.1) (fun T hT => (mem_filter.mp hT).2) (fun _ _ _ _ h => Subtype.ext h)
              (fun t ht => ⟨⟨t, hFT ht⟩, mem_filter.mpr ⟨mem_attach _ _, ht⟩, rfl⟩) (fun _ _ => rfl)
          rw [hbij]
          have hsw : ∑ t ∈ F, (t ∩ YF).card = ∑ y ∈ YF, (F.filter (y ∈ ·)).card := by
            have h2 (t : B) : (t ∩ YF).card = (YF.filter (· ∈ t)).card := by congr 1; ext y; simp [and_comm]
            simp only [h2, card_filter]; rw [Finset.sum_comm]
          rw [hsw]
          calc ∑ y ∈ YF, (F.filter (y ∈ ·)).card
              = ∑ _y ∈ YF, 3 := sum_congr rfl fun y hy => htdF3 y (mem_inter.mp hy).2
            _ = 3 * YF.card := by rw [sum_const, smul_eq_mul, mul_comm]
        -- Case split on YO.card ∈ {0, 1, 2}!
        have hYO012 : YO.card = 0 ∨ YO.card = 1 ∨ YO.card = 2 := by have := hYO_le2.1; omega
        rcases hYO012 with hYO0 | hYO1 | hYO2
        · -- YO = ∅, YF.card = 6: TF_in ≤ 4*3 = 12, each T ∈ TF_out has |T ∩ Y| = |T ∩ VF| ≤ 1 → ≤ 2!
          have h1 : ∑ T ∈ TF_in, (T.1 ∩ Y).card ≤ 12 := by
            calc _ ≤ ∑ _T ∈ TF_in, 3 := sum_le_sum fun T _ =>
                    (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
              _ = 12 := by rw [sum_const, smul_eq_mul, hF_in_card]
          have h2 : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 2 := by
            calc _ ≤ ∑ _T ∈ TF_out, 1 := sum_le_sum fun T hT => by
                    have hsub : T.1 ∩ Y ⊆ T.1 ∩ VF := fun y hy => by
                      have hyY := (mem_inter.mp hy).2
                      have hyVF : y ∈ VF := by
                        by_contra hnot
                        have : y ∈ YO := mem_inter.mpr ⟨hyY, mem_sdiff.mpr ⟨mem_univ _, hnot⟩⟩
                        rw [card_eq_zero.mp hYO0] at this; exact notMem_empty y this
                      exact mem_inter.mpr ⟨(mem_inter.mp hy).1, hyVF⟩
                    exact (card_le_card hsub).trans (hout_VF_le1 (mem_sdiff.mpr ⟨T.2, (mem_filter.mp hT).2⟩))
              _ = TF_out.card := by simp
              _ ≤ 2 := hTF_out_le2
          omega
        · -- YO.card = 1, YF.card = 5: |VF \ YF| = 2 → F_used hits YF in ≥ 5 → TF_in ≤ 10; TF_out ≤ 2*2 = 4!
          have hYF5 : YF.card = 5 := by omega
          let U2 := VF \ YF
          have hU2 : U2.card = 2 := by
            dsimp [U2]; rw [card_sdiff_of_subset inter_subset_right, hVF7, hYF5]
          -- At most 1 triple of F_used can contain both points of U2 (by linearity)!
          have hF_used_ge5 : 5 ≤ ∑ T ∈ F_used, (T.1 ∩ YF).card := by
            have hT_split (T : ↑(Triples M)) (hT : T ∈ F_used) : (T.1 ∩ YF).card + (T.1 ∩ U2).card = 3 := by
              have hdisj' : Disjoint (T.1 ∩ YF) (T.1 ∩ U2) := disjoint_left.mpr fun w h1 h2 =>
                (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
              have hun' : (T.1 ∩ YF) ∪ (T.1 ∩ U2) = T.1 := by
                ext w; simp only [U2, mem_union, mem_inter, mem_sdiff]
                constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hw; have hwVF : w ∈ VF := mem_biUnion.mpr ⟨T.1, (mem_filter.mp hT).2.1, hw⟩
                  by_cases h : w ∈ YF; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, hwVF, h⟩
              rw [← card_union_of_disjoint hdisj', hun', h3_triples hC T.1 T.2]
            have hsum9 : (∑ T ∈ F_used, (T.1 ∩ YF).card) + (∑ T ∈ F_used, (T.1 ∩ U2).card) = 9 := by
              rw [← sum_add_distrib]
              calc ∑ T ∈ F_used, ((T.1 ∩ YF).card + (T.1 ∩ U2).card)
                  = ∑ _T ∈ F_used, 3 := sum_congr rfl hT_split
                _ = 9 := by rw [sum_const, smul_eq_mul, hF_used_card]
            have hU_le4 : ∑ T ∈ F_used, (T.1 ∩ U2).card ≤ 4 := by
              by_cases hex2 : ∃ T0 ∈ F_used, (T0.1 ∩ U2).card = 2
              · obtain ⟨T0, hT0, hT02⟩ := hex2
                rw [← add_sum_erase _ _ hT0, hT02]
                have hrest : ∑ T ∈ F_used.erase T0, (T.1 ∩ U2).card ≤ 2 := by
                  calc _ ≤ ∑ _T ∈ F_used.erase T0, 1 := sum_le_sum fun T hT => by
                          have hT0eq : T0.1 ∩ U2 = U2 := eq_of_subset_of_card_le inter_subset_right (by omega)
                          have hsub : T.1 ∩ U2 ⊆ T.1 ∩ T0.1 := fun w hw =>
                            mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (hT0eq.symm ▸ (mem_inter.mp hw).2)).1⟩
                          exact (card_le_card hsub).trans (hlin_triples hC T.1 T.2 T0.1 T0.2
                            (fun h => (mem_erase.mp hT).1 (Subtype.ext h)))
                    _ = (F_used.erase T0).card := by simp
                    _ = 2 := by rw [card_erase_of_mem hT0, hF_used_card]
                omega
              · push Not at hex2
                calc ∑ T ∈ F_used, (T.1 ∩ U2).card
                    ≤ ∑ _T ∈ F_used, 1 := sum_le_sum fun T hT => by
                        have hle2 : (T.1 ∩ U2).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hU2)
                        have hne2 := hex2 T hT; omega
                  _ = 3 := by simp [hF_used_card]
                  _ ≤ 4 := by decide
            omega
          have hTF_out_le4 : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 4 := by
            calc _ ≤ ∑ _T ∈ TF_out, 2 := sum_le_sum fun T hT => by
                    have hsub : T.1 ∩ Y ⊆ (T.1 ∩ VF) ∪ YO := fun y hy => by
                      by_cases hyVF : y ∈ VF
                      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hy).1, hyVF⟩)
                      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hy).2, mem_sdiff.mpr ⟨mem_univ _, hyVF⟩⟩)
                    have hle := (card_le_card hsub).trans (card_union_le _ _)
                    have h1 := hout_VF_le1 (mem_sdiff.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
                    omega
              _ = 2 * TF_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ 4 := by omega
          omega
        · -- YO.card = 2, YF.card = 4: F_used hits YF in ≥ 3 → TF_in ≤ 9; TF_out ≤ 4!
          have hYF4 : YF.card = 4 := by omega
          let U3 := VF \ YF
          have hU3 : U3.card = 3 := by
            dsimp [U3]; rw [card_sdiff_of_subset inter_subset_right, hVF7, hYF4]
          have hF_used_ge3 : 3 ≤ ∑ T ∈ F_used, (T.1 ∩ YF).card := by
            have hT_split (T : ↑(Triples M)) (hT : T ∈ F_used) : (T.1 ∩ YF).card + (T.1 ∩ U3).card = 3 := by
              have hdisj' : Disjoint (T.1 ∩ YF) (T.1 ∩ U3) := disjoint_left.mpr fun w h1 h2 =>
                (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
              have hun' : (T.1 ∩ YF) ∪ (T.1 ∩ U3) = T.1 := by
                ext w; simp only [U3, mem_union, mem_inter, mem_sdiff]
                constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hw; have hwVF : w ∈ VF := mem_biUnion.mpr ⟨T.1, (mem_filter.mp hT).2.1, hw⟩
                  by_cases h : w ∈ YF; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, hwVF, h⟩
              rw [← card_union_of_disjoint hdisj', hun', h3_triples hC T.1 T.2]
            have hsum9 : (∑ T ∈ F_used, (T.1 ∩ YF).card) + (∑ T ∈ F_used, (T.1 ∩ U3).card) = 9 := by
              rw [← sum_add_distrib]
              calc ∑ T ∈ F_used, ((T.1 ∩ YF).card + (T.1 ∩ U3).card)
                  = ∑ _T ∈ F_used, 3 := sum_congr rfl hT_split
                _ = 9 := by rw [sum_const, smul_eq_mul, hF_used_card]
            have hU_le6 : ∑ T ∈ F_used, (T.1 ∩ U3).card ≤ 6 := by
              by_cases hex3 : ∃ T0 ∈ F_used, (T0.1 ∩ U3).card = 3
              · obtain ⟨T0, hT0, hT03⟩ := hex3
                rw [← add_sum_erase _ _ hT0, hT03]
                have hrest : ∑ T ∈ F_used.erase T0, (T.1 ∩ U3).card ≤ 2 := by
                  calc _ ≤ ∑ _T ∈ F_used.erase T0, 1 := sum_le_sum fun T hT => by
                          have hT0eq : T0.1 ∩ U3 = U3 := eq_of_subset_of_card_le inter_subset_right (by omega)
                          have hsub : T.1 ∩ U3 ⊆ T.1 ∩ T0.1 := fun w hw =>
                            mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (hT0eq.symm ▸ (mem_inter.mp hw).2)).1⟩
                          exact (card_le_card hsub).trans (hlin_triples hC T.1 T.2 T0.1 T0.2
                            (fun h => (mem_erase.mp hT).1 (Subtype.ext h)))
                    _ = (F_used.erase T0).card := by simp
                    _ = 2 := by rw [card_erase_of_mem hT0, hF_used_card]
                omega
              · push Not at hex3
                calc ∑ T ∈ F_used, (T.1 ∩ U3).card
                    ≤ ∑ _T ∈ F_used, 2 := sum_le_sum fun T hT => by
                        have hle3 : (T.1 ∩ U3).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hU3)
                        have hne3 := hex3 T hT; omega
                  _ = 6 := by rw [sum_const, smul_eq_mul, hF_used_card]
            omega
          -- Bound TF_out on Y: at most 2 triples in TF_out; since YO.card = 2, x ∉ tO, and tO ⊆ O has |tO ∩ Y| ≤ 2!
          -- Even cleaner: for ANY two distinct T1, T2 ∈ TF_out, |T1 ∩ YO| + |T2 ∩ YO| ≤ 3 (linearity on the pair YO!),
          -- AND one of them (tO) has |tO ∩ YF| = 0, OR TF_out has ≤ 1 triple if tO ∉ TF_out!
          have hTF_out_le4 : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 4 := by
            by_cases h2 : TF_out.card = 2
            · obtain ⟨T1, T2, h12', heq⟩ := card_eq_two.mp h2
              rw [heq, sum_pair h12']
              have hT1_out : T1.1 ∈ Triples M \ F := mem_sdiff.mpr ⟨T1.2, (mem_filter.mp (heq.symm ▸ by simp : T1 ∈ TF_out)).2⟩
              have hT2_out : T2.1 ∈ Triples M \ F := mem_sdiff.mpr ⟨T2.2, (mem_filter.mp (heq.symm ▸ by simp : T2 ∈ TF_out)).2⟩
              have hnotboth : ¬ (YO ⊆ T1.1 ∧ YO ⊆ T2.1) := fun ⟨hs1, hs2⟩ => by
                have hc := (card_le_card (subset_inter hs1 hs2)).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => h12' (Subtype.ext h)))
                omega
              have hsplit_T (T : ↑(Triples M)) : (T.1 ∩ Y).card = (T.1 ∩ YF).card + (T.1 ∩ YO).card := by
                have hd : Disjoint (T.1 ∩ YF) (T.1 ∩ YO) := disjoint_left.mpr fun w h1 h2 =>
                  (mem_sdiff.mp (mem_inter.mp (mem_inter.mp h2).2).2).2 (mem_inter.mp (mem_inter.mp h1).2).2
                have hu : (T.1 ∩ YF) ∪ (T.1 ∩ YO) = T.1 ∩ Y := by
                  ext w; simp only [YF, YO, O, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
                rw [← card_union_of_disjoint hd, hu]
              -- Since x ∉ tO and OutNoX has card 2, tO ∈ OutNoX! Wait: if T1.1 = tO or T2.1 = tO, then one has |T ∩ YF| = 0!
              -- And if NEITHER is tO, since TF_out ⊆ OutNoX and both have card 2, TF_out = OutNoX → tO ∈ TF_out!
              have htO_in : T1.1 = tO ∨ T2.1 = tO := by
                let OutNoX := (Triples M \ F).filter (x ∉ ·)
                have hsub : TF_out.image Subtype.val ⊆ OutNoX := fun t ht => by
                  obtain ⟨T, hT, rfl⟩ := mem_image.mp ht
                  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨T.2, (mem_filter.mp hT).2⟩, fun hxt =>
                    (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hT).1).2).2 (mem_union_left _ (mem_tc.mpr ⟨T, hxt, rfl⟩))⟩
                have hOutNoX_card : OutNoX.card = 2 := by
                  have hsp := card_filter_add_card_filter_not (s := Triples M \ F) (p := fun t => x ∈ t)
                  have heq' : (Triples M \ F).filter (x ∈ ·) = (Triples M).filter (x ∈ ·) := by
                    ext t; simp only [mem_filter, mem_sdiff]
                    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ =>
                      ⟨⟨h1, fun hf => (mem_sdiff.mp hxO).2 (mem_biUnion.mpr ⟨t, hf, h2⟩)⟩, h2⟩⟩
                  rw [heq', hout4] at hsp; change td M x + OutNoX.card = 4 at hsp; omega
                have hEq : TF_out.image Subtype.val = OutNoX :=
                  eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ Subtype.val_injective, h2, hOutNoX_card])
                have htO_mem : tO ∈ TF_out.image Subtype.val := hEq.symm ▸ mem_filter.mpr ⟨htO_out, hYO_le2.2 hYO2⟩
                obtain ⟨T, hT, hTeq⟩ := mem_image.mp htO_mem
                rw [heq] at hT; rcases mem_insert.mp hT with rfl | hT2'
                · exact Or.inl hTeq
                · exact Or.inr ((mem_singleton.mp hT2') ▸ hTeq)
              have hT1_VF : (T1.1 ∩ YF).card ≤ 1 := (card_le_card (inter_subset_inter_left inter_subset_right)).trans (hout_VF_le1 hT1_out)
              have hT2_VF : (T2.1 ∩ YF).card ≤ 1 := (card_le_card (inter_subset_inter_left inter_subset_right)).trans (hout_VF_le1 hT2_out)
              have hT1_YO : (T1.1 ∩ YO).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hYO2)
              have hT2_YO : (T2.1 ∩ YO).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hYO2)
              have hYO_sum : (T1.1 ∩ YO).card + (T2.1 ∩ YO).card ≤ 3 := by
                by_contra! hge4
                exact hnotboth ⟨(eq_of_subset_of_card_le (s := T1.1 ∩ YO) inter_subset_right (by rw [hYO2]; omega)) ▸ inter_subset_left,
                                (eq_of_subset_of_card_le (s := T2.1 ∩ YO) inter_subset_right (by rw [hYO2]; omega)) ▸ inter_subset_left⟩
              have htO_VF0 (T : ↑(Triples M)) (hTeq : T.1 = tO) : (T.1 ∩ YF).card = 0 := card_eq_zero.mpr <|
                eq_empty_iff_forall_notMem.mpr fun w hw =>
                  (mem_sdiff.mp (htO_sub (hTeq ▸ (mem_inter.mp hw).1))).2 (mem_inter.mp (mem_inter.mp hw).2).2
              rw [hsplit_T T1, hsplit_T T2]
              rcases htO_in with h1 | h2
              · rw [htO_VF0 T1 h1]; omega
              · rw [htO_VF0 T2 h2]; omega
            · have hle1 : TF_out.card ≤ 1 := by omega
              calc ∑ T ∈ TF_out, (T.1 ∩ Y).card
                  ≤ ∑ _T ∈ TF_out, 3 := sum_le_sum fun T _ => (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
                _ = 3 * TF_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ 4 := by omega
          omega
      -- Therefore ∑ p ∈ P, (p.1 ∩ Y).card ≥ 10!
      have hP_ge10 : 10 ≤ ∑ p ∈ P, (p.1 ∩ Y).card := by omega
      -- Split P into P_in (p.1 ⊆ YO) and P_out (¬ p.1 ⊆ YO).
      -- P_in has ≤ 1 edge (since |YO| ≤ 2 and Valid gives distinct blocks);
      -- every edge in P_out has exactly 1 endpoint in Y and 1 endpoint in (O.erase x) \ YO with rd ≥ 5 (ac ≤ 2)!
      have hP_le8 : ∑ p ∈ P, (p.1 ∩ Y).card ≤ 8 := by
        let P_in := P.filter fun p => p.1 ⊆ YO
        let P_out := P.filter fun p => ¬ p.1 ⊆ YO
        let O_out := O.erase x \ YO
        have hPin_le1 : P_in.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
          by_contra hne
          have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
          have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
          have hp_eq : p.1 = YO := eq_of_subset_of_card_le (mem_filter.mp hp).2
            (by rw [pair2 (hA.1 p hpA).1]; exact hYO_le2.1)
          have hq_eq : q.1 = YO := eq_of_subset_of_card_le (mem_filter.mp hq).2
            (by rw [pair2 (hA.1 q hqA).1]; exact hYO_le2.1)
          exact (hA.2 p hpA q hqA hne).1 (hp_eq.trans hq_eq.symm)
        have hPout_pt (p : Entry) (hp : p ∈ P_out) : (p.1 ∩ Y).card ≤ (p.1 ∩ O_out).card := by
          have hpP := (mem_filter.mp hp).1
          have hnotYO := (mem_filter.mp hp).2
          obtain ⟨hpA, hiFx, ⟨y, hy⟩⟩ := mem_filter.mp hpP
          obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
          obtain ⟨z, hyz, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
          have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
          have hrz5 : 5 ≤ rd M A z := by
            have := swap_rd_le7 h7 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2; omega
          have hacz1 : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩⟩
          have hzO : z ∈ O := mem_sdiff.mpr ⟨mem_univ _, fun hv => by
            have := hVF_pd z hv; have := rd_add_ac hA z; omega⟩
          have hzx : z ≠ x := fun h =>
            (mem_sdiff.mp hiFx).2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, by rw [hp1, h]; simp, rfl⟩))
          have hz_notY : z ∉ Y := fun hzY => by
            by_cases hyO : y ∈ O
            · exact hnotYO (by
                rw [hp1]; intro w hw; rcases mem_insert.mp hw with rfl | h2
                · exact mem_inter.mpr ⟨hyY, hyO⟩
                · rw [mem_singleton.mp h2]; exact mem_inter.mpr ⟨hzY, hzO⟩)
            · have hyVF : y ∈ VF := by by_contra h; exact hyO (mem_sdiff.mpr ⟨mem_univ _, h⟩)
              have hp_pair' : (({z, y} : B), p.2) ∈ A := by rwa [pair_comm]
              have hry5 : 5 ≤ rd M A y := by
                have := swap_rd_le7 h7 hA hm (mem_nb.mp hzY) hp_pair' (mem_sdiff.mp hiFx).2; omega
              have hacy1 : 1 ≤ ac A y := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, hyp⟩⟩
              have := hVF_pd y hyVF; have := rd_add_ac hA y; omega
          have h1 : (p.1 ∩ Y).card = 1 := by
            have heq : p.1 ∩ Y = {y} := by
              ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hz_notY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
            rw [heq, card_singleton]
          have hge1 : 1 ≤ (p.1 ∩ O_out).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨by rw [hp1]; simp,
            mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzx, hzO⟩, fun h => hz_notY (mem_inter.mp h).1⟩⟩⟩
          omega
        have hPin_sum : ∑ p ∈ P_in, (p.1 ∩ Y).card ≤ 2 * P_in.card := by
          calc ∑ p ∈ P_in, (p.1 ∩ Y).card
              ≤ ∑ _p ∈ P_in, 2 := sum_le_sum fun p hp =>
                (card_le_card inter_subset_left).trans (le_of_eq (pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1))
            _ = 2 * P_in.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hPout_sum : ∑ p ∈ P_out, (p.1 ∩ Y).card ≤ 2 * O_out.card := by
          calc ∑ p ∈ P_out, (p.1 ∩ Y).card
              ≤ ∑ p ∈ P_out, (p.1 ∩ O_out).card := sum_le_sum hPout_pt
            _ = ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card := by
                  have h2 (p : Entry) : (p.1 ∩ O_out).card = (O_out.filter (· ∈ p.1)).card := by
                    congr 1; ext z; simp [and_comm]
                  simp only [h2, card_filter]; rw [Finset.sum_comm]
            _ ≤ ∑ _z ∈ O_out, 2 := sum_le_sum fun z hz => by
                  have hz_notY : z ∉ Y := fun hzY =>
                    (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨hzY, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)
                  by_cases hpos : (P_out.filter fun p => z ∈ p.1).Nonempty
                  · obtain ⟨p, hp⟩ := hpos
                    have hpP := (mem_filter.mp (mem_filter.mp hp).1).1
                    have hzp := (mem_filter.mp hp).2
                    obtain ⟨hpA, hiFx, ⟨y, hy⟩⟩ := mem_filter.mp hpP
                    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
                    have hzy : z ≠ y := fun h => hz_notY (h ▸ hyY)
                    have hpyz : p.1 = {y, z} := (eq_of_subset_of_card_le
                      (insert_subset_iff.mpr ⟨hyp, singleton_subset_iff.mpr hzp⟩)
                      (by rw [card_pair (Ne.symm hzy), pair2 (hA.1 p hpA).1])).symm
                    have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hpyz ⊢; rwa [← hpyz]
                    have hrz5 : 5 ≤ rd M A z := by
                      have := swap_rd_le7 h7 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2; omega
                    have hle : (P_out.filter fun q => z ∈ q.1).card ≤ ac A z :=
                      card_le_card (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1, (mem_filter.mp hq).2⟩)
                    have := rd_add_ac hA z; have := h7 z; omega
                  · rw [not_nonempty_iff_eq_empty.mp hpos, card_empty]; omega
            _ = 2 * O_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hYO_sub : YO ⊆ O.erase x := fun w hw =>
          mem_erase.mpr ⟨fun h => hxY (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
        have hOout_card : O_out.card + YO.card = 4 := by
          have := card_sdiff_add_card_eq_card hYO_sub
          rw [card_erase_of_mem hxO, hO5] at this; exact this
        have hsplit : ∑ p ∈ P, (p.1 ∩ Y).card = ∑ p ∈ P_in, (p.1 ∩ Y).card + ∑ p ∈ P_out, (p.1 ∩ Y).card :=
          (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 ⊆ YO) (fun p => (p.1 ∩ Y).card)).symm
        by_cases hPin0 : P_in.card = 0
        · omega
        · obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < P_in.card)
          have hYO_ge2 : 2 ≤ YO.card := by
            have := card_le_card (mem_filter.mp hp).2
            rw [pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1] at this; exact this
          omega
      omega
    · exact degree_five_at_low_load hC h7 hc hpaired hA hm hcard x (by
        by_contra! h9; exact hxh (mem_filter.mpr ⟨mem_univ _, h9⟩))
  -- PART 2: Prove ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5)!
  have hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
    intro W hW hWne
    by_contra hno; push Not at hno
    have hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card :=
      fun x hx => by have := hno x hx; omega
    -- Every hard edge in W has load sum ≥ 7, max load is 4 (iff ∈ high M), so every hard edge hits high M and both ends have load ≥ 3!
    have hload_le4 (v : V) (hvW : v ∈ W) : Load M (12 - 7) v ≤ 4 := by
      have hrv : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
      have := rd_add_ac hA v; have := h7 v; have := d_bound hC v; change td M v + (pd M v - 5) ≤ 4; omega
    have hload_eq4 (v : V) (hvW : v ∈ W) : Load M (12 - 7) v = 4 ↔ v ∈ high M := by
      have hrv : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
      have := rd_add_ac hA v; have := h7 v; have := d_bound hC v
      change td M v + (pd M v - 5) = 4 ↔ v ∈ univ.filter fun x => 9 ≤ pd M x + td M x
      simp only [mem_filter, mem_univ, true_and]; omega
    -- Case B1: W ⊆ high M!
    by_cases hWhigh : W ⊆ high M
    · have hWge3 : 3 ≤ W.card := by
        obtain ⟨u, hu⟩ := hWne
        have hpos : 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => u ∈ e ∧ e ⊆ W).card := hdeg2 u hu
        obtain ⟨e1, he1, e2, he2, h12'⟩ := one_lt_card.mp (by omega : 1 < ((HardEdges M (remaining M A) 7).filter fun e => u ∈ e ∧ e ⊆ W).card)
        obtain ⟨he1H, hu1, he1W⟩ := mem_filter.mp he1
        obtain ⟨he2H, hu2, he2W⟩ := mem_filter.mp he2
        obtain ⟨v1, huv1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hu1
        obtain ⟨v2, huv2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hu2
        have hv12 : v1 ≠ v2 := fun h => h12' (he1_eq.trans (h ▸ he2_eq.symm))
        have hsub : ({u, v1, v2} : B) ⊆ W := by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨hu, he1W (by rw [he1_eq]; simp), he2W (by rw [he2_eq]; simp)⟩
        have h := card_le_card hsub
        rw [card_insert_of_notMem (by simp [huv1.symm, huv2.symm]), card_pair hv12] at h; exact h
      have hWle4 : W.card ≤ 4 := (card_le_card hWhigh).trans hhigh_le4
      by_cases hW3 : W.card = 3
      · -- Triangle of 3 high vertices: their F-sets are pairwise disjoint 3-sets in Fin 7, 9 > 7!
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
        -- Since deg ≥ 2 in W (card 3), all 3 edges {a,b}, {a,c'}, {b,c'} lie in remaining M A!
        have hadj_all (x y : V) (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) : ({x, y} : B) ∈ remaining M A := by
          have hex : 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card := hdeg2 x hx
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
      · -- W.card = 4 → high M = W = O.erase v9!
        -- By hfour_out, Triples M \ F has tO ⊆ O and 3 triples t1, t2, t3 with |t ∩ O| = 2.
        -- Count pairs of W (C(4,2) = 6): at least 4 pairs of W are covered by triples of Triples M \ F (since td v9 = 1!),
        -- leaving ≤ 2 pairs of Pairs M inside W, impossible since W has min hard degree ≥ 2 (≥ 4 edges)!
        have hW4 : W.card = 4 := by omega
        have hhi4 : (high M).card = 4 := by have := card_le_card hWhigh; omega
        have hW_eq : W = O.erase v9 := eq_of_subset_of_card_le (hWhigh.trans hhigh_sub) (by rw [card_erase_of_mem hv9O, hO5, hW4])
        obtain ⟨hout4, tO, htO_out, htO_sub, htO_rest⟩ := hfour_out hhi4
        -- Edges of Hard(W) inside W: at least (4 * 2) / 2 = 4!
        let EW := (HardEdges M (remaining M A) 7).filter fun e => e ⊆ W
        have hEW_ge4 : 4 ≤ EW.card := by
          have hsum : ∑ x ∈ W, ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card =
              ∑ e ∈ EW, (e ∩ W).card := by
            have h1 (x : V) : ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card =
                (EW.filter fun e => x ∈ e).card := by
              congr 1; ext e; simp only [EW, mem_filter]; tauto
            simp only [h1, card_filter]; rw [Finset.sum_comm]
            refine sum_congr rfl fun e _ => by rw [← card_filter]; congr 1; ext x; simp [and_comm]
          have hlo : 8 ≤ ∑ x ∈ W, ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card := by
            calc 8 = 2 * W.card := by omega
              _ = ∑ _x ∈ W, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum hdeg2
          have hhi : ∑ e ∈ EW, (e ∩ W).card = 2 * EW.card := by
            calc _ = ∑ _e ∈ EW, 2 := sum_congr rfl fun e he => by
                    rw [inter_eq_left.mpr (mem_filter.mp he).2, pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1]
              _ = 2 * EW.card := by rw [sum_const, smul_eq_mul, mul_comm]
          omega
        -- Pairs of W covered by Triples M \ F: pairwise disjoint from EW and from each other inside W.powersetCard 2 (card 6)!
        have hcov_ge4 : 4 ≤ ((Triples M \ F).biUnion fun t => (t ∩ W).powersetCard 2).card := by
          have hdisj : Set.PairwiseDisjoint (↑(Triples M \ F) : Set B) fun t => (t ∩ W).powersetCard 2 := by
            intro t1 ht1 t2 ht2 h12'
            rw [Function.onFun, disjoint_left]; intro e he1 he2
            have h1 := mem_powersetCard.mp he1; have h2 := mem_powersetCard.mp he2
            have hsub : e ⊆ t1 ∩ t2 := subset_inter (h1.1.trans inter_subset_left) (h2.1.trans inter_subset_left)
            have hc' := (card_le_card hsub).trans (hlin_triples hC t1 (mem_sdiff.mp (mem_coe.mp ht1)).1 t2 (mem_sdiff.mp (mem_coe.mp ht2)).1 h12')
            omega
          rw [card_biUnion hdisj, ← add_sum_erase _ _ htO_out]
          by_cases hv9_tO : v9 ∈ tO
          · -- v9 ∈ tO: |tO ∩ W| = 2 (1 pair), AND none of the other 3 triples contains v9 (td v9 = 1!), so each has |t ∩ W| = 2 (1 pair each)!
            have hc1 : ((tO ∩ W).powersetCard 2).card = 1 := by
              have heq : tO ∩ W = tO.erase v9 := by
                ext w; rw [hW_eq]; simp only [mem_inter, mem_erase]
                exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2, htO_sub h1⟩⟩
              rw [heq, card_powersetCard, card_erase_of_mem hv9_tO, h3_triples hC tO (mem_sdiff.mp htO_out).1]; decide
            have hrest : ∑ t ∈ (Triples M \ F).erase tO, ((t ∩ W).powersetCard 2).card = 3 := by
              calc _ = ∑ _t ∈ (Triples M \ F).erase tO, 1 := sum_congr rfl fun t ht => by
                      have hv9_not : v9 ∉ t := fun h => by
                        have hsub : ({tO, t} : S) ⊆ (Triples M).filter (v9 ∈ ·) := by
                          simp [insert_subset_iff, (mem_sdiff.mp htO_out).1, hv9_tO, (mem_sdiff.mp (mem_erase.mp ht).2).1, h]
                        have hle := card_le_card hsub
                        rw [card_pair (mem_erase.mp ht).1.symm] at hle; change 2 ≤ td M v9 at hle; omega
                      have heq : t ∩ W = t ∩ O := by
                        ext w; rw [hW_eq]; simp only [mem_inter, mem_erase]
                        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun he => hv9_not (he ▸ h1), h2⟩⟩
                      rw [heq, card_powersetCard, (htO_rest t ht).1]; decide
                _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem htO_out, hout4]
            omega
          · -- v9 ∉ tO: |tO ∩ W| = 3 (3 pairs!), AND at most 1 of the other 3 triples contains v9 (td v9 = 1!), so ≥ 2 have |t ∩ W| = 2!
            have hc1 : ((tO ∩ W).powersetCard 2).card = 3 := by
              have heq : tO ∩ W = tO := by
                ext w; rw [hW_eq]; simp only [mem_inter, mem_erase]
                exact ⟨fun h => h.1, fun h => ⟨h, fun he => hv9_tO (he ▸ h), htO_sub h⟩⟩
              rw [heq, card_powersetCard, h3_triples hC tO (mem_sdiff.mp htO_out).1]; decide
            have hrest_ge1 : 1 ≤ ∑ t ∈ (Triples M \ F).erase tO, ((t ∩ W).powersetCard 2).card := by
              have hno : (((Triples M \ F).erase tO).filter (v9 ∉ ·)).Nonempty := by
                apply card_pos.mp
                have hsp := card_filter_add_card_filter_not (s := (Triples M \ F).erase tO) (p := fun t => v9 ∈ t)
                have hle1 : (((Triples M \ F).erase tO).filter (v9 ∈ ·)).card ≤ 1 := by
                  have hsub : ((Triples M \ F).erase tO).filter (v9 ∈ ·) ⊆ (Triples M).filter (v9 ∈ ·) :=
                    fun t ht => mem_filter.mpr ⟨(mem_sdiff.mp (mem_erase.mp (mem_filter.mp ht).1).2).1, (mem_filter.mp ht).2⟩
                  have := card_le_card hsub; change _ ≤ td M v9 at this; omega
                rw [card_erase_of_mem htO_out, hout4] at hsp; omega
              obtain ⟨t1, ht1⟩ := hno
              have ht1_er := (mem_filter.mp ht1).1; have hv9_not := (mem_filter.mp ht1).2
              have hc1' : ((t1 ∩ W).powersetCard 2).card = 1 := by
                have heq : t1 ∩ W = t1 ∩ O := by
                  ext w; rw [hW_eq]; simp only [mem_inter, mem_erase]
                  exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun he => hv9_not (he ▸ h1), h2⟩⟩
                rw [heq, card_powersetCard, (htO_rest t1 ht1_er).1]; decide
              exact (le_of_eq hc1'.symm).trans (single_le_sum (f := fun t => ((t ∩ W).powersetCard 2).card) (fun _ _ => Nat.zero_le _) ht1_er)
            omega
        have hdisj_EW : Disjoint EW ((Triples M \ F).biUnion fun t => (t ∩ W).powersetCard 2) := by
          rw [disjoint_left]; intro e he1 he2
          obtain ⟨t, ht, het⟩ := mem_biUnion.mp he2
          have hp := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he1).1).1).1
          have htT := (mem_sdiff.mp ht).1
          have h2 := mem_powersetCard.mp het
          have hne : e ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t htT; rw [h] at c1; omega
          have hsub : e ⊆ e ∩ t := subset_inter Subset.rfl (h2.1.trans inter_subset_left)
          have hc' := (card_le_card hsub).trans (Core.linear hC e (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp htT).1) hne)
          omega
        have hsub6 : EW ∪ ((Triples M \ F).biUnion fun t => (t ∩ W).powersetCard 2) ⊆ W.powersetCard 2 := by
          refine union_subset (fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2, pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1⟩) ?_
          intro e he; obtain ⟨t, _, het⟩ := mem_biUnion.mp he
          have h2 := mem_powersetCard.mp het
          exact mem_powersetCard.mpr ⟨h2.1.trans inter_subset_right, h2.2⟩
        have hcap := card_le_card hsub6
        rw [card_union_of_disjoint hdisj_EW, card_powersetCard, hW4] at hcap
        have h42 : (4 : ℕ).choose 2 = 6 := by decide
        omega
    -- Case B2: ∃ v ∈ W \ high M!
    have hex_v : ∃ v ∈ W, v ∉ high M := by
      by_contra! hall; exact hWhigh hall
    obtain ⟨v, hvW, hv_nh⟩ := hex_v
    have hrv5 : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
    have hdv_pos : 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => v ∈ e ∧ e ⊆ W).card := hdeg2 v hvW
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
    have hh1_props : rd M A h1 = 5 ∧ pd M h1 = 7 ∧ td M h1 = 2 ∧ ac A h1 = 2 ∧ (used c A h1).card = 4 := by
      have hrh : rd M A h1 = 5 := (mem_filter.mp (hW hh1W)).2
      have := (mem_filter.mp hv_load3.2.1).2; have := h7 h1; have := d_bound hC h1; have := rd_add_ac hA h1
      have huc := used_card hc hA h1
      exact ⟨hrh, by omega, by omega, by omega, by omega⟩
    have hh1_used : used c A h1 = univ \ used c A v := by
      obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem1
      have hu := no_add hA hm hcard heP heN
      have hdisj : Disjoint (used c A v) (used c A h1) := by
        have h := card_union_add_card_inter (used c A v) (used c A h1)
        rw [hu, card_univ, Fintype.card_fin, huv3, hh1_props.2.2.2.2] at h
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
      ext i; simp only [mem_sdiff, mem_univ, true_and]
      exact ⟨fun hi hv => disjoint_left.mp hdisj hv hi, fun hnv => (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left hnv⟩
    -- Extract the 2 absorbed edges ({h1, z1}, i1), ({h1, z2}, i2) ∈ A!
    obtain ⟨p1, p2, hp12, hai_eq⟩ := card_eq_two.mp hh1_props.2.2.2.1
    have hp1_ai : p1 ∈ ai A h1 := by rw [hai_eq]; simp
    have hp2_ai : p2 ∈ ai A h1 := by rw [hai_eq]; simp
    obtain ⟨z1, hh1z1, hp1_eq⟩ := ends (pair2 (hA.1 p1 (mem_filter.mp hp1_ai).1).1) (mem_filter.mp hp1_ai).2
    obtain ⟨z2, hh1z2, hp2_eq⟩ := ends (pair2 (hA.1 p2 (mem_filter.mp hp2_ai).1).1) (mem_filter.mp hp2_ai).2
    have hz12 : z1 ≠ z2 := fun h => (hA.2 p1 (mem_filter.mp hp1_ai).1 p2 (mem_filter.mp hp2_ai).1 hp12).1
      (hp1_eq.trans (h ▸ hp2_eq.symm))
    have hmate_props (p : Entry) (z : V) (hp_ai : p ∈ ai A h1) (hp_eq : p.1 = {h1, z}) :
        rd M A z ≥ 4 ∧ used c A v ⊆ used c A z ∧ p.2 ∈ used c A z ∧ p.2 ∉ used c A v ∧
        4 ≤ (used c A z).card ∧ z ∉ nb (remaining M A) v := by
      have hpA := (mem_filter.mp hp_ai).1
      have hp_pair : (({h1, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp_eq ⊢; rwa [← hp_eq]
      have hip_h1 : p.2 ∈ used c A h1 := mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩)
      have hip_not_v : p.2 ∉ used c A v := by rw [hh1_used] at hip_h1; exact (mem_sdiff.mp hip_h1).2
      have hrz4 : 4 ≤ rd M A z := by have := swap_rd_le7 h7 hA hm hrem1 hp_pair hip_not_v; omega
      have hrec := recolor_no_common_free7 h7 hA hm hrem1 hp_pair hip_not_v
      have hv_sub_z : used c A v ⊆ used c A z := fun j hj => by
        have hnot_h1 : j ∉ used c A h1 := by rw [hh1_used]; simp [hj]
        exact (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_left hnot_h1
      have hip_z : p.2 ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩)
      have huz4 : 4 ≤ (used c A z).card := by
        have h := card_le_card (insert_subset_iff.mpr ⟨hip_z, hv_sub_z⟩)
        rw [card_insert_of_notMem hip_not_v, huv3] at h; exact h
      have hz_not_nb : z ∉ nb (remaining M A) v := fun hnb => by
        obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hnb)
        have hu := no_add hA hm hcard heP heN
        have hzu : used c A z = univ := by rw [← union_eq_right.mpr hv_sub_z, hu]
        have h7z : (used c A z).card = 7 := by rw [hzu, card_univ, Fintype.card_fin]
        have := load_bound_nine hC h7 hc hA z; omega
      exact ⟨hrz4, hv_sub_z, hip_z, hip_not_v, huz4, hz_not_nb⟩
    have hm1 := hmate_props p1 z1 hp1_ai hp1_eq
    have hm2 := hmate_props p2 z2 hp2_ai hp2_eq
    -- Subcase B2a: v ∈ VF!
    by_cases hvVF : v ∈ VF
    · have hv_td3 : td M v = 3 := by have := hVF_td v hvVF; have := d_bound hC v; have := hv_load3.1; change td M v + (pd M v - 5) = 3 at this; omega
      have hv_pd5 : pd M v = 5 := by have := rd_add_ac hA v; have := hv_load3.1; change td M v + (pd M v - 5) = 3 at this; omega
      have hnb_eq_O : nb (remaining M A) v = O := by
        apply eq_of_subset_of_card_le
        · intro w hw; refine mem_sdiff.mpr ⟨mem_univ _, fun hwVF => hno_pair_VF hvVF hwVF (mem_sdiff.mp (mem_nb.mp hw)).1⟩
        · rw [nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) v]; change O.card ≤ rd M A v; omega
      -- Since z1 ∉ nb v = O, z1 ∈ VF!
      have hz1_VF : z1 ∈ VF := by by_contra h; exact hm1.2.2.2.2.2 (hnb_eq_O.symm ▸ mem_sdiff.mpr ⟨mem_univ _, h⟩)
      -- Then td z1 = 3, pd z1 = 5, rd z1 = 4, ac z1 = 1!
      have hz1_ac1 : ac A z1 = 1 := by
        have hpos : 1 ≤ ac A z1 := card_pos.mpr ⟨p1, mem_filter.mpr ⟨(mem_filter.mp hp1_ai).1, by rw [hp1_eq]; simp⟩⟩
        have := hVF_pd z1 hz1_VF; have := rd_add_ac hA z1; have := hm1.1; omega
      have hz1_td3 : td M z1 = 3 := by
        have := hVF_td z1 hz1_VF; have := d_bound hC z1; have := rd_add_ac hA z1; have := hm1.1; omega
      -- Since pc A z1 = {p1.2} and p1.2 ∉ used c A v, ALL 3 colors of used c A v = tc c v lie in tc c z1!
      have hv_ac0 : ac A v = 0 := by have := rd_add_ac hA v; omega
      have hv_tc_sub : tc c v ⊆ tc c z1 := fun j hj => by
        have hjz : j ∈ used c A z1 := hm1.2.1 (mem_union_left _ hj)
        rcases mem_union.mp hjz with htc | hpc
        · exact htc
        · obtain ⟨q, hqA, hz1q, hqj⟩ := mem_pc.mp hpc
          have hq_eq : q = p1 := card_le_one.mp (le_of_eq hz1_ac1) q (mem_filter.mpr ⟨hqA, hz1q⟩)
            p1 (mem_filter.mpr ⟨(mem_filter.mp hp1_ai).1, by rw [hp1_eq]; simp⟩)
          have : p1.2 ∈ used c A v := by rw [← hq_eq, hqj]; exact mem_union_left _ hj
          exact (hm1.2.2.2.1 this).elim
      -- Since td M v = 3 = td_F v and td M z1 = 3 = td_F z1, all triples through v and z1 lie in F!
      -- And c is injective on F, so v and z1 share ALL 3 Fano lines — contradicting linearity (since z1 ≠ v)!
      have hz1_ne_v : z1 ≠ v := fun h => (mem_sdiff.mp hrem1).2 (mem_image.mpr ⟨p1, (mem_filter.mp hp1_ai).1, by rw [hp1_eq, h, pair_comm]⟩)
      have hall_F (w : V) (hwVF : w ∈ VF) (hw3 : td M w = 3) (T : ↑(Triples M)) (hwT : w ∈ T.1) : T.1 ∈ F := by
        have heq : F.filter (w ∈ ·) = (Triples M).filter (w ∈ ·) :=
          eq_of_subset_of_card_le (filter_subset_filter _ hFT) (by rw [htdF3 w hwVF]; exact le_of_eq hw3)
        exact (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨T.2, hwT⟩)).1
      have hsub_t : (Triples M).filter (v ∈ ·) ⊆ (Triples M).filter (z1 ∈ ·) := fun t ht => by
        obtain ⟨htT, hvt⟩ := mem_filter.mp ht
        have hc_in : c ⟨t, htT⟩ ∈ tc c z1 := hv_tc_sub (mem_tc.mpr ⟨⟨t, htT⟩, hvt, rfl⟩)
        obtain ⟨T', hz1T', hc_eq⟩ := mem_tc.mp hc_in
        have hTeq : (⟨t, htT⟩ : ↑(Triples M)) = T' :=
          hc_F_inj (mem_filter.mpr ⟨mem_attach _ _, hall_F v hvVF hv_td3 ⟨t, htT⟩ hvt⟩)
            (mem_filter.mpr ⟨mem_attach _ _, hall_F z1 hz1_VF hz1_td3 T' hz1T'⟩) hc_eq.symm
        have hval : t = T'.1 := congrArg Subtype.val hTeq
        exact mem_filter.mpr ⟨htT, hval.symm ▸ hz1T'⟩
      obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by change 1 < td M v; omega : 1 < ((Triples M).filter (v ∈ ·)).card)
      have hsub2 : ({v, z1} : B) ⊆ t1 ∩ t2 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
        · exact mem_inter.mpr ⟨(mem_filter.mp (hsub_t ht1)).2, (mem_filter.mp (hsub_t ht2)).2⟩
      have hc' := (card_le_card hsub2).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 ht12)
      rw [card_pair hz1_ne_v.symm] at hc'; omega
    -- Subcase B2b: v ∈ O!
    · have hvO : v ∈ O := mem_sdiff.mpr ⟨mem_univ _, hvVF⟩
      have hh1O : h1 ∈ O := (mem_erase.mp (hhigh_sub hv_load3.2.1)).2
      have hh2O : h2 ∈ O := (mem_erase.mp (hhigh_sub hv_load3.2.2)).2
      -- Neither z1 nor z2 can lie in VF (else pd z = 5 to ALL of O, ac z = 1 only to h1, so {v, z} ∈ remaining M A)!
      have hnot_VF (p : Entry) (z : V) (hp_ai : p ∈ ai A h1) (hp_eq : p.1 = {h1, z})
          (hrz4 : 4 ≤ rd M A z) (hz_not_nb : z ∉ nb (remaining M A) v) : z ∈ O := by
        refine mem_sdiff.mpr ⟨mem_univ _, fun hzVF => ?_⟩
        have hacz1 : ac A z = 1 := by
          have hpos : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨(mem_filter.mp hp_ai).1, by rw [hp_eq]; simp⟩⟩
          have := hVF_pd z hzVF; have := rd_add_ac hA z; omega
        have hpz5 : pd M z = 5 := by have := hVF_pd z hzVF; have := rd_add_ac hA z; omega
        have hnbP_eq : nb (Pairs M) z = O := eq_of_subset_of_card_le
          (fun w hw => mem_sdiff.mpr ⟨mem_univ _, fun hwVF => hno_pair_VF hzVF hwVF (mem_nb.mp hw)⟩)
          (by rw [nb_card (E := Pairs M) (fun _ => pair2) z]; change O.card ≤ pd M z; omega)
        have hvz_P : ({v, z} : B) ∈ Pairs M := by rw [pair_comm]; exact mem_nb.mp (hnbP_eq.symm ▸ hvO)
        have hvz_notA : ({v, z} : B) ∉ A.image Prod.fst := fun h => by
          obtain ⟨q, hqA, hq1⟩ := mem_image.mp h
          have hq_eq : q = p := card_le_one.mp (le_of_eq hacz1) q (mem_filter.mpr ⟨hqA, by rw [hq1]; simp⟩)
            p (mem_filter.mpr ⟨(mem_filter.mp hp_ai).1, by rw [hp_eq]; simp⟩)
          have hv_in : v ∈ ({h1, z} : B) := by rw [← hp_eq, ← hq_eq, hq1]; simp
          rcases mem_insert.mp hv_in with h1' | h2'
          · exact hvh1 h1'.symm
          · exact mem_pair_ne hvz_P (mem_singleton.mp h2')
        exact hz_not_nb (mem_nb.mpr (mem_sdiff.mpr ⟨hvz_P, hvz_notA⟩))
      have hz1O : z1 ∈ O := hnot_VF p1 z1 hp1_ai hp1_eq hm1.1 hm1.2.2.2.2.2
      have hz2O : z2 ∈ O := hnot_VF p2 z2 hp2_ai hp2_eq hm2.1 hm2.2.2.2.2.2
      -- {v, h1, h2, z1, z2} are 5 distinct elements of O, so O = {v, h1, h2, z1, z2}!
      have hv_ne_z1 : v ≠ z1 := fun h => (mem_sdiff.mp hrem1).2 (mem_image.mpr ⟨p1, (mem_filter.mp hp1_ai).1, by rw [hp1_eq, h, pair_comm]⟩)
      have hv_ne_z2 : v ≠ z2 := fun h => (mem_sdiff.mp hrem1).2 (mem_image.mpr ⟨p2, (mem_filter.mp hp2_ai).1, by rw [hp2_eq, h, pair_comm]⟩)
      have hh2_ne_z1 : h2 ≠ z1 := fun h => hm1.2.2.2.2.2 (h ▸ mem_nb.mpr hrem2)
      have hh2_ne_z2 : h2 ≠ z2 := fun h => hm2.2.2.2.2.2 (h ▸ mem_nb.mpr hrem2)
      have hO_eq : O = {v, h1, h2, z1, z2} := (eq_of_subset_of_card_le
        (by simp [insert_subset_iff, hvO, hh1O, hh2O, hz1O, hz2O])
        (by rw [card_insert_of_notMem (by simp [hvh1.symm, hvh2.symm, hv_ne_z1, hv_ne_z2]),
                card_insert_of_notMem (by simp [hh12, hh1z1.symm, hh1z2.symm]),
                card_insert_of_notMem (by simp [hh2_ne_z1, hh2_ne_z2]),
                card_pair hz12, hO5])).symm
      -- h1 has td M h1 = 2 triples in Triples M \ F, each meeting O.erase h1 in ≥ 1 vertex!
      -- Neither v, z1, nor z2 can share a triple with h1 (since {h1, v}, {h1, z1}, {h1, z2} ∈ Pairs M)!
      -- So BOTH triples of h1 MUST contain h2, contradicting linearity!
      obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by change 1 < td M h1; omega : 1 < ((Triples M).filter (h1 ∈ ·)).card)
      have h_in_h2 (t : B) (ht : t ∈ (Triples M).filter (h1 ∈ ·)) : h2 ∈ t := by
        obtain ⟨htT, hh1t⟩ := mem_filter.mp ht
        have ht_notF : t ∉ F := fun hf => (mem_sdiff.mp hh1O).2 (mem_biUnion.mpr ⟨t, hf, hh1t⟩)
        have hge2 := hout_O_ge2 (mem_sdiff.mpr ⟨htT, ht_notF⟩)
        have hex : ((t ∩ O).erase h1).Nonempty := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hh1t, hh1O⟩)]; omega)
        obtain ⟨w, hw⟩ := hex
        have hwh1 := (mem_erase.mp hw).1
        have hwt := (mem_inter.mp (mem_erase.mp hw).2).1
        have hwO := (mem_inter.mp (mem_erase.mp hw).2).2
        have hno_pair (u : V) (hp : ({h1, u} : B) ∈ Pairs M) : u ∉ t := fun hut => by
          have hne : ({h1, u} : B) ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t htT; rw [h] at c1; omega
          have hsub : ({h1, u} : B) ⊆ ({h1, u} : B) ∩ t := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl; exact mem_inter.mpr ⟨by simp, hh1t⟩; exact mem_inter.mpr ⟨by simp, hut⟩
          have hc' := (card_le_card hsub).trans
            (Core.linear hC {h1, u} (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp htT).1) hne)
          rw [card_pair (mem_pair_ne hp)] at hc'; omega
        rw [hO_eq] at hwO; simp only [mem_insert, mem_singleton] at hwO
        rcases hwO with h | h | h | h | h
        · rw [h] at hwt; exact (hno_pair v (by rw [pair_comm]; exact (mem_sdiff.mp hrem1).1) hwt).elim
        · exact (hwh1 h).elim
        · rwa [← h]
        · rw [h] at hwt; exact (hno_pair z1 (hp1_eq ▸ (hA.1 p1 (mem_filter.mp hp1_ai).1).1) hwt).elim
        · rw [h] at hwt; exact (hno_pair z2 (hp2_eq ▸ (hA.1 p2 (mem_filter.mp hp2_ai).1).1) hwt).elim
      have hsub : ({h1, h2} : B) ⊆ t1 ∩ t2 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
        · exact mem_inter.mpr ⟨h_in_h2 t1 ht1, h_in_h2 t2 ht2⟩
      have hc' := (card_le_card hsub).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 ht12)
      rw [card_pair hh12] at hc'; omega
  refine ⟨7, by decide, c, classes A, hc, Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he; exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf) (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he; exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn
    apply disjoint_left.mpr; intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj) (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]; exact hrd5 x
  · change ForestOn (HardEdges M (Pairs M \ (univ : Finset I).biUnion (classes A)) 7)
      (Tight (Pairs M \ (univ : Finset I).biUnion (classes A)) 5)
    rw [absorbed_eq]; exact hforest

set_option maxHeartbeats 1600000 in
/-- Case 2C: OneEleven (Triples M) yields a MatchCertificate via k = 7 paired coloring. -/
theorem certificate_of_one_eleven {L M : S} (hC : Core L M) (h7 : ∀ v, pd M v ≤ 7)
    (h11 : E19SixPalette.OneEleven (Triples M)) : MatchCertificate M := by
  obtain ⟨hT12, tstar, htstar, hmeet_all⟩ := h11
  let U := (univ : B) \ tstar
  have htstar3 : tstar.card = 3 := h3_triples hC tstar htstar
  have hU9 : U.card = 9 := by dsimp [U]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, htstar3]
  -- Sum of td on tstar = 3 + 11 = 14 → every w ∈ tstar has td M w ≥ 4, pd M w ≤ 3, w ∉ high M!
  have hsum_tstar : ∑ w ∈ tstar, td M w = 14 := by
    have hcount := E19H4R1Analytic.block_inter_deg_eq (hlin_triples hC) htstar
    rw [filter_true_of_mem hmeet_all, card_erase_of_mem htstar, hT12] at hcount
    have hge1 (w : V) (hw : w ∈ tstar) : 1 ≤ td M w := card_pos.mpr ⟨tstar, mem_filter.mpr ⟨htstar, hw⟩⟩
    have hsub : ∑ w ∈ tstar, (td M w - 1) + tstar.card = ∑ w ∈ tstar, td M w := by
      calc ∑ w ∈ tstar, (td M w - 1) + tstar.card
          = ∑ w ∈ tstar, (td M w - 1) + ∑ _w ∈ tstar, 1 := by simp
        _ = ∑ w ∈ tstar, ((td M w - 1) + 1) := by rw [← sum_add_distrib]
        _ = ∑ w ∈ tstar, td M w := sum_congr rfl fun w hw => Nat.sub_add_cancel (hge1 w hw)
    change 11 = ∑ w ∈ tstar, (td M w - 1) at hcount
    omega
  have htstar_td4 (w : V) (hw : w ∈ tstar) : 4 ≤ td M w := by
    rw [← add_sum_erase tstar (td M) hw] at hsum_tstar
    have hrest : ∑ x ∈ tstar.erase w, td M x ≤ 10 := by
      calc _ ≤ ∑ _x ∈ tstar.erase w, 5 := sum_le_sum fun x _ => by have := d_bound hC x; omega
        _ = 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hw, htstar3]
    omega
  have htstar_pd3 (w : V) (hw : w ∈ tstar) : pd M w ≤ 3 := by
    have := htstar_td4 w hw; have := d_bound hC w; omega
  -- Every u ∈ U has td M u ≤ 3 (each triple through u hits a distinct vertex of tstar)!
  have hU_td3 (u : V) (hu : u ∈ U) : td M u ≤ 3 := by
    have hu_not : u ∉ tstar := (mem_sdiff.mp hu).2
    let Tu := (Triples M).filter (u ∈ ·)
    have hex (t : ↑Tu) : ∃ w ∈ tstar, w ∈ t.1 := by
      have hne : t.1 ≠ tstar := fun h => hu_not (h ▸ (mem_filter.mp t.2).2)
      obtain ⟨w, hw⟩ := hmeet_all t.1 (mem_erase.mpr ⟨hne, (mem_filter.mp t.2).1⟩)
      exact ⟨w, (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩
    choose f hf1 hf2 using hex
    have hinj : Function.Injective f := fun t1 t2 heq => Subtype.ext <| by
      by_contra h12'
      have hne : u ≠ f t1 := fun h => hu_not (h ▸ hf1 t1)
      have hsub : ({u, f t1} : B) ⊆ t1.1 ∩ t2.1 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp t1.2).2, (mem_filter.mp t2.2).2⟩
        · exact mem_inter.mpr ⟨hf2 t1, heq ▸ hf2 t2⟩
      have hc' := (card_le_card hsub).trans (hlin_triples hC t1.1 (mem_filter.mp t1.2).1 t2.1 (mem_filter.mp t2.2).1 h12')
      rw [card_pair hne] at hc'; omega
    have hle : Tu.card ≤ tstar.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (fun t : ↑Tu => (⟨f t, hf1 t⟩ : ↑tstar))
        (fun t1 t2 h => hinj (congrArg Subtype.val h))
    rw [htstar3] at hle; exact hle
  -- Sum of td on U = 36 - 14 = 22!
  have hsum_U : ∑ u ∈ U, td M u = 22 := by
    have hs := sum_sdiff (subset_univ tstar) (f := td M)
    rw [sum_td_all hC, hT12, hsum_tstar] at hs
    change ∑ u ∈ U, td M u + 14 = 3 * 12 at hs; omega
  obtain ⟨v9, hv9_td1⟩ := td_v9_le1 hC
  have hv9U : v9 ∈ U := mem_sdiff.mpr ⟨mem_univ _, fun h => by have := htstar_td4 v9 h; omega⟩
  have hhigh_sub_U : high M ⊆ U.erase v9 := fun x hx => by
    have h9x := (mem_filter.mp hx).2; have h7x := h7 x
    exact mem_erase.mpr ⟨fun h => by subst h; omega,
      mem_sdiff.mpr ⟨mem_univ _, fun h => by have := htstar_pd3 x h; have := d_bound hC x; omega⟩⟩
  -- At most 3 vertices in U.erase v9 have td M u ≤ 2!
  have hlow2_le3 : ((U.erase v9).filter fun u => td M u ≤ 2).card ≤ 3 := by
    let Low := (U.erase v9).filter fun u => td M u ≤ 2
    have hsplit : ∑ u ∈ U.erase v9, td M u = 21 := by
      rw [← add_sum_erase U (td M) hv9U, hv9_td1] at hsum_U; omega
    rw [← sum_sdiff (filter_subset (fun u => td M u ≤ 2) (U.erase v9))] at hsplit
    have h1 : ∑ u ∈ Low, td M u ≤ 2 * Low.card := by
      calc _ ≤ ∑ _u ∈ Low, 2 := sum_le_sum fun u hu => (mem_filter.mp hu).2
        _ = 2 * Low.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ u ∈ (U.erase v9) \ Low, td M u ≤ 3 * ((U.erase v9) \ Low).card := by
      calc _ ≤ ∑ _u ∈ (U.erase v9) \ Low, 3 := sum_le_sum fun u hu => hU_td3 u (mem_erase.mp (mem_sdiff.mp hu).1).2
        _ = 3 * ((U.erase v9) \ Low).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsd := card_sdiff_add_card_eq_card (filter_subset (fun u => td M u ≤ 2) (U.erase v9))
    rw [card_erase_of_mem hv9U, hU9] at hsd
    change ∑ u ∈ (U.erase v9) \ Low, td M u + ∑ u ∈ Low, td M u = 21 at hsplit
    change ((U.erase v9) \ Low).card + Low.card = 8 at hsd
    change Low.card ≤ 3
    omega
  have hhigh_le3 : (high M).card ≤ 3 := by
    have hsub : high M ⊆ (U.erase v9).filter fun u => td M u ≤ 2 := fun x hx =>
      mem_filter.mpr ⟨hhigh_sub_U hx, by have := (mem_filter.mp hx).2; have := h7 x; have := d_bound hC x; omega⟩
    exact (card_le_card hsub).trans hlow2_le3
  -- Paired 7-coloring c and optimal absorption A!
  have hfull12 : (Triples M).card = 12 → ((Triples M).biUnion id).card = 12 := fun _ => by
    have htr : Triples M = Triples L := Core.triples hC; rw [htr]; exact Core.full hC
  obtain ⟨c, hc, hpaired⟩ := E19SevenPalette.seven_coloring (Triples M) (le_of_eq hT12) hfull12 (h3_triples hC) (hlin_triples hC)
  obtain ⟨A, hA, hm, hcard⟩ := best c
  have hrd5 : ∀ x : V, rd M A x ≤ 5 := degree_five_of_three_high hC h7 hhigh_le3 hc hpaired hA hm hcard
  -- Helper: for any u ∈ U with rd M A u = 5, |(nb (remaining M A) u) ∩ U| ≥ 2 + td M u!
  have hnb_U_ge (u : V) (huU : u ∈ U) (hru5 : rd M A u = 5) :
      2 + td M u ≤ (nb (remaining M A) u ∩ U).card := by
    have hu_not : u ∉ tstar := (mem_sdiff.mp huU).2
    let Tu := (Triples M).filter (u ∈ ·)
    -- The td M u triples through u hit td M u distinct vertices of tstar, none of which can be in nb (remaining M A) u!
    have hex (t : ↑Tu) : ∃ w ∈ tstar, w ∈ t.1 := by
      have hne : t.1 ≠ tstar := fun h => hu_not (h ▸ (mem_filter.mp t.2).2)
      obtain ⟨w, hw⟩ := hmeet_all t.1 (mem_erase.mpr ⟨hne, (mem_filter.mp t.2).1⟩)
      exact ⟨w, (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩
    choose f hf1 hf2 using hex
    have hinj : Function.Injective f := fun t1 t2 heq => Subtype.ext <| by
      by_contra h12'
      have hne : u ≠ f t1 := fun h => hu_not (h ▸ hf1 t1)
      have hsub : ({u, f t1} : B) ⊆ t1.1 ∩ t2.1 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp t1.2).2, (mem_filter.mp t2.2).2⟩
        · exact mem_inter.mpr ⟨hf2 t1, heq ▸ hf2 t2⟩
      have hc' := (card_le_card hsub).trans (hlin_triples hC t1.1 (mem_filter.mp t1.2).1 t2.1 (mem_filter.mp t2.2).1 h12')
      rw [card_pair hne] at hc'; omega
    let Hit := Tu.attach.image f
    have hHit_card : Hit.card = td M u := by rw [card_image_of_injective _ hinj, card_attach]
    have hHit_sub : Hit ⊆ tstar := fun w hw => by obtain ⟨t, _, rfl⟩ := mem_image.mp hw; exact hf1 t
    have hnb_ts_sub : nb (remaining M A) u ∩ tstar ⊆ tstar \ Hit := fun w hw => by
      obtain ⟨hwnb, hwts⟩ := mem_inter.mp hw
      refine mem_sdiff.mpr ⟨hwts, fun hwH => ?_⟩
      obtain ⟨t, _, rfl⟩ := mem_image.mp hwH
      have hp := (mem_sdiff.mp (mem_nb.mp hwnb)).1
      have htT := (mem_filter.mp t.2).1
      have hne : ({u, f t} : B) ≠ t.1 := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t.1 htT; rw [h] at c1; omega
      have hsub : ({u, f t} : B) ⊆ ({u, f t} : B) ∩ t.1 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact mem_inter.mpr ⟨by simp, (mem_filter.mp t.2).2⟩; exact mem_inter.mpr ⟨by simp, hf2 t⟩
      have hc' := (card_le_card hsub).trans
        (Core.linear hC {u, f t} (Core.subset hC (mem_filter.mp hp).1) t.1 (Core.subset hC (mem_filter.mp htT).1) hne)
      rw [card_pair (mem_pair_ne hp)] at hc'; omega
    have hts_le : (nb (remaining M A) u ∩ tstar).card ≤ 3 - td M u := by
      have h := card_le_card hnb_ts_sub
      rw [card_sdiff_of_subset hHit_sub, htstar3, hHit_card] at h; exact h
    have hsp := card_sdiff_add_card_inter (nb (remaining M A) u) tstar
    have heq : nb (remaining M A) u \ tstar = nb (remaining M A) u ∩ U := by ext w; simp [U]
    rw [heq, nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) u] at hsp
    change (nb (remaining M A) u ∩ U).card + (nb (remaining M A) u ∩ tstar).card = rd M A u at hsp
    have := hU_td3 u huU
    omega
  -- Prove ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5)!
  have hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
    intro W hW hWne
    by_contra hno; push Not at hno
    have hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card :=
      fun x hx => by have := hno x hx; omega
    have hload_le4 (v : V) (hvW : v ∈ W) : Load M (12 - 7) v ≤ 4 := by
      have hrv : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
      have := rd_add_ac hA v; have := h7 v; have := d_bound hC v; change td M v + (pd M v - 5) ≤ 4; omega
    have hload_eq4 (v : V) (hvW : v ∈ W) : Load M (12 - 7) v = 4 ↔ v ∈ high M := by
      have hrv : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
      have := rd_add_ac hA v; have := h7 v; have := d_bound hC v
      change td M v + (pd M v - 5) = 4 ↔ v ∈ univ.filter fun x => 9 ≤ pd M x + td M x
      simp only [mem_filter, mem_univ, true_and]; omega
    have hW_sub_U : W ⊆ U := fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hts => by
      have hrx : rd M A x = 5 := (mem_filter.mp (hW hx)).2
      have := htstar_pd3 x hts; have := rd_add_ac hA x; omega⟩
    -- W ⊆ high M is impossible (|high M| ≤ 3, so W would be a triangle → 3 + 3 + 3 = 9 > 7)!
    have hnot_Whigh : ¬ W ⊆ high M := fun hWhigh => by
      obtain ⟨u, hu⟩ := hWne
      obtain ⟨e1, he1, e2, he2, h12'⟩ := one_lt_card.mp (by have := hdeg2 u hu; omega : 1 < ((HardEdges M (remaining M A) 7).filter fun e => u ∈ e ∧ e ⊆ W).card)
      obtain ⟨he1H, hu1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hu2, he2W⟩ := mem_filter.mp he2
      obtain ⟨v1, huv1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hu1
      obtain ⟨v2, huv2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hu2
      have hv12 : v1 ≠ v2 := fun h => h12' (he1_eq.trans (h ▸ he2_eq.symm))
      have hW3 : W.card = 3 := by
        have hsub : ({u, v1, v2} : B) ⊆ W := by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨hu, he1W (by rw [he1_eq]; simp), he2W (by rw [he2_eq]; simp)⟩
        have hge := card_le_card hsub; rw [card_insert_of_notMem (by simp [huv1.symm, huv2.symm]), card_pair hv12] at hge
        have hle := (card_le_card hWhigh).trans hhigh_le3; omega
      have hWeq : W = {u, v1, v2} := (eq_of_subset_of_card_le
        (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hu, he1W (by rw [he1_eq]; simp), he2W (by rw [he2_eq]; simp)⟩)
        (by rw [card_insert_of_notMem (by simp [huv1.symm, huv2.symm]), card_pair hv12, hW3])).symm
      have hF3 (x : V) (hx : x ∈ W) : ((univ : Finset I) \ used c A x).card = 3 := by
        have hrx : rd M A x = 5 := (mem_filter.mp (hW hx)).2
        have := (mem_filter.mp (hWhigh hx)).2; have := h7 x; have := d_bound hC x; have := rd_add_ac hA x
        have huc := used_card hc hA x
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
      have hadj (x y : V) (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) : ({x, y} : B) ∈ remaining M A := by
        have hsub : ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W) ⊆ (W.erase x).image (fun z => ({x, z} : B)) := fun e he => by
          obtain ⟨heH, hxe, heW⟩ := mem_filter.mp he
          obtain ⟨z, hxz, rfl⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp heH).1).1) hxe
          exact mem_image.mpr ⟨z, mem_erase.mpr ⟨hxz, heW (by simp)⟩, rfl⟩
        have hcard2 : ((W.erase x).image (fun z => ({x, z} : B))).card ≤ 2 := card_image_le.trans (by rw [card_erase_of_mem hx, hW3])
        have heq := eq_of_subset_of_card_le hsub (by have := hdeg2 x hx; omega)
        exact (mem_filter.mp (mem_filter.mp (heq.symm ▸ mem_image.mpr ⟨y, mem_erase.mpr ⟨hxy.symm, hy⟩, rfl⟩)).1).1
      have hFdisj (x y : V) (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
          Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) := by
        rw [disjoint_left]; intro i hi1 hi2
        obtain ⟨heP, heN⟩ := mem_sdiff.mp (hadj x y hx hy hxy)
        exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).elim (mem_sdiff.mp hi1).2 (mem_sdiff.mp hi2).2
      have hv1W : v1 ∈ W := by rw [hWeq]; simp
      have hv2W : v2 ∈ W := by rw [hWeq]; simp
      have h9 : (((univ : Finset I) \ used c A u) ∪ ((univ : Finset I) \ used c A v1) ∪ ((univ : Finset I) \ used c A v2)).card = 9 := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hFdisj u v2 hu hv2W huv2.symm, hFdisj v1 v2 hv1W hv2W hv12⟩),
            card_union_of_disjoint (hFdisj u v1 hu hv1W huv1.symm), hF3 u hu, hF3 v1 hv1W, hF3 v2 hv2W]
      have hle7 := card_le_univ (((univ : Finset I) \ used c A u) ∪ ((univ : Finset I) \ used c A v1) ∪ ((univ : Finset I) \ used c A v2))
      rw [Fintype.card_fin] at hle7; omega
    -- Helper: given ANY v ∈ W \ high M, extract its 2 hard neighbors h1, h2 ∈ W ∩ high M and their 4 mates z1,z2,z3,z4!
    have analyze_v (v : V) (hvW : v ∈ W) (hv_nh : v ∉ high M) :
        ∃ h1 h2 : V, h1 ≠ h2 ∧ h1 ∈ W ∧ h2 ∈ W ∧ h1 ∈ high M ∧ h2 ∈ high M ∧
        ({v, h1} : B) ∈ remaining M A ∧ ({v, h2} : B) ∈ remaining M A ∧
        (used c A v).card = 3 ∧ used c A h1 = univ \ used c A v ∧ used c A h2 = univ \ used c A v ∧
        ∃ Z12 Z34 : B, Z12.card = 2 ∧ Z34.card = 2 ∧
          (∀ z ∈ Z12, z ∈ U ∧ 4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧ 4 ≤ (used c A z).card ∧
            z ∉ nb (remaining M A) v ∧ z ≠ v ∧ ({h1, z} : B) ∉ remaining M A ∧
            ∃ i ∈ used c A h1, (({h1, z} : B), i) ∈ A) ∧
          (∀ z ∈ Z34, z ∈ U ∧ 4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧ 4 ≤ (used c A z).card ∧
            z ∉ nb (remaining M A) v ∧ z ≠ v ∧ ({h2, z} : B) ∉ remaining M A ∧
            ∃ i ∈ used c A h2, (({h2, z} : B), i) ∈ A) ∧
          (∀ z ∈ Z12 ∩ Z34, z ∈ high M ∧ z ≠ h1 ∧ z ≠ h2) := by
      have hrv5 : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
      obtain ⟨e1, he1, e2, he2, he12⟩ := one_lt_card.mp (by have := hdeg2 v hvW; omega :
        1 < ((HardEdges M (remaining M A) 7).filter fun e => v ∈ e ∧ e ⊆ W).card)
      obtain ⟨he1H, hv1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hv2, he2W⟩ := mem_filter.mp he2
      obtain ⟨h1, hvh1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hv1
      obtain ⟨h2, hvh2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hv2
      have hh12 : h1 ≠ h2 := fun h => he12 (he1_eq.trans (h ▸ he2_eq.symm))
      have hh1W : h1 ∈ W := he1W (by rw [he1_eq]; simp)
      have hh2W : h2 ∈ W := he2W (by rw [he2_eq]; simp)
      have hrem1 : ({v, h1} : B) ∈ remaining M A := he1_eq ▸ (mem_filter.mp he1H).1
      have hrem2 : ({v, h2} : B) ∈ remaining M A := he2_eq ▸ (mem_filter.mp he2H).1
      have hlv3 : Load M (12 - 7) v = 3 ∧ h1 ∈ high M ∧ h2 ∈ high M := by
        have hlv_le3 : Load M (12 - 7) v ≤ 3 := by have := hload_le4 v hvW; have := (hload_eq4 v hvW).not.mpr hv_nh; omega
        have h7_1 := (mem_filter.mp he1H).2; rw [he1_eq, sum_pair hvh1.symm] at h7_1
        have h7_2 := (mem_filter.mp he2H).2; rw [he2_eq, sum_pair hvh2.symm] at h7_2
        have := hload_le4 h1 hh1W; have := hload_le4 h2 hh2W
        exact ⟨by omega, (hload_eq4 h1 hh1W).mp (by omega), (hload_eq4 h2 hh2W).mp (by omega)⟩
      have huv3 : (used c A v).card = 3 := by
        have := hlv3.1; change td M v + (pd M v - 5) = 3 at this
        have := rd_add_ac hA v; rw [used_card hc hA v]; omega
      have h_hprops (h : V) (hhW : h ∈ W) (hhh : h ∈ high M) (hrem : ({v, h} : B) ∈ remaining M A) :
          ac A h = 2 ∧ used c A h = univ \ used c A v := by
        have hrh : rd M A h = 5 := (mem_filter.mp (hW hhW)).2
        have := (mem_filter.mp hhh).2; have := h7 h; have := d_bound hC h; have := rd_add_ac hA h
        have huc := used_card hc hA h
        obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
        have hu := no_add hA hm hcard heP heN
        have hdisj : Disjoint (used c A v) (used c A h) := by
          have hs := card_union_add_card_inter (used c A v) (used c A h)
          rw [hu, card_univ, Fintype.card_fin, huv3] at hs
          exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
        refine ⟨by omega, ?_⟩
        ext i; simp only [mem_sdiff, mem_univ, true_and]
        exact ⟨fun hi hv => disjoint_left.mp hdisj hv hi, fun hnv => (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left hnv⟩
      obtain ⟨hac1, hu1⟩ := h_hprops h1 hh1W hlv3.2.1 hrem1
      obtain ⟨hac2, hu2⟩ := h_hprops h2 hh2W hlv3.2.2 hrem2
      have build_mates (h : V) (hac : ac A h = 2) (huh : used c A h = univ \ used c A v)
          (hrem : ({v, h} : B) ∈ remaining M A) :
          ∃ Z : B, Z.card = 2 ∧ ∀ z ∈ Z, z ∈ U ∧ 4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧
            4 ≤ (used c A z).card ∧ z ∉ nb (remaining M A) v ∧ z ≠ v ∧ ({h, z} : B) ∉ remaining M A ∧
            ∃ i ∈ used c A h, (({h, z} : B), i) ∈ A := by
        obtain ⟨p1, p2, hp12, hai_eq⟩ := card_eq_two.mp hac
        have hp1_ai : p1 ∈ ai A h := by rw [hai_eq]; simp
        have hp2_ai : p2 ∈ ai A h := by rw [hai_eq]; simp
        obtain ⟨z1, _, hp1_eq⟩ := ends (pair2 (hA.1 p1 (mem_filter.mp hp1_ai).1).1) (mem_filter.mp hp1_ai).2
        obtain ⟨z2, _, hp2_eq⟩ := ends (pair2 (hA.1 p2 (mem_filter.mp hp2_ai).1).1) (mem_filter.mp hp2_ai).2
        have hz12 : z1 ≠ z2 := fun he => (hA.2 p1 (mem_filter.mp hp1_ai).1 p2 (mem_filter.mp hp2_ai).1 hp12).1
          (hp1_eq.trans (he ▸ hp2_eq.symm))
        have hprop (p : Entry) (z : V) (hp_ai : p ∈ ai A h) (hp_eq : p.1 = {h, z}) :
            z ∈ U ∧ 4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧ 4 ≤ (used c A z).card ∧
            z ∉ nb (remaining M A) v ∧ z ≠ v ∧ ({h, z} : B) ∉ remaining M A ∧
            ∃ i ∈ used c A h, (({h, z} : B), i) ∈ A := by
          have hpA := (mem_filter.mp hp_ai).1
          have hp_pair : (({h, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp_eq ⊢; rwa [← hp_eq]
          have hip_h : p.2 ∈ used c A h := mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩)
          have hip_not_v : p.2 ∉ used c A v := by rw [huh] at hip_h; exact (mem_sdiff.mp hip_h).2
          have hrz4 : 4 ≤ rd M A z := by have := swap_rd_le7 h7 hA hm hrem hp_pair hip_not_v; omega
          have hzU : z ∈ U := mem_sdiff.mpr ⟨mem_univ _, fun hts => by
            have := htstar_pd3 z hts; have := rd_add_ac hA z; omega⟩
          have hrec := recolor_no_common_free7 h7 hA hm hrem hp_pair hip_not_v
          have hv_sub_z : used c A v ⊆ used c A z := fun j hj => by
            have hnot_h : j ∉ used c A h := by rw [huh]; simp [hj]
            exact (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_left hnot_h
          have hip_z : p.2 ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩)
          have huz4 : 4 ≤ (used c A z).card := by
            have h' := card_le_card (insert_subset_iff.mpr ⟨hip_z, hv_sub_z⟩)
            rw [card_insert_of_notMem hip_not_v, huv3] at h'; exact h'
          have hz_not_nb : z ∉ nb (remaining M A) v := fun hnb => by
            obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hnb)
            have hu := no_add hA hm hcard heP heN
            have hzu : used c A z = univ := by rw [← union_eq_right.mpr hv_sub_z, hu]
            have h7z : (used c A z).card = 7 := by rw [hzu, card_univ, Fintype.card_fin]
            have := load_bound_nine hC h7 hc hA z; omega
          have hzv : z ≠ v := fun he => (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hp_pair, by rw [he, pair_comm]⟩)
          have hnot_rem : ({h, z} : B) ∉ remaining M A := fun hr => (mem_sdiff.mp hr).2 (mem_image.mpr ⟨_, hp_pair, rfl⟩)
          exact ⟨hzU, hrz4, hv_sub_z, huz4, hz_not_nb, hzv, hnot_rem, p.2, hip_h, hp_pair⟩
        refine ⟨{z1, z2}, card_pair hz12, fun z hz => ?_⟩
        rcases mem_insert.mp hz with hz1 | h2'
        · rw [hz1]; exact hprop p1 z1 hp1_ai hp1_eq
        · rw [mem_singleton.mp h2']; exact hprop p2 z2 hp2_ai hp2_eq
      obtain ⟨Z12, hZ12c, hZ12p⟩ := build_mates h1 hac1 hu1 hrem1
      obtain ⟨Z34, hZ34c, hZ34p⟩ := build_mates h2 hac2 hu2 hrem2
      refine ⟨h1, h2, hh12, hh1W, hh2W, hlv3.2.1, hlv3.2.2, hrem1, hrem2, huv3, hu1, hu2,
        Z12, Z34, hZ12c, hZ34c, hZ12p, hZ34p, fun z hz => ?_⟩
      have h1' := hZ12p z (mem_inter.mp hz).1; have h2' := hZ34p z (mem_inter.mp hz).2
      obtain ⟨i1, hi1h, hp1A⟩ := h1'.2.2.2.2.2.2.2
      obtain ⟨i2, hi2h, hp2A⟩ := h2'.2.2.2.2.2.2.2
      have hi12 : i1 ≠ i2 := fun heq => by
        have hne : (({h1, z} : B), i1) ≠ (({h2, z} : B), i2) := fun h => by
          have hs : ({h1, z} : B) = {h2, z} := congrArg Prod.fst h
          have hne1 : h1 ≠ z := mem_pair_ne (hA.1 _ hp1A).1
          have : h1 ∈ ({h2, z} : B) := by rw [← hs]; simp
          exact hh12 (by simpa [hne1] using this)
        exact disjoint_left.mp ((hA.2 _ hp1A _ hp2A hne).2 heq) (show z ∈ ({h1, z} : B) by simp) (by simp)
      have hi1_nv : i1 ∉ used c A v := by rw [hu1] at hi1h; exact (mem_sdiff.mp hi1h).2
      have hi2_nv : i2 ∉ used c A v := by rw [hu2] at hi2h; exact (mem_sdiff.mp hi2h).2
      have huz5 : 5 ≤ (used c A z).card := by
        have hsub : insert i1 (insert i2 (used c A v)) ⊆ used c A z :=
          insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp1A, by simp, rfl⟩),
            insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp2A, by simp, rfl⟩), h1'.2.2.1⟩⟩
        have h := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hi12, hi1_nv]), card_insert_of_notMem hi2_nv, huv3] at h
        exact h
      have hzh : z ∈ high M := by
        have huc := used_card hc hA z; have hsp := rd_add_ac hA z; have := h1'.2.1
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hzh1 : z ≠ h1 := fun h => h1'.2.2.2.2.1 (h ▸ mem_nb.mpr hrem1)
      have hzh2 : z ≠ h2 := fun h => h1'.2.2.2.2.1 (h ▸ mem_nb.mpr hrem2)
      exact ⟨hzh, hzh1, hzh2⟩
    -- Now split: either ∃ v ∈ W \ high M with v ≠ v9, OR W \ high M = {v9}!
    by_cases hex_v_ne : ∃ v ∈ W, v ∉ high M ∧ v ≠ v9
    · obtain ⟨v, hvW, hv_nh, hv_ne9⟩ := hex_v_ne
      obtain ⟨h1, h2, hh12, hh1W, hh2W, hh1h, hh2h, hrem1, hrem2, huv3, hu1, hu2,
        Z12, Z34, hZ12c, hZ34c, hZ12p, hZ34p, hZint⟩ := analyze_v v hvW hv_nh
      have hvU : v ∈ U := hW_sub_U hvW
      have hrv5 : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
      let YU := nb (remaining M A) v ∩ U
      have hv_notYU : v ∉ YU := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).1 rfl
      have hdisj_Z : Disjoint (insert v YU) (Z12 ∪ Z34) := disjoint_left.mpr fun x h1' h2' => by
        have hxp (z : V) (hz : z ∈ Z12 ∪ Z34) : z ∉ nb (remaining M A) v ∧ z ≠ v :=
          (mem_union.mp hz).elim (fun h => ⟨(hZ12p z h).2.2.2.2.1, (hZ12p z h).2.2.2.2.2.1⟩)
            (fun h => ⟨(hZ34p z h).2.2.2.2.1, (hZ34p z h).2.2.2.2.2.1⟩)
        rcases mem_insert.mp h1' with rfl | hxYU
        · exact (hxp x h2').2 rfl
        · exact (hxp x h2').1 (mem_inter.mp hxYU).1
      have hsub_U : insert v YU ∪ (Z12 ∪ Z34) ⊆ U := union_subset
        (insert_subset_iff.mpr ⟨hvU, inter_subset_right⟩)
        (union_subset (fun z hz => (hZ12p z hz).1) (fun z hz => (hZ34p z hz).1))
      -- Show U = insert v YU ∪ (Z12 ∪ Z34)!
      have hU_eq : insert v YU ∪ (Z12 ∪ Z34) = U := by
        apply eq_of_subset_of_card_le hsub_U
        rw [card_union_of_disjoint hdisj_Z, card_insert_of_notMem hv_notYU, hU9]
        have htdv_le3 := hU_td3 v hvU
        have htdv_ge2 : 2 ≤ td M v := by
          have := (mem_filter.mp (hW hvW)).2; have h7v := h7 v; have hdv := d_bound hC v
          by_contra! hlt2
          have htdv1 : td M v ≤ 1 := by omega
          have htd_h1 : td M h1 = 2 := by have := (mem_filter.mp hh1h).2; have := h7 h1; have := d_bound hC h1; omega
          have htd_h2 : td M h2 = 2 := by have := (mem_filter.mp hh2h).2; have := h7 h2; have := d_bound hC h2; omega
          have hv_in : v ∈ U.erase v9 := mem_erase.mpr ⟨hv_ne9, hvU⟩
          have hh1_in : h1 ∈ U.erase v9 := hhigh_sub_U hh1h
          have hh2_in : h2 ∈ U.erase v9 := hhigh_sub_U hh2h
          have hvh1 : v ≠ h1 := fun h => hv_nh (h ▸ hh1h)
          have hvh2 : v ≠ h2 := fun h => hv_nh (h ▸ hh2h)
          have hsub3 : ({v, h1, h2} : B) ⊆ U.erase v9 := by simp [insert_subset_iff, hv_in, hh1_in, hh2_in]
          have hsum21 : ∑ u ∈ U.erase v9, td M u = 21 := by rw [← add_sum_erase U (td M) hv9U, hv9_td1] at hsum_U; omega
          rw [← sum_sdiff hsub3] at hsum21
          have h3s : ∑ u ∈ ({v, h1, h2} : B), td M u ≤ 5 := by
            rw [sum_insert (by simp [hvh1, hvh2]), sum_pair hh12, htd_h1, htd_h2]; omega
          have h5s : ∑ u ∈ (U.erase v9) \ {v, h1, h2}, td M u ≤ 15 := by
            calc _ ≤ ∑ _u ∈ (U.erase v9) \ {v, h1, h2}, 3 := sum_le_sum fun u hu => hU_td3 u (mem_erase.mp (mem_sdiff.mp hu).1).2
              _ = 3 * ((U.erase v9) \ {v, h1, h2}).card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ = 15 := by
                    rw [card_sdiff_of_subset hsub3, card_erase_of_mem hv9U, hU9,
                        card_insert_of_notMem (by simp [hvh1, hvh2]), card_pair hh12]
          omega
        by_cases htdv3 : td M v = 3
        · -- YU.card ≥ 5, |Z12 ∩ Z34| ≤ 1 (subset of high M \ {h1, h2}) → |Z12 ∪ Z34| ≥ 3 → 1 + 5 + 3 = 9!
          have hYU5 : 5 ≤ YU.card := by have := hnb_U_ge v hvU hrv5; change 2 + td M v ≤ YU.card at this; omega
          have hint_le1 : (Z12 ∩ Z34).card ≤ 1 := by
            have hsub : Z12 ∩ Z34 ⊆ ((high M).erase h1).erase h2 := fun z hz => by
              obtain ⟨hzh, h1', h2'⟩ := hZint z hz
              exact mem_erase.mpr ⟨h2', mem_erase.mpr ⟨h1', hzh⟩⟩
            have h := card_le_card hsub
            rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, hh2h⟩), card_erase_of_mem hh1h] at h; omega
          have hun := card_union_add_card_inter Z12 Z34; omega
        · -- td M v = 2: YU.card ≥ 4, AND v, h1, h2 are 3 vertices of U.erase v9 with td = 2 → high M = {h1, h2} → Z12 ∩ Z34 = ∅ → |Z12 ∪ Z34| = 4!
          have htdv2 : td M v = 2 := by omega
          have hYU4 : 4 ≤ YU.card := by have := hnb_U_ge v hvU hrv5; change 2 + td M v ≤ YU.card at this; omega
          have htd_h1 : td M h1 = 2 := by have := (mem_filter.mp hh1h).2; have := h7 h1; have := d_bound hC h1; omega
          have htd_h2 : td M h2 = 2 := by have := (mem_filter.mp hh2h).2; have := h7 h2; have := d_bound hC h2; omega
          have hvh1 : v ≠ h1 := fun h => hv_nh (h ▸ hh1h)
          have hvh2 : v ≠ h2 := fun h => hv_nh (h ▸ hh2h)
          have hhigh_eq2 : high M = {h1, h2} := by
            apply eq_of_subset_of_card_le
            · intro x hx
              by_contra hnot
              have hsub4 : ({v, h1, h2, x} : B) ⊆ (U.erase v9).filter fun u => td M u ≤ 2 := by
                simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
                have hx2 : td M x ≤ 2 := by have := (mem_filter.mp hx).2; have := h7 x; have := d_bound hC x; omega
                exact ⟨⟨mem_erase.mpr ⟨hv_ne9, hvU⟩, by omega⟩, ⟨hhigh_sub_U hh1h, by omega⟩,
                       ⟨hhigh_sub_U hh2h, by omega⟩, ⟨hhigh_sub_U hx, hx2⟩⟩
              have hvx : v ≠ x := fun h => hv_nh (h ▸ hx)
              have hx1 : x ≠ h1 := fun h => hnot (by simp [h])
              have hx2' : x ≠ h2 := fun h => hnot (by simp [h])
              have h4 := (card_le_card hsub4).trans hlow2_le3
              rw [card_insert_of_notMem (by simp [hvh1, hvh2, hvx]),
                  card_insert_of_notMem (by simp [hh12, hx1.symm]), card_pair hx2'.symm] at h4; omega
            · have := card_le_card (show ({h1, h2} : B) ⊆ high M by simp [insert_subset_iff, hh1h, hh2h]); exact this
          have hint0 : (Z12 ∩ Z34).card = 0 := card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun z hz => by
            obtain ⟨hzh, h1', h2'⟩ := hZint z hz
            rw [hhigh_eq2] at hzh; simp [h1', h2'] at hzh
          have hun := card_union_add_card_inter Z12 Z34; omega
      -- Now pick h1's SECOND hard neighbor v2 ∈ W (v2 ≠ v)!
      obtain ⟨e, he, hv_not_e⟩ : ∃ e ∈ (HardEdges M (remaining M A) 7).filter (fun e => h1 ∈ e ∧ e ⊆ W), e ≠ {v, h1} := by
        have hpos : 0 < (((HardEdges M (remaining M A) 7).filter fun e => h1 ∈ e ∧ e ⊆ W).erase {v, h1}).card := by
          have := hdeg2 h1 hh1W; have := card_erase_le (a := ({v, h1} : B)) (s := (HardEdges M (remaining M A) 7).filter fun e => h1 ∈ e ∧ e ⊆ W)
          by_cases hmem : ({v, h1} : B) ∈ (HardEdges M (remaining M A) 7).filter fun e => h1 ∈ e ∧ e ⊆ W
          · rw [card_erase_of_mem hmem]; omega
          · rw [erase_eq_of_notMem hmem]; omega
        obtain ⟨e, he⟩ := card_pos.mp hpos; exact ⟨e, (mem_erase.mp he).2, (mem_erase.mp he).1⟩
      obtain ⟨heH, hh1e, heW⟩ := mem_filter.mp he
      obtain ⟨v2, hh1v2, he_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp heH).1).1) hh1e
      have hv2W : v2 ∈ W := heW (by rw [he_eq]; simp)
      have hv2_ne_v : v2 ≠ v := fun h => hv_not_e (he_eq.trans (by rw [h, pair_comm]))
      have hrem_v2 : ({h1, v2} : B) ∈ remaining M A := he_eq ▸ (mem_filter.mp heH).1
      -- v2 ∈ U = insert v YU ∪ (Z12 ∪ Z34)!
      have hv2_mem : v2 ∈ insert v YU ∪ (Z12 ∪ Z34) := hU_eq.symm ▸ hW_sub_U hv2W
      rcases mem_union.mp hv2_mem with h1' | h2'
      · rcases mem_insert.mp h1' with rfl | hv2YU
        · exact hv2_ne_v rfl
        · -- v2 ∈ YU: {v, h1, v2} is a triangle in remaining M A!
          -- Check F(v) (4), F(h1) (3), F(v2) (≥ 3) are pairwise disjoint in Fin 7 → ≥ 10 > 7!
          have hrv2 : rd M A v2 = 5 := (mem_filter.mp (hW hv2W)).2
          have hFv2 : 3 ≤ ((univ : Finset I) \ used c A v2).card := by
            have := load_bound_nine hC h7 hc hA v2
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          have hFv4 : ((univ : Finset I) \ used c A v).card = 4 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, huv3]
          have hFh3 : ((univ : Finset I) \ used c A h1).card = 3 := by
            rw [hu1, Finset.sdiff_sdiff_eq_self (subset_univ _), huv3]
          have hd (x y : V) (hrem : ({x, y} : B) ∈ remaining M A) :
              Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) := by
            rw [disjoint_left]; intro i hi1 hi2
            obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
            exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).elim (mem_sdiff.mp hi1).2 (mem_sdiff.mp hi2).2
          have hrem_vv2 : ({v, v2} : B) ∈ remaining M A := mem_nb.mp (mem_inter.mp hv2YU).1
          have hge10 : 10 ≤ (((univ : Finset I) \ used c A v) ∪ ((univ : Finset I) \ used c A h1) ∪ ((univ : Finset I) \ used c A v2)).card := by
            rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd v v2 hrem_vv2, hd h1 v2 hrem_v2⟩),
                card_union_of_disjoint (hd v h1 hrem1), hFv4, hFh3]; omega
          have hle7 := card_le_univ (((univ : Finset I) \ used c A v) ∪ ((univ : Finset I) \ used c A h1) ∪ ((univ : Finset I) \ used c A v2))
          rw [Fintype.card_fin] at hle7; omega
      · rcases mem_union.mp h2' with hv2_12 | hv2_34
        · exact (hZ12p v2 hv2_12).2.2.2.2.2.2.1 hrem_v2
        · -- v2 ∈ Z34 \ Z12! Then rd M A v2 = 5 (v2 ∈ W) and |used c A v2| ≥ 4 → v2 ∈ high M!
          -- Wait: if v2 ∈ high M, then v2 ≠ h1, v2 ≠ h2, so v2 = h3 ∈ high M!
          -- Can v2 ∈ Z34 \ Z12 AND v2 ∈ high M?!
          -- CHECK! If td M v = 2, we proved high M = {h1, h2}, impossible!
          -- If td M v = 3, |YU| = 5 and |Z12 ∪ Z34| = 3 → |Z12 ∩ Z34| = 1 → the unique h3 ∈ high M \ {h1, h2} MUST lie in Z12 ∩ Z34 ⊆ Z12!
          -- So v2 ∈ Z12 → {h1, v2} ∉ remaining M A, CONTRADICTION!
          have hv2_high : v2 ∈ high M := by
            have hrv2 : rd M A v2 = 5 := (mem_filter.mp (hW hv2W)).2
            have huz4 := (hZ34p v2 hv2_34).2.2.2.1
            have huc := used_card hc hA v2; have hsp := rd_add_ac hA v2
            exact mem_filter.mpr ⟨mem_univ _, by omega⟩
          have hv2_ne_h2' : v2 ≠ h2 := fun h => (hZ34p v2 hv2_34).2.2.2.2.1 (h ▸ mem_nb.mpr hrem2)
          -- Since v2 ∈ high M \ {h1, h2} and |high M| ≤ 3, high M = {h1, h2, v2}!
          have hhi_eq3 : high M = {h1, h2, v2} := (eq_of_subset_of_card_le
            (by simp [insert_subset_iff, hh1h, hh2h, hv2_high])
            (by rw [card_insert_of_notMem (by simp [hh12, hh1v2.symm]), card_pair hv2_ne_h2'.symm]; exact hhigh_le3)).symm
          -- Since v2 ∉ Z12 (else hrem_v2 contradicts hZ12p), Z12 ∩ Z34 = ∅ (any z ∈ Z12 ∩ Z34 is in high M \ {h1, h2} = {v2})!
          have hv2_not12 : v2 ∉ Z12 := fun h => (hZ12p v2 h).2.2.2.2.2.2.1 hrem_v2
          have hint0 : (Z12 ∩ Z34).card = 0 := card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun z hz => by
            obtain ⟨hzh, hz1, hz2⟩ := hZint z hz
            rw [hhi_eq3] at hzh; simp only [mem_insert, mem_singleton] at hzh
            rcases hzh with rfl | rfl | rfl
            · exact hz1 rfl
            · exact hz2 rfl
            · exact hv2_not12 (mem_inter.mp hz).1
          -- So |Z12 ∪ Z34| = 4! Since 1 + |YU| + 4 = 9, |YU| = 4 → td M v ≤ 2 → td M v = 2 → 4 vertices {v, h1, h2, v2} in U.erase v9 with td ≤ 2, contradicting hlow2_le3!
          have hZ4 : (Z12 ∪ Z34).card = 4 := by have := card_union_add_card_inter Z12 Z34; omega
          have hYU4 : YU.card = 4 := by
            have hc := congrArg card hU_eq
            rw [card_union_of_disjoint hdisj_Z, card_insert_of_notMem hv_notYU, hZ4, hU9] at hc; omega
          have htdv2 : td M v ≤ 2 := by have := hnb_U_ge v hvU hrv5; change 2 + td M v ≤ YU.card at this; omega
          have hsub4 : ({v, h1, h2, v2} : B) ⊆ (U.erase v9).filter fun u => td M u ≤ 2 := by
            simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
            have htd (x : V) (hx : x ∈ high M) : td M x ≤ 2 := by have := (mem_filter.mp hx).2; have := h7 x; have := d_bound hC x; omega
            exact ⟨⟨mem_erase.mpr ⟨hv_ne9, hvU⟩, htdv2⟩, ⟨hhigh_sub_U hh1h, htd h1 hh1h⟩,
                   ⟨hhigh_sub_U hh2h, htd h2 hh2h⟩, ⟨hhigh_sub_U hv2_high, htd v2 hv2_high⟩⟩
          have hvh1 : v ≠ h1 := fun h => hv_nh (h ▸ hh1h)
          have hvh2 : v ≠ h2 := fun h => hv_nh (h ▸ hh2h)
          have h4 := (card_le_card hsub4).trans hlow2_le3
          rw [card_insert_of_notMem (by simp [hvh1, hvh2, hv2_ne_v.symm]),
              card_insert_of_notMem (by simp [hh12, hh1v2.symm]), card_pair hv2_ne_h2'.symm] at h4; omega
    -- Case 2: W \ high M = {v9}!
    · push Not at hex_v_ne
      have hv9W : v9 ∈ W := by
        by_contra hnot; apply hnot_Whigh; intro x hx
        by_contra hnh; exact hnot (hex_v_ne x hx hnh ▸ hx)
      have hv9_nh : v9 ∉ high M := fun h => by have := (mem_filter.mp h).2; have := h7 v9; omega
      obtain ⟨h1, h2, hh12, hh1W, hh2W, hh1h, hh2h, hrem1, hrem2, huv3, hu1, hu2,
        Z12, Z34, hZ12c, hZ34c, hZ12p, hZ34p, hZint⟩ := analyze_v v9 hv9W hv9_nh
      -- h1's second hard neighbor h3 ∈ W (h3 ≠ v9) MUST be in high M \ {h1, h2}!
      obtain ⟨e, he, hv_not_e⟩ : ∃ e ∈ (HardEdges M (remaining M A) 7).filter (fun e => h1 ∈ e ∧ e ⊆ W), e ≠ {v9, h1} := by
        have hpos : 0 < (((HardEdges M (remaining M A) 7).filter fun e => h1 ∈ e ∧ e ⊆ W).erase {v9, h1}).card := by
          have := hdeg2 h1 hh1W
          by_cases hmem : ({v9, h1} : B) ∈ (HardEdges M (remaining M A) 7).filter fun e => h1 ∈ e ∧ e ⊆ W
          · rw [card_erase_of_mem hmem]; omega
          · rw [erase_eq_of_notMem hmem]; omega
        obtain ⟨e, he⟩ := card_pos.mp hpos; exact ⟨e, (mem_erase.mp he).2, (mem_erase.mp he).1⟩
      obtain ⟨heH, hh1e, heW⟩ := mem_filter.mp he
      obtain ⟨h3, hh1h3, he_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp heH).1).1) hh1e
      have hh3W : h3 ∈ W := heW (by rw [he_eq]; simp)
      have hh3_ne_v9 : h3 ≠ v9 := fun h => hv_not_e (he_eq.trans (by rw [h, pair_comm]))
      have hh3h : h3 ∈ high M := by by_contra hnh; exact hh3_ne_v9 (hex_v_ne h3 hh3W hnh)
      have hrem13 : ({h1, h3} : B) ∈ remaining M A := he_eq ▸ (mem_filter.mp heH).1
      have hh3_ne_h2 : h3 ≠ h2 := fun h => by
        obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem13
        have hu := no_add hA hm hcard heP heN
        rw [h, hu1, hu2, union_self] at hu
        have h4 : (univ \ used c A v9 : Finset I).card = 4 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, huv3]
        rw [hu, card_univ, Fintype.card_fin] at h4; omega
      have hhi_eq3 : high M = {h1, h2, h3} := (eq_of_subset_of_card_le
        (by simp [insert_subset_iff, hh1h, hh2h, hh3h])
        (by rw [card_insert_of_notMem (by simp [hh12, hh1h3.symm]), card_pair hh3_ne_h2.symm]; exact hhigh_le3)).symm
      -- Since {h1, h3} ∈ remaining M A, h3 ∉ Z12, so Z12 ∩ Z34 = ∅ and |Z12 ∪ Z34| = 4!
      have hh3_not12 : h3 ∉ Z12 := fun h => (hZ12p h3 h).2.2.2.2.2.2.1 hrem13
      have hint0 : (Z12 ∩ Z34).card = 0 := card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun z hz => by
        obtain ⟨hzh, hz1, hz2⟩ := hZint z hz
        rw [hhi_eq3] at hzh; simp only [mem_insert, mem_singleton] at hzh
        rcases hzh with rfl | rfl | rfl; exact hz1 rfl; exact hz2 rfl; exact hh3_not12 (mem_inter.mp hz).1
      have hZ4 : (Z12 ∪ Z34).card = 4 := by have := card_union_add_card_inter Z12 Z34; omega
      -- Every z ∈ Z12 ∪ Z34 is NOT in high M = {h1, h2, h3}, so |used c A z| = 4!
      -- Wait: check h3 ∉ Z34 too! Since used h3 ⊇ F h1 = used v9 (size 3) and |used h3| = 4:
      -- If h3 ∈ Z34, then h3 ≠ h1, h2, v9, AND h3 ∈ U \ (insert v9 YU), so h3 ∈ Z34 would give {h2, h3} ∈ A!
      -- Wait: h2 ALSO has deg ≥ 2 in W, so h2's second hard neighbor MUST be h3 (since W ⊆ {v9, h1, h2, h3} and h2 ≠ h1, {h1, h2} ∉ rem)!
      -- Therefore {h2, h3} ∈ remaining M A, so h3 ∉ Z34 as well!!
      have hW_sub4 : W ⊆ {v9, h1, h2, h3} := fun x hx => by
        by_cases hxh : x ∈ high M
        · rw [hhi_eq3] at hxh; simp only [mem_insert, mem_singleton] at hxh ⊢; tauto
        · rw [hex_v_ne x hx hxh]; simp
      have hrem23 : ({h2, h3} : B) ∈ remaining M A := by
        obtain ⟨e', he', hv_not_e'⟩ : ∃ e ∈ (HardEdges M (remaining M A) 7).filter (fun e => h2 ∈ e ∧ e ⊆ W), e ≠ {v9, h2} := by
          have hpos : 0 < (((HardEdges M (remaining M A) 7).filter fun e => h2 ∈ e ∧ e ⊆ W).erase {v9, h2}).card := by
            have := hdeg2 h2 hh2W
            by_cases hmem : ({v9, h2} : B) ∈ (HardEdges M (remaining M A) 7).filter fun e => h2 ∈ e ∧ e ⊆ W
            · rw [card_erase_of_mem hmem]; omega
            · rw [erase_eq_of_notMem hmem]; omega
          obtain ⟨e', he'⟩ := card_pos.mp hpos; exact ⟨e', (mem_erase.mp he').2, (mem_erase.mp he').1⟩
        obtain ⟨he'H, hh2e', he'W⟩ := mem_filter.mp he'
        obtain ⟨u', hh2u', he'_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he'H).1).1) hh2e'
        have hu'W : u' ∈ W := he'W (by rw [he'_eq]; simp)
        have hu'4 := hW_sub4 hu'W; simp only [mem_insert, mem_singleton] at hu'4
        rcases hu'4 with rfl | rfl | rfl | rfl
        · exact (hv_not_e' (he'_eq.trans (Finset.pair_comm _ _))).elim
        · exfalso
          obtain ⟨heP, heN⟩ := mem_sdiff.mp (he'_eq ▸ (mem_filter.mp he'H).1)
          have hu := no_add hA hm hcard heP heN
          rw [hu2, hu1, union_self] at hu
          have h4 : (univ \ used c A v9 : Finset I).card = 4 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, huv3]
          rw [hu, card_univ, Fintype.card_fin] at h4; omega
        · exact (hh2u' rfl).elim
        · exact he'_eq ▸ (mem_filter.mp he'H).1
      have hh3_not34 : h3 ∉ Z34 := fun h => (hZ34p h3 h).2.2.2.2.2.2.1 hrem23
      -- Also h3 ∉ nb (remaining M A) v9 (since used v9 ⊆ used h3, |used h3| = 4 → used v9 ∪ used h3 = used h3 ≠ univ)!
      have hh3_u4 : (used c A h3).card = 4 ∧ ac A h3 = 2 := by
        have hrh3 : rd M A h3 = 5 := (mem_filter.mp (hW hh3W)).2
        have := (mem_filter.mp hh3h).2; have := h7 h3; have := d_bound hC h3; have := rd_add_ac hA h3
        have huc := used_card hc hA h3; exact ⟨by omega, by omega⟩
      have hv9_sub_h3 : used c A v9 ⊆ used c A h3 := fun j hj => by
        obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem13
        have hu := no_add hA hm hcard heP heN
        have hnot1 : j ∉ used c A h1 := by rw [hu1]; simp [hj]
        exact (mem_union.mp (hu.symm ▸ mem_univ j)).resolve_left hnot1
      have hh3_not_nb : h3 ∉ nb (remaining M A) v9 := fun hnb => by
        obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hnb)
        have hu := no_add hA hm hcard heP heN
        rw [union_eq_right.mpr hv9_sub_h3] at hu
        have h7' : (used c A h3).card = 7 := by rw [hu, card_univ, Fintype.card_fin]
        omega
      -- Every z ∈ Z12 ∪ Z34 is NOT in high M, so (used c A z).card = 4 and (used c A z \ used c A v9).card = 1!
      have hZ_diff1 (z : V) (hz : z ∈ Z12 ∪ Z34) : (used c A z \ used c A v9).card = 1 := by
        have hpz : 4 ≤ rd M A z ∧ used c A v9 ⊆ used c A z ∧ 4 ≤ (used c A z).card :=
          (mem_union.mp hz).elim (fun h => ⟨(hZ12p z h).2.1, (hZ12p z h).2.2.1, (hZ12p z h).2.2.2.1⟩)
            (fun h => ⟨(hZ34p z h).2.1, (hZ34p z h).2.2.1, (hZ34p z h).2.2.2.1⟩)
        have hz_nh : z ∉ high M := fun hh => by
          rw [hhi_eq3] at hh; simp only [mem_insert, mem_singleton] at hh
          have hnot_nb : z ∉ nb (remaining M A) v9 := (mem_union.mp hz).elim (fun h => (hZ12p z h).2.2.2.2.1) (fun h => (hZ34p z h).2.2.2.2.1)
          rcases hh with rfl | rfl | rfl
          · exact hnot_nb (mem_nb.mpr hrem1)
          · exact hnot_nb (mem_nb.mpr hrem2)
          · exact (mem_union.mp hz).elim hh3_not12 hh3_not34
        have hle8 : pd M z + td M z ≤ 8 := by by_contra! h9; exact hz_nh (mem_filter.mpr ⟨mem_univ _, h9⟩)
        have huc := used_card hc hA z; have hsp := rd_add_ac hA z
        have huz4 : (used c A z).card = 4 := by omega
        rw [card_sdiff_of_subset hpz.2.1, huz4, huv3]
      -- Since ac A h3 = 2, |used c A h3| = 4, and |used c A v9| = 3 with used v9 ⊆ used h3,
      -- at least ONE of h3's 2 absorbed edges ({h3, w}, j) ∈ A has j ∈ used c A v9!
      obtain ⟨q1, q2, hq12, hq_eq⟩ := card_eq_two.mp hh3_u4.2
      have hq1_ai : q1 ∈ ai A h3 := by rw [hq_eq]; simp
      have hq2_ai : q2 ∈ ai A h3 := by rw [hq_eq]; simp
      have hq_colors_ne : q1.2 ≠ q2.2 := fun heq =>
        disjoint_left.mp ((hA.2 q1 (mem_filter.mp hq1_ai).1 q2 (mem_filter.mp hq2_ai).1 hq12).2 heq)
          (mem_filter.mp hq1_ai).2 (mem_filter.mp hq2_ai).2
      have hex_q : ∃ q ∈ ai A h3, q.2 ∈ used c A v9 := by
        by_contra! hnoq
        have hsub2 : ({q1.2, q2.2} : Finset I) ⊆ used c A h3 \ used c A v9 := by
          simp only [insert_subset_iff, singleton_subset_iff, mem_sdiff]
          exact ⟨⟨mem_union_right _ (mem_pc.mpr ⟨q1, (mem_filter.mp hq1_ai).1, (mem_filter.mp hq1_ai).2, rfl⟩), hnoq q1 hq1_ai⟩,
                 ⟨mem_union_right _ (mem_pc.mpr ⟨q2, (mem_filter.mp hq2_ai).1, (mem_filter.mp hq2_ai).2, rfl⟩), hnoq q2 hq2_ai⟩⟩
        have h := card_le_card hsub2
        rw [card_pair hq_colors_ne, card_sdiff_of_subset hv9_sub_h3, hh3_u4.1, huv3] at h; omega
      obtain ⟨q, hq_ai, hqj_v9⟩ := hex_q
      have hqA := (mem_filter.mp hq_ai).1
      obtain ⟨w, hh3w, hq_eq'⟩ := ends (pair2 (hA.1 q hqA).1) (mem_filter.mp hq_ai).2
      have hq_pair : (({h3, w} : B), q.2) ∈ A := by rcases q with ⟨e, i⟩; dsimp at hq_eq' ⊢; rwa [← hq_eq']
      have hqj_not_h1 : q.2 ∉ used c A h1 := by rw [hu1]; simp [hqj_v9]
      -- Apply swap_rd_le7 and recolor_no_common_free7 at {h1, h3} to ({h3, w}, q.2)!
      have hrw4 : 4 ≤ rd M A w := by
        have hrh1 : rd M A h1 = 5 := (mem_filter.mp (hW hh1W)).2
        have := swap_rd_le7 h7 hA hm hrem13 hq_pair hqj_not_h1; omega
      have hwU : w ∈ U := mem_sdiff.mpr ⟨mem_univ _, fun hts => by
        have := htstar_pd3 w hts; have := rd_add_ac hA w; omega⟩
      have hrec := recolor_no_common_free7 h7 hA hm hrem13 hq_pair hqj_not_h1
      -- F(h3) := univ \ used c A h3 (card 3) is contained in (used c A w \ used c A v9)!
      have hFh3_sub : (univ : Finset I) \ used c A h3 ⊆ used c A w \ used c A v9 := fun j hj => by
        have hj_nh3 := (mem_sdiff.mp hj).2
        have hj_w : j ∈ used c A w := (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_left hj_nh3
        exact mem_sdiff.mpr ⟨hj_w, fun hjv => hj_nh3 (hv9_sub_h3 hjv)⟩
      have hw_diff3 : 3 ≤ (used c A w \ used c A v9).card := by
        have h := card_le_card hFh3_sub
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hh3_u4.1] at h; exact h
      -- Now locate w ∈ U = {v9, h3} ∪ YU ∪ (Z12 ∪ Z34)!
      let YU := nb (remaining M A) v9 ∩ U
      have hYU_ge3 : 3 ≤ YU.card := by have := hnb_U_ge v9 hv9U (mem_filter.mp (hW hv9W)).2; change 2 + td M v9 ≤ YU.card at this; omega
      have hv9_notYU : v9 ∉ YU := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).1 rfl
      have hh3_notYU : h3 ∉ YU := fun h => hh3_not_nb (mem_inter.mp h).1
      have hdisj_Z : Disjoint (insert v9 (insert h3 YU)) (Z12 ∪ Z34) := disjoint_left.mpr fun x h1' h2' => by
        rcases mem_insert.mp h1' with rfl | h1''
        · exact (mem_union.mp h2').elim (fun h => (hZ12p x h).2.2.2.2.2.1 rfl) (fun h => (hZ34p x h).2.2.2.2.2.1 rfl)
        · rcases mem_insert.mp h1'' with rfl | hxYU
          · exact (mem_union.mp h2').elim hh3_not12 hh3_not34
          · exact (mem_union.mp h2').elim (fun h => (hZ12p x h).2.2.2.2.1 (mem_inter.mp hxYU).1)
              (fun h => (hZ34p x h).2.2.2.2.1 (mem_inter.mp hxYU).1)
      have hsub_U : insert v9 (insert h3 YU) ∪ (Z12 ∪ Z34) ⊆ U := union_subset
        (insert_subset_iff.mpr ⟨hv9U, insert_subset_iff.mpr ⟨hW_sub_U hh3W, inter_subset_right⟩⟩)
        (union_subset (fun z hz => (hZ12p z hz).1) (fun z hz => (hZ34p z hz).1))
      have hU_eq : insert v9 (insert h3 YU) ∪ (Z12 ∪ Z34) = U :=
        eq_of_subset_of_card_le hsub_U (by
          rw [card_union_of_disjoint hdisj_Z, card_insert_of_notMem (by simp [hh3_ne_v9.symm, hv9_notYU]),
              card_insert_of_notMem hh3_notYU, hZ4, hU9]; omega)
      have hw_mem : w ∈ insert v9 (insert h3 YU) ∪ (Z12 ∪ Z34) := hU_eq.symm ▸ hwU
      rcases mem_union.mp hw_mem with h1' | h2'
      · rcases mem_insert.mp h1' with rfl | h1''
        · rw [sdiff_self, bot_eq_empty, card_empty] at hw_diff3; omega
        · rcases mem_insert.mp h1'' with rfl | hwYU
          · exact hh3w rfl
          · -- w ∈ YU! Then {v9, w} ∈ remaining M A → F(v9) ⊆ used c A w (4 colors), PLUS q.2 ∈ used c A v9 ∩ used c A w → |used c A w| ≥ 5 → w ∈ high M!
            -- And w ∉ {h1, h2} (since q.2 ∉ used h1 = used h2) and w ≠ h3 → contradicts high M = {h1, h2, h3}!
            obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp (mem_inter.mp hwYU).1)
            have hu := no_add hA hm hcard heP heN
            have hFv9_sub : (univ : Finset I) \ used c A v9 ⊆ used c A w := fun j hj =>
              (mem_union.mp (hu.symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
            have hqw : q.2 ∈ used c A w := mem_union_right _ (mem_pc.mpr ⟨_, hq_pair, by simp, rfl⟩)
            have huw5 : 5 ≤ (used c A w).card := by
              have h := card_le_card (insert_subset_iff.mpr ⟨hqw, hFv9_sub⟩)
              rw [card_insert_of_notMem (by simp [hqj_v9]), card_sdiff_of_subset (subset_univ _),
                  card_univ, Fintype.card_fin, huv3] at h; exact h
            have hwh : w ∈ high M := by
              have huc := used_card hc hA w; have hsp := rd_add_ac hA w
              exact mem_filter.mpr ⟨mem_univ _, by omega⟩
            rw [hhi_eq3] at hwh; simp only [mem_insert, mem_singleton] at hwh
            rcases hwh with h | h | h
            · exact hqj_not_h1 (h ▸ hqw)
            · exact (by rw [hu2]; simp [hqj_v9] : q.2 ∉ used c A h2) (h ▸ hqw)
            · exact hh3w h
      · have := hZ_diff1 w h2'; omega
  refine ⟨7, by decide, c, classes A, hc, Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he; exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf) (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he; exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn
    apply disjoint_left.mpr; intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj) (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 5
    rw [absorbed_eq]; exact hrd5 x
  · change ForestOn (HardEdges M (Pairs M \ (univ : Finset I).biUnion (classes A)) 7)
      (Tight (Pairs M \ (univ : Finset I).biUnion (classes A)) 5)
    rw [absorbed_eq]; exact hforest

end E19SevenViolators

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro L M hC h7 h12 hv
  rcases hv with hfano | h9 | h11
  · exact E19SevenViolators.certificate_of_fano hC h7 h12 hfano
  · exact E19SevenViolators.certificate_of_nine_high_td hC h7 h12 h9
  · exact E19SevenViolators.certificate_of_one_eleven hC h7 h11
