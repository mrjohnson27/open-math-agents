import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-! Shared k = 7 palette and optimal absorption engine for max pair degree at most 8. -/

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

open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine
  Compatible Compatible.mk Absorbed Seed Seed.mk Load Tight HardEdges ForestOn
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

private def weight (M : S) (A : Assign) (x : V) := 64 - rd M A x ^ 2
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
    (h8 : ∀ w, pd M w ≤ 8) (hA : Valid c A) (hD : Valid c D) {x z : V}
    (hxz : x ≠ z) (hx : rd M D x + 1 = rd M A x)
    (hz : rd M D z = rd M A z + 1)
    (hr : ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) :
    (score M D ≤ score M A → rd M A x ≤ rd M A z + 1) ∧
      (rd M A x = rd M A z + 1 → score M D = score M A) := by
  have hcap (G : Assign) (hG : Valid c G) (w : V) : rd M G w ^ 2 ≤ 64 := by
    have h : rd M G w + ac G w = pd M w := residual_split hG w
    exact Nat.pow_le_pow_left (show rd M G w ≤ 8 by have := h8 w; omega) _
  have h := score_swap (M := M) hxz hr
  simp only [weight] at h
  have h₁ := hcap A hA x
  have h₂ := hcap A hA z
  have h₃ := hcap D hD x
  have h₄ := hcap D hD z
  have ha : rd M A x ^ 2 = rd M D x ^ 2 + 2 * rd M D x + 1 := by rw [← hx]; ring
  have hb : rd M D z ^ 2 = rd M A z ^ 2 + 2 * rd M A z + 1 := by rw [hz]; ring
  exact ⟨by omega, by omega⟩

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

private lemma td_pos_of_full {L M : S} (hC : Core L M) (v : V) : 1 ≤ td M v := by
  have hfull : (Triples M).biUnion id = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    have htr : Triples M = Triples L := Core.triples hC
    rw [htr, Core.full hC, card_univ, Fintype.card_fin]
  obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (hfull.symm ▸ mem_univ v)
  exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩

private lemma td_le_5 {L M : S} (hC : Core L M) (v : V) : td M v ≤ 5 := by
  have := d_bound hC v; omega

private lemma td_v9_eq1 {L M : S} (hC : Core L M) : ∃ v9 : V, td M v9 = 1 := by
  obtain ⟨v9, hv9L⟩ := Core.degreeNine hC
  have hLd := Ldegree hC v9
  have hpL : pd L v9 = 9 := by
    change ((L.filter fun e => e.card = 2).filter fun e => v9 ∈ e).card = 9
    have heq : (L.filter fun e => e.card = 2).filter (fun e => v9 ∈ e) =
        L.filter fun e => e.card = 2 ∧ v9 ∈ e := by ext e; simp only [mem_filter]; tauto
    rw [heq, hv9L]
  exact ⟨v9, by omega⟩

private lemma h3_triples {L M : S} (hC : Core L M) : ∀ a ∈ Triples M, a.card = 3 := fun a ha => by
  have hge := (mem_filter.mp ha).2
  have hle := Core.maxSize hC a (Core.subset hC (mem_filter.mp ha).1)
  omega

private lemma hlin_triples {L M : S} (hC : Core L M) : Linear (Triples M) := fun a ha b hb =>
  Core.linear hC a (Core.subset hC (mem_filter.mp ha).1) b (Core.subset hC (mem_filter.mp hb).1)

private lemma sum_td_all {L M : S} (hC : Core L M) : ∑ v : V, td M v = 3 * (Triples M).card := by
  have h1 : ∑ v : V, td M v = ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card := by
    simp only [td, PairDegree, card_filter]; rw [Finset.sum_comm]
  rw [h1]
  calc ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card
      = ∑ _a ∈ Triples M, 3 := sum_congr rfl fun a ha => by
          have : univ.filter (fun v : V => v ∈ a) = a := by ext v; simp
          rw [this, h3_triples hC a ha]
    _ = 3 * (Triples M).card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma rd_add_ac {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
    rd M A x + ac A x = pd M x := residual_split hA x

private lemma pd_add_td_le_9 {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8) (x : V) :
    pd M x + td M x ≤ 9 := by
  have := h8 x; have := d_bound hC x; have := td_pos_of_full hC x; omega

private lemma load_bound_nine {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A) (x : V) :
    (used c A x).card + rd M A x ≤ 9 := by
  rw [used_card hc hA]
  have h₁ := residual_split hA x
  have h₂ := pd_add_td_le_9 hC h8 x
  change rd M A x + ac A x = pd M x at h₁
  omega

private lemma edge_bound_nine {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A)
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ remaining M A) : rd M A x + rd M A y ≤ 11 := by
  obtain ⟨hp,hf⟩ := mem_sdiff.mp he
  have := no_add_gt hfull hp hf
  have := load_bound_nine hC h8 hc hA x
  have := load_bound_nine hC h8 hc hA y
  omega

private lemma swap_rd_le7 {M : S} (h8 : ∀ v, pd M v ≤ 8) {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    rd M A x ≤ rd M A z + 1 := by
  obtain ⟨heP, heN⟩ := mem_sdiff.mp he
  have hxy := mem_pair_ne heP
  have hyz := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h => hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
  have hD : Valid c D := swap_valid hA hp hix heP heN
  obtain ⟨_, hDx, hDz, hrest⟩ := swap_counts hxy hxz hyz hp heN
  obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
  exact (score_transfer h8 hA hD hxz hxD hzD hrD).1 (hm D hD)

set_option maxHeartbeats 1600000 in
private lemma recolor_no_common_free7 {M : S} (h8 : ∀ v, pd M v ≤ 8) {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    used c A y ∪ used c A z = univ := by
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j : I, j ∉ used c A y ∪ used c A z := by
    by_contra! hall
    exact hne (eq_univ_iff_forall.mpr hall)
  have hjy : j ∉ used c A y := fun h => hj (mem_union_left _ h)
  have hjz : j ∉ used c A z := fun h => hj (mem_union_right _ h)
  have hij : i ≠ j := fun h => hjy (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩))
  obtain ⟨heP, heN⟩ := mem_sdiff.mp he
  have hxy := mem_pair_ne heP
  have hyz := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h => hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  let A1 := A.erase (({y, z} : B), i)
  have hA1 : Valid c A1 := valid_sub hA (erase_subset _ _)
  have hnot1 : ({y, z} : B) ∉ A1.image Prod.fst := fun h => by
    obtain ⟨q, hq, hq1⟩ := mem_image.mp h
    exact (hA.2 q (mem_erase.mp hq).2 _ hp (mem_erase.mp hq).1).1 hq1
  let A2 := insert (({y, z} : B), j) A1
  have hA2 : Valid c A2 := valid_ins hA1 (hA.1 _ hp).1 hnot1 fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact fun h => hjy (used_sub (erase_subset _ _) w h)
    · exact fun h => hjz (used_sub (erase_subset _ _) w h)
  have hnot2 : ({x, y} : B) ∉ A2.image Prod.fst := fun h => by
    obtain ⟨q, hq, hq1⟩ := mem_image.mp h
    rcases mem_insert.mp hq with rfl | hq1'
    · exact heN (mem_image.mpr ⟨_, hp, hq1⟩)
    · exact heN (mem_image.mpr ⟨q, (mem_erase.mp hq1').2, hq1⟩)
  let A3 := insert (({x, y} : B), i) A2
  have hA3 : Valid c A3 := valid_ins hA2 heP hnot2 fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · intro hiA2
      rcases mem_union.mp hiA2 with ht | hpc
      · exact hix (mem_union_left _ ht)
      · obtain ⟨q, hq2, hxq, hqi⟩ := mem_pc.mp hpc
        rcases mem_insert.mp hq2 with rfl | hq1'
        · exact hij hqi.symm
        · exact hix (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hq1').2, hxq, hqi⟩))
    · intro hiA2
      rcases mem_union.mp hiA2 with ht | hpc
      · exact erase_free hA hp (by simp) (mem_union_left _ ht)
      · obtain ⟨q, hq2, hyq, hqi⟩ := mem_pc.mp hpc
        rcases mem_insert.mp hq2 with rfl | hq1'
        · exact hij hqi.symm
        · exact erase_free hA hp (by simp) (mem_union_right _ (mem_pc.mpr ⟨q, hq1', hyq, hqi⟩))
  have hsc := hm A3 hA3
  have himg3 : A3.image Prod.fst = insert ({x, y} : B) (A.image Prod.fst) := by
    ext e; simp only [A3, A2, A1, image_insert, mem_insert, mem_image, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨q, ⟨_, hqA⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨_, hp, rfl⟩
      · exact Or.inr ⟨q, hqA, rfl⟩
    · rintro (rfl | ⟨q, hqA, rfl⟩)
      · exact Or.inl rfl
      · by_cases hq : q = (({y, z} : B), i)
        · rw [hq]; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q, ⟨hq, hqA⟩, rfl⟩)
  have hrem3 : remaining M A3 = (remaining M A).erase ({x, y} : B) := by
    ext e; simp only [remaining, himg3, mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨heM, hno⟩; exact ⟨fun h => hno (Or.inl h), heM, fun h => hno (Or.inr h)⟩
    · rintro ⟨hne, heM, hno⟩; exact ⟨heM, fun h => h.elim hne hno⟩
  have hrd3 (w : V) : rd M A3 w = rd M A w - (if w = x ∨ w = y then 1 else 0) := by
    change PairDegree (remaining M A3) w = _
    rw [hrem3]
    have hfl : ((remaining M A).erase ({x, y} : B)).filter (w ∈ ·) =
        ((remaining M A).filter (w ∈ ·)).erase ({x, y} : B) := by ext e; simp only [mem_filter, mem_erase]; tauto
    unfold PairDegree; rw [hfl]
    by_cases hw : w = x ∨ w = y
    · rw [if_pos hw]
      have hmem : ({x, y} : B) ∈ (remaining M A).filter (w ∈ ·) :=
        mem_filter.mpr ⟨he, by rcases hw with rfl | rfl <;> simp⟩
      exact card_erase_of_mem hmem
    · rw [if_neg hw, Nat.sub_zero]
      have hnot : ({x, y} : B) ∉ (remaining M A).filter (w ∈ ·) := fun h => by
        have := (mem_filter.mp h).2; simp only [mem_insert, mem_singleton] at this; exact hw this
      exact congrArg Finset.card (erase_eq_of_notMem hnot)
  have hrx_pos : 1 ≤ rd M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hrd_le8 (w : V) : rd M A w ≤ 8 := by have := rd_add_ac hA w; have := h8 w; omega
  have hgt_score : score M A < score M A3 := by
    unfold score weight
    apply Finset.sum_lt_sum
    · intro w _
      rw [hrd3 w]; have h8w := hrd_le8 w
      split_ifs with hw
      · have hle : (rd M A w - 1) ^ 2 ≤ rd M A w ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
        have h64 : rd M A w ^ 2 ≤ 64 := by nlinarith
        omega
      · simp
    · refine ⟨x, mem_univ x, ?_⟩
      rw [hrd3 x, if_pos (Or.inl rfl)]
      have h8x := hrd_le8 x
      have hsq : (rd M A x - 1) ^ 2 < rd M A x ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
      have hle64 : rd M A x ^ 2 ≤ 64 := by nlinarith
      omega
  omega

set_option maxHeartbeats 1600000 in
/-- Under any paired 7-coloring and `pd ≤ 8`, optimal absorption leaves `rd ≤ 6` everywhere! -/
private lemma degree_six_bound {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 6 := by
  by_contra! hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hYhi : Y.card ≤ 8 := by have := rd_add_ac hA x; have := h8 x; omega
  have hxY : x ∉ Y := fun hx => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hx)).1)
  have hF_eq : F.card = 7 - (used c A x).card := by
    simp [F, card_sdiff_of_subset (subset_univ _)]
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨hp,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have heq := no_add hA hm hcard hp hf
    exact (mem_union.mp (heq.symm ▸ mem_univ i)).resolve_left (hFx i hi)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z_out := (univ : B) \ insert x Y
  have hP_mate (p : Entry) (hp : p ∈ P) :
      ∃ z ∈ Z_out, z ∈ p.1 ∧ (p.1 ∩ Y).card = 1 ∧ rd M A x ≤ rd M A z + 1 := by
    obtain ⟨hpA, hiF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, hyz, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
    have hrz := swap_rd_le7 h8 hA hm (mem_nb.mp hyY) hp_pair (hFx p.2 hiF)
    have hzx : z ≠ x := fun h => hFx p.2 hiF (mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp [h], rfl⟩))
    have hznotY : z ∉ Y := fun hzY => by
      have heb := edge_bound_nine hC h8 hc hA (fun _ _ => no_add hA hm hcard) (mem_nb.mp hzY)
      omega
    have hc1 : (p.1 ∩ Y).card = 1 := by
      have heq : p.1 ∩ Y = {y} := by
        ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hznotY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
      rw [heq, card_singleton]
    exact ⟨z, mem_sdiff.mpr ⟨mem_univ _, by simp [hzx, hznotY]⟩, by rw [hp1]; simp, hc1, hrz⟩
  have hsumP_eq : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card
        = ∑ p ∈ A.filter (fun p => p.2 ∈ F), if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0 :=
          sum_congr rfl fun p _ => by split_ifs with h; rfl; rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by rw [sum_congr rfl fun p hp => (hP_mate p hp).choose_spec.2.2.1]; simp
  have hP_sum_Z : P.card = ∑ z ∈ Z_out, (P.filter fun p => z ∈ p.1).card := by
    have h1 : P.card = ∑ p ∈ P, (p.1 ∩ Z_out).card := by
      calc P.card = ∑ _p ∈ P, 1 := by simp
        _ = ∑ p ∈ P, (p.1 ∩ Z_out).card := sum_congr rfl fun p hp => by
              obtain ⟨z, hzZ, hzp, hc1, _⟩ := hP_mate p hp
              have hp2 := pair2 (hA.1 p (mem_filter.mp hp).1).1
              have hdj : Disjoint (p.1 ∩ Y) (p.1 ∩ Z_out) := disjoint_left.mpr fun w h1 h2 =>
                (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
              have hle2 : (p.1 ∩ Y).card + (p.1 ∩ Z_out).card ≤ 2 := by
                rw [← card_union_of_disjoint hdj]
                exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (le_of_eq hp2)
              have hge1 : 1 ≤ (p.1 ∩ Z_out).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzp, hzZ⟩⟩
              omega
    rw [h1]
    have h2 (p : Entry) : (p.1 ∩ Z_out).card = (Z_out.filter (· ∈ p.1)).card := by congr 1; ext z; simp [and_comm]
    simp only [h2, card_filter]; rw [Finset.sum_comm]
  have hPz_ub (z : V) (hz : z ∈ Z_out) : (P.filter fun p => z ∈ p.1).card ≤ 9 - rd M A x := by
    by_cases hne : (P.filter fun p => z ∈ p.1).Nonempty
    · obtain ⟨p, hp⟩ := hne
      obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
      obtain ⟨z', hz'Z, hz'p, hc1, hrz⟩ := hP_mate p hpP
      have hzz' : z = z' := by
        by_contra hne'
        have hp2 := pair2 (hA.1 p (mem_filter.mp hpP).1).1
        have hsub : ({z, z'} : B) ⊆ p.1 ∩ Z_out := by simp [insert_subset_iff, hzp, hz, hz'p, hz'Z]
        have hge2 : 2 ≤ (p.1 ∩ Z_out).card := by have := card_le_card hsub; rwa [card_pair hne'] at this
        have hdj : Disjoint (p.1 ∩ Y) (p.1 ∩ Z_out) := disjoint_left.mpr fun w h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
        have hle2 : (p.1 ∩ Y).card + (p.1 ∩ Z_out).card ≤ 2 := by
          rw [← card_union_of_disjoint hdj]
          exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (le_of_eq hp2)
        omega
      subst hzz'
      have hle_ac : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
        card_le_card (filter_subset_filter _ (filter_subset _ _))
      have := rd_add_ac hA z; have := h8 z; omega
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  have hZ_card : Z_out.card = 11 - rd M A x := by
    dsimp [Z_out]; rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hxY, hY, card_univ, Fintype.card_fin]
    omega
  have hP_ub : P.card ≤ (11 - rd M A x) * (9 - rd M A x) := by
    rw [hP_sum_Z]
    calc _ ≤ ∑ _z ∈ Z_out, (9 - rd M A x) := sum_le_sum hPz_ub
      _ = Z_out.card * (9 - rd M A x) := by rw [sum_const, smul_eq_mul]
      _ = _ := by rw [hZ_card]
  have hccs := color_count_sharp hC hpaired Y F hcover
  rw [hsumP_eq] at hccs
  have hloadx := load_bound_nine hC h8 hc hA x
  by_cases h8x : rd M A x = 8
  · have hY8 : Y.card = 8 := by omega
    rw [hY8, show Nat.choose 8 2 = 28 by decide] at hccs
    rw [h8x] at hP_ub; omega
  · have h7x : rd M A x = 7 := by omega
    have hY7 : Y.card = 7 := by omega
    rw [hY7, show Nat.choose 7 2 = 21 by decide] at hccs
    rw [h7x] at hP_ub; omega

set_option maxHeartbeats 1600000 in
/-- Under a paired 7-coloring and `pd ≤ 8`, any vertex with `pd M x + td M x ≤ 8` has `rd M A x ≤ 5`! -/
private lemma degree_five_at_low_load {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) (hxload : pd M x + td M x ≤ 8) : rd M A x ≤ 5 := by
  by_contra! hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
  have hYeq : Y.card = 6 := by have := degree_six_bound hC h8 hc hpaired hA hm hcard x; omega
  have hxY : x ∉ Y := fun hx => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hx)).1)
  have hF : 5 ≤ F.card := by
    have hs := rd_add_ac hA x
    rw [show F.card = 7 - (used c A x).card by simp [F, card_sdiff_of_subset (subset_univ _)], used_card hc hA]
    omega
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨hp,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    exact (mem_union.mp ((no_add hA hm hcard hp hf).symm ▸ mem_univ i)).resolve_left (hFx i hi)
  have hstep (y z : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) (hp : (({y,z} : B),i) ∈ A) :
      z ≠ x ∧ z ∉ Y ∧ 5 ≤ rd M A z ∧
      (rd M A z = 5 →
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
          rd M D z = 6 ∧ (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
          (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    have hxy := mem_pair_ne he
    have hyz := mem_pair_ne (hA.1 _ hp).1
    have hxz : x ≠ z := fun h => hFx i hi (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hp (hFx i hi) he hf
    obtain ⟨hDc,hDx,hDz,hrest⟩ := swap_counts hxy hxz hyz hp hf
    obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h8 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    have hrz5 : 5 ≤ rd M A z := by omega
    have hznotY : z ∉ Y := fun hzY => by
      have hzb := load_bound_nine hC h8 hc hA z
      have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hy) hp (hFx i hi)
      have hhy : F ⊆ used c A y := fun j hj => hcover y hy j hj
      have hhz : F ⊆ used c A z := fun j hj => hcover z hzY j hj
      have hyl := load_bound_nine hC h8 hc hA y
      have hry5 : 5 ≤ rd M A y := by
        have hp' : (({z, y} : B), i) ∈ A := by rwa [pair_comm]
        have := swap_rd_le7 h8 hA hm (mem_nb.mp hzY) hp' (hFx i hi); omega
      have hint5 : 5 ≤ (used c A y ∩ used c A z).card := hF.trans (card_le_card (subset_inter hhy hhz))
      have hun := card_union_add_card_inter (used c A y) (used c A z)
      rw [hrec, card_univ, Fintype.card_fin] at hun; omega
    refine ⟨hxz.symm, hznotY, hrz5, fun h5 => ⟨D, hD, ht.2 (by omega), hDc, by omega, hrD, fun w hw => ?_⟩⟩
    obtain ⟨hwp, hwf⟩ := mem_sdiff.mp hw
    refine mem_sdiff.mpr ⟨hwp, fun hin => ?_⟩
    obtain ⟨q, hqD, hq1⟩ := mem_image.mp hin
    rcases mem_insert.mp hqD with rfl | hqer
    · dsimp at hq1
      have : z ∈ ({x, y} : B) := by rw [hq1]; simp
      rcases mem_insert.mp this with h | h
      · exact hxz h.symm
      · exact hyz (mem_singleton.mp h).symm
    · exact hwf (mem_image.mpr ⟨q, (mem_erase.mp hqer).2, hq1⟩)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hends (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z : V, z ≠ x ∧ z ∉ Y ∧ p.1 = {y, z} ∧ 5 ≤ rd M A z ∧
        (rd M A z = 5 →
          ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
            rd M D z = 6 ∧ (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
            (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨hpA, hiF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, _, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
    obtain ⟨hzx, hzY, hrz5, hsw⟩ := hstep y z hyY p.2 hiF hp_pair
    exact ⟨y, hyY, z, hzx, hzY, hp1, hrz5, hsw⟩
  let Z := P.biUnion fun p => p.1 \ Y
  have hZinfo (z : V) (hz : z ∈ Z) :
      z ≠ x ∧ z ∉ Y ∧ 5 ≤ rd M A z ∧
        (rd M A z = 5 →
          ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧
            rd M D z = 6 ∧ (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
            (∀ w, ({z,w} : B) ∈ remaining M A → ({z,w} : B) ∈ remaining M D)) := by
    obtain ⟨p, hpP, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hyY, z', hzx, hzY, hp1, hrz5, hsw⟩ := hends p hpP
    have hzz' : z = z' := by
      have h1 := (mem_sdiff.mp hzp).1; rw [hp1] at h1
      exact (mem_insert.mp h1).resolve_left (fun h => (mem_sdiff.mp hzp).2 (h ▸ hyY)) |> mem_singleton.mp
    subst hzz'; exact ⟨hzx, hzY, hrz5, hsw⟩
  have hr (p : Entry) (hp : p ∈ P) : (p.1 ∩ Y).card = 1 ∧ (p.1 \ Y).card = 1 := by
    obtain ⟨y, hyY, z, _, hzY, hp1, _, _⟩ := hends p hp
    have h1 : p.1 ∩ Y = {y} := by
      ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hzY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
    have h2 : p.1 \ Y = {z} := by
      ext w; rw [hp1]; simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨h, hwY⟩ => h.resolve_left (fun h' => hwY (h' ▸ hyY)), fun h => ⟨Or.inr h, h ▸ hzY⟩⟩
    rw [h1, h2, card_singleton, card_singleton]; exact ⟨rfl, rfl⟩
  have hsumP : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc _ = ∑ p ∈ A.filter (fun p => p.2 ∈ F), if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0 :=
          sum_congr rfl fun p _ => by split_ifs with h; rfl; rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by rw [sum_congr rfl fun p hp => (hr p hp).1]; simp
  have hP : 8 ≤ P.card := by
    have hcnt := color_count_sharp hC hpaired Y F hcover
    rw [hsumP, hYeq, show Nat.choose 6 2 = 15 by decide] at hcnt; omega
  have count_eq : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
    rw [← sum_inter_incidences P Z Prod.fst]
    have h1 : ∑ p ∈ P, (p.1 ∩ Z).card = P.card := by
      calc _ = ∑ p ∈ P, (p.1 \ Y).card := sum_congr rfl fun p hp => by
                congr 1; ext z
                exact ⟨fun h => mem_sdiff.mpr ⟨(mem_inter.mp h).1, (hZinfo z (mem_inter.mp h).2).2.1⟩,
                       fun h => mem_inter.mpr ⟨(mem_sdiff.mp h).1, mem_biUnion.mpr ⟨p, hp, h⟩⟩⟩
        _ = ∑ _p ∈ P, 1 := sum_congr rfl fun p hp => (hr p hp).2
        _ = P.card := by simp
    exact h1.symm
  have cap_z (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ 3 := by
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have := rd_add_ac hA z; have := (hZinfo z hz).2.2.1; have := h8 z; omega
  have hYZ : Disjoint Y Z := disjoint_left.mpr fun z hy hz => (hZinfo z hz).2.1 hy
  have hxYZ : x ∉ Y ∪ Z := fun hx => (mem_union.mp hx).elim hxY (fun hz => (hZinfo x hz).1 rfl)
  let O := (univ : B) \ insert x (Y ∪ Z)
  have hsize : Z.card + O.card = 5 := by
    have h1 : (insert x (Y ∪ Z)).card + O.card = 12 := by
      dsimp [O]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := card_le_univ (insert x (Y ∪ Z)); rw [Fintype.card_fin] at this; omega
    rw [card_insert_of_notMem hxYZ, card_union_of_disjoint hYZ, hYeq] at h1; omega
  let Z₁ := Z.filter fun z => (P.filter fun p => z ∈ p.1).card ≤ 1
  let Z₂ := Z \ Z₁
  have hZ_split : Z₁.card + Z₂.card = Z.card := by
    dsimp [Z₂]; rw [add_comm]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have hP_ub_Z : P.card ≤ 3 * Z₂.card + Z₁.card := by
    have hsp := sum_sdiff (filter_subset (fun z => (P.filter fun p => z ∈ p.1).card ≤ 1) Z)
      (f := fun z => (P.filter fun p => z ∈ p.1).card)
    rw [← count_eq] at hsp
    have h1 : ∑ z ∈ Z₁, (P.filter fun p => z ∈ p.1).card ≤ Z₁.card := by
      calc _ ≤ ∑ _z ∈ Z₁, 1 := sum_le_sum fun z hz => (mem_filter.mp hz).2
        _ = Z₁.card := by simp
    have h2 : ∑ z ∈ Z₂, (P.filter fun p => z ∈ p.1).card ≤ 3 * Z₂.card := by
      calc _ ≤ ∑ _z ∈ Z₂, 3 := sum_le_sum fun z hz => cap_z z (mem_sdiff.mp hz).1
        _ = 3 * Z₂.card := by rw [sum_const, smul_eq_mul, mul_comm]
    change ∑ z ∈ Z₂, (P.filter fun p => z ∈ p.1).card + ∑ z ∈ Z₁, (P.filter fun p => z ∈ p.1).card = P.card at hsp
    omega
  -- edge_color: any edge {z, w} ∈ remaining M A between z, w ∈ Z forces z ∈ Z₁!
  have low_of_edge (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) (hzw : ({z, w} : B) ∈ remaining M A) : z ∈ Z₁ := by
    have hn := mem_pair_ne (mem_sdiff.mp hzw).1
    have hz6 := degree_six_bound hC h8 hc hpaired hA hm hcard z
    have hw6 := degree_six_bound hC h8 hc hpaired hA hm hcard w
    have no_six (a b : V) (ha : a ∈ Z) (hb : b ∈ Z) (he : ({a,b} : B) ∈ remaining M A) : rd M A a ≤ 5 := by
      by_contra! hab
      have he' := edge_bound_nine hC h8 hc hA (fun _ _ => no_add hA hm hcard) he
      have hb' := (hZinfo b hb).2.2.1
      obtain ⟨D,hD,hs,hDc,hDb,hrest,hkeep⟩ := (hZinfo b hb).2.2.2 (by omega)
      have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
      have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (hh.trans hs)
      rw [pair_comm] at he
      have heD := edge_bound_nine hC h8 hc hD (fun _ _ => no_add hD hDmax hDcard) (hkeep a he)
      have hane := mem_pair_ne (mem_sdiff.mp he).1
      have hd := hrest a (hZinfo a ha).1 hane.symm
      omega
    have hz5 : rd M A z = 5 := by have := (hZinfo z hz).2.2.1; have := no_six z w hz hw hzw; omega
    have hw5 : rd M A w = 5 := by have := (hZinfo w hw).2.2.1; have := no_six w z hw hz (by rwa [pair_comm]); omega
    have hcov_zw := no_add hA hm hcard (mem_sdiff.mp hzw).1 (mem_sdiff.mp hzw).2
    have huz_le4 : (used c A z).card ≤ 4 := by have := load_bound_nine hC h8 hc hA z; omega
    have huw_le4 : (used c A w).card ≤ 4 := by have := load_bound_nine hC h8 hc hA w; omega
    have hcnt := card_union_add_card_inter (used c A z) (used c A w)
    rw [hcov_zw, card_univ, Fintype.card_fin] at hcnt
    refine mem_filter.mpr ⟨hz, Finset.card_le_one.mpr fun p hp q hq => ?_⟩
    have hmem_w (r : Entry) (hr : r ∈ P.filter fun p => z ∈ p.1) : r.2 ∈ used c A z ∩ used c A w := by
      obtain ⟨hrP, hzr⟩ := mem_filter.mp hr
      have hr_z : r.2 ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨r, (mem_filter.mp hrP).1, hzr, rfl⟩)
      refine mem_inter.mpr ⟨hr_z, ?_⟩
      by_contra hrnw
      obtain ⟨y, hyY, z', _, hz'Y, hr1, _, _⟩ := hends r hrP
      have hzz' : z = z' := by
        rw [hr1] at hzr
        exact (mem_insert.mp hzr).resolve_left (fun h => (hZinfo z hz).2.1 (h ▸ hyY)) |> mem_singleton.mp
      subst hzz'
      have hrA := (mem_filter.mp hrP).1
      have hr_pair : (({y, z} : B), r.2) ∈ A := by rcases r with ⟨e, j⟩; dsimp at hr1 ⊢; rwa [← hr1]
      obtain ⟨hexy, hfxy⟩ := mem_sdiff.mp (mem_nb.mp hyY)
      have hxz := (hZinfo z hz).1.symm
      let D := insert (({x, y} : B), r.2) (A.erase (({y, z} : B), r.2))
      have hD : Valid c D := swap_valid hA hr_pair (hFx r.2 (mem_filter.mp hrP).2.1) hexy hfxy
      obtain ⟨hDc, hDx, hDz, hrest⟩ := swap_counts (mem_pair_ne hexy) hxz (mem_pair_ne (hA.1 _ hr_pair).1) hr_pair hfxy
      obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
      have ht := score_transfer h8 hA hD hxz hxD hzD hrD
      have hs : score M D = score M A := ht.2 (by omega)
      have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
      have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
        hDc.symm ▸ hcard E hE (hh.trans hs)
      have hzwD : ({z, w} : B) ∈ remaining M D := by
        refine mem_sdiff.mpr ⟨(mem_sdiff.mp hzw).1, fun hin => ?_⟩
        obtain ⟨s, hsD, hs1⟩ := mem_image.mp hin
        rcases mem_insert.mp hsD with rfl | hser
        · dsimp at hs1
          have : z ∈ ({x, y} : B) := by rw [hs1]; simp
          rcases mem_insert.mp this with h | h; exact hxz h.symm; exact (hZinfo z hz).2.1 ((mem_singleton.mp h) ▸ hyY)
        · exact (mem_sdiff.mp hzw).2 (mem_image.mpr ⟨s, (mem_erase.mp hser).2, hs1⟩)
      have hcovD := no_add hD hDmax hDcard (mem_sdiff.mp hzwD).1 (mem_sdiff.mp hzwD).2
      have hr2_in : r.2 ∈ used c D z ∪ used c D w := hcovD.symm ▸ mem_univ r.2
      rcases mem_union.mp hr2_in with hrzD | hrwD
      · rcases mem_union.mp hrzD with ht' | hp'
        · obtain ⟨T, hzT, hTr⟩ := mem_tc.mp ht'
          exact disjoint_left.mp ((hA.1 _ hr_pair).2 T hTr) hzT (by simp)
        · obtain ⟨s, hsD, hzs, hsr⟩ := mem_pc.mp hp'
          rcases mem_insert.mp hsD with rfl | hser
          · simp only [mem_insert, mem_singleton] at hzs
            rcases hzs with h | h; exact hxz h.symm; exact (hZinfo z hz).2.1 (h ▸ hyY)
          · exact disjoint_left.mp ((hA.2 _ (mem_erase.mp hser).2 _ hr_pair (mem_erase.mp hser).1).2 hsr) hzs (by simp)
      · rcases mem_union.mp hrwD with ht' | hp'
        · exact hrnw (mem_union_left _ ht')
        · obtain ⟨s, hsD, hws, hsr⟩ := mem_pc.mp hp'
          rcases mem_insert.mp hsD with rfl | hser
          · simp only [mem_insert, mem_singleton] at hws
            rcases hws with h | h; exact (hZinfo w hw).1 h; exact (hZinfo w hw).2.1 (h ▸ hyY)
          · exact hrnw (mem_union_right _ (mem_pc.mpr ⟨s, (mem_erase.mp hser).2, hws, hsr⟩))
    have hle1_inter : (used c A z ∩ used c A w).card ≤ 1 := by omega
    have hpeq2 : p.2 = q.2 := card_le_one.mp hle1_inter p.2 (hmem_w p hp) q.2 (hmem_w q hq)
    by_contra hpq
    exact disjoint_left.mp ((hA.2 _ (mem_filter.mp (mem_filter.mp hp).1).1 _
      (mem_filter.mp (mem_filter.mp hq).1).1 hpq).2 hpeq2)
      (mem_filter.mp hp).2 (mem_filter.mp hq).2
  -- Lower bound ∑ z ∈ Z, |(nb (rem) z) ∩ Y| ≥ Z₂.card * (Z₁.card + Z₂.card) + Z₁.card * (1 + Z₂.card)!
  have hnb_rem_Z (z : V) (hz : z ∈ Z) :
      (if z ∈ Z₁ then 1 + Z₂.card else Z₁.card + Z₂.card) ≤ ((nb (remaining M A) z) ∩ Y).card := by
    let R := nb (remaining M A) z
    have hR : R.card = rd M A z := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) z
    have hsub : R \ Y ⊆ O ∪ (Z₁.erase z) := fun w hw => by
      obtain ⟨hwR, hwY⟩ := mem_sdiff.mp hw
      by_cases hwO : w ∈ O
      · exact mem_union_left _ hwO
      · apply mem_union_right
        have hh : w ∈ insert x (Y ∪ Z) := by by_contra h; exact hwO (mem_sdiff.mpr ⟨mem_univ _, h⟩)
        rcases mem_insert.mp hh with rfl | hh
        · have he := mem_nb.mp hwR; rw [pair_comm] at he; exact ((hZinfo z hz).2.1 (mem_nb.mpr he)).elim
        · have hwZ := (mem_union.mp hh).resolve_left hwY
          have hwe := mem_nb.mp hwR; have hne := mem_pair_ne (mem_sdiff.mp hwe).1; rw [pair_comm] at hwe
          exact mem_erase.mpr ⟨hne.symm, low_of_edge w z hwZ hz hwe⟩
    have hsp := card_sdiff_add_card_inter R Y
    have hrz := (hZinfo z hz).2.2.1
    change (if z ∈ Z₁ then 1 + Z₂.card else Z₁.card + Z₂.card) ≤ (R ∩ Y).card
    by_cases hz1 : z ∈ Z₁
    · rw [if_pos hz1]
      have hu := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hz1] at hu
      have h1pos : 1 ≤ Z₁.card := card_pos.mpr ⟨z, hz1⟩
      omega
    · rw [if_neg hz1]
      have hsub' : R \ Y ⊆ O := fun w hw =>
        (mem_union.mp (hsub hw)).resolve_right fun h =>
          hz1 (low_of_edge z w hz (mem_filter.mp (mem_of_mem_erase h)).1 (mem_nb.mp (mem_sdiff.mp hw).1))
      have hu := card_le_card hsub'
      omega
  have hrYZ : Z₂.card * (Z₁.card + Z₂.card) + Z₁.card * (1 + Z₂.card) ≤
      ∑ z ∈ Z, ((nb (remaining M A) z) ∩ Y).card := by
    have hsp := sum_sdiff (filter_subset (fun z => (P.filter fun p => z ∈ p.1).card ≤ 1) Z)
      (f := fun z => ((nb (remaining M A) z) ∩ Y).card)
    have h1 : Z₁.card * (1 + Z₂.card) ≤ ∑ z ∈ Z₁, ((nb (remaining M A) z) ∩ Y).card := by
      calc _ = ∑ _z ∈ Z₁, (1 + Z₂.card) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun z hz => by have := hnb_rem_Z z (mem_filter.mp hz).1; rwa [if_pos hz] at this
    have h2 : Z₂.card * (Z₁.card + Z₂.card) ≤ ∑ z ∈ Z₂, ((nb (remaining M A) z) ∩ Y).card := by
      calc _ = ∑ _z ∈ Z₂, (Z₁.card + Z₂.card) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun z hz => by
            have := hnb_rem_Z z (mem_sdiff.mp hz).1; rwa [if_neg (mem_sdiff.mp hz).2] at this
    change ∑ z ∈ Z₂, ((nb (remaining M A) z) ∩ Y).card + ∑ z ∈ Z₁, ((nb (remaining M A) z) ∩ Y).card = _ at hsp
    omega
  -- Pair cross count + hyb + hu' (identical to H2!):
  have hpair_cross : P.card ≤
      ∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card) := by
    let G := Y.biUnion fun y => (((nb (Pairs M) y) ∩ Z) \ nb (remaining M A) y).image (fun z => (y,z))
    have hin (p : P) : ∃ yz ∈ G, p.1.1 = {yz.1,yz.2} := by
      obtain ⟨y,hy,z,_,hz,he,_,_⟩ := hends p.1 p.2
      have hp := (mem_filter.mp p.2).1
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p.1,p.2,mem_sdiff.mpr ⟨by simp [he],hz⟩⟩
      have hpM := (hA.1 _ hp).1; rw [he] at hpM
      have hnot : z ∉ nb (remaining M A) y := fun hh =>
        (mem_sdiff.mp (mem_nb.mp hh)).2 (mem_image.mpr ⟨p.1,hp,he⟩)
      exact ⟨(y,z),mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_nb.mpr hpM,hzZ⟩,hnot⟩,rfl⟩⟩,he⟩
    let f : P → G := fun p => ⟨(hin p).choose,(hin p).choose_spec.1⟩
    have hf : Function.Injective f := fun p q he => Subtype.ext <| by
      by_contra hn
      have hval : (hin p).choose = (hin q).choose := congrArg Subtype.val he
      exact (hA.2 _ (mem_filter.mp p.2).1 _ (mem_filter.mp q.2).1 hn).1
        ((hin p).choose_spec.2.trans (hval.symm ▸ (hin q).choose_spec.2.symm))
    have hcard_f : P.card ≤ G.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    refine hcard_f.trans (card_biUnion_le.trans (sum_le_sum fun y _ => card_image_le.trans (le_of_eq ?_)))
    have hs : (nb (remaining M A) y) ∩ Z ⊆ (nb (Pairs M) y) ∩ Z := fun z hz =>
      mem_inter.mpr ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩
    rw [← card_sdiff_of_subset hs]; congr 1; ext z; simp only [mem_sdiff, mem_inter]; tauto
  have hpair_sum : P.card + (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) ≤
      ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
    have hle (y : V) : ((nb (remaining M A) y) ∩ Z).card ≤ ((nb (Pairs M) y) ∩ Z).card :=
      card_le_card (fun z hz => mem_inter.mpr
        ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1,(mem_inter.mp hz).2⟩)
    calc _ ≤ (∑ y ∈ Y, (((nb (Pairs M) y) ∩ Z).card - ((nb (remaining M A) y) ∩ Z).card)) +
             (∑ y ∈ Y, ((nb (remaining M A) y) ∩ Z).card) := Nat.add_le_add_right hpair_cross _
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => Nat.sub_add_cancel (hle y)
  rw [← cross_count Y Z] at hpair_sum
  have hyb (y : V) (hy : y ∈ Y) : 1 + ((nb (Pairs M) y) ∩ Z).card + 2 * td M y ≤ 11 := by
    let R := nb (Pairs M) y
    have hs : insert x (R ∩ Z) ⊆ R := insert_subset_iff.mpr
      ⟨mem_nb.mpr (by rw [pair_comm]; exact (mem_sdiff.mp (mem_nb.mp hy)).1), inter_subset_left⟩
    have h := card_le_card hs
    rw [card_insert_of_notMem (fun hz => hxYZ (mem_union_right _ (mem_inter.mp hz).2)),
      nb_card (fun _ => pair2)] at h
    have := d_bound hC y; change _ ≤ pd M y at h; change 1 + (R ∩ Z).card + 2 * td M y ≤ 11; omega
  have hu' (y : V) (hy : y ∈ Y) :
      5 ≤ td M y + ((A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1).card := by
    let Ay := (A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1
    have hs : F ⊆ tc c y ∪ Ay.image Prod.snd := fun i hi => by
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨p,hp,hyp,hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpi.symm ▸ hi⟩, hyp⟩, hpi⟩)
    have ht : (tc c y).card ≤ td M y := by have := card_image_le (s := ti (M := M) y) (f := c); rwa [ti_card] at this
    exact hF.trans ((card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ht card_image_le)))
  have hub := sum_le_sum hu'
  rw [sum_add_distrib, sum_const, smul_eq_mul,
    ← sum_inter_incidences (A.filter fun p => p.2 ∈ F) Y Prod.fst, hsumP] at hub
  have hbb := sum_le_sum hyb
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, smul_eq_mul, smul_eq_mul] at hbb
  -- From hub & hbb: ∑ y ∈ Y, |nb(Pairs M) y ∩ Z| ≤ 2 * P.card, hence ∑ z ∈ Z, |nb(rem) z ∩ Y| ≤ P.card!
  -- Combined with hrYZ and hP_ub_Z: Z₂.card * (Z₁.card + Z₂.card) + Z₁.card * Z₂.card ≤ 3 * Z₂.card!
  have hZ2_eq3 : Z₂.card = 3 ∧ Z₁.card = 0 ∧ P.card = 9 := by
    have h1 : Z₂.card * (Z₁.card + Z₂.card) + Z₁.card * (1 + Z₂.card) ≤ 3 * Z₂.card + Z₁.card := by omega
    have hZ2_ne0 : Z₂.card ≠ 0 := by omega
    have hZ2_le3 : Z₂.card ≤ 3 := by nlinarith
    have hZ1_eq0 : Z₁.card = 0 := by nlinarith
    have hZ2_val : Z₂.card = 3 := by omega
    have h9 : Z₂.card * (Z₁.card + Z₂.card) + Z₁.card * (1 + Z₂.card) = 9 := by rw [hZ2_val, hZ1_eq0]
    omega
  -- Now Z.card = 3, P.card = 9, ∑ y ∈ Y, |(nb (Pairs M) y) ∩ Z| ≥ 18, and each term ≤ Z.card = 3,
  -- so EVERY y ∈ Y has |(nb (Pairs M) y) ∩ Z| = 3 ⇒ 1 + 3 + 2 * td M y ≤ 11 ⇒ td M y ≤ 3 ⇒ ∑ td M y ≤ 18,
  -- contradicting hub (30 ≤ ∑ td M y + 9 ≤ 27)!
  have hZ3 : Z.card = 3 := by omega
  have hsum_ge18 : 18 ≤ ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
    rw [hZ2_eq3.1, hZ2_eq3.2.1] at hrYZ; omega
  have hdy_eq3 (y : V) (hy : y ∈ Y) : ((nb (Pairs M) y) ∩ Z).card = 3 := by
    have hle3 (w : V) : ((nb (Pairs M) w) ∩ Z).card ≤ 3 :=
      (card_le_card inter_subset_right).trans (le_of_eq hZ3)
    by_contra hne
    have hlt : ((nb (Pairs M) y) ∩ Z).card ≤ 2 := by have := hle3 y; omega
    have hrest : ∑ w ∈ Y.erase y, ((nb (Pairs M) w) ∩ Z).card ≤ 15 := by
      calc _ ≤ ∑ _w ∈ Y.erase y, 3 := sum_le_sum fun w _ => hle3 w
        _ = 3 * (Y.erase y).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 15 := by rw [card_erase_of_mem hy, hYeq]
    have hadd := add_sum_erase Y (fun w => ((nb (Pairs M) w) ∩ Z).card) hy
    omega
  have htd_sum_le18 : ∑ y ∈ Y, td M y ≤ 18 := by
    calc _ ≤ ∑ _y ∈ Y, 3 := sum_le_sum fun y hy => by have := hyb y hy; have := hdy_eq3 y hy; omega
      _ = 18 := by rw [sum_const, smul_eq_mul, hYeq]
  omega

private abbrev high (M : S) : B := univ.filter fun x => 9 ≤ pd M x + td M x

private lemma degree_five_of_one_high {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    (hone : (high M).card ≤ 1) {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 5 := by
  by_contra! hbad
  have hx6 := degree_six_bound hC h8 hc hpaired hA hm hcard x
  have high_of_six {D : Assign} (hD : Valid c D)
      (hm' : ∀ E, Valid c E → score M E ≤ score M D)
      (hc' : ∀ E, Valid c E → score M E = score M D → E.card ≤ D.card)
      {z : V} (hz : 6 ≤ rd M D z) : z ∈ high M := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! h
    have := degree_five_at_low_load hC h8 hc hpaired hD hm' hc' z (by omega)
    omega
  have hx := high_of_six hA hm hcard hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = 6 := by
    have he : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x
    omega
  have hF : 4 ≤ F.card := by
    have ha := load_bound_nine hC h8 hc hA x
    rw [show F.card = 7 - (used c A x).card by simp [F, card_sdiff_of_subset (subset_univ _)]]; omega
  have covers (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    exact (mem_union.mp ((no_add hA hm hcard he hf).symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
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
  have hxz : x ≠ z := fun hh => hi (mem_union_right _ (mem_pc.mpr ⟨p,hpA,by simp [hep,hh],rfl⟩))
  obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_nb.mp hyY)
  let D := insert (({x,y} : B),p.2) (A.erase (({y,z} : B),p.2))
  have hD : Valid c D := swap_valid hA hp' hi he hf
  obtain ⟨hDc,hDx,hDz,hrest⟩ := swap_counts (mem_pair_ne he) hxz hyz.symm hp' hf
  obtain ⟨hxD,hzD,hrD⟩ := swap_residual hA hD hDx hDz hrest
  have ht := score_transfer h8 hA hD hxz hxD hzD hrD
  have hdeg := ht.1 (hm _ hD)
  have hz : z ∈ high M := by
    by_cases hab : 6 ≤ rd M A z
    · exact high_of_six hA hm hcard hab
    · have heq : score M D = score M A := ht.2 (by omega)
      exact high_of_six hD (fun E hE => heq.symm ▸ hm E hE)
        (fun E hE h => hDc.symm ▸ hcard E hE (h.trans heq)) (by omega)
  exact hxz (Finset.card_le_one.mp hone x hx z hz)

/-- Reusable `edge_color7` lemma: for `rd M A x = 6`, if `z, w ∈ Z` have `{z, w} ∈ remaining M A`,
then `z` is incident to at most ONE edge of `P` (where `P = {p ∈ A | p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty}`)! -/
private lemma edge_color7 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x z w : V} (hrx6 : rd M A x = 6) (hrz5 : rd M A z = 5) (hrw5 : rd M A w = 5)
    (hzx : z ≠ x) (hwx : w ≠ x) (hzw : ({z, w} : B) ∈ remaining M A)
    (P : Assign) (hP_sub : P ⊆ A)
    (hP_F : ∀ p ∈ P, p.2 ∉ used c A x)
    (hP_Y : ∀ p ∈ P, z ∈ p.1 → ∃ y ∈ nb (remaining M A) x, p.1 = {y, z})
    (hz_nY : z ∉ nb (remaining M A) x) (hw_nY : w ∉ nb (remaining M A) x) :
    (P.filter fun p => z ∈ p.1).card ≤ 1 := by
  have hn := mem_pair_ne (mem_sdiff.mp hzw).1
  have hcov_zw := no_add hA hm hcard (mem_sdiff.mp hzw).1 (mem_sdiff.mp hzw).2
  have huz_le4 : (used c A z).card ≤ 4 := by have := load_bound_nine hC h8 hc hA z; omega
  have huw_le4 : (used c A w).card ≤ 4 := by have := load_bound_nine hC h8 hc hA w; omega
  have hcnt := card_union_add_card_inter (used c A z) (used c A w)
  rw [hcov_zw, card_univ, Fintype.card_fin] at hcnt
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  have hmem_w (r : Entry) (hr : r ∈ P.filter fun p => z ∈ p.1) : r.2 ∈ used c A z ∩ used c A w := by
    obtain ⟨hrP, hzr⟩ := mem_filter.mp hr
    have hr_z : r.2 ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨r, hP_sub hrP, hzr, rfl⟩)
    refine mem_inter.mpr ⟨hr_z, ?_⟩
    by_contra hrnw
    obtain ⟨y, hyY, hr1⟩ := hP_Y r hrP hzr
    have hrA := hP_sub hrP
    have hr_pair : (({y, z} : B), r.2) ∈ A := by rcases r with ⟨e, j⟩; dsimp at hr1 ⊢; rwa [← hr1]
    obtain ⟨hexy, hfxy⟩ := mem_sdiff.mp (mem_nb.mp hyY)
    let D := insert (({x, y} : B), r.2) (A.erase (({y, z} : B), r.2))
    have hD : Valid c D := swap_valid hA hr_pair (hP_F r hrP) hexy hfxy
    obtain ⟨hDc, hDx, hDz, hrest⟩ := swap_counts (mem_pair_ne hexy) hzx.symm (mem_pair_ne (hA.1 _ hr_pair).1) hr_pair hfxy
    obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h8 hA hD hzx.symm hxD hzD hrD
    have hs : score M D = score M A := ht.2 (by omega)
    have hDmax (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hs.symm ▸ hm E hE
    have hDcard (E : Assign) (hE : Valid c E) (hh : score M E = score M D) : E.card ≤ D.card :=
      hDc.symm ▸ hcard E hE (hh.trans hs)
    have hzwD : ({z, w} : B) ∈ remaining M D := by
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hzw).1, fun hin => ?_⟩
      obtain ⟨s, hsD, hs1⟩ := mem_image.mp hin
      rcases mem_insert.mp hsD with rfl | hser
      · dsimp at hs1
        have : z ∈ ({x, y} : B) := by rw [hs1]; simp
        rcases mem_insert.mp this with h | h; exact hzx h; exact hz_nY ((mem_singleton.mp h) ▸ hyY)
      · exact (mem_sdiff.mp hzw).2 (mem_image.mpr ⟨s, (mem_erase.mp hser).2, hs1⟩)
    have hcovD := no_add hD hDmax hDcard (mem_sdiff.mp hzwD).1 (mem_sdiff.mp hzwD).2
    have hr2_in : r.2 ∈ used c D z ∪ used c D w := hcovD.symm ▸ mem_univ r.2
    rcases mem_union.mp hr2_in with hrzD | hrwD
    · rcases mem_union.mp hrzD with ht' | hp'
      · obtain ⟨T, hzT, hTr⟩ := mem_tc.mp ht'
        exact disjoint_left.mp ((hA.1 _ hr_pair).2 T hTr) hzT (by simp)
      · obtain ⟨s, hsD, hzs, hsr⟩ := mem_pc.mp hp'
        rcases mem_insert.mp hsD with rfl | hser
        · simp only [mem_insert, mem_singleton] at hzs
          rcases hzs with h | h; exact hzx h; exact hz_nY (h ▸ hyY)
        · exact disjoint_left.mp ((hA.2 _ (mem_erase.mp hser).2 _ hr_pair (mem_erase.mp hser).1).2 hsr) hzs (by simp)
    · rcases mem_union.mp hrwD with ht' | hp'
      · exact hrnw (mem_union_left _ ht')
      · obtain ⟨s, hsD, hws, hsr⟩ := mem_pc.mp hp'
        rcases mem_insert.mp hsD with rfl | hser
        · simp only [mem_insert, mem_singleton] at hws
          rcases hws with h | h; exact hwx h; exact hw_nY (h ▸ hyY)
        · exact hrnw (mem_union_right _ (mem_pc.mpr ⟨s, (mem_erase.mp hser).2, hws, hsr⟩))
  have hle1_inter : (used c A z ∩ used c A w).card ≤ 1 := by omega
  have hpeq2 : p.2 = q.2 := card_le_one.mp hle1_inter p.2 (hmem_w p hp) q.2 (hmem_w q hq)
  by_contra hpq
  exact disjoint_left.mp ((hA.2 _ (hP_sub (mem_filter.mp hp).1) _
    (hP_sub (mem_filter.mp hq).1) hpq).2 hpeq2)
    (mem_filter.mp hp).2 (mem_filter.mp hq).2

/-- No triangle of remaining edges among vertices in `high M` with `rd = 5` (3 + 3 + 3 = 9 > 7). -/
private lemma no_triangle_high {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {W : B} (hW : W ⊆ univ.filter fun v => rd M A v = 5)
    (_hWhigh : W ⊆ high M)
    (hdeg2 : ∀ v ∈ W, 2 ≤ ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W).card)
    (hW3 : W.card = 3) : False := by
  obtain ⟨a, b, d, hab, had, hbd, hWeq⟩ := Finset.card_eq_three.mp hW3
  have haW : a ∈ W := by rw [hWeq]; simp
  have hbW : b ∈ W := by rw [hWeq]; simp
  have hdW : d ∈ W := by rw [hWeq]; simp
  have hsub_all (u v w : V) (h1 : u ∈ W) (h2 : v ∈ W) (h3 : w ∈ W) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hWe : W = {u, v, w}) : ({u, v} : B) ∈ remaining M A ∧ ({u, w} : B) ∈ remaining M A := by
    have hsub : ((remaining M A).filter fun e => u ∈ e ∧ e ⊆ W) ⊆ {{u, v}, {u, w}} := fun e he => by
      obtain ⟨heR, hue, heW⟩ := mem_filter.mp he
      obtain ⟨z, huz, hez⟩ := ends (pair2 (mem_sdiff.mp heR).1) hue
      have hzW : z ∈ W := heW (by rw [hez]; simp)
      rw [hWe] at hzW; simp only [mem_insert, mem_singleton] at hzW
      rcases hzW with rfl | rfl | rfl
      · exact (huz rfl).elim
      · exact mem_insert_self _ _ |> (hez ▸ ·)
      · exact mem_insert_of_mem (mem_singleton.mpr hez)
    have h2' := hdeg2 u h1
    have hne : ({u, v} : B) ≠ {u, w} := fun h => by
      have : v ∈ ({u, w} : B) := by rw [← h]; simp
      simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact huv h'.symm; exact hvw h'
    have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hne]; exact h2')
    exact ⟨(mem_filter.mp (heq.symm ▸ mem_insert_self _ _)).1,
           (mem_filter.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
  obtain ⟨habR, hadR⟩ := hsub_all a b d haW hbW hdW hab had hbd hWeq
  obtain ⟨_, hbdR⟩ := hsub_all b a d hbW haW hdW hab.symm hbd had (by rw [hWeq]; ext x; simp; tauto)
  have hmiss (u : V) (huW : u ∈ W) : 3 ≤ ((univ : Finset I) \ used c A u).card := by
    have hru5 : rd M A u = 5 := (mem_filter.mp (hW huW)).2
    have hlu := load_bound_nine hC h8 hc hA u
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hdj (u v : V) (huvR : ({u, v} : B) ∈ remaining M A) :
      Disjoint ((univ : Finset I) \ used c A u) ((univ : Finset I) \ used c A v) := by
    rw [disjoint_left]; intro i h1 h2
    have hcov := no_add hA hm hcard (mem_sdiff.mp huvR).1 (mem_sdiff.mp huvR).2
    have hi : i ∈ used c A u ∪ used c A v := hcov.symm ▸ mem_univ i
    exact (mem_union.mp hi).elim (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).2
  have hdj1 := hdj a b habR
  have hdj2 := hdj a d hadR
  have hdj3 := hdj b d hbdR
  have hle7 : (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A d)).card ≤ 7 :=
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj2, hdj3⟩), card_union_of_disjoint hdj1] at hle7
  have ha3 := hmiss a haW; have hb3 := hmiss b hbW; have hd3 := hmiss d hdW
  omega

/-- Pointwise pair-incidence bound: `2 * ∑ |T ∩ Y| ≤ 3 * |TF| + C(|Y|, 2)`, with equality characterization. -/
private lemma pair_inc_bound {L M : S} (hC : Core L M)
    (TF : Finset ↑(Triples M)) (Y : B) :
    2 * (∑ T ∈ TF, (T.1 ∩ Y).card) ≤ 3 * TF.card + (Y.card).choose 2 ∧
    (2 * (∑ T ∈ TF, (T.1 ∩ Y).card) = 3 * TF.card + (Y.card).choose 2 →
      TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) = Y.powersetCard 2) := by
  have hdisj : (TF : Set ↑(Triples M)).PairwiseDisjoint fun T => (T.1 ∩ Y).powersetCard 2 := by
    intro T1 _ T2 _ h12; rw [Function.onFun, disjoint_left]; intro e he1 he2
    have h1 := mem_powersetCard.mp he1; have h2 := mem_powersetCard.mp he2
    have hsub : e ⊆ T1.1 ∩ T2.1 := subset_inter (h1.1.trans inter_subset_left) (h2.1.trans inter_subset_left)
    have hc := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => h12 (Subtype.ext h)))
    omega
  have hsub : TF.biUnion (fun T => (T.1 ∩ Y).powersetCard 2) ⊆ Y.powersetCard 2 :=
    biUnion_subset.mpr fun T _ e he => by
      have h := mem_powersetCard.mp he; exact mem_powersetCard.mpr ⟨h.1.trans inter_subset_right, h.2⟩
  have hcov : ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card ≤ (Y.card).choose 2 := by
    rw [← card_biUnion hdisj, ← card_powersetCard]; exact card_le_card hsub
  have hpt (T : ↑(Triples M)) : 2 * (T.1 ∩ Y).card ≤ 3 + ((T.1 ∩ Y).powersetCard 2).card := by
    rw [card_powersetCard]
    have hle3 : (T.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
    interval_cases (T.1 ∩ Y).card <;> decide
  have hsum : 2 * (∑ T ∈ TF, (T.1 ∩ Y).card) ≤ 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card := by
    rw [mul_sum]
    calc _ ≤ ∑ T ∈ TF, (3 + ((T.1 ∩ Y).powersetCard 2).card) := sum_le_sum fun T _ => hpt T
      _ = 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  refine ⟨by omega, fun heq => eq_of_subset_of_card_le hsub (by rw [card_biUnion hdisj, card_powersetCard]; omega)⟩

set_option maxHeartbeats 1200000 in
/-- Case A of `degree_five_of_three_high`: `|Y| = 6`, `y5 ∈ Y` lies in 4 triples of `TF`,
and every `y ∈ Y.erase y5` lies in `≥ 3` triples of `TF`, under paired coloring on `|F| = 4`. -/
private lemma deg5_3high_caseA {L M : S} (hC : Core L M)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {Y : B} (hY6 : Y.card = 6) {F : Finset I} (hF4 : F.card = 4)
    {y5 : V} (hy5 : y5 ∈ Y)
    (hTF_in4 : (((Triples M).attach.filter fun T => c T ∈ F).filter fun T => y5 ∈ T.1).card = 4)
    (hdeg3 : ∀ y ∈ Y.erase y5, 3 ≤ (((Triples M).attach.filter fun T => c T ∈ F).filter fun T => y ∈ T.1).card) :
    False := by
  let TF := (Triples M).attach.filter fun T => c T ∈ F
  let TF_in := TF.filter fun T => y5 ∈ T.1
  let TF_out := TF \ TF_in
  let Y5 := Y.erase y5
  have hY5_card : Y5.card = 5 := by dsimp [Y5]; rw [card_erase_of_mem hy5, hY6]
  have hTF_le8 : TF.card ≤ 8 := by
    have hu : TF = F.biUnion fun i => (Triples M).attach.filter fun T => c T = i := by
      ext T; simp only [TF, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
    rw [hu, card_biUnion]
    · calc _ ≤ ∑ _i ∈ F, 2 := sum_le_sum fun i _ => hpaired i
        _ = 2 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 8 := by omega
    · intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro T h1 h2
      exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hTFin_sub : TF_in ⊆ TF := filter_subset _ _
  change TF_in.card = 4 at hTF_in4
  have hTFout_le4 : TF_out.card ≤ 4 := by
    have := card_sdiff_add_card_eq_card hTFin_sub; change TF_out.card + TF_in.card = TF.card at this; omega
  have hdj_in : (TF_in : Set ↑(Triples M)).PairwiseDisjoint fun T => T.1 ∩ Y5 := by
    intro T1 h1 T2 h2 h12; rw [Function.onFun, disjoint_left]; intro w hw1 hw2
    have hwy5 : w ≠ y5 := (mem_erase.mp (mem_inter.mp hw1).2).1
    have hsub : ({y5, w} : B) ⊆ T1.1 ∩ T2.1 := by
      simp [insert_subset_iff, (mem_filter.mp h1).2, (mem_filter.mp h2).2, (mem_inter.mp hw1).1, (mem_inter.mp hw2).1]
    have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => h12 (Subtype.ext h)))
    rw [card_pair hwy5.symm] at hc'; omega
  have hsum_in_le5 : ∑ T ∈ TF_in, (T.1 ∩ Y5).card ≤ 5 := by
    rw [← card_biUnion hdj_in]
    exact (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)).trans (le_of_eq hY5_card)
  have hsum_all_ge15 : 15 ≤ ∑ T ∈ TF, (T.1 ∩ Y5).card := by
    have hsw : ∑ T ∈ TF, (T.1 ∩ Y5).card = ∑ y ∈ Y5, (TF.filter fun T => y ∈ T.1).card := by
      have h1 (T : ↑(Triples M)) : (T.1 ∩ Y5).card = (Y5.filter (· ∈ T.1)).card := by congr 1; ext y; simp [and_comm]
      simp only [h1, card_filter]; rw [Finset.sum_comm]
    rw [hsw]
    calc 15 = ∑ _y ∈ Y5, 3 := by rw [sum_const, smul_eq_mul, hY5_card]
      _ ≤ _ := sum_le_sum hdeg3
  have hsum_split : ∑ T ∈ TF_out, (T.1 ∩ Y5).card + ∑ T ∈ TF_in, (T.1 ∩ Y5).card = ∑ T ∈ TF, (T.1 ∩ Y5).card :=
    sum_sdiff hTFin_sub
  have hsum_out_ge10 : 10 ≤ ∑ T ∈ TF_out, (T.1 ∩ Y5).card := by omega
  let Out3 := TF_out.filter fun T => (T.1 ∩ Y5).card = 3
  have hOut3_le2 : Out3.card ≤ 2 := by
    by_contra! hgt2
    obtain ⟨S3, hS3_sub, hS3_3⟩ := exists_subset_card_eq (by omega : 3 ≤ Out3.card)
    obtain ⟨T1, T2, T3, h12, h13, h23, hS3_eq⟩ := card_eq_three.mp hS3_3
    have hT_sub (T : ↑(Triples M)) (hT : T ∈ Out3) : T.1 ⊆ Y5 := by
      have h3 : (T.1 ∩ Y5).card = 3 := (mem_filter.mp hT).2
      have heq : T.1 ∩ Y5 = T.1 := eq_of_subset_of_card_le inter_subset_left (by rw [h3_triples hC T.1 T.2, h3])
      exact heq ▸ inter_subset_right
    have hT1 : T1.1 ⊆ Y5 := hT_sub T1 (hS3_sub (hS3_eq.symm ▸ by simp))
    have hT2 : T2.1 ⊆ Y5 := hT_sub T2 (hS3_sub (hS3_eq.symm ▸ by simp))
    have hT3 : T3.1 ⊆ Y5 := hT_sub T3 (hS3_sub (hS3_eq.symm ▸ by simp))
    have h1c := h3_triples hC T1.1 T1.2; have h2c := h3_triples hC T2.1 T2.2; have h3c := h3_triples hC T3.1 T3.2
    have hl12 := hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => h12 (Subtype.ext h))
    have hl13 := hlin_triples hC T1.1 T1.2 T3.1 T3.2 (fun h => h13 (Subtype.ext h))
    have hl23 := hlin_triples hC T2.1 T2.2 T3.1 T3.2 (fun h => h23 (Subtype.ext h))
    have hun12 : (T1.1 ∪ T2.1).card ≤ 5 := (card_le_card (union_subset hT1 hT2)).trans (le_of_eq hY5_card)
    have hci12 := card_union_add_card_inter T1.1 T2.1
    have hun12_eq : T1.1 ∪ T2.1 = Y5 := eq_of_subset_of_card_le (union_subset hT1 hT2) (by omega)
    have hsub3 : T3.1 ⊆ (T3.1 ∩ T1.1) ∪ (T3.1 ∩ T2.1) := fun w hw => by
      have hwU : w ∈ T1.1 ∪ T2.1 := hun12_eq.symm ▸ hT3 hw
      exact (mem_union.mp hwU).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨hw, h⟩))
        (fun h => mem_union_right _ (mem_inter.mpr ⟨hw, h⟩))
    have hc3 := (card_le_card hsub3).trans (card_union_le _ _)
    rw [inter_comm T3.1 T1.1, inter_comm T3.1 T2.1] at hc3; omega
  have hOut_ub : ∑ T ∈ TF_out, (T.1 ∩ Y5).card ≤ 3 * Out3.card + 2 * (TF_out \ Out3).card := by
    have hsp := sum_sdiff (filter_subset (fun T : ↑(Triples M) => (T.1 ∩ Y5).card = 3) TF_out) (f := fun T => (T.1 ∩ Y5).card)
    have h1 : ∑ T ∈ Out3, (T.1 ∩ Y5).card = 3 * Out3.card := by
      calc _ = ∑ _T ∈ Out3, 3 := sum_congr rfl fun T hT => (mem_filter.mp hT).2
        _ = 3 * Out3.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ T ∈ TF_out \ Out3, (T.1 ∩ Y5).card ≤ 2 * (TF_out \ Out3).card := by
      calc _ ≤ ∑ _T ∈ TF_out \ Out3, 2 := sum_le_sum fun T hT => by
              have hle3 : (T.1 ∩ Y5).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
              have hne3 : (T.1 ∩ Y5).card ≠ 3 := fun h => (mem_sdiff.mp hT).2 (mem_filter.mpr ⟨(mem_sdiff.mp hT).1, h⟩)
              omega
        _ = 2 * (TF_out \ Out3).card := by rw [sum_const, smul_eq_mul, mul_comm]
    change ∑ T ∈ TF_out \ Out3, (T.1 ∩ Y5).card + ∑ T ∈ Out3, (T.1 ∩ Y5).card = _ at hsp; omega
  have hOut_card_sp := card_sdiff_add_card_eq_card (filter_subset (fun T : ↑(Triples M) => (T.1 ∩ Y5).card = 3) TF_out)
  change (TF_out \ Out3).card + Out3.card = TF_out.card at hOut_card_sp
  have hOut3_eq2 : Out3.card = 2 := by omega
  have hOutR_eq2 : (TF_out \ Out3).card = 2 := by omega
  have hTFout_4 : TF_out.card = 4 := by omega
  have hsum_in_5 : ∑ T ∈ TF_in, (T.1 ∩ Y5).card = 5 := by omega
  have hex_T0 : ∃ T0 ∈ TF_in, (T0.1 ∩ Y5).card = 2 := by
    by_contra! hno
    have hle4 : ∑ T ∈ TF_in, (T.1 ∩ Y5).card ≤ 4 := by
      calc _ ≤ ∑ _T ∈ TF_in, 1 := sum_le_sum fun T hT => by
              have hle2 : (T.1 ∩ Y5).card ≤ 2 := by
                have hs : T.1 ∩ Y5 ⊆ T.1.erase y5 := fun w hw => mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
                have := card_le_card hs; rwa [card_erase_of_mem (mem_filter.mp hT).2, h3_triples hC T.1 T.2] at this
              have := hno T hT; omega
        _ = TF_in.card := by simp
        _ = 4 := hTF_in4
    omega
  obtain ⟨T0, hT0_in, hT0_2⟩ := hex_T0
  obtain ⟨u, v, huv, hT0_eq⟩ := card_eq_two.mp hT0_2
  have hu_T0 : u ∈ T0.1 := (mem_inter.mp (hT0_eq.symm ▸ mem_insert_self u {v})).1
  have hu_Y5 : u ∈ Y5 := (mem_inter.mp (hT0_eq.symm ▸ mem_insert_self u {v})).2
  have hv_T0 : v ∈ T0.1 := (mem_inter.mp (hT0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self v))).1
  have hv_Y5 : v ∈ Y5 := (mem_inter.mp (hT0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self v))).2
  obtain ⟨T1, T2, h12, hOut3_eq⟩ := card_eq_two.mp hOut3_eq2
  obtain ⟨T3, T4, h34, hOutR_eq⟩ := card_eq_two.mp hOutR_eq2
  have hT1_m : T1 ∈ Out3 := hOut3_eq.symm ▸ by simp
  have hT2_m : T2 ∈ Out3 := hOut3_eq.symm ▸ by simp
  have hT3_m : T3 ∈ TF_out \ Out3 := hOutR_eq.symm ▸ by simp
  have hT4_m : T4 ∈ TF_out \ Out3 := hOutR_eq.symm ▸ by simp
  have hT1_sub : T1.1 ⊆ Y5 := (eq_of_subset_of_card_le inter_subset_left (by rw [h3_triples hC T1.1 T1.2, (mem_filter.mp hT1_m).2])) ▸ inter_subset_right
  have hT2_sub : T2.1 ⊆ Y5 := (eq_of_subset_of_card_le inter_subset_left (by rw [h3_triples hC T2.1 T2.2, (mem_filter.mp hT2_m).2])) ▸ inter_subset_right
  have hun12_eq : T1.1 ∪ T2.1 = Y5 := by
    have hl12 := hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => h12 (Subtype.ext h))
    have h1c := h3_triples hC T1.1 T1.2; have h2c := h3_triples hC T2.1 T2.2
    have hci := card_union_add_card_inter T1.1 T2.1
    exact eq_of_subset_of_card_le (union_subset hT1_sub hT2_sub) (by omega)
  have hno_both (T : ↑(Triples M)) (hT : T ∈ TF_out) : ¬ (u ∈ T.1 ∧ v ∈ T.1) := fun ⟨huT, hvT⟩ => by
    have hne : T.1 ≠ T0.1 := fun h => (mem_sdiff.mp hT).2 (Subtype.ext h ▸ hT0_in)
    have hsub : ({u, v} : B) ⊆ T.1 ∩ T0.1 := by simp [insert_subset_iff, huT, hvT, hu_T0, hv_T0]
    have hc' := (card_le_card hsub).trans (hlin_triples hC T.1 T.2 T0.1 T0.2 hne)
    rw [card_pair huv] at hc'; omega
  have huv_in12 : (u ∈ T1.1 ∨ v ∈ T1.1) ∧ (u ∈ T2.1 ∨ v ∈ T2.1) := by
    have huU : u ∈ T1.1 ∪ T2.1 := hun12_eq.symm ▸ hu_Y5
    have hvU : v ∈ T1.1 ∪ T2.1 := hun12_eq.symm ▸ hv_Y5
    rcases mem_union.mp huU with hu1 | hu2 <;> rcases mem_union.mp hvU with hv1 | hv2
    · exact ((hno_both T1 (mem_filter.mp hT1_m).1) ⟨hu1, hv1⟩).elim
    · exact ⟨Or.inl hu1, Or.inr hv2⟩
    · exact ⟨Or.inr hv1, Or.inl hu2⟩
    · exact ((hno_both T2 (mem_filter.mp hT2_m).1) ⟨hu2, hv2⟩).elim
  have hhit_34 (w : V) (hw_Y5 : w ∈ Y5) (hw_T0 : w ∈ T0.1) (hw_not_both12 : ¬ (w ∈ T1.1 ∧ w ∈ T2.1)) : w ∈ T3.1 ∨ w ∈ T4.1 := by
    by_contra! hno
    have hsub : TF.filter (fun T => w ∈ T.1) ⊆ {T0, T1, T2} := fun T hT => by
      have hTF_T := (mem_filter.mp hT).1; have hwT := (mem_filter.mp hT).2
      by_cases hTin : T ∈ TF_in
      · have hTeq : T = T0 := by
          by_contra hne
          exact disjoint_left.mp (hdj_in hTin hT0_in hne) (mem_inter.mpr ⟨hwT, hw_Y5⟩) (mem_inter.mpr ⟨hw_T0, hw_Y5⟩)
        rw [hTeq]; simp
      · have hTout : T ∈ TF_out := mem_sdiff.mpr ⟨hTF_T, hTin⟩
        by_cases h3 : T ∈ Out3
        · rw [hOut3_eq] at h3; simp only [mem_insert, mem_singleton] at h3 ⊢; tauto
        · have hR : T ∈ TF_out \ Out3 := mem_sdiff.mpr ⟨hTout, h3⟩
          rw [hOutR_eq] at hR; rcases mem_insert.mp hR with rfl | h4'
          · exact (hno.1 hwT).elim
          · exact (hno.2 ((mem_singleton.mp h4') ▸ hwT)).elim
    have hle2 : (TF.filter (fun T => w ∈ T.1)).card ≤ 2 := by
      by_cases hw1 : w ∈ T1.1
      · have hw2 : w ∉ T2.1 := fun h => hw_not_both12 ⟨hw1, h⟩
        have hsub2 : TF.filter (fun T => w ∈ T.1) ⊆ {T0, T1} := fun T hT => by
          have hm := hsub hT; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (hw2 (mem_filter.mp hT).2).elim
        exact (card_le_card hsub2).trans card_le_two
      · have hsub2 : TF.filter (fun T => w ∈ T.1) ⊆ {T0, T2} := fun T hT => by
          have hm := hsub hT; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl; exact Or.inl rfl; exact (hw1 (mem_filter.mp hT).2).elim; exact Or.inr rfl
        exact (card_le_card hsub2).trans card_le_two
    have := hdeg3 w hw_Y5; change 3 ≤ (TF.filter fun T => w ∈ T.1).card at this; omega
  have hu_not12 : ¬ (u ∈ T1.1 ∧ u ∈ T2.1) := fun ⟨h1, h2⟩ => by
    have hvU : v ∈ T1.1 ∪ T2.1 := hun12_eq.symm ▸ hv_Y5
    rcases mem_union.mp hvU with hv1 | hv2
    · exact hno_both T1 (mem_filter.mp hT1_m).1 ⟨h1, hv1⟩
    · exact hno_both T2 (mem_filter.mp hT2_m).1 ⟨h2, hv2⟩
  have hv_not12 : ¬ (v ∈ T1.1 ∧ v ∈ T2.1) := fun ⟨h1, h2⟩ => by
    have huU : u ∈ T1.1 ∪ T2.1 := hun12_eq.symm ▸ hu_Y5
    rcases mem_union.mp huU with hu1 | hu2
    · exact hno_both T1 (mem_filter.mp hT1_m).1 ⟨hu1, h1⟩
    · exact hno_both T2 (mem_filter.mp hT2_m).1 ⟨hu2, h2⟩
  have hu34 := hhit_34 u hu_Y5 hu_T0 hu_not12
  have hv34 := hhit_34 v hv_Y5 hv_T0 hv_not12
  have hall_meet : ∀ T ∈ TF_out, (T.1 ∩ T0.1).Nonempty := fun T hT => by
    by_cases h3 : T ∈ Out3
    · rw [hOut3_eq] at h3; rcases mem_insert.mp h3 with rfl | h2'
      · exact huv_in12.1.elim (fun h => ⟨u, mem_inter.mpr ⟨h, hu_T0⟩⟩) (fun h => ⟨v, mem_inter.mpr ⟨h, hv_T0⟩⟩)
      · rw [mem_singleton.mp h2']
        exact huv_in12.2.elim (fun h => ⟨u, mem_inter.mpr ⟨h, hu_T0⟩⟩) (fun h => ⟨v, mem_inter.mpr ⟨h, hv_T0⟩⟩)
    · have hR : T ∈ TF_out \ Out3 := mem_sdiff.mpr ⟨hT, h3⟩
      rw [hOutR_eq] at hR; rcases mem_insert.mp hR with rfl | h4'
      · rcases hu34 with hu3 | hu4
        · exact ⟨u, mem_inter.mpr ⟨hu3, hu_T0⟩⟩
        · rcases hv34 with hv3 | hv4
          · exact ⟨v, mem_inter.mpr ⟨hv3, hv_T0⟩⟩
          · exact (hno_both T4 (mem_sdiff.mp hT4_m).1 ⟨hu4, hv4⟩).elim
      · rw [mem_singleton.mp h4']
        rcases hu34 with hu3 | hu4
        · rcases hv34 with hv3 | hv4
          · exact (hno_both T3 (mem_sdiff.mp hT3_m).1 ⟨hu3, hv3⟩).elim
          · exact ⟨v, mem_inter.mpr ⟨hv4, hv_T0⟩⟩
        · exact ⟨u, mem_inter.mpr ⟨hu4, hu_T0⟩⟩
  have hc_in_inj : Set.InjOn c (TF_in : Set ↑(Triples M)) := fun A1 h1 A2 h2 heq => by
    by_contra hne; exact hc A1 A2 hne ⟨y5, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
  have hc_in_eq : TF_in.image c = F := eq_of_subset_of_card_le
    (fun i hi => by obtain ⟨T, hT, rfl⟩ := mem_image.mp hi; exact (mem_filter.mp (mem_filter.mp hT).1).2)
    (by rw [card_image_of_injOn hc_in_inj, hTF_in4, hF4])
  have hc_out_inj : Set.InjOn c (TF_out : Set ↑(Triples M)) := fun A1 h1 A2 h2 heq => by
    by_contra hne
    have hci : c A1 ∈ F := (mem_filter.mp (mem_sdiff.mp h1).1).2
    obtain ⟨A0, hA0_in, hA0_c⟩ := mem_image.mp (hc_in_eq.symm ▸ hci)
    have hA0_ne1 : A0 ≠ A1 := fun h => (mem_sdiff.mp h1).2 (h ▸ hA0_in)
    have hA0_ne2 : A0 ≠ A2 := fun h => (mem_sdiff.mp h2).2 (h ▸ hA0_in)
    have hsub3 : ({A0, A1, A2} : Finset ↑(Triples M)) ⊆ (Triples M).attach.filter fun T => c T = c A1 := by
      simp [insert_subset_iff, hA0_c, heq]
    have h3 := (card_le_card hsub3).trans (hpaired (c A1))
    rw [card_insert_of_notMem (by simp [hA0_ne1, hA0_ne2]), card_pair hne] at h3; omega
  have hc_out_eq : TF_out.image c = F := eq_of_subset_of_card_le
    (fun i hi => by obtain ⟨T, hT, rfl⟩ := mem_image.mp hi; exact (mem_filter.mp (mem_sdiff.mp hT).1).2)
    (by rw [card_image_of_injOn hc_out_inj, hTFout_4, hF4])
  obtain ⟨T', hT'_out, hT'_c⟩ := mem_image.mp (hc_out_eq.symm ▸ (mem_filter.mp (mem_filter.mp hT0_in).1).2)
  have hne : T' ≠ T0 := fun h => (mem_sdiff.mp hT'_out).2 (h ▸ hT0_in)
  exact hc T' T0 hne (hall_meet T' hT'_out) hT'_c

set_option maxHeartbeats 1200000 in
/-- Case B helper: a color `j ∈ used x` avoiding `z1, z2` that is used by `≥ 5` vertices of `Y`
and has no triple at `≥ 4` vertices of `Y` covers `≥ 2` pairs of `Y` (all disjoint from `TF`). -/
private lemma color_covers_two_pairs_in_Y {L M : S} (hC : Core L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x z1 z2 : V} {Y P_union S4 W : B}
    (hY_rem : Y = nb (remaining M A) x)
    (hW_eq : W = univ \ (({x, z1, z2} : B) ∪ Y)) (hW3 : W.card = 3)
    (hPu_sub : P_union ⊆ Y) (hPu_ge5 : 5 ≤ P_union.card)
    (hS4_sub : S4 ⊆ P_union) (hS4_ge4 : 4 ≤ S4.card)
    {j : I} (hjx : j ∈ used c A x) (hj1 : j ∉ used c A z1) (hj2 : j ∉ used c A z2)
    (hPu_j : ∀ y ∈ P_union, j ∈ used c A y)
    (hS4_no_tr : ∀ y ∈ S4, ∀ T : ↑(Triples M), y ∈ T.1 → c T ≠ j) :
    let Ej := ((A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).image Prod.fst) ∪
              (((Triples M).attach.filter fun T => c T = j).biUnion fun T => (T.1 ∩ Y).powersetCard 2)
    2 ≤ Ej.card ∧ Ej ⊆ Y.powersetCard 2 := by
  intro Ej
  have hEj_sub : Ej ⊆ Y.powersetCard 2 := union_subset
    (fun e he => by obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact mem_powersetCard.mpr ⟨(mem_filter.mp hp).2.2, pair2 (hA.1 p (mem_filter.mp hp).1).1⟩)
    (biUnion_subset.mpr fun _ _ e he => mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans inter_subset_right, (mem_powersetCard.mp he).2⟩)
  refine ⟨?_, hEj_sub⟩
  have hex_wx : ∃ wx ∈ W,
      (∀ T : ↑(Triples M), c T = j → x ∉ T.1 → wx ∉ T.1) ∧
      (∀ p ∈ A, p.2 = j → x ∉ p.1 → wx ∉ p.1) := by
    rcases mem_union.mp hjx with ht | hp
    · obtain ⟨Tx, hxTx, hTxj⟩ := mem_tc.mp ht
      have hTx_nY : ∀ y ∈ Y, y ∉ Tx.1 := fun y hy hyTx => by
        have hp := (mem_sdiff.mp (mem_nb.mp (hY_rem ▸ hy))).1
        have hne : ({x, y} : B) ≠ Tx.1 := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC Tx.1 Tx.2; rw [h] at c1; omega
        have hsub : ({x, y} : B) ⊆ ({x, y} : B) ∩ Tx.1 := by simp [hxTx, hyTx]
        have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hp).1) Tx.1 (Core.subset hC (mem_filter.mp Tx.2).1) hne)
        rw [card_pair (mem_pair_ne hp)] at hc'; omega
      have hTx_nz1 : z1 ∉ Tx.1 := fun h => hj1 (mem_union_left _ (mem_tc.mpr ⟨Tx, h, hTxj⟩))
      have hTx_nz2 : z2 ∉ Tx.1 := fun h => hj2 (mem_union_left _ (mem_tc.mpr ⟨Tx, h, hTxj⟩))
      obtain ⟨wx, hwx⟩ := card_pos.mp (by rw [card_erase_of_mem hxTx, h3_triples hC Tx.1 Tx.2]; decide : 0 < (Tx.1.erase x).card)
      have hwx_ne : wx ≠ x := (mem_erase.mp hwx).1; have hwx_Tx : wx ∈ Tx.1 := (mem_erase.mp hwx).2
      have hwxW : wx ∈ W := by
        rw [hW_eq]; refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_union.mp h with h3 | hY
        · simp only [mem_insert, mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl; exact hwx_ne rfl; exact hTx_nz1 hwx_Tx; exact hTx_nz2 hwx_Tx
        · exact hTx_nY wx hY hwx_Tx
      exact ⟨wx, hwxW,
        fun T hTj hxT hwxT => hc T Tx (fun h => hxT (h ▸ hxTx)) ⟨wx, mem_inter.mpr ⟨hwxT, hwx_Tx⟩⟩ (hTj.trans hTxj.symm),
        fun p hpA hpj _ hwxp => disjoint_left.mp ((hA.1 p hpA).2 Tx (hTxj.trans hpj.symm)) hwx_Tx hwxp⟩
    · obtain ⟨px, hpxA, hxpx, hpxj⟩ := mem_pc.mp hp
      obtain ⟨wx, hwx_ne, hpx_eq⟩ := ends (pair2 (hA.1 px hpxA).1) hxpx
      have hwx_nY : wx ∉ Y := fun hY => (mem_sdiff.mp (mem_nb.mp (hY_rem ▸ hY))).2 (mem_image.mpr ⟨px, hpxA, hpx_eq⟩)
      have hwx_nz1 : wx ≠ z1 := fun h => hj1 (mem_union_right _ (mem_pc.mpr ⟨px, hpxA, by rw [hpx_eq, h]; simp, hpxj⟩))
      have hwx_nz2 : wx ≠ z2 := fun h => hj2 (mem_union_right _ (mem_pc.mpr ⟨px, hpxA, by rw [hpx_eq, h]; simp, hpxj⟩))
      have hwxW : wx ∈ W := by
        rw [hW_eq]; refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_union.mp h with h3 | hY
        · simp only [mem_insert, mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl; exact hwx_ne rfl; exact hwx_nz1 rfl; exact hwx_nz2 rfl
        · exact hwx_nY hY
      exact ⟨wx, hwxW,
        fun T hTj _ hwxT => disjoint_left.mp ((hA.1 px hpxA).2 T (hTj.trans hpxj.symm)) hwxT (by rw [hpx_eq]; simp),
        fun p hpA hpj hxp hwxp => disjoint_left.mp ((hA.2 p hpA px hpxA (fun h => hxp (h ▸ hxpx))).2 (hpj.trans hpxj.symm)) hwxp (by rw [hpx_eq]; simp)⟩
  obtain ⟨wx, hwxW, hwx_noT, hwx_noA⟩ := hex_wx
  let Wf := W.erase wx
  have hWf2 : Wf.card = 2 := by dsimp [Wf]; rw [card_erase_of_mem hwxW, hW3]
  have hmatch_bound (U Wsub : B) (hUY : U ⊆ Y)
      (hU_A : ∀ y ∈ U, ∃ p ∈ A, p.2 = j ∧ y ∈ p.1 ∧ ∀ w ∈ p.1, w ≠ y → w ∈ Y ∪ Wsub) :
      U.card ≤ 2 * (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).card + Wsub.card := by
    let U_in := U.filter fun y => ∃ p ∈ A, p.2 = j ∧ y ∈ p.1 ∧ p.1 ⊆ Y
    let U_out := U \ U_in
    have hsp := card_sdiff_add_card_eq_card (filter_subset (fun y => ∃ p ∈ A, p.2 = j ∧ y ∈ p.1 ∧ p.1 ⊆ Y) U)
    change U_out.card + U_in.card = U.card at hsp
    have h1 : U_in.card ≤ 2 * (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).card := by
      have hsub : U_in ⊆ (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).biUnion Prod.fst := fun y hy => by
        obtain ⟨p, hpA, hpj, hyp, hpY⟩ := (mem_filter.mp hy).2
        exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpA, hpj, hpY⟩, hyp⟩
      calc U_in.card ≤ ∑ p ∈ A.filter (fun p => p.2 = j ∧ p.1 ⊆ Y), p.1.card := (card_le_card hsub).trans card_biUnion_le
        _ = ∑ _p ∈ A.filter (fun p => p.2 = j ∧ p.1 ⊆ Y), 2 := sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1
        _ = 2 * (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : U_out.card ≤ Wsub.card := by
      have hex (y : ↑U_out) : ∃ w ∈ Wsub, ∃ p ∈ A, p.2 = j ∧ p.1 = {y.1, w} := by
        obtain ⟨p, hpA, hpj, hyp, hp_end⟩ := hU_A y.1 (mem_sdiff.mp y.2).1
        obtain ⟨w, hwy, hp_eq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
        have hw_nY : w ∉ Y := fun hwY => (mem_sdiff.mp y.2).2 (mem_filter.mpr ⟨(mem_sdiff.mp y.2).1, p, hpA, hpj, hyp,
          by rw [hp_eq]; exact insert_subset_iff.mpr ⟨hUY (mem_sdiff.mp y.2).1, singleton_subset_iff.mpr hwY⟩⟩)
        have hwW : w ∈ Wsub := (mem_union.mp (hp_end w (by rw [hp_eq]; simp) hwy)).resolve_left hw_nY
        exact ⟨w, hwW, p, hpA, hpj, hp_eq⟩
      choose f hfW hfp using hex
      have hinj : Function.Injective f := fun y1 y2 heq => Subtype.ext <| by
        obtain ⟨p1, hp1A, hp1j, hp1_eq⟩ := hfp y1
        obtain ⟨p2, hp2A, hp2j, hp2_eq⟩ := hfp y2
        by_cases hp12 : p1 = p2
        · have hy1_in : y1.1 ∈ ({y2.1, f y2} : B) := by rw [← hp2_eq, ← hp12, hp1_eq]; simp
          exact (mem_insert.mp hy1_in).resolve_right (fun h =>
            mem_pair_ne (hp1_eq ▸ (hA.1 p1 hp1A).1) (by rw [heq, mem_singleton.mp h]))
        · exact (disjoint_left.mp ((hA.2 p1 hp1A p2 hp2A hp12).2 (hp1j.trans hp2j.symm))
            (by rw [hp1_eq]; simp : f y1 ∈ p1.1) (by rw [hp2_eq, heq]; simp : f y1 ∈ p2.1)).elim
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (fun y : ↑U_out => (⟨f y, hfW y⟩ : ↑Wsub))
        (fun a b h => hinj (congrArg Subtype.val h))
    omega
  have hend_YWf (y : V) (hyY : y ∈ Y) (p : Entry) (hpA : p ∈ A) (hpj : p.2 = j) (hyp : y ∈ p.1)
      (w : V) (hwp : w ∈ p.1) (hwy : w ≠ y) : w ∈ Y ∪ Wf := by
    have hpx : x ∉ p.1 := fun hxp => by
      have hp_eq : p.1 = {x, y} := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hxp, singleton_subset_iff.mpr hyp⟩)
        (by rw [card_pair (fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp (hY_rem ▸ hyY))).1 h), pair2 (hA.1 p hpA).1])).symm
      exact (mem_sdiff.mp (mem_nb.mp (hY_rem ▸ hyY))).2 (mem_image.mpr ⟨p, hpA, hp_eq⟩)
    by_cases hwY : w ∈ Y
    · exact mem_union_left _ hwY
    · refine mem_union_right _ (mem_erase.mpr ⟨fun h => hwx_noA p hpA hpj hpx (h ▸ hwp), ?_⟩)
      rw [hW_eq]; refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
      rcases mem_union.mp h with h3 | hY'
      · simp only [mem_insert, mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl
        · exact hpx hwp
        · exact hj1 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwp, hpj⟩))
        · exact hj2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwp, hpj⟩))
      · exact hwY hY'
  have hEj_ge_A : (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).card ≤ Ej.card := by
    have hsub : (A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).image Prod.fst ⊆ Ej := subset_union_left
    have hinj : Set.InjOn Prod.fst ((A.filter fun p => p.2 = j ∧ p.1 ⊆ Y : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
      rcases p1 with ⟨e1, i1⟩; rcases p2 with ⟨e2, i2⟩; dsimp at heq
      have hi1 : i1 = j := (mem_filter.mp h1).2.1; have hi2 : i2 = j := (mem_filter.mp h2).2.1
      rw [heq, hi1, hi2]
    exact (card_image_of_injOn hinj).symm ▸ card_le_card hsub
  by_cases hex_T : ∃ T : ↑(Triples M), c T = j ∧ (T.1 ∩ P_union).Nonempty
  · obtain ⟨T, hTj, ⟨yt, hyt⟩⟩ := hex_T
    have hyt_T := (mem_inter.mp hyt).1; have hyt_Y : yt ∈ Y := hPu_sub (mem_inter.mp hyt).2
    have hx_nT : x ∉ T.1 := fun hxT => by
      have hp := (mem_sdiff.mp (mem_nb.mp (hY_rem ▸ hyt_Y))).1
      have hne : ({x, yt} : B) ≠ T.1 := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC T.1 T.2; rw [h] at c1; omega
      have hsub : ({x, yt} : B) ⊆ ({x, yt} : B) ∩ T.1 := by simp [hxT, hyt_T]
      have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hp).1) T.1 (Core.subset hC (mem_filter.mp T.2).1) hne)
      rw [card_pair (mem_pair_ne hp)] at hc'; omega
    have hT_sub : T.1 ⊆ Y ∪ Wf := fun w hw => by
      by_cases hwY : w ∈ Y
      · exact mem_union_left _ hwY
      · refine mem_union_right _ (mem_erase.mpr ⟨fun h => hwx_noT T hTj hx_nT (h ▸ hw), ?_⟩)
        rw [hW_eq]; refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_union.mp h with h3 | hY'
        · simp only [mem_insert, mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl
          · exact hx_nT hw
          · exact hj1 (mem_union_left _ (mem_tc.mpr ⟨T, hw, hTj⟩))
          · exact hj2 (mem_union_left _ (mem_tc.mpr ⟨T, hw, hTj⟩))
        · exact hwY hY'
    have hS4_A (y : V) (hy : y ∈ S4) : ∃ p ∈ A, p.2 = j ∧ y ∈ p.1 ∧ ∀ w ∈ p.1, w ≠ y → w ∈ Y ∪ (Wf \ T.1) := by
      rcases mem_union.mp (hPu_j y (hS4_sub hy)) with ht | hp
      · obtain ⟨T', hyT', hT'j⟩ := mem_tc.mp ht; exact ((hS4_no_tr y hy T' hyT') hT'j).elim
      · obtain ⟨p, hpA, hyp, hpj⟩ := mem_pc.mp hp
        refine ⟨p, hpA, hpj, hyp, fun w hwp hwy => ?_⟩
        rcases mem_union.mp (hend_YWf y (hPu_sub (hS4_sub hy)) p hpA hpj hyp w hwp hwy) with hwY | hwWf
        · exact mem_union_left _ hwY
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hwWf, fun hwT => disjoint_left.mp ((hA.1 p hpA).2 T (hTj.trans hpj.symm)) hwT hwp⟩)
    have hbd_S4 := hmatch_bound S4 (Wf \ T.1) (hS4_sub.trans hPu_sub) hS4_A
    have hdj_YWf : Disjoint Y Wf := disjoint_left.mpr fun w hwY hwWf => by
      have hwW := (mem_erase.mp hwWf).2; rw [hW_eq] at hwW; exact (mem_sdiff.mp hwW).2 (mem_union_right _ hwY)
    have hT_sp : (T.1 ∩ Y).card + (T.1 ∩ Wf).card = 3 := by
      have hu : (T.1 ∩ Y) ∪ (T.1 ∩ Wf) = T.1 := by
        ext w; simp only [mem_union, mem_inter]
        exact ⟨fun h => h.elim And.left And.left, fun h => (mem_union.mp (hT_sub h)).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
      rw [← card_union_of_disjoint (hdj_YWf.mono inter_subset_right inter_subset_right), hu, h3_triples hC T.1 T.2]
    have hWf_sp := card_sdiff_add_card_inter Wf T.1; rw [inter_comm Wf T.1] at hWf_sp
    by_cases hTY3 : (T.1 ∩ Y).card = 3
    · have hsub : (T.1 ∩ Y).powersetCard 2 ⊆ Ej := fun e he => mem_union_right _ (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTj⟩, he⟩)
      have hc' := card_le_card hsub; rw [card_powersetCard, hTY3] at hc'
      have : (3 : ℕ).choose 2 = 3 := by decide
      omega
    · omega
  · push Not at hex_T
    have hPu_A (y : V) (hy : y ∈ P_union) : ∃ p ∈ A, p.2 = j ∧ y ∈ p.1 ∧ ∀ w ∈ p.1, w ≠ y → w ∈ Y ∪ Wf := by
      rcases mem_union.mp (hPu_j y hy) with ht | hp
      · obtain ⟨T, hyT, hTj⟩ := mem_tc.mp ht
        exact (notMem_empty y (hex_T T hTj ▸ mem_inter.mpr ⟨hyT, hy⟩)).elim
      · obtain ⟨p, hpA, hyp, hpj⟩ := mem_pc.mp hp
        exact ⟨p, hpA, hpj, hyp, hend_YWf y (hPu_sub hy) p hpA hpj hyp⟩
    have hbd := hmatch_bound P_union Wf hPu_sub hPu_A
    omega

set_option maxHeartbeats 2400000 in
/-- Under any paired 7-coloring, `pd ≤ 8`, and `|high M| ≤ 3`, optimal absorption leaves `rd ≤ 5` everywhere! -/
private lemma degree_five_of_three_high {L M : S} (hC : Core L M) (h8 : ∀ x, pd M x ≤ 8)
    (hthree : (high M).card ≤ 3) {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) : rd M A x ≤ 5 := by
  by_contra! hbad
  have hx6_le := degree_six_bound hC h8 hc hpaired hA hm hcard x
  have hx6 : rd M A x = 6 := by omega
  have high_of_six {D : Assign} (hD : Valid c D)
      (hm' : ∀ E, Valid c E → score M E ≤ score M D)
      (hc' : ∀ E, Valid c E → score M E = score M D → E.card ≤ D.card)
      {z : V} (hz : 6 ≤ rd M D z) : z ∈ high M := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! h
    have := degree_five_at_low_load hC h8 hc hpaired hD hm' hc' z (by omega)
    omega
  have hx := high_of_six hA hm hcard hbad
  let Y := nb (remaining M A) x
  let F := (univ : Finset I) \ used c A x
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let TF := (Triples M).attach.filter fun T => c T ∈ F
  have hY6 : Y.card = 6 := by
    have he : Y.card = rd M A x := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) x; omega
  have hxY : x ∉ Y := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
  have hF_ge4 : 4 ≤ F.card := by
    have ha := load_bound_nine hC h8 hc hA x
    rw [show F.card = 7 - (used c A x).card by simp [F, card_sdiff_of_subset (subset_univ _)]]; omega
  have hF_card : F.card + (used c A x).card = 7 := by
    dsimp [F]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_le_univ (used c A x); rw [Fintype.card_fin] at this; omega
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    obtain ⟨he, hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    exact (mem_union.mp ((no_add hA hm hcard he hf).symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
  have hinc_pt (y : V) (hy : y ∈ Y) :
      F.card ≤ (TF.filter fun T => y ∈ T.1).card + (P.filter fun p => y ∈ p.1).card := by
    have hcov : F ⊆ ((TF.filter fun T => y ∈ T.1).image c) ∪ ((P.filter fun p => y ∈ p.1).image Prod.snd) := fun i hi => by
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · obtain ⟨T, hyT, hTi⟩ := mem_tc.mp ht
        exact mem_union_left _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTi.symm ▸ hi⟩, hyT⟩, hTi⟩)
      · obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpi.symm ▸ hi, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, hpi⟩)
    exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hinc : 6 * F.card ≤ (∑ T ∈ TF, (T.1 ∩ Y).card) + ∑ p ∈ P, (p.1 ∩ Y).card := by
    have hsum := sum_le_sum hinc_pt
    rw [sum_const, smul_eq_mul, hY6, sum_add_distrib] at hsum
    have hsw1 : ∑ y ∈ Y, (TF.filter fun T => y ∈ T.1).card = ∑ T ∈ TF, (T.1 ∩ Y).card := by
      simp only [card_filter]; rw [Finset.sum_comm]
      refine sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
    have hsw2 : ∑ y ∈ Y, (P.filter fun p => y ∈ p.1).card = ∑ p ∈ P, (p.1 ∩ Y).card := by
      simp only [card_filter]; rw [Finset.sum_comm]
      refine sum_congr rfl fun p _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
    rw [hsw1, hsw2] at hsum; exact hsum
  have hTF_le : TF.card ≤ 2 * F.card := by
    have hu : TF = F.biUnion fun i => (Triples M).attach.filter fun T => c T = i := by
      ext T; simp only [TF, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
    rw [hu, card_biUnion]
    · calc _ ≤ ∑ _i ∈ F, 2 := sum_le_sum fun i _ => hpaired i
        _ = 2 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]
    · intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro T h1 h2
      exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hP_no_inY (p : Entry) (hp : p ∈ P) (y1 y2 : V) (hp1 : p.1 = {y1, y2})
      (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) : False := by
    obtain ⟨hpA, hiF, _⟩ := mem_filter.mp hp
    have hp_pair : (({y1, y2} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
    have hp_pair' : (({y2, y1} : B), p.2) ∈ A := by rwa [pair_comm]
    have hry1 : 5 ≤ rd M A y1 := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hy2) hp_pair' (mem_sdiff.mp hiF).2; omega
    have hry2 : 5 ≤ rd M A y2 := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hy1) hp_pair (mem_sdiff.mp hiF).2; omega
    have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hy1) hp_pair (mem_sdiff.mp hiF).2
    have hint4 : 4 ≤ (used c A y1 ∩ used c A y2).card :=
      hF_ge4.trans (card_le_card (subset_inter (fun j hj => hcover y1 hy1 j hj) (fun j hj => hcover y2 hy2 j hj)))
    have hun := card_union_add_card_inter (used c A y1) (used c A y2)
    rw [hrec, card_univ, Fintype.card_fin] at hun
    have hly1 := load_bound_nine hC h8 hc hA y1; have hly2 := load_bound_nine hC h8 hc hA y2; omega
  let Z := (((high M).erase x) \ Y).filter fun z => 5 ≤ rd M A z ∧ ∃ p ∈ P, z ∈ p.1
  have hmove (y z : V) (hy : y ∈ Y) (i : I) (hp : (({y, z} : B), i) ∈ P) : z ∈ Z := by
    obtain ⟨hpA, hiF, _⟩ := mem_filter.mp hp
    have hi := (mem_sdiff.mp hiF).2
    have hxz : x ≠ z := fun hh => hi (mem_union_right _ (mem_pc.mpr ⟨_, hpA, by simp [hh], rfl⟩))
    obtain ⟨he, hf⟩ := mem_sdiff.mp (mem_nb.mp hy)
    let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
    have hD : Valid c D := swap_valid hA hpA hi he hf
    obtain ⟨hDc, hDx, hDz, hrest⟩ := swap_counts (mem_pair_ne he) hxz (mem_pair_ne (hA.1 _ hpA).1) hpA hf
    obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
    have ht := score_transfer h8 hA hD hxz hxD hzD hrD
    have hdeg := ht.1 (hm _ hD)
    have hzh : z ∈ high M := by
      by_cases hab : 6 ≤ rd M A z
      · exact high_of_six hA hm hcard hab
      · have heq : score M D = score M A := ht.2 (by omega)
        exact high_of_six hD (fun E hE => heq.symm ▸ hm E hE)
          (fun E hE h => hDc.symm ▸ hcard E hE (h.trans heq)) (by omega)
    have hz_nY : z ∉ Y := fun hzY => hP_no_inY (({y, z} : B), i) hp y z rfl hy hzY
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxz.symm, hzh⟩, hz_nY⟩, by omega, _, hp, by simp⟩
  have hP_struct (p : Entry) (hp : p ∈ P) : (p.1 ∩ Y).card = 1 ∧ ∃ y ∈ Y, ∃ z ∈ Z, p.1 = {y, z} := by
    obtain ⟨hpA, hiF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, _, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp_eq : (({y, z} : B), p.2) ∈ P := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
    have hzZ := hmove y z hyY p.2 hp_eq
    have hz_nY : z ∉ Y := (mem_sdiff.mp (mem_filter.mp hzZ).1).2
    have h1 : (p.1 ∩ Y).card = 1 := by
      have heq : p.1 ∩ Y = {y} := by
        ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hz_nY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
      rw [heq, card_singleton]
    exact ⟨h1, y, hyY, z, hzZ, hp1⟩
  have hP_sum_eq : ∑ p ∈ P, (p.1 ∩ Y).card = P.card := by
    calc _ = ∑ _p ∈ P, 1 := sum_congr rfl fun p hp => (hP_struct p hp).1
      _ = P.card := by simp
  have hP_le_Z : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
    have h1 : P.card = ∑ p ∈ P, (p.1 ∩ Z).card := by
      calc P.card = ∑ _p ∈ P, 1 := by simp
        _ = ∑ p ∈ P, (p.1 ∩ Z).card := sum_congr rfl fun p hp => by
              obtain ⟨_, y, hyY, z, hzZ, hp1⟩ := hP_struct p hp
              have heq : p.1 ∩ Z = {z} := by
                ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h, hwZ⟩ => h.resolve_left (fun h' => (mem_sdiff.mp (mem_filter.mp hwZ).1).2 (h' ▸ hyY)), fun h => ⟨Or.inr h, h ▸ hzZ⟩⟩
              rw [heq, card_singleton]
    rw [h1]
    have h2 (p : Entry) : (p.1 ∩ Z).card = (Z.filter (· ∈ p.1)).card := by congr 1; ext z; simp [and_comm]
    simp only [h2, card_filter]; rw [Finset.sum_comm]
  have hZ_le2 : Z.card ≤ 2 := by
    have hsub : Z ⊆ (high M).erase x := fun z hz => (mem_sdiff.mp (mem_filter.mp hz).1).1
    have h := card_le_card hsub; rw [card_erase_of_mem hx] at h; omega
  have hPz_le3 (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ 3 := by
    have hle_ac : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
    have hrz := (mem_filter.mp hz).2.1; have := rd_add_ac hA z; have := h8 z; omega
  have hP_le_3Z : P.card ≤ 3 * Z.card := by
    rw [hP_le_Z]; calc _ ≤ ∑ _z ∈ Z, 3 := sum_le_sum hPz_le3
      _ = 3 * Z.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hTF_p := (pair_inc_bound hC TF Y).1
  have h62 : (6 : ℕ).choose 2 = 15 := by decide
  rw [hY6, h62] at hTF_p; rw [hP_sum_eq] at hinc
  have hF4 : F.card = 4 := by omega
  have hux3 : (used c A x).card = 3 := by omega
  have hZ2 : Z.card = 2 := by omega
  obtain ⟨za, zb, hzab, hZ_ab⟩ := card_eq_two.mp hZ2
  have hzaZ : za ∈ Z := hZ_ab.symm ▸ by simp
  have hzbZ : zb ∈ Z := hZ_ab.symm ▸ by simp
  have hP_ab : P.card = (P.filter fun p => za ∈ p.1).card + (P.filter fun p => zb ∈ p.1).card := by
    rw [hP_le_Z, hZ_ab, sum_pair hzab]
  have hex_ord : ∃ z1 z2 : V, z1 ≠ z2 ∧ Z = {z1, z2} ∧ (P.filter fun p => z1 ∈ p.1).card = 3 ∧
      2 ≤ (P.filter fun p => z2 ∈ p.1).card := by
    have ha3 := hPz_le3 za hzaZ; have hb3 := hPz_le3 zb hzbZ
    by_cases ha : (P.filter fun p => za ∈ p.1).card = 3
    · exact ⟨za, zb, hzab, hZ_ab, ha, by omega⟩
    · exact ⟨zb, za, hzab.symm, by rw [hZ_ab, pair_comm], by omega, by omega⟩
  obtain ⟨z1, z2, hz12, hZ_eq, hPz1_3, hPz2_ge2⟩ := hex_ord
  have hz1Z : z1 ∈ Z := hZ_eq.symm ▸ by simp
  have hz2Z : z2 ∈ Z := hZ_eq.symm ▸ by simp
  have hz1_nx : z1 ≠ x := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hz1Z).1).1).1
  have hz2_nx : z2 ≠ x := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hz2Z).1).1).1
  have hz1_h : z1 ∈ high M := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hz1Z).1).1).2
  have hz2_h : z2 ∈ high M := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hz2Z).1).1).2
  have hz1_nY : z1 ∉ Y := (mem_sdiff.mp (mem_filter.mp hz1Z).1).2
  have hz2_nY : z2 ∉ Y := (mem_sdiff.mp (mem_filter.mp hz2Z).1).2
  have hhi_eq : high M = {x, z1, z2} := (eq_of_subset_of_card_le
    (by simp [insert_subset_iff, hx, hz1_h, hz2_h])
    (by rw [card_insert_of_notMem (by simp [hz1_nx.symm, hz2_nx.symm]), card_pair hz12]; exact hthree)).symm
  -- Exact stats for any z ∈ Z with |P_z| = 3:
  have hfull3 (z : V) (hzZ : z ∈ Z) (hPz3 : (P.filter fun p => z ∈ p.1).card = 3) :
      rd M A z = 5 ∧ ac A z = 3 ∧ td M z = 1 ∧ (used c A z).card = 4 ∧ ((used c A z) \ F).card ≤ 1 := by
    have hrz := (mem_filter.mp hzZ).2.1
    have hzh : z ∈ high M := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hzZ).1).1).2
    have hle_ac : (P.filter fun p => z ∈ p.1).card ≤ ac A z :=
      card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
    have := rd_add_ac hA z; have := h8 z; have := d_bound hC z; have := td_pos_of_full hC z
    have := (mem_filter.mp hzh).2; have huc := used_card hc hA z
    have hsub : (P.filter fun p => z ∈ p.1).image Prod.snd ⊆ used c A z ∩ F := fun i hi => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2, rfl⟩),
        (mem_filter.mp (mem_filter.mp hp).1).2.1⟩
    have hinj : Set.InjOn Prod.snd ((P.filter fun p => z ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
      by_contra hne
      exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).2 heq)
        (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hge3 : 3 ≤ (used c A z ∩ F).card := by have := card_le_card hsub; rwa [card_image_of_injOn hinj, hPz3] at this
    have hsd := card_sdiff_add_card_inter (used c A z) F
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨hrz1_5, hacz1_3, htdz1_1, huz1_4, hz1_out_le1⟩ := hfull3 z1 hz1Z hPz1_3
  -- Prove {z1, z2} ∉ remaining M A (edge_color7 if rd z2 = 5; pigeonhole on F if rd z2 = 6)!
  have hnot_z1z2 : ({z1, z2} : B) ∉ remaining M A := fun hrem => by
    have hrz2_le6 : rd M A z2 ≤ 6 := degree_six_bound hC h8 hc hpaired hA hm hcard z2
    have hrz2_ge5 : 5 ≤ rd M A z2 := (mem_filter.mp hz2Z).2.1
    by_cases hrz2_5 : rd M A z2 = 5
    · have hle1 := edge_color7 hC h8 hc hA hm hcard hx6 hrz1_5 hrz2_5 hz1_nx hz2_nx hrem P
        (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_sdiff.mp (mem_filter.mp hp).2.1).2)
        (fun p hp hz1p => by
          obtain ⟨_, y, hyY, z', hz'Z, hp1⟩ := hP_struct p hp
          have hz'eq : z' = z1 := by
            rw [hp1] at hz1p; exact (mem_singleton.mp ((mem_insert.mp hz1p).resolve_left (fun h => hz1_nY (h ▸ hyY)))).symm
          exact ⟨y, hyY, hz'eq ▸ hp1⟩)
        hz1_nY hz2_nY
      omega
    · have hrz2_6 : rd M A z2 = 6 := by omega
      have huz2_le3 : (used c A z2).card ≤ 3 := by have := load_bound_nine hC h8 hc hA z2; omega
      have hcap (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ (used c A z ∩ F).card := by
        have hsub : (P.filter fun p => z ∈ p.1).image Prod.snd ⊆ used c A z ∩ F := fun i hi => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
          exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2, rfl⟩),
            (mem_filter.mp (mem_filter.mp hp).1).2.1⟩
        have hinj : Set.InjOn Prod.snd ((P.filter fun p => z ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
          by_contra hne
          exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).2 heq)
            (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have := card_le_card hsub; rwa [card_image_of_injOn hinj] at this
      have h1 := hcap z1 hz1Z; have h2 := hcap z2 hz2Z
      have hintF : 1 ≤ ((used c A z1 ∩ F) ∩ (used c A z2 ∩ F)).card := by
        have hcu := card_union_add_card_inter (used c A z1 ∩ F) (used c A z2 ∩ F)
        have hle4 : ((used c A z1 ∩ F) ∪ (used c A z2 ∩ F)).card ≤ 4 :=
          (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (le_of_eq hF4)
        omega
      have hint_ge1 : 1 ≤ (used c A z1 ∩ used c A z2).card :=
        hintF.trans (card_le_card fun i hi => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).1, (mem_inter.mp (mem_inter.mp hi).2).1⟩)
      have hcov := no_add hA hm hcard (mem_sdiff.mp hrem).1 (mem_sdiff.mp hrem).2
      have hcu := card_union_add_card_inter (used c A z1) (used c A z2)
      rw [hcov, card_univ, Fintype.card_fin] at hcu; omega
  let W := (univ : B) \ (({x, z1, z2} : B) ∪ Y)
  have hW3 : W.card = 3 := by
    have hdj : Disjoint ({x, z1, z2} : B) Y := disjoint_left.mpr fun w hw1 hw2 => by
      simp only [mem_insert, mem_singleton] at hw1
      rcases hw1 with rfl | rfl | rfl; exact hxY hw2; exact hz1_nY hw2; exact hz2_nY hw2
    have h3c : ({x, z1, z2} : B).card = 3 := by rw [card_insert_of_notMem (by simp [hz1_nx.symm, hz2_nx.symm]), card_pair hz12]
    dsimp [W]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdj, h3c, hY6]
  let P1Y := Y.filter fun y => ∃ p ∈ P, p.1 = {y, z1}
  let P2Y := Y.filter fun y => ∃ p ∈ P, p.1 = {y, z2}
  have hPY_card (z : V) (hzZ : z ∈ Z) : (Y.filter fun y => ∃ p ∈ P, p.1 = {y, z}).card = (P.filter fun p => z ∈ p.1).card := by
    have hz_nY : z ∉ Y := (mem_sdiff.mp (mem_filter.mp hzZ).1).2
    have hsub1 : (P.filter fun p => z ∈ p.1).image (fun p => p.1.erase z) ⊆ (Y.filter fun y => ∃ p ∈ P, p.1 = {y, z}).image singleton := fun s hs => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
      obtain ⟨_, y, hyY, z', _, hp1⟩ := hP_struct p (mem_filter.mp hp).1
      have hzz' : z' = z := by have hzp := (mem_filter.mp hp).2; rw [hp1] at hzp; exact (mem_singleton.mp ((mem_insert.mp hzp).resolve_left (fun h => hz_nY (h ▸ hyY)))).symm
      rw [hzz'] at hp1
      have hzy : z ≠ y := fun h => hz_nY (h ▸ hyY)
      have her : p.1.erase z = {y} := by rw [hp1, pair_comm, erase_insert (by simp [hzy])]
      rw [her]; exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hyY, p, (mem_filter.mp hp).1, hp1⟩, rfl⟩
    have hinj1 : Set.InjOn (fun p : Entry => p.1.erase z) ((P.filter fun p => z ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
      by_contra hne
      have hp1_eq : p1.1 = insert z (p1.1.erase z) := (insert_erase (mem_filter.mp h1).2).symm
      have hp2_eq : p2.1 = insert z (p2.1.erase z) := (insert_erase (mem_filter.mp h2).2).symm
      dsimp only at heq
      exact (hA.2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).1 (hp1_eq.trans (by rw [heq]; exact hp2_eq.symm))
    have hge := (card_image_of_injOn hinj1) ▸ (card_le_card hsub1).trans card_image_le
    have hsub2 : (Y.filter fun y => ∃ p ∈ P, p.1 = {y, z}).image (fun y => ({y, z} : B)) ⊆ (P.filter fun p => z ∈ p.1).image Prod.fst := fun e he => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he; obtain ⟨p, hpP, hp1⟩ := (mem_filter.mp hy).2
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hpP, by rw [hp1]; simp⟩, hp1⟩
    have hinj2 : Set.InjOn (fun y => ({y, z} : B)) ((Y.filter fun y => ∃ p ∈ P, p.1 = {y, z} : B) : Set V) := fun y1 hy1 y2 hy2 heq => by
      dsimp only at heq
      exact (mem_insert.mp (show y1 ∈ ({y2, z} : B) by rw [← heq]; simp)).resolve_right (fun h => hz_nY ((mem_singleton.mp h) ▸ (mem_filter.mp hy1).1))
    have hle := (card_image_of_injOn hinj2) ▸ (card_le_card hsub2).trans card_image_le
    omega
  have hP1Y_3 : P1Y.card = 3 := (hPY_card z1 hz1Z).trans hPz1_3
  have hP2Y_eq : P2Y.card = (P.filter fun p => z2 ∈ p.1).card := hPY_card z2 hz2Z
  -- Helper: count P-edges at y ∈ Y equals (if y ∈ P1Y then 1 else 0) + (if y ∈ P2Y then 1 else 0)!
  have hPy_count (y : V) (hyY : y ∈ Y) :
      (P.filter fun p => y ∈ p.1).card = (if y ∈ P1Y then 1 else 0) + (if y ∈ P2Y then 1 else 0) := by
    have h1 (z : V) (hzZ : z ∈ Z) :
        ((P.filter fun p => y ∈ p.1).filter fun p => z ∈ p.1).card = if ∃ p ∈ P, p.1 = {y, z} then 1 else 0 := by
      have hz_nY : z ∉ Y := (mem_sdiff.mp (mem_filter.mp hzZ).1).2
      have hyz : y ≠ z := fun h => hz_nY (h ▸ hyY)
      by_cases hex : ∃ p ∈ P, p.1 = {y, z}
      · rw [if_pos hex]; obtain ⟨p0, hp0P, hp0_eq⟩ := hex
        have hmem : p0 ∈ (P.filter fun p => y ∈ p.1).filter fun p => z ∈ p.1 :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hp0P, by rw [hp0_eq]; simp⟩, by rw [hp0_eq]; simp⟩
        have hle1 : ((P.filter fun p => y ∈ p.1).filter fun p => z ∈ p.1).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
          by_contra hne
          have ha_eq : a.1 = {y, z} := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).2, singleton_subset_iff.mpr (mem_filter.mp ha).2⟩)
            (by rw [card_pair hyz, pair2 (hA.1 a (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).1])).symm
          have hb_eq : b.1 = {y, z} := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).2, singleton_subset_iff.mpr (mem_filter.mp hb).2⟩)
            (by rw [card_pair hyz, pair2 (hA.1 b (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1).1])).symm
          exact (hA.2 a (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1 b (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1 hne).1 (ha_eq.trans hb_eq.symm)
        have hpos : 1 ≤ _ := card_pos.mpr ⟨p0, hmem⟩; omega
      · rw [if_neg hex]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro p hp
        have hp_eq : p.1 = {y, z} := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2, singleton_subset_iff.mpr (mem_filter.mp hp).2⟩)
          (by rw [card_pair hyz, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1])).symm
        exact hex ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, hp_eq⟩
    have hsp : P.filter (fun p => y ∈ p.1) = ((P.filter fun p => y ∈ p.1).filter fun p => z1 ∈ p.1) ∪
        ((P.filter fun p => y ∈ p.1).filter fun p => z2 ∈ p.1) := by
      ext p; simp only [mem_union, mem_filter]
      refine ⟨fun ⟨hpP, hyp⟩ => ?_, fun h => h.elim And.left And.left⟩
      obtain ⟨_, y', hy'Y, z', hz'Z, hp1⟩ := hP_struct p hpP
      rw [hZ_eq] at hz'Z; rcases mem_insert.mp hz'Z with rfl | h'
      · exact Or.inl ⟨⟨hpP, hyp⟩, by rw [hp1]; simp⟩
      · rw [mem_singleton.mp h'] at hp1; exact Or.inr ⟨⟨hpP, hyp⟩, by rw [hp1]; simp⟩
    have hdj : Disjoint ((P.filter fun p => y ∈ p.1).filter fun p => z1 ∈ p.1)
        ((P.filter fun p => y ∈ p.1).filter fun p => z2 ∈ p.1) := disjoint_left.mpr fun p h1' h2' => by
      obtain ⟨_, y', hy'Y, z', hz'Z, hp1⟩ := hP_struct p (mem_filter.mp (mem_filter.mp h1').1).1
      have hsub3 : ({y, z1, z2} : B) ⊆ p.1 := by simp [insert_subset_iff, (mem_filter.mp (mem_filter.mp h1').1).2, (mem_filter.mp h1').2, (mem_filter.mp h2').2]
      have h3 := card_le_card hsub3
      have hyz1 : y ≠ z1 := fun h => hz1_nY (h ▸ hyY)
      have hyz2 : y ≠ z2 := fun h => hz2_nY (h ▸ hyY)
      rw [card_insert_of_notMem (by simp [hyz1, hyz2]), card_pair hz12,
          pair2 (hA.1 p (mem_filter.mp (mem_filter.mp (mem_filter.mp h1').1).1).1).1] at h3; omega
    rw [hsp, card_union_of_disjoint hdj, h1 z1 hz1Z, h1 z2 hz2Z]
    have hm1 : y ∈ P1Y ↔ ∃ p ∈ P, p.1 = {y, z1} := by simp [P1Y, hyY]
    have hm2 : y ∈ P2Y ↔ ∃ p ∈ P, p.1 = {y, z2} := by simp [P2Y, hyY]
    simp only [hm1, hm2]
  -- Analyze `R_z := nb (remaining M A) z ∩ Y` for any `z ∈ {z1, z2}` with `|P_z| = 3`:
  have analyze_R (z zo : V) (hzo_ne : z ≠ zo) (hpair : ({z, zo} : B) = {z1, z2})
      (hzZ : z ∈ Z) (hPz3 : (P.filter fun p => z ∈ p.1).card = 3) :
      let Rz := nb (remaining M A) z ∩ Y
      let PzY := Y.filter fun y => ∃ p ∈ P, p.1 = {y, z}
      let PoY := Y.filter fun y => ∃ p ∈ P, p.1 = {y, zo}
      2 ≤ Rz.card ∧ Disjoint Rz PzY ∧ Rz ⊆ PoY ∧ ((used c A z) \ F).card = 1 ∧
      ∀ y ∈ Rz, td M y = 3 ∧ (TF.filter fun T => y ∈ T.1).card = 3 ∧ (used c A y).card = 6 := by
    intro Rz PzY PoY
    obtain ⟨hrz5, _, _, _, hz_out_le1⟩ := hfull3 z hzZ hPz3
    have hz_nx : z ≠ x := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hzZ).1).1).1
    have hz_nY : z ∉ Y := (mem_sdiff.mp (mem_filter.mp hzZ).1).2
    have hnot_zzo : ({z, zo} : B) ∉ remaining M A := by rw [hpair]; exact hnot_z1z2
    have hsub_WY : nb (remaining M A) z ⊆ W ∪ Y := fun w hw => by
      have hrem := mem_nb.mp hw
      by_cases hwY : w ∈ Y
      · exact mem_union_right _ hwY
      · refine mem_union_left _ ?_; dsimp [W]; refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_union.mp h with h3 | hY'
        · have hw_in : w ∈ ({x, z, zo} : B) := by
            have heq : ({x, z, zo} : B) = {x, z1, z2} := by ext a; simp only [mem_insert, mem_singleton]; have := congrArg (a ∈ ·) hpair; simp only [mem_insert, mem_singleton] at this; tauto
            rwa [heq]
          simp only [mem_insert, mem_singleton] at hw_in
          rcases hw_in with rfl | rfl | rfl
          · exact hz_nY (mem_nb.mpr (by rw [pair_comm]; exact hrem))
          · exact mem_pair_ne (mem_sdiff.mp hrem).1 rfl
          · exact hnot_zzo hrem
        · exact hwY hY'
    have hRz_ge2 : 2 ≤ Rz.card := by
      have hsp := card_sdiff_add_card_inter (nb (remaining M A) z) Y
      have hs : nb (remaining M A) z \ Y ⊆ W := fun w hw => (mem_union.mp (hsub_WY (mem_sdiff.mp hw).1)).resolve_right (mem_sdiff.mp hw).2
      have hle3 : (nb (remaining M A) z \ Y).card ≤ 3 := (card_le_card hs).trans (le_of_eq hW3)
      have hnb : (nb (remaining M A) z).card = rd M A z := nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) z
      change (nb (remaining M A) z \ Y).card + Rz.card = _ at hsp; omega
    have hdj : Disjoint Rz PzY := disjoint_left.mpr fun y hy1 hy2 => by
      obtain ⟨_, p, hpP, hp1⟩ := mem_filter.mp hy2
      exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy1).1)).2 (mem_image.mpr ⟨p, (mem_filter.mp hpP).1, by rw [hp1, pair_comm]⟩)
    have hprop (y : V) (hy : y ∈ Rz) :
        y ∈ PoY ∧ ((used c A z) \ F).card = 1 ∧ td M y = 3 ∧ (TF.filter fun T => y ∈ T.1).card = 3 ∧ (used c A y).card = 6 := by
      have hyY := (mem_inter.mp hy).2; have hzy_rem := mem_nb.mp (mem_inter.mp hy).1
      have hy_nh : y ∉ high M := fun hh => by
        rw [hhi_eq] at hh; simp only [mem_insert, mem_singleton] at hh
        rcases hh with rfl | rfl | rfl; exact hxY hyY; exact hz1_nY hyY; exact hz2_nY hyY
      have hy_le8 : pd M y + td M y ≤ 8 := by by_contra! h9; exact hy_nh (mem_filter.mpr ⟨mem_univ _, h9⟩)
      have hy_rd2 : 2 ≤ rd M A y := by
        have hsub : ({x, z} : B) ⊆ nb (remaining M A) y :=
          insert_subset_iff.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hyY),
            singleton_subset_iff.mpr (mem_nb.mpr (by rw [pair_comm]; exact hzy_rem))⟩
        have h := card_le_card hsub
        rwa [card_pair hz_nx.symm, nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) y] at h
      have hcov_zy := no_add hA hm hcard (mem_sdiff.mp hzy_rem).1 (mem_sdiff.mp hzy_rem).2
      have hsub_u : (univ : Finset I) \ ((used c A z) \ F) ⊆ used c A y := fun j hj => by
        have hnot : ¬ (j ∈ used c A z ∧ j ∉ F) := by simpa [mem_sdiff] using (mem_sdiff.mp hj).2
        by_cases hjF : j ∈ F
        · exact hcover y hyY j hjF
        · exact (mem_union.mp (hcov_zy.symm ▸ mem_univ j)).resolve_left (fun h => hnot ⟨h, hjF⟩)
      have hy_u6 : 6 ≤ (used c A y).card := by
        have h := card_le_card hsub_u; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h; omega
      have hy_uc := used_card hc hA y; have hy_rac := rd_add_ac hA y; have hy_db := d_bound hC y
      have hy_u_eq6 : (used c A y).card = 6 := by omega
      have hz_out1 : ((used c A z) \ F).card = 1 := by
        have h := card_le_card hsub_u; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h; omega
      have hy_td_le3 : td M y ≤ 3 := by omega
      have hTF_le_td : (TF.filter fun T => y ∈ T.1).card ≤ td M y := by
        have hsub : (TF.filter fun T => y ∈ T.1).image Subtype.val ⊆ (Triples M).filter (y ∈ ·) := fun t ht => by
          obtain ⟨T, hT, rfl⟩ := mem_image.mp ht; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
        have h := card_le_card hsub
        rwa [card_image_of_injective _ Subtype.val_injective] at h
      have hpt := hinc_pt y hyY; rw [hF4, hPy_count y hyY] at hpt
      have hy_nPz : y ∉ PzY := fun h => disjoint_left.mp hdj hy h
      have hzz_cases : (z = z1 ∧ zo = z2) ∨ (z = z2 ∧ zo = z1) := by
        have hz_mem : z ∈ ({z1, z2} : B) := hpair ▸ mem_insert_self z {zo}
        have hzo_mem : zo ∈ ({z1, z2} : B) := hpair ▸ mem_insert_of_mem (mem_singleton_self zo)
        rcases mem_insert.mp hz_mem with rfl | h1'
        · exact Or.inl ⟨rfl, mem_singleton.mp ((mem_insert.mp hzo_mem).resolve_left hzo_ne.symm)⟩
        · have hz_eq : z = z2 := mem_singleton.mp h1'
          exact Or.inr ⟨hz_eq, (mem_insert.mp hzo_mem).resolve_right (fun h => hzo_ne (hz_eq.trans (mem_singleton.mp h).symm))⟩
      have hy_inPo_and_Py1 : y ∈ PoY ∧ (P.filter fun p => y ∈ p.1).card = 1 := by
        rcases hzz_cases with ⟨hz_eq, hzo_eq⟩ | ⟨hz_eq, hzo_eq⟩
        · have hn1 : y ∉ P1Y := by intro h; exact hy_nPz (by dsimp only [PzY]; rwa [hz_eq])
          rw [if_neg hn1] at hpt
          have hp2 : y ∈ P2Y := by by_contra h; rw [if_neg h] at hpt; omega
          refine ⟨by dsimp only [PoY]; rwa [hzo_eq], ?_⟩
          rw [hPy_count y hyY, if_neg hn1, if_pos hp2]
        · have hn2 : y ∉ P2Y := by intro h; exact hy_nPz (by dsimp only [PzY]; rwa [hz_eq])
          rw [if_neg hn2] at hpt
          have hp1 : y ∈ P1Y := by by_contra h; rw [if_neg h] at hpt; omega
          refine ⟨by dsimp only [PoY]; rwa [hzo_eq], ?_⟩
          rw [hPy_count y hyY, if_pos hp1, if_neg hn2]
      obtain ⟨hy_inPo, hPy1⟩ := hy_inPo_and_Py1
      have hpt' := hinc_pt y hyY; rw [hF4, hPy1] at hpt'
      exact ⟨hy_inPo, hz_out1, by omega, by omega, hy_u_eq6⟩
    obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < Rz.card)
    exact ⟨hRz_ge2, hdj, fun y hy => (hprop y hy).1, (hprop y0 hy0).2.1, fun y hy => (hprop y hy).2.2⟩
  obtain ⟨hR1_ge2, hR1_dj, hR1_sub, hz1_out1, hR1_prop⟩ := analyze_R z1 z2 hz12 rfl hz1Z hPz1_3
  let R1 := nb (remaining M A) z1 ∩ Y
  change 2 ≤ R1.card at hR1_ge2; change Disjoint R1 P1Y at hR1_dj; change R1 ⊆ P2Y at hR1_sub
  -- Split on |P2Y| = 2 (Case A) vs |P2Y| = 3 (Case B)!
  by_cases hP2Y_2 : P2Y.card = 2
  · -- Case A: P2Y = R1, disjoint from P1Y, |P1Y ∪ P2Y| = 5!
    have hP2Y_eq_R1 : R1 = P2Y := eq_of_subset_of_card_le hR1_sub (by omega)
    have hdj12 : Disjoint P1Y P2Y := (hP2Y_eq_R1 ▸ hR1_dj).symm
    have hU5 : (P1Y ∪ P2Y).card = 5 := by rw [card_union_of_disjoint hdj12, hP1Y_3, hP2Y_2]
    have hU_sub : P1Y ∪ P2Y ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    obtain ⟨y5, hy5_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hU_sub, hY6, hU5] : (Y \ (P1Y ∪ P2Y)).card = 1)
    have hy5_m : y5 ∈ Y \ (P1Y ∪ P2Y) := hy5_eq.symm ▸ mem_singleton_self y5
    have hy5Y : y5 ∈ Y := (mem_sdiff.mp hy5_m).1
    have hy5_n1 : y5 ∉ P1Y := fun h => (mem_sdiff.mp hy5_m).2 (mem_union_left _ h)
    have hy5_n2 : y5 ∉ P2Y := fun h => (mem_sdiff.mp hy5_m).2 (mem_union_right _ h)
    have hTF_in4 : (TF.filter fun T => y5 ∈ T.1).card = 4 := by
      have hge := hinc_pt y5 hy5Y; rw [hF4, hPy_count y5 hy5Y, if_neg hy5_n1, if_neg hy5_n2] at hge
      have hinj : Set.InjOn c ((TF.filter fun T => y5 ∈ T.1 : Finset _) : Set _) := fun T1 h1 T2 h2 heq => by
        by_contra hne; exact hc T1 T2 hne ⟨y5, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
      have hle : (TF.filter fun T => y5 ∈ T.1).card ≤ 4 := by
        have h := card_le_card (show (TF.filter fun T => y5 ∈ T.1).image c ⊆ F from fun i hi => by
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hi; exact (mem_filter.mp (mem_filter.mp hT).1).2)
        rwa [card_image_of_injOn hinj, hF4] at h
      omega
    have hY5_eq : Y.erase y5 = P1Y ∪ P2Y := (eq_of_subset_of_card_le
      (fun y hy => mem_erase.mpr ⟨fun (h : y = y5) => (mem_sdiff.mp hy5_m).2 (h ▸ hy), hU_sub hy⟩)
      (by rw [card_erase_of_mem hy5Y, hY6, hU5])).symm
    have hdeg3 : ∀ y ∈ Y.erase y5, 3 ≤ (TF.filter fun T => y ∈ T.1).card := fun y hy => by
      have hyY := (mem_erase.mp hy).2
      have hge := hinc_pt y hyY; rw [hF4, hPy_count y hyY] at hge
      rw [hY5_eq] at hy
      rcases mem_union.mp hy with h1 | h2
      · rw [if_pos h1, if_neg (fun h => disjoint_left.mp hdj12 h1 h)] at hge; omega
      · rw [if_neg (fun h => disjoint_left.mp hdj12 h h2), if_pos h2] at hge; omega
    exact deg5_3high_caseA hC hc hpaired hY6 hF4 hy5Y hTF_in4 hdeg3
  · -- Case B: |P2Y| = 3!
    have hPz2_3 : (P.filter fun p => z2 ∈ p.1).card = 3 := by have := hPz_le3 z2 hz2Z; omega
    have hP2Y_3 : P2Y.card = 3 := by omega
    obtain ⟨hR2_ge2, hR2_dj, hR2_sub, hz2_out1, hR2_prop⟩ := analyze_R z2 z1 hz12.symm (pair_comm z2 z1) hz2Z hPz2_3
    let R2 := nb (remaining M A) z2 ∩ Y
    change 2 ≤ R2.card at hR2_ge2; change Disjoint R2 P2Y at hR2_dj; change R2 ⊆ P1Y at hR2_sub
    let P_union := P1Y ∪ P2Y
    let S4 := R1 ∪ R2
    have hPu_sub : P_union ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    have hPu_ge5 : 5 ≤ P_union.card := by
      have hsub : P1Y ∪ R1 ⊆ P_union := union_subset subset_union_left (hR1_sub.trans subset_union_right)
      have h := card_le_card hsub; rw [card_union_of_disjoint hR1_dj.symm, hP1Y_3] at h; omega
    have hS4_sub : S4 ⊆ P_union := union_subset (hR1_sub.trans subset_union_right) (hR2_sub.trans subset_union_left)
    have hS4_ge4 : 4 ≤ S4.card := by
      have hdj : Disjoint R1 R2 := hR2_dj.mono_right hR1_sub |>.symm
      rw [card_union_of_disjoint hdj]; omega
    -- Show (used c A z1) \ F = (used c A z2) \ F = {c0} (with c0 ∈ used c A x)!
    obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hz1_out1
    have hc0_z1 : c0 ∈ (used c A z1) \ F := hc0_eq.symm ▸ mem_singleton_self c0
    have hc0_ux : c0 ∈ used c A x := by by_contra h; exact (mem_sdiff.mp hc0_z1).2 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    have hz2_out_eq : (used c A z2) \ F = {c0} := by
      obtain ⟨y0, hy0_R2⟩ := card_pos.mp (by omega : 0 < R2.card)
      have hy0_P1 := hR2_sub hy0_R2; have hy0_Y := (mem_inter.mp hy0_R2).2
      have hy0_u6 := (hR2_prop y0 hy0_R2).2.2
      obtain ⟨p0, hp0P, hp0_eq⟩ := (mem_filter.mp hy0_P1).2
      have hp0_pair : (({y0, z1} : B), p0.2) ∈ A := by
        have hp0A := (mem_filter.mp hp0P).1; rcases p0 with ⟨e, i⟩; dsimp at hp0_eq ⊢; rwa [← hp0_eq]
      have hrec1 := recolor_no_common_free7 h8 hA hm (mem_nb.mp hy0_Y) hp0_pair (mem_sdiff.mp (mem_filter.mp hp0P).2.1).2
      have hcov2 := no_add hA hm hcard (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy0_R2).1)).1 (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy0_R2).1)).2
      obtain ⟨j0, hj0_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hy0_u6] : ((univ : Finset I) \ used c A y0).card = 1)
      have hj0_ny0 : j0 ∉ used c A y0 := (mem_sdiff.mp (hj0_eq.symm ▸ mem_singleton_self j0)).2
      have hj0_nF : j0 ∉ F := fun h => hj0_ny0 (hcover y0 hy0_Y j0 h)
      have hj0_z1 : j0 ∈ (used c A z1) \ F := mem_sdiff.mpr ⟨(mem_union.mp (hrec1.symm ▸ mem_univ j0)).resolve_left hj0_ny0, hj0_nF⟩
      have hj0_z2 : j0 ∈ (used c A z2) \ F := mem_sdiff.mpr ⟨(mem_union.mp (hcov2.symm ▸ mem_univ j0)).resolve_right hj0_ny0, hj0_nF⟩
      have hj0_c0 : j0 = c0 := mem_singleton.mp (hc0_eq ▸ hj0_z1)
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (hj0_c0 ▸ hj0_z2)) (by rw [card_singleton, hz2_out1])).symm
    -- Pick the 2 distinct colors c1, c2 ∈ (used c A x).erase c0!
    obtain ⟨c1, c2, hc12, hux_er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hc0_ux, hux3] : ((used c A x).erase c0).card = 2)
    have hc_props (j : I) (hj : j ∈ (used c A x).erase c0) :
        j ∈ used c A x ∧ j ∉ F ∧ j ∉ used c A z1 ∧ j ∉ used c A z2 ∧
        (∀ y ∈ P_union, j ∈ used c A y) ∧ (∀ y ∈ S4, ∀ T : ↑(Triples M), y ∈ T.1 → c T ≠ j) := by
      have hj_nc0 := (mem_erase.mp hj).1; have hj_ux := (mem_erase.mp hj).2
      have hj_nF : j ∉ F := fun h => (mem_sdiff.mp h).2 hj_ux
      have hj_nz1 : j ∉ used c A z1 := fun h => hj_nc0 (mem_singleton.mp (hc0_eq ▸ mem_sdiff.mpr ⟨h, hj_nF⟩))
      have hj_nz2 : j ∉ used c A z2 := fun h => hj_nc0 (mem_singleton.mp (hz2_out_eq ▸ mem_sdiff.mpr ⟨h, hj_nF⟩))
      refine ⟨hj_ux, hj_nF, hj_nz1, hj_nz2, fun y hy => ?_, fun y hy T hyT hTj => ?_⟩
      · rcases mem_union.mp hy with hy1 | hy2
        · obtain ⟨hyY, p, hpP, hp1⟩ := mem_filter.mp hy1
          have hp_pair : (({y, z1} : B), p.2) ∈ A := by
            have hpA := (mem_filter.mp hpP).1; rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
          have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp (mem_filter.mp hpP).2.1).2
          exact (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_right hj_nz1
        · obtain ⟨hyY, p, hpP, hp1⟩ := mem_filter.mp hy2
          have hp_pair : (({y, z2} : B), p.2) ∈ A := by
            have hpA := (mem_filter.mp hpP).1; rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
          have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp (mem_filter.mp hpP).2.1).2
          exact (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_right hj_nz2
      · have htd_eq : (TF.filter fun T' => y ∈ T'.1).card = td M y := by
          rcases mem_union.mp hy with h1 | h2
          · have := hR1_prop y h1; omega
          · have := hR2_prop y h2; omega
        have hsub : (TF.filter fun T' => y ∈ T'.1).image Subtype.val ⊆ (Triples M).filter (y ∈ ·) := fun t ht => by
          obtain ⟨T', hT', rfl⟩ := mem_image.mp ht; exact mem_filter.mpr ⟨T'.2, (mem_filter.mp hT').2⟩
        have heq := eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ Subtype.val_injective]; exact le_of_eq htd_eq.symm)
        obtain ⟨T', hT', hval⟩ := mem_image.mp (heq.symm ▸ mem_filter.mpr ⟨T.2, hyT⟩)
        have hTeq : T' = T := Subtype.ext hval
        exact hj_nF (hTj ▸ hTeq ▸ (mem_filter.mp (mem_filter.mp hT').1).2)
    have hp1 := hc_props c1 (hux_er.symm ▸ by simp)
    have hp2 := hc_props c2 (hux_er.symm ▸ by simp)
    obtain ⟨hE1_ge2, hE1_sub⟩ := color_covers_two_pairs_in_Y hC hc hA rfl rfl hW3 hPu_sub hPu_ge5 hS4_sub hS4_ge4 hp1.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2
    obtain ⟨hE2_ge2, hE2_sub⟩ := color_covers_two_pairs_in_Y hC hc hA rfl rfl hW3 hPu_sub hPu_ge5 hS4_sub hS4_ge4 hp2.1 hp2.2.2.1 hp2.2.2.2.1 hp2.2.2.2.2.1 hp2.2.2.2.2.2
    let E1 := ((A.filter fun p => p.2 = c1 ∧ p.1 ⊆ Y).image Prod.fst) ∪
              (((Triples M).attach.filter fun T => c T = c1).biUnion fun T => (T.1 ∩ Y).powersetCard 2)
    let E2 := ((A.filter fun p => p.2 = c2 ∧ p.1 ⊆ Y).image Prod.fst) ∪
              (((Triples M).attach.filter fun T => c T = c2).biUnion fun T => (T.1 ∩ Y).powersetCard 2)
    let ETF := TF.biUnion fun T => (T.1 ∩ Y).powersetCard 2
    change 2 ≤ E1.card at hE1_ge2; change E1 ⊆ Y.powersetCard 2 at hE1_sub
    change 2 ≤ E2.card at hE2_ge2; change E2 ⊆ Y.powersetCard 2 at hE2_sub
    -- Prove E1, E2, ETF are pairwise disjoint subsets of Y.powersetCard 2!
    have hdj_pair_tr (e : B) (heP : e ∈ Pairs M) (T : ↑(Triples M)) (heT : e ∈ (T.1 ∩ Y).powersetCard 2) : False := by
      have h2 := mem_powersetCard.mp heT
      have hne : e ≠ T.1 := fun h => by have c1' := pair2 heP; have c2' := h3_triples hC T.1 T.2; rw [h] at c1'; omega
      have hsub : e ⊆ e ∩ T.1 := subset_inter Subset.rfl (h2.1.trans inter_subset_left)
      have hc' := (card_le_card hsub).trans (Core.linear hC e (Core.subset hC (mem_filter.mp heP).1) T.1 (Core.subset hC (mem_filter.mp T.2).1) hne)
      omega
    have hdj_tr_tr (T1 T2 : ↑(Triples M)) (hne : T1 ≠ T2) (e : B)
        (h1 : e ∈ (T1.1 ∩ Y).powersetCard 2) (h2 : e ∈ (T2.1 ∩ Y).powersetCard 2) : False := by
      have hsub : e ⊆ T1.1 ∩ T2.1 := subset_inter ((mem_powersetCard.mp h1).1.trans inter_subset_left) ((mem_powersetCard.mp h2).1.trans inter_subset_left)
      have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => hne (Subtype.ext h)))
      have := (mem_powersetCard.mp h1).2; omega
    have hdj_12 : Disjoint E1 E2 := disjoint_left.mpr fun e h1 h2 => by
      rcases mem_union.mp h1 with h1a | h1t <;> rcases mem_union.mp h2 with h2a | h2t
      · obtain ⟨p1, hp1', rfl⟩ := mem_image.mp h1a; obtain ⟨p2, hp2', heq⟩ := mem_image.mp h2a
        have hne : p1 ≠ p2 := fun h => hc12 ((mem_filter.mp hp1').2.1.symm.trans (h ▸ (mem_filter.mp hp2').2.1))
        exact (hA.2 p1 (mem_filter.mp hp1').1 p2 (mem_filter.mp hp2').1 hne).1 heq.symm
      · obtain ⟨p1, hp1', rfl⟩ := mem_image.mp h1a; obtain ⟨T2, _, hT2⟩ := mem_biUnion.mp h2t
        exact hdj_pair_tr p1.1 (hA.1 p1 (mem_filter.mp hp1').1).1 T2 hT2
      · obtain ⟨T1, _, hT1⟩ := mem_biUnion.mp h1t; obtain ⟨p2, hp2', rfl⟩ := mem_image.mp h2a
        exact hdj_pair_tr p2.1 (hA.1 p2 (mem_filter.mp hp2').1).1 T1 hT1
      · obtain ⟨T1, hT1m, hT1⟩ := mem_biUnion.mp h1t; obtain ⟨T2, hT2m, hT2⟩ := mem_biUnion.mp h2t
        exact hdj_tr_tr T1 T2 (fun h => hc12 ((mem_filter.mp hT1m).2.symm.trans (h ▸ (mem_filter.mp hT2m).2))) e hT1 hT2
    have hdj_ETF (j : I) (hj_nF : j ∉ F) :
        Disjoint ETF (((A.filter fun p => p.2 = j ∧ p.1 ⊆ Y).image Prod.fst) ∪
          (((Triples M).attach.filter fun T => c T = j).biUnion fun T => (T.1 ∩ Y).powersetCard 2)) :=
      disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨T1, hT1m, hT1⟩ := mem_biUnion.mp h1
        rcases mem_union.mp h2 with h2a | h2t
        · obtain ⟨p2, hp2', rfl⟩ := mem_image.mp h2a
          exact hdj_pair_tr p2.1 (hA.1 p2 (mem_filter.mp hp2').1).1 T1 hT1
        · obtain ⟨T2, hT2m, hT2⟩ := mem_biUnion.mp h2t
          exact hdj_tr_tr T1 T2 (fun h => hj_nF ((mem_filter.mp hT2m).2 ▸ h ▸ (mem_filter.mp hT1m).2)) e hT1 hT2
    have hETF_sub : ETF ⊆ Y.powersetCard 2 := biUnion_subset.mpr fun _ _ e he =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans inter_subset_right, (mem_powersetCard.mp he).2⟩
    have hETF_le11 : ETF.card ≤ 11 := by
      have hu := union_subset hETF_sub (union_subset hE1_sub hE2_sub)
      have hc' := card_le_card hu
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdj_ETF c1 hp1.2.1, hdj_ETF c2 hp2.2.1⟩),
          card_union_of_disjoint hdj_12, card_powersetCard, hY6, h62] at hc'
      omega
    -- Now 2 * ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 3 * TF.card + ETF.card ≤ 24 + 11 = 35, contradicting 18 ≤ ∑ TF!
    have hdj_TF : (TF : Set ↑(Triples M)).PairwiseDisjoint fun T => (T.1 ∩ Y).powersetCard 2 := fun T1 _ T2 _ hne =>
      disjoint_left.mpr fun e h1 h2 => hdj_tr_tr T1 T2 hne e h1 h2
    have hcov_le11 : ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card ≤ 11 := by rw [← card_biUnion hdj_TF]; exact hETF_le11
    have hpt (T : ↑(Triples M)) : 2 * (T.1 ∩ Y).card ≤ 3 + ((T.1 ∩ Y).powersetCard 2).card := by
      rw [card_powersetCard]
      have hle3 : (T.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
      interval_cases (T.1 ∩ Y).card <;> decide
    have hsum : 2 * ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card := by
      rw [mul_sum]
      calc _ ≤ ∑ T ∈ TF, (3 + ((T.1 ∩ Y).powersetCard 2).card) := sum_le_sum fun T _ => hpt T
        _ = 3 * TF.card + ∑ T ∈ TF, ((T.1 ∩ Y).powersetCard 2).card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    omega

private lemma fano_struct {L M : S} (hC : Core L M) {F : S}
    (hFT : F ⊆ Triples M) (_hF7 : F.card = 7) (hVF7 : (F.biUnion id).card = 7)
    (htdF3 : ∀ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card = 3) :
    let VF := F.biUnion id
    let O := (univ : B) \ VF
    O.card = 5 ∧
    (∀ u ∈ VF, ∀ v ∈ VF, u ≠ v → ∃ t ∈ F, u ∈ t ∧ v ∈ t) ∧
    (∀ u ∈ VF, ∀ v ∈ VF, ({u, v} : B) ∉ Pairs M) ∧
    (∀ t ∈ Triples M \ F, (t ∩ VF).card ≤ 1 ∧ 2 ≤ (t ∩ O).card) ∧
    (∀ v ∈ VF, 3 ≤ td M v ∧ pd M v ≤ 5 ∧ v ∉ high M) ∧
    (∀ t1 ∈ F, ∀ t2 ∈ F, (t1 ∩ t2).Nonempty) := by
  intro VF O
  have hO5 : O.card = 5 := by
    dsimp [O]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; dsimp [VF]; omega
  have hfano_cov : ∀ u ∈ VF, ∀ v ∈ VF, u ≠ v → ∃ t ∈ F, u ∈ t ∧ v ∈ t := fun u hu v hv huv => by
    let st := F.filter (u ∈ ·)
    have hst3 : st.card = 3 := htdF3 u hu
    have hdisj : (st : Set B).PairwiseDisjoint fun t => t.erase u := by
      intro t1 ht1 t2 ht2 h12'
      rw [Function.onFun, disjoint_left]; intro w hw1 hw2
      have hsub : ({u, w} : B) ⊆ t1 ∩ t2 := by
        simp [insert_subset_iff, (mem_filter.mp ht1).2, (mem_filter.mp ht2).2, (mem_erase.mp hw1).2, (mem_erase.mp hw2).2]
      have hc := (card_le_card hsub).trans (hlin_triples hC t1 (hFT (mem_filter.mp ht1).1) t2 (hFT (mem_filter.mp ht2).1) h12')
      rw [card_pair (mem_erase.mp hw1).1.symm] at hc; omega
    have hsub : st.biUnion (fun t => t.erase u) ⊆ VF.erase u := fun w hw => by
      obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwt).1, mem_biUnion.mpr ⟨t, (mem_filter.mp ht).1, (mem_erase.mp hwt).2⟩⟩
    have hcard6 : (st.biUnion fun t => t.erase u).card = 6 := by
      rw [card_biUnion hdisj]
      calc _ = ∑ _t ∈ st, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2, h3_triples hC t (hFT (mem_filter.mp ht).1)]
        _ = 6 := by rw [sum_const, smul_eq_mul, hst3]
    have heq : st.biUnion (fun t => t.erase u) = VF.erase u :=
      eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu, hVF7, hcard6])
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (heq.symm ▸ mem_erase.mpr ⟨huv.symm, hv⟩)
    exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2, (mem_erase.mp hvt).2⟩
  have hno_pair_VF : ∀ u ∈ VF, ∀ v ∈ VF, ({u, v} : B) ∉ Pairs M := fun u hu v hv hp => by
    have huv := mem_pair_ne hp
    obtain ⟨t, htF, hut, hvt⟩ := hfano_cov u hu v hv huv
    have hne : ({u, v} : B) ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t (hFT htF); rw [h] at c1; omega
    have hsub : ({u, v} : B) ⊆ ({u, v} : B) ∩ t := by simp [hut, hvt]
    have hc := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp (hFT htF)).1) hne)
    rw [card_pair huv] at hc; omega
  have hout : ∀ t ∈ Triples M \ F, (t ∩ VF).card ≤ 1 ∧ 2 ≤ (t ∩ O).card := fun t ht => by
    have hle1 : (t ∩ VF).card ≤ 1 := by
      by_contra! hgt1
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt1
      obtain ⟨f, hfF, huf, hvf⟩ := hfano_cov u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 huv
      have hne : t ≠ f := fun h => (mem_sdiff.mp ht).2 (h ▸ hfF)
      have hsub : ({u, v} : B) ⊆ t ∩ f := by simp [insert_subset_iff, (mem_inter.mp hu).1, (mem_inter.mp hv).1, huf, hvf]
      have hc := (card_le_card hsub).trans (hlin_triples hC t (mem_sdiff.mp ht).1 f (hFT hfF) hne)
      rw [card_pair huv] at hc; omega
    have hsp := card_sdiff_add_card_inter t VF
    have heq : t \ VF = t ∩ O := by ext x; simp [O]
    rw [heq, h3_triples hC t (mem_sdiff.mp ht).1] at hsp
    exact ⟨hle1, by omega⟩
  have hVF : ∀ v ∈ VF, 3 ≤ td M v ∧ pd M v ≤ 5 ∧ v ∉ high M := fun v hv => by
    have h3 : 3 ≤ td M v := (le_of_eq (htdF3 v hv).symm).trans (card_le_card (filter_subset_filter _ hFT))
    have hd := d_bound hC v
    exact ⟨h3, by omega, fun h => by have := (mem_filter.mp h).2; omega⟩
  have hmeet : ∀ t1 ∈ F, ∀ t2 ∈ F, (t1 ∩ t2).Nonempty := fun t1 h1 t2 h2 => by
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hdisj
    obtain ⟨u, hut1⟩ := card_pos.mp (by rw [h3_triples hC t1 (hFT h1)]; decide : 0 < t1.card)
    have huVF : u ∈ VF := mem_biUnion.mpr ⟨t1, h1, hut1⟩
    have hex (v : ↑t2) : ∃ f ∈ (F.filter (u ∈ ·)).erase t1, v.1 ∈ f := by
      have hvVF : v.1 ∈ VF := mem_biUnion.mpr ⟨t2, h2, v.2⟩
      have huv : u ≠ v.1 := fun h => disjoint_left.mp hdisj hut1 (h ▸ v.2)
      obtain ⟨f, hfF, huf, hvf⟩ := hfano_cov u huVF v.1 hvVF huv
      exact ⟨f, mem_erase.mpr ⟨fun h => disjoint_left.mp hdisj (h ▸ hvf) v.2, mem_filter.mpr ⟨hfF, huf⟩⟩, hvf⟩
    choose g hg1 hg2 using hex
    have hinj : Function.Injective g := fun v1 v2 heq => by
      apply Subtype.ext; by_contra hne
      have hgt2 : g v1 ≠ t2 := fun h => disjoint_left.mp hdisj hut1 (h ▸ (mem_filter.mp (mem_erase.mp (hg1 v1)).2).2)
      have hsub : ({v1.1, v2.1} : B) ⊆ g v1 ∩ t2 := by simp [insert_subset_iff, hg2 v1, v1.2, heq ▸ hg2 v2, v2.2]
      have hc' := (card_le_card hsub).trans (hlin_triples hC (g v1) (hFT (mem_filter.mp (mem_erase.mp (hg1 v1)).2).1) t2 (hFT h2) hgt2)
      rw [card_pair hne] at hc'; omega
    have hle : t2.card ≤ ((F.filter (u ∈ ·)).erase t1).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
        (fun v : ↑t2 => (⟨g v, hg1 v⟩ : ↑((F.filter (u ∈ ·)).erase t1))) (fun v1 v2 h => hinj (congrArg Subtype.val h))
    rw [card_erase_of_mem (mem_filter.mpr ⟨h1, hut1⟩), htdF3 u huVF, h3_triples hC t2 (hFT h2)] at hle; omega
  exact ⟨hO5, hfano_cov, hno_pair_VF, hout, hVF, hmeet⟩

set_option maxHeartbeats 3200000 in
private lemma fano_deg5 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8) (h12 : (Triples M).card ≤ 12)
    {F : S} (hFT : F ⊆ Triples M) (hF7 : F.card = 7) (hVF7 : (F.biUnion id).card = 7)
    (htdF3 : ∀ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card = 3)
    {c : Paint M 7} (hc : Proper c) (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card) : ∀ x, rd M A x ≤ 5 := by
  let VF := F.biUnion id
  let O := (univ : B) \ VF
  obtain ⟨hO5, _, hno_pair_VF, hout, hVF, hmeet⟩ := fano_struct hC hFT hF7 hVF7 htdF3
  change O.card = 5 at hO5
  change ∀ u ∈ VF, ∀ v ∈ VF, ({u, v} : B) ∉ Pairs M at hno_pair_VF
  change ∀ t ∈ Triples M \ F, (t ∩ VF).card ≤ 1 ∧ 2 ≤ (t ∩ O).card at hout
  change ∀ v ∈ VF, 3 ≤ td M v ∧ pd M v ≤ 5 ∧ v ∉ high M at hVF
  have hc_F_inj : Set.InjOn c ((Triples M).attach.filter fun T => T.1 ∈ F) := fun T1 hT1 T2 hT2 heq => by
    by_contra hne; exact hc T1 T2 hne (hmeet T1.1 (mem_filter.mp hT1).2 T2.1 (mem_filter.mp hT2).2) heq
  have hc_F_surj : ∀ i : I, ∃ T : ↑(Triples M), T.1 ∈ F ∧ c T = i := by
    let Fa := (Triples M).attach.filter fun T => T.1 ∈ F
    have hFa7 : Fa.card = 7 := by
      rw [← hF7]; exact card_bij (fun T _ => T.1) (fun T hT => (mem_filter.mp hT).2) (fun _ _ _ _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, hFT ht⟩, mem_filter.mpr ⟨mem_attach _ _, ht⟩, rfl⟩)
    have himg : Fa.image c = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_image_of_injOn hc_F_inj, hFa7, card_univ, Fintype.card_fin])
    intro i; obtain ⟨T, hT, hTi⟩ := mem_image.mp (himg.symm ▸ mem_univ i); exact ⟨T, (mem_filter.mp hT).2, hTi⟩
  intro x
  by_cases hxh : x ∈ high M
  · by_contra! hgt5
    have hrx6 : rd M A x = 6 := by have := degree_six_bound hC h8 hc hpaired hA hm hcard x; omega
    have h9x := (mem_filter.mp hxh).2; have hpdx := pd_add_td_le_9 hC h8 x; have hdbx := d_bound hC x
    have htdx_pos := td_pos_of_full hC x; have hracx := rd_add_ac hA x
    have htdx_le2 : td M x ≤ 2 := by omega
    have hux3 : (used c A x).card = 3 := by rw [used_card hc hA x]; omega
    have hxO : x ∈ O := mem_sdiff.mpr ⟨mem_univ _, fun hv => (hVF x hv).2.2 hxh⟩
    let Fx := (univ : Finset I) \ used c A x
    have hFx4 : Fx.card = 4 := by dsimp [Fx]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
    let Y := nb (remaining M A) x
    have hY6 : Y.card = 6 := by dsimp [Y]; rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x]; exact hrx6
    have hxY : x ∉ Y := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
    let YF := Y ∩ VF
    let YO := Y ∩ O
    have hY_split : YF.card + YO.card = 6 := by
      have hu : YF ∪ YO = Y := by ext y; simp only [YF, YO, O, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      have hd : Disjoint YF YO := disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      rw [← card_union_of_disjoint hd, hu, hY6]
    let O_out := O.erase x \ YO
    have hYO_sub_Ox : YO ⊆ O.erase x := fun w hw => mem_erase.mpr ⟨fun h => hxY (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
    have hOout_card : O_out.card + YO.card = 4 := by
      have := card_sdiff_add_card_eq_card hYO_sub_Ox; rw [card_erase_of_mem hxO, hO5] at this; exact this
    -- Triples of x lie in Triples M \ F and hit O_out in ≥ 1 vertex each (pairwise disjoint)!
    let Tx := (Triples M \ F).filter (x ∈ ·)
    have hTx_eq : Tx = (Triples M).filter (x ∈ ·) := by
      ext t; simp only [Tx, mem_filter, mem_sdiff]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun hf => (mem_sdiff.mp hxO).2 (mem_biUnion.mpr ⟨t, hf, h2⟩)⟩, h2⟩⟩
    have hTx_card : Tx.card = td M x := by rw [hTx_eq]
    have hTx_hit (t : B) (ht : t ∈ Tx) : 1 ≤ (t ∩ O_out).card := by
      have hge2 := (hout t (mem_filter.mp ht).1).2
      have hsub : (t ∩ O).erase x ⊆ t ∩ O_out := fun w hw => by
        have hwx := (mem_erase.mp hw).1; have hwt := (mem_inter.mp (mem_erase.mp hw).2).1; have hwO := (mem_inter.mp (mem_erase.mp hw).2).2
        refine mem_inter.mpr ⟨hwt, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwx, hwO⟩, fun hwYO => ?_⟩⟩
        have hp := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hwYO).1)).1
        have hne : ({x, w} : B) ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t (mem_sdiff.mp (mem_filter.mp ht).1).1; rw [h] at c1; omega
        have hsub2 : ({x, w} : B) ⊆ ({x, w} : B) ∩ t := by simp [(mem_filter.mp ht).2, hwt]
        have hc' := (card_le_card hsub2).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ht).1).1).1) hne)
        rw [card_pair hwx.symm] at hc'; omega
      have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp ht).2, hxO⟩)] at h1; omega
    have hTx_dj : (Tx : Set B).PairwiseDisjoint fun t => t ∩ O_out := by
      intro t1 h1 t2 h2 h12'; rw [Function.onFun, disjoint_left]; intro w hw1 hw2
      have hwx := (mem_erase.mp (mem_sdiff.mp (mem_inter.mp hw1).2).1).1
      have hsub : ({x, w} : B) ⊆ t1 ∩ t2 := by
        simp [insert_subset_iff, (mem_filter.mp h1).2, (mem_filter.mp h2).2, (mem_inter.mp hw1).1, (mem_inter.mp hw2).1]
      have hc' := (card_le_card hsub).trans (hlin_triples hC t1 (mem_sdiff.mp (mem_filter.mp h1).1).1 t2 (mem_sdiff.mp (mem_filter.mp h2).1).1 h12')
      rw [card_pair hwx.symm] at hc'; omega
    have hYO_le_4sub : YO.card + td M x ≤ 4 := by
      have hsub : Tx.biUnion (fun t => t ∩ O_out) ⊆ O_out := biUnion_subset.mpr fun _ _ => inter_subset_right
      have hc' := card_le_card hsub; rw [card_biUnion hTx_dj] at hc'
      have hge : td M x ≤ ∑ t ∈ Tx, (t ∩ O_out).card := by
        calc td M x = ∑ _t ∈ Tx, 1 := by rw [sum_const, smul_eq_mul, mul_one, hTx_card]
          _ ≤ _ := sum_le_sum hTx_hit
      omega
    -- Color incidence count on Y × Fx:
    let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
    let TF := (Triples M).attach.filter fun T => c T ∈ Fx
    let TF_in := TF.filter fun T => T.1 ∈ F
    let TF_out := TF.filter fun T => T.1 ∉ F
    have hTF_part : ∑ T ∈ TF, (T.1 ∩ Y).card = ∑ T ∈ TF_in, (T.1 ∩ Y).card + ∑ T ∈ TF_out, (T.1 ∩ Y).card :=
      (Finset.sum_filter_add_sum_filter_not TF (fun T => T.1 ∈ F) (fun T => (T.1 ∩ Y).card)).symm
    have hinc : 24 ≤ (∑ T ∈ TF, (T.1 ∩ Y).card) + ∑ p ∈ P, (p.1 ∩ Y).card := by
      have hpt (y : V) (hy : y ∈ Y) : 4 ≤ (TF.filter fun T => y ∈ T.1).card + (P.filter fun p => y ∈ p.1).card := by
        have hcov : Fx ⊆ ((TF.filter fun T => y ∈ T.1).image c) ∪ ((P.filter fun p => y ∈ p.1).image Prod.snd) := fun i hi => by
          obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hy)
          have hiy := (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
          rcases mem_union.mp hiy with ht | hp
          · obtain ⟨T, hyT, hTi⟩ := mem_tc.mp ht
            exact mem_union_left _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTi.symm ▸ hi⟩, hyT⟩, hTi⟩)
          · obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hp
            exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpi.symm ▸ hi, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, hpi⟩)
        have hle := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
        omega
      have hsum := sum_le_sum hpt; rw [sum_const, smul_eq_mul, hY6, sum_add_distrib] at hsum
      have hsw1 : ∑ y ∈ Y, (TF.filter fun T => y ∈ T.1).card = ∑ T ∈ TF, (T.1 ∩ Y).card := by
        simp only [card_filter]; rw [Finset.sum_comm]; exact sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
      have hsw2 : ∑ y ∈ Y, (P.filter fun p => y ∈ p.1).card = ∑ p ∈ P, (p.1 ∩ Y).card := by
        simp only [card_filter]; rw [Finset.sum_comm]; exact sum_congr rfl fun p _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
      rw [hsw1, hsw2] at hsum; omega
    -- Bound TF_out.card ≤ 5 - td M x and TF_out.card ≤ 4, and no T ∈ TF_out contains x:
    have hTFout_nx (T : ↑(Triples M)) (hT : T ∈ TF_out) : x ∉ T.1 := fun hxt =>
      (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hT).1).2).2 (mem_union_left _ (mem_tc.mpr ⟨T, hxt, rfl⟩))
    have hTFout_le_5sub : TF_out.card + td M x ≤ 5 := by
      have hsub : TF_out.image Subtype.val ⊆ (Triples M \ F) \ Tx := fun t ht => by
        obtain ⟨T, hT, rfl⟩ := mem_image.mp ht
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨T.2, (mem_filter.mp hT).2⟩, fun h => hTFout_nx T hT (mem_filter.mp h).2⟩
      have hle := card_le_card hsub; rw [card_image_of_injective _ Subtype.val_injective] at hle
      have hsd1 := card_sdiff_of_subset (filter_subset (fun t => x ∈ t) (Triples M \ F))
      have hsd2 := card_sdiff_of_subset hFT
      change TF_out.card ≤ ((Triples M \ F) \ Tx).card at hle; rw [hsd1, hTx_card, hsd2, hF7] at hle; omega
    have hTFout_le4 : TF_out.card ≤ 4 := by
      have hTF_le8 : TF.card ≤ 8 := by
        have hu : TF = Fx.biUnion fun i => (Triples M).attach.filter fun T => c T = i := by
          ext T; simp only [TF, mem_biUnion, mem_filter, mem_attach, true_and]
          exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
        rw [hu, card_biUnion]
        · calc _ ≤ ∑ _i ∈ Fx, 2 := sum_le_sum fun i _ => hpaired i
            _ = 8 := by rw [sum_const, smul_eq_mul, hFx4]
        · intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro T h1 h2
          exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hTFin4 : TF_in.card = 4 := by
        rw [← hFx4]; exact card_bij (fun T _ => c T) (fun T hT => (mem_filter.mp (mem_filter.mp hT).1).2)
          (fun T1 h1 T2 h2 h => hc_F_inj (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp h1).2⟩) (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp h2).2⟩) h)
          (fun i hi => by obtain ⟨T, hTF, hTi⟩ := hc_F_surj i; exact ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTi.symm ▸ hi⟩, hTF⟩, hTi⟩)
      have hsp := card_filter_add_card_filter_not (s := TF) (p := fun T => T.1 ∈ F)
      change TF_in.card + TF_out.card = TF.card at hsp; omega
    -- Bound ∑ T ∈ TF_in, (T.1 ∩ Y).card by |YO| ∈ {0, 1, 2, 3}:
    let F_used := (Triples M).attach.filter fun T => T.1 ∈ F ∧ c T ∈ used c A x
    have hF_used3 : F_used.card = 3 := by
      rw [← hux3]; exact card_bij (fun T _ => c T) (fun T hT => (mem_filter.mp hT).2.2)
        (fun T1 h1 T2 h2 h => hc_F_inj (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp h1).2.1⟩) (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp h2).2.1⟩) h)
        (fun i hi => by obtain ⟨T, hTF, hTi⟩ := hc_F_surj i; exact ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTF, hTi.symm ▸ hi⟩, hTi⟩)
    have hF_sum_all : (∑ T ∈ TF_in, (T.1 ∩ Y).card) + (∑ T ∈ F_used, (T.1 ∩ YF).card) = 3 * YF.card := by
      have h1 : ∑ T ∈ TF_in, (T.1 ∩ Y).card = ∑ T ∈ TF_in, (T.1 ∩ YF).card := sum_congr rfl fun T hT => by
        congr 1; ext y; simp only [YF, mem_inter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, mem_biUnion.mpr ⟨T.1, (mem_filter.mp hT).2, h1⟩⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      rw [h1]
      have hdj : Disjoint TF_in F_used := disjoint_left.mpr fun T h1 h2 => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1).1).2).2 (mem_filter.mp h2).2.2
      have hun : TF_in ∪ F_used = (Triples M).attach.filter fun T => T.1 ∈ F := by
        ext T; simp only [TF_in, F_used, TF, Fx, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
      rw [← sum_union hdj, hun]
      have hbij : ∑ T ∈ (Triples M).attach.filter (fun T => T.1 ∈ F), (T.1 ∩ YF).card = ∑ t ∈ F, (t ∩ YF).card :=
        sum_bij (fun T _ => T.1) (fun T hT => (mem_filter.mp hT).2) (fun _ _ _ _ h => Subtype.ext h)
          (fun t ht => ⟨⟨t, hFT ht⟩, mem_filter.mpr ⟨mem_attach _ _, ht⟩, rfl⟩) (fun _ _ => rfl)
      rw [hbij]
      have hsw : ∑ t ∈ F, (t ∩ YF).card = ∑ y ∈ YF, (F.filter (y ∈ ·)).card := by
        have h2 (t : B) : (t ∩ YF).card = (YF.filter (· ∈ t)).card := by congr 1; ext y; simp [and_comm]
        simp only [h2, card_filter]; rw [Finset.sum_comm]
      rw [hsw]; calc _ = ∑ _y ∈ YF, 3 := sum_congr rfl fun y hy => htdF3 y (mem_inter.mp hy).2
        _ = 3 * YF.card := by rw [sum_const, smul_eq_mul, mul_comm]
    -- Helper: ∑_{T ∈ F_used} (T.1 ∩ (VF \ YF)).card ≤ bound!
    have hF_in_bound : (YO.card = 0 → ∑ T ∈ TF_in, (T.1 ∩ Y).card ≤ 12) ∧
        (YO.card = 1 → ∑ T ∈ TF_in, (T.1 ∩ Y).card ≤ 10) ∧
        (YO.card = 2 → ∑ T ∈ TF_in, (T.1 ∩ Y).card ≤ 9) ∧
        (YO.card = 3 → ∑ T ∈ TF_in, (T.1 ∩ Y).card ≤ 7) := by
      let U := VF \ YF
      have hT_sp (T : ↑(Triples M)) (hT : T ∈ F_used) : (T.1 ∩ YF).card + (T.1 ∩ U).card = 3 := by
        have hdj : Disjoint (T.1 ∩ YF) (T.1 ∩ U) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        have hun : (T.1 ∩ YF) ∪ (T.1 ∩ U) = T.1 := by
          ext w; simp only [U, mem_union, mem_inter, mem_sdiff]
          refine ⟨fun h => h.elim And.left And.left, fun hw => ?_⟩
          have hwVF : w ∈ VF := mem_biUnion.mpr ⟨T.1, (mem_filter.mp hT).2.1, hw⟩
          by_cases h : w ∈ YF; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, hwVF, h⟩
        rw [← card_union_of_disjoint hdj, hun, h3_triples hC T.1 T.2]
      have hsum9 : (∑ T ∈ F_used, (T.1 ∩ YF).card) + (∑ T ∈ F_used, (T.1 ∩ U).card) = 9 := by
        rw [← sum_add_distrib]; calc _ = ∑ _T ∈ F_used, 3 := sum_congr rfl hT_sp
          _ = 9 := by rw [sum_const, smul_eq_mul, hF_used3]
      have hYF_le7 : YF.card ≤ 7 := (card_le_card inter_subset_right).trans (le_of_eq hVF7)
      have hU_card : U.card + YF.card = 7 := by dsimp [U]; rw [card_sdiff_of_subset inter_subset_right]; change (VF.card - YF.card) + YF.card = 7; change VF.card = 7 at hVF7; omega
      refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
      · have hle3 : ∑ T ∈ F_used, (T.1 ∩ U).card ≤ 3 := by
          calc _ ≤ ∑ _T ∈ F_used, 1 := sum_le_sum fun T _ => (card_le_card inter_subset_right).trans (by omega)
            _ = 3 := by simp [hF_used3]
        omega
      · have hle4 : ∑ T ∈ F_used, (T.1 ∩ U).card ≤ 4 := by
          by_cases hex2 : ∃ T0 ∈ F_used, (T0.1 ∩ U).card = 2
          · obtain ⟨T0, hT0, hT02⟩ := hex2; rw [← add_sum_erase _ _ hT0, hT02]
            have hT0eq : T0.1 ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
            have hrest : ∑ T ∈ F_used.erase T0, (T.1 ∩ U).card ≤ 2 := by
              calc _ ≤ ∑ _T ∈ F_used.erase T0, 1 := sum_le_sum fun T hT =>
                      (card_le_card fun w hw => mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (hT0eq.symm ▸ (mem_inter.mp hw).2)).1⟩).trans
                        (hlin_triples hC T.1 T.2 T0.1 T0.2 fun h => (mem_erase.mp hT).1 (Subtype.ext h))
                _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hT0, hF_used3]
            omega
          · push Not at hex2
            calc _ ≤ ∑ _T ∈ F_used, 1 := sum_le_sum fun T hT => by have := (card_le_card (inter_subset_right (s₁ := T.1) (s₂ := U))); have := hex2 T hT; omega
              _ = 3 := by simp [hF_used3]
              _ ≤ 4 := by decide
        omega
      · have hle6 : ∑ T ∈ F_used, (T.1 ∩ U).card ≤ 6 := by
          by_cases hex3 : ∃ T0 ∈ F_used, (T0.1 ∩ U).card = 3
          · obtain ⟨T0, hT0, hT03⟩ := hex3; rw [← add_sum_erase _ _ hT0, hT03]
            have hT0eq : T0.1 ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
            have hrest : ∑ T ∈ F_used.erase T0, (T.1 ∩ U).card ≤ 2 := by
              calc _ ≤ ∑ _T ∈ F_used.erase T0, 1 := sum_le_sum fun T hT =>
                      (card_le_card fun w hw => mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (hT0eq.symm ▸ (mem_inter.mp hw).2)).1⟩).trans
                        (hlin_triples hC T.1 T.2 T0.1 T0.2 fun h => (mem_erase.mp hT).1 (Subtype.ext h))
                _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hT0, hF_used3]
            omega
          · push Not at hex3
            calc _ ≤ ∑ _T ∈ F_used, 2 := sum_le_sum fun T hT => by have := (card_le_card (inter_subset_right (s₁ := T.1) (s₂ := U))); have := hex3 T hT; omega
              _ = 6 := by rw [sum_const, smul_eq_mul, hF_used3]
        omega
      · -- YO = 3, YF = 3, U = 4: at most ONE triple of F_used can have |T ∩ U| = 3 (two Fano lines meet in 1 point, union has card 5 > 4!)
        have hle7 : ∑ T ∈ F_used, (T.1 ∩ U).card ≤ 7 := by
          by_cases hex3 : ∃ T0 ∈ F_used, (T0.1 ∩ U).card = 3
          · obtain ⟨T0, hT0, hT03⟩ := hex3; rw [← add_sum_erase _ _ hT0, hT03]
            have hT0sub : T0.1 ⊆ U := by
              have heq : T0.1 ∩ U = T0.1 := eq_of_subset_of_card_le inter_subset_left (by rw [hT03, h3_triples hC T0.1 T0.2])
              intro w hw; exact (mem_inter.mp (heq.symm ▸ hw)).2
            have hrest : ∑ T ∈ F_used.erase T0, (T.1 ∩ U).card ≤ 4 := by
              calc _ ≤ ∑ _T ∈ F_used.erase T0, 2 := sum_le_sum fun T hT => by
                      by_contra! hgt2
                      have hTsub : T.1 ⊆ U := by
                        have heq : T.1 ∩ U = T.1 := eq_of_subset_of_card_le inter_subset_left (by rw [h3_triples hC T.1 T.2]; omega)
                        intro w hw; exact (mem_inter.mp (heq.symm ▸ hw)).2
                      have hun := card_union_add_card_inter T.1 T0.1
                      have hu4 : (T.1 ∪ T0.1).card ≤ 4 := (card_le_card (union_subset hTsub hT0sub)).trans (by omega)
                      have hlin := hlin_triples hC T.1 T.2 T0.1 T0.2 (fun h => (mem_erase.mp hT).1 (Subtype.ext h))
                      rw [h3_triples hC T.1 T.2, h3_triples hC T0.1 T0.2] at hun; omega
                _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hT0, hF_used3]
            omega
          · push Not at hex3
            calc _ ≤ ∑ _T ∈ F_used, 2 := sum_le_sum fun T hT => by have := (card_le_card (inter_subset_left (s₁ := T.1) (s₂ := U))).trans (le_of_eq (h3_triples hC T.1 T.2)); have := hex3 T hT; omega
              _ = 6 := by rw [sum_const, smul_eq_mul, hF_used3]
              _ ≤ 7 := by decide
        omega
    -- Split P into P_in (p.1 ⊆ YO) and P_out (¬ p.1 ⊆ YO):
    let P_in := P.filter fun p => p.1 ⊆ YO
    let P_out := P.filter fun p => ¬ p.1 ⊆ YO
    have hP_split : ∑ p ∈ P, (p.1 ∩ Y).card = ∑ p ∈ P_in, (p.1 ∩ Y).card + ∑ p ∈ P_out, (p.1 ∩ Y).card :=
      (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 ⊆ YO) (fun p => (p.1 ∩ Y).card)).symm
    have hPin_sum : ∑ p ∈ P_in, (p.1 ∩ Y).card = 2 * P_in.card := by
      calc _ = ∑ _p ∈ P_in, 2 := sum_congr rfl fun p hp => by
              have hsub : p.1 ⊆ Y := (mem_filter.mp hp).2.trans inter_subset_left
              rw [inter_eq_left.mpr hsub, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1]
        _ = 2 * P_in.card := by rw [sum_const, smul_eq_mul, mul_comm]
    -- Every p ∈ P_out has |p.1 ∩ Y| = 1 and its other endpoint z ∈ O_out with rd z ≥ 5!
    have hPout_struct (p : Entry) (hp : p ∈ P_out) :
        (p.1 ∩ Y).card = 1 ∧ ∃ y ∈ Y, ∃ z ∈ O_out, p.1 = {y, z} ∧ 5 ≤ rd M A z := by
      have hpP := (mem_filter.mp hp).1; have hnotYO := (mem_filter.mp hp).2
      obtain ⟨hpA, hiFx, ⟨y, hy⟩⟩ := mem_filter.mp hpP
      obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
      obtain ⟨z, hyz, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
      have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
      have hrz5 : 5 ≤ rd M A z := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2; omega
      have hacz1 : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩⟩
      have hzO : z ∈ O := mem_sdiff.mpr ⟨mem_univ _, fun hv => by have := (hVF z hv).2.1; have := rd_add_ac hA z; omega⟩
      have hzx : z ≠ x := fun h => (mem_sdiff.mp hiFx).2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, by rw [hp1, h]; simp, rfl⟩))
      have hz_nY : z ∉ Y := fun hzY => by
        by_cases hyO : y ∈ O
        · exact hnotYO (by rw [hp1]; intro w hw; rcases mem_insert.mp hw with rfl | h2; exact mem_inter.mpr ⟨hyY, hyO⟩; rw [mem_singleton.mp h2]; exact mem_inter.mpr ⟨hzY, hzO⟩)
        · have hyVF : y ∈ VF := by by_contra h; exact hyO (mem_sdiff.mpr ⟨mem_univ _, h⟩)
          have hp_pair' : (({z, y} : B), p.2) ∈ A := by rwa [pair_comm]
          have hry5 : 5 ≤ rd M A y := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hzY) hp_pair' (mem_sdiff.mp hiFx).2; omega
          have hacy1 : 1 ≤ ac A y := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, hyp⟩⟩
          have := (hVF y hyVF).2.1; have := rd_add_ac hA y; omega
      have h1 : (p.1 ∩ Y).card = 1 := by
        have heq : p.1 ∩ Y = {y} := by
          ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hz_nY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
        rw [heq, card_singleton]
      exact ⟨h1, y, hyY, z, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzx, hzO⟩, fun h => hz_nY (mem_inter.mp h).1⟩, hp1, hrz5⟩
    have hPout_sum_eq : ∑ p ∈ P_out, (p.1 ∩ Y).card = ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card := by
      have h1 : ∑ p ∈ P_out, (p.1 ∩ Y).card = ∑ p ∈ P_out, (p.1 ∩ O_out).card := sum_congr rfl fun p hp => by
        obtain ⟨h1, y, hyY, z, hzO, hp1, _⟩ := hPout_struct p hp
        have heq : p.1 ∩ O_out = {z} := by
          ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hwO⟩ => h.resolve_left (fun h' => (mem_sdiff.mp hwO).2 (mem_inter.mpr ⟨h' ▸ hyY, (mem_erase.mp (mem_sdiff.mp hwO).1).2⟩)),
                 fun h => ⟨Or.inr h, h ▸ hzO⟩⟩
        rw [h1, heq, card_singleton]
      rw [h1]
      have h2 (p : Entry) : (p.1 ∩ O_out).card = (O_out.filter (· ∈ p.1)).card := by congr 1; ext z; simp [and_comm]
      simp only [h2, card_filter]; rw [Finset.sum_comm]
    -- Per-z bounds for z ∈ O_out:
    have hPz_props (z : V) (hz : z ∈ O_out) :
        (P_out.filter fun p => z ∈ p.1).card ≤ 3 ∧
        ((P_out.filter fun p => z ∈ p.1).Nonempty →
          5 ≤ rd M A z ∧ (P_out.filter fun p => z ∈ p.1).card ≤ ac A z ∧
          (P_out.filter fun p => z ∈ p.1).card + 2 * td M z ≤ 6 ∧
          ((P_out.filter fun p => z ∈ p.1).card = 3 → td M z = 1 ∧ ac A z = 3 ∧ rd M A z = 5 ∧ pd M z = 8)) := by
      have hsub : P_out.filter (fun p => z ∈ p.1) ⊆ ai A z := fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩
      have hle_ac : (P_out.filter fun p => z ∈ p.1).card ≤ ac A z := card_le_card hsub
      by_cases hpos : (P_out.filter fun p => z ∈ p.1).Nonempty
      · obtain ⟨p0, hp0⟩ := hpos
        obtain ⟨_, y0, hy0Y, z', hz'O, hp1, hrz5'⟩ := hPout_struct p0 (mem_filter.mp hp0).1
        have hzz' : z' = z := by
          have hz_nY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)
          have hm := (mem_filter.mp hp0).2; rw [hp1] at hm
          rcases mem_insert.mp hm with h | h
          · exact (hz_nY (h ▸ hy0Y)).elim
          · exact (mem_singleton.mp h).symm
        have hrz5 : 5 ≤ rd M A z := hzz' ▸ hrz5'
        have := rd_add_ac hA z; have := h8 z; have := d_bound hC z; have := td_pos_of_full hC z
        refine ⟨by omega, fun _ => ⟨hrz5, hle_ac, by omega, fun h3 => ⟨by omega, by omega, by omega, by omega⟩⟩⟩
      · have h0 : (P_out.filter fun p => z ∈ p.1).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hpos, card_empty]
        exact ⟨by omega, fun h => (hpos h).elim⟩
    -- Key lemma: if z ∈ O_out has |P_out(z)| = 3 (so ac z = 3, td z = 1), then |used z \ Fx| ≤ 1, and if z ∈ T ∈ TF_out then used z ⊆ Fx!
    have hz3_used (z : V) (hz : z ∈ O_out) (h3 : (P_out.filter fun p => z ∈ p.1).card = 3) :
        ((used c A z) \ Fx).card ≤ 1 ∧
        (∀ T ∈ TF_out, z ∈ T.1 → used c A z ⊆ Fx) ∧
        (∀ w ∈ O_out, ({z, w} : B) ∉ A.image Prod.fst) := by
      obtain ⟨_, _, _, h3'⟩ := (hPz_props z hz).2 (card_pos.mp (by omega))
      obtain ⟨htd1, hac3, _, _⟩ := h3' h3
      have hai_eq : ai A z = P_out.filter (fun p => z ∈ p.1) := (eq_of_subset_of_card_le
        (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩)
        (by rw [h3]; exact le_of_eq hac3)).symm
      have hpc_sub : pc A z ⊆ Fx := fun i hi => by
        obtain ⟨p, hpA, hzp, rfl⟩ := mem_pc.mp hi
        have hpm : p ∈ P_out.filter (fun q => z ∈ q.1) := hai_eq ▸ mem_filter.mpr ⟨hpA, hzp⟩
        exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hpm).1).1).2.1
      have hout1 : ((used c A z) \ Fx).card ≤ 1 := by
        have hsub : (used c A z) \ Fx ⊆ tc c z := fun i hi =>
          (mem_union.mp (mem_sdiff.mp hi).1).resolve_right fun hp => (mem_sdiff.mp hi).2 (hpc_sub hp)
        have htc1 : (tc c z).card ≤ 1 := by have := card_image_le (s := ti (M := M) z) (f := c); rw [ti_card] at this; change (tc c z).card ≤ td M z at this; omega
        exact (card_le_card hsub).trans htc1
      refine ⟨hout1, fun T hT hzT i hi => ?_, fun w hw himg => ?_⟩
      · rcases mem_union.mp hi with ht | hp
        · obtain ⟨T', hzT', rfl⟩ := mem_tc.mp ht
          have hTeq : T' = T := by
            have := card_le_one.mp (le_of_eq htd1) T'.1 (mem_filter.mpr ⟨T'.2, hzT'⟩) T.1 (mem_filter.mpr ⟨T.2, hzT⟩)
            exact Subtype.ext this
          rw [hTeq]; exact (mem_filter.mp (mem_filter.mp hT).1).2
        · exact hpc_sub hp
      · obtain ⟨p, hpA, hp1⟩ := mem_image.mp himg
        have hpm : p ∈ P_out.filter (fun q => z ∈ q.1) := hai_eq ▸ mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩
        obtain ⟨_, y, hyY, z', _, hp1', _⟩ := hPout_struct p (mem_filter.mp hpm).1
        have hw_nY : w ∉ Y := fun h => (mem_sdiff.mp hw).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hw).1).2⟩)
        have hz_nY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨h, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)
        have hy_in : y ∈ ({z, w} : B) := by rw [← hp1, hp1']; simp
        rcases mem_insert.mp hy_in with h | h; exact hz_nY (h ▸ hyY); exact hw_nY (mem_singleton.mp h ▸ hyY)
    -- Also: sum of td M z over O_out ≥ td M x + ∑_{T ∈ TF_out} |T ∩ O_out|:
    have hsum_td_Oout : td M x + ∑ T ∈ TF_out, (T.1 ∩ O_out).card ≤ ∑ z ∈ O_out, td M z := by
      have h1 : ∑ z ∈ O_out, td M z = ∑ t ∈ Triples M, (t ∩ O_out).card := by
        simp only [td, card_filter]; rw [Finset.sum_comm]; exact sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext z; simp [and_comm]
      rw [h1]
      have hdj : Disjoint Tx (TF_out.image Subtype.val) := disjoint_left.mpr fun t h1' h2' => by
        obtain ⟨T, hT, rfl⟩ := mem_image.mp h2'; exact hTFout_nx T hT (mem_filter.mp h1').2
      have hsub : Tx ∪ TF_out.image Subtype.val ⊆ Triples M :=
        union_subset (fun t ht => (mem_sdiff.mp (mem_filter.mp ht).1).1) (fun t ht => by obtain ⟨T, _, rfl⟩ := mem_image.mp ht; exact T.2)
      have hle := sum_le_sum_of_subset (f := fun t => (t ∩ O_out).card) hsub
      have him : ∑ t ∈ TF_out.image Subtype.val, (t ∩ O_out).card = ∑ T ∈ TF_out, (T.1 ∩ O_out).card :=
        sum_image (fun a _ b _ h => Subtype.ext h)
      rw [sum_union hdj, him] at hle
      have hTx_lo : td M x ≤ ∑ t ∈ Tx, (t ∩ O_out).card := by
        calc td M x = ∑ _t ∈ Tx, 1 := by rw [sum_const, smul_eq_mul, mul_one, hTx_card]
          _ ≤ _ := sum_le_sum hTx_hit
      exact (Nat.add_le_add_right hTx_lo _).trans hle
    -- Now split on YO.card ∈ {0, 1, 2, 3}!
    have hYO_cases : YO.card = 0 ∨ YO.card = 1 ∨ YO.card = 2 ∨ YO.card = 3 := by omega
    rcases hYO_cases with hYO0 | hYO1 | hYO2 | hYO3
    · -- CASE kO = 0: |YO| = 0, |O_out| = 4, P_in = ∅, ∑ TF_in ≤ 12, every T ∈ TF_out has |T ∩ Y| ≤ 1 and |T ∩ O_out| ≥ 2!
      have hTFin12 := hF_in_bound.1 hYO0
      have hPin0 : P_in.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => by
        have := card_le_card (mem_filter.mp hp).2; rw [pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1, hYO0] at this; omega)
      have hTFout_pt (T : ↑(Triples M)) (hT : T ∈ TF_out) : (T.1 ∩ Y).card ≤ 1 ∧ 2 ≤ (T.1 ∩ O_out).card := by
        have hY_eq : Y = YF := (eq_of_subset_of_card_le inter_subset_left (by omega : Y.card ≤ YF.card)).symm
        have h1 := hout T.1 (mem_sdiff.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
        have hsub1 : T.1 ∩ Y ⊆ T.1 ∩ VF := by rw [hY_eq]; exact inter_subset_inter_left inter_subset_right
        have hO_eq : T.1 ∩ O_out = T.1 ∩ O := by
          ext w; simp only [O_out, mem_inter, mem_sdiff, mem_erase]
          exact ⟨fun ⟨h1', ⟨_, h2'⟩, _⟩ => ⟨h1', h2'⟩, fun ⟨h1', h2'⟩ =>
            ⟨h1', ⟨fun h => hTFout_nx T hT (h ▸ h1'), h2'⟩, fun h => by rw [card_eq_zero.mp hYO0] at h; exact notMem_empty w h⟩⟩
        rw [hO_eq]; exact ⟨(card_le_card hsub1).trans h1.1, h1.2⟩
      have hTFout_sum : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ TF_out.card := by
        calc _ ≤ ∑ _T ∈ TF_out, 1 := sum_le_sum fun T hT => (hTFout_pt T hT).1
          _ = TF_out.card := by simp
      have hTFout_Oout : 2 * TF_out.card ≤ ∑ T ∈ TF_out, (T.1 ∩ O_out).card := by
        calc 2 * TF_out.card = ∑ _T ∈ TF_out, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun T hT => (hTFout_pt T hT).2
      let Z3 := O_out.filter fun z => (P_out.filter fun p => z ∈ p.1).card = 3
      let Zrest := O_out.filter fun z => (P_out.filter fun p => z ∈ p.1).card ≠ 3
      have hZ_part : Z3.card + Zrest.card = 4 := by
        have := card_filter_add_card_filter_not (s := O_out) (p := fun z => (P_out.filter fun p => z ∈ p.1).card = 3)
        change Z3.card + Zrest.card = O_out.card at this; omega
      have hPout_le : ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card ≤ 8 + Z3.card := by
        rw [← sum_filter_add_sum_filter_not O_out (fun z => (P_out.filter fun p => z ∈ p.1).card = 3)]
        have h1 : ∑ z ∈ Z3, (P_out.filter fun p => z ∈ p.1).card = 3 * Z3.card := by
          calc _ = ∑ _z ∈ Z3, 3 := sum_congr rfl fun z hz => (mem_filter.mp hz).2
            _ = 3 * Z3.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ z ∈ Zrest, (P_out.filter fun p => z ∈ p.1).card ≤ 2 * Zrest.card := by
          calc _ ≤ ∑ _z ∈ Zrest, 2 := sum_le_sum fun z hz => by have := (hPz_props z (mem_filter.mp hz).1).1; have := (mem_filter.mp hz).2; omega
            _ = 2 * Zrest.card := by rw [sum_const, smul_eq_mul, mul_comm]
        change (∑ z ∈ Z3, _) + (∑ z ∈ Zrest, _) ≤ _; omega
      -- Helper: for any z ∈ Z3 with unique triple tz, |univ \ (nb(Pairs M) z ∪ tz)| = 1, AND {x, z} ∉ Pairs M!
      have hz3_miss (z : V) (hz : z ∈ Z3) :
          ∃ tz ∈ Triples M, z ∈ tz ∧ (∀ t ∈ Triples M, z ∈ t → t = tz) ∧
            ((univ : B) \ (nb (Pairs M) z ∪ tz)).card = 1 ∧ ({z, x} : B) ∉ Pairs M := by
        have hzO := (mem_filter.mp hz).1; have h3 := (mem_filter.mp hz).2
        obtain ⟨_, _, _, h3'⟩ := (hPz_props z hzO).2 (card_pos.mp (by omega))
        obtain ⟨htd1, hac3, _, hpd8⟩ := h3' h3
        obtain ⟨tz, htz_eq⟩ := card_eq_one.mp htd1
        have htz_m : tz ∈ (Triples M).filter (z ∈ ·) := by rw [htz_eq]; simp
        have htzT := (mem_filter.mp htz_m).1; have hztz := (mem_filter.mp htz_m).2
        have huniq : ∀ t ∈ Triples M, z ∈ t → t = tz := fun t ht hzt =>
          mem_singleton.mp (htz_eq ▸ mem_filter.mpr ⟨ht, hzt⟩)
        have hdj : Disjoint (nb (Pairs M) z) tz := disjoint_left.mpr fun w hw1 hw2 => by
          have hp := mem_nb.mp hw1
          have hne : ({z, w} : B) ≠ tz := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC tz htzT; rw [h] at c1; omega
          have hsub : ({z, w} : B) ⊆ ({z, w} : B) ∩ tz := by simp [hztz, hw2]
          have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hp).1) tz (Core.subset hC (mem_filter.mp htzT).1) hne)
          rw [card_pair (mem_pair_ne hp)] at hc'; omega
        have hmiss1 : ((univ : B) \ (nb (Pairs M) z ∪ tz)).card = 1 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdj,
              nb_card (E := Pairs M) (fun _ => pair2) z, h3_triples hC tz htzT]
          change 12 - (pd M z + 3) = 1; omega
        have hnot_zx : ({z, x} : B) ∉ Pairs M := fun hP => by
          by_cases hrem : ({z, x} : B) ∈ remaining M A
          · exact (mem_sdiff.mp hzO).2 (mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact hrem), (mem_erase.mp (mem_sdiff.mp hzO).1).2⟩)
          · have himg : ({z, x} : B) ∈ A.image Prod.fst := by by_contra h; exact hrem (mem_sdiff.mpr ⟨hP, h⟩)
            obtain ⟨p, hpA, hp1⟩ := mem_image.mp himg
            have hai_eq : ai A z = P_out.filter (fun q => z ∈ q.1) := (eq_of_subset_of_card_le
              (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1, (mem_filter.mp hq).2⟩)
              (by rw [h3]; exact le_of_eq hac3)).symm
            have hpm : p ∈ P_out.filter (fun q => z ∈ q.1) := hai_eq ▸ mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩
            obtain ⟨_, y, hyY, _, _, hp1', _⟩ := hPout_struct p (mem_filter.mp hpm).1
            have hy_in : y ∈ ({z, x} : B) := by rw [← hp1, hp1']; simp
            rcases mem_insert.mp hy_in with h | h
            · exact (mem_sdiff.mp hzO).2 (mem_inter.mpr ⟨h ▸ hyY, (mem_erase.mp (mem_sdiff.mp hzO).1).2⟩)
            · exact hxY (mem_singleton.mp h ▸ hyY)
        exact ⟨tz, htzT, hztz, huniq, hmiss1, hnot_zx⟩
      -- Any z1, z2 ∈ Z3 with z1 ≠ z2 cannot have {z1, z2} ∈ Pairs M!
      have hZ3_no_pair (z1 z2 : V) (h1 : z1 ∈ Z3) (h2 : z2 ∈ Z3) : ({z1, z2} : B) ∉ Pairs M := fun hpair => by
        have hnotA := (hz3_used z1 (mem_filter.mp h1).1 (mem_filter.mp h1).2).2.2 z2 (mem_filter.mp h2).1
        have hcov := no_add hA hm hcard hpair hnotA
        have hsub : (univ : Finset I) \ Fx ⊆ ((used c A z1) \ Fx) ∪ ((used c A z2) \ Fx) := fun i hi => by
          rcases mem_union.mp (hcov.symm ▸ mem_univ i) with h1' | h2'
          · exact mem_union_left _ (mem_sdiff.mpr ⟨h1', (mem_sdiff.mp hi).2⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h2', (mem_sdiff.mp hi).2⟩)
        have hc' := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hFx4] at hc'
        have ho1 := (hz3_used z1 (mem_filter.mp h1).1 (mem_filter.mp h1).2).1
        have ho2 := (hz3_used z2 (mem_filter.mp h2).1 (mem_filter.mp h2).2).1
        omega
      -- Every z ∈ O_out with |P_out(z)| ≥ 1 has td z ≤ 2; if all z ∈ Zrest have |P_out(z)| = 2, then ∑_{O_out} td ≤ 8 - Z3.card!
      by_cases hZ3_ge3 : 3 ≤ Z3.card
      · -- For any z ∈ Z3 with unique triple tz: Z3 \ tz ⊆ univ \ (nb(Pairs M) z ∪ tz) (card 1)!
        -- Hence Z3 ⊆ tz (size 3) for ALL z ∈ Z3 (if ∃ z3 ∈ Z3 \ tz1, then tz3 ≠ tz1 misses ≥ 2 vertices of Z3 ∩ tz1)!
        obtain ⟨z1, hz1Z3⟩ := card_pos.mp (by omega : 0 < Z3.card)
        obtain ⟨t0, ht0T, hz1t0, huniq1, hmiss1, _⟩ := hz3_miss z1 hz1Z3
        have hZ3_miss_le1 (z : V) (hz : z ∈ Z3) (tz : B) (hmiss : ((univ : B) \ (nb (Pairs M) z ∪ tz)).card = 1) :
            (Z3 \ tz).card ≤ 1 := by
          have hsub : Z3 \ tz ⊆ (univ : B) \ (nb (Pairs M) z ∪ tz) := fun w hw =>
            mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim (fun hnb => hZ3_no_pair z w hz (mem_sdiff.mp hw).1 (mem_nb.mp hnb)) (mem_sdiff.mp hw).2⟩
          exact (card_le_card hsub).trans (le_of_eq hmiss)
        have hZ3_sub_t0 : Z3 ⊆ t0 := by
          by_contra hnot
          obtain ⟨z3, hz3_diff⟩ := card_pos.mp (by
            have h := card_sdiff_add_card_inter Z3 t0
            have hne : Z3 ∩ t0 ≠ Z3 := fun h' => hnot (h' ▸ inter_subset_right)
            have hlt : (Z3 ∩ t0).card < Z3.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, hne⟩)
            omega : 0 < (Z3 \ t0).card)
          have hz3Z3 := (mem_sdiff.mp hz3_diff).1; have hz3_nt0 := (mem_sdiff.mp hz3_diff).2
          obtain ⟨t3, ht3T, hz3t3, _, hmiss3, _⟩ := hz3_miss z3 hz3Z3
          have hge2 : 2 ≤ (Z3 ∩ t0).card := by
            have := card_sdiff_add_card_inter Z3 t0; have := hZ3_miss_le1 z1 hz1Z3 t0 hmiss1; omega
          have hsub : Z3 ∩ t0 ⊆ Z3 \ t3 := fun w hw => by
            have hwZ3 := (mem_inter.mp hw).1; have hwt0 := (mem_inter.mp hw).2
            refine mem_sdiff.mpr ⟨hwZ3, fun hwt3 => ?_⟩
            obtain ⟨_, _, _, huniqw, _, _⟩ := hz3_miss w hwZ3
            have hteq : t3 = t0 := (huniqw t3 ht3T hwt3).trans (huniqw t0 ht0T hwt0).symm
            exact hz3_nt0 (hteq ▸ hz3t3)
          have h2le1 := (hge2.trans (card_le_card hsub)).trans (hZ3_miss_le1 z3 hz3Z3 t3 hmiss3); omega
        have hZ3_eq3 : Z3.card = 3 := by have := (card_le_card hZ3_sub_t0).trans (le_of_eq (h3_triples hC t0 ht0T)); omega
        have ht0_eq : t0 = Z3 := (eq_of_subset_of_card_le hZ3_sub_t0 (by rw [h3_triples hC t0 ht0T, hZ3_eq3])).symm
        -- Every T ∈ TF_out has (T.1 ∩ Y).card = 0 (since |T.1 ∩ O_out| ≥ 2 forces T.1 to meet Z3, hence T.1 = t0 = Z3 ⊆ O_out)!
        have hTFout0 : ∑ T ∈ TF_out, (T.1 ∩ Y).card = 0 := sum_eq_zero fun T hT => by
          have hTeq : T.1 = t0 := by
            by_contra hne
            have hdj : Disjoint T.1 Z3 := disjoint_left.mpr fun w hwt hwZ3 => by
              obtain ⟨_, _, _, huniqw, _, _⟩ := hz3_miss w hwZ3
              exact hne ((huniqw T.1 T.2 hwt).trans (huniqw t0 ht0T (hZ3_sub_t0 hwZ3)).symm)
            have hsub : T.1 ∩ O_out ⊆ O_out \ Z3 := fun w hw =>
              mem_sdiff.mpr ⟨(mem_inter.mp hw).2, fun hwZ => disjoint_left.mp hdj (mem_inter.mp hw).1 hwZ⟩
            have hc' := card_le_card hsub; rw [card_sdiff_of_subset (filter_subset _ _), hZ3_eq3] at hc'
            have := (hTFout_pt T hT).2; omega
          apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro w hw
          have hwO : w ∈ O_out := (filter_subset _ _) (ht0_eq ▸ hTeq ▸ (mem_inter.mp hw).1)
          exact (mem_sdiff.mp hwO).2 (mem_inter.mpr ⟨(mem_inter.mp hw).2, (mem_erase.mp (mem_sdiff.mp hwO).1).2⟩)
        omega
      · -- Z3.card ≤ 2!
        have hZ3_le2 : Z3.card ≤ 2 := by omega
        -- If any z ∈ Zrest has |P_out(z)| ≤ 1, then |P_out| ≤ 7 + Z3.card; check!
        -- Better: split directly on ∑_{O_out} |P_out(z)| ≤ 8 + Z3.card AND ∑_{O_out} td(z)!
        have hall_pos : ∀ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).Nonempty := by
          intro z hz; by_contra hempty
          have hz0 : (P_out.filter fun p => z ∈ p.1).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hempty, card_empty]
          have hz_rest : z ∈ Zrest := mem_filter.mpr ⟨hz, by omega⟩
          have hP_le : ∑ w ∈ O_out, (P_out.filter fun p => w ∈ p.1).card ≤ 6 + Z3.card := by
            rw [← sum_filter_add_sum_filter_not O_out (fun w => (P_out.filter fun p => w ∈ p.1).card = 3)]
            have h1 : ∑ w ∈ Z3, (P_out.filter fun p => w ∈ p.1).card = 3 * Z3.card := by
              calc _ = ∑ _w ∈ Z3, 3 := sum_congr rfl fun w hw => (mem_filter.mp hw).2
                _ = 3 * Z3.card := by rw [sum_const, smul_eq_mul, mul_comm]
            have h2 : ∑ w ∈ Zrest, (P_out.filter fun p => w ∈ p.1).card ≤ 2 * (Zrest.card - 1) := by
              rw [← add_sum_erase Zrest _ hz_rest, hz0, zero_add]
              calc _ ≤ ∑ _w ∈ Zrest.erase z, 2 := sum_le_sum fun w hw => by have := (hPz_props w (mem_filter.mp (mem_erase.mp hw).2).1).1; have := (mem_filter.mp (mem_erase.mp hw).2).2; omega
                _ = 2 * (Zrest.erase z).card := by rw [sum_const, smul_eq_mul, mul_comm]
                _ = 2 * (Zrest.card - 1) := by rw [card_erase_of_mem hz_rest]
            change (∑ w ∈ Z3, _) + (∑ w ∈ Zrest, _) ≤ _; omega
          -- Check: 12 + TF_out (≤ 4) + (6 + Z3 ≤ 8) = 24 only when Z3 = 2, TF_out = 4, which contradicts 2*TF_out + 1 ≤ ∑ td (only 3 vertices with |P|≥1 => wait z could have td = 4!)
          -- Wait: if z has td ≤ 4 and Z3 = 2 (each td = 1), Zrest.erase z has 1 vertex (td ≤ 2), then ∑ td ≤ 1+1+2+4 = 8 < 9 (when TF_out = 4)!
          have htd_z : td M z ≤ 4 := by
            -- Every triple of z in Triples M \ F meets O \ {z} in ≥ 1 vertex, and O \ {z} has size 4!
            have hsub : ((Triples M).filter (z ∈ ·)).biUnion (fun t => (t ∩ O).erase z) ⊆ O.erase z := biUnion_subset.mpr fun t _ w hw =>
              mem_erase.mpr ⟨(mem_erase.mp hw).1, (mem_inter.mp (mem_erase.mp hw).2).2⟩
            have hdj : (((Triples M).filter (z ∈ ·) : S) : Set B).PairwiseDisjoint fun t => (t ∩ O).erase z := by
              intro t1 h1 t2 h2 h12'; rw [Function.onFun, disjoint_left]; intro w hw1 hw2
              have hsub2 : ({z, w} : B) ⊆ t1 ∩ t2 := by
                simp [insert_subset_iff, (mem_filter.mp h1).2, (mem_filter.mp h2).2, (mem_inter.mp (mem_erase.mp hw1).2).1, (mem_inter.mp (mem_erase.mp hw2).2).1]
              have hc' := (card_le_card hsub2).trans (hlin_triples hC t1 (mem_filter.mp h1).1 t2 (mem_filter.mp h2).1 h12')
              rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
            have hc' := card_le_card hsub; rw [card_biUnion hdj, card_erase_of_mem (mem_erase.mp (mem_sdiff.mp hz).1).2, hO5] at hc'
            have hge : td M z ≤ ∑ t ∈ (Triples M).filter (z ∈ ·), ((t ∩ O).erase z).card := by
              calc td M z = ∑ _t ∈ (Triples M).filter (z ∈ ·), 1 := by simp [td]
                _ ≤ _ := sum_le_sum fun t ht => by
                    have htnF : t ∉ F := fun hf => (mem_sdiff.mp (mem_erase.mp (mem_sdiff.mp hz).1).2).2 (mem_biUnion.mpr ⟨t, hf, (mem_filter.mp ht).2⟩)
                    have := (hout t (mem_sdiff.mpr ⟨(mem_filter.mp ht).1, htnF⟩)).2
                    rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp ht).2, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)]; omega
            omega
          by_cases hTF4 : TF_out.card = 4
          · -- Must have Z3 = 2, Zrest = {z, w0}, w0 has |P_out(w0)| = 2 (so td w0 ≤ 2), td z = 4 => ∑ td ≤ 8 < 9!
            have hZ3_2 : Z3.card = 2 := by omega
            have hsum_td : ∑ w ∈ O_out, td M w ≤ 8 := by
              rw [← sum_filter_add_sum_filter_not O_out (fun w => (P_out.filter fun p => w ∈ p.1).card = 3)]
              have h1 : ∑ w ∈ Z3, td M w = 2 := by
                calc _ = ∑ _w ∈ Z3, 1 := sum_congr rfl fun w hw => ((hPz_props w (mem_filter.mp hw).1).2 (card_pos.mp (by rw [(mem_filter.mp hw).2]; decide))).2.2.2 (mem_filter.mp hw).2 |>.1
                  _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hZ3_2]
              have h2 : ∑ w ∈ Zrest, td M w ≤ 6 := by
                rw [← add_sum_erase Zrest _ hz_rest]
                have h3 : ∑ w ∈ Zrest.erase z, td M w ≤ 2 := by
                  obtain ⟨w0, hw0_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hz_rest]; omega : (Zrest.erase z).card = 1)
                  rw [hw0_eq, sum_singleton]
                  have hw0_m : w0 ∈ Zrest.erase z := by rw [hw0_eq]; simp
                  have hw0_pos : (P_out.filter fun p => w0 ∈ p.1).Nonempty := by
                    by_contra hne0
                    have hw00 : (P_out.filter fun p => w0 ∈ p.1).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hne0, card_empty]
                    have hsum_Z : ∑ w ∈ O_out, (P_out.filter fun p => w ∈ p.1).card = 6 := by
                      rw [← sum_filter_add_sum_filter_not O_out (fun w => (P_out.filter fun p => w ∈ p.1).card = 3)]
                      have ha : ∑ w ∈ Z3, (P_out.filter fun p => w ∈ p.1).card = 6 := by
                        calc _ = ∑ _w ∈ Z3, 3 := sum_congr rfl fun w hw => (mem_filter.mp hw).2
                          _ = 6 := by rw [sum_const, smul_eq_mul, hZ3_2]
                      have hb : ∑ w ∈ Zrest, (P_out.filter fun p => w ∈ p.1).card = 0 := by
                        rw [← add_sum_erase Zrest _ hz_rest, hw0_eq, sum_singleton, hz0, hw00]
                      change (∑ w ∈ Z3, _) + (∑ w ∈ Zrest, _) = 6; omega
                    omega
                  have := ((hPz_props w0 (mem_filter.mp (mem_erase.mp hw0_m).2).1).2 hw0_pos).2.2.1; have := card_pos.mpr hw0_pos; omega
                omega
              change (∑ w ∈ Z3, _) + (∑ w ∈ Zrest, _) ≤ 8; omega
            omega
          · omega
        -- Now EVERY z ∈ O_out has |P_out(z)| ≥ 1, so td z ≤ 2 (and td z = 1 for z ∈ Z3), hence ∑_{O_out} td ≤ 8 - Z3.card!
        have hsum_td_le : ∑ z ∈ O_out, td M z ≤ 8 - Z3.card := by
          rw [← sum_filter_add_sum_filter_not O_out (fun z => (P_out.filter fun p => z ∈ p.1).card = 3)]
          have h1 : ∑ z ∈ Z3, td M z = Z3.card := by
            calc _ = ∑ _z ∈ Z3, 1 := sum_congr rfl fun z hz => ((hPz_props z (mem_filter.mp hz).1).2 (hall_pos z (mem_filter.mp hz).1)).2.2.2 (mem_filter.mp hz).2 |>.1
              _ = Z3.card := by simp
          have h2 : ∑ z ∈ Zrest, td M z ≤ 2 * Zrest.card := by
            calc _ ≤ ∑ _z ∈ Zrest, 2 := sum_le_sum fun z hz => by have := ((hPz_props z (mem_filter.mp hz).1).2 (hall_pos z (mem_filter.mp hz).1)).2.2.1; have := card_pos.mpr (hall_pos z (mem_filter.mp hz).1); omega
              _ = 2 * Zrest.card := by rw [sum_const, smul_eq_mul, mul_comm]
          change (∑ z ∈ Z3, _) + (∑ z ∈ Zrest, _) ≤ _; omega
        -- Split Z3.card ∈ {0, 1, 2}!
        have hZ3_012 : Z3.card = 0 ∨ Z3.card = 1 ∨ Z3.card = 2 := by omega
        rcases hZ3_012 with hZ3_0 | hZ3_1 | hZ3_2
        · -- Z3 = 0: |P_out| ≤ 8, ∑ td ≤ 8 => 2*TF_out + 1 ≤ 8 => TF_out ≤ 3 => 12 + 3 + 8 = 23 < 24!
          omega
        · -- Z3 = 1: |P_out| = 9 (exact!), TF_out = 3, ∑ td = 7, z1 ∈ Z3 has td = 1, all z ∈ Zrest have |P_out(z)| = 2 = ac z, td z = 2!
          have hTF3 : TF_out.card = 3 := by omega
          have hPout9 : ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card = 9 := by omega
          obtain ⟨z1, hz1_eq⟩ := card_eq_one.mp hZ3_1
          have hz1_Z3 : z1 ∈ Z3 := by rw [hz1_eq]; simp
          have hz1O : z1 ∈ O_out := (mem_filter.mp hz1_Z3).1
          have htd_z1 : td M z1 = 1 := ((hPz_props z1 hz1O).2 (hall_pos z1 hz1O)).2.2.2 (mem_filter.mp hz1_Z3).2 |>.1
          -- Every z ∈ Zrest has |P_out(z)| = 2 = ac z and td z = 2!
          have hZrest_eq : Zrest = O_out.erase z1 := by
            ext w; simp only [Zrest, mem_filter, mem_erase]
            exact ⟨fun ⟨hw, hne3⟩ => ⟨fun h => hne3 (by rw [h]; exact (mem_filter.mp hz1_Z3).2), hw⟩,
                   fun ⟨hne, hw⟩ => ⟨hw, fun h3 => hne (mem_singleton.mp (hz1_eq ▸ mem_filter.mpr ⟨hw, h3⟩))⟩⟩
          have hZrest_exact (w : V) (hw : w ∈ Zrest) : (P_out.filter fun p => w ∈ p.1).card = 2 ∧ ac A w = 2 ∧ td M w = 2 := by
            have hwO := (mem_filter.mp hw).1
            have hle2 : (P_out.filter fun p => w ∈ p.1).card ≤ 2 := by have := (hPz_props w hwO).1; have := (mem_filter.mp hw).2; omega
            have heq2 : (P_out.filter fun p => w ∈ p.1).card = 2 := by
              by_contra hne2
              have hsum_lt : ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card < 9 := by
                rw [← add_sum_erase O_out _ hz1O, (mem_filter.mp hz1_Z3).2, ← hZrest_eq, ← add_sum_erase Zrest _ hw]
                have hrest : ∑ z ∈ Zrest.erase w, (P_out.filter fun p => z ∈ p.1).card ≤ 4 := by
                  calc _ ≤ ∑ _z ∈ Zrest.erase w, 2 := sum_le_sum fun z hz => by have := (hPz_props z (mem_filter.mp (mem_erase.mp hz).2).1).1; have := (mem_filter.mp (mem_erase.mp hz).2).2; omega
                    _ = 4 := by rw [sum_const, smul_eq_mul, mul_comm, card_erase_of_mem hw]; omega
                omega
              omega
            have htd2 : td M w = 2 := by
              have hle : td M w ≤ 2 := by have := ((hPz_props w hwO).2 (hall_pos w hwO)).2.2.1; have := card_pos.mpr (hall_pos w hwO); omega
              by_contra hne2
              have hsum_td_lt : ∑ z ∈ O_out, td M z < 7 := by
                rw [← add_sum_erase O_out _ hz1O, htd_z1, ← hZrest_eq, ← add_sum_erase Zrest _ hw]
                have hrest : ∑ z ∈ Zrest.erase w, td M z ≤ 4 := by
                  calc _ ≤ ∑ _z ∈ Zrest.erase w, 2 := sum_le_sum fun z hz => by have := ((hPz_props z (mem_filter.mp (mem_erase.mp hz).2).1).2 (hall_pos z (mem_filter.mp (mem_erase.mp hz).2).1)).2.2.1; have := card_pos.mpr (hall_pos z (mem_filter.mp (mem_erase.mp hz).2).1); omega
                    _ = 4 := by rw [sum_const, smul_eq_mul, mul_comm, card_erase_of_mem hw]; omega
                omega
              omega
            have := ((hPz_props w hwO).2 (hall_pos w hwO)).1; have := ((hPz_props w hwO).2 (hall_pos w hwO)).2.1
            have := rd_add_ac hA w; have := d_bound hC w
            exact ⟨heq2, by omega, htd2⟩
          -- By hz3_miss, ∃ z2 ∈ Zrest with {z1, z2} ∈ Pairs M (hence ∈ remaining M A)!
          obtain ⟨tz1, htz1T, hz1_tz1, _, hmiss1, hnot_z1x⟩ := hz3_miss z1 hz1_Z3
          have hex_z2 : ∃ z2 ∈ Zrest, ({z1, z2} : B) ∈ Pairs M := by
            by_cases hx_tz1 : x ∈ tz1
            · -- |tz1 ∩ Zrest| ≤ 1 (since x, z1 ∈ tz1 and x, z1 ∉ Zrest), so |Zrest \ tz1| ≥ 2 > 1 = |missing|!
              have hle1 : (tz1 ∩ Zrest).card ≤ 1 := by
                have hsub : tz1 ∩ Zrest ⊆ (tz1.erase z1).erase x := fun w hw =>
                  mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hw).2).1).1).1,
                    mem_erase.mpr ⟨fun h => (mem_filter.mp (mem_inter.mp hw).2).2 (h ▸ (mem_filter.mp hz1_Z3).2), (mem_inter.mp hw).1⟩⟩
                have hne : x ≠ z1 := (mem_erase.mp (mem_sdiff.mp hz1O).1).1.symm
                have hc' := card_le_card hsub
                rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hx_tz1⟩), card_erase_of_mem hz1_tz1, h3_triples hC tz1 htz1T] at hc'; exact hc'
              have hge2 : 2 ≤ (Zrest \ tz1).card := by
                have := card_sdiff_add_card_inter Zrest tz1; rw [inter_comm] at this; omega
              obtain ⟨z2, hz2m⟩ := card_pos.mp (by
                have hsub : (Zrest \ tz1) \ ((univ : B) \ (nb (Pairs M) z1 ∪ tz1)) ⊆ Zrest \ tz1 := sdiff_subset
                have := card_sdiff_add_card_inter (Zrest \ tz1) ((univ : B) \ (nb (Pairs M) z1 ∪ tz1))
                have hle : ((Zrest \ tz1) ∩ ((univ : B) \ (nb (Pairs M) z1 ∪ tz1))).card ≤ 1 := (card_le_card inter_subset_right).trans (le_of_eq hmiss1)
                omega : 0 < ((Zrest \ tz1) \ ((univ : B) \ (nb (Pairs M) z1 ∪ tz1))).card)
              have hz2Zr := (mem_sdiff.mp (mem_sdiff.mp hz2m).1).1; have hz2_nt := (mem_sdiff.mp (mem_sdiff.mp hz2m).1).2
              have hz2_nmiss := (mem_sdiff.mp hz2m).2
              have hz2_nb : z2 ∈ nb (Pairs M) z1 := by
                by_contra hn; exact hz2_nmiss (mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim hn hz2_nt⟩)
              exact ⟨z2, hz2Zr, mem_nb.mp hz2_nb⟩
            · -- x ∉ tz1 => {x} = univ \ (nb(Pairs M) z1 ∪ tz1), so ANY z2 ∈ Zrest \ tz1 (≥ 1) has {z1, z2} ∈ Pairs M!
              have hmiss_eq : (univ : B) \ (nb (Pairs M) z1 ∪ tz1) = {x} := (eq_of_subset_of_card_le
                (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim (fun hnb => hnot_z1x (mem_nb.mp hnb)) hx_tz1⟩))
                (by rw [card_singleton, hmiss1])).symm
              have hle2 : (tz1 ∩ Zrest).card ≤ 2 := by
                have hsub : tz1 ∩ Zrest ⊆ tz1.erase z1 := fun w hw =>
                  mem_erase.mpr ⟨fun h => (mem_filter.mp (mem_inter.mp hw).2).2 (h ▸ (mem_filter.mp hz1_Z3).2), (mem_inter.mp hw).1⟩
                have hc' := card_le_card hsub; rw [card_erase_of_mem hz1_tz1, h3_triples hC tz1 htz1T] at hc'; exact hc'
              obtain ⟨z2, hz2m⟩ := card_pos.mp (by have := card_sdiff_add_card_inter Zrest tz1; rw [inter_comm] at this; omega : 0 < (Zrest \ tz1).card)
              have hz2Zr := (mem_sdiff.mp hz2m).1; have hz2_nt := (mem_sdiff.mp hz2m).2
              have hz2_nx : z2 ≠ x := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hz2Zr).1).1).1
              have hz2_nb : z2 ∈ nb (Pairs M) z1 := by
                by_contra hn
                have hm : z2 ∈ (univ : B) \ (nb (Pairs M) z1 ∪ tz1) := mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim hn hz2_nt⟩
                rw [hmiss_eq] at hm; exact hz2_nx (mem_singleton.mp hm)
              exact ⟨z2, hz2Zr, mem_nb.mp hz2_nb⟩
          obtain ⟨z2, hz2_Zr, hz12_pair⟩ := hex_z2
          have hz2O := (mem_filter.mp hz2_Zr).1
          have hz12_rem : ({z1, z2} : B) ∈ remaining M A :=
            mem_sdiff.mpr ⟨hz12_pair, (hz3_used z1 hz1O (mem_filter.mp hz1_Z3).2).2.2 z2 hz2O⟩
          -- If z1 ∈ T ∈ TF_out, then used z1 ⊆ Fx, while |(used z2) \ Fx| ≤ td z2 = 2 => |(used z1 ∪ used z2) \ Fx| ≤ 2 < 3, contradicting no_add!
          have hz2_out_le (hsub_tc : ∀ T : ↑(Triples M), z2 ∈ T.1 → c T ∈ Fx → True) : ((used c A z2) \ Fx).card ≤ 2 := by
            obtain ⟨hP2, hac2, htd2⟩ := hZrest_exact z2 hz2_Zr
            have hai_eq : ai A z2 = P_out.filter (fun p => z2 ∈ p.1) := (eq_of_subset_of_card_le
              (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩) (by rw [hP2]; exact le_of_eq hac2)).symm
            have hsub : (used c A z2) \ Fx ⊆ tc c z2 := fun i hi => (mem_union.mp (mem_sdiff.mp hi).1).resolve_right fun hp => by
              obtain ⟨p, hpA, hz2p, rfl⟩ := mem_pc.mp hp
              have hpm : p ∈ P_out.filter (fun q => z2 ∈ q.1) := hai_eq ▸ mem_filter.mpr ⟨hpA, hz2p⟩
              exact (mem_sdiff.mp hi).2 (mem_filter.mp (mem_filter.mp (mem_filter.mp hpm).1).1).2.1
            have htc2 : (tc c z2).card ≤ 2 := by have := card_image_le (s := ti (M := M) z2) (f := c); rw [ti_card] at this; change (tc c z2).card ≤ td M z2 at this; omega
            exact (card_le_card hsub).trans htc2
          have hz1_no_TFout : ∀ T ∈ TF_out, z1 ∉ T.1 := fun T hT hz1T => by
            have hz1_Fx := (hz3_used z1 hz1O (mem_filter.mp hz1_Z3).2).2.1 T hT hz1T
            have hcov := no_add hA hm hcard (mem_sdiff.mp hz12_rem).1 (mem_sdiff.mp hz12_rem).2
            have hsub : (univ : Finset I) \ Fx ⊆ (used c A z2) \ Fx := fun i hi =>
              mem_sdiff.mpr ⟨(mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_left (fun h => (mem_sdiff.mp hi).2 (hz1_Fx h)), (mem_sdiff.mp hi).2⟩
            have hc' := (card_le_card hsub).trans (hz2_out_le (fun _ _ _ => trivial))
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hFx4] at hc'; omega
          -- Since z1 ∉ T for all T ∈ TF_out, ALL 3 triples of TF_out have T ∩ O_out ⊆ Zrest (size 3), so ∑_{z ∈ Zrest} td_{TF_out}(z) ≥ 6 = ∑_{z ∈ Zrest} td(z)!
          -- Hence EVERY triple through z2 lies in TF_out, so used z2 ⊆ Fx!
          have hz2_all_TFout : ∀ T : ↑(Triples M), z2 ∈ T.1 → c T ∈ Fx := by
            have hsum_Zr : 6 ≤ ∑ z ∈ Zrest, (TF_out.filter fun T => z ∈ T.1).card := by
              have hsw : ∑ z ∈ Zrest, (TF_out.filter fun T => z ∈ T.1).card = ∑ T ∈ TF_out, (T.1 ∩ Zrest).card := by
                simp only [card_filter]; rw [Finset.sum_comm]; exact sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext z; simp [and_comm]
              rw [hsw]; calc 6 = 2 * TF_out.card := by omega
                _ = ∑ _T ∈ TF_out, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ _ := sum_le_sum fun T hT => by
                    have heq : T.1 ∩ Zrest = T.1 ∩ O_out := by
                      ext w; rw [hZrest_eq]; simp only [mem_inter, mem_erase]
                      exact ⟨fun ⟨h1', _, h2'⟩ => ⟨h1', h2'⟩, fun ⟨h1', h2'⟩ => ⟨h1', fun h => hz1_no_TFout T hT (h ▸ h1'), h2'⟩⟩
                    rw [heq]; exact (hTFout_pt T hT).2
            have hle_td (z : V) (hz : z ∈ Zrest) : (TF_out.filter fun T => z ∈ T.1).card ≤ 2 := by
              have hsub : (TF_out.filter fun T => z ∈ T.1).image Subtype.val ⊆ (Triples M).filter (z ∈ ·) := fun t ht => by
                obtain ⟨T, hT, rfl⟩ := mem_image.mp ht; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
              have hc' := card_le_card hsub; rw [card_image_of_injective _ Subtype.val_injective] at hc'
              change _ ≤ td M z at hc'; have := (hZrest_exact z hz).2.2; omega
            have hz2_eq2 : (TF_out.filter fun T => z2 ∈ T.1).card = 2 := by
              by_contra hne2
              have hlt : ∑ z ∈ Zrest, (TF_out.filter fun T => z ∈ T.1).card < 6 := by
                rw [← add_sum_erase Zrest _ hz2_Zr]
                have hrest : ∑ z ∈ Zrest.erase z2, (TF_out.filter fun T => z ∈ T.1).card ≤ 4 := by
                  calc _ ≤ ∑ _z ∈ Zrest.erase z2, 2 := sum_le_sum fun z hz => hle_td z (mem_erase.mp hz).2
                    _ = 4 := by rw [sum_const, smul_eq_mul, mul_comm, card_erase_of_mem hz2_Zr]; omega
                have := hle_td z2 hz2_Zr; omega
              omega
            have hsub_eq : (TF_out.filter fun T => z2 ∈ T.1).image Subtype.val = (Triples M).filter (z2 ∈ ·) :=
              eq_of_subset_of_card_le (fun t ht => by obtain ⟨T, hT, rfl⟩ := mem_image.mp ht; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
                (by rw [card_image_of_injective _ Subtype.val_injective, hz2_eq2]; change td M z2 ≤ 2; exact le_of_eq (hZrest_exact z2 hz2_Zr).2.2)
            intro T hz2T
            obtain ⟨T', hT', hval⟩ := mem_image.mp (hsub_eq.symm ▸ mem_filter.mpr ⟨T.2, hz2T⟩)
            have hTeq : T' = T := Subtype.ext hval
            exact hTeq ▸ (mem_filter.mp (mem_filter.mp (mem_filter.mp hT').1).1).2
          -- Therefore used c A z2 ⊆ Fx, contradicting no_add on {z1, z2} (since |(used z1) \ Fx| ≤ 1)!
          have hz2_Fx : used c A z2 ⊆ Fx := fun i hi => by
            rcases mem_union.mp hi with ht | hp
            · obtain ⟨T, hz2T, rfl⟩ := mem_tc.mp ht; exact hz2_all_TFout T hz2T
            · obtain ⟨hP2, hac2, _⟩ := hZrest_exact z2 hz2_Zr
              have hai_eq : ai A z2 = P_out.filter (fun p => z2 ∈ p.1) := (eq_of_subset_of_card_le
                (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩) (by rw [hP2]; exact le_of_eq hac2)).symm
              obtain ⟨p, hpA, hz2p, rfl⟩ := mem_pc.mp hp
              have hpm : p ∈ P_out.filter (fun q => z2 ∈ q.1) := hai_eq ▸ mem_filter.mpr ⟨hpA, hz2p⟩
              exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hpm).1).1).2.1
          have hcov := no_add hA hm hcard (mem_sdiff.mp hz12_rem).1 (mem_sdiff.mp hz12_rem).2
          have hsub : (univ : Finset I) \ Fx ⊆ (used c A z1) \ Fx := fun i hi =>
            mem_sdiff.mpr ⟨(mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_right (fun h => (mem_sdiff.mp hi).2 (hz2_Fx h)), (mem_sdiff.mp hi).2⟩
          have hc' := (card_le_card hsub).trans (hz3_used z1 hz1O (mem_filter.mp hz1_Z3).2).1
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hFx4] at hc'; omega
        · -- Z3 = 2: |P_out| = 10, TF_out = 2, ∑ td = 6!
          have hTF2 : TF_out.card = 2 := by omega
          have hPout10 : ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card = 10 := by omega
          obtain ⟨z1, z2, hz12, hZ3_eq⟩ := card_eq_two.mp hZ3_2
          have hz1_Z3 : z1 ∈ Z3 := by rw [hZ3_eq]; simp
          have hz2_Z3 : z2 ∈ Z3 := by rw [hZ3_eq]; simp
          have hz1O := (mem_filter.mp hz1_Z3).1; have hz2O := (mem_filter.mp hz2_Z3).1
          have htd_z1 : td M z1 = 1 := ((hPz_props z1 hz1O).2 (hall_pos z1 hz1O)).2.2.2 (mem_filter.mp hz1_Z3).2 |>.1
          have htd_z2 : td M z2 = 1 := ((hPz_props z2 hz2O).2 (hall_pos z2 hz2O)).2.2.2 (mem_filter.mp hz2_Z3).2 |>.1
          obtain ⟨tz1, htz1T, hz1_tz1, huniq1, hmiss1, hnot_z1x⟩ := hz3_miss z1 hz1_Z3
          obtain ⟨tz2, htz2T, hz2_tz2, huniq2, hmiss2, hnot_z2x⟩ := hz3_miss z2 hz2_Z3
          -- Zrest has 2 vertices z3, z4 (each |P_out| = 2 = ac, td = 2)!
          obtain ⟨z3, z4, hz34, hZr_eq⟩ := card_eq_two.mp (by omega : Zrest.card = 2)
          have hz3_Zr : z3 ∈ Zrest := by rw [hZr_eq]; simp
          have hz4_Zr : z4 ∈ Zrest := by rw [hZr_eq]; simp
          -- Split: does SOME T0 ∈ TF_out contain z1 or z2, or NOT?
          by_cases hhit_Z3 : ∃ T0 ∈ TF_out, z1 ∈ T0.1 ∨ z2 ∈ T0.1
          · -- WLOG (or directly) pick zi ∈ {z1, z2} in T0 ∈ TF_out: x ∉ T0.1 => {x} = univ \ (nb(Pairs M) zi ∪ T0.1)!
            -- Moreover the OTHER zj ∈ Z3 MUST lie in T0.1 (since {zi, zj} ∉ Pairs M and zj ≠ x)!
            -- So T0.1 hits at most 1 of Zrest = {z3, z4}, pick z ∈ Zrest \ T0.1 => {zi, z} ∈ Pairs M (hence ∈ rem)!
            obtain ⟨T0, hT0, hT0_or⟩ := hhit_Z3
            have hchoose : ∃ za zb : V, za ∈ Z3 ∧ zb ∈ Z3 ∧ za ≠ zb ∧ za ∈ T0.1 := by
              rcases hT0_or with h1 | h2
              · exact ⟨z1, z2, hz1_Z3, hz2_Z3, hz12, h1⟩
              · exact ⟨z2, z1, hz2_Z3, hz1_Z3, hz12.symm, h2⟩
            obtain ⟨za, zb, hzaZ3, hzbZ3, hzab, hzaT0⟩ := hchoose
            have hzaO := (mem_filter.mp hzaZ3).1; have hzbO := (mem_filter.mp hzbZ3).1
            obtain ⟨tza, htzaT, hza_tza, huniqa, hmissa, hnot_zax⟩ := hz3_miss za hzaZ3
            have hT0_eq : T0.1 = tza := huniqa T0.1 T0.2 hzaT0
            have hx_ntza : x ∉ tza := hT0_eq ▸ hTFout_nx T0 hT0
            have hmiss_eq : (univ : B) \ (nb (Pairs M) za ∪ tza) = {x} := (eq_of_subset_of_card_le
              (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim (fun hnb => hnot_zax (mem_nb.mp hnb)) hx_ntza⟩))
              (by rw [card_singleton, hmissa])).symm
            have hzb_tza : zb ∈ tza := by
              by_contra hnt
              have hm : zb ∈ (univ : B) \ (nb (Pairs M) za ∪ tza) :=
                mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim (fun hnb => hZ3_no_pair za zb hzaZ3 hzbZ3 (mem_nb.mp hnb)) hnt⟩
              rw [hmiss_eq] at hm; exact (mem_erase.mp (mem_sdiff.mp hzbO).1).1 (mem_singleton.mp hm)
            have hz1_Fx : used c A za ⊆ Fx := (hz3_used za hzaO (mem_filter.mp hzaZ3).2).2.1 T0 hT0 hzaT0
            have hex_z : ∃ z ∈ Zrest, z ∉ tza := by
              by_contra! hall
              have hsub : ({za, zb, z3, z4} : B) ⊆ tza := by
                simp [insert_subset_iff, hza_tza, hzb_tza, hall z3 hz3_Zr, hall z4 hz4_Zr]
              have hza_nZr : za ∉ Zrest := fun h => (mem_filter.mp h).2 (mem_filter.mp hzaZ3).2
              have hzb_nZr : zb ∉ Zrest := fun h => (mem_filter.mp h).2 (mem_filter.mp hzbZ3).2
              have h13 : za ≠ z3 := fun h => hza_nZr (h ▸ hz3_Zr)
              have h14 : za ≠ z4 := fun h => hza_nZr (h ▸ hz4_Zr)
              have h23 : zb ≠ z3 := fun h => hzb_nZr (h ▸ hz3_Zr)
              have h24 : zb ≠ z4 := fun h => hzb_nZr (h ▸ hz4_Zr)
              have hc' := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hzab, h13, h14]),
                  card_insert_of_notMem (by simp [h23, h24]), card_pair hz34, h3_triples hC tza htzaT] at hc'; omega
            obtain ⟨z, hz_Zr, hz_ntza⟩ := hex_z
            have hzO := (mem_filter.mp hz_Zr).1
            have hz_nx : z ≠ x := (mem_erase.mp (mem_sdiff.mp hzO).1).1
            have hz1z_rem : ({za, z} : B) ∈ remaining M A := by
              have hpair : ({za, z} : B) ∈ Pairs M := by
                by_contra hnp
                have hm : z ∈ (univ : B) \ (nb (Pairs M) za ∪ tza) :=
                  mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim (fun hnb => hnp (mem_nb.mp hnb)) hz_ntza⟩
                rw [hmiss_eq] at hm; exact hz_nx (mem_singleton.mp hm)
              exact mem_sdiff.mpr ⟨hpair, (hz3_used za hzaO (mem_filter.mp hzaZ3).2).2.2 z hzO⟩
            have hz_out2 : ((used c A z) \ Fx).card ≤ 2 := by
              have hle2 : (P_out.filter fun p => z ∈ p.1).card ≤ 2 := by have := (hPz_props z hzO).1; have := (mem_filter.mp hz_Zr).2; omega
              have heq2 : (P_out.filter fun p => z ∈ p.1).card = 2 := by
                by_contra hne2
                have hlt : ∑ w ∈ O_out, (P_out.filter fun p => w ∈ p.1).card < 10 := by
                  rw [← sum_filter_add_sum_filter_not O_out (fun w => (P_out.filter fun p => w ∈ p.1).card = 3)]
                  have h1 : ∑ w ∈ Z3, (P_out.filter fun p => w ∈ p.1).card = 6 := by
                    calc _ = ∑ _w ∈ Z3, 3 := sum_congr rfl fun w hw => (mem_filter.mp hw).2
                      _ = 6 := by rw [sum_const, smul_eq_mul, hZ3_2]
                  have h2 : ∑ w ∈ Zrest, (P_out.filter fun p => w ∈ p.1).card ≤ 3 := by
                    rw [← add_sum_erase Zrest _ hz_Zr]
                    have h3 : ∑ w ∈ Zrest.erase z, (P_out.filter fun p => w ∈ p.1).card ≤ 2 := by
                      calc _ ≤ ∑ _w ∈ Zrest.erase z, 2 := sum_le_sum fun w hw => by have := (hPz_props w (mem_filter.mp (mem_erase.mp hw).2).1).1; have := (mem_filter.mp (mem_erase.mp hw).2).2; omega
                        _ = 2 := by rw [sum_const, smul_eq_mul, mul_comm, card_erase_of_mem hz_Zr]; omega
                    omega
                  change (∑ w ∈ Z3, _) + (∑ w ∈ Zrest, _) < 10; omega
                omega
              obtain ⟨hrz5, _, _, _⟩ := (hPz_props z hzO).2 (hall_pos z hzO)
              have huz_le4 : (used c A z).card ≤ 4 := by have := load_bound_nine hC h8 hc hA z; omega
              have hsub_in : (P_out.filter fun p => z ∈ p.1).image Prod.snd ⊆ used c A z ∩ Fx := fun i hi => by
                obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
                exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2, rfl⟩),
                  (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.1⟩
              have hinj : Set.InjOn Prod.snd ((P_out.filter fun p => z ∈ p.1 : Assign) : Set Entry) := fun p1 h1 p2 h2 heq => by
                by_contra hne
                exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1).1 p2 (mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1).1 hne).2 heq)
                  (mem_filter.mp h1).2 (mem_filter.mp h2).2
              have hge2 : 2 ≤ (used c A z ∩ Fx).card := by
                have := card_le_card hsub_in; rwa [card_image_of_injOn hinj, heq2] at this
              have := card_sdiff_add_card_inter (used c A z) Fx; omega
            have hcov := no_add hA hm hcard (mem_sdiff.mp hz1z_rem).1 (mem_sdiff.mp hz1z_rem).2
            have hsub : (univ : Finset I) \ Fx ⊆ (used c A z) \ Fx := fun i hi =>
              mem_sdiff.mpr ⟨(mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_left (fun h => (mem_sdiff.mp hi).2 (hz1_Fx h)), (mem_sdiff.mp hi).2⟩
            have hc' := (card_le_card hsub).trans hz_out2
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hFx4] at hc'; omega
          · -- NO T ∈ TF_out contains z1 or z2 => BOTH triples T1, T2 ∈ TF_out have T ∩ O_out = Zrest = {z3, z4}, contradicting linearity!
            push Not at hhit_Z3
            obtain ⟨T1, T2, hT12, hTF_eq⟩ := card_eq_two.mp hTF2
            have hT_sub (T : ↑(Triples M)) (hT : T ∈ TF_out) : Zrest ⊆ T.1 := by
              have hsub : T.1 ∩ O_out ⊆ Zrest := fun w hw => by
                refine mem_filter.mpr ⟨(mem_inter.mp hw).2, fun h3 => ?_⟩
                have hw_Z3 : w ∈ Z3 := mem_filter.mpr ⟨(mem_inter.mp hw).2, h3⟩
                rw [hZ3_eq] at hw_Z3; rcases mem_insert.mp hw_Z3 with rfl | h'
                · exact (hhit_Z3 T hT).1 (mem_inter.mp hw).1
                · rw [mem_singleton.mp h'] at hw; exact (hhit_Z3 T hT).2 (mem_inter.mp hw).1
              have heq : T.1 ∩ O_out = Zrest := eq_of_subset_of_card_le hsub (by have := (hTFout_pt T hT).2; omega)
              exact heq ▸ inter_subset_left
            have hsub2 : Zrest ⊆ T1.1 ∩ T2.1 := subset_inter (hT_sub T1 (by rw [hTF_eq]; simp)) (hT_sub T2 (by rw [hTF_eq]; simp))
            have hc' := (card_le_card hsub2).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 (fun h => hT12 (Subtype.ext h)))
            omega
    · -- CASE kO = 1: |YO| = 1 ({y0}), |O_out| = 3, P_in = ∅, ∑ TF_in ≤ 10!
      have hTFin10 := hF_in_bound.2.1 hYO1
      have hPin0 : P_in.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => by
        have := card_le_card (mem_filter.mp hp).2; rw [pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1, hYO1] at this; omega)
      obtain ⟨y0, hy0_eq⟩ := card_eq_one.mp hYO1
      have hy0_YO : y0 ∈ YO := by rw [hy0_eq]; simp
      -- Every T ∈ TF_out has |T ∩ Y| ≤ 2 * |T ∩ O_out|, AND ≤ 3 triples of TF_out can contain y0, so ∑_{TF_out} |T ∩ Y| ≤ 7!
      have hTFout_pt (T : ↑(Triples M)) (hT : T ∈ TF_out) :
          (T.1 ∩ Y).card ≤ 2 * (T.1 ∩ O_out).card ∧
          (y0 ∉ T.1 → (T.1 ∩ Y).card ≤ 1 ∧ 2 ≤ (T.1 ∩ O_out).card) ∧
          (y0 ∈ T.1 → (T.1 ∩ Y).card ≤ 2 ∧ 1 ≤ (T.1 ∩ O_out).card) := by
        have hsp_Y : (T.1 ∩ Y).card = (T.1 ∩ YF).card + (T.1 ∩ YO).card := by
          have hd : Disjoint (T.1 ∩ YF) (T.1 ∩ YO) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp (mem_inter.mp h2).2).2).2 (mem_inter.mp (mem_inter.mp h1).2).2
          have hu : (T.1 ∩ YF) ∪ (T.1 ∩ YO) = T.1 ∩ Y := by ext w; simp only [YF, YO, O, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          rw [← card_union_of_disjoint hd, hu]
        have hsp_O : (T.1 ∩ O).card = (T.1 ∩ YO).card + (T.1 ∩ O_out).card := by
          have hd : Disjoint (T.1 ∩ YO) (T.1 ∩ O_out) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
          have hu : (T.1 ∩ YO) ∪ (T.1 ∩ O_out) = T.1 ∩ O := by
            ext w; simp only [O_out, mem_union, mem_inter, mem_sdiff, mem_erase]
            refine ⟨fun h => h.elim (fun h1 => ⟨h1.1, (mem_inter.mp h1.2).2⟩) (fun h2 => ⟨h2.1, h2.2.1.2⟩), fun ⟨h1, h2⟩ => ?_⟩
            by_cases hw : w ∈ YO; exact Or.inl ⟨h1, hw⟩; exact Or.inr ⟨h1, ⟨fun h => hTFout_nx T hT (h ▸ h1), h2⟩, hw⟩
          rw [← card_union_of_disjoint hd, hu]
        have h1 := hout T.1 (mem_sdiff.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
        have hVF1 : (T.1 ∩ YF).card ≤ 1 := (card_le_card (inter_subset_inter_left inter_subset_right)).trans h1.1
        have hYO_le1 : (T.1 ∩ YO).card ≤ 1 := (card_le_card inter_subset_right).trans (le_of_eq hYO1)
        refine ⟨by omega, fun hny => ?_, fun hy => ?_⟩
        · have h0 : (T.1 ∩ YO).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => hny (mem_singleton.mp (hy0_eq ▸ (mem_inter.mp hw).2) ▸ (mem_inter.mp hw).1))
          omega
        · omega
      have hTFout_y0_le3 : (TF_out.filter fun T => y0 ∈ T.1).card ≤ 3 := by
        let Ty := TF_out.filter fun T => y0 ∈ T.1
        have hdj : (Ty : Set ↑(Triples M)).PairwiseDisjoint fun T => T.1 ∩ O_out := by
          intro T1 h1 T2 h2 h12'; rw [Function.onFun, disjoint_left]; intro w hw1 hw2
          have hwy : w ≠ y0 := fun h => (mem_sdiff.mp (mem_inter.mp hw1).2).2 (h ▸ hy0_YO)
          have hsub : ({y0, w} : B) ⊆ T1.1 ∩ T2.1 := by
            simp [insert_subset_iff, (mem_filter.mp h1).2, (mem_filter.mp h2).2, (mem_inter.mp hw1).1, (mem_inter.mp hw2).1]
          have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 fun h => h12' (Subtype.ext h))
          rw [card_pair hwy.symm] at hc'; omega
        have hc' := card_le_card (biUnion_subset.mpr (fun (T : ↑(Triples M)) (_ : T ∈ Ty) => inter_subset_right (s₁ := T.1) (s₂ := O_out)))
        rw [card_biUnion hdj] at hc'
        have hge : Ty.card ≤ ∑ T ∈ Ty, (T.1 ∩ O_out).card := by
          calc Ty.card = ∑ _T ∈ Ty, 1 := by simp
            _ ≤ _ := sum_le_sum fun T hT => ((hTFout_pt T (mem_filter.mp hT).1).2.2 (mem_filter.mp hT).2).2
        exact (hge.trans hc').trans (by omega)
      have hTFout_le7 : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 7 := by
        rw [← sum_filter_add_sum_filter_not TF_out (fun T => y0 ∈ T.1)]
        have h1 : ∑ T ∈ TF_out.filter (fun T => y0 ∈ T.1), (T.1 ∩ Y).card ≤ 2 * (TF_out.filter fun T => y0 ∈ T.1).card := by
          calc _ ≤ ∑ _T ∈ TF_out.filter (fun T => y0 ∈ T.1), 2 := sum_le_sum fun T hT => ((hTFout_pt T (mem_filter.mp hT).1).2.2 (mem_filter.mp hT).2).1
            _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ T ∈ TF_out.filter (fun T => y0 ∉ T.1), (T.1 ∩ Y).card ≤ (TF_out.filter fun T => y0 ∉ T.1).card := by
          calc _ ≤ ∑ _T ∈ TF_out.filter (fun T => y0 ∉ T.1), 1 := sum_le_sum fun T hT => ((hTFout_pt T (mem_filter.mp hT).1).2.1 (mem_filter.mp hT).2).1
            _ = _ := by simp
        have hsp := card_filter_add_card_filter_not (s := TF_out) (p := fun T => y0 ∈ T.1)
        omega
      -- Every z ∈ O_out must have |P_out(z)| ≥ 1 (else |P_out| ≤ 6 => 10 + 7 + 6 = 23 < 24)!
      have hall_pos : ∀ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).Nonempty := fun z hz => by
        by_contra hempty
        have hz0 : (P_out.filter fun p => z ∈ p.1).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hempty, card_empty]
        have hle6 : ∑ w ∈ O_out, (P_out.filter fun p => w ∈ p.1).card ≤ 6 := by
          rw [← add_sum_erase O_out _ hz, hz0, zero_add]
          calc _ ≤ ∑ _w ∈ O_out.erase z, 3 := sum_le_sum fun w hw => (hPz_props w (mem_erase.mp hw).2).1
            _ = 6 := by rw [sum_const, smul_eq_mul, mul_comm, card_erase_of_mem hz]; omega
        omega
      -- Combine bound 1 (|P_out| ≤ 6 + n3, ∑ TF_out ≤ 7) and bound 2 (∑ TF_out + |P_out| ≤ 16 - n3)!
      let Z3 := O_out.filter fun z => (P_out.filter fun p => z ∈ p.1).card = 3
      let Zrest := O_out.filter fun z => (P_out.filter fun p => z ∈ p.1).card ≠ 3
      have hZ_part : Z3.card + Zrest.card = 3 := by
        have := card_filter_add_card_filter_not (s := O_out) (p := fun z => (P_out.filter fun p => z ∈ p.1).card = 3)
        change Z3.card + Zrest.card = O_out.card at this; omega
      have hbd1 : ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card ≤ 6 + Z3.card := by
        rw [← sum_filter_add_sum_filter_not O_out (fun z => (P_out.filter fun p => z ∈ p.1).card = 3)]
        have h1 : ∑ z ∈ Z3, (P_out.filter fun p => z ∈ p.1).card = 3 * Z3.card := by
          calc _ = ∑ _z ∈ Z3, 3 := sum_congr rfl fun z hz => (mem_filter.mp hz).2
            _ = 3 * Z3.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ z ∈ Zrest, (P_out.filter fun p => z ∈ p.1).card ≤ 2 * Zrest.card := by
          calc _ ≤ ∑ _z ∈ Zrest, 2 := sum_le_sum fun z hz => by have := (hPz_props z (mem_filter.mp hz).1).1; have := (mem_filter.mp hz).2; omega
            _ = 2 * Zrest.card := by rw [sum_const, smul_eq_mul, mul_comm]
        change (∑ z ∈ Z3, _) + (∑ z ∈ Zrest, _) ≤ _; omega
      have hbd2_sum : (∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card) + 2 * ∑ z ∈ O_out, td M z ≤ 18 - Z3.card := by
        rw [mul_sum, ← sum_add_distrib, ← sum_filter_add_sum_filter_not O_out (fun z => (P_out.filter fun p => z ∈ p.1).card = 3)]
        have h1 : ∑ z ∈ Z3, ((P_out.filter fun p => z ∈ p.1).card + 2 * td M z) = 5 * Z3.card := by
          calc _ = ∑ _z ∈ Z3, 5 := sum_congr rfl fun z hz => by
                  have h3 := (mem_filter.mp hz).2
                  have htd1 := (((hPz_props z (mem_filter.mp hz).1).2 (hall_pos z (mem_filter.mp hz).1)).2.2.2 h3).1; omega
            _ = 5 * Z3.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ z ∈ Zrest, ((P_out.filter fun p => z ∈ p.1).card + 2 * td M z) ≤ 6 * Zrest.card := by
          calc _ ≤ ∑ _z ∈ Zrest, 6 := sum_le_sum fun z hz => ((hPz_props z (mem_filter.mp hz).1).2 (hall_pos z (mem_filter.mp hz).1)).2.2.1
            _ = 6 * Zrest.card := by rw [sum_const, smul_eq_mul, mul_comm]
        change (∑ z ∈ Z3, _) + (∑ z ∈ Zrest, _) ≤ _; omega
      have hTFout_le_2O : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 2 * ∑ T ∈ TF_out, (T.1 ∩ O_out).card := by
        rw [mul_sum]; exact sum_le_sum fun T hT => (hTFout_pt T hT).1
      -- Notice: if ∃ T ∈ TF_out with y0 ∉ T, then |T ∩ Y| ≤ 1 and 2*|T ∩ O_out| ≥ 4, giving slack 3!
      have hZ3_eq2 : Z3.card = 2 := by
        by_contra hne2
        have hcases : Z3.card = 0 ∨ Z3.card = 1 ∨ Z3.card = 3 := by omega
        rcases hcases with h0 | h1 | h3
        · omega
        · -- Z3 = 1: must have ∑_{TF_out} |T ∩ Y| = 7, forcing ∃ T0 ∈ TF_out with y0 ∉ T0 => slack 3!
          have hsum7 : ∑ T ∈ TF_out, (T.1 ∩ Y).card = 7 := by omega
          have hex_ny : ∃ T0 ∈ TF_out, y0 ∉ T0.1 := by
            by_contra! hall
            have hle6 : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 6 := by
              have hfeq : TF_out.filter (fun T => y0 ∈ T.1) = TF_out := filter_true_of_mem hall
              calc _ ≤ ∑ _T ∈ TF_out, 2 := sum_le_sum fun T hT => ((hTFout_pt T hT).2.2 (hall T hT)).1
                _ = 2 * TF_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ 6 := by rw [← hfeq]; omega
            omega
          obtain ⟨T0, hT0, hny0⟩ := hex_ny
          have hslack : (∑ T ∈ TF_out, (T.1 ∩ Y).card) + 3 ≤ 2 * ∑ T ∈ TF_out, (T.1 ∩ O_out).card := by
            rw [← add_sum_erase TF_out _ hT0, ← add_sum_erase TF_out (fun T => (T.1 ∩ O_out).card) hT0, mul_add]
            have hrest : ∑ T ∈ TF_out.erase T0, (T.1 ∩ Y).card ≤ 2 * ∑ T ∈ TF_out.erase T0, (T.1 ∩ O_out).card := by
              rw [mul_sum]; exact sum_le_sum fun T hT => (hTFout_pt T (mem_erase.mp hT).2).1
            have := (hTFout_pt T0 hT0).2.1 hny0; omega
          omega
        · omega
      -- Now Z3.card = 2 ({z1, z2}): exact equality forces ALL T ∈ TF_out to contain y0, and BOTH z1, z2 to be in TF_out (so used z1, used z2 ⊆ Fx) and NOT share a triple => {z1, z2} ∈ rem!
      obtain ⟨z1, z2, hz12, hZ3_eq⟩ := card_eq_two.mp hZ3_eq2
      have hz1_Z3 : z1 ∈ Z3 := by rw [hZ3_eq]; simp
      have hz2_Z3 : z2 ∈ Z3 := by rw [hZ3_eq]; simp
      have hz1O := (mem_filter.mp hz1_Z3).1; have hz2O := (mem_filter.mp hz2_Z3).1
      have htd_z1 : td M z1 = 1 := (((hPz_props z1 hz1O).2 (hall_pos z1 hz1O)).2.2.2 (mem_filter.mp hz1_Z3).2).1
      have htd_z2 : td M z2 = 1 := (((hPz_props z2 hz2O).2 (hall_pos z2 hz2O)).2.2.2 (mem_filter.mp hz2_Z3).2).1
      -- Equality in hbd2_sum forces ∑_{TF_out} |T ∩ O_out| = 3 and ∑_{O_out} td = 4 and all T ∈ TF_out hit y0 (so |T ∩ O_out| = 1)!
      have hsum_Oout3 : ∑ T ∈ TF_out, (T.1 ∩ O_out).card = 3 := by omega
      have hTF_eq3 : TF_out.card = 3 := by
        have hny0 : ∀ T ∈ TF_out, y0 ∈ T.1 := fun T hT => by
          by_contra hny
          have hslack : (∑ T' ∈ TF_out, (T'.1 ∩ Y).card) + 3 ≤ 2 * ∑ T' ∈ TF_out, (T'.1 ∩ O_out).card := by
            rw [← add_sum_erase TF_out _ hT, ← add_sum_erase TF_out (fun T' => (T'.1 ∩ O_out).card) hT, mul_add]
            have hrest : ∑ T' ∈ TF_out.erase T, (T'.1 ∩ Y).card ≤ 2 * ∑ T' ∈ TF_out.erase T, (T'.1 ∩ O_out).card := by
              rw [mul_sum]; exact sum_le_sum fun T' hT' => (hTFout_pt T' (mem_erase.mp hT').2).1
            have := (hTFout_pt T hT).2.1 hny; omega
          omega
        have hfeq : TF_out.filter (fun T => y0 ∈ T.1) = TF_out := filter_true_of_mem hny0
        have hle3 : TF_out.card ≤ 3 := hfeq ▸ hTFout_y0_le3
        have hge3 : 3 ≤ TF_out.card := by
          have hsum6 : 6 ≤ ∑ T ∈ TF_out, (T.1 ∩ Y).card := by omega
          have hle2 : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 2 * TF_out.card := by
            calc _ ≤ ∑ _T ∈ TF_out, 2 := sum_le_sum fun T hT => ((hTFout_pt T hT).2.2 (hny0 T hT)).1
              _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
          omega
        omega
      -- Every T ∈ TF_out has y0 ∈ T and |T ∩ O_out| = 1, and they are pairwise disjoint on O_out (size 3), so EVERY z ∈ O_out is in a UNIQUE T ∈ TF_out!
      have hny0 : ∀ T ∈ TF_out, y0 ∈ T.1 := fun T hT => by
        by_contra hny
        have hslack : (∑ T' ∈ TF_out, (T'.1 ∩ Y).card) + 3 ≤ 2 * ∑ T' ∈ TF_out, (T'.1 ∩ O_out).card := by
          rw [← add_sum_erase TF_out _ hT, ← add_sum_erase TF_out (fun T' => (T'.1 ∩ O_out).card) hT, mul_add]
          have hrest : ∑ T' ∈ TF_out.erase T, (T'.1 ∩ Y).card ≤ 2 * ∑ T' ∈ TF_out.erase T, (T'.1 ∩ O_out).card := by
            rw [mul_sum]; exact sum_le_sum fun T' hT' => (hTFout_pt T' (mem_erase.mp hT').2).1
          have := (hTFout_pt T hT).2.1 hny; omega
        omega
      have hdj_O : (TF_out : Set ↑(Triples M)).PairwiseDisjoint fun T => T.1 ∩ O_out := by
        intro T1 h1 T2 h2 h12'; rw [Function.onFun, disjoint_left]; intro w hw1 hw2
        have hwy : w ≠ y0 := fun h => (mem_sdiff.mp (mem_inter.mp hw1).2).2 (h ▸ hy0_YO)
        have hsub : ({y0, w} : B) ⊆ T1.1 ∩ T2.1 := by simp [insert_subset_iff, hny0 T1 h1, hny0 T2 h2, (mem_inter.mp hw1).1, (mem_inter.mp hw2).1]
        have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 fun h => h12' (Subtype.ext h))
        rw [card_pair hwy.symm] at hc'; omega
      have hbi_eq : TF_out.biUnion (fun T => T.1 ∩ O_out) = O_out := eq_of_subset_of_card_le
        (biUnion_subset.mpr fun _ _ => inter_subset_right) (by rw [card_biUnion hdj_O, hsum_Oout3]; omega)
      obtain ⟨T1, hT1, hz1T1⟩ := mem_biUnion.mp (hbi_eq.symm ▸ hz1O)
      obtain ⟨T2, hT2, hz2T2⟩ := mem_biUnion.mp (hbi_eq.symm ▸ hz2O)
      have hz1_Fx : used c A z1 ⊆ Fx := (hz3_used z1 hz1O (mem_filter.mp hz1_Z3).2).2.1 T1 hT1 (mem_inter.mp hz1T1).1
      have hz2_Fx : used c A z2 ⊆ Fx := (hz3_used z2 hz2O (mem_filter.mp hz2_Z3).2).2.1 T2 hT2 (mem_inter.mp hz2T2).1
      -- Since |T1 ∩ O_out| = 1 (all 3 triples have ≥ 1 and sum = 3), z2 ∉ T1, so {z1, z2} ∈ remaining M A!
      have hT1_1 : (T1.1 ∩ O_out).card = 1 := by
        have hge : 1 ≤ (T1.1 ∩ O_out).card := ((hTFout_pt T1 hT1).2.2 (hny0 T1 hT1)).2
        have hrest : 2 ≤ ∑ T ∈ TF_out.erase T1, (T.1 ∩ O_out).card := by
          calc 2 = (TF_out.erase T1).card := by rw [card_erase_of_mem hT1, hTF_eq3]
            _ = ∑ _T ∈ TF_out.erase T1, 1 := by simp
            _ ≤ _ := sum_le_sum fun T hT => ((hTFout_pt T (mem_erase.mp hT).2).2.2 (hny0 T (mem_erase.mp hT).2)).2
        have hsp := add_sum_erase TF_out (fun T => (T.1 ∩ O_out).card) hT1; omega
      have hz2_nT1 : z2 ∉ T1.1 := fun h => hz12 (card_le_one.mp (le_of_eq hT1_1) z1 hz1T1 z2 (mem_inter.mpr ⟨h, hz2O⟩))
      have hz12_rem : ({z1, z2} : B) ∈ remaining M A := by
        obtain ⟨_, _, _, h3'⟩ := (hPz_props z1 hz1O).2 (hall_pos z1 hz1O)
        obtain ⟨_, hac3, _, hpd8⟩ := h3' (mem_filter.mp hz1_Z3).2
        have hdj_T1 : Disjoint (nb (Pairs M) z1) T1.1 := disjoint_left.mpr fun w hw1 hw2 => by
          have hp := mem_nb.mp hw1
          have hne : ({z1, w} : B) ≠ T1.1 := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC T1.1 T1.2; rw [h] at c1; omega
          have hsub : ({z1, w} : B) ⊆ ({z1, w} : B) ∩ T1.1 := by simp [(mem_inter.mp hz1T1).1, hw2]
          have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hp).1) T1.1 (Core.subset hC (mem_filter.mp T1.2).1) hne)
          rw [card_pair (mem_pair_ne hp)] at hc'; omega
        have hmiss1 : ((univ : B) \ (nb (Pairs M) z1 ∪ T1.1)).card = 1 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdj_T1,
              nb_card (E := Pairs M) (fun _ => pair2) z1, h3_triples hC T1.1 T1.2]
          change 12 - (pd M z1 + 3) = 1; omega
        have hnot_z1x : ({z1, x} : B) ∉ Pairs M := fun hP => by
          by_cases hrem : ({z1, x} : B) ∈ remaining M A
          · exact (mem_sdiff.mp hz1O).2 (mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact hrem), (mem_erase.mp (mem_sdiff.mp hz1O).1).2⟩)
          · have himg : ({z1, x} : B) ∈ A.image Prod.fst := by by_contra h; exact hrem (mem_sdiff.mpr ⟨hP, h⟩)
            obtain ⟨p, hpA, hp1⟩ := mem_image.mp himg
            have hai_eq : ai A z1 = P_out.filter (fun q => z1 ∈ q.1) := (eq_of_subset_of_card_le
              (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1, (mem_filter.mp hq).2⟩)
              (by rw [(mem_filter.mp hz1_Z3).2]; exact le_of_eq hac3)).symm
            have hpm : p ∈ P_out.filter (fun q => z1 ∈ q.1) := hai_eq ▸ mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩
            obtain ⟨_, y, hyY, _, _, hp1', _⟩ := hPout_struct p (mem_filter.mp hpm).1
            have hy_in : y ∈ ({z1, x} : B) := by rw [← hp1, hp1']; simp
            rcases mem_insert.mp hy_in with h | h
            · exact (mem_sdiff.mp hz1O).2 (mem_inter.mpr ⟨h ▸ hyY, (mem_erase.mp (mem_sdiff.mp hz1O).1).2⟩)
            · exact hxY (mem_singleton.mp h ▸ hyY)
        have hmiss_eq : (univ : B) \ (nb (Pairs M) z1 ∪ T1.1) = {x} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim (fun hnb => hnot_z1x (mem_nb.mp hnb)) (hTFout_nx T1 hT1)⟩))
          (by rw [card_singleton, hmiss1])).symm
        have hpair : ({z1, z2} : B) ∈ Pairs M := by
          by_contra hnp
          have hm : z2 ∈ (univ : B) \ (nb (Pairs M) z1 ∪ T1.1) :=
            mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim (fun hnb => hnp (mem_nb.mp hnb)) hz2_nT1⟩
          rw [hmiss_eq] at hm; exact (mem_erase.mp (mem_sdiff.mp hz2O).1).1 (mem_singleton.mp hm)
        exact mem_sdiff.mpr ⟨hpair, (hz3_used z1 hz1O (mem_filter.mp hz1_Z3).2).2.2 z2 hz2O⟩
      have hcov := no_add hA hm hcard (mem_sdiff.mp hz12_rem).1 (mem_sdiff.mp hz12_rem).2
      have hle4 : (univ : Finset I).card ≤ 4 := by
        rw [← hcov]; exact (card_le_card (union_subset hz1_Fx hz2_Fx)).trans (le_of_eq hFx4)
      rw [card_univ, Fintype.card_fin] at hle4; omega
    · -- CASE kO = 2: |YO| = 2, |O_out| = 2, ∑ TF_in ≤ 9!
      have hTFin9 := hF_in_bound.2.2.1 hYO2
      let A2 := TF_out.filter fun T => YO ⊆ T.1
      have hA2_Pin : A2.card + P_in.card ≤ 1 := by
        by_contra! hgt1
        -- Either 2 distinct T1, T2 ∈ A2 (contradicting linearity on YO of size 2),
        -- or 2 distinct p1, p2 ∈ P_in (contradicting Valid on YO of size 2),
        -- or T ∈ A2 and p ∈ P_in (contradicting Core.linear on p.1 = YO ⊆ T.1)!
        by_cases hA2_2 : 2 ≤ A2.card
        · obtain ⟨T1, h1, T2, h2, h12'⟩ := one_lt_card.mp (by omega : 1 < A2.card)
          have hc' := (card_le_card (subset_inter (mem_filter.mp h1).2 (mem_filter.mp h2).2)).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 fun h => h12' (Subtype.ext h))
          omega
        · by_cases hPin2 : 2 ≤ P_in.card
          · obtain ⟨p1, h1, p2, h2, h12'⟩ := one_lt_card.mp (by omega : 1 < P_in.card)
            have hp1 := (mem_filter.mp (mem_filter.mp h1).1).1; have hp2 := (mem_filter.mp (mem_filter.mp h2).1).1
            have heq1 : p1.1 = YO := eq_of_subset_of_card_le (mem_filter.mp h1).2 (by rw [pair2 (hA.1 p1 hp1).1, hYO2])
            have heq2 : p2.1 = YO := eq_of_subset_of_card_le (mem_filter.mp h2).2 (by rw [pair2 (hA.1 p2 hp2).1, hYO2])
            exact (hA.2 p1 hp1 p2 hp2 h12').1 (heq1.trans heq2.symm)
          · obtain ⟨T, hT⟩ := card_pos.mp (by omega : 0 < A2.card)
            obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < P_in.card)
            have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
            have hpeq : p.1 = YO := eq_of_subset_of_card_le (mem_filter.mp hp).2 (by rw [pair2 (hA.1 p hpA).1, hYO2])
            have hne : p.1 ≠ T.1 := fun h => by have c1 := pair2 (hA.1 p hpA).1; have c2 := h3_triples hC T.1 T.2; rw [h] at c1; omega
            have hc' := (card_le_card (subset_inter Subset.rfl (hpeq ▸ (mem_filter.mp hT).2))).trans
              (Core.linear hC p.1 (Core.subset hC (mem_filter.mp (hA.1 p hpA).1).1) T.1 (Core.subset hC (mem_filter.mp T.2).1) hne)
            rw [pair2 (hA.1 p hpA).1] at hc'; omega
      -- Every T ∈ TF_out \ A2 has |T ∩ Y| ≤ 2 and |T ∩ O_out| ≥ 1!
      have hTFout_sum : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 2 * TF_out.card + A2.card := by
        rw [← sum_filter_add_sum_filter_not TF_out (fun T => YO ⊆ T.1)]
        have h1 : ∑ T ∈ A2, (T.1 ∩ Y).card ≤ 3 * A2.card := by
          calc _ ≤ ∑ _T ∈ A2, 3 := sum_le_sum fun T _ => (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
            _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ T ∈ TF_out.filter (fun T => ¬ YO ⊆ T.1), (T.1 ∩ Y).card ≤ 2 * (TF_out.filter fun T => ¬ YO ⊆ T.1).card := by
          calc _ ≤ ∑ _T ∈ TF_out.filter (fun T => ¬ YO ⊆ T.1), 2 := sum_le_sum fun T hT => by
                  have hsp : (T.1 ∩ Y).card = (T.1 ∩ YF).card + (T.1 ∩ YO).card := by
                    have hd : Disjoint (T.1 ∩ YF) (T.1 ∩ YO) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp (mem_inter.mp h2).2).2).2 (mem_inter.mp (mem_inter.mp h1).2).2
                    have hu : (T.1 ∩ YF) ∪ (T.1 ∩ YO) = T.1 ∩ Y := by ext w; simp only [YF, YO, O, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
                    rw [← card_union_of_disjoint hd, hu]
                  have hVF1 := (card_le_card (inter_subset_inter_left (s := T.1) (inter_subset_right (s₁ := Y) (s₂ := VF)))).trans (hout T.1 (mem_sdiff.mpr ⟨T.2, (mem_filter.mp (mem_filter.mp hT).1).2⟩)).1
                  change (T.1 ∩ YF).card ≤ 1 at hVF1
                  have hYO1' : (T.1 ∩ YO).card ≤ 1 := by
                    have hle2 := (card_le_card (inter_subset_right (s₁ := T.1) (s₂ := YO))).trans (le_of_eq hYO2)
                    by_contra! hgt1; have heq : T.1 ∩ YO = YO := eq_of_subset_of_card_le inter_subset_right (by omega); exact (mem_filter.mp hT).2 (heq ▸ inter_subset_left)
                  omega
            _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
        have hsp := card_filter_add_card_filter_not (s := TF_out) (p := fun T => YO ⊆ T.1)
        change A2.card + _ = TF_out.card at hsp; change (∑ T ∈ A2, _) + _ ≤ _; omega
      have hPout_le6 : ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card ≤ 6 := by
        calc _ ≤ ∑ _z ∈ O_out, 3 := sum_le_sum fun z hz => (hPz_props z hz).1
          _ = 6 := by rw [sum_const, smul_eq_mul, mul_comm]; omega
      -- If td M x = 2: TF_out ≤ 3 => 9 + (6 + 2) + 6 = 23 < 24!
      by_cases htdx2 : td M x = 2
      · omega
      -- So td M x = 1 and |P_out| ≥ 5 => BOTH z1, z2 ∈ O_out have |P_out| ≥ 2 and at least one has |P_out| = 3 => ∑_{O_out} td ≤ 3!
      have hPout_ge5 : 5 ≤ ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card := by omega
      obtain ⟨z1, z2, hz12, hOout_eq⟩ := card_eq_two.mp (by omega : O_out.card = 2)
      have hz1O : z1 ∈ O_out := by rw [hOout_eq]; simp
      have hz2O : z2 ∈ O_out := by rw [hOout_eq]; simp
      rw [hOout_eq, sum_pair hz12] at hPout_ge5
      have hsum_td_le3 : ∑ z ∈ O_out, td M z ≤ 3 := by
        rw [hOout_eq, sum_pair hz12]
        have h1 := (hPz_props z1 hz1O).1; have h2 := (hPz_props z2 hz2O).1
        have hp1 := (hPz_props z1 hz1O).2 (card_pos.mp (by omega))
        have hp2 := (hPz_props z2 hz2O).2 (card_pos.mp (by omega))
        by_cases h13 : (P_out.filter fun p => z1 ∈ p.1).card = 3
        · have := (hp1.2.2.2 h13).1; have := hp2.2.2.1; omega
        · have h23 : (P_out.filter fun p => z2 ∈ p.1).card = 3 := by omega
          have := (hp2.2.2.2 h23).1; have := hp1.2.2.1; omega
      have hTF_Oout_ge : TF_out.card - A2.card ≤ ∑ T ∈ TF_out, (T.1 ∩ O_out).card := by
        have hsub : TF_out.filter (fun T => ¬ YO ⊆ T.1) ⊆ TF_out := filter_subset _ _
        have hle := sum_le_sum_of_subset (f := fun T : ↑(Triples M) => (T.1 ∩ O_out).card) hsub
        have hge : (TF_out.filter fun T => ¬ YO ⊆ T.1).card ≤ ∑ T ∈ TF_out.filter (fun T => ¬ YO ⊆ T.1), (T.1 ∩ O_out).card := by
          calc _ = ∑ _T ∈ TF_out.filter (fun T => ¬ YO ⊆ T.1), 1 := by simp
            _ ≤ _ := sum_le_sum fun T hT => by
                have h2 := (hout T.1 (mem_sdiff.mpr ⟨T.2, (mem_filter.mp (mem_filter.mp hT).1).2⟩)).2
                have hsp_O : (T.1 ∩ O).card = (T.1 ∩ YO).card + (T.1 ∩ O_out).card := by
                  have hd : Disjoint (T.1 ∩ YO) (T.1 ∩ O_out) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
                  have hu : (T.1 ∩ YO) ∪ (T.1 ∩ O_out) = T.1 ∩ O := by
                    ext w; simp only [O_out, mem_union, mem_inter, mem_sdiff, mem_erase]
                    refine ⟨fun h => h.elim (fun h1 => ⟨h1.1, (mem_inter.mp h1.2).2⟩) (fun h2 => ⟨h2.1, h2.2.1.2⟩), fun ⟨h1, h2⟩ => ?_⟩
                    by_cases hw : w ∈ YO; exact Or.inl ⟨h1, hw⟩; exact Or.inr ⟨h1, ⟨fun h => hTFout_nx T (mem_filter.mp hT).1 (h ▸ h1), h2⟩, hw⟩
                  rw [← card_union_of_disjoint hd, hu]
                have hYO1' : (T.1 ∩ YO).card ≤ 1 := by
                  have hle2 := (card_le_card (inter_subset_right (s₁ := T.1) (s₂ := YO))).trans (le_of_eq hYO2)
                  by_contra! hgt1; have heq : T.1 ∩ YO = YO := eq_of_subset_of_card_le inter_subset_right (by omega); exact (mem_filter.mp hT).2 (heq ▸ inter_subset_left)
                omega
        have hsp := card_filter_add_card_filter_not (s := TF_out) (p := fun T => YO ⊆ T.1)
        change A2.card + _ = TF_out.card at hsp; omega
      omega
    · -- CASE kO = 3: |YO| = 3, |O_out| = 1 ({z0}), ∑ TF_in ≤ 7!
      have hTFin7 := hF_in_bound.2.2.2 hYO3
      obtain ⟨z0, hz0_eq⟩ := card_eq_one.mp (by omega : O_out.card = 1)
      have hz0O : z0 ∈ O_out := by rw [hz0_eq]; simp
      -- Split on YO ∈ TF_out.image Subtype.val vs not!
      by_cases hYO_tr : ∃ T0 ∈ TF_out, T0.1 = YO
      · obtain ⟨T0, hT0, hT0_eq⟩ := hYO_tr
        have hPin0 : P_in.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => by
          have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
          have hne : p.1 ≠ T0.1 := fun h => by have c1 := pair2 (hA.1 p hpA).1; have c2 := h3_triples hC T0.1 T0.2; rw [h] at c1; omega
          have hc' := (card_le_card (subset_inter Subset.rfl (hT0_eq.symm ▸ (mem_filter.mp hp).2))).trans
            (Core.linear hC p.1 (Core.subset hC (mem_filter.mp (hA.1 p hpA).1).1) T0.1 (Core.subset hC (mem_filter.mp T0.2).1) hne)
          rw [pair2 (hA.1 p hpA).1] at hc'; omega)
        have hTFout_le9 : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 9 := by
          rw [← add_sum_erase TF_out _ hT0]
          have h1 : (T0.1 ∩ Y).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T0.1 T0.2))
          have h2 : ∑ T ∈ TF_out.erase T0, (T.1 ∩ Y).card ≤ 6 := by
            calc _ ≤ ∑ _T ∈ TF_out.erase T0, 2 := sum_le_sum fun T hT => by
                    have hsp : (T.1 ∩ Y).card = (T.1 ∩ YF).card + (T.1 ∩ YO).card := by
                      have hd : Disjoint (T.1 ∩ YF) (T.1 ∩ YO) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp (mem_inter.mp h2).2).2).2 (mem_inter.mp (mem_inter.mp h1).2).2
                      have hu : (T.1 ∩ YF) ∪ (T.1 ∩ YO) = T.1 ∩ Y := by ext w; simp only [YF, YO, O, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
                      rw [← card_union_of_disjoint hd, hu]
                    have hVF1 := (card_le_card (inter_subset_inter_left (s := T.1) (inter_subset_right (s₁ := Y) (s₂ := VF)))).trans (hout T.1 (mem_sdiff.mpr ⟨T.2, (mem_filter.mp (mem_erase.mp hT).2).2⟩)).1
                    change (T.1 ∩ YF).card ≤ 1 at hVF1
                    have hYO1' : (T.1 ∩ YO).card ≤ 1 := hT0_eq ▸ hlin_triples hC T.1 T.2 T0.1 T0.2 fun h => (mem_erase.mp hT).1 (Subtype.ext h)
                    omega
              _ = 2 * (TF_out.erase T0).card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ 6 := by rw [card_erase_of_mem hT0]; omega
          omega
        have hPout3 : ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card ≤ 3 := by rw [hz0_eq, sum_singleton]; exact (hPz_props z0 hz0O).1
        omega
      · push Not at hYO_tr
        -- Every T ∈ TF_out has |T ∩ YO| ≤ 2! Let A2 = {T ∈ TF_out | |T ∩ YO| = 2}.
        -- Pairs in YO covered by A2 and P_in are pairwise disjoint inside YO.powersetCard 2 (size 3), so A2.card + P_in.card ≤ 3!
        let A2 := TF_out.filter fun T => (T.1 ∩ YO).card = 2
        have hA2_Pin : A2.card + P_in.card ≤ 3 := by
          have hsub1 : A2.image (fun T => T.1 ∩ YO) ⊆ YO.powersetCard 2 := fun e he => by
            obtain ⟨T, hT, rfl⟩ := mem_image.mp he; exact mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hT).2⟩
          have hinj1 : Set.InjOn (fun T : ↑(Triples M) => T.1 ∩ YO) (A2 : Set ↑(Triples M)) := fun T1 h1 T2 h2 heq => by
            by_contra hne
            dsimp only at heq
            have hsub : T1.1 ∩ YO ⊆ T1.1 ∩ T2.1 := subset_inter inter_subset_left (by rw [heq]; exact inter_subset_left)
            have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 fun h => hne (Subtype.ext h))
            rw [(mem_filter.mp h1).2] at hc'; omega
          have hsub2 : P_in.image Prod.fst ⊆ YO.powersetCard 2 := fun e he => by
            obtain ⟨p, hp, rfl⟩ := mem_image.mp he
            exact mem_powersetCard.mpr ⟨(mem_filter.mp hp).2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1⟩
          have hinj2 : Set.InjOn Prod.fst (P_in : Set Entry) := fun p1 h1 p2 h2 heq => by
            by_contra hne; exact (hA.2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).1 heq
          have hdj : Disjoint (A2.image fun T => T.1 ∩ YO) (P_in.image Prod.fst) := disjoint_left.mpr fun e h1 h2 => by
            obtain ⟨T, hT, rfl⟩ := mem_image.mp h1; obtain ⟨p, hp, hpeq⟩ := mem_image.mp h2
            have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
            have hne : p.1 ≠ T.1 := fun h => by have c1 := pair2 (hA.1 p hpA).1; have c2 := h3_triples hC T.1 T.2; rw [h] at c1; omega
            have hc' := (card_le_card (subset_inter Subset.rfl (hpeq ▸ inter_subset_left))).trans
              (Core.linear hC p.1 (Core.subset hC (mem_filter.mp (hA.1 p hpA).1).1) T.1 (Core.subset hC (mem_filter.mp T.2).1) hne)
            rw [pair2 (hA.1 p hpA).1] at hc'; omega
          have hc' := card_le_card (union_subset hsub1 hsub2)
          rw [card_union_of_disjoint hdj, card_image_of_injOn hinj1, card_image_of_injOn hinj2, card_powersetCard, hYO3] at hc'
          have h32 : (3 : ℕ).choose 2 = 3 := by decide
          omega
        -- Every T ∈ TF_out \ A2 has |T ∩ YO| ≤ 1, so |T ∩ Y| ≤ 2 and z0 ∈ T (|T ∩ O_out| = 1)!
        have hTFout_sum : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 3 * A2.card + 2 * (TF_out.card - A2.card) := by
          rw [← sum_filter_add_sum_filter_not TF_out (fun T => (T.1 ∩ YO).card = 2)]
          have h1 : ∑ T ∈ A2, (T.1 ∩ Y).card ≤ 3 * A2.card := by
            calc _ ≤ ∑ _T ∈ A2, 3 := sum_le_sum fun T _ => (card_le_card inter_subset_left).trans (le_of_eq (h3_triples hC T.1 T.2))
              _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
          have h2 : ∑ T ∈ TF_out.filter (fun T => ¬ (T.1 ∩ YO).card = 2), (T.1 ∩ Y).card ≤ 2 * (TF_out.filter fun T => ¬ (T.1 ∩ YO).card = 2).card := by
            calc _ ≤ ∑ _T ∈ TF_out.filter (fun T => ¬ (T.1 ∩ YO).card = 2), 2 := sum_le_sum fun T hT => by
                    have hsp : (T.1 ∩ Y).card = (T.1 ∩ YF).card + (T.1 ∩ YO).card := by
                      have hd : Disjoint (T.1 ∩ YF) (T.1 ∩ YO) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp (mem_inter.mp h2).2).2).2 (mem_inter.mp (mem_inter.mp h1).2).2
                      have hu : (T.1 ∩ YF) ∪ (T.1 ∩ YO) = T.1 ∩ Y := by ext w; simp only [YF, YO, O, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
                      rw [← card_union_of_disjoint hd, hu]
                    have hVF1 := (card_le_card (inter_subset_inter_left (s := T.1) (inter_subset_right (s₁ := Y) (s₂ := VF)))).trans (hout T.1 (mem_sdiff.mpr ⟨T.2, (mem_filter.mp (mem_filter.mp hT).1).2⟩)).1
                    change (T.1 ∩ YF).card ≤ 1 at hVF1
                    have hYO_ne3 : (T.1 ∩ YO).card ≠ 3 := fun h3 => hYO_tr T (mem_filter.mp hT).1
                      ((eq_of_subset_of_card_le inter_subset_left (by rw [h3, h3_triples hC T.1 T.2])).symm.trans (eq_of_subset_of_card_le inter_subset_right (by omega)))
                    have hYO_le3 := (card_le_card (inter_subset_right (s₁ := T.1) (s₂ := YO))).trans (le_of_eq hYO3)
                    have := (mem_filter.mp hT).2; omega
              _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
          have hsp := card_filter_add_card_filter_not (s := TF_out) (p := fun T => (T.1 ∩ YO).card = 2)
          change A2.card + (TF_out.filter fun T => ¬ (T.1 ∩ YO).card = 2).card = TF_out.card at hsp
          change (∑ T ∈ A2, (T.1 ∩ Y).card) + (∑ T ∈ TF_out.filter fun T => ¬ (T.1 ∩ YO).card = 2, (T.1 ∩ Y).card) ≤ _
          omega
        by_cases hPz0 : (P_out.filter fun p => z0 ∈ p.1).Nonempty
        · -- |P_out(z0)| ≥ 1 => td z0 ≤ 2 => TF_out.card - A2.card ≤ 1 => 7 + (3a + 2) + 2b + 3 ≤ 12 + 3(a+b) ≤ 21 < 24!
          have htd_z0_le2 : td M z0 ≤ 2 := by have := ((hPz_props z0 hz0O).2 hPz0).2.2.1; have := card_pos.mpr hPz0; omega
          have hTF_Oout_ge : TF_out.card - A2.card ≤ ∑ T ∈ TF_out, (T.1 ∩ O_out).card := by
            have hle := sum_le_sum_of_subset (f := fun T : ↑(Triples M) => (T.1 ∩ O_out).card) (filter_subset (fun T : ↑(Triples M) => ¬ (T.1 ∩ YO).card = 2) TF_out)
            have hge : (TF_out.filter fun T => ¬ (T.1 ∩ YO).card = 2).card ≤ ∑ T ∈ TF_out.filter (fun T => ¬ (T.1 ∩ YO).card = 2), (T.1 ∩ O_out).card := by
              calc _ = ∑ _T ∈ TF_out.filter (fun T => ¬ (T.1 ∩ YO).card = 2), 1 := by simp
                _ ≤ _ := sum_le_sum fun T hT => by
                    have h2 := (hout T.1 (mem_sdiff.mpr ⟨T.2, (mem_filter.mp (mem_filter.mp hT).1).2⟩)).2
                    have hsp_O : (T.1 ∩ O).card = (T.1 ∩ YO).card + (T.1 ∩ O_out).card := by
                      have hd : Disjoint (T.1 ∩ YO) (T.1 ∩ O_out) := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
                      have hu : (T.1 ∩ YO) ∪ (T.1 ∩ O_out) = T.1 ∩ O := by
                        ext w; simp only [O_out, mem_union, mem_inter, mem_sdiff, mem_erase]
                        refine ⟨fun h => h.elim (fun h1 => ⟨h1.1, (mem_inter.mp h1.2).2⟩) (fun h2 => ⟨h2.1, h2.2.1.2⟩), fun ⟨h1, h2⟩ => ?_⟩
                        by_cases hw : w ∈ YO; exact Or.inl ⟨h1, hw⟩; exact Or.inr ⟨h1, ⟨fun h => hTFout_nx T (mem_filter.mp hT).1 (h ▸ h1), h2⟩, hw⟩
                      rw [← card_union_of_disjoint hd, hu]
                    have hYO_ne3 : (T.1 ∩ YO).card ≠ 3 := fun h3 => hYO_tr T (mem_filter.mp hT).1
                      ((eq_of_subset_of_card_le inter_subset_left (by rw [h3, h3_triples hC T.1 T.2])).symm.trans (eq_of_subset_of_card_le inter_subset_right (by omega)))
                    have hYO_le3 := (card_le_card (inter_subset_right (s₁ := T.1) (s₂ := YO))).trans (le_of_eq hYO3)
                    have := (mem_filter.mp hT).2; omega
            have hsp := card_filter_add_card_filter_not (s := TF_out) (p := fun T => (T.1 ∩ YO).card = 2)
            change A2.card + (TF_out.filter fun T => ¬ (T.1 ∩ YO).card = 2).card = TF_out.card at hsp
            exact (le_of_eq (by omega : TF_out.card - A2.card = (TF_out.filter fun T => ¬ (T.1 ∩ YO).card = 2).card)).trans (hge.trans hle)
          have htd_Oout_eq : ∑ z ∈ O_out, td M z = td M z0 := by rw [hz0_eq, sum_singleton]
          have hPout3 : ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card ≤ 3 := by rw [hz0_eq, sum_singleton]; exact (hPz_props z0 hz0O).1
          omega
        · -- |P_out(z0)| = 0 => 7 + (8 + a) + 2b + 0 ≤ 21 < 24!
          have hPout0 : ∑ z ∈ O_out, (P_out.filter fun p => z ∈ p.1).card = 0 := by
            rw [hz0_eq, sum_singleton, not_nonempty_iff_eq_empty.mp hPz0, card_empty]
          omega
  · exact degree_five_at_low_load hC h8 hc hpaired hA hm hcard x (by by_contra! h9; exact hxh (mem_filter.mpr ⟨mem_univ _, h9⟩))

set_option maxHeartbeats 1600000 in
private lemma fano_forest {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {F : S} (hFT : F ⊆ Triples M) (hF7 : F.card = 7) (hVF7 : (F.biUnion id).card = 7)
    (htdF3 : ∀ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card = 3)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card) :
    ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
  let VF := F.biUnion id
  let O := (univ : B) \ VF
  obtain ⟨hO5, _, hno_pair_VF, hout, hVF, hmeet⟩ := fano_struct hC hFT hF7 hVF7 htdF3
  change O.card = 5 at hO5
  change ∀ u ∈ VF, ∀ v ∈ VF, ({u, v} : B) ∉ Pairs M at hno_pair_VF
  change ∀ t ∈ Triples M \ F, (t ∩ VF).card ≤ 1 ∧ 2 ≤ (t ∩ O).card at hout
  change ∀ v ∈ VF, 3 ≤ td M v ∧ pd M v ≤ 5 ∧ v ∉ high M at hVF
  have hhigh_sub_O : high M ⊆ O := fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hv => (hVF x hv).2.2 hx⟩
  have hc_F_inj : Set.InjOn c ((Triples M).attach.filter fun T => T.1 ∈ F) := fun T1 hT1 T2 hT2 heq => by
    by_contra hne; exact hc T1 T2 hne (hmeet T1.1 (mem_filter.mp hT1).2 T2.1 (mem_filter.mp hT2).2) heq
  intro W hW hWne
  by_contra hno; push Not at hno
  have hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card :=
    fun x hx => by have := hno x hx; omega
  have hload_le4 (u : V) (huW : u ∈ W) : Load M (12 - 7) u ≤ 4 := by
    have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
    have := pd_add_td_le_9 hC h8 u; have := rd_add_ac hA u; change td M u + (pd M u - 5) ≤ 4; omega
  have hload_eq4 (u : V) (huW : u ∈ W) : Load M (12 - 7) u = 4 ↔ u ∈ high M := by
    have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
    have := pd_add_td_le_9 hC h8 u; have := rd_add_ac hA u
    change td M u + (pd M u - 5) = 4 ↔ u ∈ univ.filter fun x => 9 ≤ pd M x + td M x
    simp only [mem_filter, mem_univ, true_and]; omega
  -- Case B1: W ⊆ high M ⊆ O!
  by_cases hWhigh : W ⊆ high M
  · have hWge3 : 3 ≤ W.card := by
      obtain ⟨u, hu⟩ := hWne
      obtain ⟨e1, he1, e2, he2, h12'⟩ := one_lt_card.mp (by have := hdeg2 u hu; omega :
        1 < ((HardEdges M (remaining M A) 7).filter fun e => u ∈ e ∧ e ⊆ W).card)
      obtain ⟨he1H, hu1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hu2, he2W⟩ := mem_filter.mp he2
      obtain ⟨v1, huv1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hu1
      obtain ⟨v2, huv2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hu2
      have hv12 : v1 ≠ v2 := fun h => h12' (he1_eq.trans (h ▸ he2_eq.symm))
      have hv1W : v1 ∈ W := he1W (by rw [he1_eq]; simp); have hv2W : v2 ∈ W := he2W (by rw [he2_eq]; simp)
      have h := card_le_card (show ({u, v1, v2} : B) ⊆ W by simp [insert_subset_iff, hu, hv1W, hv2W])
      rw [card_insert_of_notMem (by simp [huv1.symm, huv2.symm]), card_pair hv12] at h; exact h
    by_cases hW3 : W.card = 3
    · have hdeg2_rem : ∀ v ∈ W, 2 ≤ ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W).card := fun v hv =>
        (hdeg2 v hv).trans (card_le_card fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)
      exact no_triangle_high hC h8 hc hA hm hcard hW hWhigh hdeg2_rem hW3
    -- Now |W| ≥ 4! Split on whether ∃ u ∈ W with td M u = 1!
    by_cases hex_td1 : ∃ u ∈ W, td M u = 1
    · -- u has pd = 8, rd = 5, ac = 3, and 2 hard neighbors w1, w2 ∈ W!
      -- ≥ 2 of u's 3 absorbed edges ({u, z1}, i1), ({u, z2}, i2) have colors ∉ used w1!
      -- Both z1, z2 ∈ O \ {u, w1, w2} => O = {u, w1, w2, z1, z2}, so u's triple hits Pairs M!
      obtain ⟨u, huW, hutd1⟩ := hex_td1
      have hru5 : rd M A u = 5 := (mem_filter.mp (hW huW)).2
      have h9u := (mem_filter.mp (hWhigh huW)).2; have h8u := h8 u; have hracu := rd_add_ac hA u
      have hacu3 : ac A u = 3 := by omega
      have huO : u ∈ O := hhigh_sub_O (hWhigh huW)
      obtain ⟨e1, he1, e2, he2, h12'⟩ := one_lt_card.mp (by have := hdeg2 u huW; omega :
        1 < ((HardEdges M (remaining M A) 7).filter fun e => u ∈ e ∧ e ⊆ W).card)
      obtain ⟨he1H, hu1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hu2, he2W⟩ := mem_filter.mp he2
      obtain ⟨w1, huw1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hu1
      obtain ⟨w2, huw2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hu2
      have hw12 : w1 ≠ w2 := fun h => h12' (he1_eq.trans (h ▸ he2_eq.symm))
      have hw1W : w1 ∈ W := he1W (by rw [he1_eq]; simp); have hw2W : w2 ∈ W := he2W (by rw [he2_eq]; simp)
      have hrem1 : ({w1, u} : B) ∈ remaining M A := by rw [pair_comm, ← he1_eq]; exact (mem_filter.mp he1H).1
      have hrem2 : ({w2, u} : B) ∈ remaining M A := by rw [pair_comm, ← he2_eq]; exact (mem_filter.mp he2H).1
      -- |used w1| = 4, |used u| = 4, used w1 ∪ used u = univ => |(used u) \ (used w1)| = 3 => |(ai A u).filter (p.2 ∉ used w1)| ≥ 2!
      have huw1_4 : (used c A w1).card = 4 := by
        have h9 := (mem_filter.mp (hWhigh hw1W)).2; have hpd := pd_add_td_le_9 hC h8 w1
        have hr : rd M A w1 = 5 := (mem_filter.mp (hW hw1W)).2; have := rd_add_ac hA w1; rw [used_card hc hA w1]; omega
      have huu_4 : (used c A u).card = 4 := by rw [used_card hc hA u]; omega
      have hcov1 := no_add hA hm hcard (mem_sdiff.mp hrem1).1 (mem_sdiff.mp hrem1).2
      have hgood_ge2 : 2 ≤ ((ai A u).filter fun p => p.2 ∉ used c A w1).card := by
        have hsub : (univ : Finset I) \ used c A w1 ⊆ tc c u ∪ ((ai A u).filter fun p => p.2 ∉ used c A w1).image Prod.snd := fun i hi => by
          have hiu := (mem_union.mp (hcov1.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
          rcases mem_union.mp hiu with ht | hp
          · exact mem_union_left _ ht
          · obtain ⟨p, hpA, hup, rfl⟩ := mem_pc.mp hp
            exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hup⟩, (mem_sdiff.mp hi).2⟩, rfl⟩)
        have hc' := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, huw1_4] at hc'
        have htc1 : (tc c u).card ≤ 1 := by have := card_image_le (s := ti (M := M) u) (f := c); rw [ti_card] at this; change (tc c u).card ≤ td M u at this; omega
        omega
      obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (by omega : 1 < ((ai A u).filter fun p => p.2 ∉ used c A w1).card)
      obtain ⟨z1, huz1, hp1_eq⟩ := ends (pair2 (hA.1 p1 (mem_filter.mp (mem_filter.mp hp1).1).1).1) (mem_filter.mp (mem_filter.mp hp1).1).2
      obtain ⟨z2, huz2, hp2_eq⟩ := ends (pair2 (hA.1 p2 (mem_filter.mp (mem_filter.mp hp2).1).1).1) (mem_filter.mp (mem_filter.mp hp2).1).2
      have hz12 : z1 ≠ z2 := fun h => (hA.2 p1 (mem_filter.mp (mem_filter.mp hp1).1).1 p2 (mem_filter.mp (mem_filter.mp hp2).1).1 hp12).1 (hp1_eq.trans (h ▸ hp2_eq.symm))
      have hmate_O (p : Entry) (z : V) (hp : p ∈ (ai A u).filter fun q => q.2 ∉ used c A w1) (hpeq : p.1 = {u, z}) :
          z ∈ O ∧ z ≠ w1 ∧ z ≠ w2 := by
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1; have hi_nw1 := (mem_filter.mp hp).2
        have hp_pair : (({u, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hpeq ⊢; rwa [← hpeq]
        have hrz4 : 4 ≤ rd M A z := by have := swap_rd_le7 h8 hA hm hrem1 hp_pair hi_nw1; have h5 : rd M A w1 = 5 := (mem_filter.mp (hW hw1W)).2; omega
        have hrec := recolor_no_common_free7 h8 hA hm hrem1 hp_pair hi_nw1
        have hzw1 : z ≠ w1 := fun h => (mem_sdiff.mp hrem1).2 (mem_image.mpr ⟨_, hp_pair, by rw [h, pair_comm]⟩)
        have hzw2 : z ≠ w2 := fun h => (mem_sdiff.mp hrem2).2 (mem_image.mpr ⟨_, hp_pair, by rw [h, pair_comm]⟩)
        have hzO : z ∈ O := mem_sdiff.mpr ⟨mem_univ _, fun hzVF => by
          have hacz1 : ac A z = 1 := by
            have hpos : 1 ≤ ac A z := card_pos.mpr ⟨_, mem_filter.mpr ⟨hp_pair, by simp⟩⟩
            have := (hVF z hzVF).2.1; have := rd_add_ac hA z; omega
          have hpz5 : pd M z = 5 := by have := (hVF z hzVF).2.1; have := rd_add_ac hA z; omega
          have hnbP_eq : nb (Pairs M) z = O := eq_of_subset_of_card_le
            (fun w hw => mem_sdiff.mpr ⟨mem_univ _, fun hwVF => hno_pair_VF z hzVF w hwVF (mem_nb.mp hw)⟩)
            (by rw [nb_card (E := Pairs M) (fun _ => pair2) z]; change O.card ≤ pd M z; omega)
          have hw1z_P : ({w1, z} : B) ∈ Pairs M := by rw [pair_comm]; exact mem_nb.mp (hnbP_eq.symm ▸ hhigh_sub_O (hWhigh hw1W))
          have hw1z_nA : ({w1, z} : B) ∉ A.image Prod.fst := fun h => by
            obtain ⟨q, hqA, hq1⟩ := mem_image.mp h
            have hqeq : q = ({u, z}, p.2) := card_le_one.mp (le_of_eq hacz1) q (mem_filter.mpr ⟨hqA, by rw [hq1]; simp⟩) _ (mem_filter.mpr ⟨hp_pair, by simp⟩)
            have hqfst : q.1 = ({u, z} : B) := congrArg Prod.fst hqeq
            have hw1_in : w1 ∈ ({u, z} : B) := by rw [← hqfst, hq1]; simp
            rcases mem_insert.mp hw1_in with h' | h'; exact huw1 h'; exact hzw1 (mem_singleton.mp h').symm
          have hcov_w1z := no_add hA hm hcard hw1z_P hw1z_nA
          have hw1_sub_z : used c A w1 \ used c A u ⊆ used c A z := fun j hj =>
            (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
          -- Even cleaner: F_u = univ \ used u (size 3) ⊆ used w1, and F_u ⊆ used z!
          -- Better: used z has size td z + ac z = 4, and used w1 has size 4, and p.2 ∈ used z \ used w1,
          -- and (used w1) \ (used u) (size 3) ⊆ used z (disjoint from {p.2} since p.2 ∈ used u)!
          -- Wait: used w1 ∪ used z = univ (size 7) while used w1 ∩ used z ≥ (used w1) \ (used u) (size 3) => 4 + 4 - 3 = 5 < 7!
          have hle_u4 : (used c A z).card ≤ 4 := by
            have := (hVF z hzVF).1; have := d_bound hC z; rw [used_card hc hA z]; omega
          have h3_sub : used c A w1 \ used c A u ⊆ used c A w1 ∩ used c A z := fun j hj =>
            mem_inter.mpr ⟨(mem_sdiff.mp hj).1, hw1_sub_z hj⟩
          have h3_card : 3 ≤ (used c A w1 \ used c A u).card := by
            have hsub : (univ : Finset I) \ used c A u ⊆ used c A w1 \ used c A u := fun j hj =>
              mem_sdiff.mpr ⟨(mem_union.mp (hcov1.symm ▸ mem_univ j)).resolve_right (mem_sdiff.mp hj).2, (mem_sdiff.mp hj).2⟩
            have hc' := card_le_card hsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, huu_4] at hc'; exact hc'
          have hun := card_union_add_card_inter (used c A w1) (used c A z)
          rw [hcov_w1z, card_univ, Fintype.card_fin] at hun
          have := card_le_card h3_sub; omega⟩
        exact ⟨hzO, hzw1, hzw2⟩
      obtain ⟨hz1O, hz1_nw1, hz1_nw2⟩ := hmate_O p1 z1 hp1 hp1_eq
      obtain ⟨hz2O, hz2_nw1, hz2_nw2⟩ := hmate_O p2 z2 hp2 hp2_eq
      have hO_eq : O = {u, w1, w2, z1, z2} := (eq_of_subset_of_card_le
        (by simp [insert_subset_iff, huO, hhigh_sub_O (hWhigh hw1W), hhigh_sub_O (hWhigh hw2W), hz1O, hz2O])
        (by rw [card_insert_of_notMem (by simp [huw1.symm, huw2.symm, huz1.symm, huz2.symm]),
                card_insert_of_notMem (by simp [hw12, hz1_nw1.symm, hz2_nw1.symm]),
                card_insert_of_notMem (by simp [hz1_nw2.symm, hz2_nw2.symm]),
                card_pair hz12, hO5])).symm
      obtain ⟨tu, htu⟩ := card_pos.mp (by change 0 < td M u; omega : 0 < ((Triples M).filter (u ∈ ·)).card)
      have htuT := (mem_filter.mp htu).1; have hu_tu := (mem_filter.mp htu).2
      have htu_nF : tu ∉ F := fun hf => (mem_sdiff.mp huO).2 (mem_biUnion.mpr ⟨tu, hf, hu_tu⟩)
      have hge2 := (hout tu (mem_sdiff.mpr ⟨htuT, htu_nF⟩)).2
      obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hu_tu, huO⟩)]; omega : 0 < ((tu ∩ O).erase u).card)
      have hwu := (mem_erase.mp hw).1; have hwtu := (mem_inter.mp (mem_erase.mp hw).2).1; have hwO := (mem_inter.mp (mem_erase.mp hw).2).2
      have hno_pair (v : V) (hp : ({u, v} : B) ∈ Pairs M) : v ∉ tu := fun hvtu => by
        have hne : ({u, v} : B) ≠ tu := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC tu htuT; rw [h] at c1; omega
        have hsub : ({u, v} : B) ⊆ ({u, v} : B) ∩ tu := by simp [hu_tu, hvtu]
        have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hp).1) tu (Core.subset hC (mem_filter.mp htuT).1) hne)
        rw [card_pair (mem_pair_ne hp)] at hc'; omega
      rw [hO_eq] at hwO; simp only [mem_insert, mem_singleton] at hwO
      rcases hwO with h | h | h | h | h
      · exact hwu h
      · exact hno_pair w1 (by rw [pair_comm]; exact (mem_sdiff.mp hrem1).1) (h ▸ hwtu)
      · exact hno_pair w2 (by rw [pair_comm]; exact (mem_sdiff.mp hrem2).1) (h ▸ hwtu)
      · exact hno_pair z1 (hp1_eq ▸ (hA.1 p1 (mem_filter.mp (mem_filter.mp hp1).1).1).1) (h ▸ hwtu)
      · exact hno_pair z2 (hp2_eq ▸ (hA.1 p2 (mem_filter.mp (mem_filter.mp hp2).1).1).1) (h ▸ hwtu)
    · -- No u ∈ W has td M u = 1 => every u ∈ W has td M u = 2, pd M u = 7; v9 ∈ O \ W => W = O.erase v9 (card 4), ∑_O td = 9!
      push Not at hex_td1
      have hall2 (u : V) (huW : u ∈ W) : td M u = 2 := by
        have := (mem_filter.mp (hWhigh huW)).2; have := d_bound hC u; have := td_pos_of_full hC u; have := hex_td1 u huW; omega
      obtain ⟨v9, hv9_td1⟩ := td_v9_eq1 hC
      have hv9O : v9 ∈ O := mem_sdiff.mpr ⟨mem_univ _, fun hv => by have := (hVF v9 hv).1; omega⟩
      have hv9_nW : v9 ∉ W := fun h => by have := hall2 v9 h; omega
      have hW_sub : W ⊆ O.erase v9 := fun u hu => mem_erase.mpr ⟨fun h => hv9_nW (h ▸ hu), hhigh_sub_O (hWhigh hu)⟩
      have hW4 : W.card = 4 := by have := card_le_card hW_sub; rw [card_erase_of_mem hv9O, hO5] at this; omega
      have hW_eq : W = O.erase v9 := eq_of_subset_of_card_le hW_sub (by rw [card_erase_of_mem hv9O, hO5, hW4])
      -- ∑_{O} td = 9 => |Triples M \ F| = 4: 1 triple tO ⊆ O and 3 triples with |t ∩ O| = 2!
      have hsum_out : ∑ t ∈ Triples M \ F, (t ∩ O).card = 9 := by
        have hsumO : ∑ v ∈ O, td M v = 9 := by
          rw [← add_sum_erase O (td M) hv9O, hv9_td1, ← hW_eq]
          calc 1 + ∑ v ∈ W, td M v = 1 + ∑ _v ∈ W, 2 := by congr 1; exact sum_congr rfl hall2
            _ = 9 := by rw [sum_const, smul_eq_mul, hW4]
        rw [← hsumO]
        have h1 : ∑ v ∈ O, td M v = ∑ t ∈ Triples M, (t ∩ O).card := by
          simp only [td, card_filter]; rw [Finset.sum_comm]; exact sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext v; simp [and_comm]
        rw [h1, ← sum_sdiff hFT]
        have hz : ∑ t ∈ F, (t ∩ O).card = 0 := sum_eq_zero fun t ht => card_eq_zero.mpr <|
          eq_empty_iff_forall_notMem.mpr fun x hx => (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_biUnion.mpr ⟨t, ht, (mem_inter.mp hx).1⟩)
        rw [hz, add_zero]
      let A3 := (Triples M \ F).filter fun t => (t ∩ O).card = 3
      let A2 := (Triples M \ F).filter fun t => (t ∩ O).card = 2
      have hpart : Triples M \ F = A3 ∪ A2 := by
        ext t; simp only [A3, A2, mem_union, mem_filter]
        refine ⟨fun ht => ?_, fun h => h.elim And.left And.left⟩
        have hge2 := (hout t ht).2; have hle3 := (card_le_card (inter_subset_left (s₁ := t) (s₂ := O))).trans (le_of_eq (h3_triples hC t (mem_sdiff.mp ht).1))
        by_cases h3' : (t ∩ O).card = 3; exact Or.inl ⟨ht, h3'⟩; exact Or.inr ⟨ht, by omega⟩
      have hdj32 : Disjoint A3 A2 := disjoint_left.mpr fun t h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsum_ab : 3 * A3.card + 2 * A2.card = 9 := by
        rw [hpart, sum_union hdj32] at hsum_out
        have h3s : ∑ t ∈ A3, (t ∩ O).card = 3 * A3.card := by calc _ = ∑ _t ∈ A3, 3 := sum_congr rfl fun t ht => (mem_filter.mp ht).2
          _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2s : ∑ t ∈ A2, (t ∩ O).card = 2 * A2.card := by calc _ = ∑ _t ∈ A2, 2 := sum_congr rfl fun t ht => (mem_filter.mp ht).2
          _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hA3_le2 : A3.card ≤ 2 := by
        by_contra! hge3
        obtain ⟨t1, ht1, t2, ht2, h12'⟩ := one_lt_card.mp (by omega : 1 < A3.card)
        obtain ⟨t3, ht3⟩ := card_pos.mp (by
          have hsub : ({t1, t2} : S) ⊆ A3 := by simp [insert_subset_iff, ht1, ht2]
          have := card_sdiff_add_card_eq_card hsub; rw [card_pair h12'] at this; omega : 0 < (A3 \ {t1, t2}).card)
        have ht3A := (mem_sdiff.mp ht3).1
        have h31 : t3 ≠ t1 := fun h => (mem_sdiff.mp ht3).2 (by simp [h])
        have h32 : t3 ≠ t2 := fun h => (mem_sdiff.mp ht3).2 (by simp [h])
        have hsubO (t : B) (ht : t ∈ A3) : t ⊆ O := by
          have heq : t ∩ O = t := eq_of_subset_of_card_le inter_subset_left (by rw [(mem_filter.mp ht).2, h3_triples hC t (mem_sdiff.mp (mem_filter.mp ht).1).1])
          exact heq ▸ inter_subset_right
        have hmeet1 (a b : B) (ha : a ∈ A3) (hb : b ∈ A3) (hab : a ≠ b) : (a ∩ b).card = 1 := by
          have hle := hlin_triples hC a (mem_sdiff.mp (mem_filter.mp ha).1).1 b (mem_sdiff.mp (mem_filter.mp hb).1).1 hab
          have hun := card_union_add_card_inter a b
          have hu5 := (card_le_card (union_subset (hsubO a ha) (hsubO b hb))).trans (le_of_eq hO5)
          rw [h3_triples hC a (mem_sdiff.mp (mem_filter.mp ha).1).1, h3_triples hC b (mem_sdiff.mp (mem_filter.mp hb).1).1] at hun; omega
        have hu_eq : t1 ∪ t2 = O := eq_of_subset_of_card_le (union_subset (hsubO t1 ht1) (hsubO t2 ht2)) (by
          have hun := card_union_add_card_inter t1 t2
          rw [h3_triples hC t1 (mem_sdiff.mp (mem_filter.mp ht1).1).1, h3_triples hC t2 (mem_sdiff.mp (mem_filter.mp ht2).1).1, hmeet1 t1 t2 ht1 ht2 h12'] at hun; omega)
        have hcov : t3 ⊆ (t3 ∩ t1) ∪ (t3 ∩ t2) := fun x hx => (mem_union.mp (hu_eq.symm ▸ hsubO t3 ht3A hx)).elim
          (fun h1 => mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩)) (fun h2 => mem_union_right _ (mem_inter.mpr ⟨hx, h2⟩))
        have hc' := (card_le_card hcov).trans (card_union_le _ _)
        rw [h3_triples hC t3 (mem_sdiff.mp (mem_filter.mp ht3A).1).1, hmeet1 t3 t1 ht3A ht1 h31, hmeet1 t3 t2 ht3A ht2 h32] at hc'; omega
      have hA3_1 : A3.card = 1 := by omega
      have hout4 : (Triples M \ F).card = 4 := by rw [hpart, card_union_of_disjoint hdj32]; omega
      obtain ⟨tO, htO_eq⟩ := card_eq_one.mp hA3_1
      have htO_A3 : tO ∈ A3 := by rw [htO_eq]; simp
      have htO_out : tO ∈ Triples M \ F := (mem_filter.mp htO_A3).1
      have htO_sub : tO ⊆ O := by
        have heq : tO ∩ O = tO := eq_of_subset_of_card_le inter_subset_left (by rw [(mem_filter.mp htO_A3).2, h3_triples hC tO (mem_sdiff.mp htO_out).1])
        exact heq ▸ inter_subset_right
      have htO_rest (t : B) (ht : t ∈ (Triples M \ F).erase tO) : (t ∩ O).card = 2 := by
        have htA2 : t ∈ A2 := (mem_union.mp (hpart ▸ (mem_erase.mp ht).2)).resolve_left fun h => (mem_erase.mp ht).1 (mem_singleton.mp (htO_eq ▸ h))
        exact (mem_filter.mp htA2).2
      -- Count pairs in W (card 4, C(4,2) = 6): EW ≥ 4, covered by Triples M \ F ≥ 4 => 8 ≤ 6!
      let EW := (HardEdges M (remaining M A) 7).filter fun e => e ⊆ W
      have hEW_ge4 : 4 ≤ EW.card := by
        have hsum : ∑ x ∈ W, ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card = ∑ e ∈ EW, (e ∩ W).card := by
          have h1 (x : V) : ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card = (EW.filter fun e => x ∈ e).card := by
            congr 1; ext e; simp only [EW, mem_filter]; tauto
          simp only [h1, card_filter]; rw [Finset.sum_comm]; exact sum_congr rfl fun e _ => by rw [← card_filter]; congr 1; ext x; simp [and_comm]
        have hlo : 8 ≤ ∑ x ∈ W, ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card := by
          calc 8 = ∑ _x ∈ W, 2 := by rw [sum_const, smul_eq_mul, hW4]
            _ ≤ _ := sum_le_sum hdeg2
        have hhi : ∑ e ∈ EW, (e ∩ W).card = 2 * EW.card := by
          calc _ = ∑ _e ∈ EW, 2 := sum_congr rfl fun e he => by rw [inter_eq_left.mpr (mem_filter.mp he).2, pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1]
            _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hcov_ge4 : 4 ≤ ((Triples M \ F).biUnion fun t => (t ∩ W).powersetCard 2).card := by
        have hdj : Set.PairwiseDisjoint (↑(Triples M \ F) : Set B) fun t => (t ∩ W).powersetCard 2 := by
          intro t1 ht1 t2 ht2 h12'; rw [Function.onFun, disjoint_left]; intro e he1 he2
          have h1 := mem_powersetCard.mp he1; have h2 := mem_powersetCard.mp he2
          have hc' := (card_le_card (subset_inter (h1.1.trans inter_subset_left) (h2.1.trans inter_subset_left))).trans
            (hlin_triples hC t1 (mem_sdiff.mp (mem_coe.mp ht1)).1 t2 (mem_sdiff.mp (mem_coe.mp ht2)).1 h12')
          omega
        rw [card_biUnion hdj, ← add_sum_erase _ _ htO_out]
        by_cases hv9_tO : v9 ∈ tO
        · have hc1 : ((tO ∩ W).powersetCard 2).card = 1 := by
            have heq : tO ∩ W = tO.erase v9 := by
              ext w; rw [hW_eq]; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2, htO_sub h1⟩⟩
            rw [heq, card_powersetCard, card_erase_of_mem hv9_tO, h3_triples hC tO (mem_sdiff.mp htO_out).1]; decide
          have hrest : ∑ t ∈ (Triples M \ F).erase tO, ((t ∩ W).powersetCard 2).card = 3 := by
            calc _ = ∑ _t ∈ (Triples M \ F).erase tO, 1 := sum_congr rfl fun t ht => by
                    have hv9_not : v9 ∉ t := fun h => by
                      have hsub : ({tO, t} : S) ⊆ (Triples M).filter (v9 ∈ ·) := by
                        simp [insert_subset_iff, (mem_sdiff.mp htO_out).1, hv9_tO, (mem_sdiff.mp (mem_erase.mp ht).2).1, h]
                      have hle := card_le_card hsub; rw [card_pair (mem_erase.mp ht).1.symm] at hle; change 2 ≤ td M v9 at hle; omega
                    have heq : t ∩ W = t ∩ O := by
                      ext w; rw [hW_eq]; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun he => hv9_not (he ▸ h1), h2⟩⟩
                    rw [heq, card_powersetCard, htO_rest t ht]; decide
              _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem htO_out, hout4]
          rw [hc1, hrest]
        · have hc1 : ((tO ∩ W).powersetCard 2).card = 3 := by
            have heq : tO ∩ W = tO := by
              ext w; rw [hW_eq]; simp only [mem_inter, mem_erase]; exact ⟨fun h => h.1, fun h => ⟨h, fun he => hv9_tO (he ▸ h), htO_sub h⟩⟩
            rw [heq, card_powersetCard, h3_triples hC tO (mem_sdiff.mp htO_out).1]; decide
          have hno : (((Triples M \ F).erase tO).filter (v9 ∉ ·)).Nonempty := card_pos.mp (by
            have hsp := card_filter_add_card_filter_not (s := (Triples M \ F).erase tO) (p := fun t => v9 ∈ t)
            have hle1 : (((Triples M \ F).erase tO).filter (v9 ∈ ·)).card ≤ 1 := by
              have := card_le_card (fun t ht => mem_filter.mpr ⟨(mem_sdiff.mp (mem_erase.mp (mem_filter.mp ht).1).2).1, (mem_filter.mp ht).2⟩ :
                ((Triples M \ F).erase tO).filter (v9 ∈ ·) ⊆ (Triples M).filter (v9 ∈ ·))
              change _ ≤ td M v9 at this; omega
            rw [card_erase_of_mem htO_out, hout4] at hsp; omega)
          obtain ⟨t1, ht1⟩ := hno
          have hc1' : ((t1 ∩ W).powersetCard 2).card = 1 := by
            have heq : t1 ∩ W = t1 ∩ O := by
              ext w; rw [hW_eq]; simp only [mem_inter, mem_erase]
              exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun he => (mem_filter.mp ht1).2 (he ▸ h1), h2⟩⟩
            rw [heq, card_powersetCard, htO_rest t1 (mem_filter.mp ht1).1]; decide
          have hge1 := (le_of_eq hc1'.symm).trans (single_le_sum (f := fun t => ((t ∩ W).powersetCard 2).card) (fun _ _ => Nat.zero_le _) (mem_filter.mp ht1).1)
          rw [hc1]; exact Nat.add_le_add_left hge1 3
      have hdj_EW : Disjoint EW ((Triples M \ F).biUnion fun t => (t ∩ W).powersetCard 2) := disjoint_left.mpr fun e he1 he2 => by
        obtain ⟨t, ht, het⟩ := mem_biUnion.mp he2
        have hp := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he1).1).1).1; have htT := (mem_sdiff.mp ht).1
        have h2 := mem_powersetCard.mp het
        have hne : e ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t htT; rw [h] at c1; omega
        have hc' := (card_le_card (subset_inter Subset.rfl (h2.1.trans inter_subset_left))).trans
          (Core.linear hC e (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp htT).1) hne)
        omega
      have hsub6 : EW ∪ ((Triples M \ F).biUnion fun t => (t ∩ W).powersetCard 2) ⊆ W.powersetCard 2 :=
        union_subset (fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2, pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1⟩)
          (biUnion_subset.mpr fun _ _ e he => mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans inter_subset_right, (mem_powersetCard.mp he).2⟩)
      have hcap := card_le_card hsub6; rw [card_union_of_disjoint hdj_EW, card_powersetCard, hW4] at hcap
      have h42 : (4 : ℕ).choose 2 = 6 := by decide
      omega
  -- Case B2: ∃ v ∈ W \ high M!
  obtain ⟨v, hvW, hv_nh⟩ : ∃ v ∈ W, v ∉ high M := by by_contra! hall; exact hWhigh hall
  have hrv5 : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
  obtain ⟨e1, he1, e2, he2, he12⟩ := one_lt_card.mp (by have := hdeg2 v hvW; omega :
    1 < ((HardEdges M (remaining M A) 7).filter fun e => v ∈ e ∧ e ⊆ W).card)
  obtain ⟨he1H, hv1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hv2, he2W⟩ := mem_filter.mp he2
  obtain ⟨h1, hvh1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hv1
  obtain ⟨h2, hvh2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hv2
  have hh12 : h1 ≠ h2 := fun h => he12 (he1_eq.trans (h ▸ he2_eq.symm))
  have hh1W : h1 ∈ W := he1W (by rw [he1_eq]; simp); have hh2W : h2 ∈ W := he2W (by rw [he2_eq]; simp)
  have hrem1 : ({v, h1} : B) ∈ remaining M A := he1_eq ▸ (mem_filter.mp he1H).1
  have hrem2 : ({v, h2} : B) ∈ remaining M A := he2_eq ▸ (mem_filter.mp he2H).1
  have hv_load3 : Load M (12 - 7) v = 3 ∧ h1 ∈ high M ∧ h2 ∈ high M := by
    have hlv : Load M (12 - 7) v ≤ 3 := by have := hload_le4 v hvW; have := (hload_eq4 v hvW).not.mpr hv_nh; omega
    have h7_1 := (mem_filter.mp he1H).2; rw [he1_eq, sum_pair hvh1.symm] at h7_1
    have h7_2 := (mem_filter.mp he2H).2; rw [he2_eq, sum_pair hvh2.symm] at h7_2
    have h14 := hload_le4 h1 hh1W; have h24 := hload_le4 h2 hh2W
    exact ⟨by omega, (hload_eq4 h1 hh1W).mp (by omega), (hload_eq4 h2 hh2W).mp (by omega)⟩
  have huv3 : (used c A v).card = 3 := by
    have := hv_load3.1; change td M v + (pd M v - 5) = 3 at this; have := rd_add_ac hA v; rw [used_card hc hA v]; omega
  have hh1_props : rd M A h1 = 5 ∧ 2 ≤ ac A h1 ∧ (used c A h1).card = 4 := by
    have hrh : rd M A h1 = 5 := (mem_filter.mp (hW hh1W)).2
    have := (mem_filter.mp hv_load3.2.1).2; have := pd_add_td_le_9 hC h8 h1; have := d_bound hC h1
    have := rd_add_ac hA h1; rw [used_card hc hA h1]; exact ⟨hrh, by omega, by omega⟩
  have hh1_used : used c A h1 = univ \ used c A v := by
    obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem1; have hu := no_add hA hm hcard heP heN
    have hdj : Disjoint (used c A v) (used c A h1) := by
      have h := card_union_add_card_inter (used c A v) (used c A h1)
      rw [hu, card_univ, Fintype.card_fin, huv3, hh1_props.2.2] at h
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    ext i; simp only [mem_sdiff, mem_univ, true_and]
    exact ⟨fun hi hv => disjoint_left.mp hdj hv hi, fun hnv => (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left hnv⟩
  have hmate_props (p : Entry) (z : V) (hp_ai : p ∈ ai A h1) (hp_eq : p.1 = {h1, z}) :
      4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧ p.2 ∈ used c A z ∧ p.2 ∉ used c A v ∧ z ∉ nb (remaining M A) v := by
    have hpA := (mem_filter.mp hp_ai).1
    have hp_pair : (({h1, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp_eq ⊢; rwa [← hp_eq]
    have hip_nv : p.2 ∉ used c A v := by have : p.2 ∈ used c A h1 := mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩); rw [hh1_used] at this; exact (mem_sdiff.mp this).2
    have hrz4 : 4 ≤ rd M A z := by have := swap_rd_le7 h8 hA hm hrem1 hp_pair hip_nv; omega
    have hrec := recolor_no_common_free7 h8 hA hm hrem1 hp_pair hip_nv
    have hv_sub : used c A v ⊆ used c A z := fun j hj => (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_left (by rw [hh1_used]; simp [hj])
    have hz_nnb : z ∉ nb (remaining M A) v := fun hnb => by
      obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hnb)
      have hzu : used c A z = univ := by rw [← union_eq_right.mpr hv_sub, no_add hA hm hcard heP heN]
      have h7z : (used c A z).card = 7 := by rw [hzu, card_univ, Fintype.card_fin]
      have := load_bound_nine hC h8 hc hA z; omega
    exact ⟨hrz4, hv_sub, mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩), hip_nv, hz_nnb⟩
  -- Subcase B2a: v ∈ VF (uses just 1 mate z1 of h1)!
  by_cases hvVF : v ∈ VF
  · obtain ⟨p1, hp1_ai⟩ := card_pos.mp (by change 0 < ac A h1; omega : 0 < (ai A h1).card)
    obtain ⟨z1, _, hp1_eq⟩ := ends (pair2 (hA.1 p1 (mem_filter.mp hp1_ai).1).1) (mem_filter.mp hp1_ai).2
    have hm1 := hmate_props p1 z1 hp1_ai hp1_eq
    have hv_td3 : td M v = 3 := by have := (hVF v hvVF).1; have := d_bound hC v; have := hv_load3.1; change td M v + (pd M v - 5) = 3 at this; omega
    have hv_pd5 : pd M v = 5 := by have := rd_add_ac hA v; have := hv_load3.1; change td M v + (pd M v - 5) = 3 at this; omega
    have hnb_eq_O : nb (remaining M A) v = O := eq_of_subset_of_card_le
      (fun w hw => mem_sdiff.mpr ⟨mem_univ _, fun hwVF => hno_pair_VF v hvVF w hwVF (mem_sdiff.mp (mem_nb.mp hw)).1⟩)
      (by rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) v]; change O.card ≤ rd M A v; omega)
    have hz1_VF : z1 ∈ VF := by by_contra h; exact hm1.2.2.2.2 (hnb_eq_O.symm ▸ mem_sdiff.mpr ⟨mem_univ _, h⟩)
    have hz1_ac1 : ac A z1 = 1 := by
      have hpos : 1 ≤ ac A z1 := card_pos.mpr ⟨p1, mem_filter.mpr ⟨(mem_filter.mp hp1_ai).1, by rw [hp1_eq]; simp⟩⟩
      have := (hVF z1 hz1_VF).2.1; have := rd_add_ac hA z1; have := hm1.1; omega
    have hz1_td3 : td M z1 = 3 := by have := (hVF z1 hz1_VF).1; have := d_bound hC z1; have := rd_add_ac hA z1; have := hm1.1; omega
    have hv_tc_sub : tc c v ⊆ tc c z1 := fun j hj => by
      rcases mem_union.mp (hm1.2.1 (mem_union_left _ hj)) with htc | hpc
      · exact htc
      · obtain ⟨q, hqA, hz1q, hqj⟩ := mem_pc.mp hpc
        have hqeq : q = p1 := card_le_one.mp (le_of_eq hz1_ac1) q (mem_filter.mpr ⟨hqA, hz1q⟩) p1 (mem_filter.mpr ⟨(mem_filter.mp hp1_ai).1, by rw [hp1_eq]; simp⟩)
        exact (hm1.2.2.2.1 (by rw [← hqeq, hqj]; exact mem_union_left _ hj)).elim
    have hz1_nv : z1 ≠ v := fun h => (mem_sdiff.mp hrem1).2 (mem_image.mpr ⟨p1, (mem_filter.mp hp1_ai).1, by rw [hp1_eq, h, pair_comm]⟩)
    have hall_F (w : V) (hwVF : w ∈ VF) (hw3 : td M w = 3) (T : ↑(Triples M)) (hwT : w ∈ T.1) : T.1 ∈ F :=
      (mem_filter.mp ((eq_of_subset_of_card_le (filter_subset_filter _ hFT) (by rw [htdF3 w hwVF]; exact le_of_eq hw3)).symm ▸ mem_filter.mpr ⟨T.2, hwT⟩)).1
    have hsub_t : (Triples M).filter (v ∈ ·) ⊆ (Triples M).filter (z1 ∈ ·) := fun t ht => by
      obtain ⟨htT, hvt⟩ := mem_filter.mp ht
      obtain ⟨T', hz1T', hc_eq⟩ := mem_tc.mp (hv_tc_sub (mem_tc.mpr ⟨⟨t, htT⟩, hvt, rfl⟩))
      have hTeq : (⟨t, htT⟩ : ↑(Triples M)) = T' := hc_F_inj (mem_filter.mpr ⟨mem_attach _ _, hall_F v hvVF hv_td3 ⟨t, htT⟩ hvt⟩)
        (mem_filter.mpr ⟨mem_attach _ _, hall_F z1 hz1_VF hz1_td3 T' hz1T'⟩) hc_eq.symm
      have hval : t = T'.1 := congrArg Subtype.val hTeq
      exact mem_filter.mpr ⟨htT, hval.symm ▸ hz1T'⟩
    obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by change 1 < td M v; omega : 1 < ((Triples M).filter (v ∈ ·)).card)
    have hsub2 : ({v, z1} : B) ⊆ t1 ∩ t2 := by simp [insert_subset_iff, (mem_filter.mp ht1).2, (mem_filter.mp ht2).2, (mem_filter.mp (hsub_t ht1)).2, (mem_filter.mp (hsub_t ht2)).2]
    have hc' := (card_le_card hsub2).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 ht12)
    rw [card_pair hz1_nv.symm] at hc'; omega
  -- Subcase B2b: v ∈ O! Every mate z of h1 lies in O \ {v, h1, h2} (card 2), forcing ac A h1 = 2, td M h1 = 2, O = {v, h1, h2, z1, z2}!
  · have hvO : v ∈ O := mem_sdiff.mpr ⟨mem_univ _, hvVF⟩
    have hh1O : h1 ∈ O := hhigh_sub_O hv_load3.2.1; have hh2O : h2 ∈ O := hhigh_sub_O hv_load3.2.2
    have hnot_VF (p : Entry) (z : V) (hp_ai : p ∈ ai A h1) (hp_eq : p.1 = {h1, z}) : z ∈ O ∧ z ≠ v ∧ z ≠ h1 ∧ z ≠ h2 := by
      have hm := hmate_props p z hp_ai hp_eq
      have hzv : z ≠ v := fun h => (mem_sdiff.mp hrem1).2 (mem_image.mpr ⟨p, (mem_filter.mp hp_ai).1, by rw [hp_eq, h, pair_comm]⟩)
      have hzh1 : z ≠ h1 := (mem_pair_ne (hp_eq ▸ (hA.1 p (mem_filter.mp hp_ai).1).1)).symm
      have hzh2 : z ≠ h2 := fun h => hm.2.2.2.2 (h ▸ mem_nb.mpr hrem2)
      refine ⟨mem_sdiff.mpr ⟨mem_univ _, fun hzVF => ?_⟩, hzv, hzh1, hzh2⟩
      have hacz1 : ac A z = 1 := by
        have hpos : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨(mem_filter.mp hp_ai).1, by rw [hp_eq]; simp⟩⟩
        have := (hVF z hzVF).2.1; have := rd_add_ac hA z; have := hm.1; omega
      have hpz5 : pd M z = 5 := by have := (hVF z hzVF).2.1; have := rd_add_ac hA z; have := hm.1; omega
      have hnbP_eq : nb (Pairs M) z = O := eq_of_subset_of_card_le
        (fun w hw => mem_sdiff.mpr ⟨mem_univ _, fun hwVF => hno_pair_VF z hzVF w hwVF (mem_nb.mp hw)⟩)
        (by rw [nb_card (E := Pairs M) (fun _ => pair2) z]; change O.card ≤ pd M z; omega)
      have hvz_P : ({v, z} : B) ∈ Pairs M := by rw [pair_comm]; exact mem_nb.mp (hnbP_eq.symm ▸ hvO)
      have hvz_nA : ({v, z} : B) ∉ A.image Prod.fst := fun h => by
        obtain ⟨q, hqA, hq1⟩ := mem_image.mp h
        have hqeq : q = p := card_le_one.mp (le_of_eq hacz1) q (mem_filter.mpr ⟨hqA, by rw [hq1]; simp⟩) p (mem_filter.mpr ⟨(mem_filter.mp hp_ai).1, by rw [hp_eq]; simp⟩)
        have hv_in : v ∈ ({h1, z} : B) := by rw [← hp_eq, ← hqeq, hq1]; simp
        rcases mem_insert.mp hv_in with h' | h'; exact hvh1 h'.symm; exact hzv (mem_singleton.mp h').symm
      exact hm.2.2.2.2 (mem_nb.mpr (mem_sdiff.mpr ⟨hvz_P, hvz_nA⟩))
    -- Map ai A h1 injectively into O \ {v, h1, h2} (card 2) => ac A h1 ≤ 2 => ac A h1 = 2, td M h1 = 2!
    have hac_le2 : ac A h1 ≤ 2 := by
      have hsub : (ai A h1).image (fun p => p.1.erase h1) ⊆ (O \ {v, h1, h2}).image singleton := fun s hs => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
        obtain ⟨z, hzh1, hp1⟩ := ends (pair2 (hA.1 p (mem_filter.mp hp).1).1) (mem_filter.mp hp).2
        obtain ⟨hzO, hzv, _, hzh2⟩ := hnot_VF p z hp hp1
        have her : p.1.erase h1 = {z} := by rw [hp1, erase_insert (by simp [hzh1.symm])]
        rw [her]; exact mem_image.mpr ⟨z, mem_sdiff.mpr ⟨hzO, by simp [hzv, hzh1, hzh2]⟩, rfl⟩
      have hinj : Set.InjOn (fun p : Entry => p.1.erase h1) (ai A h1 : Set Entry) := fun p1 h1' p2 h2' heq => by
        by_contra hne; dsimp only at heq
        have hp1_eq := (insert_erase (mem_filter.mp h1').2).symm; have hp2_eq := (insert_erase (mem_filter.mp h2').2).symm
        exact (hA.2 p1 (mem_filter.mp h1').1 p2 (mem_filter.mp h2').1 hne).1 (hp1_eq.trans (by rw [heq]; exact hp2_eq.symm))
      have hc' := (card_image_of_injOn hinj) ▸ (card_le_card hsub).trans card_image_le
      have h3sub : ({v, h1, h2} : B) ⊆ O := by simp [insert_subset_iff, hvO, hh1O, hh2O]
      rw [card_sdiff_of_subset h3sub, hO5, card_insert_of_notMem (by simp [hvh1.symm, hvh2.symm]), card_pair hh12] at hc'
      exact hc'
    have hac2 : ac A h1 = 2 := by omega
    have htdh1_2 : td M h1 = 2 := by have := (mem_filter.mp hv_load3.2.1).2; have := rd_add_ac hA h1; have := d_bound hC h1; omega
    obtain ⟨p1, p2, hp12, hai_eq⟩ := card_eq_two.mp hac2
    have hp1_ai : p1 ∈ ai A h1 := by rw [hai_eq]; simp
    have hp2_ai : p2 ∈ ai A h1 := by rw [hai_eq]; simp
    obtain ⟨z1, hh1z1, hp1_eq⟩ := ends (pair2 (hA.1 p1 (mem_filter.mp hp1_ai).1).1) (mem_filter.mp hp1_ai).2
    obtain ⟨z2, hh1z2, hp2_eq⟩ := ends (pair2 (hA.1 p2 (mem_filter.mp hp2_ai).1).1) (mem_filter.mp hp2_ai).2
    have hz12 : z1 ≠ z2 := fun h => (hA.2 p1 (mem_filter.mp hp1_ai).1 p2 (mem_filter.mp hp2_ai).1 hp12).1 (hp1_eq.trans (h ▸ hp2_eq.symm))
    obtain ⟨hz1O, hz1_nv, _, hz1_nh2⟩ := hnot_VF p1 z1 hp1_ai hp1_eq
    obtain ⟨hz2O, hz2_nv, _, hz2_nh2⟩ := hnot_VF p2 z2 hp2_ai hp2_eq
    have hO_eq : O = {v, h1, h2, z1, z2} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hvO, hh1O, hh2O, hz1O, hz2O])
      (by rw [card_insert_of_notMem (by simp [hvh1.symm, hvh2.symm, hz1_nv.symm, hz2_nv.symm]),
              card_insert_of_notMem (by simp [hh12, hh1z1.symm, hh1z2.symm]),
              card_insert_of_notMem (by simp [hz1_nh2.symm, hz2_nh2.symm]), card_pair hz12, hO5])).symm
    obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by change 1 < td M h1; omega : 1 < ((Triples M).filter (h1 ∈ ·)).card)
    have h_in_h2 (t : B) (ht : t ∈ (Triples M).filter (h1 ∈ ·)) : h2 ∈ t := by
      obtain ⟨htT, hh1t⟩ := mem_filter.mp ht
      have htnF : t ∉ F := fun hf => (mem_sdiff.mp hh1O).2 (mem_biUnion.mpr ⟨t, hf, hh1t⟩)
      have hge2 := (hout t (mem_sdiff.mpr ⟨htT, htnF⟩)).2
      obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hh1t, hh1O⟩)]; omega : 0 < ((t ∩ O).erase h1).card)
      have hwh1 := (mem_erase.mp hw).1; have hwt := (mem_inter.mp (mem_erase.mp hw).2).1; have hwO := (mem_inter.mp (mem_erase.mp hw).2).2
      have hno_pair (u : V) (hp : ({h1, u} : B) ∈ Pairs M) : u ∉ t := fun hut => by
        have hne : ({h1, u} : B) ≠ t := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t htT; rw [h] at c1; omega
        have hsub : ({h1, u} : B) ⊆ ({h1, u} : B) ∩ t := by simp [hh1t, hut]
        have hc' := (card_le_card hsub).trans (Core.linear hC _ (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp htT).1) hne)
        rw [card_pair (mem_pair_ne hp)] at hc'; omega
      rw [hO_eq] at hwO; simp only [mem_insert, mem_singleton] at hwO
      rcases hwO with h | h | h | h | h
      · exact (hno_pair v (by rw [pair_comm]; exact (mem_sdiff.mp hrem1).1) (h ▸ hwt)).elim
      · exact (hwh1 h).elim
      · rwa [← h]
      · exact (hno_pair z1 (hp1_eq ▸ (hA.1 p1 (mem_filter.mp hp1_ai).1).1) (h ▸ hwt)).elim
      · exact (hno_pair z2 (hp2_eq ▸ (hA.1 p2 (mem_filter.mp hp2_ai).1).1) (h ▸ hwt)).elim
    have hsub : ({h1, h2} : B) ⊆ t1 ∩ t2 := by simp [insert_subset_iff, (mem_filter.mp ht1).2, (mem_filter.mp ht2).2, h_in_h2 t1 ht1, h_in_h2 t2 ht2]
    have hc' := (card_le_card hsub).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 ht12)
    rw [card_pair hh12] at hc'; omega

theorem fano_solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro L M hC h8 _hex8 h12 hfano
  change ∀ v, pd M v ≤ 8 at h8
  change (Triples M).card ≤ 12 at h12
  obtain ⟨F, hFT, hF7, hVF7, htdF3⟩ := hfano
  have hfull12 : (Triples M).card = 12 → ((Triples M).biUnion id).card = 12 := fun _ => by
    have htr : Triples M = Triples L := Core.triples hC; rw [htr]; exact Core.full hC
  obtain ⟨c, hc, hpaired⟩ := E19SevenPalette.seven_coloring (Triples M) h12 hfull12 (h3_triples hC) (hlin_triples hC)
  obtain ⟨A, hA, hm, hcard⟩ := best c
  have hdeg5 := fano_deg5 hC h8 h12 hFT hF7 hVF7 htdF3 hc hpaired hA hm hcard
  have hforest := fano_forest hC h8 hFT hF7 hVF7 htdF3 hc hA hm hcard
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

end E19SevenPairedAbsorption

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 :=
  E19SevenPairedAbsorption.fano_solution
