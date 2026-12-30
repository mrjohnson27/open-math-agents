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

/-- If `2 * td M h + pd M h = 11` and `{h, u} ∉ Pairs M` (`u ≠ h`), then `h, u` share a triple of `M`. -/
private lemma one_eleven_exact_cover {L M : S} (hC : Core L M) {h u : V}
    (h11 : 2 * td M h + pd M h = 11) (huh : u ≠ h) (hnp : ({h, u} : B) ∉ Pairs M) :
    ∃ t ∈ Triples M, h ∈ t ∧ u ∈ t := by
  let Th := (Triples M).filter (h ∈ ·)
  have hdisj : (Th : Set B).PairwiseDisjoint fun t => t.erase h := by
    intro t1 ht1 t2 ht2 h12
    rw [Function.onFun, disjoint_left]; intro w hw1 hw2
    have hsub : ({h, w} : B) ⊆ t1 ∩ t2 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
    have hc' := (card_le_card hsub).trans (hlin_triples hC t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 h12)
    rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
  let Cov := Th.biUnion fun t => t.erase h
  have hCov_card : Cov.card = 2 * td M h := by
    dsimp [Cov]; rw [card_biUnion hdisj]
    calc _ = ∑ _t ∈ Th, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2, h3_triples hC t (mem_filter.mp ht).1]
      _ = 2 * td M h := by rw [sum_const, smul_eq_mul, mul_comm]
  have hdj : Disjoint Cov (nb (Pairs M) h) := disjoint_left.mpr fun w hwC hwP => by
    obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hwC
    have hp := mem_nb.mp hwP
    have hne : ({h, w} : B) ≠ t := fun h' => by have c1 := pair2 hp; have c2 := h3_triples hC t (mem_filter.mp ht).1; rw [h'] at c1; omega
    have hsub : ({h, w} : B) ⊆ ({h, w} : B) ∩ t := by simp [(mem_filter.mp ht).2, (mem_erase.mp hwt).2]
    have hc' := (card_le_card hsub).trans
      (Core.linear hC {h, w} (Core.subset hC (mem_filter.mp hp).1) t (Core.subset hC (mem_filter.mp (mem_filter.mp ht).1).1) hne)
    rw [card_pair (mem_pair_ne hp)] at hc'; omega
  have hsub11 : Cov ∪ nb (Pairs M) h ⊆ (univ : B).erase h := union_subset
    (fun w hw => by obtain ⟨_, _, hwt⟩ := mem_biUnion.mp hw; exact mem_erase.mpr ⟨(mem_erase.mp hwt).1, mem_univ _⟩)
    (fun w hw => mem_erase.mpr ⟨(mem_pair_ne (mem_nb.mp hw)).symm, mem_univ _⟩)
  have heq11 : Cov ∪ nb (Pairs M) h = (univ : B).erase h :=
    eq_of_subset_of_card_le hsub11 (by
      rw [card_union_of_disjoint hdj, hCov_card, nb_card (E := Pairs M) (fun _ he => pair2 he) h,
          card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin]; change 11 ≤ 2 * td M h + pd M h; omega)
  have hu_Cov : u ∈ Cov := (mem_union.mp (heq11.symm ▸ mem_erase.mpr ⟨huh, mem_univ u⟩)).resolve_right (fun hnb => hnp (mem_nb.mp hnb))
  obtain ⟨t, ht, hut⟩ := mem_biUnion.mp hu_Cov
  exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2, (mem_erase.mp hut).2⟩

set_option maxHeartbeats 1600000 in
/-- Part 1 (`|high M| = 4`): `∀ x, rd M A x ≤ 5` for OneEleven at max pair degree 8. -/
private lemma one_eleven_deg5_hi4 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    (hT12 : (Triples M).card = 12) {tstar : B} (htstar : tstar ∈ Triples M)
    (hmeet_all : ∀ u ∈ (Triples M).erase tstar, (tstar ∩ u).Nonempty)
    (hsum_tstar : ∑ w ∈ tstar, td M w = 14)
    (htstar_td4 : ∀ w ∈ tstar, 4 ≤ td M w)
    (htstar_pd3 : ∀ w ∈ tstar, pd M w ≤ 3)
    (hU_td3 : ∀ u ∈ (univ : B) \ tstar, td M u ≤ 3)
    {v8 : V} (hv8_h : v8 ∈ high M) (hv8_td1 : td M v8 = 1) (hv8_pd8 : pd M v8 = 8)
    (hhi_sub_U : high M ⊆ (univ : B) \ tstar) (hhi4 : (high M).card = 4)
    (hhi_rest : ∀ h ∈ (high M).erase v8, td M h = 2 ∧ pd M h = 7)
    (hU_rest : ∀ u ∈ ((univ : B) \ tstar) \ high M, td M u = 3 ∧ pd M u ≤ 5)
    {c : Paint M 7} (hc : Proper c)
    (hpaired : ∀ i : I, ((Triples M).attach.filter fun T => c T = i).card ≤ 2)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card) :
    ∀ x : V, rd M A x ≤ 5 := by
  let U := (univ : B) \ tstar
  have htstar3 : tstar.card = 3 := h3_triples hC tstar htstar
  have hU9 : U.card = 9 := by dsimp [U]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, htstar3]
  have hT_split (t : B) (ht : t ∈ (Triples M).erase tstar) : (t ∩ tstar).card = 1 ∧ (t ∩ U).card = 2 := by
    have hge1 : 1 ≤ (t ∩ tstar).card := card_pos.mpr (by rw [inter_comm]; exact hmeet_all t ht)
    have hle1 : (t ∩ tstar).card ≤ 1 := hlin_triples hC t (mem_erase.mp ht).2 tstar htstar (mem_erase.mp ht).1
    have h1 : (t ∩ tstar).card = 1 := by omega
    have hsp := card_sdiff_add_card_inter t tstar
    have heq : t \ tstar = t ∩ U := by ext w; simp [U]
    rw [heq, h1, h3_triples hC t (mem_erase.mp ht).2] at hsp
    exact ⟨h1, by omega⟩
  -- Color of tstar is a singleton color class in Triples M!
  let Tstar : ↑(Triples M) := ⟨tstar, htstar⟩
  have hctstar_sing : ∀ T : ↑(Triples M), c T = c Tstar → T = Tstar := fun T hEq => by
    by_contra hne
    have hne1 : T.1 ≠ tstar := fun h => hne (Subtype.ext h)
    exact hc T Tstar hne (by rw [inter_comm]; exact hmeet_all T.1 (mem_erase.mpr ⟨hne1, T.2⟩)) hEq
  intro x
  by_cases hxh : x ∈ high M
  · by_contra! hgt5
    have hrx6 : rd M A x = 6 := by have := degree_six_bound hC h8 hc hpaired hA hm hcard x; omega
    have hxU : x ∈ U := hhi_sub_U hxh
    have hpx_tdx : (x = v8 ∧ td M x = 1 ∧ pd M x = 8 ∧ ac A x = 2) ∨ (x ≠ v8 ∧ td M x = 2 ∧ pd M x = 7 ∧ ac A x = 1) := by
      have hrac := rd_add_ac hA x
      by_cases hxv : x = v8
      · subst hxv; exact Or.inl ⟨rfl, hv8_td1, hv8_pd8, by omega⟩
      · obtain ⟨ht2, hp7⟩ := hhi_rest x (mem_erase.mpr ⟨hxv, hxh⟩)
        exact Or.inr ⟨hxv, ht2, hp7, by omega⟩
    have hux3 : (used c A x).card = 3 := by
      rw [used_card hc hA x]; rcases hpx_tdx with ⟨_, h1, _, h2⟩ | ⟨_, h1, _, h2⟩ <;> omega
    let Fx := (univ : Finset I) \ used c A x
    have hFx4 : Fx.card = 4 := by dsimp [Fx]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
    let Y := nb (remaining M A) x
    have hY6 : Y.card = 6 := by dsimp [Y]; rw [nb_card (E := remaining M A) (fun _ he => pair2 (mem_sdiff.mp he).1) x]; exact hrx6
    have hxY : x ∉ Y := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
    let Yts := Y ∩ tstar
    let YU := Y ∩ U
    have hY_sp : Yts.card + YU.card = 6 := by
      have hd : Disjoint Yts YU := disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      have hu : Yts ∪ YU = Y := by ext w; simp only [Yts, YU, U, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      rw [← card_union_of_disjoint hd, hu, hY6]
    -- x's td triples hit td distinct vertices of tstar, none in Yts => Yts.card + td M x ≤ 3!
    have hYts_le : Yts.card + td M x ≤ 3 := by
      let Tx := (Triples M).filter (x ∈ ·)
      have hex (t : ↑Tx) : ∃ w ∈ tstar, w ∈ t.1 := by
        have hne : t.1 ≠ tstar := fun h => (mem_sdiff.mp hxU).2 (h ▸ (mem_filter.mp t.2).2)
        obtain ⟨w, hw⟩ := hmeet_all t.1 (mem_erase.mpr ⟨hne, (mem_filter.mp t.2).1⟩)
        exact ⟨w, (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩
      choose f hf1 hf2 using hex
      have hinj : Function.Injective f := fun t1 t2 heq => Subtype.ext <| by
        by_contra h12'
        have hne : x ≠ f t1 := fun h => (mem_sdiff.mp hxU).2 (h ▸ hf1 t1)
        have hsub : ({x, f t1} : B) ⊆ t1.1 ∩ t2.1 := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp t1.2).2, (mem_filter.mp t2.2).2⟩
          · exact mem_inter.mpr ⟨hf2 t1, heq ▸ hf2 t2⟩
        have hc' := (card_le_card hsub).trans (hlin_triples hC t1.1 (mem_filter.mp t1.2).1 t2.1 (mem_filter.mp t2.2).1 h12')
        rw [card_pair hne] at hc'; omega
      let Hit := Tx.attach.image f
      have hHit_c : Hit.card = td M x := by rw [card_image_of_injective _ hinj, card_attach]
      have hHit_sub : Hit ⊆ tstar := fun w hw => by obtain ⟨t, _, rfl⟩ := mem_image.mp hw; exact hf1 t
      have hdj : Disjoint Yts Hit := disjoint_left.mpr fun w hw1 hw2 => by
        obtain ⟨t, _, rfl⟩ := mem_image.mp hw2
        have hp := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw1).1)).1
        have htT := (mem_filter.mp t.2).1
        have hne : ({x, f t} : B) ≠ t.1 := fun h => by have c1 := pair2 hp; have c2 := h3_triples hC t.1 htT; rw [h] at c1; omega
        have hsub : ({x, f t} : B) ⊆ ({x, f t} : B) ∩ t.1 := by simp [(mem_filter.mp t.2).2, hf2 t]
        have hc' := (card_le_card hsub).trans
          (Core.linear hC {x, f t} (Core.subset hC (mem_filter.mp hp).1) t.1 (Core.subset hC (mem_filter.mp htT).1) hne)
        rw [card_pair (mem_pair_ne hp)] at hc'; omega
      have hc' := card_le_card (union_subset (inter_subset_right : Yts ⊆ tstar) hHit_sub)
      rw [card_union_of_disjoint hdj, hHit_c, htstar3] at hc'; exact hc'
    -- Incidence count on Y × Fx:
    let P := A.filter fun p => p.2 ∈ Fx ∧ (p.1 ∩ Y).Nonempty
    let TF := (Triples M).attach.filter fun T => c T ∈ Fx
    let TF_out := TF.erase Tstar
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
        exact sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
      have hsw2 : ∑ y ∈ Y, (P.filter fun p => y ∈ p.1).card = ∑ p ∈ P, (p.1 ∩ Y).card := by
        simp only [card_filter]; rw [Finset.sum_comm]
        exact sum_congr rfl fun p _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
      rw [hsw1, hsw2] at hsum; omega
    -- Structure of P: every p ∈ P hits Y in 1 vertex and Z := (high M).erase x \ Y in 1 vertex!
    let Z := ((high M).erase x) \ Y
    have hP_struct (p : Entry) (hp : p ∈ P) :
        (p.1 ∩ Y).card = 1 ∧ ∃ y ∈ Y, ∃ z ∈ Z, p.1 = {y, z} ∧ 5 ≤ rd M A z := by
      obtain ⟨hpA, hiFx, ⟨y, hy⟩⟩ := mem_filter.mp hp
      obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
      obtain ⟨z, hyz, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hyp
      have hp_pair : (({y, z} : B), p.2) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 ⊢; rwa [← hp1]
      have hrz5 : 5 ≤ rd M A z := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2; omega
      have hacz1 : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by rw [hp1]; simp⟩⟩
      have hzh : z ∈ high M := by
        by_contra hnh
        have hpd_le5 : pd M z ≤ 5 := by
          by_cases hzU : z ∈ U
          · exact (hU_rest z (mem_sdiff.mpr ⟨hzU, hnh⟩)).2
          · have hzts : z ∈ tstar := by by_contra h'; exact hzU (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
            have := htstar_pd3 z hzts; omega
        have := rd_add_ac hA z; omega
      have hzx : z ≠ x := fun h =>
        (mem_sdiff.mp hiFx).2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, by rw [hp1, h]; simp, rfl⟩))
      have hz_nY : z ∉ Y := fun hzY => by
        have hp_pair' : (({z, y} : B), p.2) ∈ A := by rwa [pair_comm]
        have hry5 : 5 ≤ rd M A y := by have := swap_rd_le7 h8 hA hm (mem_nb.mp hzY) hp_pair' (mem_sdiff.mp hiFx).2; omega
        have hrec := recolor_no_common_free7 h8 hA hm (mem_nb.mp hyY) hp_pair (mem_sdiff.mp hiFx).2
        have hFx_y : Fx ⊆ used c A y := fun j hj => by
          obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hyY)
          exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
        have hFx_z : Fx ⊆ used c A z := fun j hj => by
          obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hzY)
          exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ j)).resolve_left (mem_sdiff.mp hj).2
        have hint4 : 4 ≤ (used c A y ∩ used c A z).card := by rw [← hFx4]; exact card_le_card (subset_inter hFx_y hFx_z)
        have hun := card_union_add_card_inter (used c A y) (used c A z)
        rw [hrec, card_univ, Fintype.card_fin] at hun
        have := load_bound_nine hC h8 hc hA y; have := load_bound_nine hC h8 hc hA z; omega
      have h1 : (p.1 ∩ Y).card = 1 := by
        have heq : p.1 ∩ Y = {y} := by
          ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hwY⟩ => h.resolve_right (fun h' => hz_nY (h' ▸ hwY)), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
        rw [heq, card_singleton]
      exact ⟨h1, y, hyY, z, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzx, hzh⟩, hz_nY⟩, hp1, hrz5⟩
    have hP_eq_sum : ∑ p ∈ P, (p.1 ∩ Y).card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
      have h1 : ∑ p ∈ P, (p.1 ∩ Y).card = ∑ p ∈ P, (p.1 ∩ Z).card := sum_congr rfl fun p hp => by
        obtain ⟨hc1, y, hyY, z, hzZ, hp1, _⟩ := hP_struct p hp
        have hy_nZ : y ∉ Z := fun h => (mem_sdiff.mp h).2 hyY
        have heq : p.1 ∩ Z = {z} := by
          ext w; rw [hp1]; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hwZ⟩ => h.resolve_left (fun h' => hy_nZ (h' ▸ hwZ)), fun h => ⟨Or.inr h, h ▸ hzZ⟩⟩
        rw [hc1, heq, card_singleton]
      rw [h1]
      have h2 (p : Entry) : (p.1 ∩ Z).card = (Z.filter (· ∈ p.1)).card := by congr 1; ext z; simp [and_comm]
      simp only [h2, card_filter]; rw [Finset.sum_comm]
    have hPz_le_ac (z : V) (hz : z ∈ Z) :
        (P.filter fun p => z ∈ p.1).card ≤ ac A z ∧
        ((P.filter fun p => z ∈ p.1).Nonempty → 5 ≤ rd M A z ∧ (P.filter fun p => z ∈ p.1).card ≤ pd M z - 5) := by
      have hsub : P.filter (fun p => z ∈ p.1) ⊆ ai A z := fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
      refine ⟨card_le_card hsub, fun hne => ?_⟩
      obtain ⟨p, hp⟩ := hne
      obtain ⟨_, y, hyY, z', hz'Z, hp1, hrz'⟩ := hP_struct p (mem_filter.mp hp).1
      have hz_nY : z ∉ Y := (mem_sdiff.mp hz).2
      have hz_eq : z' = z := by
        have hzp := (mem_filter.mp hp).2; rw [hp1] at hzp
        exact (mem_singleton.mp ((mem_insert.mp hzp).resolve_left (fun h => hz_nY (h ▸ hyY)))).symm
      have hrz5 : 5 ≤ rd M A z := hz_eq ▸ hrz'
      have := rd_add_ac hA z; have hle_ac := card_le_card hsub; change (P.filter fun p => z ∈ p.1).card ≤ ac A z at hle_ac
      exact ⟨hrz5, by omega⟩
    have hPz_cap (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ (if z = v8 then 3 else 2) := by
      by_cases hne : (P.filter fun p => z ∈ p.1).Nonempty
      · have hle := ((hPz_le_ac z hz).2 hne).2
        by_cases hzv : z = v8
        · subst hzv; simp; omega
        · simp [hzv]; have := (hhi_rest z (mem_erase.mpr ⟨hzv, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)).2; omega
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
    have hP_bound_base : ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card ≤ (if x = v8 then 6 else 7) := by
      have hZ_sub : Z ⊆ (high M).erase x := sdiff_subset
      have h1 := sum_le_sum hPz_cap
      have h2 := sum_le_sum_of_subset (f := fun z => if z = v8 then 3 else 2) hZ_sub
      by_cases hxv : x = v8
      · simp only [hxv, ↓reduceIte]; rw [hxv] at h2
        have h3 : ∑ z ∈ (high M).erase v8, (if z = v8 then 3 else 2) = 6 := by
          calc _ = ∑ _z ∈ (high M).erase v8, 2 := sum_congr rfl fun z hz => by simp [(mem_erase.mp hz).1]
            _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv8_h, hhi4]
        omega
      · simp only [hxv, ↓reduceIte]
        have hv8_in : v8 ∈ (high M).erase x := mem_erase.mpr ⟨Ne.symm hxv, hv8_h⟩
        have h3 : ∑ z ∈ (high M).erase x, (if z = v8 then 3 else 2) = 7 := by
          rw [← add_sum_erase _ _ hv8_in]; simp only [↓reduceIte]
          have h4 : ∑ z ∈ ((high M).erase x).erase v8, (if z = v8 then 3 else 2) = 4 := by
            calc _ = ∑ _z ∈ ((high M).erase x).erase v8, 2 := sum_congr rfl fun z hz => by simp [(mem_erase.mp hz).1]
              _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv8_in, card_erase_of_mem hxh, hhi4]
          omega
        omega
    -- Cardinality bound on TF_out: ≤ 6 if Tstar ∈ TF, else ≤ 8!
    have hTFout_card : TF_out.card ≤ (if Tstar ∈ TF then 6 else 8) := by
      by_cases hts : Tstar ∈ TF
      · simp only [hts, ↓reduceIte]
        have hbi : TF_out = (Fx.erase (c Tstar)).biUnion fun i => (Triples M).attach.filter (fun T => c T = i) := by
          ext T; simp only [TF_out, TF, mem_erase, mem_biUnion, mem_filter, mem_attach, true_and]
          refine ⟨fun ⟨hne, hcF⟩ => ⟨c T, ⟨fun heq => hne (hctstar_sing T heq), hcF⟩, rfl⟩,
            fun ⟨i, ⟨hi_ne, hiF⟩, hci⟩ => ⟨fun heq => hi_ne (hci ▸ congrArg c heq), hci ▸ hiF⟩⟩
        rw [hbi]
        calc _ ≤ ∑ i ∈ Fx.erase (c Tstar), ((Triples M).attach.filter fun T => c T = i).card := card_biUnion_le
          _ ≤ ∑ _i ∈ Fx.erase (c Tstar), 2 := sum_le_sum fun i _ => hpaired i
          _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_filter.mp hts).2, hFx4]
      · simp only [hts, ↓reduceIte]
        have hbi : TF_out = Fx.biUnion fun i => (Triples M).attach.filter (fun T => c T = i) := by
          ext T; simp only [TF_out, TF, mem_erase, mem_biUnion, mem_filter, mem_attach, true_and]
          refine ⟨fun ⟨_, hcF⟩ => ⟨c T, hcF, rfl⟩,
            fun ⟨i, hiF, hci⟩ => ⟨fun heq => hts (mem_filter.mpr ⟨mem_attach _ _, heq ▸ hci ▸ hiF⟩), hci ▸ hiF⟩⟩
        rw [hbi]
        calc _ ≤ ∑ i ∈ Fx, ((Triples M).attach.filter fun T => c T = i).card := card_biUnion_le
          _ ≤ ∑ _i ∈ Fx, 2 := sum_le_sum fun i _ => hpaired i
          _ = 8 := by rw [sum_const, smul_eq_mul, hFx4]
    -- Helper: for any a ∈ tstar, triples in TF_out through a are pairwise disjoint on YU!
    have hdisj_a (a : V) (ha : a ∈ tstar) :
        ∑ T ∈ TF_out.filter (fun T => a ∈ T.1), (T.1 ∩ YU).card ≤ YU.card := by
      have hdj : ((TF_out.filter fun T => a ∈ T.1) : Set ↑(Triples M)).PairwiseDisjoint fun T => T.1 ∩ YU := by
        intro T1 h1 T2 h2 h12; rw [Function.onFun, disjoint_left]; intro w hw1 hw2
        have hwa : w ≠ a := fun h => (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hw1).2).2).2 (h ▸ ha)
        have hsub : ({a, w} : B) ⊆ T1.1 ∩ T2.1 := by
          simp [insert_subset_iff, (mem_filter.mp h1).2, (mem_filter.mp h2).2, (mem_inter.mp hw1).1, (mem_inter.mp hw2).1]
        have hc' := (card_le_card hsub).trans (hlin_triples hC T1.1 T1.2 T2.1 T2.2 fun h => h12 (Subtype.ext h))
        rw [card_pair hwa.symm] at hc'; omega
      rw [← card_biUnion hdj]
      exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
    -- Helper: for any T ∈ TF_out, (T.1 ∩ YU).card ≤ 2 and (T.1 ∩ Y).card = (T.1 ∩ Yts).card + (T.1 ∩ YU).card!
    have hT_out_YU (T : ↑(Triples M)) (hT : T ∈ TF_out) :
        (T.1 ∩ YU).card ≤ 2 ∧ (T.1 ∩ Y).card = (T.1 ∩ Yts).card + (T.1 ∩ YU).card := by
      have hne : T.1 ≠ tstar := fun h => (mem_erase.mp hT).1 (Subtype.ext h)
      have hle2 : (T.1 ∩ YU).card ≤ 2 :=
        (card_le_card (inter_subset_inter_left (s := T.1) (inter_subset_right : YU ⊆ U))).trans
          (le_of_eq (hT_split T.1 (mem_erase.mpr ⟨hne, T.2⟩)).2)
      have hd : Disjoint (T.1 ∩ Yts) (T.1 ∩ YU) := disjoint_left.mpr fun w h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp (mem_inter.mp h2).2).2).2 (mem_inter.mp (mem_inter.mp h1).2).2
      have hu : (T.1 ∩ Yts) ∪ (T.1 ∩ YU) = T.1 ∩ Y := by
        ext w; simp only [Yts, YU, U, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      exact ⟨hle2, by rw [← card_union_of_disjoint hd, hu]⟩
    -- Helper: when Tstar ∉ TF, c Tstar ∈ pc c x, giving ({x, w}, c Tstar) ∈ A with w ∈ U \ (insert x YU)!
    have hctstar_edge (hnts : Tstar ∉ TF) :
        ∃ w ∈ U \ insert x YU, (({x, w} : B), c Tstar) ∈ A := by
      have hc_ux : c Tstar ∈ used c A x := by
        by_contra hnu; exact hnts (mem_filter.mpr ⟨mem_attach _ _, mem_sdiff.mpr ⟨mem_univ _, hnu⟩⟩)
      have hc_ntc : c Tstar ∉ tc c x := fun htc => by
        obtain ⟨T, hxT, hEq⟩ := mem_tc.mp htc
        have hT_eq : T.1 = tstar := congrArg Subtype.val (hctstar_sing T hEq)
        exact (mem_sdiff.mp hxU).2 (hT_eq ▸ hxT)
      have hc_pc : c Tstar ∈ pc A x := (mem_union.mp hc_ux).resolve_left hc_ntc
      obtain ⟨p, hpA, hxp, hp_c⟩ := mem_pc.mp hc_pc
      obtain ⟨w, hxw, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hxp
      have hp_pair : (({x, w} : B), c Tstar) ∈ A := by rcases p with ⟨e, i⟩; dsimp at hp1 hp_c ⊢; rw [← hp1, ← hp_c]; exact hpA
      have hw_nts : w ∉ tstar := fun hwts => by
        have hdj := (hA.1 _ hp_pair).2 Tstar rfl
        exact disjoint_left.mp hdj hwts (by simp)
      have hw_nYU : w ∉ YU := fun hwYU =>
        (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hwYU).1)).2 (mem_image.mpr ⟨_, hp_pair, rfl⟩)
      exact ⟨w, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hw_nts⟩, fun h => (mem_insert.mp h).elim hxw hw_nYU⟩, hp_pair⟩
    -- Now split on Yts.card ∈ {0, 1, 2}!
    have hk_cases : Yts.card = 0 ∨ Yts.card = 1 ∨ Yts.card = 2 := by
      rcases hpx_tdx with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ <;> omega
    rcases hk_cases with hk0 | hk1 | hk2
    · -- k = 0: every T ∈ TF has |T ∩ Y| ≤ 2 (and tstar has 0) => ∑ TF ≤ 16, |P| ≤ 7 => 23 < 24!
      have hTF_le16 : ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 16 := by
        have hsum_out : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 2 * TF_out.card := by
          calc _ ≤ ∑ _T ∈ TF_out, 2 := sum_le_sum fun T hT => by
                  have h1 := hT_out_YU T hT
                  have h0 : (T.1 ∩ Yts).card = 0 := by rw [card_eq_zero.mp hk0, inter_empty, card_empty]
                  omega
            _ = 2 * TF_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
        by_cases hts : Tstar ∈ TF
        · rw [← add_sum_erase _ _ hts]
          have h0 : (Tstar.1 ∩ Y).card = 0 := by
            have heq : Tstar.1 ∩ Y = Yts := by dsimp [Tstar, Yts]; rw [inter_comm]
            rw [heq, hk0]
          simp only [hts, ↓reduceIte] at hTFout_card
          change (Tstar.1 ∩ Y).card + ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 16; omega
        · have heq : TF_out = TF := erase_eq_of_notMem hts
          simp only [hts, ↓reduceIte] at hTFout_card; rw [← heq]; omega
      split_ifs at hP_bound_base <;> omega
    · -- k = 1: Yts = {a}, YU.card = 5!
      obtain ⟨a, ha_eq⟩ := card_eq_one.mp hk1
      have ha_Yts : a ∈ Yts := ha_eq.symm ▸ mem_singleton_self a
      have ha_Y : a ∈ Y := (mem_inter.mp ha_Yts).1
      have ha_ts : a ∈ tstar := (mem_inter.mp ha_Yts).2
      have hYU5 : YU.card = 5 := by omega
      -- Bound ∑_{T ∈ TF_out} |T ∩ Y| ≤ 16 if Tstar ∈ TF, ≤ 18 if Tstar ∉ TF!
      let TFa := TF_out.filter fun T => a ∈ T.1
      have hTFout_bd : ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 2 * TF_out.card + 2 ∧
          (Tstar ∈ TF → ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 16) := by
        rw [← sum_filter_add_sum_filter_not TF_out (fun T => a ∈ T.1)]
        have h1 : ∑ T ∈ TFa, (T.1 ∩ Y).card ≤ TFa.card + min (2 * TFa.card) 5 := by
          have hsp : ∑ T ∈ TFa, (T.1 ∩ Y).card = TFa.card + ∑ T ∈ TFa, (T.1 ∩ YU).card := by
            have hpt : ∀ T ∈ TFa, (T.1 ∩ Y).card = 1 + (T.1 ∩ YU).card := fun T hT => by
              have h2 := (hT_out_YU T (mem_filter.mp hT).1).2
              have h1' : (T.1 ∩ Yts).card = 1 := by
                rw [ha_eq]; rw [show T.1 ∩ {a} = {a} by ext w; simp [(mem_filter.mp hT).2]]; exact card_singleton a
              omega
            rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          have hb1 : ∑ T ∈ TFa, (T.1 ∩ YU).card ≤ 2 * TFa.card := by
            calc _ ≤ ∑ _T ∈ TFa, 2 := sum_le_sum fun T hT => (hT_out_YU T (mem_filter.mp hT).1).1
              _ = 2 * TFa.card := by rw [sum_const, smul_eq_mul, mul_comm]
          have hb2 : ∑ T ∈ TFa, (T.1 ∩ YU).card ≤ 5 := hYU5 ▸ hdisj_a a ha_ts
          omega
        have h2 : ∑ T ∈ TF_out.filter (fun T => a ∉ T.1), (T.1 ∩ Y).card ≤ 2 * (TF_out.filter fun T => a ∉ T.1).card := by
          calc _ ≤ ∑ _T ∈ TF_out.filter (fun T => a ∉ T.1), 2 := sum_le_sum fun T hT => by
                  have h3 := hT_out_YU T (mem_filter.mp hT).1
                  have h0 : (T.1 ∩ Yts).card = 0 := by
                    rw [ha_eq]; rw [show T.1 ∩ {a} = ∅ by ext w; simp [(mem_filter.mp hT).2]]; exact card_empty
                  omega
            _ = 2 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
        have hsp_c := card_filter_add_card_filter_not (s := TF_out) (p := fun T => a ∈ T.1)
        change TFa.card + _ = TF_out.card at hsp_c
        refine ⟨by change (∑ T ∈ TFa, _) + _ ≤ _; omega, fun hts => ?_⟩
        rw [← add_sum_erase _ _ hts]
        have hts1 : (Tstar.1 ∩ Y).card = 1 := by
          have heq : Tstar.1 ∩ Y = Yts := by dsimp [Tstar, Yts]; rw [inter_comm]
          rw [heq, hk1]
        simp only [hts, ↓reduceIte] at hTFout_card
        change (Tstar.1 ∩ Y).card + ∑ T ∈ TF_out, (T.1 ∩ Y).card ≤ 16
        rw [← sum_filter_add_sum_filter_not TF_out (fun T => a ∈ T.1)]
        change (Tstar.1 ∩ Y).card + ((∑ T ∈ TFa, _) + _) ≤ 16; omega
      by_cases hts : Tstar ∈ TF
      · have := hTFout_bd.2 hts; split_ifs at hP_bound_base <;> omega
      · -- Tstar ∉ TF! So ∑ TF ≤ 18, AND ∃ w ∈ U \ insert x YU with ({x, w}, c Tstar) ∈ A!
        have hTF_eq : TF_out = TF := erase_eq_of_notMem hts
        simp only [hts, ↓reduceIte] at hTFout_card
        have hTF_le18 : ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 18 := by rw [← hTF_eq]; omega
        -- Therefore |P| ≥ 6! Since |(high M).erase x| = 3 and each z has cap ≤ 3 (v8) or ≤ 2 (h_i),
        -- we MUST have Z = (high M).erase x (all 3 vertices of high M \ {x} avoid Y)!
        have hP_ge6 : 6 ≤ ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by omega
        have hZ_eq : Z = (high M).erase x := by
          apply eq_of_subset_of_card_le sdiff_subset
          by_contra! hlt
          have hZ_le2 : Z.card ≤ 2 := by change Z.card < ((high M).erase x).card at hlt; rw [card_erase_of_mem hxh, hhi4] at hlt; omega
          have hle5 : ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card ≤ 5 := by
            by_cases hv8Z : v8 ∈ Z
            · rw [← add_sum_erase _ _ hv8Z]
              have h1 := hPz_cap v8 hv8Z; simp only [↓reduceIte] at h1
              have h2 : ∑ z ∈ Z.erase v8, (P.filter fun p => z ∈ p.1).card ≤ 2 := by
                calc _ ≤ ∑ _z ∈ Z.erase v8, 2 := sum_le_sum fun z hz => by
                        have hc' := hPz_cap z (mem_erase.mp hz).2; simp [(mem_erase.mp hz).1] at hc'; exact hc'
                  _ = 2 * (Z.erase v8).card := by rw [sum_const, smul_eq_mul, mul_comm]
                  _ ≤ 2 := by rw [card_erase_of_mem hv8Z]; omega
              omega
            · calc _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by
                      have hc' := hPz_cap z hz; have hzv : z ≠ v8 := fun h => hv8Z (h ▸ hz); simp [hzv] at hc'; exact hc'
                _ = 2 * Z.card := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ 5 := by omega
          omega
        -- Therefore U \ insert x YU = Z (both size 3, Z ⊆ U \ insert x YU)!
        have hZ_sub_U : Z ⊆ U \ insert x YU := fun z hz => mem_sdiff.mpr ⟨hhi_sub_U (mem_erase.mp (mem_sdiff.mp hz).1).2,
          fun h => (mem_insert.mp h).elim (mem_erase.mp (mem_sdiff.mp hz).1).1 (fun h' => (mem_sdiff.mp hz).2 (mem_inter.mp h').1)⟩
        have hU_rest_eq : U \ insert x YU = Z := (eq_of_subset_of_card_le hZ_sub_U (by
          have hsub : insert x YU ⊆ U := insert_subset_iff.mpr ⟨hxU, inter_subset_right⟩
          have hxn : x ∉ YU := fun h => hxY (mem_inter.mp h).1
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem hxn, hU9, hYU5, hZ_eq, card_erase_of_mem hxh, hhi4])).symm
        obtain ⟨w, hw_in, hw_pair⟩ := hctstar_edge hts
        rw [hU_rest_eq] at hw_in
        -- Since ({x, w}, c Tstar) ∈ ai A w \ P (because c Tstar ∉ Fx!), |P_w| ≤ ac A w - 1!
        have hct_nFx : c Tstar ∉ Fx := fun h => hts (mem_filter.mpr ⟨mem_attach _ _, h⟩)
        have hPw_drop : (P.filter fun p => w ∈ p.1).card + 1 ≤ ac A w := by
          have hsub : insert (({x, w} : B), c Tstar) (P.filter fun p => w ∈ p.1) ⊆ ai A w :=
            insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hw_pair, by simp⟩,
              fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩⟩
          have hnot : (({x, w} : B), c Tstar) ∉ P.filter (fun p => w ∈ p.1) := fun h =>
            hct_nFx (mem_filter.mp (mem_filter.mp h).1).2.1
          have h := card_le_card hsub; rw [card_insert_of_notMem hnot] at h; change _ ≤ ac A w at h; omega
        have hPw_cap_drop : (P.filter fun p => w ∈ p.1).card + 1 ≤ (if w = v8 then 3 else 2) := by
          by_cases hne : (P.filter fun p => w ∈ p.1).Nonempty
          · have hrz5 := ((hPz_le_ac w hw_in).2 hne).1; have := rd_add_ac hA w
            by_cases hwv : w = v8
            · subst hwv; simp; omega
            · simp [hwv]; have := (hhi_rest w (mem_erase.mpr ⟨hwv, (mem_erase.mp (mem_sdiff.mp hw_in).1).2⟩)).2; omega
          · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; split_ifs <;> omega
        -- If x = v8: |P| ≤ 5, contradicting hP_ge6!
        by_cases hxv : x = v8
        · have hle5 : ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card ≤ 5 := by
            rw [← add_sum_erase _ _ hw_in]
            have hw_nv8 : w ≠ v8 := hxv ▸ (mem_erase.mp (mem_sdiff.mp hw_in).1).1
            simp only [hw_nv8, ↓reduceIte] at hPw_cap_drop
            have h2 : ∑ z ∈ Z.erase w, (P.filter fun p => z ∈ p.1).card ≤ 4 := by
              calc _ ≤ ∑ _z ∈ Z.erase w, 2 := sum_le_sum fun z hz => by
                      have hc' := hPz_cap z (mem_erase.mp hz).2
                      have hzv : z ≠ v8 := hxv ▸ (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hz).2).1).1
                      simp [hzv] at hc'; exact hc'
                _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hw_in, hZ_eq, card_erase_of_mem hxh, hhi4]
            omega
          omega
        · -- x ≠ v8: Z = {v8, h2, h3}, |P| = 6!
          have hv8Z : v8 ∈ Z := hZ_eq.symm ▸ mem_erase.mpr ⟨Ne.symm hxv, hv8_h⟩
          have hZ_er2 : (Z.erase v8).card = 2 := by rw [card_erase_of_mem hv8Z, hZ_eq, card_erase_of_mem hxh, hhi4]
          obtain ⟨h2, h3, hh23, hZ_er_eq⟩ := card_eq_two.mp hZ_er2
          have hh2Z : h2 ∈ Z := (mem_erase.mp (hZ_er_eq.symm ▸ mem_insert_self h2 {h3})).2
          have hh3Z : h3 ∈ Z := (mem_erase.mp (hZ_er_eq.symm ▸ mem_insert_of_mem (mem_singleton_self h3))).2
          have hh2_nv8 : h2 ≠ v8 := (mem_erase.mp (hZ_er_eq.symm ▸ mem_insert_self h2 {h3})).1
          have hh3_nv8 : h3 ≠ v8 := (mem_erase.mp (hZ_er_eq.symm ▸ mem_insert_of_mem (mem_singleton_self h3))).1
          have hZ_sum_eq : ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card =
              (P.filter fun p => v8 ∈ p.1).card + (P.filter fun p => h2 ∈ p.1).card + (P.filter fun p => h3 ∈ p.1).card := by
            rw [← add_sum_erase _ _ hv8Z, hZ_er_eq, sum_pair hh23]; omega
          have hPv8_ge2 : 2 ≤ (P.filter fun p => v8 ∈ p.1).card := by
            have c2 := hPz_cap h2 hh2Z; simp [hh2_nv8] at c2
            have c3 := hPz_cap h3 hh3Z; simp [hh3_nv8] at c3
            omega
          -- Every z ∈ Z has rd M A z = 5 (since dropping any z's ac by 1 on top of w's drop forces |P| ≤ 5)!
          have hZ_rd5 (z : V) (hz : z ∈ Z) : rd M A z = 5 := by
            have hle6 : rd M A z ≤ 6 := degree_six_bound hC h8 hc hpaired hA hm hcard z
            have hne_z : (P.filter fun p => z ∈ p.1).Nonempty := card_pos.mp (by
              have c1 := hPz_cap v8 hv8Z; simp only [↓reduceIte] at c1
              have c2 := hPz_cap h2 hh2Z; simp [hh2_nv8] at c2
              have c3 := hPz_cap h3 hh3Z; simp [hh3_nv8] at c3
              have hmem : z = v8 ∨ z = h2 ∨ z = h3 := by
                by_cases hzv : z = v8; exact Or.inl hzv
                have : z ∈ Z.erase v8 := mem_erase.mpr ⟨hzv, hz⟩
                rw [hZ_er_eq] at this; rcases mem_insert.mp this with rfl | h'; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (mem_singleton.mp h'))
              rcases hmem with rfl | rfl | rfl <;> omega)
            have hge5 := ((hPz_le_ac z hz).2 hne_z).1
            by_contra hne5
            have h6 : rd M A z = 6 := by omega
            have hrac := rd_add_ac hA z; have hle_ac := (hPz_le_ac z hz).1
            -- Then |P_z| ≤ (cap z) - 1, and if z = w then |P_w| ≤ (cap w) - 2; in both cases |P| ≤ 5!
            have hdrop_tot : ∑ u ∈ Z, (P.filter fun p => u ∈ p.1).card ≤ 5 := by
              by_cases hzw : z = w
              · subst hzw
                rw [← add_sum_erase _ _ hz]
                have hpd_z : pd M z = if z = v8 then 8 else 7 := by
                  by_cases hzv : z = v8; subst hzv; simp [hv8_pd8]; simp [hzv]; exact (hhi_rest z (mem_erase.mpr ⟨hzv, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)).2
                have hrem_sum : ∑ u ∈ Z.erase z, (P.filter fun p => u ∈ p.1).card ≤ (if z = v8 then 4 else 5) := by
                  by_cases hzv : z = v8
                  · subst hzv; simp only [↓reduceIte]; rw [hZ_er_eq, sum_pair hh23]
                    have c2 := hPz_cap h2 hh2Z; simp [hh2_nv8] at c2
                    have c3 := hPz_cap h3 hh3Z; simp [hh3_nv8] at c3; omega
                  · simp only [hzv, ↓reduceIte]
                    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hzv, hv8Z⟩)]
                    have c1 := hPz_cap v8 hv8Z; simp only [↓reduceIte] at c1
                    have hc_er : ((Z.erase z).erase v8).card = 1 := by
                      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hzv, hv8Z⟩), card_erase_of_mem hz, hZ_eq, card_erase_of_mem hxh, hhi4]
                    obtain ⟨u0, hu0⟩ := card_eq_one.mp hc_er
                    rw [hu0, sum_singleton]
                    have hu0m : u0 ∈ (Z.erase z).erase v8 := hu0.symm ▸ mem_singleton_self u0
                    have cu0 := hPz_cap u0 (mem_erase.mp (mem_erase.mp hu0m).2).2
                    simp [(mem_erase.mp hu0m).1] at cu0; omega
                split_ifs at hpd_z hrem_sum <;> omega
              · -- z ≠ w: BOTH z and w drop by 1 from their caps (total cap 7 => ≤ 5)!
                have hsum_caps : ∑ u ∈ Z, (if u = v8 then 3 else 2) = 7 := by
                  rw [← add_sum_erase _ _ hv8Z, hZ_er_eq, sum_pair hh23]; simp [hh2_nv8, hh3_nv8]
                have hzd : (P.filter fun p => z ∈ p.1).card + 1 ≤ (if z = v8 then 3 else 2) := by
                  by_cases hzv : z = v8; subst hzv; simp; omega
                  simp [hzv]; have := (hhi_rest z (mem_erase.mpr ⟨hzv, (mem_erase.mp (mem_sdiff.mp hz).1).2⟩)).2; omega
                rw [← add_sum_erase _ _ hz, ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hzw, hw_in⟩)]
                rw [← add_sum_erase (s := Z) (f := fun u => if u = v8 then 3 else 2) hz,
                    ← add_sum_erase (s := Z.erase z) (f := fun u => if u = v8 then 3 else 2) (mem_erase.mpr ⟨Ne.symm hzw, hw_in⟩)] at hsum_caps
                have hrest_le : ∑ u ∈ (Z.erase z).erase w, (P.filter fun p => u ∈ p.1).card ≤
                    ∑ u ∈ (Z.erase z).erase w, (if u = v8 then 3 else 2) :=
                  sum_le_sum fun u hu => hPz_cap u (mem_erase.mp (mem_erase.mp hu).2).2
                omega
            omega
          -- By edge_color7 at v8, NEITHER {v8, h2} NOR {v8, h3} is in remaining M A!
          have hnot_rem_v8 (hi : V) (hhiZ : hi ∈ Z) (hhi_nv8 : hi ≠ v8) : ({v8, hi} : B) ∉ remaining M A := fun hrem => by
            have hle1 := edge_color7 hC h8 hc hA hm hcard hrx6 (hZ_rd5 v8 hv8Z) (hZ_rd5 hi hhiZ)
              (mem_erase.mp (mem_sdiff.mp hv8Z).1).1 (mem_erase.mp (mem_sdiff.mp hhiZ).1).1 hrem P
              (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_sdiff.mp (mem_filter.mp hp).2.1).2)
              (fun p hp hv8p => by
                obtain ⟨_, y, hyY, z', _, hp1, _⟩ := hP_struct p hp
                have hv8_nY : v8 ∉ Y := (mem_sdiff.mp hv8Z).2
                have hz'eq : z' = v8 := by rw [hp1] at hv8p; exact (mem_singleton.mp ((mem_insert.mp hv8p).resolve_left (fun h => hv8_nY (h ▸ hyY)))).symm
                exact ⟨y, hyY, hz'eq ▸ hp1⟩)
              (mem_sdiff.mp hv8Z).2 (mem_sdiff.mp hhiZ).2
            omega
          -- Also NEITHER {v8, h2} NOR {v8, h3} is in A.image Prod.fst!
          have hnot_A_v8 (hi : V) (hhiZ : hi ∈ Z) (hhi_nv8 : hi ≠ v8) : ({v8, hi} : B) ∉ A.image Prod.fst := fun himg => by
            obtain ⟨q, hqA, hqf⟩ := mem_image.mp himg
            have hq_ai : q ∈ ai A v8 := mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩
            have hq_nP : q ∉ P.filter (fun p => v8 ∈ p.1) := fun hqP => by
              obtain ⟨_, y, hyY, _, _, hp1, _⟩ := hP_struct q (mem_filter.mp hqP).1
              have hy_in : y ∈ ({v8, hi} : B) := by rw [← hqf, hp1]; simp
              rcases mem_insert.mp hy_in with h1 | h2'
              · exact (mem_sdiff.mp hv8Z).2 (h1 ▸ hyY)
              · exact (mem_sdiff.mp hhiZ).2 (mem_singleton.mp h2' ▸ hyY)
            have hac_v8 : ac A v8 = 3 := by have := rd_add_ac hA v8; have := hZ_rd5 v8 hv8Z; omega
            by_cases hwv : w = v8
            · -- ai A v8 has ({x, v8}, c Tstar) AND q AND P_v8 (size ≥ 2), all distinct => ac A v8 ≥ 4!
              have hq_ne : q ≠ (({x, v8} : B), c Tstar) := fun heq => by
                have hx_in : x ∈ ({v8, hi} : B) := by rw [← hqf, heq]; simp
                rcases mem_insert.mp hx_in with h1 | h2'
                · exact hxv h1
                · exact (mem_erase.mp (mem_sdiff.mp hhiZ).1).1 (mem_singleton.mp h2').symm
              have hsub : insert q (insert (({x, v8} : B), c Tstar) (P.filter fun p => v8 ∈ p.1)) ⊆ ai A v8 :=
                insert_subset_iff.mpr ⟨hq_ai, insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hwv ▸ hw_pair, by simp⟩,
                  fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩⟩⟩
              have hnot2 : (({x, v8} : B), c Tstar) ∉ P.filter (fun p => v8 ∈ p.1) := fun h =>
                hct_nFx (mem_filter.mp (mem_filter.mp h).1).2.1
              have h := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hq_ne, hq_nP]), card_insert_of_notMem hnot2] at h; change _ ≤ ac A v8 at h; omega
            · -- w ≠ v8 => |P_w| ≤ 1 => |P_v8| = 3 = ac A v8, contradicting q ∈ ai A v8 \ P_v8!
              have hPv8_3 : (P.filter fun p => v8 ∈ p.1).card = 3 := by
                have c1 := hPz_cap v8 hv8Z; simp only [↓reduceIte] at c1
                have c2 := hPz_cap h2 hh2Z; simp [hh2_nv8] at c2
                have c3 := hPz_cap h3 hh3Z; simp [hh3_nv8] at c3
                simp only [hwv, ↓reduceIte] at hPw_cap_drop
                have hw_in2 : w = h2 ∨ w = h3 := by
                  have : w ∈ Z.erase v8 := mem_erase.mpr ⟨hwv, hw_in⟩
                  rw [hZ_er_eq] at this; rcases mem_insert.mp this with rfl | h'; exact Or.inl rfl; exact Or.inr (mem_singleton.mp h')
                rcases hw_in2 with rfl | rfl <;> omega
              have hsub : insert q (P.filter fun p => v8 ∈ p.1) ⊆ ai A v8 :=
                insert_subset_iff.mpr ⟨hq_ai, fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩⟩
              have h := card_le_card hsub; rw [card_insert_of_notMem hq_nP, hPv8_3] at h; change _ ≤ ac A v8 at h; omega
          -- Therefore {v8, h2}, {v8, h3} ∉ Pairs M! Since 2*td + pd = 11 on h2, h3, BOTH lie in triples through v8!
          have hnp2 : ({h2, v8} : B) ∉ Pairs M := fun hP =>
            hnot_rem_v8 h2 hh2Z hh2_nv8 (mem_sdiff.mpr ⟨by rw [pair_comm]; exact hP, fun h => hnot_A_v8 h2 hh2Z hh2_nv8 h⟩)
          have hnp3 : ({h3, v8} : B) ∉ Pairs M := fun hP =>
            hnot_rem_v8 h3 hh3Z hh3_nv8 (mem_sdiff.mpr ⟨by rw [pair_comm]; exact hP, fun h => hnot_A_v8 h3 hh3Z hh3_nv8 h⟩)
          have h2_11 : 2 * td M h2 + pd M h2 = 11 := by
            have := hhi_rest h2 (mem_erase.mpr ⟨hh2_nv8, (mem_erase.mp (mem_sdiff.mp hh2Z).1).2⟩); omega
          have h3_11 : 2 * td M h3 + pd M h3 = 11 := by
            have := hhi_rest h3 (mem_erase.mpr ⟨hh3_nv8, (mem_erase.mp (mem_sdiff.mp hh3Z).1).2⟩); omega
          obtain ⟨t2, ht2T, hh2t2, hv8t2⟩ := one_eleven_exact_cover hC h2_11 hh2_nv8.symm hnp2
          obtain ⟨t3, ht3T, hh3t3, hv8t3⟩ := one_eleven_exact_cover hC h3_11 hh3_nv8.symm hnp3
          have ht23 : t2 ≠ t3 := fun heq => by
            subst heq
            have hne_ts : t2 ≠ tstar := fun h => (mem_sdiff.mp (hhi_sub_U hv8_h)).2 (h ▸ hv8t2)
            have hsub : ({v8, h2, h3} : B) ⊆ t2 ∩ U := by
              simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
              exact ⟨⟨hv8t2, hhi_sub_U hv8_h⟩, ⟨hh2t2, hhi_sub_U (mem_erase.mp (mem_sdiff.mp hh2Z).1).2⟩,
                     ⟨hh3t3, hhi_sub_U (mem_erase.mp (mem_sdiff.mp hh3Z).1).2⟩⟩
            have hc' := (card_le_card hsub).trans (le_of_eq (hT_split t2 (mem_erase.mpr ⟨hne_ts, ht2T⟩)).2)
            rw [card_insert_of_notMem (by simp [hh2_nv8.symm, hh3_nv8.symm]), card_pair hh23] at hc'; omega
          have htd_ge2 : 2 ≤ td M v8 := by
            have h := card_le_card (show ({t2, t3} : S) ⊆ (Triples M).filter (v8 ∈ ·) by simp [insert_subset_iff, ht2T, hv8t2, ht3T, hv8t3])
            rw [card_pair ht23] at h; exact h
          omega
    · -- k = 2: forces x = v8 (td x = 1), Yts = {a1, a2}, YU.card = 4!
      have hxv : x = v8 := by rcases hpx_tdx with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩; exact h; omega
      subst x
      simp only [↓reduceIte] at hP_bound_base
      have hYU4 : YU.card = 4 := by omega
      obtain ⟨a1, a2, ha12, ha_eq⟩ := card_eq_two.mp hk2
      have ha1_ts : a1 ∈ tstar := (mem_inter.mp (ha_eq.symm ▸ mem_insert_self a1 {a2})).2
      have ha2_ts : a2 ∈ tstar := (mem_inter.mp (ha_eq.symm ▸ mem_insert_of_mem (mem_singleton_self a2))).2
      have ha1_Y : a1 ∈ Y := (mem_inter.mp (ha_eq.symm ▸ mem_insert_self a1 {a2})).1
      have ha2_Y : a2 ∈ Y := (mem_inter.mp (ha_eq.symm ▸ mem_insert_of_mem (mem_singleton_self a2))).1
      -- At least one of a1, a2 has td = 5 (since ∑_{tstar} td = 14 and every td ≤ 5)!
      have hex_td5 : td M a1 = 5 ∨ td M a2 = 5 := by
        by_contra! hnot
        have h1 : td M a1 ≤ 4 := by have := d_bound hC a1; omega
        have h2 : td M a2 ≤ 4 := by have := d_bound hC a2; omega
        have hsum := hsum_tstar
        rw [← add_sum_erase _ _ ha1_ts, ← add_sum_erase _ _ (mem_erase.mpr ⟨ha12.symm, ha2_ts⟩)] at hsum
        have hc1 : ((tstar.erase a1).erase a2).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, ha2_ts⟩), card_erase_of_mem ha1_ts, htstar3]
        obtain ⟨a3, ha3⟩ := card_eq_one.mp hc1
        rw [ha3, sum_singleton] at hsum; have := d_bound hC a3; omega
      -- Helper: for any a ∈ Yts with td M a = 5, ac A a = 0, so (TF_out.filter (a ∈ ·)).card = (if Tstar ∈ TF then 3 else 4)!
      have ha_td5_m (a : V) (haY : a ∈ Y) (hats : a ∈ tstar) (htda5 : td M a = 5) :
          (TF_out.filter fun T => a ∈ T.1).card = (if Tstar ∈ TF then 3 else 4) := by
        have hpda1 : pd M a ≤ 1 := by have := d_bound hC a; omega
        have hrda1 : 1 ≤ rd M A a := card_pos.mpr ⟨({v8, a} : B), mem_filter.mpr ⟨mem_nb.mp haY, by simp⟩⟩
        have haca0 : ac A a = 0 := by have := rd_add_ac hA a; omega
        have hFx_a : Fx ⊆ tc c a := fun i hi => by
          obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp haY)
          have hu := no_add hA hm hcard heP heN
          have hia : i ∈ used c A a := (mem_union.mp (hu.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
          exact (mem_union.mp hia).resolve_right fun hpc => by
            obtain ⟨p, hpA, hap, _⟩ := mem_pc.mp hpc
            exact notMem_empty p (card_eq_zero.mp haca0 ▸ mem_filter.mpr ⟨hpA, hap⟩)
        have hTF_a_ge4 : 4 ≤ (TF.filter fun T => a ∈ T.1).card := by
          have hsub : Fx ⊆ (TF.filter fun T => a ∈ T.1).image c := fun i hi => by
            obtain ⟨T, haT, hTi⟩ := mem_tc.mp (hFx_a hi)
            exact mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTi.symm ▸ hi⟩, haT⟩, hTi⟩
          exact (hFx4 ▸ card_le_card hsub).trans card_image_le
        have hTF_a_le4 : (TF.filter fun T => a ∈ T.1).card ≤ 4 := by
          have hsub : (TF.filter fun T => a ∈ T.1).image c ⊆ Fx := fun i hi => by
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hi; exact (mem_filter.mp (mem_filter.mp hT).1).2
          have hinj : Set.InjOn c ((TF.filter fun T => a ∈ T.1 : Finset ↑(Triples M)) : Set ↑(Triples M)) := fun T1 h1 T2 h2 heq => by
            by_contra hne; exact hc T1 T2 hne ⟨a, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
          have h := card_le_card hsub; rwa [card_image_of_injOn hinj, hFx4] at h
        have hTF_a4 : (TF.filter fun T => a ∈ T.1).card = 4 := by omega
        by_cases hts : Tstar ∈ TF
        · simp only [hts, ↓reduceIte]
          have hmem : Tstar ∈ TF.filter (fun T => a ∈ T.1) := mem_filter.mpr ⟨hts, hats⟩
          have heq : TF_out.filter (fun T => a ∈ T.1) = (TF.filter fun T => a ∈ T.1).erase Tstar := by
            ext T; simp only [TF_out, mem_filter, mem_erase]; tauto
          rw [heq, card_erase_of_mem hmem, hTF_a4]
        · simp only [hts, ↓reduceIte]
          dsimp [TF_out]; rw [erase_eq_of_notMem hts]; exact hTF_a4
      -- Partition TF_out by hitting a1, a2, or neither!
      let M1 := TF_out.filter fun T => a1 ∈ T.1
      let M2 := TF_out.filter fun T => a2 ∈ T.1
      let M0 := TF_out.filter fun T => a1 ∉ T.1 ∧ a2 ∉ T.1
      have hdj12 : Disjoint M1 M2 := disjoint_left.mpr fun T h1 h2 => by
        have hne : T.1 ≠ tstar := fun h => (mem_erase.mp (mem_filter.mp h1).1).1 (Subtype.ext h)
        have hsub : ({a1, a2} : B) ⊆ T.1 ∩ tstar := by simp [insert_subset_iff, (mem_filter.mp h1).2, (mem_filter.mp h2).2, ha1_ts, ha2_ts]
        have hc' := (card_le_card hsub).trans (hlin_triples hC T.1 T.2 tstar htstar hne)
        rw [card_pair ha12] at hc'; omega
      have hpart : M1 ∪ M2 ∪ M0 = TF_out := by
        ext T; simp only [M1, M2, M0, mem_union, mem_filter]; tauto
      have hdj12_0 : Disjoint (M1 ∪ M2) M0 := disjoint_left.mpr fun T h1 h2 =>
        (mem_union.mp h1).elim (fun ha => (mem_filter.mp h2).2.1 (mem_filter.mp ha).2)
          (fun hb => (mem_filter.mp h2).2.2 (mem_filter.mp hb).2)
      have hcard_part : M1.card + M2.card + M0.card = TF_out.card := by
        rw [← hpart, card_union_of_disjoint hdj12_0, card_union_of_disjoint hdj12]
      have hsum_M (M' : Finset ↑(Triples M)) (a : V) (ha_ts : a ∈ tstar) (hM_eq : M' = TF_out.filter fun T => a ∈ T.1)
          (hother : ∀ T ∈ M', (T.1 ∩ Yts).card = 1) :
          ∑ T ∈ M', (T.1 ∩ Y).card ≤ M'.card + min (2 * M'.card) 4 := by
        have hsp : ∑ T ∈ M', (T.1 ∩ Y).card = M'.card + ∑ T ∈ M', (T.1 ∩ YU).card := by
          have hpt : ∀ T ∈ M', (T.1 ∩ Y).card = 1 + (T.1 ∩ YU).card := fun T hT => by
            have h1 := hother T hT; have h2 := (hT_out_YU T (by rw [hM_eq] at hT; exact (mem_filter.mp hT).1)).2; omega
          rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        have hb1 : ∑ T ∈ M', (T.1 ∩ YU).card ≤ 2 * M'.card := by
          calc _ ≤ ∑ _T ∈ M', 2 := sum_le_sum fun T hT => (hT_out_YU T (by rw [hM_eq] at hT; exact (mem_filter.mp hT).1)).1
            _ = 2 * M'.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hb2 : ∑ T ∈ M', (T.1 ∩ YU).card ≤ 4 := by rw [hM_eq]; exact hYU4 ▸ hdisj_a a ha_ts
        omega
      have hM1_bd : ∑ T ∈ M1, (T.1 ∩ Y).card ≤ M1.card + min (2 * M1.card) 4 := hsum_M M1 a1 ha1_ts rfl fun T hT => by
        have hna2 : a2 ∉ T.1 := fun h => disjoint_left.mp hdj12 hT (mem_filter.mpr ⟨(mem_filter.mp hT).1, h⟩)
        rw [ha_eq]; rw [show T.1 ∩ {a1, a2} = {a1} by ext w; simp [(mem_filter.mp hT).2, hna2]]; exact card_singleton a1
      have hM2_bd : ∑ T ∈ M2, (T.1 ∩ Y).card ≤ M2.card + min (2 * M2.card) 4 := hsum_M M2 a2 ha2_ts rfl fun T hT => by
        have hna1 : a1 ∉ T.1 := fun h => disjoint_left.mp hdj12 (mem_filter.mpr ⟨(mem_filter.mp hT).1, h⟩) hT
        rw [ha_eq]; rw [show T.1 ∩ {a1, a2} = {a2} by ext w; simp [(mem_filter.mp hT).2, hna1]]; exact card_singleton a2
      have hM0_bd : ∑ T ∈ M0, (T.1 ∩ Y).card ≤ 2 * M0.card := by
        calc _ ≤ ∑ _T ∈ M0, 2 := sum_le_sum fun T hT => by
                have h2 := hT_out_YU T (mem_filter.mp hT).1
                have h0 : (T.1 ∩ Yts).card = 0 := by
                  rw [ha_eq]; rw [show T.1 ∩ {a1, a2} = ∅ by ext w; simp [(mem_filter.mp hT).2.1, (mem_filter.mp hT).2.2]]; exact card_empty
                omega
          _ = 2 * M0.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsum_out : ∑ T ∈ TF_out, (T.1 ∩ Y).card =
          (∑ T ∈ M1, (T.1 ∩ Y).card) + (∑ T ∈ M2, (T.1 ∩ Y).card) + ∑ T ∈ M0, (T.1 ∩ Y).card := by
        rw [← hpart, sum_union hdj12_0, sum_union hdj12]
      by_cases hts : Tstar ∈ TF
      · -- Tstar ∈ TF => TF_out.card ≤ 6, AND M1 = 3 or M2 = 3 => ∑ TF ≤ 2 + 15 = 17, 17 + 6 = 23 < 24!
        simp only [hts, ↓reduceIte] at hTFout_card
        have hm3 : M1.card = 3 ∨ M2.card = 3 := hex_td5.elim
          (fun h5 => Or.inl (by have := ha_td5_m a1 ha1_Y ha1_ts h5; simp only [hts, ↓reduceIte] at this; exact this))
          (fun h5 => Or.inr (by have := ha_td5_m a2 ha2_Y ha2_ts h5; simp only [hts, ↓reduceIte] at this; exact this))
        rw [← add_sum_erase _ _ hts] at hinc
        have hts2 : (Tstar.1 ∩ Y).card = 2 := by
          have heq : Tstar.1 ∩ Y = Yts := by dsimp [Tstar, Yts]; rw [inter_comm]
          rw [heq, hk2]
        change 24 ≤ (Tstar.1 ∩ Y).card + (∑ T ∈ TF_out, (T.1 ∩ Y).card) + _ at hinc
        rcases hm3 with h | h <;> omega
      · -- Tstar ∉ TF => TF_out = TF, card ≤ 8, M1 = 4 or M2 = 4 => ∑ TF ≤ 18!
        simp only [hts, ↓reduceIte] at hTFout_card
        have hTF_eq : TF_out = TF := erase_eq_of_notMem hts
        have hm4 : M1.card = 4 ∨ M2.card = 4 := hex_td5.elim
          (fun h5 => Or.inl (by have := ha_td5_m a1 ha1_Y ha1_ts h5; simp only [hts, ↓reduceIte] at this; exact this))
          (fun h5 => Or.inr (by have := ha_td5_m a2 ha2_Y ha2_ts h5; simp only [hts, ↓reduceIte] at this; exact this))
        have hTF_le18 : ∑ T ∈ TF, (T.1 ∩ Y).card ≤ 18 := by rw [← hTF_eq, hsum_out]; rcases hm4 with h | h <;> omega
        -- Therefore |P| = 6 => Z = (high M).erase v8 (size 3), so |U \ insert v8 YU| = 4 = Z ∪ {u0}!
        -- AND v8 has ac A v8 = 2 absorbed edges, BOTH going into U \ insert v8 YU (since v8's unique triple hits tstar \ {a1, a2})!
        -- Since |(U \ insert v8 YU) \ Z| = 1, AT LEAST ONE of v8's 2 absorbed edges hits some w ∈ Z (with color ∉ Fx) => |P| ≤ 5!
        have hP_ge6 : 6 ≤ ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by omega
        have hZ_eq : Z = (high M).erase v8 := by
          apply eq_of_subset_of_card_le sdiff_subset
          by_contra! hlt
          have hZ_le2 : Z.card ≤ 2 := by change Z.card < ((high M).erase v8).card at hlt; rw [card_erase_of_mem hv8_h, hhi4] at hlt; omega
          have hle4 : ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card ≤ 4 := by
            calc _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by
                    have hc' := hPz_cap z hz; simp [(mem_erase.mp (mem_sdiff.mp hz).1).1] at hc'; exact hc'
              _ = 2 * Z.card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ 4 := by omega
          omega
        -- Find v8's unique triple t_v8: it hits tstar \ Yts = {a3}!
        obtain ⟨tv, htv_eq⟩ := card_eq_one.mp hv8_td1
        have htv_mem : tv ∈ (Triples M).filter (v8 ∈ ·) := htv_eq.symm ▸ mem_singleton_self tv
        have htvT := (mem_filter.mp htv_mem).1; have hv8_tv := (mem_filter.mp htv_mem).2
        have htv_ne : tv ≠ tstar := fun h => (mem_sdiff.mp hxU).2 (h ▸ hv8_tv)
        obtain ⟨a3, ha3_in⟩ := hmeet_all tv (mem_erase.mpr ⟨htv_ne, htvT⟩)
        have ha3_ts := (mem_inter.mp ha3_in).1; have ha3_tv := (mem_inter.mp ha3_in).2
        have ha3_nYts : a3 ∉ Yts := fun h => by
          have hp := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).1
          have hne : ({v8, a3} : B) ≠ tv := fun h' => by have c1 := pair2 hp; have c2 := h3_triples hC tv htvT; rw [h'] at c1; omega
          have hsub : ({v8, a3} : B) ⊆ ({v8, a3} : B) ∩ tv := by simp [hv8_tv, ha3_tv]
          have hc' := (card_le_card hsub).trans (Core.linear hC {v8, a3} (Core.subset hC (mem_filter.mp hp).1) tv (Core.subset hC (mem_filter.mp htvT).1) hne)
          rw [card_pair (mem_pair_ne hp)] at hc'; omega
        have hts_eq3 : tstar = {a1, a2, a3} := (eq_of_subset_of_card_le
          (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨ha1_ts, ha2_ts, ha3_ts⟩)
          (by
            have ha13 : a1 ≠ a3 := fun h => ha3_nYts (h ▸ (ha_eq.symm ▸ mem_insert_self a1 {a2}))
            have ha23 : a2 ≠ a3 := fun h => ha3_nYts (h ▸ (ha_eq.symm ▸ mem_insert_of_mem (mem_singleton_self a2)))
            rw [card_insert_of_notMem (by simp [ha12, ha13]), card_pair ha23, htstar3])).symm
        -- Therefore NO vertex of tstar is paired with v8 in A!
        have hacv8_2 : ac A v8 = 2 := by have := rd_add_ac hA v8; omega
        obtain ⟨p1, p2, hp12, hai_eq⟩ := card_eq_two.mp hacv8_2
        have hp1_ai : p1 ∈ ai A v8 := by rw [hai_eq]; simp
        have hp2_ai : p2 ∈ ai A v8 := by rw [hai_eq]; simp
        obtain ⟨w1, hv8w1, hp1_eq⟩ := ends (pair2 (hA.1 p1 (mem_filter.mp hp1_ai).1).1) (mem_filter.mp hp1_ai).2
        obtain ⟨w2, hv8w2, hp2_eq⟩ := ends (pair2 (hA.1 p2 (mem_filter.mp hp2_ai).1).1) (mem_filter.mp hp2_ai).2
        have hw12 : w1 ≠ w2 := fun h => (hA.2 p1 (mem_filter.mp hp1_ai).1 p2 (mem_filter.mp hp2_ai).1 hp12).1 (hp1_eq.trans (h ▸ hp2_eq.symm))
        have hw_in_rest (p : Entry) (w : V) (hp_ai : p ∈ ai A v8) (hp_eq : p.1 = {v8, w}) (hvw : v8 ≠ w) : w ∈ U \ insert v8 YU := by
          have hpA := (mem_filter.mp hp_ai).1
          have hw_nts : w ∉ tstar := fun hwts => by
            rw [hts_eq3] at hwts; simp only [mem_insert, mem_singleton] at hwts
            rcases hwts with rfl | rfl | rfl
            · exact (mem_sdiff.mp (mem_nb.mp ha1_Y)).2 (mem_image.mpr ⟨p, hpA, hp_eq⟩)
            · exact (mem_sdiff.mp (mem_nb.mp ha2_Y)).2 (mem_image.mpr ⟨p, hpA, hp_eq⟩)
            · have hpP := (hA.1 p hpA).1; rw [hp_eq] at hpP
              have hne : ({v8, w} : B) ≠ tv := fun h => by have c1 := pair2 hpP; have c2 := h3_triples hC tv htvT; rw [h] at c1; omega
              have hsub : ({v8, w} : B) ⊆ ({v8, w} : B) ∩ tv := by simp [hv8_tv, ha3_tv]
              have hc' := (card_le_card hsub).trans (Core.linear hC {v8, w} (Core.subset hC (mem_filter.mp hpP).1) tv (Core.subset hC (mem_filter.mp htvT).1) hne)
              rw [card_pair (mem_pair_ne hpP)] at hc'; omega
          have hw_nYU : w ∉ YU := fun hwYU =>
            (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hwYU).1)).2 (mem_image.mpr ⟨p, hpA, hp_eq⟩)
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hw_nts⟩, fun h => (mem_insert.mp h).elim hvw.symm hw_nYU⟩
        have hw1_in := hw_in_rest p1 w1 hp1_ai hp1_eq hv8w1.symm
        have hw2_in := hw_in_rest p2 w2 hp2_ai hp2_eq hv8w2.symm
        have hZ_sub_rest : Z ⊆ U \ insert v8 YU := fun z hz => mem_sdiff.mpr ⟨hhi_sub_U (mem_erase.mp (mem_sdiff.mp hz).1).2,
          fun h => (mem_insert.mp h).elim (mem_erase.mp (mem_sdiff.mp hz).1).1 (fun h' => (mem_sdiff.mp hz).2 (mem_inter.mp h').1)⟩
        have hrest_c : (U \ insert v8 YU).card = 4 := by
          have hsub : insert v8 YU ⊆ U := insert_subset_iff.mpr ⟨hxU, inter_subset_right⟩
          have hxn : v8 ∉ YU := fun h => hxY (mem_inter.mp h).1
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem hxn, hU9, hYU4]
        have hex_wZ : ∃ q ∈ ai A v8, ∃ w ∈ Z, q.1 = {v8, w} := by
          by_cases h1Z : w1 ∈ Z
          · exact ⟨p1, hp1_ai, w1, h1Z, hp1_eq⟩
          · by_cases h2Z : w2 ∈ Z
            · exact ⟨p2, hp2_ai, w2, h2Z, hp2_eq⟩
            · exfalso
              have hsub2 : ({w1, w2} : B) ⊆ (U \ insert v8 YU) \ Z := by
                simp only [insert_subset_iff, singleton_subset_iff]
                exact ⟨mem_sdiff.mpr ⟨hw1_in, h1Z⟩, mem_sdiff.mpr ⟨hw2_in, h2Z⟩⟩
              have hc' := card_le_card hsub2
              rw [card_pair hw12, card_sdiff_of_subset hZ_sub_rest, hrest_c, hZ_eq, card_erase_of_mem hv8_h, hhi4] at hc'; omega
        obtain ⟨q, hq_ai, w, hwZ, hq_eq⟩ := hex_wZ
        have hq_nFx : q.2 ∉ Fx := fun hiFx => (mem_sdiff.mp hiFx).2
          (mem_union_right _ (mem_pc.mpr ⟨q, (mem_filter.mp hq_ai).1, (mem_filter.mp hq_ai).2, rfl⟩))
        have hPw_le1 : (P.filter fun p => w ∈ p.1).card ≤ 1 := by
          by_cases hne : (P.filter fun p => w ∈ p.1).Nonempty
          · have hrz5 := ((hPz_le_ac w hwZ).2 hne).1
            have hsub : insert q (P.filter fun p => w ∈ p.1) ⊆ ai A w :=
              insert_subset_iff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hq_ai).1, by rw [hq_eq]; simp⟩,
                fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩⟩
            have hnot : q ∉ P.filter (fun p => w ∈ p.1) := fun h => hq_nFx (mem_filter.mp (mem_filter.mp h).1).2.1
            have h := card_le_card hsub; rw [card_insert_of_notMem hnot] at h; change _ ≤ ac A w at h
            have hpd7 := (hhi_rest w (mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hwZ).1).1, (mem_erase.mp (mem_sdiff.mp hwZ).1).2⟩)).2
            have := rd_add_ac hA w; omega
          · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
        have hle5 : ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card ≤ 5 := by
          rw [← add_sum_erase _ _ hwZ]
          have h2 : ∑ z ∈ Z.erase w, (P.filter fun p => z ∈ p.1).card ≤ 4 := by
            calc _ ≤ ∑ _z ∈ Z.erase w, 2 := sum_le_sum fun z hz => by
                    have hc' := hPz_cap z (mem_erase.mp hz).2; simp [(mem_erase.mp (mem_sdiff.mp (mem_erase.mp hz).2).1).1] at hc'; exact hc'
              _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hwZ, hZ_eq, card_erase_of_mem hv8_h, hhi4]
          omega
        omega
  · exact degree_five_at_low_load hC h8 hc hpaired hA hm hcard x (by
      by_contra! h9; exact hxh (mem_filter.mpr ⟨mem_univ _, h9⟩))

set_option maxHeartbeats 1600000 in
/-- Part 2 (`W = high M`, `|high M| = 4`): kills the 4-cycle on `{v8, h1, h2, h3}`. -/
private lemma one_eleven_forest_Whigh4 {L M : S} (hC : Core L M) (h8 : ∀ v, pd M v ≤ 8)
    {tstar : B} (htstar : tstar ∈ Triples M)
    (hmeet_all : ∀ u ∈ (Triples M).erase tstar, (tstar ∩ u).Nonempty)
    (htstar_pd3 : ∀ w ∈ tstar, pd M w ≤ 3)
    {v8 : V} (hv8_h : v8 ∈ high M) (hv8_td1 : td M v8 = 1) (hv8_pd8 : pd M v8 = 8)
    (hhi_sub_U : high M ⊆ (univ : B) \ tstar) (hhi4 : (high M).card = 4)
    (hhi_rest : ∀ h ∈ (high M).erase v8, td M h = 2 ∧ pd M h = 7)
    (hU_rest : ∀ u ∈ ((univ : B) \ tstar) \ high M, td M u = 3 ∧ pd M u ≤ 5)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {W : B} (hW : W ⊆ Tight (remaining M A) 5) (hWeq : W = high M)
    (hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card) :
    False := by
  let U := (univ : B) \ tstar
  have hT_split (t : B) (ht : t ∈ (Triples M).erase tstar) : (t ∩ U).card = 2 := by
    have hge1 : 1 ≤ (t ∩ tstar).card := card_pos.mpr (by rw [inter_comm]; exact hmeet_all t ht)
    have hle1 : (t ∩ tstar).card ≤ 1 := hlin_triples hC t (mem_erase.mp ht).2 tstar htstar (mem_erase.mp ht).1
    have h1 : (t ∩ tstar).card = 1 := by omega
    have hsp := card_sdiff_add_card_inter t tstar
    have heq : t \ tstar = t ∩ U := by ext w; simp [U]
    rw [heq, h1, h3_triples hC t (mem_erase.mp ht).2] at hsp; omega
  have hF3 (x : V) (hx : x ∈ W) : ((univ : Finset I) \ used c A x).card = 3 ∧ (used c A x).card = 4 := by
    have hrx : rd M A x = 5 := (mem_filter.mp (hW hx)).2
    have hxh : x ∈ high M := hWeq ▸ hx
    have hrac := rd_add_ac hA x; have huc := used_card hc hA x
    have hu4 : (used c A x).card = 4 := by
      by_cases hxv : x = v8
      · subst hxv; omega
      · obtain ⟨ht2, hp7⟩ := hhi_rest x (mem_erase.mpr ⟨hxv, hxh⟩); omega
    refine ⟨?_, hu4⟩; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hu4]
  have hdj_rem (x y : V) (hrem : ({x, y} : B) ∈ remaining M A) :
      Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) := by
    rw [disjoint_left]; intro i h1 h2
    obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
    exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).elim (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).2
  have hno_tri (a b d : V) (ha : a ∈ W) (hb : b ∈ W) (hd : d ∈ W)
      (hab : ({a, b} : B) ∈ remaining M A) (had : ({a, d} : B) ∈ remaining M A)
      (hbd : ({b, d} : B) ∈ remaining M A) : False := by
    have h9 : (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A d)).card = 9 := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_rem a d had, hdj_rem b d hbd⟩),
          card_union_of_disjoint (hdj_rem a b hab), (hF3 a ha).1, (hF3 b hb).1, (hF3 d hd).1]
    have hle7 := card_le_univ (((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) ∪ ((univ : Finset I) \ used c A d))
    rw [Fintype.card_fin] at hle7; omega
  -- Extract v8's 2 hard neighbors h1, h2 ∈ W and the 4th vertex h3 ∈ W \ {v8, h1, h2}!
  have hv8W : v8 ∈ W := hWeq.symm ▸ hv8_h
  obtain ⟨e1, he1, e2, he2, he12⟩ := one_lt_card.mp (by have := hdeg2 v8 hv8W; omega :
    1 < ((HardEdges M (remaining M A) 7).filter fun e => v8 ∈ e ∧ e ⊆ W).card)
  obtain ⟨he1H, hv81, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hv82, he2W⟩ := mem_filter.mp he2
  obtain ⟨h1, hv8h1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hv81
  obtain ⟨h2, hv8h2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hv82
  have hh12 : h1 ≠ h2 := fun h => he12 (he1_eq.trans (h ▸ he2_eq.symm))
  have hh1W : h1 ∈ W := he1W (by rw [he1_eq]; simp)
  have hh2W : h2 ∈ W := he2W (by rw [he2_eq]; simp)
  have hrem_v1 : ({v8, h1} : B) ∈ remaining M A := he1_eq ▸ (mem_filter.mp he1H).1
  have hrem_v2 : ({v8, h2} : B) ∈ remaining M A := he2_eq ▸ (mem_filter.mp he2H).1
  have hnot_12 : ({h1, h2} : B) ∉ remaining M A := fun h => hno_tri v8 h1 h2 hv8W hh1W hh2W hrem_v1 hrem_v2 h
  have hsub3 : ({v8, h1, h2} : B) ⊆ W := by simp [insert_subset_iff, hv8W, hh1W, hh2W]
  have hc3 : ({v8, h1, h2} : B).card = 3 := by rw [card_insert_of_notMem (by simp [hv8h1.symm, hv8h2.symm]), card_pair hh12]
  obtain ⟨h3, hh3_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hsub3, hWeq, hhi4, hc3] : (W \ {v8, h1, h2}).card = 1)
  have hh3m : h3 ∈ W \ {v8, h1, h2} := hh3_eq.symm ▸ mem_singleton_self h3
  have hh3W : h3 ∈ W := (mem_sdiff.mp hh3m).1
  have hh3v8 : h3 ≠ v8 := fun h => (mem_sdiff.mp hh3m).2 (by simp [h])
  have hh3h1 : h3 ≠ h1 := fun h => (mem_sdiff.mp hh3m).2 (by simp [h])
  have hh3h2 : h3 ≠ h2 := fun h => (mem_sdiff.mp hh3m).2 (by simp [h])
  have hW_eq4 : W = {v8, h1, h2, h3} := (eq_of_subset_of_card_le
    (by simp [insert_subset_iff, hv8W, hh1W, hh2W, hh3W])
    (by rw [card_insert_of_notMem (by simp [hv8h1.symm, hv8h2.symm, hh3v8.symm]),
            card_insert_of_notMem (by simp [hh12, hh3h1.symm]), card_pair hh3h2.symm, hWeq, hhi4])).symm
  -- Helper: second hard neighbor of x ∈ W other than y!
  have hsecond (x y : V) (hxW : x ∈ W) : ∃ u ∈ W, u ≠ y ∧ u ≠ x ∧ ({x, u} : B) ∈ remaining M A := by
    have hpos : 0 < (((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).erase {y, x}).card := by
      have := hdeg2 x hxW
      by_cases hmem : ({y, x} : B) ∈ (HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W
      · rw [card_erase_of_mem hmem]; omega
      · rw [erase_eq_of_notMem hmem]; omega
    obtain ⟨e, he⟩ := card_pos.mp hpos
    obtain ⟨heH, hxe, heW⟩ := mem_filter.mp (mem_erase.mp he).2
    obtain ⟨u, hxu, he_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp heH).1).1) hxe
    exact ⟨u, heW (by rw [he_eq]; simp), fun h => (mem_erase.mp he).1 (he_eq.trans (by rw [h, pair_comm])), hxu, he_eq ▸ (mem_filter.mp heH).1⟩
  -- h1's second hard neighbor must be h3 (not v8, not h1, not h2); similarly for h2!
  have hrem_13 : ({h1, h3} : B) ∈ remaining M A := by
    obtain ⟨u, huW, hu_nv8, hu_nh1, hrem_u⟩ := hsecond h1 v8 hh1W
    rw [hW_eq4] at huW; simp only [mem_insert, mem_singleton] at huW
    rcases huW with rfl | rfl | rfl | rfl
    · exact (hu_nv8 rfl).elim
    · exact (hu_nh1 rfl).elim
    · exact (hnot_12 hrem_u).elim
    · exact hrem_u
  have hrem_23 : ({h2, h3} : B) ∈ remaining M A := by
    obtain ⟨u, huW, hu_nv8, hu_nh2, hrem_u⟩ := hsecond h2 v8 hh2W
    rw [hW_eq4] at huW; simp only [mem_insert, mem_singleton] at huW
    rcases huW with rfl | rfl | rfl | rfl
    · exact (hu_nv8 rfl).elim
    · exact (hnot_12 (by rw [pair_comm]; exact hrem_u)).elim
    · exact (hu_nh2 rfl).elim
    · exact hrem_u
  -- Step 1: v8 has ac A v8 = 3, |used v8| = 4, F(h1) ⊆ used v8 (size 3) => ≥ 2 absorbed edges of v8 have color ∉ used h1!
  have hac_v8 : ac A v8 = 3 := by have h5 : rd M A v8 = 5 := (mem_filter.mp (hW hv8W)).2; have := rd_add_ac hA v8; omega
  have hFh1_sub : (univ : Finset I) \ used c A h1 ⊆ used c A v8 := fun i hi => by
    obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem_v1
    exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
  have hv8_ai_ge2 : 2 ≤ ((ai A v8).filter fun p => p.2 ∉ used c A h1).card := by
    have hle1 : ((ai A v8).filter fun p => p.2 ∈ used c A h1).card ≤ 1 := by
      have hsub : ((ai A v8).filter fun p => p.2 ∈ used c A h1).image Prod.snd ⊆ used c A v8 \ ((univ : Finset I) \ used c A h1) := fun i hi => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        exact mem_sdiff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp (mem_filter.mp hp).1).2, rfl⟩),
          fun h => (mem_sdiff.mp h).2 (mem_filter.mp hp).2⟩
      have hinj : Set.InjOn Prod.snd (((ai A v8).filter fun p => p.2 ∈ used c A h1 : Assign) : Set Entry) := fun p1 h1' p2 h2' heq => by
        by_contra hne
        exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp h1').1).1 p2 (mem_filter.mp (mem_filter.mp h2').1).1 hne).2 heq)
          (mem_filter.mp (mem_filter.mp h1').1).2 (mem_filter.mp (mem_filter.mp h2').1).2
      have h := card_le_card hsub
      rw [card_image_of_injOn hinj, card_sdiff_of_subset hFh1_sub, (hF3 v8 hv8W).2, (hF3 h1 hh1W).1] at h; exact h
    have hsp := card_filter_add_card_filter_not (s := ai A v8) (p := fun p => p.2 ∈ used c A h1)
    change _ + _ = ac A v8 at hsp; omega
  obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < ((ai A v8).filter fun p => p.2 ∉ used c A h1).card)
  -- Helper: any q ∈ ai A v8 with q.2 ∉ used c A h1 gives z ∈ U \ high M with triples containing {h1, z} and {h2, z}!
  have hv8_mate (q : Entry) (hq : q ∈ (ai A v8).filter fun p => p.2 ∉ used c A h1) :
      ∃ z ∈ U \ high M, q.1 = {v8, z} ∧ (∃ t ∈ Triples M, h1 ∈ t ∧ z ∈ t) ∧ (∃ t ∈ Triples M, h2 ∈ t ∧ z ∈ t) := by
    have hq_ai := (mem_filter.mp hq).1; have hq_nh1 := (mem_filter.mp hq).2
    have hqA := (mem_filter.mp hq_ai).1
    obtain ⟨z, hv8z, hq_eq⟩ := ends (pair2 (hA.1 q hqA).1) (mem_filter.mp hq_ai).2
    have hq_pair : (({v8, z} : B), q.2) ∈ A := by rcases q with ⟨e, i⟩; dsimp at hq_eq ⊢; rwa [← hq_eq]
    have hrz4 : 4 ≤ rd M A z := by
      have hrh1 : rd M A h1 = 5 := (mem_filter.mp (hW hh1W)).2
      have := swap_rd_le7 h8 hA hm (by rw [pair_comm]; exact hrem_v1) hq_pair hq_nh1; omega
    have hrec := recolor_no_common_free7 h8 hA hm (by rw [pair_comm]; exact hrem_v1) hq_pair hq_nh1
    have hzU : z ∈ U := mem_sdiff.mpr ⟨mem_univ _, fun hts => by have := htstar_pd3 z hts; have := rd_add_ac hA z; omega⟩
    have hz_nh1 : z ≠ h1 := fun h => (mem_sdiff.mp hrem_v1).2 (mem_image.mpr ⟨q, hqA, h ▸ hq_eq⟩)
    have hz_nh2 : z ≠ h2 := fun h => (mem_sdiff.mp hrem_v2).2 (mem_image.mpr ⟨q, hqA, h ▸ hq_eq⟩)
    have hz_nh3 : z ≠ h3 := fun h => by
      subst h
      have hdj_v3 : Disjoint ((univ : Finset I) \ used c A v8) ((univ : Finset I) \ used c A z) := by
        rw [disjoint_left]; intro i h1' h2'
        exact (mem_union.mp (hrec.symm ▸ mem_univ i)).elim (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').2
      have h9 : (((univ : Finset I) \ used c A v8) ∪ ((univ : Finset I) \ used c A z) ∪ ((univ : Finset I) \ used c A h1)).card = 9 := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_rem v8 h1 hrem_v1, hdj_rem z h1 (by rw [pair_comm]; exact hrem_13)⟩),
            card_union_of_disjoint hdj_v3, (hF3 v8 hv8W).1, (hF3 z hh3W).1, (hF3 h1 hh1W).1]
      have hle7 := card_le_univ (((univ : Finset I) \ used c A v8) ∪ ((univ : Finset I) \ used c A z) ∪ ((univ : Finset I) \ used c A h1))
      rw [Fintype.card_fin] at hle7; omega
    have hz_nH : z ∉ high M := fun hzh => by
      have hzW : z ∈ W := hWeq.symm ▸ hzh
      rw [hW_eq4] at hzW; simp only [mem_insert, mem_singleton] at hzW
      rcases hzW with rfl | rfl | rfl | rfl; exact hv8z rfl; exact hz_nh1 rfl; exact hz_nh2 rfl; exact hz_nh3 rfl
    have hz_in : z ∈ U \ high M := mem_sdiff.mpr ⟨hzU, hz_nH⟩
    obtain ⟨htdz3, hpdz5⟩ := hU_rest z hz_in
    have hacz1 : ac A z = 1 := by
      have hpos : 1 ≤ ac A z := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, by rw [hq_eq]; simp⟩⟩
      have := rd_add_ac hA z; omega
    have hpdz_eq5 : pd M z = 5 := by have := rd_add_ac hA z; omega
    have huz4 : (used c A z).card = 4 := by rw [used_card hc hA z]; omega
    have hFv8_sub : (univ : Finset I) \ used c A v8 ⊆ used c A z := fun i hi =>
      (mem_union.mp (hrec.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
    have hmk_tr (hi : V) (hhiW : hi ∈ W) (hrem_vi : ({v8, hi} : B) ∈ remaining M A) (hz_nhi : z ≠ hi) (hhi_nv8 : hi ≠ v8) :
        ∃ t ∈ Triples M, hi ∈ t ∧ z ∈ t := by
      have hnot_rem : ({hi, z} : B) ∉ remaining M A := fun hrem => by
        have hFhi_sub : (univ : Finset I) \ used c A hi ⊆ used c A z := fun i hi' => by
          obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
          exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi').2
        have h6 := card_le_card (union_subset hFv8_sub hFhi_sub)
        rw [card_union_of_disjoint (hdj_rem v8 hi hrem_vi), (hF3 v8 hv8W).1, (hF3 hi hhiW).1] at h6; omega
      have hnot_P : ({z, hi} : B) ∉ Pairs M := fun hP => by
        refine hnot_rem (mem_sdiff.mpr ⟨by rw [pair_comm]; exact hP, fun himg => ?_⟩)
        obtain ⟨q', hq'A, hq'f⟩ := mem_image.mp himg
        have hq'eq : q' = q := card_le_one.mp (le_of_eq hacz1) q' (mem_filter.mpr ⟨hq'A, by rw [hq'f]; simp⟩)
          q (mem_filter.mpr ⟨hqA, by rw [hq_eq]; simp⟩)
        have hhi_in : hi ∈ ({v8, z} : B) := by rw [← hq_eq, ← hq'eq, hq'f]; simp
        rcases mem_insert.mp hhi_in with h1' | h2'
        · exact hhi_nv8 h1'
        · exact hz_nhi (mem_singleton.mp h2').symm
      obtain ⟨t, htT, hzt, hhit⟩ := one_eleven_exact_cover hC (by omega : 2 * td M z + pd M z = 11) hz_nhi.symm hnot_P
      exact ⟨t, htT, hhit, hzt⟩
    exact ⟨z, hz_in, hq_eq, hmk_tr h1 hh1W hrem_v1 hz_nh1 hv8h1, hmk_tr h2 hh2W hrem_v2 hz_nh2 hv8h2⟩
  obtain ⟨z1, hz1_in, hq1_eq, ⟨t11, ht11T, hh1t11, hz1t11⟩, ⟨t21, ht21T, hh2t21, hz1t21⟩⟩ := hv8_mate q1 hq1
  obtain ⟨z2, hz2_in, hq2_eq, ⟨t12, ht12T, hh1t12, hz2t12⟩, ⟨t22, ht22T, hh2t22, hz2t22⟩⟩ := hv8_mate q2 hq2
  have hz12 : z1 ≠ z2 := fun h => (hA.2 q1 (mem_filter.mp (mem_filter.mp hq1).1).1 q2 (mem_filter.mp (mem_filter.mp hq2).1).1 hq12).1
    (hq1_eq.trans (h ▸ hq2_eq.symm))
  -- Step 2: h1's 2 triples are t11 (through z1) and t12 (through z2), so {h1, h2} is NOT in any triple => ({h1, h2}, j) ∈ A!
  have hh1_td2_pd7 := hhi_rest h1 (mem_erase.mpr ⟨hv8h1, hWeq ▸ hh1W⟩)
  have hh2_td2_pd7 := hhi_rest h2 (mem_erase.mpr ⟨hv8h2, hWeq ▸ hh2W⟩)
  have ht11_ne_t12 : t11 ≠ t12 := fun heq => by
    subst heq
    have hne_ts : t11 ≠ tstar := fun h => (mem_sdiff.mp (hhi_sub_U (hWeq ▸ hh1W))).2 (h ▸ hh1t11)
    have hsub : ({h1, z1, z2} : B) ⊆ t11 ∩ U := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
      exact ⟨⟨hh1t11, hhi_sub_U (hWeq ▸ hh1W)⟩, ⟨hz1t11, (mem_sdiff.mp hz1_in).1⟩, ⟨hz2t12, (mem_sdiff.mp hz2_in).1⟩⟩
    have hz1_nh1 : z1 ≠ h1 := fun h => (mem_sdiff.mp hz1_in).2 (h ▸ (hWeq ▸ hh1W))
    have hz2_nh1 : z2 ≠ h1 := fun h => (mem_sdiff.mp hz2_in).2 (h ▸ (hWeq ▸ hh1W))
    have hc' := (card_le_card hsub).trans (le_of_eq (hT_split t11 (mem_erase.mpr ⟨hne_ts, ht11T⟩)))
    rw [card_insert_of_notMem (by simp [hz1_nh1.symm, hz2_nh1.symm]), card_pair hz12] at hc'; omega
  have hh1h2_P : ({h1, h2} : B) ∈ Pairs M := by
    by_contra hnp
    obtain ⟨t, htT, hh1t, hh2t⟩ := one_eleven_exact_cover hC (by omega : 2 * td M h1 + pd M h1 = 11) hh12.symm hnp
    have ht_eq : (Triples M).filter (h1 ∈ ·) = {t11, t12} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, ht11T, hh1t11, ht12T, hh1t12])
      (by rw [card_pair ht11_ne_t12]; change td M h1 ≤ 2; omega)).symm
    have htm : t ∈ ({t11, t12} : S) := ht_eq ▸ mem_filter.mpr ⟨htT, hh1t⟩
    have hbad (ti : B) (htiT : ti ∈ Triples M) (hh1ti : h1 ∈ ti) (hh2ti : h2 ∈ ti) (z : V) (hz_in : z ∈ U \ high M) (hzti : z ∈ ti) : False := by
      have hne_ts : ti ≠ tstar := fun h => (mem_sdiff.mp (hhi_sub_U (hWeq ▸ hh1W))).2 (h ▸ hh1ti)
      have hz_nh1 : z ≠ h1 := fun h => (mem_sdiff.mp hz_in).2 (h ▸ (hWeq ▸ hh1W))
      have hz_nh2 : z ≠ h2 := fun h => (mem_sdiff.mp hz_in).2 (h ▸ (hWeq ▸ hh2W))
      have hsub : ({h1, h2, z} : B) ⊆ ti ∩ U := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
        exact ⟨⟨hh1ti, hhi_sub_U (hWeq ▸ hh1W)⟩, ⟨hh2ti, hhi_sub_U (hWeq ▸ hh2W)⟩, ⟨hzti, (mem_sdiff.mp hz_in).1⟩⟩
      have hc' := (card_le_card hsub).trans (le_of_eq (hT_split ti (mem_erase.mpr ⟨hne_ts, htiT⟩)))
      rw [card_insert_of_notMem (by simp [hh12, hz_nh1.symm]), card_pair hz_nh2.symm] at hc'; omega
    rcases mem_insert.mp htm with rfl | h2'
    · exact hbad t htT hh1t hh2t z1 hz1_in hz1t11
    · rw [mem_singleton.mp h2'] at hh1t hh2t htT; exact hbad t12 ht12T hh1t12 hh2t z2 hz2_in hz2t12
  have hh1h2_img : ({h1, h2} : B) ∈ A.image Prod.fst := by
    by_contra hnot; exact hnot_12 (mem_sdiff.mpr ⟨hh1h2_P, hnot⟩)
  obtain ⟨q12, hq12A, hq12_fst⟩ := mem_image.mp hh1h2_img
  have hq12_pair : (({h1, h2} : B), q12.2) ∈ A := by rcases q12 with ⟨e, i⟩; dsimp at hq12_fst ⊢; rwa [← hq12_fst]
  -- Step 3: q12.2 ∈ used c A v8 (else recolor gives F v8, F h1, F h2 pairwise disjoint => 9 > 7)!
  have hq12_in_v8 : q12.2 ∈ used c A v8 := by
    by_contra hnot
    have hrec := recolor_no_common_free7 h8 hA hm hrem_v1 hq12_pair hnot
    have hdj_12 : Disjoint ((univ : Finset I) \ used c A h1) ((univ : Finset I) \ used c A h2) := by
      rw [disjoint_left]; intro i h1' h2'
      exact (mem_union.mp (hrec.symm ▸ mem_univ i)).elim (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').2
    have h9 : (((univ : Finset I) \ used c A h1) ∪ ((univ : Finset I) \ used c A h2) ∪ ((univ : Finset I) \ used c A v8)).card = 9 := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_rem h1 v8 (by rw [pair_comm]; exact hrem_v1), hdj_rem h2 v8 (by rw [pair_comm]; exact hrem_v2)⟩),
          card_union_of_disjoint hdj_12, (hF3 h1 hh1W).1, (hF3 h2 hh2W).1, (hF3 v8 hv8W).1]
    have hle7 := card_le_univ (((univ : Finset I) \ used c A h1) ∪ ((univ : Finset I) \ used c A h2) ∪ ((univ : Finset I) \ used c A v8))
    rw [Fintype.card_fin] at hle7; omega
  -- Step 4: For EACH hi ∈ {h1, h2}, its OTHER absorbed edge ({hi, wi}, ji) has ji ∈ F(v8) (∉ used v8),
  -- forcing wi ∈ U \ high M, ac A wi = 1, AND {v8, wi} lies in v8's unique triple!
  have hother_mate (hi hj : V) (hhiW : hi ∈ W) (hhjW : hj ∈ W) (hhi_nv8 : hi ≠ v8) (hhij : hi ≠ hj)
      (hrem_vi : ({v8, hi} : B) ∈ remaining M A) (hrem_i3 : ({hi, h3} : B) ∈ remaining M A)
      (hq12_eq : q12.1 = {hi, hj}) (hhi_pd7 : pd M hi = 7) :
      ∃ w ∈ U \ high M, ∃ r ∈ A, r.1 = {hi, w} ∧ ac A w = 1 ∧ ∃ t ∈ Triples M, v8 ∈ t ∧ w ∈ t := by
    have hac_i : ac A hi = 2 := by have h5 : rd M A hi = 5 := (mem_filter.mp (hW hhiW)).2; have := rd_add_ac hA hi; omega
    have hq12_ai : q12 ∈ ai A hi := mem_filter.mpr ⟨hq12A, by rw [hq12_eq]; simp⟩
    obtain ⟨r, hr_er⟩ := card_pos.mp (by rw [card_erase_of_mem hq12_ai]; change 0 < ac A hi - 1; omega : 0 < ((ai A hi).erase q12).card)
    have hr_ne : r ≠ q12 := (mem_erase.mp hr_er).1
    have hr_ai : r ∈ ai A hi := (mem_erase.mp hr_er).2
    have hrA := (mem_filter.mp hr_ai).1
    obtain ⟨w, hhiw, hr_eq⟩ := ends (pair2 (hA.1 r hrA).1) (mem_filter.mp hr_ai).2
    have hr_pair : (({hi, w} : B), r.2) ∈ A := by rcases r with ⟨e, i⟩; dsimp at hr_eq ⊢; rwa [← hr_eq]
    have hr_ne_c : r.2 ≠ q12.2 := fun heq =>
      disjoint_left.mp ((hA.2 r hrA q12 hq12A hr_ne).2 heq) (mem_filter.mp hr_ai).2 (mem_filter.mp hq12_ai).2
    have hFv8_sub : (univ : Finset I) \ used c A v8 ⊆ used c A hi := fun i hi' => by
      obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem_vi
      exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi').2
    have heq_ui : used c A hi = insert q12.2 ((univ : Finset I) \ used c A v8) :=
      (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨q12, hq12A, by rw [hq12_eq]; simp, rfl⟩), hFv8_sub⟩)
        (by change (used c A hi).card ≤ _; rw [(hF3 hi hhiW).2, card_insert_of_notMem (by simp [hq12_in_v8]), (hF3 v8 hv8W).1])).symm
    have hr_nv8 : r.2 ∉ used c A v8 := by
      have hm_ui : r.2 ∈ used c A hi := mem_union_right _ (mem_pc.mpr ⟨r, hrA, (mem_filter.mp hr_ai).2, rfl⟩)
      rw [heq_ui] at hm_ui; exact (mem_sdiff.mp ((mem_insert.mp hm_ui).resolve_left hr_ne_c)).2
    have hrw4 : 4 ≤ rd M A w := by
      have hrv8 : rd M A v8 = 5 := (mem_filter.mp (hW hv8W)).2
      have := swap_rd_le7 h8 hA hm hrem_vi hr_pair hr_nv8; omega
    have hrec := recolor_no_common_free7 h8 hA hm hrem_vi hr_pair hr_nv8
    have hwU : w ∈ U := mem_sdiff.mpr ⟨mem_univ _, fun hts => by have := htstar_pd3 w hts; have := rd_add_ac hA w; omega⟩
    have hw_nv8 : w ≠ v8 := fun h => (mem_sdiff.mp hrem_vi).2 (mem_image.mpr ⟨r, hrA, by rw [hr_eq, h, pair_comm]⟩)
    have hw_nhj : w ≠ hj := fun h => (hA.2 r hrA q12 hq12A hr_ne).1 (hr_eq.trans (h ▸ hq12_eq.symm))
    have hw_nh3 : w ≠ h3 := fun h => (mem_sdiff.mp hrem_i3).2 (mem_image.mpr ⟨r, hrA, h ▸ hr_eq⟩)
    have hw_nH : w ∉ high M := fun hwh => by
      have hwW : w ∈ W := hWeq.symm ▸ hwh
      rw [hW_eq4] at hwW; simp only [mem_insert, mem_singleton] at hwW
      rcases hwW with hw_eq | hw_eq | hw_eq | hw_eq
      · exact hw_nv8 hw_eq
      · have hmem : w ∈ ({hi, hj} : B) := by rw [← hq12_eq, hq12_fst, hw_eq]; simp
        rcases mem_insert.mp hmem with h' | h'
        · exact hhiw h'
        · exact hw_nhj (mem_singleton.mp h')
      · have hmem : w ∈ ({hi, hj} : B) := by rw [← hq12_eq, hq12_fst, hw_eq]; simp
        rcases mem_insert.mp hmem with h' | h'
        · exact hhiw h'
        · exact hw_nhj (mem_singleton.mp h')
      · exact hw_nh3 hw_eq
    have hw_in : w ∈ U \ high M := mem_sdiff.mpr ⟨hwU, hw_nH⟩
    obtain ⟨htdw3, hpdw5⟩ := hU_rest w hw_in
    have hacw1 : ac A w = 1 := by
      have hpos : 1 ≤ ac A w := card_pos.mpr ⟨r, mem_filter.mpr ⟨hrA, by rw [hr_eq]; simp⟩⟩
      have := rd_add_ac hA w; omega
    have hpdw_eq5 : pd M w = 5 := by have := rd_add_ac hA w; omega
    have huw4 : (used c A w).card = 4 := by rw [used_card hc hA w]; omega
    have hFhi_sub : (univ : Finset I) \ used c A hi ⊆ used c A w := fun i hi' =>
      (mem_union.mp (hrec.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi').2
    have hnot_rem_v8w : ({v8, w} : B) ∉ remaining M A := fun hrem => by
      have hFv8_w : (univ : Finset I) \ used c A v8 ⊆ used c A w := fun i hi' => by
        obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
        exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi').2
      have h6 := card_le_card (union_subset hFhi_sub hFv8_w)
      rw [card_union_of_disjoint (hdj_rem hi v8 (by rw [pair_comm]; exact hrem_vi)), (hF3 hi hhiW).1, (hF3 v8 hv8W).1] at h6; omega
    have hnot_P_v8w : ({w, v8} : B) ∉ Pairs M := fun hP => by
      refine hnot_rem_v8w (mem_sdiff.mpr ⟨by rw [pair_comm]; exact hP, fun himg => ?_⟩)
      obtain ⟨r', hr'A, hr'f⟩ := mem_image.mp himg
      have hr'eq : r' = r := card_le_one.mp (le_of_eq hacw1) r' (mem_filter.mpr ⟨hr'A, by rw [hr'f]; simp⟩)
        r (mem_filter.mpr ⟨hrA, by rw [hr_eq]; simp⟩)
      have hv8_in : v8 ∈ ({hi, w} : B) := by rw [← hr_eq, ← hr'eq, hr'f]; simp
      rcases mem_insert.mp hv8_in with h1' | h2'
      · exact hhi_nv8 h1'.symm
      · exact hw_nv8 (mem_singleton.mp h2').symm
    obtain ⟨t, htT, hwt, hv8t⟩ := one_eleven_exact_cover hC (by omega : 2 * td M w + pd M w = 11) hw_nv8.symm hnot_P_v8w
    exact ⟨w, hw_in, r, hrA, hr_eq, hacw1, t, htT, hv8t, hwt⟩
  obtain ⟨w1, hw1_in, r1, hr1A, hr1_eq, hacw1, tv1, htv1T, hv8tv1, hw1tv1⟩ :=
    hother_mate h1 h2 hh1W hh2W hv8h1 hh12 hrem_v1 hrem_13 hq12_fst hh1_td2_pd7.2
  obtain ⟨w2, hw2_in, r2, hr2A, hr2_eq, _, tv2, htv2T, hv8tv2, hw2tv2⟩ :=
    hother_mate h2 h1 hh2W hh1W hv8h2 hh12.symm hrem_v2 hrem_23 (hq12_fst.trans (pair_comm h1 h2)) hh2_td2_pd7.2
  -- Since td M v8 = 1, tv1 = tv2, and |(tv1 ∩ U)| = 2 forces w1 = w2!
  have htv_eq : tv1 = tv2 := card_le_one.mp (le_of_eq hv8_td1) tv1 (mem_filter.mpr ⟨htv1T, hv8tv1⟩) tv2 (mem_filter.mpr ⟨htv2T, hv8tv2⟩)
  rw [← htv_eq] at hw2tv2
  have hw1_eq_w2 : w1 = w2 := by
    by_contra hne
    have hne_ts : tv1 ≠ tstar := fun h => (mem_sdiff.mp (hhi_sub_U hv8_h)).2 (h ▸ hv8tv1)
    have hw1_nv8 : w1 ≠ v8 := fun h => (mem_sdiff.mp hw1_in).2 (h ▸ hv8_h)
    have hw2_nv8 : w2 ≠ v8 := fun h => (mem_sdiff.mp hw2_in).2 (h ▸ hv8_h)
    have hsub : ({v8, w1, w2} : B) ⊆ tv1 ∩ U := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
      exact ⟨⟨hv8tv1, hhi_sub_U hv8_h⟩, ⟨hw1tv1, (mem_sdiff.mp hw1_in).1⟩, ⟨hw2tv2, (mem_sdiff.mp hw2_in).1⟩⟩
    have hc' := (card_le_card hsub).trans (le_of_eq (hT_split tv1 (mem_erase.mpr ⟨hne_ts, htv1T⟩)))
    rw [card_insert_of_notMem (by simp [hw1_nv8.symm, hw2_nv8.symm]), card_pair hne] at hc'; omega
  -- Contradicts ac A w1 = 1 (r1 and r2 are two distinct absorbed edges at w1)!
  rw [← hw1_eq_w2] at hr2_eq
  have hr12_eq : r1 = r2 := card_le_one.mp (le_of_eq hacw1) r1 (mem_filter.mpr ⟨hr1A, by rw [hr1_eq]; simp⟩)
    r2 (mem_filter.mpr ⟨hr2A, by rw [hr2_eq]; simp⟩)
  have hh1_in : h1 ∈ ({h2, w1} : B) := by rw [← hr2_eq, ← hr12_eq, hr1_eq]; simp
  rcases mem_insert.mp hh1_in with h1' | h2'
  · exact hh12 h1'
  · exact (mem_sdiff.mp hw1_in).2 (mem_singleton.mp h2' ▸ (hWeq ▸ hh1W))

set_option maxHeartbeats 1600000 in
/-- OneEleven certificate for max pair degree 8. -/
theorem one_eleven_solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro L M hC h8 hex8 h11
  change ∀ v, pd M v ≤ 8 at h8
  obtain ⟨v8, hv8_pd8⟩ := hex8
  change pd M v8 = 8 at hv8_pd8
  obtain ⟨hT12, tstar, htstar, hmeet_all⟩ := h11
  let U := (univ : B) \ tstar
  have htstar3 : tstar.card = 3 := h3_triples hC tstar htstar
  have hU9 : U.card = 9 := by dsimp [U]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, htstar3]
  -- Sum of td on tstar = 14, every w ∈ tstar has td ≥ 4, pd ≤ 3, w ∉ high M!
  have hsum_tstar : ∑ w ∈ tstar, td M w = 14 := by
    have hcount := E19H4R1Analytic.block_inter_deg_eq (hlin_triples hC) htstar
    rw [filter_true_of_mem hmeet_all, card_erase_of_mem htstar, hT12] at hcount
    have hge1 (w : V) (hw : w ∈ tstar) : 1 ≤ td M w := card_pos.mpr ⟨tstar, mem_filter.mpr ⟨htstar, hw⟩⟩
    have hsub : ∑ w ∈ tstar, (td M w - 1) + tstar.card = ∑ w ∈ tstar, td M w := by
      calc ∑ w ∈ tstar, (td M w - 1) + tstar.card
          = ∑ w ∈ tstar, (td M w - 1) + ∑ _w ∈ tstar, 1 := by simp
        _ = ∑ w ∈ tstar, ((td M w - 1) + 1) := by rw [← sum_add_distrib]
        _ = ∑ w ∈ tstar, td M w := sum_congr rfl fun w hw => Nat.sub_add_cancel (hge1 w hw)
    change 11 = ∑ w ∈ tstar, (td M w - 1) at hcount; omega
  have htstar_td4 (w : V) (hw : w ∈ tstar) : 4 ≤ td M w := by
    rw [← add_sum_erase tstar (td M) hw] at hsum_tstar
    have hrest : ∑ x ∈ tstar.erase w, td M x ≤ 10 := by
      calc _ ≤ ∑ _x ∈ tstar.erase w, 5 := sum_le_sum fun x _ => by have := d_bound hC x; omega
        _ = 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hw, htstar3]
    omega
  have htstar_pd3 (w : V) (hw : w ∈ tstar) : pd M w ≤ 3 := by have := htstar_td4 w hw; have := d_bound hC w; omega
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
  have hsum_U : ∑ u ∈ U, td M u = 22 := by
    have hs := sum_sdiff (subset_univ tstar) (f := td M)
    rw [sum_td_all hC, hT12, hsum_tstar] at hs
    change ∑ u ∈ U, td M u + 14 = 3 * 12 at hs; omega
  have hsum_def : ∑ u ∈ U, (3 - td M u) = 5 := by
    have h1 : ∑ u ∈ U, (3 - td M u) + ∑ u ∈ U, td M u = ∑ u ∈ U, 3 := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun u hu => Nat.sub_add_cancel (hU_td3 u hu)
    rw [sum_const, smul_eq_mul, hU9, hsum_U] at h1; omega
  have hv8_td_le1 : td M v8 ≤ 1 := by have := d_bound hC v8; omega
  have hv8U : v8 ∈ U := mem_sdiff.mpr ⟨mem_univ _, fun h => by have := htstar_pd3 v8 h; omega⟩
  have hhigh_sub_U : high M ⊆ U := fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hts => by
    have := (mem_filter.mp hx).2; have := htstar_pd3 x hts; have := d_bound hC x; omega⟩
  have hhigh_td_le2 (x : V) (hx : x ∈ high M) : td M x ≤ 2 := by
    have := (mem_filter.mp hx).2; have := d_bound hC x; omega
  have hhigh_le4 : (high M).card ≤ 4 := by
    by_cases hv8_0 : td M v8 = 0
    · have hv8_nh : v8 ∉ high M := fun h => by have := (mem_filter.mp h).2; omega
      have hsub : high M ⊆ U.erase v8 := fun x hx => mem_erase.mpr ⟨fun h => hv8_nh (h ▸ hx), hhigh_sub_U hx⟩
      have h1 : (high M).card ≤ ∑ u ∈ U.erase v8, (3 - td M u) := by
        calc (high M).card = ∑ _u ∈ high M, 1 := by simp
          _ ≤ ∑ u ∈ high M, (3 - td M u) := sum_le_sum fun u hu => by have := hhigh_td_le2 u hu; omega
          _ ≤ ∑ u ∈ U.erase v8, (3 - td M u) := sum_le_sum_of_subset hsub
      rw [← add_sum_erase U (fun u => 3 - td M u) hv8U, hv8_0] at hsum_def; omega
    · have hv8_1 : td M v8 = 1 := by omega
      have hv8_h : v8 ∈ high M := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have h1 : 2 + ((high M).erase v8).card ≤ ∑ u ∈ high M, (3 - td M u) := by
        rw [← add_sum_erase (high M) (fun u => 3 - td M u) hv8_h, hv8_1]
        have h2 : ((high M).erase v8).card ≤ ∑ u ∈ (high M).erase v8, (3 - td M u) := by
          calc _ = ∑ _u ∈ (high M).erase v8, 1 := by simp
            _ ≤ _ := sum_le_sum fun u hu => by have := hhigh_td_le2 u (mem_erase.mp hu).2; omega
        omega
      have hle5 := sum_le_sum_of_subset (f := fun u => 3 - td M u) hhigh_sub_U
      rw [card_erase_of_mem hv8_h] at h1; omega
  -- Paired 7-coloring c and optimal absorption A!
  have hfull12 : (Triples M).card = 12 → ((Triples M).biUnion id).card = 12 := fun _ => by
    have htr : Triples M = Triples L := Core.triples hC; rw [htr]; exact Core.full hC
  obtain ⟨c, hc, hpaired⟩ := E19SevenPalette.seven_coloring (Triples M) (le_of_eq hT12) hfull12 (h3_triples hC) (hlin_triples hC)
  obtain ⟨A, hA, hm, hcard⟩ := best c
  -- Helper when |high M| = 4: exact degree structure on U!
  have hhi4_struct (hhi4 : (high M).card = 4) :
      td M v8 = 1 ∧ v8 ∈ high M ∧ (∀ h ∈ (high M).erase v8, td M h = 2 ∧ pd M h = 7) ∧
      (∀ u ∈ U \ high M, td M u = 3 ∧ pd M u ≤ 5) := by
    have hv8_1 : td M v8 = 1 := by
      by_contra hne
      have hv8_0 : td M v8 = 0 := by omega
      have hv8_nh : v8 ∉ high M := fun h => by have := (mem_filter.mp h).2; omega
      have hsub : high M ⊆ U.erase v8 := fun x hx => mem_erase.mpr ⟨fun h => hv8_nh (h ▸ hx), hhigh_sub_U hx⟩
      have h1 : (high M).card ≤ ∑ u ∈ U.erase v8, (3 - td M u) := by
        calc (high M).card = ∑ _u ∈ high M, 1 := by simp
          _ ≤ ∑ u ∈ high M, (3 - td M u) := sum_le_sum fun u hu => by have := hhigh_td_le2 u hu; omega
          _ ≤ ∑ u ∈ U.erase v8, (3 - td M u) := sum_le_sum_of_subset hsub
      rw [← add_sum_erase U (fun u => 3 - td M u) hv8U, hv8_0] at hsum_def; omega
    have hv8_h : v8 ∈ high M := mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hsum_hi : ∑ u ∈ high M, (3 - td M u) = 5 := by
      have hge5 : 5 ≤ ∑ u ∈ high M, (3 - td M u) := by
        rw [← add_sum_erase (high M) (fun u => 3 - td M u) hv8_h, hv8_1]
        have h2 : 3 ≤ ∑ u ∈ (high M).erase v8, (3 - td M u) := by
          calc 3 = ∑ _u ∈ (high M).erase v8, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hv8_h, hhi4]
            _ ≤ _ := sum_le_sum fun u hu => by have := hhigh_td_le2 u (mem_erase.mp hu).2; omega
        omega
      have hle5 := (sum_le_sum_of_subset (f := fun u => 3 - td M u) hhigh_sub_U).trans (le_of_eq hsum_def)
      omega
    have hrest_eq : ∀ h ∈ (high M).erase v8, td M h = 2 ∧ pd M h = 7 := fun h hh => by
      have hsum_er : ∑ u ∈ (high M).erase v8, (3 - td M u) = 3 := by
        rw [← add_sum_erase (high M) (fun u => 3 - td M u) hv8_h, hv8_1] at hsum_hi; omega
      rw [← add_sum_erase _ _ hh] at hsum_er
      have h2 : 2 ≤ ∑ u ∈ ((high M).erase v8).erase h, (3 - td M u) := by
        calc 2 = ∑ _u ∈ ((high M).erase v8).erase h, 1 := by
                rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hh, card_erase_of_mem hv8_h, hhi4]
          _ ≤ _ := sum_le_sum fun u hu => by have := hhigh_td_le2 u (mem_erase.mp (mem_erase.mp hu).2).2; omega
      have := hhigh_td_le2 h (mem_erase.mp hh).2; have := (mem_filter.mp (mem_erase.mp hh).2).2; have := d_bound hC h
      exact ⟨by omega, by omega⟩
    have hU_rest_eq : ∀ u ∈ U \ high M, td M u = 3 ∧ pd M u ≤ 5 := fun u hu => by
      have h0 : ∑ w ∈ U \ high M, (3 - td M w) = 0 := by
        have := sum_sdiff hhigh_sub_U (f := fun w => 3 - td M w); omega
      have hle := (single_le_sum (f := fun w => 3 - td M w) (fun _ _ => Nat.zero_le _) hu).trans (le_of_eq h0)
      have := hU_td3 u (mem_sdiff.mp hu).1; have := d_bound hC u
      exact ⟨by omega, by omega⟩
    exact ⟨hv8_1, hv8_h, hrest_eq, hU_rest_eq⟩
  -- PART 1: ∀ x, rd M A x ≤ 5!
  have hrd5 : ∀ x : V, rd M A x ≤ 5 := by
    by_cases hhi4 : (high M).card = 4
    · obtain ⟨hv8_1, hv8_h, hrest, hUrest⟩ := hhi4_struct hhi4
      exact one_eleven_deg5_hi4 hC h8 hT12 htstar hmeet_all hsum_tstar htstar_td4 htstar_pd3 hU_td3
        hv8_h hv8_1 hv8_pd8 hhigh_sub_U hhi4 hrest hUrest hc hpaired hA hm hcard
    · exact degree_five_of_three_high hC h8 (by omega) hc hpaired hA hm hcard
  -- Helper: for any u ∈ U with rd M A u = 5, 2 + td M u ≤ (nb (remaining M A) u ∩ U).card!
  have hnb_U_ge (u : V) (huU : u ∈ U) (hru5 : rd M A u = 5) :
      2 + td M u ≤ (nb (remaining M A) u ∩ U).card := by
    have hu_not : u ∉ tstar := (mem_sdiff.mp huU).2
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
      have hsub : ({u, f t} : B) ⊆ ({u, f t} : B) ∩ t.1 := by simp [(mem_filter.mp t.2).2, hf2 t]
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
    have := hU_td3 u huU; omega
  -- PART 2: Prove ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5)!
  have hforest : ForestOn (HardEdges M (remaining M A) 7) (Tight (remaining M A) 5) := by
    intro W hW hWne
    by_contra hno; push Not at hno
    have hdeg2 : ∀ x ∈ W, 2 ≤ ((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).card :=
      fun x hx => by have := hno x hx; omega
    have hload_le4 (v : V) (hvW : v ∈ W) : Load M (12 - 7) v ≤ 4 := by
      have hrv : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
      have := rd_add_ac hA v; have := pd_add_td_le_9 hC h8 v; change td M v + (pd M v - 5) ≤ 4; omega
    have hload_eq4 (v : V) (hvW : v ∈ W) : Load M (12 - 7) v = 4 ↔ v ∈ high M := by
      have hrv : rd M A v = 5 := (mem_filter.mp (hW hvW)).2
      have := rd_add_ac hA v; have := pd_add_td_le_9 hC h8 v
      change td M v + (pd M v - 5) = 4 ↔ v ∈ univ.filter fun x => 9 ≤ pd M x + td M x
      simp only [mem_filter, mem_univ, true_and]; omega
    have hW_sub_U : W ⊆ U := fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hts => by
      have hrx : rd M A x = 5 := (mem_filter.mp (hW hx)).2
      have := htstar_pd3 x hts; have := rd_add_ac hA x; omega⟩
    have hWge3 : 3 ≤ W.card := by
      obtain ⟨u, hu⟩ := hWne
      obtain ⟨e1, he1, e2, he2, h12'⟩ := one_lt_card.mp (by have := hdeg2 u hu; omega :
        1 < ((HardEdges M (remaining M A) 7).filter fun e => u ∈ e ∧ e ⊆ W).card)
      obtain ⟨he1H, hu1, he1W⟩ := mem_filter.mp he1; obtain ⟨he2H, hu2, he2W⟩ := mem_filter.mp he2
      obtain ⟨v1, huv1, he1_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he1H).1).1) hu1
      obtain ⟨v2, huv2, he2_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp he2H).1).1) hu2
      have hv12 : v1 ≠ v2 := fun h => h12' (he1_eq.trans (h ▸ he2_eq.symm))
      have h := card_le_card (show ({u, v1, v2} : B) ⊆ W by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hu, he1W (by rw [he1_eq]; simp), he2W (by rw [he2_eq]; simp)⟩)
      rw [card_insert_of_notMem (by simp [huv1.symm, huv2.symm]), card_pair hv12] at h; exact h
    by_cases hWhigh : W ⊆ high M
    · by_cases hW3 : W.card = 3
      · exact no_triangle_high hC h8 hc hA hm hcard hW hWhigh (fun v hv => (hdeg2 v hv).trans (card_le_card fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)) hW3
      · have hhi4 : (high M).card = 4 := by have := card_le_card hWhigh; omega
        have hWeq : W = high M := eq_of_subset_of_card_le hWhigh (by omega)
        obtain ⟨hv8_1, hv8_h, hrest, hUrest⟩ := hhi4_struct hhi4
        exact one_eleven_forest_Whigh4 hC h8 htstar hmeet_all htstar_pd3 hv8_h hv8_1 hv8_pd8
          hhigh_sub_U hhi4 hrest hUrest hc hA hm hcard hW hWeq hdeg2
    · -- ∃ v ∈ W \ high M!
      -- General analyze_v: works for ANY v ∈ W \ high M (handles ac A h = 4 - td M h ∈ {2, 3} seamlessly)!
      have analyze_v (v : V) (hvW : v ∈ W) (hv_nh : v ∉ high M) :
          ∃ h1 h2 : V, h1 ≠ h2 ∧ h1 ∈ W ∧ h2 ∈ W ∧ h1 ∈ high M ∧ h2 ∈ high M ∧
          ({v, h1} : B) ∈ remaining M A ∧ ({v, h2} : B) ∈ remaining M A ∧
          (used c A v).card = 3 ∧ used c A h1 = univ \ used c A v ∧ used c A h2 = univ \ used c A v ∧
          ∃ Z12 Z34 : B, Z12.card = 4 - td M h1 ∧ Z34.card = 4 - td M h2 ∧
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
            ac A h = 4 - td M h ∧ used c A h = univ \ used c A v := by
          have hrh : rd M A h = 5 := (mem_filter.mp (hW hhW)).2
          have := (mem_filter.mp hhh).2; have := pd_add_td_le_9 hC h8 h; have := rd_add_ac hA h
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
        have build_mates (h : V) (hac : ac A h = 4 - td M h) (huh : used c A h = univ \ used c A v)
            (hrem : ({v, h} : B) ∈ remaining M A) :
            ∃ Z : B, Z.card = 4 - td M h ∧ ∀ z ∈ Z, z ∈ U ∧ 4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧
              4 ≤ (used c A z).card ∧ z ∉ nb (remaining M A) v ∧ z ≠ v ∧ ({h, z} : B) ∉ remaining M A ∧
              ∃ i ∈ used c A h, (({h, z} : B), i) ∈ A := by
          have hex_end (p : ↑(ai A h)) : ∃ z, z ≠ h ∧ p.1.1 = {h, z} :=
            ends (pair2 (hA.1 p.1 (mem_filter.mp p.2).1).1) (mem_filter.mp p.2).2
          choose f hf_ne hf_eq using hex_end
          have hinj : Function.Injective f := fun p1 p2 heq => Subtype.ext <| by
            by_contra h12'
            exact (hA.2 p1.1 (mem_filter.mp p1.2).1 p2.1 (mem_filter.mp p2.2).1 h12').1
              ((hf_eq p1).trans (heq ▸ (hf_eq p2).symm))
          refine ⟨(ai A h).attach.image f, by rw [card_image_of_injective _ hinj, card_attach]; exact hac, fun z hz => ?_⟩
          obtain ⟨p, _, rfl⟩ := mem_image.mp hz
          have hpA := (mem_filter.mp p.2).1; have hp_eq := hf_eq p
          have hp_pair : (({h, f p} : B), p.1.2) ∈ A := by rcases p with ⟨⟨e, i⟩, hp2⟩; dsimp at hp_eq ⊢; rwa [← hp_eq]
          have hip_h : p.1.2 ∈ used c A h := mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩)
          have hip_not_v : p.1.2 ∉ used c A v := by rw [huh] at hip_h; exact (mem_sdiff.mp hip_h).2
          have hrz4 : 4 ≤ rd M A (f p) := by have := swap_rd_le7 h8 hA hm hrem hp_pair hip_not_v; omega
          have hzU : f p ∈ U := mem_sdiff.mpr ⟨mem_univ _, fun hts => by have := htstar_pd3 (f p) hts; have := rd_add_ac hA (f p); omega⟩
          have hrec := recolor_no_common_free7 h8 hA hm hrem hp_pair hip_not_v
          have hv_sub_z : used c A v ⊆ used c A (f p) := fun j hj => by
            have hnot_h : j ∉ used c A h := by rw [huh]; simp [hj]
            exact (mem_union.mp (hrec.symm ▸ mem_univ j)).resolve_left hnot_h
          have hip_z : p.1.2 ∈ used c A (f p) := mem_union_right _ (mem_pc.mpr ⟨_, hp_pair, by simp, rfl⟩)
          have huz4 : 4 ≤ (used c A (f p)).card := by
            have h' := card_le_card (insert_subset_iff.mpr ⟨hip_z, hv_sub_z⟩)
            rw [card_insert_of_notMem hip_not_v, huv3] at h'; exact h'
          have hz_not_nb : f p ∉ nb (remaining M A) v := fun hnb => by
            obtain ⟨heP, heN⟩ := mem_sdiff.mp (mem_nb.mp hnb)
            have hu := no_add hA hm hcard heP heN
            have hzu : used c A (f p) = univ := by rw [← union_eq_right.mpr hv_sub_z, hu]
            have h7z : (used c A (f p)).card = 7 := by rw [hzu, card_univ, Fintype.card_fin]
            have := load_bound_nine hC h8 hc hA (f p); omega
          have hzv : f p ≠ v := fun he => (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hp_pair, by rw [he, pair_comm]⟩)
          have hnot_rem : ({h, f p} : B) ∉ remaining M A := fun hr => (mem_sdiff.mp hr).2 (mem_image.mpr ⟨_, hp_pair, rfl⟩)
          exact ⟨hzU, hrz4, hv_sub_z, huz4, hz_not_nb, hzv, hnot_rem, p.1.2, hip_h, hp_pair⟩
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
          rw [card_insert_of_notMem (by simp [hi12, hi1_nv]), card_insert_of_notMem hi2_nv, huv3] at h; exact h
        have hzh : z ∈ high M := by
          have huc := used_card hc hA z; have hsp := rd_add_ac hA z; have := h1'.2.1
          exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        exact ⟨hzh, fun h => h1'.2.2.2.2.1 (h ▸ mem_nb.mpr hrem1), fun h => h1'.2.2.2.2.1 (h ▸ mem_nb.mpr hrem2)⟩
      -- Helper: second hard neighbor of x in W other than y!
      have hsecond (x y : V) (hxW : x ∈ W) : ∃ u ∈ W, u ≠ y ∧ u ≠ x ∧ ({x, u} : B) ∈ remaining M A := by
        have hpos : 0 < (((HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W).erase {y, x}).card := by
          have := hdeg2 x hxW
          by_cases hmem : ({y, x} : B) ∈ (HardEdges M (remaining M A) 7).filter fun e => x ∈ e ∧ e ⊆ W
          · rw [card_erase_of_mem hmem]; omega
          · rw [erase_eq_of_notMem hmem]; omega
        obtain ⟨e, he⟩ := card_pos.mp hpos
        obtain ⟨heH, hxe, heW⟩ := mem_filter.mp (mem_erase.mp he).2
        obtain ⟨u, hxu, he_eq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp heH).1).1) hxe
        exact ⟨u, heW (by rw [he_eq]; simp), fun h => (mem_erase.mp he).1 (he_eq.trans (by rw [h, pair_comm])), hxu, he_eq ▸ (mem_filter.mp heH).1⟩
      -- Helper: no triangle {v, h, u} in remaining M A with v ∈ W \ high M, h ∈ W ∩ high M, u ∈ W!
      have hno_tri_v (v h u : V) (huv3 : (used c A v).card = 3) (huh : used c A h = univ \ used c A v)
          (huW : u ∈ W) (hrem_vh : ({v, h} : B) ∈ remaining M A)
          (hrem_vu : ({v, u} : B) ∈ remaining M A) (hrem_hu : ({h, u} : B) ∈ remaining M A) : False := by
        have hru : rd M A u = 5 := (mem_filter.mp (hW huW)).2
        have hFu : 3 ≤ ((univ : Finset I) \ used c A u).card := by
          have := load_bound_nine hC h8 hc hA u
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hFv4 : ((univ : Finset I) \ used c A v).card = 4 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, huv3]
        have hFh3 : ((univ : Finset I) \ used c A h).card = 3 := by
          rw [huh, Finset.sdiff_sdiff_eq_self (subset_univ _), huv3]
        have hd (x y : V) (hrem : ({x, y} : B) ∈ remaining M A) :
            Disjoint ((univ : Finset I) \ used c A x) ((univ : Finset I) \ used c A y) := by
          rw [disjoint_left]; intro i h1 h2
          obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
          exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).elim (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).2
        have hge10 : 10 ≤ (((univ : Finset I) \ used c A v) ∪ ((univ : Finset I) \ used c A h) ∪ ((univ : Finset I) \ used c A u)).card := by
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd v u hrem_vu, hd h u hrem_hu⟩),
              card_union_of_disjoint (hd v h hrem_vh), hFv4, hFh3]; omega
        have hle7 := card_le_univ (((univ : Finset I) \ used c A v) ∪ ((univ : Finset I) \ used c A h) ∪ ((univ : Finset I) \ used c A u))
        rw [Fintype.card_fin] at hle7; omega
      obtain ⟨v0, hv0W, hv0_nh⟩ : ∃ v ∈ W, v ∉ high M := by by_contra! hall; exact hWhigh hall
      -- Case A: td M v8 = 0 => |high M| ≤ 2!
      by_cases hv8_0 : td M v8 = 0
      · have hv8_nh : v8 ∉ high M := fun h => by have := (mem_filter.mp h).2; omega
        have hlow_le2 : ((U.erase v8).filter fun u => td M u ≤ 2).card ≤ 2 := by
          have h1 : ((U.erase v8).filter fun u => td M u ≤ 2).card ≤ ∑ u ∈ U.erase v8, (3 - td M u) := by
            calc _ = ∑ _u ∈ (U.erase v8).filter (fun u => td M u ≤ 2), 1 := by simp
              _ ≤ ∑ u ∈ (U.erase v8).filter (fun u => td M u ≤ 2), (3 - td M u) :=
                  sum_le_sum fun u hu => by have := (mem_filter.mp hu).2; omega
              _ ≤ ∑ u ∈ U.erase v8, (3 - td M u) := sum_le_sum_of_subset (filter_subset _ _)
          rw [← add_sum_erase U (fun u => 3 - td M u) hv8U, hv8_0] at hsum_def; omega
        -- Pick v ∈ W \ high M with v ≠ v8 (if v0 = v8, pick h1's second hard neighbor!)
        have hex_v_ne8 : ∃ v ∈ W, v ∉ high M ∧ v ≠ v8 := by
          by_cases hv08 : v0 ≠ v8
          · exact ⟨v0, hv0W, hv0_nh, hv08⟩
          · push Not at hv08; rw [hv08] at hv0W hv0_nh
            obtain ⟨h1, h2, hh12, hh1W, _, hh1h, hh2h, hrem1, _, huv3, hu1, hu2, _, _, _, _, _, _, _⟩ := analyze_v v8 hv0W hv0_nh
            have hhi_eq2 : high M = {h1, h2} := (eq_of_subset_of_card_le
              (by simp [insert_subset_iff, hh1h, hh2h])
              (by
                have hsub : high M ⊆ (U.erase v8).filter fun u => td M u ≤ 2 := fun x hx =>
                  mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hv8_nh (h ▸ hx), hhigh_sub_U hx⟩, hhigh_td_le2 x hx⟩
                rw [card_pair hh12]; exact (card_le_card hsub).trans hlow_le2)).symm
            obtain ⟨u, huW, hu_nv8, hu_nh1, hrem_u⟩ := hsecond h1 v8 hh1W
            have hu_nh2 : u ≠ h2 := fun h => by
              obtain ⟨heP, heN⟩ := mem_sdiff.mp (h ▸ hrem_u)
              have hu := no_add hA hm hcard heP heN
              rw [hu1, hu2, union_self] at hu
              have h4 : (univ \ used c A v8 : Finset I).card = 4 := by
                rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, huv3]
              rw [hu, card_univ, Fintype.card_fin] at h4; omega
            have hu_nh : u ∉ high M := fun h => by rw [hhi_eq2] at h; simp [hu_nh1, hu_nh2] at h
            exact ⟨u, huW, hu_nh, hu_nv8⟩
        obtain ⟨v, hvW, hv_nh, hv_ne8⟩ := hex_v_ne8
        obtain ⟨h1, h2, hh12, _, _, hh1h, hh2h, _, _, _, _, _, Z12, Z34, hZ12c, hZ34c, hZ12p, hZ34p, hZint⟩ := analyze_v v hvW hv_nh
        have hhi_eq2 : high M = {h1, h2} := (eq_of_subset_of_card_le
          (by simp [insert_subset_iff, hh1h, hh2h])
          (by
            have hsub : high M ⊆ (U.erase v8).filter fun u => td M u ≤ 2 := fun x hx =>
              mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hv8_nh (h ▸ hx), hhigh_sub_U hx⟩, hhigh_td_le2 x hx⟩
            rw [card_pair hh12]; exact (card_le_card hsub).trans hlow_le2)).symm
        have htdv3 : td M v = 3 := by
          have := hU_td3 v (hW_sub_U hvW)
          by_contra! hlt3
          have hsub3 : ({v, h1, h2} : B) ⊆ (U.erase v8).filter fun u => td M u ≤ 2 := by
            simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
            exact ⟨⟨mem_erase.mpr ⟨hv_ne8, hW_sub_U hvW⟩, by omega⟩,
                   ⟨mem_erase.mpr ⟨fun h => hv8_nh (h ▸ hh1h), hhigh_sub_U hh1h⟩, hhigh_td_le2 h1 hh1h⟩,
                   ⟨mem_erase.mpr ⟨fun h => hv8_nh (h ▸ hh2h), hhigh_sub_U hh2h⟩, hhigh_td_le2 h2 hh2h⟩⟩
          have hvh1 : v ≠ h1 := fun h => hv_nh (h ▸ hh1h)
          have hvh2 : v ≠ h2 := fun h => hv_nh (h ▸ hh2h)
          have hc' := (card_le_card hsub3).trans hlow_le2
          rw [card_insert_of_notMem (by simp [hvh1, hvh2]), card_pair hh12] at hc'; omega
        have hint0 : (Z12 ∩ Z34).card = 0 := card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun z hz => by
          obtain ⟨hzh, hz1, hz2⟩ := hZint z hz; rw [hhi_eq2] at hzh; simp [hz1, hz2] at hzh
        let YU := nb (remaining M A) v ∩ U
        have hYU5 : 5 ≤ YU.card := by have := hnb_U_ge v (hW_sub_U hvW) (mem_filter.mp (hW hvW)).2; change 2 + td M v ≤ YU.card at this; omega
        have hv_nYU : v ∉ YU := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).1 rfl
        have hdj : Disjoint (insert v YU) (Z12 ∪ Z34) := disjoint_left.mpr fun x h1' h2' => by
          have hxp : x ∉ nb (remaining M A) v ∧ x ≠ v := (mem_union.mp h2').elim
            (fun h => ⟨(hZ12p x h).2.2.2.2.1, (hZ12p x h).2.2.2.2.2.1⟩) (fun h => ⟨(hZ34p x h).2.2.2.2.1, (hZ34p x h).2.2.2.2.2.1⟩)
          rcases mem_insert.mp h1' with rfl | hxYU; exact hxp.2 rfl; exact hxp.1 (mem_inter.mp hxYU).1
        have hsub_U : insert v YU ∪ (Z12 ∪ Z34) ⊆ U := union_subset
          (insert_subset_iff.mpr ⟨hW_sub_U hvW, inter_subset_right⟩)
          (union_subset (fun z hz => (hZ12p z hz).1) (fun z hz => (hZ34p z hz).1))
        have hc_U := card_le_card hsub_U
        rw [card_union_of_disjoint hdj, card_insert_of_notMem hv_nYU, hU9] at hc_U
        have hun := card_union_add_card_inter Z12 Z34
        have := hhigh_td_le2 h1 hh1h; have := hhigh_td_le2 h2 hh2h; omega
      -- Case B: td M v8 = 1 => v8 ∈ high M!
      · have hv8_1 : td M v8 = 1 := by omega
        have hv8_h : v8 ∈ high M := mem_filter.mpr ⟨mem_univ _, by omega⟩
        -- Reusable killer: ANY v ∈ W \ high M with 9 ≤ 1 + |YU| + |Z12 ∪ Z34| yields False!
        have hkill_eq9 : ∀ (v : V) (hvW : v ∈ W) (hv_nh : v ∉ high M)
            (h1 h2 : V) (_hh12 : h1 ≠ h2) (hh1W : h1 ∈ W) (hh2W : h2 ∈ W) (hh1h : h1 ∈ high M) (hh2h : h2 ∈ high M)
            (hrem1 : ({v, h1} : B) ∈ remaining M A) (hrem2 : ({v, h2} : B) ∈ remaining M A)
            (huv3 : (used c A v).card = 3) (hu1 : used c A h1 = univ \ used c A v) (hu2 : used c A h2 = univ \ used c A v)
            (Z12 Z34 : B) (hZ12c : Z12.card = 4 - td M h1) (hZ34c : Z34.card = 4 - td M h2)
            (hZ12p : ∀ z ∈ Z12, z ∈ U ∧ 4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧ 4 ≤ (used c A z).card ∧
              z ∉ nb (remaining M A) v ∧ z ≠ v ∧ ({h1, z} : B) ∉ remaining M A ∧ ∃ i ∈ used c A h1, (({h1, z} : B), i) ∈ A)
            (hZ34p : ∀ z ∈ Z34, z ∈ U ∧ 4 ≤ rd M A z ∧ used c A v ⊆ used c A z ∧ 4 ≤ (used c A z).card ∧
              z ∉ nb (remaining M A) v ∧ z ≠ v ∧ ({h2, z} : B) ∉ remaining M A ∧ ∃ i ∈ used c A h2, (({h2, z} : B), i) ∈ A)
            (hZint : ∀ z ∈ Z12 ∩ Z34, z ∈ high M ∧ z ≠ h1 ∧ z ≠ h2),
            9 ≤ 1 + (nb (remaining M A) v ∩ U).card + (Z12 ∪ Z34).card → False := by
          intro v hvW hv_nh h1 h2 hh12 hh1W hh2W hh1h hh2h hrem1 hrem2 huv3 hu1 hu2 Z12 Z34 hZ12c hZ34c hZ12p hZ34p hZint hge9
          let YU := nb (remaining M A) v ∩ U
          have hv_nYU : v ∉ YU := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).1 rfl
          have hdj : Disjoint (insert v YU) (Z12 ∪ Z34) := disjoint_left.mpr fun x h1' h2' => by
            have hxp : x ∉ nb (remaining M A) v ∧ x ≠ v := (mem_union.mp h2').elim
              (fun h => ⟨(hZ12p x h).2.2.2.2.1, (hZ12p x h).2.2.2.2.2.1⟩) (fun h => ⟨(hZ34p x h).2.2.2.2.1, (hZ34p x h).2.2.2.2.2.1⟩)
            rcases mem_insert.mp h1' with rfl | hxYU; exact hxp.2 rfl; exact hxp.1 (mem_inter.mp hxYU).1
          have hsub_U : insert v YU ∪ (Z12 ∪ Z34) ⊆ U := union_subset
            (insert_subset_iff.mpr ⟨hW_sub_U hvW, inter_subset_right⟩)
            (union_subset (fun z hz => (hZ12p z hz).1) (fun z hz => (hZ34p z hz).1))
          have hU_eq : insert v YU ∪ (Z12 ∪ Z34) = U := eq_of_subset_of_card_le hsub_U (by
            rw [card_union_of_disjoint hdj, card_insert_of_notMem hv_nYU, hU9]; change 9 ≤ 1 + YU.card + (Z12 ∪ Z34).card at hge9; omega)
          -- h1's 2nd hard neighbor v2 ∈ W \ {v} MUST lie in Z34 \ Z12 (so v2 ∈ high M)!
          obtain ⟨v2, hv2W, hv2_nv, hv2_nh1, hrem_v2⟩ := hsecond h1 v hh1W
          have hv2_nYU : v2 ∉ YU := fun h => hno_tri_v v h1 v2 huv3 hu1 hv2W hrem1 (mem_nb.mp (mem_inter.mp h).1) hrem_v2
          have hv2_nZ12 : v2 ∉ Z12 := fun h => (hZ12p v2 h).2.2.2.2.2.2.1 hrem_v2
          have hv2_Z34 : v2 ∈ Z34 := by
            have hm : v2 ∈ insert v YU ∪ (Z12 ∪ Z34) := hU_eq.symm ▸ hW_sub_U hv2W
            rcases mem_union.mp hm with h1' | h2'
            · exact (hv2_nYU ((mem_insert.mp h1').resolve_left hv2_nv)).elim
            · exact (mem_union.mp h2').resolve_left hv2_nZ12
          have hv2_h : v2 ∈ high M := by
            have hrv2 : rd M A v2 = 5 := (mem_filter.mp (hW hv2W)).2
            have huz4 := (hZ34p v2 hv2_Z34).2.2.2.1
            have := used_card hc hA v2; have := rd_add_ac hA v2
            exact mem_filter.mpr ⟨mem_univ _, by omega⟩
          have hv2_nh2 : v2 ≠ h2 := fun h => (hZ34p v2 hv2_Z34).2.2.2.2.1 (h ▸ mem_nb.mpr hrem2)
          -- Symmetrically, h2's 2nd hard neighbor v3 ∈ W \ {v} MUST lie in Z12 \ Z34 (so v3 ∈ high M, v3 ≠ v2)!
          obtain ⟨v3, hv3W, hv3_nv, hv3_nh2, hrem_v3⟩ := hsecond h2 v hh2W
          have hv3_nYU : v3 ∉ YU := fun h => hno_tri_v v h2 v3 huv3 hu2 hv3W hrem2 (mem_nb.mp (mem_inter.mp h).1) hrem_v3
          have hv3_nZ34 : v3 ∉ Z34 := fun h => (hZ34p v3 h).2.2.2.2.2.2.1 hrem_v3
          have hv3_Z12 : v3 ∈ Z12 := by
            have hm : v3 ∈ insert v YU ∪ (Z12 ∪ Z34) := hU_eq.symm ▸ hW_sub_U hv3W
            rcases mem_union.mp hm with h1' | h2'
            · exact (hv3_nYU ((mem_insert.mp h1').resolve_left hv3_nv)).elim
            · exact (mem_union.mp h2').resolve_right hv3_nZ34
          have hv3_h : v3 ∈ high M := by
            have hrv3 : rd M A v3 = 5 := (mem_filter.mp (hW hv3W)).2
            have huz4 := (hZ12p v3 hv3_Z12).2.2.2.1
            have := used_card hc hA v3; have := rd_add_ac hA v3
            exact mem_filter.mpr ⟨mem_univ _, by omega⟩
          have hv3_nh1 : v3 ≠ h1 := fun h => (hZ12p v3 hv3_Z12).2.2.2.2.1 (h ▸ mem_nb.mpr hrem1)
          have hv23 : v2 ≠ v3 := fun h => hv2_nZ12 (h ▸ hv3_Z12)
          -- Now {h1, h2, v2, v3} are 4 distinct vertices of high M => high M = {h1, h2, v2, v3}!
          have hhi_eq4 : high M = {h1, h2, v2, v3} := (eq_of_subset_of_card_le
            (by simp [insert_subset_iff, hh1h, hh2h, hv2_h, hv3_h])
            (by rw [card_insert_of_notMem (by simp [hh12, hv2_nh1.symm, hv3_nh1.symm]),
                    card_insert_of_notMem (by simp [hv2_nh2.symm, hv3_nh2.symm]), card_pair hv23]; exact hhigh_le4)).symm
          have hhi4 : (high M).card = 4 := by
            rw [hhi_eq4, card_insert_of_notMem (by simp [hh12, hv2_nh1.symm, hv3_nh1.symm]),
                card_insert_of_notMem (by simp [hv2_nh2.symm, hv3_nh2.symm]), card_pair hv23]
          -- Therefore Z12 ∩ Z34 = ∅ (any z ∈ Z12 ∩ Z34 is in high M \ {h1, h2} = {v2, v3}, impossible since v2 ∉ Z12 and v3 ∉ Z34)!
          have hint0 : (Z12 ∩ Z34).card = 0 := card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun z hz => by
            obtain ⟨hzh, hz1, hz2⟩ := hZint z hz
            rw [hhi_eq4] at hzh; simp only [mem_insert, mem_singleton] at hzh
            rcases hzh with rfl | rfl | rfl | rfl
            · exact hz1 rfl
            · exact hz2 rfl
            · exact hv2_nZ12 (mem_inter.mp hz).1
            · exact hv3_nZ34 (mem_inter.mp hz).2
          -- And v ∈ U \ high M => td M v = 3 (by hhi4_struct)!
          have htdv3 : td M v = 3 := ((hhi4_struct hhi4).2.2.2 v (mem_sdiff.mpr ⟨hW_sub_U hvW, hv_nh⟩)).1
          have hYU5 : 5 ≤ YU.card := by have := hnb_U_ge v (hW_sub_U hvW) (mem_filter.mp (hW hvW)).2; change 2 + td M v ≤ YU.card at this; omega
          have hun := card_union_add_card_inter Z12 Z34
          have := hhigh_td_le2 h1 hh1h; have := hhigh_td_le2 h2 hh2h
          have hc_U := card_le_card hsub_U
          rw [card_union_of_disjoint hdj, card_insert_of_notMem hv_nYU, hU9] at hc_U; omega
        -- Now analyze v0 ∈ W \ high M!
        obtain ⟨h1, h2, hh12, hh1W, hh2W, hh1h, hh2h, hrem1, hrem2, huv3, hu1, hu2,
          Z12, Z34, hZ12c, hZ34c, hZ12p, hZ34p, hZint⟩ := analyze_v v0 hv0W hv0_nh
        let YU := nb (remaining M A) v0 ∩ U
        by_cases hge9 : 9 ≤ 1 + YU.card + (Z12 ∪ Z34).card
        · exact hkill_eq9 v0 hv0W hv0_nh h1 h2 hh12 hh1W hh2W hh1h hh2h hrem1 hrem2 huv3 hu1 hu2
            Z12 Z34 hZ12c hZ34c hZ12p hZ34p hZint hge9
        · -- 1 + |YU| + |Z12 ∪ Z34| ≤ 8!
          have hYU_ge : 2 + td M v0 ≤ YU.card := hnb_U_ge v0 (hW_sub_U hv0W) (mem_filter.mp (hW hv0W)).2
          have hun := card_union_add_card_inter Z12 Z34
          have htd_h1_le2 := hhigh_td_le2 h1 hh1h; have htd_h2_le2 := hhigh_td_le2 h2 hh2h
          have htd_v0_le3 := hU_td3 v0 (hW_sub_U hv0W)
          -- Sum of (3 - td u) over pairwise disjoint {v0, h1, h2} ∪ (Z12 ∩ Z34) ≤ 5!
          have hdisj_S : Disjoint ({v0, h1, h2} : B) (Z12 ∩ Z34) := disjoint_left.mpr fun z h1' h2' => by
            simp only [mem_insert, mem_singleton] at h1'
            rcases h1' with rfl | rfl | rfl
            · exact hv0_nh (hZint z h2').1
            · exact (hZint z h2').2.1 rfl
            · exact (hZint z h2').2.2 rfl
          have hS_sub : ({v0, h1, h2} : B) ∪ (Z12 ∩ Z34) ⊆ U := union_subset
            (by simp [insert_subset_iff, hW_sub_U hv0W, hhigh_sub_U hh1h, hhigh_sub_U hh2h])
            (fun z hz => (hZ12p z (mem_inter.mp hz).1).1)
          have hv0h1 : v0 ≠ h1 := fun h => hv0_nh (h ▸ hh1h)
          have hv0h2 : v0 ≠ h2 := fun h => hv0_nh (h ▸ hh2h)
          have hsum_S_le5 : (3 - td M v0) + (3 - td M h1) + (3 - td M h2) + ∑ z ∈ Z12 ∩ Z34, (3 - td M z) ≤ 5 := by
            have hle := (sum_le_sum_of_subset (f := fun u => 3 - td M u) hS_sub).trans (le_of_eq hsum_def)
            rw [sum_union hdisj_S, sum_insert (by simp [hv0h1, hv0h2]), sum_pair hh12] at hle; omega
          have hint_def_ge : (Z12 ∩ Z34).card ≤ ∑ z ∈ Z12 ∩ Z34, (3 - td M z) := by
            calc _ = ∑ _z ∈ Z12 ∩ Z34, 1 := by simp
              _ ≤ _ := sum_le_sum fun z hz => by have := hhigh_td_le2 z (hZint z hz).1; omega
          -- Prove v8 ∈ Z12 ∩ Z34 (else either v8 ∈ {h1, h2} or v8 ∉ S, both contradicting hsum_S_le5 and ¬hge9)!
          have hv8_int : v8 ∈ Z12 ∩ Z34 := by
            by_contra hnot
            by_cases hv8_12 : v8 = h1 ∨ v8 = h2
            · rcases hv8_12 with rfl | rfl <;> omega
            · push Not at hv8_12
              have hv8_nS : v8 ∉ ({v0, h1, h2} : B) ∪ (Z12 ∩ Z34) := fun h =>
                (mem_union.mp h).elim (fun h1' => by
                  simp only [mem_insert, mem_singleton] at h1'
                  rcases h1' with rfl | rfl | rfl; exact hv0_nh hv8_h; exact hv8_12.1 rfl; exact hv8_12.2 rfl) hnot
              have hle := (sum_le_sum_of_subset (f := fun u => 3 - td M u) (insert_subset_iff.mpr ⟨hv8U, hS_sub⟩)).trans (le_of_eq hsum_def)
              rw [sum_insert hv8_nS, hv8_1, sum_union hdisj_S, sum_insert (by simp [hv0h1, hv0h2]), sum_pair hh12] at hle; omega
          have hpos_int : 1 ≤ (Z12 ∩ Z34).card := card_pos.mpr ⟨v8, hv8_int⟩
          have hint_def_ge1 : (Z12 ∩ Z34).card + 1 ≤ ∑ z ∈ Z12 ∩ Z34, (3 - td M z) := by
            rw [← add_sum_erase _ _ hv8_int, hv8_1]
            have h2 : (Z12 ∩ Z34).card - 1 ≤ ∑ z ∈ (Z12 ∩ Z34).erase v8, (3 - td M z) := by
              rw [← card_erase_of_mem hv8_int]
              calc _ = ∑ _z ∈ (Z12 ∩ Z34).erase v8, 1 := by simp
                _ ≤ _ := sum_le_sum fun z hz => by have := hhigh_td_le2 z (hZint z (mem_erase.mp hz).2).1; omega
            have h3 : (Z12 ∩ Z34).card + 1 ≤ (3 - 1) + ((Z12 ∩ Z34).card - 1) := by omega
            exact h3.trans (Nat.add_le_add_left h2 (3 - 1))
          -- Forces td h1 = 2, td h2 = 2, (3 - td v0) + |Z12 ∩ Z34| = 2, and 1 + |YU| + |Z12 ∪ Z34| = 8!
          have htd_h1 : td M h1 = 2 := by omega
          have htd_h2 : td M h2 = 2 := by omega
          have heq8 : 1 + YU.card + (Z12 ∪ Z34).card = 8 := by omega
          have hv0_nYU : v0 ∉ YU := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).1 rfl
          have hdj : Disjoint (insert v0 YU) (Z12 ∪ Z34) := disjoint_left.mpr fun x h1' h2' => by
            have hxp : x ∉ nb (remaining M A) v0 ∧ x ≠ v0 := (mem_union.mp h2').elim
              (fun h => ⟨(hZ12p x h).2.2.2.2.1, (hZ12p x h).2.2.2.2.2.1⟩) (fun h => ⟨(hZ34p x h).2.2.2.2.1, (hZ34p x h).2.2.2.2.2.1⟩)
            rcases mem_insert.mp h1' with rfl | hxYU; exact hxp.2 rfl; exact hxp.1 (mem_inter.mp hxYU).1
          have hsub_U : insert v0 YU ∪ (Z12 ∪ Z34) ⊆ U := union_subset
            (insert_subset_iff.mpr ⟨hW_sub_U hv0W, inter_subset_right⟩)
            (union_subset (fun z hz => (hZ12p z hz).1) (fun z hz => (hZ34p z hz).1))
          have hmiss1 : (U \ (insert v0 YU ∪ (Z12 ∪ Z34))).card = 1 := by
            rw [card_sdiff_of_subset hsub_U, card_union_of_disjoint hdj, card_insert_of_notMem hv0_nYU, hU9]; omega
          obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp hmiss1
          have hu0_m : u0 ∈ U \ (insert v0 YU ∪ (Z12 ∪ Z34)) := hu0_eq.symm ▸ mem_singleton_self u0
          have hu0U : u0 ∈ U := (mem_sdiff.mp hu0_m).1
          have hu0_nS : u0 ∉ ({v0, h1, h2} : B) ∪ (Z12 ∩ Z34) := fun h => (mem_sdiff.mp hu0_m).2 <|
            (mem_union.mp h).elim (fun h1' => by
              simp only [mem_insert, mem_singleton] at h1'
              rcases h1' with rfl | rfl | rfl
              · exact mem_union_left _ (mem_insert_self _ _)
              · exact mem_union_left _ (mem_insert_of_mem (mem_inter.mpr ⟨mem_nb.mpr hrem1, hhigh_sub_U hh1h⟩))
              · exact mem_union_left _ (mem_insert_of_mem (mem_inter.mpr ⟨mem_nb.mpr hrem2, hhigh_sub_U hh2h⟩)))
            (fun h2' => mem_union_right _ (mem_union_left _ (mem_inter.mp h2').1))
          -- Notice ∑_{S} (3 - td) = 5, so EVERY u ∈ U \ S (including u0!) has td M u = 3 and u ∉ high M!
          have hsum_S_eq5 : ∑ u ∈ ({v0, h1, h2} : B) ∪ (Z12 ∩ Z34), (3 - td M u) = 5 := by
            rw [sum_union hdisj_S, sum_insert (by simp [hv0h1, hv0h2]), sum_pair hh12]; omega
          have hrest_td3 (u : V) (huU : u ∈ U) (hu_nS : u ∉ ({v0, h1, h2} : B) ∪ (Z12 ∩ Z34)) :
              td M u = 3 ∧ u ∉ high M := by
            have h0 : ∑ w ∈ U \ (({v0, h1, h2} : B) ∪ (Z12 ∩ Z34)), (3 - td M w) = 0 := by
              have := sum_sdiff hS_sub (f := fun w => 3 - td M w); omega
            have hle := (single_le_sum (f := fun w => 3 - td M w) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨huU, hu_nS⟩)).trans (le_of_eq h0)
            have := hU_td3 u huU
            exact ⟨by omega, fun h => by have := hhigh_td_le2 u h; omega⟩
          have hu0_td3_nh := hrest_td3 u0 hu0U hu0_nS
          -- Now pick h1's 2nd hard neighbor v2 ∈ W \ {v0}: MUST equal u0!
          obtain ⟨v2, hv2W, hv2_nv0, hv2_nh1, hrem_v2⟩ := hsecond h1 v0 hh1W
          have hv2_eq_u0 : v2 = u0 := by
            have hv2_nYU : v2 ∉ YU := fun h => hno_tri_v v0 h1 v2 huv3 hu1 hv2W hrem1 (mem_nb.mp (mem_inter.mp h).1) hrem_v2
            have hv2_nZ12 : v2 ∉ Z12 := fun h => (hZ12p v2 h).2.2.2.2.2.2.1 hrem_v2
            have hv2_nZ34 : v2 ∉ Z34 := fun h => by
              have hv2_h : v2 ∈ high M := by
                have hrv2 : rd M A v2 = 5 := (mem_filter.mp (hW hv2W)).2
                have huz4 := (hZ34p v2 h).2.2.2.1
                have := used_card hc hA v2; have := rd_add_ac hA v2
                exact mem_filter.mpr ⟨mem_univ _, by omega⟩
              have hv2_nh2 : v2 ≠ h2 := fun h' => (hZ34p v2 h).2.2.2.2.1 (h' ▸ mem_nb.mpr hrem2)
              have hv2_nS : v2 ∉ ({v0, h1, h2} : B) ∪ (Z12 ∩ Z34) := fun hm =>
                (mem_union.mp hm).elim (fun h1' => by simp [hv2_nv0, hv2_nh1, hv2_nh2] at h1') (fun h2' => hv2_nZ12 (mem_inter.mp h2').1)
              exact (hrest_td3 v2 (hW_sub_U hv2W) hv2_nS).2 hv2_h
            have hm : v2 ∈ U \ (insert v0 YU ∪ (Z12 ∪ Z34)) := mem_sdiff.mpr ⟨hW_sub_U hv2W, fun hu =>
              (mem_union.mp hu).elim (fun h1' => hv2_nYU ((mem_insert.mp h1').resolve_left hv2_nv0))
                (fun h2' => (mem_union.mp h2').elim hv2_nZ12 hv2_nZ34)⟩
            rw [hu0_eq] at hm; exact mem_singleton.mp hm
          rw [hv2_eq_u0] at hv2W hv2_nv0 hv2_nh1 hrem_v2
          -- Split on |Z12 ∩ Z34| ∈ {1, 2}!
          by_cases hint1 : (Z12 ∩ Z34).card = 1
          · -- |Z12 ∩ Z34| = 1 => high M = {h1, h2, v8}, AND u0 ∈ W \ high M has td M u0 = 3!
            -- Apply analyze_v to u0: since |high M| = 3, |Z12(u0) ∩ Z34(u0)| ≤ 1 and td M u0 = 3 => 1 + |YU(u0)| + |Z12 ∪ Z34| ≥ 9!
            have hhi_le3 : (high M).card ≤ 3 := by
              have hsub : high M ⊆ {h1, h2, v8} := fun z hz => by
                by_contra hnot
                have hz_nS : z ∉ ({v0, h1, h2} : B) ∪ (Z12 ∩ Z34) := fun hm => (mem_union.mp hm).elim
                  (fun h1' => by simp only [mem_insert, mem_singleton] at h1'; rcases h1' with rfl | rfl | rfl; exact hv0_nh hz; exact hnot (by simp); exact hnot (by simp))
                  (fun h2' => by
                    have heq : Z12 ∩ Z34 = {v8} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv8_int) (by rw [card_singleton, hint1])).symm
                    rw [heq] at h2'; exact hnot (by simp [mem_singleton.mp h2']))
                exact (hrest_td3 z (hhigh_sub_U hz) hz_nS).2 hz
              exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (Nat.add_le_add_right (card_insert_le _ _ |>.trans (by simp)) 1))
            obtain ⟨h1', h2', hh12', hh1'W, hh2'W, hh1'h, hh2'h, hrem1', hrem2', huv3', hu1', hu2',
              Z12', Z34', hZ12'c, hZ34'c, hZ12'p, hZ34'p, hZint'⟩ := analyze_v u0 hv2W hu0_td3_nh.2
            have hYU'_ge5 : 5 ≤ (nb (remaining M A) u0 ∩ U).card := by
              have := hnb_U_ge u0 hu0U (mem_filter.mp (hW hv2W)).2; omega
            have hint'_le1 : (Z12' ∩ Z34').card ≤ 1 := by
              have hsub : Z12' ∩ Z34' ⊆ ((high M).erase h1').erase h2' := fun z hz =>
                mem_erase.mpr ⟨(hZint' z hz).2.2, mem_erase.mpr ⟨(hZint' z hz).2.1, (hZint' z hz).1⟩⟩
              have h := card_le_card hsub
              rw [card_erase_of_mem (mem_erase.mpr ⟨hh12'.symm, hh2'h⟩), card_erase_of_mem hh1'h] at h; omega
            have hun' := card_union_add_card_inter Z12' Z34'
            have := hhigh_td_le2 h1' hh1'h; have := hhigh_td_le2 h2' hh2'h
            exact hkill_eq9 u0 hv2W hu0_td3_nh.2 h1' h2' hh12' hh1'W hh2'W hh1'h hh2'h hrem1' hrem2' huv3' hu1' hu2'
              Z12' Z34' hZ12'c hZ34'c hZ12'p hZ34'p hZint' (by omega)
          · -- |Z12 ∩ Z34| = 2, td M v0 = 3!
            have hint2 : (Z12 ∩ Z34).card = 2 := by omega
            have htdv0_3 : td M v0 = 3 := by omega
            -- Symmetrically h2's 2nd hard neighbor v3 ∈ W \ {v0} ALSO equals u0!
            obtain ⟨v3, hv3W, hv3_nv0, hv3_nh2, hrem_v3⟩ := hsecond h2 v0 hh2W
            have hv3_eq_u0 : v3 = u0 := by
              have hv3_nYU : v3 ∉ YU := fun h => hno_tri_v v0 h2 v3 huv3 hu2 hv3W hrem2 (mem_nb.mp (mem_inter.mp h).1) hrem_v3
              have hv3_nZ34 : v3 ∉ Z34 := fun h => (hZ34p v3 h).2.2.2.2.2.2.1 hrem_v3
              have hv3_nZ12 : v3 ∉ Z12 := fun h => by
                have hZ12_eq : Z12 = Z12 ∩ Z34 := (eq_of_subset_of_card_le inter_subset_left (by omega)).symm
                exact hv3_nZ34 (mem_inter.mp (hZ12_eq ▸ h)).2
              have hm : v3 ∈ U \ (insert v0 YU ∪ (Z12 ∪ Z34)) := mem_sdiff.mpr ⟨hW_sub_U hv3W, fun hu =>
                (mem_union.mp hu).elim (fun h1' => hv3_nYU ((mem_insert.mp h1').resolve_left hv3_nv0))
                  (fun h2' => (mem_union.mp h2').elim hv3_nZ12 hv3_nZ34)⟩
              rw [hu0_eq] at hm; exact mem_singleton.mp hm
            rw [hv3_eq_u0] at hrem_v3
            -- Both v0 and u0 have td = 3, rd = 5, ac = 0, pd = 5, 2*td + pd = 11, AND used u0 = used v0!
            have hrv0_5 : rd M A v0 = 5 := (mem_filter.mp (hW hv0W)).2
            have hru0_5 : rd M A u0 = 5 := (mem_filter.mp (hW hv2W)).2
            have hacv0_0 : ac A v0 = 0 := by have := used_card hc hA v0; omega
            have hpdv0_5 : pd M v0 = 5 := by have := rd_add_ac hA v0; omega
            have huu0_le3 : (used c A u0).card ≤ 3 := by
              have hl_ne4 : td M u0 + (pd M u0 - 5) ≠ 4 := by
                have h := (hload_eq4 u0 hv2W).not.mpr hu0_td3_nh.2; change td M u0 + (pd M u0 - 5) ≠ 4 at h; exact h
              have hl_le := hload_le4 u0 hv2W; change td M u0 + (pd M u0 - 5) ≤ 4 at hl_le
              have htd3 := hu0_td3_nh.1
              have := rd_add_ac hA u0; have := used_card hc hA u0; omega
            have hacu0_0 : ac A u0 = 0 := by have := used_card hc hA u0; omega
            have hpdu0_5 : pd M u0 = 5 := by have := rd_add_ac hA u0; omega
            have huu0_eq : used c A u0 = used c A v0 := by
              have hsub : used c A v0 ⊆ used c A u0 := fun i hi => by
                obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem_v2
                have hnh1 : i ∉ used c A h1 := by rw [hu1]; simp [hi]
                exact (mem_union.mp ((no_add hA hm hcard heP heN).symm ▸ mem_univ i)).resolve_left hnh1
              exact (eq_of_subset_of_card_le hsub (by omega)).symm
            -- Neither {v0, v8} nor {u0, v8} is in Pairs M (not in A since ac = 0, not in rem since used v0 = used u0 ⊆ used v8 and |used v8| ≤ 5)!
            have huv8_sub : used c A v0 ⊆ used c A v8 := (hZ12p v8 (mem_inter.mp hv8_int).1).2.2.1
            have huv8_le5 : (used c A v8).card ≤ 5 := by
              have := (hZ12p v8 (mem_inter.mp hv8_int).1).2.1; have := load_bound_nine hC h8 hc hA v8; omega
            have hnot_P_v8 (w : V) (hac0 : ac A w = 0) (hu_eq : used c A w = used c A v0) : ({w, v8} : B) ∉ Pairs M := fun hP => by
              have hrem : ({w, v8} : B) ∈ remaining M A := mem_sdiff.mpr ⟨hP, fun himg => by
                obtain ⟨q, hqA, hqf⟩ := mem_image.mp himg
                exact notMem_empty q (card_eq_zero.mp hac0 ▸ mem_filter.mpr ⟨hqA, by rw [hqf]; simp⟩)⟩
              obtain ⟨heP, heN⟩ := mem_sdiff.mp hrem
              have hu := no_add hA hm hcard heP heN
              rw [hu_eq, union_eq_right.mpr huv8_sub] at hu
              have h7' : (used c A v8).card = 7 := by rw [hu, card_univ, Fintype.card_fin]
              omega
            have hv0_nv8 : v0 ≠ v8 := fun h => hv0_nh (h ▸ hv8_h)
            have hu0_nv8 : u0 ≠ v8 := fun h => hu0_td3_nh.2 (h ▸ hv8_h)
            obtain ⟨tv1, htv1T, hv0tv1, hv8tv1⟩ := one_eleven_exact_cover hC (by omega : 2 * td M v0 + pd M v0 = 11) hv0_nv8.symm (hnot_P_v8 v0 hacv0_0 rfl)
            obtain ⟨tv2, htv2T, hu0tv2, hv8tv2⟩ := one_eleven_exact_cover hC (by omega : 2 * td M u0 + pd M u0 = 11) hu0_nv8.symm (hnot_P_v8 u0 hacu0_0 huu0_eq)
            -- Since td M v8 = 1, tv1 = tv2, so {v8, v0, u0} ⊆ tv1 ∩ U, contradicting |(tv1 ∩ U)| = 2!
            have htv_eq : tv1 = tv2 := card_le_one.mp (le_of_eq hv8_1) tv1 (mem_filter.mpr ⟨htv1T, hv8tv1⟩) tv2 (mem_filter.mpr ⟨htv2T, hv8tv2⟩)
            rw [← htv_eq] at hu0tv2
            have hne_ts : tv1 ≠ tstar := fun h => (mem_sdiff.mp hv8U).2 (h ▸ hv8tv1)
            have hsub3 : ({v8, v0, u0} : B) ⊆ tv1 ∩ U := by
              simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
              exact ⟨⟨hv8tv1, hv8U⟩, ⟨hv0tv1, hW_sub_U hv0W⟩, ⟨hu0tv2, hu0U⟩⟩
            have hge1 : 1 ≤ (tv1 ∩ tstar).card := card_pos.mpr (by rw [inter_comm]; exact hmeet_all tv1 (mem_erase.mpr ⟨hne_ts, htv1T⟩))
            have hle1 : (tv1 ∩ tstar).card ≤ 1 := hlin_triples hC tv1 htv1T tstar htstar hne_ts
            have hsp := card_sdiff_add_card_inter tv1 tstar
            have heq_u : tv1 \ tstar = tv1 ∩ U := by ext w; simp [U]
            rw [heq_u, h3_triples hC tv1 htv1T] at hsp
            have hc' := card_le_card hsub3
            rw [card_insert_of_notMem (by simp [hv0_nv8.symm, hu0_nv8.symm]), card_pair hv2_nv0.symm] at hc'; omega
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

end E19SevenPairedAbsorption

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 :=
  E19SevenPairedAbsorption.one_eleven_solution
