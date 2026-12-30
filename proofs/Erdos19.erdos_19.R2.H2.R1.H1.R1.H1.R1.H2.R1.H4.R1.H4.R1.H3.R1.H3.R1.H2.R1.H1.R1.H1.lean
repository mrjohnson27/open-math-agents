import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-! Standalone proof of H3.R1.H2.R1.H1.R1.H1 (paired 7-coloring for 13 or 14 triples). -/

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

namespace E19H3T1314ColorWrap

open Finset
open scoped Classical

open private Core Core.size Core.linear Core.cover Core.maxSize Core.triples Core.degreeNine Core.noFive Core.subset
  PairDegree Pairs Triples Paint Proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

theorem solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro L M hC _ _ _ _ h14
  obtain ⟨v9, hv9⟩ := Core.degreeNine hC
  have htd1 : ((Triples M).filter (v9 ∈ ·)).card = 1 := by
    let inc := L.filter (v9 ∈ ·)
    let inc2 := inc.filter fun e => e.card = 2
    let inc3 := inc.filter fun e => 3 ≤ e.card
    have hinc2_eq : inc2 = L.filter fun e => e.card = 2 ∧ v9 ∈ e := by
      ext e; simp only [inc2, inc, mem_filter]; tauto
    have hinc3_eq : inc3 = (Triples L).filter (v9 ∈ ·) := by
      ext e; simp only [inc3, inc, Triples, mem_filter]; tauto
    have hdisj_er : (inc : Set (Finset (Fin 12))).PairwiseDisjoint (·.erase v9) := by
      intro a ha b hb hab
      rw [Function.onFun, disjoint_left]; intro w hwa hwb
      have hs : ({v9, w} : Finset (Fin 12)) ⊆ a ∩ b := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩
      have hc := (card_le_card hs).trans (Core.linear hC a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
      rw [card_pair (mem_erase.mp hwa).1.symm] at hc; omega
    have hbi_eq : inc.biUnion (·.erase v9) = (univ : Finset (Fin 12)).erase v9 := by
      ext w; simp only [mem_biUnion, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨_, _, hne, _⟩; exact hne
      · intro hne
        obtain ⟨e, heL, hv9e, hwe⟩ := Core.cover hC v9 w hne.symm
        exact ⟨e, mem_filter.mpr ⟨heL, hv9e⟩, hne, hwe⟩
    have hpart : inc = inc2 ∪ inc3 := by
      ext e; simp only [inc2, inc3, mem_union, mem_filter]
      constructor
      · intro he
        have h2s := Core.size hC e (mem_filter.mp he).1
        by_cases hc2 : e.card = 2
        · exact Or.inl ⟨he, hc2⟩
        · exact Or.inr ⟨he, by omega⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hdj23 : Disjoint inc2 inc3 := disjoint_left.mpr fun e ha hb => by
      have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
    have hsum : (inc.biUnion (·.erase v9)).card = inc2.card + 2 * inc3.card := by
      rw [card_biUnion hdisj_er, hpart, sum_union hdj23]
      have s2 : ∑ e ∈ inc2, (e.erase v9).card = inc2.card := by
        calc _ = ∑ _e ∈ inc2, 1 := sum_congr rfl fun e he => by
                  rw [card_erase_of_mem (mem_filter.mp (mem_filter.mp he).1).2, (mem_filter.mp he).2]
          _ = inc2.card := by simp
      have s3 : ∑ e ∈ inc3, (e.erase v9).card = 2 * inc3.card := by
        calc _ = ∑ _e ∈ inc3, 2 := sum_congr rfl fun e he => by
                  have h3 : e.card = 3 := by
                    have := (mem_filter.mp he).2; have := Core.maxSize hC e (mem_filter.mp (mem_filter.mp he).1).1; omega
                  rw [card_erase_of_mem (mem_filter.mp (mem_filter.mp he).1).2, h3]
          _ = 2 * inc3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [s2, s3]
    rw [hbi_eq, card_erase_of_mem (mem_univ v9), card_univ, Fintype.card_fin, hinc2_eq, hv9, hinc3_eq] at hsum
    rw [Core.triples hC]; omega
  have h3t : ∀ a ∈ Triples M, a.card = 3 := fun a ha => by
    have hge := (mem_filter.mp ha).2
    have hle := Core.maxSize hC a (Core.subset hC (mem_filter.mp ha).1)
    omega
  have hlin : ∀ a ∈ Triples M, ∀ b ∈ Triples M, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    Core.linear hC a (Core.subset hC (mem_filter.mp ha).1) b (Core.subset hC (mem_filter.mp hb).1)
  exact E19SevenPalette14.seven_coloring_14 (Triples M) h14 h3t hlin ⟨v9, htd1⟩ (Core.noFive hC)

end E19H3T1314ColorWrap

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 :=
  E19H3T1314ColorWrap.solution
