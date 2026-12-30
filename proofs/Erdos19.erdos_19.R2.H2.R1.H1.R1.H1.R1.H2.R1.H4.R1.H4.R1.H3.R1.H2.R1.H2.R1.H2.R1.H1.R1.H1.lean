import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! Standalone proof of H2.R1.H2.R1.H2.R1.H1.R1.H1 (|T_out| >= 8 at |Triples M| = 15). -/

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

end E19SevenPalette14


/- Close H2.R1.H2.R1.H2.R1.H1.R1.H1: when |T_out| ≥ 8, disjGraph K14 has a perfect matching
and by pigeonhole some matched pair lies in T_out, giving a (3, 2^6) 7-coloring with v9 in color 0. -/

namespace E19T15ColorGe8

open Finset
open scoped Classical

open private Core Core.linear Core.maxSize Core.triples PairDegree Triples Paint Proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1


private abbrev V := Fin 12
private abbrev Block := Finset V
private abbrev Space := Finset Block
private abbrev Linear (K : Space) := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1

private lemma deg_on_sub {H : Space} {U : Block} (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hsub : ∀ a ∈ H, a ⊆ U) {v : V} (hv : v ∈ U) :
    2 * (H.filter (v ∈ ·)).card + 1 ≤ U.card := by
  let st := H.filter (v ∈ ·)
  have hdisj : (st : Set Block).PairwiseDisjoint (·.erase v) := fun a ha b hb hab => by
    rw [Function.onFun, disjoint_left]; intro w hwa hwb
    have hs : ({v, w} : Block) ⊆ a ∩ b := by
      intro q hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩
    have hc := (card_le_card hs).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
    rw [card_pair (mem_erase.mp hwa).1.symm] at hc; omega
  have hbi_sub : st.biUnion (·.erase v) ⊆ U.erase v :=
    biUnion_subset.mpr fun a ha => erase_subset_erase v (hsub a (mem_filter.mp ha).1)
  have hbi_c : (st.biUnion (·.erase v)).card = 2 * st.card := by
    rw [card_biUnion hdisj]
    calc _ = ∑ _a ∈ st, 2 := sum_congr rfl fun a ha => by
              rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
      _ = 2 * st.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hc := card_le_card hbi_sub
  rw [hbi_c, card_erase_of_mem hv] at hc
  have hpos : 1 ≤ U.card := card_pos.mpr ⟨v, hv⟩
  change 2 * st.card + 1 ≤ U.card; omega

private lemma deg_le_5 {H : Space} (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H) (v : V) :
    (H.filter (v ∈ ·)).card ≤ 5 := by
  have := deg_on_sub h3 hlin (fun _ _ => subset_univ _) (mem_univ v)
  rw [card_univ, Fintype.card_fin] at this; omega

/-- Every triple hitting two disjoint sets of sizes ≤ r and ≤ s has card ≤ r * s by linearity. -/
private lemma krs_card_le {Q : Space} (hlin : Linear Q) {A B : Block} (hdj : Disjoint A B)
    (hhit : ∀ t ∈ Q, (t ∩ A).Nonempty ∧ (t ∩ B).Nonempty) :
    Q.card ≤ A.card * B.card := by
  let f : Block → V × V := fun t =>
    if h : t ∈ Q then ((hhit t h).1.choose, (hhit t h).2.choose) else (0, 0)
  have hmaps : Q.image f ⊆ A ×ˢ B := fun p hp => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    simp only [f, dif_pos ht, mem_product]
    exact ⟨(mem_inter.mp (hhit t ht).1.choose_spec).2, (mem_inter.mp (hhit t ht).2.choose_spec).2⟩
  have hinj : Set.InjOn f (Q : Set Block) := fun t1 ht1 t2 ht2 heq => by
    by_contra hne
    dsimp only [f] at heq; rw [dif_pos (mem_coe.mp ht1), dif_pos (mem_coe.mp ht2), Prod.mk.injEq] at heq
    set x := (hhit t1 ht1).1.choose
    set y := (hhit t1 ht1).2.choose
    have hx1 : x ∈ t1 ∩ A := (hhit t1 ht1).1.choose_spec
    have hy1 : y ∈ t1 ∩ B := (hhit t1 ht1).2.choose_spec
    have hx2 : x ∈ t2 ∩ A := heq.1 ▸ (hhit t2 ht2).1.choose_spec
    have hy2 : y ∈ t2 ∩ B := heq.2 ▸ (hhit t2 ht2).2.choose_spec
    have hxy : x ≠ y := fun h => disjoint_left.mp hdj (mem_inter.mp hx1).2 (h ▸ (mem_inter.mp hy1).2)
    have hs : ({x, y} : Block) ⊆ t1 ∩ t2 := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_inter.mp hx1).1, (mem_inter.mp hx2).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hy1).1, (mem_inter.mp hy2).1⟩
    have hc := (card_le_card hs).trans (hlin t1 ht1 t2 ht2 hne)
    rw [card_pair hxy] at hc; omega
  have h := card_le_card hmaps
  rwa [card_image_of_injOn hinj, card_product] at h

/-- Any 14-triple linear packing on 11 vertices (avoiding v9) has a connected disjointness graph. -/
private lemma connected_of_card14_on11 {K : Space} {v9 : V}
    (hK14 : K.card = 14) (h3 : ∀ a ∈ K, a.card = 3) (hlin : Linear K)
    (hv9 : ∀ a ∈ K, v9 ∉ a) :
    Fintype.card (E19SevenPalette.disjGraph K).ConnectedComponent = 1 := by
  let G := E19SevenPalette.disjGraph K
  let Comp := G.ConnectedComponent
  obtain ⟨t_any, ht_any⟩ := card_pos.mp (by omega : 0 < K.card)
  have hpos : 0 < Fintype.card Comp := Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk ⟨t_any, ht_any⟩⟩
  by_contra hne1
  have hge2 : 2 ≤ Fintype.card Comp := by change Fintype.card Comp ≠ 1 at hne1; omega
  let cFin (C : Comp) : Space := (univ.filter fun x : ↑K => G.connectedComponentMk x = C).image Subtype.val
  have hcFin_sub (C : Comp) : cFin C ⊆ K := fun a ha => by obtain ⟨x, _, rfl⟩ := mem_image.mp ha; exact x.2
  have hcFin_ne (C : Comp) : (cFin C).Nonempty := by
    obtain ⟨x, hx⟩ := C.nonempty_supp
    exact ⟨x.1, mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩⟩
  let C0 : Comp := G.connectedComponentMk ⟨t_any, ht_any⟩
  have hC0_ne : (cFin C0).Nonempty := hcFin_ne C0
  have hrest_ne : (K \ cFin C0).Nonempty := by
    obtain ⟨C1, hC1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_univ C0), card_univ]; omega :
      0 < ((univ : Finset Comp).erase C0).card)
    obtain ⟨x, hx⟩ := C1.nonempty_supp
    refine ⟨x.1, mem_sdiff.mpr ⟨x.2, fun h0 => ?_⟩⟩
    obtain ⟨y, hy, hyx⟩ := mem_image.mp h0
    exact (mem_erase.mp hC1).1 ((mem_filter.mp hy).2.symm.trans ((Subtype.ext hyx : y = x) ▸ hx)).symm
  have hmeet_0 (u : Block) (hu : u ∈ K \ cFin C0) (t : Block) (ht : t ∈ cFin C0) : (u ∩ t).Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    by_contra hne
    have hdj : Disjoint u x.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
    have hneq : (⟨u, (mem_sdiff.mp hu).1⟩ : ↑K) ≠ x := fun h =>
      (mem_sdiff.mp hu).2 (mem_image.mpr ⟨x, hx, congrArg Subtype.val h.symm⟩)
    have hCeq : G.connectedComponentMk ⟨u, (mem_sdiff.mp hu).1⟩ = C0 :=
      (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
        (⟨hneq, hdj⟩ : G.Adj ⟨u, (mem_sdiff.mp hu).1⟩ x))).trans (mem_filter.mp hx).2
    exact (mem_sdiff.mp hu).2 (mem_image.mpr ⟨⟨u, (mem_sdiff.mp hu).1⟩, mem_filter.mpr ⟨mem_univ _, hCeq⟩, rfl⟩)
  -- Symmetrize into (C, D) with D ∪ C = K, Disjoint C D, 1 ≤ D.card ≤ C.card, every c ∈ C meets every d ∈ D!
  have hkill (C D : Space) (hCK : C ⊆ K) (hDK : D ⊆ K) (hdjCD : Disjoint C D)
      (hsum14 : C.card + D.card = 14) (hD_pos : 1 ≤ D.card) (hD_le_C : D.card ≤ C.card)
      (hmeet : ∀ c ∈ C, ∀ d ∈ D, (c ∩ d).Nonempty) : False := by
    -- Case 1: D.card = 1 -> unique u ∈ D meets all 13 of C, contradicting ∑_{w ∈ u} (td K w - 1) ≤ 12!
    by_cases hD1 : D.card = 1
    · obtain ⟨u, hu_eq⟩ := card_eq_one.mp hD1
      have huD : u ∈ D := hu_eq.symm ▸ mem_singleton_self u
      have huK : u ∈ K := hDK huD
      have hsub : C ⊆ u.biUnion fun w => (K.filter (w ∈ ·)).erase u := fun c hc => by
        obtain ⟨w, hw⟩ := hmeet c hc u huD
        have hne : c ≠ u := fun h => disjoint_left.mp hdjCD hc (h ▸ huD)
        exact mem_biUnion.mpr ⟨w, (mem_inter.mp hw).2, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hCK hc, (mem_inter.mp hw).1⟩⟩⟩
      have hle12 : C.card ≤ 12 := by
        calc C.card ≤ (u.biUnion fun w => (K.filter (w ∈ ·)).erase u).card := card_le_card hsub
          _ ≤ ∑ w ∈ u, ((K.filter (w ∈ ·)).erase u).card := card_biUnion_le
          _ ≤ ∑ _w ∈ u, 4 := sum_le_sum fun w hw => by
                rw [card_erase_of_mem (mem_filter.mpr ⟨huK, hw⟩)]; have := deg_le_5 h3 hlin w; omega
          _ = 12 := by rw [sum_const, smul_eq_mul, h3 u huK]
      omega
    -- Case 2: D.card ≥ 2! Split on whether D has two intersecting triples!
    · by_cases hint : ∃ d1 ∈ D, ∃ d2 ∈ D, d1 ≠ d2 ∧ (d1 ∩ d2).Nonempty
      · obtain ⟨d1, hd1, d2, hd2, h12, z, hz⟩ := hint
        have hzd1 := (mem_inter.mp hz).1; have hzd2 := (mem_inter.mp hz).2
        let A1 := d1.erase z; let A2 := d2.erase z
        have hA1_2 : A1.card = 2 := by rw [card_erase_of_mem hzd1, h3 d1 (hDK hd1)]
        have hA2_2 : A2.card = 2 := by rw [card_erase_of_mem hzd2, h3 d2 (hDK hd2)]
        have hdjA : Disjoint A1 A2 := disjoint_left.mpr fun w h1 h2 => by
          have hs : ({z, w} : Block) ⊆ d1 ∩ d2 := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact mem_inter.mpr ⟨hzd1, hzd2⟩
            · exact mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
          have hc := (card_le_card hs).trans (hlin d1 (hDK hd1) d2 (hDK hd2) h12)
          rw [card_pair (mem_erase.mp h1).1.symm] at hc; omega
        let Cz := C.filter (z ∈ ·); let Cnz := C.filter (z ∉ ·)
        have hCz_le3 : Cz.card ≤ 3 := by
          have hsub : insert d1 (insert d2 Cz) ⊆ K.filter (z ∈ ·) :=
            insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hDK hd1, hzd1⟩,
              insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hDK hd2, hzd2⟩,
                fun c hc => mem_filter.mpr ⟨hCK (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩⟩⟩
          have hn1 : d1 ∉ Cz := fun h => disjoint_left.mp hdjCD (mem_filter.mp h).1 hd1
          have hn2 : d2 ∉ Cz := fun h => disjoint_left.mp hdjCD (mem_filter.mp h).1 hd2
          have hc := (card_le_card hsub).trans (deg_le_5 h3 hlin z)
          rw [card_insert_of_notMem (by simp [h12, hn1]), card_insert_of_notMem hn2] at hc; omega
        have hCnz_le4 : Cnz.card ≤ 4 := by
          have h := krs_card_le (Q := Cnz) (fun a ha b hb => hlin a (hCK (mem_filter.mp ha).1) b (hCK (mem_filter.mp hb).1)) hdjA fun c hc => by
            obtain ⟨w1, hw1⟩ := hmeet c (mem_filter.mp hc).1 d1 hd1
            obtain ⟨w2, hw2⟩ := hmeet c (mem_filter.mp hc).1 d2 hd2
            exact ⟨⟨w1, mem_inter.mpr ⟨(mem_inter.mp hw1).1, mem_erase.mpr ⟨fun h => (mem_filter.mp hc).2 (h ▸ (mem_inter.mp hw1).1), (mem_inter.mp hw1).2⟩⟩⟩,
                   ⟨w2, mem_inter.mpr ⟨(mem_inter.mp hw2).1, mem_erase.mpr ⟨fun h => (mem_filter.mp hc).2 (h ▸ (mem_inter.mp hw2).1), (mem_inter.mp hw2).2⟩⟩⟩⟩
          rw [hA1_2, hA2_2] at h; exact h
        have hCsp := card_filter_add_card_filter_not (s := C) (p := fun c => z ∈ c)
        change Cz.card + Cnz.card = C.card at hCsp
        have hC7 : C.card = 7 := by omega
        have hD7 : D.card = 7 := by omega
        have hCz3 : Cz.card = 3 := by omega
        -- Every d ∈ D_rest := (D.erase d1).erase d2 avoids z (since K.filter (z ∈ ·) has card ≤ 5, saturated by {d1, d2} ∪ Cz)!
        let D_rest := (D.erase d1).erase d2
        have hDrest_5 : D_rest.card = 5 := by
          dsimp [D_rest]; rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hd2⟩), card_erase_of_mem hd1, hD7]
        have hDrest_nz (d : Block) (hd : d ∈ D_rest) : z ∉ d := fun hzd => by
          have hdD : d ∈ D := (mem_erase.mp (mem_erase.mp hd).2).2
          have hdn1 : d ≠ d1 := (mem_erase.mp (mem_erase.mp hd).2).1
          have hdn2 : d ≠ d2 := (mem_erase.mp hd).1
          have hsub : insert d (insert d1 (insert d2 Cz)) ⊆ K.filter (z ∈ ·) :=
            insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hDK hdD, hzd⟩,
              insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hDK hd1, hzd1⟩,
                insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hDK hd2, hzd2⟩,
                  fun c hc => mem_filter.mpr ⟨hCK (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩⟩⟩⟩
          have hn0 : d ∉ Cz := fun h => disjoint_left.mp hdjCD (mem_filter.mp h).1 hdD
          have hn1 : d1 ∉ Cz := fun h => disjoint_left.mp hdjCD (mem_filter.mp h).1 hd1
          have hn2 : d2 ∉ Cz := fun h => disjoint_left.mp hdjCD (mem_filter.mp h).1 hd2
          have hc := (card_le_card hsub).trans (deg_le_5 h3 hlin z)
          rw [card_insert_of_notMem (by simp [hdn1, hdn2, hn0]),
              card_insert_of_notMem (by simp [h12, hn1]), card_insert_of_notMem hn2, hCz3] at hc; omega
        -- Every c ∈ Cz has c.erase z ⊆ W6 := (univ.erase v9) \ (d1 ∪ d2), and they are pairwise disjoint!
        let W6 := ((univ : Block).erase v9) \ (d1 ∪ d2)
        have hd12_sub : d1 ∪ d2 ⊆ (univ : Block).erase v9 := fun w hw =>
          mem_erase.mpr ⟨fun h => (mem_union.mp hw).elim (fun h1 => hv9 d1 (hDK hd1) (h ▸ h1)) (fun h2 => hv9 d2 (hDK hd2) (h ▸ h2)), mem_univ _⟩
        have hd12_5 : (d1 ∪ d2).card = 5 := by
          have h := card_union_add_card_inter d1 d2
          have hint1 : (d1 ∩ d2).card = 1 := by
            have h1 : 1 ≤ (d1 ∩ d2).card := card_pos.mpr ⟨z, hz⟩
            have h2 := hlin d1 (hDK hd1) d2 (hDK hd2) h12; omega
          rw [h3 d1 (hDK hd1), h3 d2 (hDK hd2), hint1] at h; omega
        have hW6_6 : W6.card = 6 := by
          dsimp [W6]; rw [card_sdiff_of_subset hd12_sub, card_erase_of_mem (mem_univ v9), card_univ, Fintype.card_fin, hd12_5]
        have hCz_sub_W6 (c : Block) (hc : c ∈ Cz) : c.erase z ⊆ W6 := fun w hw => by
          have hcC := (mem_filter.mp hc).1; have hzc := (mem_filter.mp hc).2
          have hwne := (mem_erase.mp hw).1; have hwc := (mem_erase.mp hw).2
          refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hv9 c (hCK hcC) (h ▸ hwc), mem_univ _⟩, fun hu => ?_⟩
          rcases mem_union.mp hu with h1 | h2
          · have hne : c ≠ d1 := fun h => disjoint_left.mp hdjCD hcC (h ▸ hd1)
            have hs : ({z, w} : Block) ⊆ c ∩ d1 := by
              intro q hq; simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl; exact mem_inter.mpr ⟨hzc, hzd1⟩; exact mem_inter.mpr ⟨hwc, h1⟩
            have hc' := (card_le_card hs).trans (hlin c (hCK hcC) d1 (hDK hd1) hne)
            rw [card_pair hwne.symm] at hc'; omega
          · have hne : c ≠ d2 := fun h => disjoint_left.mp hdjCD hcC (h ▸ hd2)
            have hs : ({z, w} : Block) ⊆ c ∩ d2 := by
              intro q hq; simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl; exact mem_inter.mpr ⟨hzc, hzd2⟩; exact mem_inter.mpr ⟨hwc, h2⟩
            have hc' := (card_le_card hs).trans (hlin c (hCK hcC) d2 (hDK hd2) hne)
            rw [card_pair hwne.symm] at hc'; omega
        have hCz_dj : (Cz : Set Block).PairwiseDisjoint (·.erase z) := fun c1 hc1 c2 hc2 hne => by
          rw [Function.onFun, disjoint_left]; intro w h1 h2
          have hs : ({z, w} : Block) ⊆ c1 ∩ c2 := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp hc1).2, (mem_filter.mp hc2).2⟩
            · exact mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
          have hc' := (card_le_card hs).trans (hlin c1 (hCK (mem_filter.mp hc1).1) c2 (hCK (mem_filter.mp hc2).1) hne)
          rw [card_pair (mem_erase.mp h1).1.symm] at hc'; omega
        -- Every d ∈ D_rest meets all 3 disjoint sets c.erase z ⊆ W6 -> d ⊆ W6!
        have hDrest_sub_W6 (d : Block) (hd : d ∈ D_rest) : d ⊆ W6 := by
          have hdD : d ∈ D := (mem_erase.mp (mem_erase.mp hd).2).2
          have hdz : z ∉ d := hDrest_nz d hd
          have hge3 : 3 ≤ (d ∩ W6).card := by
            have hpick (c : Block) (hc : c ∈ Cz) : (d ∩ c.erase z).Nonempty := by
              obtain ⟨w, hw⟩ := hmeet c (mem_filter.mp hc).1 d hdD
              exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).2, mem_erase.mpr ⟨fun h => hdz (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩⟩⟩
            let f : Block → V := fun c => if hc : c ∈ Cz then (hpick c hc).choose else 0
            have himg : Cz.image f ⊆ d ∩ W6 := fun w hw => by
              obtain ⟨c, hc, rfl⟩ := mem_image.mp hw
              simp only [f, dif_pos hc]
              have hspec := (hpick c hc).choose_spec
              exact mem_inter.mpr ⟨(mem_inter.mp hspec).1, hCz_sub_W6 c hc (mem_inter.mp hspec).2⟩
            have hinj : Set.InjOn f (Cz : Set Block) := fun c1 hc1 c2 hc2 heq => by
              by_contra hne
              dsimp only [f] at heq; rw [dif_pos (mem_coe.mp hc1), dif_pos (mem_coe.mp hc2)] at heq
              exact disjoint_left.mp (hCz_dj hc1 hc2 hne) (mem_inter.mp (hpick c1 hc1).choose_spec).2
                (heq ▸ (mem_inter.mp (hpick c2 hc2).choose_spec).2)
            have hc' := card_le_card himg; rwa [card_image_of_injOn hinj, hCz3] at hc'
          have heq : d ∩ W6 = d := eq_of_subset_of_card_le inter_subset_left (by rw [h3 d (hDK hdD)]; exact hge3)
          exact heq ▸ inter_subset_right
        -- Double-count incidences of D_rest (size 5) inside W6 (size 6): 15 = ∑_{w ∈ W6} deg ≤ 6 * 2 = 12!
        have hsum15 : ∑ w ∈ W6, (D_rest.filter (w ∈ ·)).card = 15 := by
          simp only [card_filter]; rw [Finset.sum_comm]
          calc _ = ∑ d ∈ D_rest, (d ∩ W6).card := sum_congr rfl fun d _ => by rw [← card_filter]; congr 1; ext w; simp [and_comm]
            _ = ∑ _d ∈ D_rest, 3 := sum_congr rfl fun d hd => by
                  rw [inter_eq_left.mpr (hDrest_sub_W6 d hd), h3 d (hDK (mem_erase.mp (mem_erase.mp hd).2).2)]
            _ = 15 := by rw [sum_const, smul_eq_mul, hDrest_5]
        have hsum12 : ∑ w ∈ W6, (D_rest.filter (w ∈ ·)).card ≤ 12 := by
          calc _ ≤ ∑ _w ∈ W6, 2 := sum_le_sum fun w hw => by
                    have := deg_on_sub (H := D_rest) (fun a ha => h3 a (hDK (mem_erase.mp (mem_erase.mp ha).2).2))
                      (fun a ha b hb => hlin a (hDK (mem_erase.mp (mem_erase.mp ha).2).2) b (hDK (mem_erase.mp (mem_erase.mp hb).2).2))
                      hDrest_sub_W6 hw
                    rw [hW6_6] at this; change (D_rest.filter (w ∈ ·)).card ≤ 2; omega
            _ = 12 := by rw [sum_const, smul_eq_mul, hW6_6]
        omega
      · -- All distinct pairs in D are disjoint! So 3 * D.card ≤ 11 → D.card ≤ 3, and C.card ≤ 9 → 14 ≤ 12!
        push Not at hint
        have hD_dj : (D : Set Block).PairwiseDisjoint id := fun d1 hd1 d2 hd2 hne =>
          disjoint_iff_inter_eq_empty.mpr (hint d1 hd1 d2 hd2 hne)
        have hD_le3 : D.card ≤ 3 := by
          have hsub : D.biUnion id ⊆ (univ : Block).erase v9 := biUnion_subset.mpr fun d hd w hw =>
            mem_erase.mpr ⟨fun h => hv9 d (hDK hd) (h ▸ hw), mem_univ _⟩
          have hbi : (D.biUnion id).card = 3 * D.card := by
            rw [card_biUnion hD_dj]
            calc _ = ∑ _d ∈ D, 3 := sum_congr rfl fun d hd => h3 d (hDK hd)
              _ = 3 * D.card := by rw [sum_const, smul_eq_mul, mul_comm]
          have hc := card_le_card hsub
          rw [hbi, card_erase_of_mem (mem_univ v9), card_univ, Fintype.card_fin] at hc; omega
        obtain ⟨d1, hd1, d2, hd2, h12⟩ := one_lt_card.mp (by omega : 1 < D.card)
        have hC_le9 : C.card ≤ 9 := by
          have h := krs_card_le (fun a ha b hb => hlin a (hCK ha) b (hCK hb)) (hD_dj hd1 hd2 h12)
            (fun c hc => ⟨hmeet c hc d1 hd1, hmeet c hc d2 hd2⟩)
          dsimp only [id] at h; rw [h3 d1 (hDK hd1), h3 d2 (hDK hd2)] at h; exact h
        omega
  have hsp := card_sdiff_add_card_eq_card (hcFin_sub C0)
  by_cases hle : (cFin C0).card ≤ (K \ cFin C0).card
  · exact hkill (K \ cFin C0) (cFin C0) sdiff_subset (hcFin_sub C0) sdiff_disjoint (by omega)
      (card_pos.mpr hC0_ne) hle hmeet_0
  · exact hkill (cFin C0) (K \ cFin C0) (hcFin_sub C0) sdiff_subset disjoint_sdiff_self_right (by omega)
      (card_pos.mpr hrest_ne) (by omega) (fun c hc d hd => by rw [inter_comm]; exact hmeet_0 d hd c hc)

/-- Five linear triples on a 7-set V7 with degrees (3, 2, 2, 2, 2, 2, 2) contain a disjoint pair. -/

private lemma color_of_Tout_ge8 {T K14 T_out T_in : Space} {v9 : V} {t0 : Block}
    (hT15 : T.card = 15) (h3 : ∀ t ∈ T, t.card = 3) (hlin : Linear T)
    (ht0T : t0 ∈ T) (hv9_eq : T.filter (v9 ∈ ·) = {t0})
    (hK14_def : K14 = T.erase t0) (hTout_def : T_out = K14.filter (Disjoint · t0))
    (hTin_def : T_in = K14 \ T_out) (hTout_ge8 : 8 ≤ T_out.card) :
    ∃ c : ↑T → Fin 7,
      (∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b) ∧
      (∀ a : ↑T, v9 ∈ a.1 → c a = 0) ∧
      (T.attach.filter fun a => c a = 0).card ≤ 3 ∧
      (∀ i : Fin 7, i ≠ 0 → (T.attach.filter fun a => c a = i).card ≤ 2) := by
  have hK14_sub : K14 ⊆ T := hK14_def ▸ erase_subset t0 T
  have hK14_14 : K14.card = 14 := by rw [hK14_def, card_erase_of_mem ht0T, hT15]
  have hK14_3 : ∀ t ∈ K14, t.card = 3 := fun t ht => h3 t (hK14_sub ht)
  have hK14_lin : Linear K14 := fun a ha b hb => hlin a (hK14_sub ha) b (hK14_sub hb)
  have hK14_nv9 : ∀ t ∈ K14, v9 ∉ t := fun t ht hv9t => by
    have hmem : t ∈ T.filter (v9 ∈ ·) := mem_filter.mpr ⟨hK14_sub ht, hv9t⟩
    rw [hv9_eq] at hmem; exact (mem_erase.mp (hK14_def ▸ ht)).1 (mem_singleton.mp hmem)
  have hTout_sub : T_out ⊆ K14 := hTout_def ▸ filter_subset _ _
  have hTin_le6 : T_in.card ≤ 6 := by
    have := card_sdiff_add_card_eq_card hTout_sub; rw [← hTin_def, hK14_14] at this; omega
  let G := E19SevenPalette.disjGraph K14
  have hmatch : ∃ M : G.Subgraph, M.IsPerfectMatching := by
    refine SimpleGraph.tutte.mpr fun U hU => ?_
    rw [SimpleGraph.IsTutteViolator] at hU
    suffices hle : ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard by omega
    let S : Finset ↑K14 := univ.filter fun x : ↑K14 => x ∈ U
    let H : Space := K14 \ S.image Subtype.val
    have hH_sub : H ⊆ K14 := sdiff_subset
    have hU_ncard : U.ncard = S.card := by
      have hU_eq : U = (S : Set ↑K14) := by ext x; simp [S]
      rw [hU_eq, Set.ncard_coe_finset]
    have hH_card : H.card + S.card = 14 := by
      have hsub : S.image Subtype.val ⊆ K14 := fun b hb => by obtain ⟨x, _, rfl⟩ := mem_image.mp hb; exact x.2
      rw [card_sdiff_of_subset hsub, card_image_of_injective _ Subtype.val_injective]
      have : S.card ≤ 14 := by have := card_le_univ S; rw [Fintype.card_coe, hK14_14] at this; exact this
      omega
    let GU := ((⊤ : G.Subgraph).deleteVerts U).coe
    let iso : GU ≃g E19SevenPalette.disjGraph H :=
      { toFun := fun x => ⟨x.1.1, mem_sdiff.mpr ⟨x.1.2, fun himg => by
            obtain ⟨y, hy, hyx⟩ := mem_image.mp himg
            exact x.2.2 ((Subtype.ext hyx : y = x.1) ▸ (mem_filter.mp hy).2)⟩⟩
        invFun := fun ⟨b, hb⟩ => ⟨⟨b, (mem_sdiff.mp hb).1⟩, by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, fun hU' => (mem_sdiff.mp hb).2 (mem_image.mpr ⟨⟨b, (mem_sdiff.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, hU'⟩, rfl⟩)⟩⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
        right_inv := fun ⟨_, _⟩ => Subtype.ext rfl
        map_rel_iff' := fun {x y} => by
          constructor
          · intro h
            refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x.2.2, by simp, y.2.2, ?_⟩)
            exact ⟨fun he => h.1 (Subtype.ext (congrArg (Subtype.val : ↑K14 → Block) he)), h.2⟩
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
    have hH_bound : H.card + (E19SevenPalette.disjGraph H).oddComponents.ncard ≤ 14 := by
      have h3H : ∀ a ∈ H, a.card = 3 := fun a ha => hK14_3 a (hH_sub ha)
      have hlinH : Linear H := fun a ha b hb => hK14_lin a (hH_sub ha) b (hH_sub hb)
      have hodd_le_comp : (E19SevenPalette.disjGraph H).oddComponents.ncard ≤
          Fintype.card (E19SevenPalette.disjGraph H).ConnectedComponent := by
        have hsub : (E19SevenPalette.disjGraph H).oddComponents ⊆ Set.univ := Set.subset_univ _
        calc _ ≤ (Set.univ : Set (E19SevenPalette.disjGraph H).ConnectedComponent).ncard := Set.ncard_le_ncard hsub
          _ = _ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      have heven : Even (H.card + (E19SevenPalette.disjGraph H).oddComponents.ncard) := by
        let GH := E19SevenPalette.disjGraph H
        have hcs : ∑ C : GH.ConnectedComponent, Fintype.card C.supp = H.card := by
          have hfib := card_eq_sum_card_fiberwise (s := (univ : Finset ↑H))
            (t := (univ : Finset GH.ConnectedComponent)) (f := GH.connectedComponentMk) (fun _ _ => mem_univ _)
          have heqC : ∀ C : GH.ConnectedComponent,
              (univ.filter fun x : ↑H => GH.connectedComponentMk x = C).card = Fintype.card C.supp := fun C =>
            card_bij (fun x hx => ⟨x, (mem_filter.mp hx).2⟩) (fun _ _ => mem_univ _)
              (fun _ _ _ _ h => Subtype.mk.inj h) (fun ⟨x, hx⟩ _ => ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩)
          rw [card_univ, Fintype.card_coe] at hfib
          calc _ = ∑ C : GH.ConnectedComponent, (univ.filter fun x : ↑H => GH.connectedComponentMk x = C).card :=
                    sum_congr rfl fun C _ => (heqC C).symm
            _ = H.card := hfib.symm
        have hos : GH.oddComponents.ncard = ∑ C : GH.ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : GH.oddComponents =
              ((univ.filter (fun C : GH.ConnectedComponent => Odd (Fintype.card C.supp)) : Finset _) : Set _) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, card_filter]
        rw [← hcs, hos, ← sum_add_distrib]
        exact Finset.even_sum _ fun C _ => by
          by_cases ho : Odd (Fintype.card C.supp)
          · rw [if_pos ho]; obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩
          · rw [if_neg ho, add_zero]; exact Nat.not_odd_iff_even.mp ho
      by_cases hH11 : H.card ≤ 11
      · exact E19SevenPalette.no_tutte_violator H (by omega) (fun h => by omega) h3H hlinH
      · by_cases hH12 : H.card = 12
        · -- If oddComponents ≥ 4, then comp ≥ 3 → |H.biUnion id| = 9 (AG(2,3)),
          -- so the 2 triples of K14 \ H both contain O2 := (univ.erase v9) \ V9, contradicting linearity!
          by_contra! hgt14
          have hcomp3 : 3 ≤ Fintype.card (E19SevenPalette.disjGraph H).ConnectedComponent := by omega
          have hV9 : (H.biUnion id).card = 9 :=
            (E19SevenPalette14.no_three_comps_or_ag23 H h3H hlinH hcomp3).2 hH12
          let V9 := H.biUnion id
          have hV9_sub : V9 ⊆ (univ : Block).erase v9 := biUnion_subset.mpr fun t ht w hw =>
            mem_erase.mpr ⟨fun h => hK14_nv9 t (hH_sub ht) (h ▸ hw), mem_univ _⟩
          have hcov_V9 : H.biUnion (·.powersetCard 2) = V9.powersetCard 2 := by
            have hdj : (H : Set Block).PairwiseDisjoint (·.powersetCard 2) := fun a ha b hb hab => by
              rw [Function.onFun, disjoint_left]; intro p hp1 hp2
              have hc := (card_le_card (subset_inter (mem_powersetCard.mp hp1).1 (mem_powersetCard.mp hp2).1)).trans
                (hlinH a ha b hb hab)
              rw [(mem_powersetCard.mp hp1).2] at hc; omega
            refine eq_of_subset_of_card_le (biUnion_subset.mpr fun t ht p hp =>
              mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans (subset_biUnion_of_mem id ht), (mem_powersetCard.mp hp).2⟩) ?_
            rw [card_biUnion hdj, card_powersetCard, hV9]
            refine le_of_eq <| calc Nat.choose 9 2 = 36 := by decide
              _ = 3 * H.card := by omega
              _ = ∑ _t ∈ H, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ = ∑ t ∈ H, (t.powersetCard 2).card := sum_congr rfl fun t ht => by rw [card_powersetCard, h3H t ht]; decide
          let O2 := ((univ : Block).erase v9) \ V9
          have hO2_2 : O2.card = 2 := by
            dsimp [O2]; rw [card_sdiff_of_subset hV9_sub, card_erase_of_mem (mem_univ v9), card_univ, Fintype.card_fin, hV9]
          have hrest2 : (K14 \ H).card = 2 := by have := card_sdiff_add_card_eq_card hH_sub; omega
          obtain ⟨r1, r2, hr12, hrest_eq⟩ := card_eq_two.mp hrest2
          have hr_sub (r : Block) (hr : r ∈ K14 \ H) : O2 ⊆ r := by
            have hrK := (mem_sdiff.mp hr).1; have hrnH := (mem_sdiff.mp hr).2
            have hV9_le1 : (r ∩ V9).card ≤ 1 := by
              by_contra! hgt1
              obtain ⟨p, hp⟩ := exists_subset_card_eq hgt1
              obtain ⟨f, hf, hpf⟩ := mem_biUnion.mp (hcov_V9.symm ▸ mem_powersetCard.mpr ⟨hp.1.trans inter_subset_right, hp.2⟩)
              have hc := (card_le_card (subset_inter (hp.1.trans inter_subset_left) (mem_powersetCard.mp hpf).1)).trans
                (hK14_lin r hrK f (hH_sub hf) (fun h => hrnH (h ▸ hf)))
              rw [hp.2] at hc; omega
            have hsp := card_sdiff_add_card_inter r V9; rw [hK14_3 r hrK] at hsp
            have hsub : r \ V9 ⊆ O2 := fun w hw =>
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hK14_nv9 r hrK (h ▸ (mem_sdiff.mp hw).1), mem_univ _⟩, (mem_sdiff.mp hw).2⟩
            have heq := eq_of_subset_of_card_le hsub (by omega)
            exact heq ▸ sdiff_subset
          have hr1m : r1 ∈ K14 \ H := hrest_eq.symm ▸ by simp
          have hr2m : r2 ∈ K14 \ H := hrest_eq.symm ▸ by simp
          have hc := (card_le_card (subset_inter (hr_sub r1 hr1m) (hr_sub r2 hr2m))).trans
            (hK14_lin r1 (mem_sdiff.mp hr1m).1 r2 (mem_sdiff.mp hr2m).1 hr12)
          rw [hO2_2] at hc; omega
        · by_cases hH13 : H.card = 13
          · by_contra! hgt14
            obtain ⟨k, hk⟩ := heven
            have hcomp3 : 3 ≤ Fintype.card (E19SevenPalette.disjGraph H).ConnectedComponent := by omega
            have := (E19SevenPalette14.no_three_comps_or_ag23 H h3H hlinH hcomp3).1; omega
          · have hH14 : H.card = 14 := by omega
            have hHK : H = K14 := eq_of_subset_of_card_le hH_sub (by omega)
            have hcomp1 : Fintype.card (E19SevenPalette.disjGraph H).ConnectedComponent = 1 :=
              connected_of_card14_on11 hH14 h3H hlinH (fun a ha => hK14_nv9 a (hH_sub ha))
            obtain ⟨k, hk⟩ := heven; omega
    rw [hU_ncard, hodd_eq]; omega
  obtain ⟨M, hM⟩ := hmatch
  have hM_ex : ∀ v : ↑K14, ∃! w : ↑K14, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : ↑K14) : ↑K14 := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : ↑K14, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : ↑K14, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : ↑K14, partner v ≠ v := fun v h => (M.adj_sub (hpart_adj v)).1 h.symm
  let ord := Fintype.equivFin ↑K14
  let reps : Finset ↑K14 := univ.filter fun v : ↑K14 => ord v < ord (partner v)
  have hreps_part : (univ : Finset ↑K14) = reps ∪ reps.image partner := by
    ext v; simp only [mem_univ, true_iff, mem_union, mem_image, reps, mem_filter, true_and]
    rcases lt_trichotomy (ord v) (ord (partner v)) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact (hpart_ne v (ord.injective heq).symm).elim
    · exact Or.inr ⟨partner v, by rw [hpart_inv v]; exact hgt, hpart_inv v⟩
  have hreps_disj : Disjoint reps (reps.image partner) := by
    rw [disjoint_left]; intro v h1 h2
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h2
    have hlt1 := (mem_filter.mp h1).2
    have hlt2 := (mem_filter.mp hw).2
    rw [hpart_inv w] at hlt1
    exact lt_asymm hlt1 hlt2
  have hreps_card : reps.card = 7 := by
    have hu : (univ : Finset ↑K14).card = 14 := by rw [card_univ, Fintype.card_coe, hK14_14]
    have hpinj : Function.Injective partner := Function.LeftInverse.injective hpart_inv
    rw [hreps_part, card_union_of_disjoint hreps_disj, card_image_of_injective _ hpinj] at hu; omega
  -- Since T_in.card ≤ 6 < 7 = reps.card, some rep r0 ∈ reps has BOTH r0.1 ∈ T_out and (partner r0).1 ∈ T_out!
  obtain ⟨r0, hr0_reps, hr0_out, hr0p_out⟩ : ∃ r0 ∈ reps, r0.1 ∈ T_out ∧ (partner r0).1 ∈ T_out := by
    by_contra! hall
    let bad : Finset ↑K14 := reps.filter fun r => r.1 ∈ T_in ∨ (partner r).1 ∈ T_in
    have hbad_eq : bad = reps := filter_true_of_mem fun r hr => by
      by_cases h1 : r.1 ∈ T_out
      · right; exact hTin_def ▸ mem_sdiff.mpr ⟨(partner r).2, hall r hr h1⟩
      · left; exact hTin_def ▸ mem_sdiff.mpr ⟨r.2, h1⟩
    let pick : ↑K14 → Block := fun r => if r.1 ∈ T_in then r.1 else (partner r).1
    have himg : bad.image pick ⊆ T_in := fun b hb => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
      dsimp only [pick]
      split_ifs with h1
      · exact h1
      · exact (mem_filter.mp hr).2.resolve_left h1
    have hinj : Set.InjOn pick (bad : Set ↑K14) := fun r1 h1 r2 h2 heq => by
      dsimp only [pick] at heq
      have hr1 := (mem_filter.mp h1).1; have hr2 := (mem_filter.mp h2).1
      split_ifs at heq with ha hb hb
      · exact Subtype.ext heq
      · exfalso
        have : r1 = partner r2 := Subtype.ext heq
        exact disjoint_left.mp hreps_disj hr1 (this ▸ mem_image.mpr ⟨r2, hr2, rfl⟩)
      · exfalso
        have : r2 = partner r1 := Subtype.ext heq.symm
        exact disjoint_left.mp hreps_disj hr2 (this ▸ mem_image.mpr ⟨r1, hr1, rfl⟩)
      · have : partner r1 = partner r2 := Subtype.ext heq
        exact Function.LeftInverse.injective hpart_inv this
    have hc := card_le_card himg
    rw [card_image_of_injOn hinj, hbad_eq, hreps_card] at hc; omega
  -- Equiv reps.erase r0 ≃ Fin 6, map r0 (and t0) to 0 : Fin 7, and other 6 reps to 1..6 : Fin 7!
  have her_card : (reps.erase r0).card = 6 := by rw [card_erase_of_mem hr0_reps, hreps_card]
  let e6 : ↑(reps.erase r0) ≃ Fin 6 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, her_card]))
  let repOf (x : ↑K14) : ↑K14 := if ord x < ord (partner x) then x else partner x
  have hrep_in (x : ↑K14) : repOf x ∈ reps := by
    dsimp only [repOf]; split_ifs with h
    · exact mem_filter.mpr ⟨mem_univ _, h⟩
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hpart_inv x]
      rcases lt_trichotomy (ord x) (ord (partner x)) with hlt | heq | hgt
      · exact (h hlt).elim
      · exact (hpart_ne x (ord.injective heq).symm).elim
      · exact hgt
  have hrep_eq_iff (x y : ↑K14) : repOf x = repOf y ↔ x = y ∨ partner x = y := by
    constructor
    · intro h
      dsimp only [repOf] at h
      split_ifs at h with hx hy hy
      · exact Or.inl h
      · exact Or.inr (by rw [← hpart_inv y, ← h])
      · exact Or.inr h
      · exact Or.inl (Function.LeftInverse.injective hpart_inv h)
    · rintro (rfl | rfl)
      · rfl
      · dsimp only [repOf]; rw [hpart_inv x]
        split_ifs with h1 h2 h2
        · exact (lt_asymm h1 h2).elim
        · rfl
        · rfl
        · rcases lt_trichotomy (ord x) (ord (partner x)) with hlt | heq | hgt
          · exact (h1 hlt).elim
          · exact (hpart_ne x (ord.injective heq).symm).elim
          · exact (h2 hgt).elim
  let cK14 (x : ↑K14) : Fin 7 :=
    if h : repOf x = r0 then 0 else (e6 ⟨repOf x, mem_erase.mpr ⟨h, hrep_in x⟩⟩).succ
  have hcK14_0 (x : ↑K14) : cK14 x = 0 ↔ repOf x = r0 := by
    constructor
    · intro hx; by_contra hne; dsimp only [cK14] at hx; rw [dif_neg hne] at hx; exact Fin.succ_ne_zero _ hx
    · intro hx; dsimp only [cK14]; rw [dif_pos hx]
  have hcK14_eq (x y : ↑K14) (heq : cK14 x = cK14 y) : repOf x = repOf y := by
    by_cases h1 : repOf x = r0 <;> by_cases h2 : repOf y = r0
    · exact h1.trans h2.symm
    · exfalso; dsimp only [cK14] at heq; rw [dif_pos h1, dif_neg h2] at heq; exact Fin.succ_ne_zero _ heq.symm
    · exfalso; dsimp only [cK14] at heq; rw [dif_neg h1, dif_pos h2] at heq; exact Fin.succ_ne_zero _ heq
    · dsimp only [cK14] at heq; rw [dif_neg h1, dif_neg h2] at heq
      exact congrArg Subtype.val (e6.injective (Fin.succ_inj.mp heq))
  let c (a : ↑T) : Fin 7 :=
    if h : a.1 = t0 then 0 else cK14 ⟨a.1, hK14_def ▸ mem_erase.mpr ⟨h, a.2⟩⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · -- Proper c!
    intro a b hab hinter heq
    by_cases ha0 : a.1 = t0
    · by_cases hb0 : b.1 = t0
      · exact hab (Subtype.ext (ha0.trans hb0.symm))
      · simp only [c, dif_pos ha0, dif_neg hb0] at heq
        let xb : ↑K14 := ⟨b.1, hK14_def ▸ mem_erase.mpr ⟨hb0, b.2⟩⟩
        have hrb : repOf xb = r0 := (hcK14_0 xb).mp heq.symm
        have hb_out : b.1 ∈ T_out := by
          have : xb = r0 ∨ xb = partner r0 := by
            have := (hrep_eq_iff xb r0).mp (by rw [hrb]; dsimp only [repOf]; rw [if_pos (mem_filter.mp hr0_reps).2])
            rcases this with h | h; exact Or.inl h; exact Or.inr (by rw [← h, hpart_inv])
          rcases this with h | h
          · exact congrArg Subtype.val h ▸ hr0_out
          · exact congrArg Subtype.val h ▸ hr0p_out
        have hdj := (mem_filter.mp (hTout_def ▸ hb_out)).2
        obtain ⟨w, hw⟩ := hinter
        exact disjoint_left.mp hdj (mem_inter.mp hw).2 (ha0 ▸ (mem_inter.mp hw).1)
    · by_cases hb0 : b.1 = t0
      · simp only [c, dif_neg ha0, dif_pos hb0] at heq
        let xa : ↑K14 := ⟨a.1, hK14_def ▸ mem_erase.mpr ⟨ha0, a.2⟩⟩
        have hra : repOf xa = r0 := (hcK14_0 xa).mp heq
        have ha_out : a.1 ∈ T_out := by
          have : xa = r0 ∨ xa = partner r0 := by
            have := (hrep_eq_iff xa r0).mp (by rw [hra]; dsimp only [repOf]; rw [if_pos (mem_filter.mp hr0_reps).2])
            rcases this with h | h; exact Or.inl h; exact Or.inr (by rw [← h, hpart_inv])
          rcases this with h | h
          · exact congrArg Subtype.val h ▸ hr0_out
          · exact congrArg Subtype.val h ▸ hr0p_out
        have hdj := (mem_filter.mp (hTout_def ▸ ha_out)).2
        obtain ⟨w, hw⟩ := hinter
        exact disjoint_left.mp hdj (mem_inter.mp hw).1 (hb0 ▸ (mem_inter.mp hw).2)
      · simp only [c, dif_neg ha0, dif_neg hb0] at heq
        let xa : ↑K14 := ⟨a.1, hK14_def ▸ mem_erase.mpr ⟨ha0, a.2⟩⟩
        let xb : ↑K14 := ⟨b.1, hK14_def ▸ mem_erase.mpr ⟨hb0, b.2⟩⟩
        have hrep_eq : repOf xa = repOf xb := hcK14_eq xa xb heq
        rcases (hrep_eq_iff xa xb).mp hrep_eq with h | h
        · exact hab (Subtype.ext (congrArg (Subtype.val : ↑K14 → Block) h))
        · have hadj : G.Adj xa xb := h ▸ M.adj_sub (hpart_adj xa)
          obtain ⟨w, hw⟩ := hinter
          exact disjoint_left.mp hadj.2 (mem_inter.mp hw).1 (mem_inter.mp hw).2
  · -- ∀ a, v9 ∈ a.1 → c a = 0!
    intro a hv9a
    have ha0 : a.1 = t0 := mem_singleton.mp (hv9_eq ▸ mem_filter.mpr ⟨a.2, hv9a⟩)
    simp only [c, dif_pos ha0]
  · -- Color 0 has card ≤ 3 (⊆ {t0, r0.1, (partner r0).1})!
    have hsub : (T.attach.filter fun a => c a = 0).image Subtype.val ⊆ {t0, r0.1, (partner r0).1} := fun b hb => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      have hc0 := (mem_filter.mp ha).2
      by_cases ha0 : a.1 = t0
      · simp [ha0]
      · simp only [c, dif_neg ha0] at hc0
        let xa : ↑K14 := ⟨a.1, hK14_def ▸ mem_erase.mpr ⟨ha0, a.2⟩⟩
        have hra : repOf xa = r0 := (hcK14_0 xa).mp hc0
        have : xa = r0 ∨ xa = partner r0 := by
          have := (hrep_eq_iff xa r0).mp (by rw [hra]; dsimp only [repOf]; rw [if_pos (mem_filter.mp hr0_reps).2])
          rcases this with h | h; exact Or.inl h; exact Or.inr (by rw [← h, hpart_inv])
        rcases this with h | h
        · have hv : a.1 = r0.1 := congrArg Subtype.val h; simp [hv]
        · have hv : a.1 = (partner r0).1 := congrArg Subtype.val h; simp [hv]
    have h := card_le_card hsub
    rw [card_image_of_injective _ Subtype.val_injective] at h
    exact h.trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1))
  · -- Each color i ≠ 0 has card ≤ 2!
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    let r := (e6.symm j).1
    have hsub : (T.attach.filter fun a => c a = j.succ).image Subtype.val ⊆ {r.1, (partner r).1} := fun b hb => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      have hci := (mem_filter.mp ha).2
      have ha0 : a.1 ≠ t0 := fun h => by simp only [c, dif_pos h] at hci; exact Fin.succ_ne_zero j hci.symm
      simp only [c, dif_neg ha0] at hci
      let xa : ↑K14 := ⟨a.1, hK14_def ▸ mem_erase.mpr ⟨ha0, a.2⟩⟩
      have hra0 : repOf xa ≠ r0 := fun h => Fin.succ_ne_zero j (hci.symm.trans ((hcK14_0 xa).mpr h))
      change cK14 xa = j.succ at hci
      dsimp only [cK14] at hci; rw [dif_neg hra0] at hci
      have hre : repOf xa = r := congrArg Subtype.val (e6.injective ((Fin.succ_inj.mp hci).trans (e6.apply_symm_apply j).symm))
      have hrr : repOf r = r := by dsimp only [repOf]; rw [if_pos (mem_filter.mp (mem_erase.mp (e6.symm j).2).2).2]
      rcases (hrep_eq_iff xa r).mp (hre.trans hrr.symm) with h | h
      · have hv : a.1 = r.1 := congrArg Subtype.val h; simp [hv]
      · have : xa = partner r := by rw [← h, hpart_inv]
        have hv : a.1 = (partner r).1 := congrArg Subtype.val this; simp [hv]
    have h := card_le_card hsub
    rw [card_image_of_injective _ Subtype.val_injective] at h
    exact h.trans card_le_two



/-- Main theorem: close H2.R1.H2.R1.H2.R1.H1.R1.H1. -/
theorem solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro L M hC _ _ _ h15 v9 t0 ht0T hv9_t0 hv9 hge8
  let T := Triples M
  change T.card = 15 at h15
  change (T.filter (v9 ∈ ·)).card = 1 at hv9
  have h3 : ∀ t ∈ T, t.card = 3 := fun t ht => by
    have hL : t ∈ Triples L := Core.triples hC ▸ ht
    have h1 := (mem_filter.mp hL).2; have h2 := Core.maxSize hC t (mem_filter.mp hL).1; omega
  have hlin : Linear T := fun a ha b hb => by
    have haL : a ∈ Triples L := Core.triples hC ▸ ha
    have hbL : b ∈ Triples L := Core.triples hC ▸ hb
    exact Core.linear hC a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1
  have ht0_eq_s : T.filter (v9 ∈ ·) = {t0} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht0T, hv9_t0⟩)) (by rw [card_singleton, hv9])).symm
  obtain ⟨c, h1, h2, h3', h4⟩ := color_of_Tout_ge8 h15 h3 hlin ht0T ht0_eq_s rfl rfl rfl hge8
  exact ⟨c, v9, h1, hv9, h2, h3', h4⟩

end E19T15ColorGe8

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  E19T15ColorGe8.solution
