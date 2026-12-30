import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! Counting low-point pairs in the five-quad case. -/

open private Block Space Frame CriticalCore E2 L3 highPoints deg inc
  Frame.linear Frame.size Frame.size_le Frame.cover CriticalCore.sub deg_eq_E2_add_L3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
open private E19FourHighProfiles.quads E19FourHighQuad.incident_sum E19FourHighPairs.frame_degree
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

namespace E19FiveQuads
open Finset
open scoped Classical

private lemma pieces (H b : Block) :
    (b \ H).card + (b ∩ H).card = b.card := card_sdiff_add_card_inter _ _

private lemma low_disjoint {L : Space} (h : Frame L) (H : Block) (v : Fin 12)
    {R : Space} (hR : R ⊆ L) (hv : ∀ b ∈ R, v ∈ b) :
    (R : Set Block).PairwiseDisjoint (fun b => (b \ H).erase v) := by
  intro a ha b hb hab
  change Disjoint ((a \ H).erase v) ((b \ H).erase v)
  rw [Finset.disjoint_left]
  intro w hwa hwb
  have hva := hv a (mem_coe.mp ha)
  have hvb := hv b (mem_coe.mp hb)
  have hne := (mem_erase.mp hwa).1
  have hsub : ({w,v} : Block) ⊆ a ∩ b :=
    insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase hwa)).1,
      (mem_sdiff.mp (mem_of_mem_erase hwb)).1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hva,hvb⟩))
  have hl := Frame.linear h a (hR (mem_coe.mp ha)) b (hR (mem_coe.mp hb)) hab
  have hp := card_le_card hsub
  rw [card_pair hne] at hp
  omega

private lemma low_budget {L : Space} (h : Frame L) {H : Block} {v : Fin 12}
    (hv : v ∉ H) {R : Space} (hR : R ⊆ L) (hi : ∀ b ∈ R, v ∈ b) :
    ∑ b ∈ R, ((b \ H).card - 1) ≤ (univ \ H : Block).card - 1 := by
  have he (b : Block) (hb : b ∈ R) :
      ((b \ H).erase v).card = (b \ H).card - 1 :=
    card_erase_of_mem (mem_sdiff.mpr ⟨hi b hb,hv⟩)
  rw [← sum_congr rfl he, ← card_biUnion (low_disjoint h H v hR hi), ←
    card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ v,hv⟩)]
  apply card_le_card
  intro w hw
  obtain ⟨b,_,hw⟩ := mem_biUnion.mp hw
  exact mem_erase.mpr ⟨(mem_erase.mp hw).1,
    mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_of_mem_erase hw)).2⟩⟩

private lemma low_exact {L : Space} (h : Frame L) {H : Block} {v : Fin 12} (hv : v ∉ H) :
    ∑ b ∈ inc L v, ((b \ H).card - 1) = (univ \ H : Block).card - 1 := by
  have he (b : Block) (hb : b ∈ inc L v) :
      ((b \ H).erase v).card = (b \ H).card - 1 :=
    card_erase_of_mem (mem_sdiff.mpr ⟨(mem_filter.mp hb).2,hv⟩)
  have hd := low_disjoint h H v (R := inc L v) (filter_subset _ _)
    (fun _ hb => (mem_filter.mp hb).2)
  rw [← sum_congr rfl he, ← card_biUnion hd, ←
      card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ v,hv⟩)]
  congr 1
  ext w
  constructor
  · intro hw
    obtain ⟨b,_,hw⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hw).1,
      mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_of_mem_erase hw)).2⟩⟩
  · intro hw
    obtain ⟨hn,hw⟩ := mem_erase.mp hw
    obtain ⟨b,hb,hvb,hwb⟩ := Frame.cover h v w hn.symm
    exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,hvb⟩,
      mem_erase.mpr ⟨hn,mem_sdiff.mpr ⟨hwb,(mem_sdiff.mp hw).2⟩⟩⟩

private lemma outside {L : Space} (h : Frame L) {H A B b : Block}
    (hA : A ∈ L) (hB : B ∈ L) (hb : b ∈ L) (ha : b ≠ A) (hb' : b ≠ B) :
    (((b \ H) \ (A ∪ B)).card) + 2 ≥ (b \ H).card := by
  have hs : (b \ H) ∩ (A ∪ B) ⊆ (b ∩ A) ∪ (b ∩ B) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    have hxb := (mem_sdiff.mp hx).1
    exact mem_union.mpr ((mem_union.mp hx').imp (fun hm => mem_inter.mpr ⟨hxb,hm⟩)
      (fun hm => mem_inter.mpr ⟨hxb,hm⟩))
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have h1 := Frame.linear h b hb A hA ha
  have h2 := Frame.linear h b hb B hB hb'
  have hp := pieces (A ∪ B) (b \ H)
  omega

private lemma one_low_pair {L : Space} (H : Block) (hH : H.card = 4)
    (he : (E2 L).card = 27) (hd : ∀ v ∈ H, deg (E2 L) v = 8) :
    ((E2 L).filter fun b => (b ∩ H).card = 0).card ≤ 1 := by
  let P := (E2 L).filter fun b => (b ∩ H).card = 0
  let I := (E2 L).filter fun b => b ⊆ H
  have hI : I ⊆ H.powersetCard 2 := by
    intro b hb
    obtain ⟨hb,hsub⟩ := mem_filter.mp hb
    exact mem_powersetCard.mpr ⟨hsub,(mem_filter.mp hb).2⟩
  have hi := card_le_card hI
  rw [card_powersetCard, hH] at hi
  change I.card ≤ 6 at hi
  have hterm (b : Block) (hb : b ∈ E2 L) :
      (b ∩ H).card + (if (b ∩ H).card = 0 then 1 else 0) ≤
        1 + (if b ⊆ H then 1 else 0) := by
    have hb2 : b.card = 2 := (mem_filter.mp hb).2
    have hh := card_le_card (inter_subset_left : b ∩ H ⊆ b)
    by_cases hs : b ⊆ H
    · rw [inter_eq_left.mpr hs, hb2]
      simp [hs]
    · have hne : (b ∩ H).card ≠ b.card := by
        intro heq
        have he := eq_of_subset_of_card_le (inter_subset_left : b ∩ H ⊆ b) heq.ge
        exact hs (he ▸ inter_subset_right)
      simp only [hs, if_false, add_zero]
      split_ifs <;> omega
  have hs := sum_le_sum hterm
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, mul_one, he] at hs
  have hsum := E19FourHighQuad.incident_sum (E2 L) H
  rw [sum_congr rfl hd, sum_const, smul_eq_mul, hH] at hsum
  change _ + P.card ≤ 27 + I.card at hs
  change P.card ≤ 1
  omega

private lemma high_budget {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {v : Fin 12} (hv : 9 ≤ deg S v) :
    deg L v + deg (L3 L) v + deg (E19FourHighProfiles.quads L) v = 11 ∧
      deg (E19FourHighProfiles.quads L) v ≤ 1 ∧
      (deg (E19FourHighProfiles.quads L) v = 1 → deg (E2 L) v = 8) := by
  have hm : deg S v ≤ deg L v := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  have he := E19FourHighPairs.frame_degree h v
  change 2 * deg L v + deg (E19FourHighProfiles.quads L) v = 11 + deg (E2 L) v at he
  have hs := deg_eq_E2_add_L3 (Frame.size h) v
  have hq : deg (E19FourHighProfiles.quads L) v ≤ deg (L3 L) v := by
    apply card_le_card
    intro b hb
    obtain ⟨hb,hv⟩ := mem_filter.mp hb
    obtain ⟨hb,hb4⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,by omega⟩,hv⟩
  omega

private lemma singleton_hits {Q : Space} {H : Block} (N : Space)
    (hN : N ⊆ Q) (hp : ∀ b ∈ N, 1 ≤ (b ∩ H).card) :
    N.card + (N \ (N.filter fun b => (b ∩ H).card = 1)).card ≤
      ∑ b ∈ Q, (b ∩ H).card := by
  have hterm (b : Block) (hb : b ∈ N) :
      1 + (if (b ∩ H).card ≠ 1 then 1 else 0) ≤ (b ∩ H).card := by
    have := hp b hb
    split_ifs <;> omega
  have hs := sum_le_sum hterm
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole, Nat.cast_id] at hs
  have he : N.filter (fun b => (b ∩ H).card ≠ 1) =
      N \ (N.filter fun b => (b ∩ H).card = 1) := by
    ext b
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [he] at hs
  exact hs.trans (sum_le_sum_of_subset hN)

private lemma in_low_part {H b : Block} (hb : (b ∩ H).card = 0) :
    b ⊆ (univ \ H : Block) := by
  intro v hv
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,fun h => ?_⟩
  have hp := card_pos.mpr (show (b ∩ H).Nonempty from ⟨v,mem_inter.mpr ⟨hv,h⟩⟩)
  omega

/-- Two all-low quads leave at most one low point outside their union. -/
private lemma two_empty_quads {L Q N J T₀ : Space} {H : Block} (h : Frame L)
    (hQ : Q ⊆ L) (hN : N ⊆ Q) (hJ : J ⊆ N) (hT : T₀ ⊆ L)
    (h4 : ∀ b ∈ Q, b.card = 4)
    (hJ1 : ∀ b ∈ J, (b ∩ H).card = 1)
    (ht3 : ∀ b ∈ T₀, b.card = 3) (ht0 : ∀ b ∈ T₀, (b ∩ H).card = 0)
    (hW : (univ \ H : Block).card = 8)
    {A B : Block} (hA : A ∈ Q) (hB : B ∈ Q) (hAB : A ≠ B)
    (ha0 : (A ∩ H).card = 0) (hb0 : (B ∩ H).card = 0)
    : (∀ b ∈ Q, (b ∩ H).card = 0 → b = A ∨ b = B) ∧ J.card + T₀.card ≤ 3 := by
  let R : Block := (univ \ H) \ (A ∪ B)
  have hsub : A ∪ B ⊆ (univ \ H : Block) :=
    union_subset (in_low_part ha0) (in_low_part hb0)
  have hrc := card_sdiff_of_subset hsub
  change R.card = _ at hrc
  rw [hW] at hrc
  have hU := card_union_add_card_inter A B
  have hi := Frame.linear h A (hQ hA) B (hQ hB) hAB
  have ha4 := h4 A hA
  have hb4 := h4 B hB
  have hr1 : R.card ≤ 1 := by omega
  have hbound (b : Block) (hb : b ∈ L) (ha : b ≠ A) (hb' : b ≠ B) :
      (b \ H).card ≤ R.card + 2 := by
    have hs : (b \ H) \ (A ∪ B) ⊆ R := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩,hx'⟩
    have := card_le_card hs
    have := outside h (H := H) (hQ hA) (hQ hB) hb ha hb'
    omega
  have hcontain (b : Block) (hb : b ∈ L) (ha : b ≠ A) (hb' : b ≠ B)
      (hlo : (b \ H).card = 3) : R ⊆ b ∧ R.card = 1 := by
    have hs : (b \ H) \ (A ∪ B) ⊆ R := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩,hx'⟩
    have hf := outside h (H := H) (hQ hA) (hQ hB) hb ha hb'
    have hcard := card_le_card hs
    have he := eq_of_subset_of_card_le hs (by omega)
    exact ⟨fun x hx => (mem_sdiff.mp (mem_sdiff.mp (he.symm ▸ hx)).1).1,by omega⟩
  have hrem (b : Block) (hb : b ∈ J) : R ⊆ b ∧ R.card = 1 := by
    have hH1 := hJ1 b hb
    have hb4 := h4 b (hN (hJ hb))
    have hp := pieces H b
    apply hcontain b (hQ (hN (hJ hb)))
    · intro he
      rw [he,ha0] at hH1
      omega
    · intro he
      rw [he,hb0] at hH1
      omega
    · omega
  have hno (b : Block) (hb : b ∈ Q) (hz : (b ∩ H).card = 0) : b = A ∨ b = B := by
    by_contra! hn
    have hp := pieces H b
    rw [h4 b hb,hz] at hp
    have := hbound b (hQ hb) hn.1 hn.2
    omega
  refine ⟨hno, ?_⟩
  by_cases hEmpty : (J ∪ T₀).Nonempty
  · obtain ⟨b,hb⟩ := hEmpty
    have hTpart (b : Block) (hb : b ∈ T₀) : (b \ H).card = 3 := by
      have hp := pieces H b
      rw [ht3 b hb,ht0 b hb] at hp
      omega
    have hjpart (b : Block) (hb : b ∈ J) : (b \ H).card = 3 := by
      have hp := pieces H b
      rw [h4 b (hN (hJ hb)),hJ1 b hb] at hp
      omega
    have hTrem (b : Block) (hb : b ∈ T₀) : R ⊆ b ∧ R.card = 1 := by
      have hneA : b ≠ A := by
        intro he
        have := ht3 b hb
        rw [he,ha4] at this
        omega
      have hneB : b ≠ B := by
        intro he
        have := ht3 b hb
        rw [he,hb4] at this
        omega
      exact hcontain b (hT hb) hneA hneB (hTpart b hb)
    have hone (b : Block) (hb : b ∈ J ∪ T₀) : R ⊆ b ∧ R.card = 1 :=
      (mem_union.mp hb).elim (hrem b) (hTrem b)
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by rw [(hone b hb).2]; decide)
    have hrl := (mem_sdiff.mp (mem_sdiff.mp hr).1).2
    have hsum := low_budget h hrl
      (union_subset (hJ.trans (hN.trans hQ)) hT) (fun b hb => (hone b hb).1 hr)
    have hd : Disjoint J T₀ := by
      rw [Finset.disjoint_left]
      intro b hb ht
      have ha := h4 b (hN (hJ hb))
      have hb := ht3 b ht
      omega
    have hterm (b : Block) (hb : b ∈ J ∪ T₀) : (b \ H).card - 1 = 2 := by
      have := (mem_union.mp hb).elim (hjpart b) (hTpart b)
      omega
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul,card_union_of_disjoint hd,hW] at hsum
    omega
  · rw [not_nonempty_iff_eq_empty] at hEmpty
    obtain ⟨hJ,hT⟩ := union_eq_empty.mp hEmpty
    simp [hJ,hT]

/-- Outside the unique all-low quad, the large blocks cover low pairs in even groups. -/
private lemma parity {L : Space} (h : Frame L) (H A : Block)
    (hW : (univ \ H : Block).card = 8)
    (ha : A.card = 4) (ha0 : (A ∩ H).card = 0)
    (hquad : ∀ b ∈ L, b.card = 4 → b ≠ A → (b ∩ H).card = 1)
    (htri : ∀ b ∈ L, b.card = 3 → (b ∩ H).card = 0)
    (hp : ((E2 L).filter fun b => (b ∩ H).card = 0).card ≤ 1) : False := by
  let W := (univ \ H : Block)
  let P := (E2 L).filter fun b => (b ∩ H).card = 0
  have hAW : A ⊆ W := in_low_part ha0
  have hcard : (W \ A).card = 4 := by rw [card_sdiff_of_subset hAW,hW,ha]
  have hEach (v : Fin 12) (hv : v ∈ W \ A) : v ∈ P.biUnion id := by
    obtain ⟨hvW,hvA⟩ := mem_sdiff.mp hv
    have hvH := (mem_sdiff.mp hvW).2
    by_contra hn
    have ht (b : Block) (hb : b ∈ inc L v) :
        (b \ H).card - 1 = 2 * (((b \ H).card - 1) / 2) := by
      obtain ⟨hbL,hvb⟩ := mem_filter.mp hb
      have h2 := Frame.size h b hbL
      have h4 := Frame.size_le h b hbL
      have hpos := card_pos.mpr (show (b \ H).Nonempty from ⟨v,mem_sdiff.mpr ⟨hvb,hvH⟩⟩)
      have hpart := pieces H b
      rcases (show b.card = 2 ∨ b.card = 3 ∨ b.card = 4 by omega) with hc | hc | hc
      · have hhit : (b ∩ H).card ≠ 0 := by
          intro hh
          exact hn (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨hbL,hc⟩,hh⟩,hvb⟩)
        omega
      · have := htri b hbL hc
        omega
      · have := hquad b hbL hc (fun eq => hvA (eq ▸ hvb))
        omega
    have hx := low_exact h hvH
    rw [hW,sum_congr rfl ht,← mul_sum] at hx
    omega
  have hbound := (card_le_card hEach).trans (card_biUnion_le (s := P) (t := id))
  have hsum (b : Block) (hb : b ∈ P) : (id b).card = 2 :=
    (mem_filter.mp (mem_filter.mp hb).1).2
  rw [hcard,sum_congr rfl hsum,sum_const,smul_eq_mul] at hbound
  change P.card ≤ 1 at hp
  omega

set_option maxHeartbeats 1000000 in
private theorem impossible {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4) (he : (E2 L).card = 27)
    (hq : (E19FourHighProfiles.quads L).card = 5) (hk : (L3 L).card = 8)
    (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v) : False := by
  let H := highPoints S
  let Q := E19FourHighProfiles.quads L
  let K := L3 L
  let T := K \ Q
  let Z := Q.filter fun b => (b ∩ H).card = 0
  let N := Q \ Z
  let J := N.filter fun b => (b ∩ H).card = 1
  let T₀ := T.filter fun b => (b ∩ H).card = 0
  let m := ∑ b ∈ Q, (b ∩ H).card
  have hW : (univ \ H : Block).card = 8 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hH]
  have hQL : Q ⊆ L := filter_subset _ _
  have hQ4 (b : Block) (hb : b ∈ Q) : b.card = 4 := (mem_filter.mp hb).2
  have hQK : Q ⊆ K := by
    intro b hb
    exact mem_filter.mpr ⟨hQL hb,by have := hQ4 b hb; omega⟩
  have hTL : T ⊆ L := sdiff_subset.trans (filter_subset _ _)
  have hT3 (b : Block) (hb : b ∈ T) : b.card = 3 := by
    obtain ⟨hbK,hbQ⟩ := mem_sdiff.mp hb
    have hbL := hTL hb
    have hlo : 3 ≤ b.card := (mem_filter.mp hbK).2
    have hhi := Frame.size_le h b hbL
    have hn : b.card ≠ 4 := fun eq => hbQ (mem_filter.mpr ⟨hbL,eq⟩)
    omega
  have ht : T.card = 3 := by
    change (K \ Q).card = 3
    rw [card_sdiff_of_subset hQK,hk,hq]
  have hh (v : Fin 12) (hv : v ∈ H) := high_budget h hc (h9 v hv)
  have hm : (∑ v ∈ H, deg Q v) = m := E19FourHighQuad.incident_sum Q H
  have hm4 : m ≤ 4 := by
    rw [← hm]
    calc
      _ ≤ ∑ _v ∈ H, (1 : ℕ) := sum_le_sum fun v hv => (hh v hv).2.1
      _ = 4 := by rw [sum_const,smul_eq_mul,mul_one,hH]
  have hnpos (b : Block) (hb : b ∈ N) : 1 ≤ (b ∩ H).card := by
    have hx := mem_sdiff.mp hb
    by_contra! hh
    exact hx.2 (mem_filter.mpr ⟨hx.1,by omega⟩)
  have hNJ := singleton_hits N (show N ⊆ Q from sdiff_subset) hnpos
  change N.card + (N \ J).card ≤ m at hNJ
  have hn := card_sdiff_of_subset (show Z ⊆ Q from filter_subset _ _)
  change N.card = Q.card - Z.card at hn
  rw [hq] at hn
  have hj := card_sdiff_of_subset (show J ⊆ N from filter_subset _ _)
  have hzcap : Z.card ≤ 5 := (card_le_card (filter_subset _ _ : Z ⊆ Q)).trans_eq hq
  have hTlow : T₀.card + 2 * (4 - m) ≥ 3 := by
    have hterm (v : Fin 12) (hv : v ∈ H) :
        deg T v + 2 * deg Q v ≤ 2 := by
      have hb := (hh v hv).1
      change deg L v + deg (L3 L) v + deg Q v = 11 at hb
      have hm : deg S v ≤ deg L v :=
        card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
      have hd : deg T v + deg Q v = deg (L3 L) v := by
        have hs : inc Q v ⊆ inc K v := filter_subset_filter _ hQK
        have hi : inc T v = inc K v \ inc Q v := by
          ext b
          simp only [inc,mem_filter,mem_sdiff,T]
          tauto
        change (inc T v).card + (inc Q v).card = (inc K v).card
        rw [hi,card_sdiff_of_subset hs]
        exact Nat.sub_add_cancel (card_le_card hs)
      have := h9 v hv
      omega
    have hs := sum_le_sum hterm
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hm] at hs
    rw [show H.card = 4 from hH] at hs
    rw [E19FourHighQuad.incident_sum] at hs
    have hl (b : Block) (_ : b ∈ T) :
        (1 : ℕ) ≤ (b ∩ H).card + (if (b ∩ H).card = 0 then 1 else 0) := by
      split_ifs <;> omega
    have hl' := sum_le_sum hl
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,Nat.cast_id,ht] at hl'
    change 3 ≤ _ + T₀.card at hl'
    omega
  have hz : 1 ≤ Z.card := by omega
  by_cases hz2 : 2 ≤ Z.card
  · obtain ⟨A,hA,B,hB,hAB⟩ := one_lt_card.mp (show 1 < Z.card by omega)
    obtain ⟨hA,ha0⟩ := mem_filter.mp hA
    obtain ⟨hB,hb0⟩ := mem_filter.mp hB
    have ⟨hrest,hlim⟩ := two_empty_quads h hQL
      (show N ⊆ Q from sdiff_subset) (show J ⊆ N from filter_subset _ _)
      ((show T₀ ⊆ T from filter_subset _ _).trans hTL) hQ4
      (fun b hb => (mem_filter.mp hb).2)
      (fun b hb => hT3 b (mem_filter.mp hb).1)
      (fun b hb => (mem_filter.mp hb).2) hW hA hB hAB ha0 hb0
    have hsub : Z ⊆ {A,B} := fun b hb =>
      mem_insert.mpr ((hrest b (mem_filter.mp hb).1 (mem_filter.mp hb).2).imp id mem_singleton.mpr)
    have hcard := card_le_card hsub
    rw [card_pair hAB] at hcard
    omega
  · have hz1 : Z.card = 1 := by omega
    obtain ⟨A,hA⟩ := card_eq_one.mp hz1
    have haZ : A ∈ Z := hA.symm ▸ mem_singleton_self _
    have h4 := hQ4 A (mem_filter.mp haZ).1
    have ha0 : (A ∩ H).card = 0 := (mem_filter.mp haZ).2
    have hd (v : Fin 12) (hv : v ∈ H) : deg (E2 L) v = 8 := by
      apply (hh v hv).2.2
      have hs := sum_erase_add H (deg Q) hv
      have hr : (∑ w ∈ H.erase v, deg Q w) ≤ 3 := by
        calc
          _ ≤ ∑ _w ∈ H.erase v, (1 : ℕ) :=
            sum_le_sum fun w hw => (hh w (mem_of_mem_erase hw)).2.1
          _ = 3 := by rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hv,hH]
      have hvQ := (hh v hv).2.1
      change deg Q v ≤ 1 at hvQ
      change deg Q v = 1
      omega
    have hquad (b : Block) (hb : b ∈ L) (hb4 : b.card = 4) (hnA : b ≠ A) :
        (b ∩ H).card = 1 := by
      have hbQ : b ∈ Q := mem_filter.mpr ⟨hb,hb4⟩
      have hbZ : b ∉ Z := by simpa [hA] using hnA
      have hbN : b ∈ N := mem_sdiff.mpr ⟨hbQ,hbZ⟩
      by_contra hne
      have hs : b ∈ N \ J := mem_sdiff.mpr ⟨hbN,fun hj => hne (mem_filter.mp hj).2⟩
      have := card_pos.mpr (show (N \ J).Nonempty from ⟨b,hs⟩)
      omega
    have htri (b : Block) (hb : b ∈ L) (hb3 : b.card = 3) : (b ∩ H).card = 0 := by
      have hbT : b ∈ T := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb,by omega⟩,
        fun hq => by have := hQ4 b hq; omega⟩
      have hmono := card_le_card (show T₀ ⊆ T from filter_subset _ _)
      have heq : T₀ = T := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hb0 : b ∈ T₀ := heq.symm ▸ hbT
      exact (mem_filter.mp hb0).2
    exact parity h H A hW h4 ha0 hquad htri (one_low_pair H hH he hd)

end E19FiveQuads

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro L S h he hq hk _ h9 _
  obtain ⟨hf,hc,hh,_,_,_,_⟩ := h
  exact E19FiveQuads.impossible hf hc hh he hq hk h9
