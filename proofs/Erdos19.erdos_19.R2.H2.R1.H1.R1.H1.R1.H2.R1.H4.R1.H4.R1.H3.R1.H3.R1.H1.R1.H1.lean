import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-! Tutte classification for paired six-colorings of linear triple packings K on Fin 12
with K.card ≤ 12 and full support when K.card = 12:
either K admits a paired 6-coloring, or K contains a Fano plane, or K has 9 points of
triple degree ≥ 3, or |K| = 12 with a triple meeting all 11 others. -/

namespace E19SixPalette

open Finset
open scoped Classical

private abbrev V := Fin 12
private abbrev Block := Finset V
private abbrev Space := Finset Block

private abbrev Linear (K : Space) :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1

def FanoIn (K : Space) : Prop :=
  ∃ F ⊆ K, F.card = 7 ∧ (F.biUnion id).card = 7 ∧ ∀ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card = 3

def NineHighTd (K : Space) : Prop :=
  ∃ H ⊆ K, (K \ H).card ≤ 2 ∧ (H.biUnion id).card = 9 ∧ ∀ v ∈ H.biUnion id, 3 ≤ (H.filter (v ∈ ·)).card

def OneEleven (K : Space) : Prop :=
  K.card = 12 ∧ ∃ t ∈ K, ∀ u ∈ K.erase t, (t ∩ u).Nonempty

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

private lemma k22_card_le4 {H Q : Space} (hQH : Q ⊆ H) (hlin : Linear H)
    {A B : Block} (hA : A.card ≤ 2) (hB : B.card ≤ 2) (hAB : Disjoint A B)
    (hmA : ∀ t ∈ Q, (t ∩ A).Nonempty) (hmB : ∀ t ∈ Q, (t ∩ B).Nonempty) :
    Q.card ≤ 4 := by
  choose fA hfA using fun t : ↑Q => hmA t.1 t.2
  choose fB hfB using fun t : ↑Q => hmB t.1 t.2
  let f : ↑Q → ↑(A ×ˢ B) := fun t => ⟨(fA t, fB t), mem_product.mpr ⟨(mem_inter.mp (hfA t)).2, (mem_inter.mp (hfB t)).2⟩⟩
  have hinj : Function.Injective f := by
    intro t1 t2 heq
    apply Subtype.ext
    have hval := congrArg Subtype.val heq
    have ha : fA t1 = fA t2 := congrArg Prod.fst hval
    have hb : fB t1 = fB t2 := congrArg Prod.snd hval
    have hne : fA t1 ≠ fB t1 := fun h =>
      disjoint_left.mp hAB (mem_inter.mp (hfA t1)).2 (h ▸ (mem_inter.mp (hfB t1)).2)
    by_contra h12
    have hsub : ({fA t1, fB t1} : Block) ⊆ t1.1 ∩ t2.1 := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_inter.mp (hfA t1)).1, ha ▸ (mem_inter.mp (hfA t2)).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp (hfB t1)).1, hb ▸ (mem_inter.mp (hfB t2)).1⟩
    have hc := (card_le_card hsub).trans (hlin t1.1 (hQH t1.2) t2.1 (hQH t2.2) h12)
    rw [card_pair hne] at hc; omega
  have hle : Q.card ≤ (A ×ˢ B).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  rw [card_product] at hle
  nlinarith

private lemma k2_vertex_deg_le2 {H Q : Space} (hQH : Q ⊆ H) (hlin : Linear H)
    {w : V} {A : Block} (hA : A.card ≤ 2) (hwA : w ∉ A)
    (hwQ : ∀ t ∈ Q, w ∈ t) (hmA : ∀ t ∈ Q, (t ∩ A).Nonempty) :
    Q.card ≤ 2 := by
  choose fA hfA using fun t : ↑Q => hmA t.1 t.2
  let f : ↑Q → ↑A := fun t => ⟨fA t, (mem_inter.mp (hfA t)).2⟩
  have hinj : Function.Injective f := by
    intro t1 t2 heq
    apply Subtype.ext
    have ha : fA t1 = fA t2 := congrArg Subtype.val heq
    have hne : w ≠ fA t1 := fun h => hwA (h ▸ (mem_inter.mp (hfA t1)).2)
    by_contra h12
    have hsub : ({w, fA t1} : Block) ⊆ t1.1 ∩ t2.1 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨hwQ t1.1 t1.2, hwQ t2.1 t2.2⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp (hfA t1)).1, ha ▸ (mem_inter.mp (hfA t2)).1⟩
    have hc := (card_le_card hsub).trans (hlin t1.1 (hQH t1.2) t2.1 (hQH t2.2) h12)
    rw [card_pair hne] at hc; omega
  have hle : Q.card ≤ A.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  omega

/-- Key K_{2,2,2} cross-pair budget: if Q and R are disjoint subsets of linear H,
A, B, C are pairwise disjoint 2-sets, every t ∈ Q meets all three of A, B, C,
and every u ∈ R meets at least two of A, B, C, then 3 * |Q| + |R| ≤ 12. -/
private lemma k222_pair_budget {H Q R : Space} (hQH : Q ⊆ H) (hRH : R ⊆ H) (hQR : Disjoint Q R)
    (hlin : Linear H) {A B C : Block} (hA : A.card = 2) (hB : B.card = 2) (hC : C.card = 2)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hQ : ∀ t ∈ Q, (t ∩ A).Nonempty ∧ (t ∩ B).Nonempty ∧ (t ∩ C).Nonempty)
    (hR : ∀ u ∈ R, ((u ∩ A).Nonempty ∧ (u ∩ B).Nonempty) ∨
                   ((u ∩ A).Nonempty ∧ (u ∩ C).Nonempty) ∨
                   ((u ∩ B).Nonempty ∧ (u ∩ C).Nonempty)) :
    3 * Q.card + R.card ≤ 12 := by
  let U6 : Block := A ∪ B ∪ C
  let cross : Space := (U6.powersetCard 2).filter fun e => ¬ (e ⊆ A) ∧ ¬ (e ⊆ B) ∧ ¬ (e ⊆ C)
  have hU6 : U6.card = 6 := by
    dsimp [U6]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAC, hBC⟩), card_union_of_disjoint hAB, hA, hB, hC]
  have hcross_card : cross.card = 12 := by
    have hsub3 : ({A, B, C} : Space) ⊆ U6.powersetCard 2 := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_powersetCard, U6]
      refine ⟨⟨subset_union_left.trans subset_union_left, hA⟩,
              ⟨subset_union_right.trans subset_union_left, hB⟩,
              ⟨subset_union_right, hC⟩⟩
    have hABne : A ≠ B := fun h => by
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < A.card)
      exact disjoint_left.mp hAB hx (h ▸ hx)
    have hACne : A ≠ C := fun h => by
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < A.card)
      exact disjoint_left.mp hAC hx (h ▸ hx)
    have hBCne : B ≠ C := fun h => by
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < B.card)
      exact disjoint_left.mp hBC hx (h ▸ hx)
    have heq : cross = U6.powersetCard 2 \ {A, B, C} := by
      ext e
      simp only [cross, mem_filter, mem_sdiff, mem_powersetCard, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨heU, he2⟩, h1, h2, h3⟩
        refine ⟨⟨heU, he2⟩, ?_⟩
        rintro (rfl | rfl | rfl)
        · exact h1 Subset.rfl
        · exact h2 Subset.rfl
        · exact h3 Subset.rfl
      · rintro ⟨⟨heU, he2⟩, hne⟩
        refine ⟨⟨heU, he2⟩, ?_, ?_, ?_⟩
        · intro h; exact hne (Or.inl (eq_of_subset_of_card_le h (by omega)))
        · intro h; exact hne (Or.inr (Or.inl (eq_of_subset_of_card_le h (by omega))))
        · intro h; exact hne (Or.inr (Or.inr (eq_of_subset_of_card_le h (by omega))))
    rw [heq, card_sdiff_of_subset hsub3, card_powersetCard, hU6,
        card_insert_of_notMem (by simp [hABne, hACne]), card_pair hBCne]
    decide
  let pairsOf (t : Block) : Space := t.powersetCard 2 ∩ cross
  have hdisj : ((Q ∪ R : Space) : Set Block).PairwiseDisjoint pairsOf := by
    intro t1 ht1 t2 ht2 h12
    rw [Function.onFun, disjoint_left]
    intro e he1 he2
    have h1 := mem_powersetCard.mp (mem_inter.mp he1).1
    have h2 := mem_powersetCard.mp (mem_inter.mp he2).1
    have ht1H : t1 ∈ H := (mem_union.mp ht1).elim (fun h => hQH h) (fun h => hRH h)
    have ht2H : t2 ∈ H := (mem_union.mp ht2).elim (fun h => hQH h) (fun h => hRH h)
    have hc := (card_le_card (subset_inter h1.1 h2.1)).trans (hlin t1 ht1H t2 ht2H h12)
    omega
  have hpair_cross {x y : V} {X Y : Block} (hx : x ∈ X) (hy : y ∈ Y)
      (hX : X = A ∨ X = B ∨ X = C) (hY : Y = A ∨ Y = B ∨ Y = C) (hXY : Disjoint X Y) :
      ({x, y} : Block) ∈ cross := by
    have hxy : x ≠ y := fun h => disjoint_left.mp hXY hx (h ▸ hy)
    have hxU : x ∈ U6 := by
      rcases hX with rfl | rfl | rfl <;> simp [U6, hx]
    have hyU : y ∈ U6 := by
      rcases hY with rfl | rfl | rfl <;> simp [U6, hy]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hxU, hyU], card_pair hxy⟩, ?_, ?_, ?_⟩
    · intro hsub
      rcases hX with rfl | rfl | rfl
      · rcases hY with rfl | rfl | rfl
        · exact disjoint_left.mp hXY hx hx
        · exact disjoint_left.mp hAB (hsub (by simp)) hy
        · exact disjoint_left.mp hAC (hsub (by simp)) hy
      · exact disjoint_left.mp hAB (hsub (by simp)) hx
      · exact disjoint_left.mp hAC (hsub (by simp)) hx
    · intro hsub
      rcases hX with rfl | rfl | rfl
      · exact disjoint_left.mp hAB hx (hsub (by simp))
      · rcases hY with rfl | rfl | rfl
        · exact disjoint_left.mp hAB hy (hsub (by simp))
        · exact disjoint_left.mp hXY hx hx
        · exact disjoint_left.mp hBC (hsub (by simp)) hy
      · exact disjoint_left.mp hBC (hsub (by simp)) hx
    · intro hsub
      rcases hX with rfl | rfl | rfl
      · exact disjoint_left.mp hAC hx (hsub (by simp))
      · exact disjoint_left.mp hBC hx (hsub (by simp))
      · rcases hY with rfl | rfl | rfl
        · exact disjoint_left.mp hAC hy (hsub (by simp))
        · exact disjoint_left.mp hBC hy (hsub (by simp))
        · exact disjoint_left.mp hXY hx hx
  have hQ3 (t : Block) (ht : t ∈ Q) : 3 ≤ (pairsOf t).card := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hQ t ht
    have ha' := mem_inter.mp ha; have hb' := mem_inter.mp hb; have hc' := mem_inter.mp hc
    have hab : a ≠ b := fun h => disjoint_left.mp hAB ha'.2 (h ▸ hb'.2)
    have hac : a ≠ c := fun h => disjoint_left.mp hAC ha'.2 (h ▸ hc'.2)
    have hbc : b ≠ c := fun h => disjoint_left.mp hBC hb'.2 (h ▸ hc'.2)
    have e1 : ({a, b} : Block) ∈ pairsOf t :=
      mem_inter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff, ha'.1, hb'.1], card_pair hab⟩,
        hpair_cross ha'.2 hb'.2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hAB⟩
    have e2 : ({a, c} : Block) ∈ pairsOf t :=
      mem_inter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff, ha'.1, hc'.1], card_pair hac⟩,
        hpair_cross ha'.2 hc'.2 (Or.inl rfl) (Or.inr (Or.inr rfl)) hAC⟩
    have e3 : ({b, c} : Block) ∈ pairsOf t :=
      mem_inter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hb'.1, hc'.1], card_pair hbc⟩,
        hpair_cross hb'.2 hc'.2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hBC⟩
    have hne12 : ({a, b} : Block) ≠ {a, c} := fun h => by
      have : b ∈ ({a, c} : Block) := by rw [← h]; simp
      simp [hab.symm, hbc] at this
    have hne13 : ({a, b} : Block) ≠ {b, c} := fun h => by
      have : a ∈ ({b, c} : Block) := by rw [← h]; simp
      simp [hab, hac] at this
    have hne23 : ({a, c} : Block) ≠ {b, c} := fun h => by
      have : a ∈ ({b, c} : Block) := by rw [← h]; simp
      simp [hab, hac] at this
    have hsub : ({{a, b}, {a, c}, {b, c}} : Space) ⊆ pairsOf t := by
      simp [insert_subset_iff, e1, e2, e3]
    have h := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23] at h
    exact h
  have hR1 (u : Block) (hu : u ∈ R) : 1 ≤ (pairsOf u).card := by
    rcases hR u hu with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ | ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
    · have ha' := mem_inter.mp ha; have hb' := mem_inter.mp hb
      have hab : a ≠ b := fun h => disjoint_left.mp hAB ha'.2 (h ▸ hb'.2)
      exact card_pos.mpr ⟨{a, b}, mem_inter.mpr
        ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff, ha'.1, hb'.1], card_pair hab⟩,
         hpair_cross ha'.2 hb'.2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hAB⟩⟩
    · have ha' := mem_inter.mp ha; have hc' := mem_inter.mp hc
      have hac : a ≠ c := fun h => disjoint_left.mp hAC ha'.2 (h ▸ hc'.2)
      exact card_pos.mpr ⟨{a, c}, mem_inter.mpr
        ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff, ha'.1, hc'.1], card_pair hac⟩,
         hpair_cross ha'.2 hc'.2 (Or.inl rfl) (Or.inr (Or.inr rfl)) hAC⟩⟩
    · have hb' := mem_inter.mp hb; have hc' := mem_inter.mp hc
      have hbc : b ≠ c := fun h => disjoint_left.mp hBC hb'.2 (h ▸ hc'.2)
      exact card_pos.mpr ⟨{b, c}, mem_inter.mpr
        ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hb'.1, hc'.1], card_pair hbc⟩,
         hpair_cross hb'.2 hc'.2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hBC⟩⟩
  have hsub : (Q ∪ R).biUnion pairsOf ⊆ cross := by
    intro e he; obtain ⟨_, _, he'⟩ := mem_biUnion.mp he; exact (mem_inter.mp he').2
  have htot := card_le_card hsub
  rw [card_biUnion hdisj, sum_union hQR, hcross_card] at htot
  have hsumQ : 3 * Q.card ≤ ∑ t ∈ Q, (pairsOf t).card := by
    calc 3 * Q.card = ∑ _t ∈ Q, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ Q, (pairsOf t).card := sum_le_sum hQ3
  have hsumR : R.card ≤ ∑ u ∈ R, (pairsOf u).card := by
    calc R.card = ∑ _u ∈ R, 1 := by simp
      _ ≤ ∑ u ∈ R, (pairsOf u).card := sum_le_sum hR1
  omega

set_option maxHeartbeats 1600000 in
/-- Complete classification of Tutte-6 violators `H ⊆ K` (`|K| ≤ 12`, full support if `|K| = 12`). -/
private lemma classify_tutte6_violator (K H : Space) (hHK : H ⊆ K) (hK : K.card ≤ 12)
    (hfull : K.card = 12 → (K.biUnion id).card = 12)
    (h3 : ∀ a ∈ K, a.card = 3) (hlin : Linear K)
    (hviol : 14 ≤ H.card + (disjGraph H).oddComponents.ncard) :
    FanoIn K ∨ NineHighTd K ∨ OneEleven K := by
  have hH3 : ∀ a ∈ H, a.card = 3 := fun a ha => h3 a (hHK ha)
  have hHlin : Linear H := fun a ha b hb => hlin a (hHK ha) b (hHK hb)
  have hH12 : H.card ≤ 12 := (card_le_card hHK).trans hK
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
  have hcFin_pos : ∀ C : Comp, 0 < (cFin C).card := fun C => by
    obtain ⟨x, hx⟩ := C.nonempty_supp
    exact card_pos.mpr ⟨x.1, mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩⟩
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
  have hsum_cFin : ∑ C : Comp, (cFin C).card = H.card := by
    simpa only [hcFin_card] using hcard_split
  let oddComps := Finset.univ.filter fun C : Comp => Odd (cFin C).card
  have hodd_card : oddComps.card = G.oddComponents.ncard := by
    have hset : G.oddComponents = (oddComps : Set Comp) := by
      ext C
      simp only [oddComps, SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcFin_card]
    rw [hset, Set.ncard_coe_finset]
  have hviol' : 14 ≤ H.card + oddComps.card := by rwa [hodd_card]
  have hodd_le_H : oddComps.card ≤ H.card := by
    rw [← hsum_cFin]
    calc oddComps.card = ∑ _C ∈ oddComps, 1 := by simp
      _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum fun C _ => hcFin_pos C
      _ ≤ ∑ C : Comp, (cFin C).card :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have hH_ge7 : 7 ≤ H.card := by omega
  have hdeg5 (v : V) : (H.filter fun b => v ∈ b).card ≤ 5 := by
    have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (hH3 a ha).ge) hHlin v
    change (H.filter fun b => v ∈ b).card * 2 ≤ 11 at this
    omega
  have hdeg_on_sub (U : Block) (hHU : ∀ a ∈ H, a ⊆ U) (v : V) (hv : v ∈ U) :
      2 * (H.filter fun b => v ∈ b).card ≤ U.card - 1 := by
    let st := H.filter fun b => v ∈ b
    have hdisj : (st : Set Block).PairwiseDisjoint fun a => a.erase v := by
      intro a ha b hb hab
      rw [Function.onFun, disjoint_left]; intro x hxa hxb
      have hxa' := mem_erase.mp hxa; have hxb' := mem_erase.mp hxb
      have hsub : ({v, x} : Block) ⊆ a ∩ b := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨hxa'.2, hxb'.2⟩
      have hc := (card_le_card hsub).trans (hHlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
      rw [card_pair hxa'.1.symm] at hc; omega
    have hsub : st.biUnion (fun a => a.erase v) ⊆ U.erase v := by
      intro x hx; obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, hHU a (mem_filter.mp ha).1 (mem_erase.mp hxa).2⟩
    have h := card_le_card hsub
    rw [card_biUnion hdisj, card_erase_of_mem hv] at h
    have h2 : ∑ a ∈ st, (a.erase v).card = 2 * st.card := by
      calc ∑ a ∈ st, (a.erase v).card
          = ∑ _a ∈ st, 2 := sum_congr rfl fun a ha => by
              rw [card_erase_of_mem (mem_filter.mp ha).2, hH3 a (mem_filter.mp ha).1]
        _ = 2 * st.card := by rw [sum_const, smul_eq_mul, mul_comm]
    change 2 * st.card ≤ U.card - 1
    omega
  -- Case 1: max degree in H is ≤ 3 → FanoIn K!
  by_cases hdeg3 : ∀ v : V, (H.filter fun b => v ∈ b).card ≤ 3
  · left
    -- For every C, every b ∈ cFin C meets all of H \ cFin C, so |H \ cFin C| ≤ 6!
    have hcomp_ge (C : Comp) : H.card - (cFin C).card ≤ 6 := by
      obtain ⟨b, hb⟩ := card_pos.mp (hcFin_pos C)
      have hbH := hcFin_sub C hb
      have hsub : H \ cFin C ⊆ (H.erase b).filter fun a => (b ∩ a).Nonempty := by
        intro a ha
        obtain ⟨haH, haC⟩ := mem_sdiff.mp ha
        let A : ↑H := ⟨a, haH⟩
        have haM : a ∈ cFin (G.connectedComponentMk A) :=
          mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hne : C ≠ G.connectedComponentMk A := fun h => haC (h.symm ▸ haM)
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => haC (h.symm ▸ hb), haH⟩,
          hcFin_meet C _ hne b hb a haM⟩
      have hcount := E19H4R1Analytic.block_inter_deg_eq hHlin hbH
      have hsum6 : ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) ≤ 6 := by
        calc _ ≤ ∑ _v ∈ b, 2 := sum_le_sum fun v _ => by have := hdeg3 v; omega
          _ = 6 := by simp [hH3 b hbH]
      have h := (card_le_card hsub).trans (le_of_eq hcount)
      rw [card_sdiff_of_subset (hcFin_sub C)] at h
      exact h.trans hsum6
    -- Must have H.card = 7 and oddComps.card = 7!
    have hH7 : H.card = 7 := by
      by_contra hne7
      have hge8 : 8 ≤ H.card := by omega
      have hall_ge : ∀ C ∈ oddComps, H.card - 6 ≤ (cFin C).card := fun C _ => by have := hcomp_ge C; omega
      have hodd_ge3 : ∀ C ∈ oddComps, 3 ≤ (cFin C).card := fun C hC => by
        have h1 := hall_ge C hC
        have ho := (mem_filter.mp hC).2
        obtain ⟨m, hm⟩ := ho
        omega
      have h3q : 3 * oddComps.card ≤ H.card := by
        calc 3 * oddComps.card = ∑ _C ∈ oddComps, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum hodd_ge3
          _ ≤ ∑ C : Comp, (cFin C).card :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          _ = H.card := hsum_cFin
      by_cases hH11 : H.card = 11
      · have hodd_ge5 : ∀ C ∈ oddComps, 5 ≤ (cFin C).card := fun C hC => by
          have := hall_ge C hC; omega
        have h5q : 5 * oddComps.card ≤ H.card := by
          calc 5 * oddComps.card = ∑ _C ∈ oddComps, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum hodd_ge5
            _ ≤ ∑ C : Comp, (cFin C).card :=
                sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
            _ = H.card := hsum_cFin
        omega
      · by_cases hH12' : H.card = 12
        · have hodd_ge7 : ∀ C ∈ oddComps, 7 ≤ (cFin C).card := fun C hC => by
            have := hall_ge C hC
            obtain ⟨m, hm⟩ := (mem_filter.mp hC).2
            omega
          have h7q : 7 * oddComps.card ≤ H.card := by
            calc 7 * oddComps.card = ∑ _C ∈ oddComps, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum hodd_ge7
              _ ≤ ∑ C : Comp, (cFin C).card :=
                  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
              _ = H.card := hsum_cFin
          omega
        · omega
    -- Now H.card = 7 and oddComps.card = 7 → every component has size 1!
    have hq7 : oddComps.card = 7 := by omega
    have hall1 : ∀ C : Comp, (cFin C).card = 1 := by
      have hge : oddComps.card ≤ ∑ C : Comp, (cFin C).card := by
        calc oddComps.card = ∑ _C ∈ oddComps, 1 := by simp
          _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum fun C _ => hcFin_pos C
          _ ≤ ∑ C : Comp, (cFin C).card :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      have hall_odd : oddComps = univ := by
        by_contra hne
        obtain ⟨C0, _, hC0⟩ := exists_mem_notMem_of_card_lt_card (s := oddComps) (t := univ)
          (lt_of_le_of_ne (card_le_univ _) (fun h => hne (eq_of_subset_of_card_le (subset_univ _) (by omega))))
        have hsum_gt : oddComps.card + 1 ≤ ∑ C : Comp, (cFin C).card := by
          have := sum_sdiff (subset_univ oddComps) (f := fun C => (cFin C).card)
          have h1 : oddComps.card ≤ ∑ C ∈ oddComps, (cFin C).card := by
            calc oddComps.card = ∑ _C ∈ oddComps, 1 := by simp
              _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum fun C _ => hcFin_pos C
          have h2 : 1 ≤ ∑ C ∈ univ \ oddComps, (cFin C).card := by
            have hC0' : C0 ∈ univ \ oddComps := mem_sdiff.mpr ⟨mem_univ _, hC0⟩
            exact (Nat.succ_le_of_lt (hcFin_pos C0)).trans
              (single_le_sum (f := fun C => (cFin C).card) (fun _ _ => Nat.zero_le _) hC0')
          omega
        omega
      intro C
      by_contra hne1
      have hge2 : 2 ≤ (cFin C).card := by have := hcFin_pos C; omega
      have hsum_gt : 8 ≤ ∑ D : Comp, (cFin D).card := by
        rw [← add_sum_erase univ (fun D => (cFin D).card) (mem_univ C)]
        have hrest : 6 ≤ ∑ D ∈ univ.erase C, (cFin D).card := by
          calc 6 = (univ.erase C).card := by
                  rw [card_erase_of_mem (mem_univ C), card_univ]
                  have : Fintype.card Comp = 7 := by rw [← card_univ, ← hall_odd]; exact hq7
                  omega
            _ = ∑ _D ∈ univ.erase C, 1 := by simp
            _ ≤ ∑ D ∈ univ.erase C, (cFin D).card := sum_le_sum fun D _ => hcFin_pos D
        omega
      omega
    -- Every v ∈ H.biUnion id has td H v = 3!
    have htd3_all : ∀ v ∈ H.biUnion id, (H.filter (v ∈ ·)).card = 3 := by
      intro v hv
      obtain ⟨b, hbH, hvb⟩ := mem_biUnion.mp hv
      dsimp only [id] at hvb
      let C := G.connectedComponentMk ⟨b, hbH⟩
      have hbC : b ∈ cFin C := mem_image.mpr ⟨⟨b, hbH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hCeq : cFin C = {b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hbC) (by rw [hall1 C, card_singleton])).symm
      have hmeet : ∀ a ∈ H.erase b, (b ∩ a).Nonempty := by
        intro a ha
        let A : ↑H := ⟨a, (mem_erase.mp ha).2⟩
        have haM : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hne : C ≠ G.connectedComponentMk A := fun h => by
          rw [← h, hCeq] at haM; exact (mem_erase.mp ha).1 (mem_singleton.mp haM)
        exact hcFin_meet C _ hne b hbC a haM
      have hcount := E19H4R1Analytic.block_inter_deg_eq hHlin hbH
      rw [filter_true_of_mem hmeet, card_erase_of_mem hbH, hH7] at hcount
      have hvle := hdeg3 v
      by_contra hne3
      have hlt3 : (H.filter fun a => v ∈ a).card ≤ 2 := by
        change (H.filter (v ∈ ·)).card ≤ 2; omega
      rw [← add_sum_erase b _ hvb] at hcount
      have hrest : ∑ w ∈ b.erase v, ((H.filter fun a => w ∈ a).card - 1) ≤ 4 := by
        calc _ ≤ ∑ _w ∈ b.erase v, 2 := sum_le_sum fun w _ => by have := hdeg3 w; omega
          _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvb, hH3 b hbH]
      have hcount' : 6 = (H.filter fun a => v ∈ a).card - 1 + ∑ w ∈ b.erase v, ((H.filter fun a => w ∈ a).card - 1) := hcount
      omega
    have hV7 : (H.biUnion id).card = 7 := by
      have hsum : ∑ v ∈ H.biUnion id, (H.filter (v ∈ ·)).card = 3 * H.card := by
        have h1 : ∑ v ∈ H.biUnion id, (H.filter (v ∈ ·)).card = ∑ a ∈ H, ((H.biUnion id).filter (· ∈ a)).card := by
          simp only [card_filter]; rw [Finset.sum_comm]
        rw [h1]
        calc ∑ a ∈ H, ((H.biUnion id).filter (· ∈ a)).card
            = ∑ _a ∈ H, 3 := sum_congr rfl fun a ha => by
                have : (H.biUnion id).filter (· ∈ a) = a := by
                  ext x; simp only [mem_filter, mem_biUnion, id]
                  exact ⟨fun h => h.2, fun hx => ⟨⟨a, ha, hx⟩, hx⟩⟩
                rw [this, hH3 a ha]
          _ = 3 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h3v : ∑ v ∈ H.biUnion id, (H.filter (v ∈ ·)).card = 3 * (H.biUnion id).card := by
        calc _ = ∑ _v ∈ H.biUnion id, 3 := sum_congr rfl htd3_all
          _ = 3 * (H.biUnion id).card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    exact ⟨H, hHK, hH7, hV7, htd3_all⟩
  -- Case 2: ∃ v with td H v ≥ 4!
  push Not at hdeg3
  obtain ⟨v, hv4⟩ := hdeg3
  let star := H.filter fun b => v ∈ b
  have hstar_ge4 : 4 ≤ star.card := hv4
  have hstar_le5 : star.card ≤ 5 := hdeg5 v
  -- Helper: star_meet_card: any B ∈ H with v ∉ B can meet at most |B ∩ S.biUnion id| ≤ 3 triples of S ⊆ star!
  have hstar_le (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) (S : Space) (hS : S ⊆ star)
      (hm : ∀ a ∈ S, (a ∩ B).Nonempty) : S.card ≤ (B ∩ S.biUnion id).card := by
    choose p hp using hm
    let f : ↑S → ↑(B ∩ S.biUnion id) := fun a => ⟨p a.1 a.2, mem_inter.mpr
      ⟨(mem_inter.mp (hp a.1 a.2)).2, mem_biUnion.mpr ⟨a.1, a.2, (mem_inter.mp (hp a.1 a.2)).1⟩⟩⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have heq := congrArg Subtype.val hab
      change p a.1 a.2 = p b.1 b.2 at heq
      have hva := (mem_filter.mp (hS a.2)).2
      have hvb := (mem_filter.mp (hS b.2)).2
      have hpa := mem_inter.mp (hp a.1 a.2)
      have hpb := mem_inter.mp (hp b.1 b.2)
      exact E19H4R1Analytic.pair_eq_block_of_lin hHlin (fun h : p a.1 a.2 = v => hvB (h ▸ hpa.2))
        (mem_filter.mp (hS a.2)).1 (mem_filter.mp (hS b.2)).1 hpa.1 hva (heq ▸ hpb.1) hvb
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  -- Every component C hits star!
  have hhit (C : Comp) : (star ∩ cFin C).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨B, hBC⟩ := card_pos.mp (hcFin_pos C)
    have hBH := hcFin_sub C hBC
    have hvB : v ∉ B := fun hv => by
      have : B ∈ star ∩ cFin C := mem_inter.mpr ⟨mem_filter.mpr ⟨hBH, hv⟩, hBC⟩
      rw [hne] at this; exact notMem_empty B this
    have hm (a : Block) (ha : a ∈ star) : (a ∩ B).Nonempty := by
      let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
      have haM : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hneC : G.connectedComponentMk A ≠ C := fun h => by
        have : a ∈ star ∩ cFin C := mem_inter.mpr ⟨ha, h ▸ haM⟩
        rw [hne] at this; exact notMem_empty a this
      exact hcFin_meet _ _ hneC a haM B hBC
    have hle := (hstar_le B hBH hvB star Subset.rfl hm).trans (card_le_card inter_subset_left)
    rw [hH3 B hBH] at hle
    omega
  -- Every component C with B ∈ cFin C \ star has |(star \ cFin C)| ≤ 3 (and if = 3, B ⊆ star.biUnion id)!
  have hB_out_star {C : Comp} {B : Block} (hBC : B ∈ cFin C) (hvB : v ∉ B) :
      (star \ cFin C).card ≤ 3 ∧ ((star \ cFin C).card = 3 → B ⊆ (star \ cFin C).biUnion id) := by
    have hBH := hcFin_sub C hBC
    have hm (a : Block) (ha : a ∈ star \ cFin C) : (a ∩ B).Nonempty := by
      obtain ⟨haS, haC⟩ := mem_sdiff.mp ha
      let A : ↑H := ⟨a, (mem_filter.mp haS).1⟩
      have haM : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      exact hcFin_meet _ _ (fun h : G.connectedComponentMk A = C => haC (h ▸ haM)) a haM B hBC
    have h1 := hstar_le B hBH hvB (star \ cFin C) sdiff_subset hm
    have h2 : (B ∩ (star \ cFin C).biUnion id).card ≤ 3 :=
      (card_le_card inter_subset_left).trans (le_of_eq (hH3 B hBH))
    refine ⟨h1.trans h2, fun h3eq => ?_⟩
    have heq : B ∩ (star \ cFin C).biUnion id = B :=
      eq_of_subset_of_card_le inter_subset_left (by rw [hH3 B hBH]; omega)
    intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
  -- Fintype.card Comp ≤ 4 (and oddComps.card ≤ 4)!
  have hcomp_le4 : Fintype.card Comp ≤ 4 := by
    by_contra! hgt4
    have hHge9 : 9 ≤ H.card := by
      have hqle5 : oddComps.card ≤ star.card := by
        have hcomp_le_star : Fintype.card Comp ≤ star.card := by
          choose f hf using fun C : Comp => hhit C
          have hinj : Function.Injective f := fun C1 C2 heq => by
            by_contra hne
            exact disjoint_left.mp (hcFin_disj C1 C2 hne) (mem_inter.mp (hf C1)).2 (heq ▸ (mem_inter.mp (hf C2)).2)
          have h := Fintype.card_le_of_injective (fun C : Comp => (⟨f C, (mem_inter.mp (hf C)).1⟩ : ↑star))
            (fun C1 C2 h => hinj (congrArg Subtype.val h))
          simpa only [Fintype.card_coe] using h
        have hqle : oddComps.card ≤ Fintype.card Comp := by rw [← card_univ]; exact card_le_univ _
        omega
      omega
    obtain ⟨B, hB⟩ := card_pos.mp (by
      have := card_sdiff_add_card_eq_card (show star ⊆ H from filter_subset _ _)
      omega : 0 < (H \ star).card)
    obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
    have hvB : v ∉ B := fun hv => hBn (mem_filter.mpr ⟨hBH, hv⟩)
    let C0 := G.connectedComponentMk ⟨B, hBH⟩
    have hBC0 : B ∈ cFin C0 := mem_image.mpr ⟨⟨B, hBH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    have hle3 := (hB_out_star hBC0 hvB).1
    -- Other components each contribute ≥ 1 element to star \ cFin C0!
    let other := (univ : Finset Comp).erase C0
    choose f hf using fun C : ↑other => hhit C.1
    have hf_in (C : ↑other) : f C ∈ star \ cFin C0 :=
      mem_sdiff.mpr ⟨(mem_inter.mp (hf C)).1,
        fun h0 => disjoint_left.mp (hcFin_disj C.1 C0 (mem_erase.mp C.2).1) (mem_inter.mp (hf C)).2 h0⟩
    have hinj : Function.Injective f := fun C1 C2 heq => Subtype.ext <| by
      by_contra hne
      exact disjoint_left.mp (hcFin_disj C1.1 C2.1 hne) (mem_inter.mp (hf C1)).2 (heq ▸ (mem_inter.mp (hf C2)).2)
    have hoth : other.card ≤ (star \ cFin C0).card := by
      have := Fintype.card_le_of_injective (fun C : ↑other => (⟨f C, hf_in C⟩ : ↑(star \ cFin C0)))
        (fun C1 C2 h => hinj (congrArg Subtype.val h))
      simpa only [Fintype.card_coe] using this
    rw [card_erase_of_mem (mem_univ C0), card_univ] at hoth
    change Fintype.card Comp - 1 ≤ (star \ cFin C0).card at hoth
    omega
  have hq_le4 : oddComps.card ≤ 4 := by
    have := card_le_univ oddComps; omega
  have hH_ge10 : 10 ≤ H.card := by omega
  -- Helper: star_erase_disj: distinct a, b ∈ star have disjoint (a.erase v) and (b.erase v), each of card 2!
  have hstar_er2 {a : Block} (ha : a ∈ star) : (a.erase v).card = 2 := by
    rw [card_erase_of_mem (mem_filter.mp ha).2, hH3 a (mem_filter.mp ha).1]
  have hstar_er_disj {a b : Block} (ha : a ∈ star) (hb : b ∈ star) (hab : a ≠ b) :
      Disjoint (a.erase v) (b.erase v) := by
    rw [disjoint_left]; intro x hxa hxb
    have hxv : x ≠ v := (mem_erase.mp hxa).1
    have hsub : ({v, x} : Block) ⊆ a ∩ b := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
    have hc := (card_le_card hsub).trans (hHlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
    rw [card_pair hxv.symm] at hc; omega
  have hstar_union_card : (star.biUnion id).card = 1 + 2 * star.card := by
    have heq : star.biUnion id = insert v (star.biUnion fun a => a.erase v) := by
      ext x; simp only [mem_biUnion, id, mem_insert, mem_erase]
      constructor
      · rintro ⟨a, ha, hxa⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨a, ha, hxv, hxa⟩
      · rintro (rfl | ⟨a, ha, _, hxa⟩)
        · obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < star.card)
          exact ⟨a, ha, (mem_filter.mp ha).2⟩
        · exact ⟨a, ha, hxa⟩
    have hvnot : v ∉ star.biUnion fun a => a.erase v := by simp
    have hdisj : (star : Set Block).PairwiseDisjoint fun a => a.erase v :=
      fun a ha b hb hab => hstar_er_disj ha hb hab
    rw [heq, card_insert_of_notMem hvnot, card_biUnion hdisj]
    calc ∑ a ∈ star, (a.erase v).card + 1
        = ∑ _a ∈ star, 2 + 1 := by congr 1; exact sum_congr rfl fun a ha => hstar_er2 ha
      _ = 1 + 2 * star.card := by rw [sum_const, smul_eq_mul]; omega
  -- Helper: if some C has |cFin C| = 1 and H.card = 12, then OneEleven K!
  have h_one_eleven_of_single (h12 : H.card = 12) (C : Comp) (hC1 : (cFin C).card = 1) : OneEleven K := by
    have hHKeq : H = K := eq_of_subset_of_card_le hHK (by omega)
    subst hHKeq
    obtain ⟨t, htC⟩ := card_pos.mp (by omega : 0 < (cFin C).card)
    have htH := hcFin_sub C htC
    have hCeq : cFin C = {t} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr htC) (by rw [hC1, card_singleton])).symm
    refine ⟨h12, t, htH, fun u hu => ?_⟩
    let U : ↑H := ⟨u, (mem_erase.mp hu).2⟩
    have huM : u ∈ cFin (G.connectedComponentMk U) := mem_image.mpr ⟨U, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    have hne : C ≠ G.connectedComponentMk U := fun h => by
      rw [← h, hCeq] at huM; exact (mem_erase.mp hu).1 (mem_singleton.mp huM)
    exact hcFin_meet C _ hne t htC u huM
  -- Helper: if every B ∈ H \ star lies in star.biUnion id AND star.card = 4, then H.biUnion id = star.biUnion id has card 9!
  -- And if H.card = 12, Fintype.card Comp = 4 is impossible by Core.full!
  -- Now split on Fintype.card Comp!
  have hcomp_ge2 : 2 ≤ Fintype.card Comp := by
    have hq_ge2 : 2 ≤ oddComps.card := by omega
    have := card_le_univ oddComps
    omega
  -- Also note: by E19SevenPalette, H.card + oddComps.card ≤ 14!
  -- Check each value of Fintype.card Comp ∈ {2, 3, 4}!
  by_cases hcomp4 : Fintype.card Comp = 4
  · -- Case Fintype.card Comp = 4: every B ∈ H \ star has (star \ cFin C).card ≥ 3!
    have hB_in_star (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) :
        (star \ cFin (G.connectedComponentMk ⟨B, hBH⟩)).card = 3 ∧ B ⊆ star.biUnion id := by
      let C0 := G.connectedComponentMk ⟨B, hBH⟩
      have hBC0 : B ∈ cFin C0 := mem_image.mpr ⟨⟨B, hBH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      let other := (univ : Finset Comp).erase C0
      choose f hf using fun C : ↑other => hhit C.1
      have hf_in (C : ↑other) : f C ∈ star \ cFin C0 :=
        mem_sdiff.mpr ⟨(mem_inter.mp (hf C)).1,
          fun h0 => disjoint_left.mp (hcFin_disj C.1 C0 (mem_erase.mp C.2).1) (mem_inter.mp (hf C)).2 h0⟩
      have hinj : Function.Injective f := fun C1 C2 heq => Subtype.ext <| by
        by_contra hne
        exact disjoint_left.mp (hcFin_disj C1.1 C2.1 hne) (mem_inter.mp (hf C1)).2 (heq ▸ (mem_inter.mp (hf C2)).2)
      have hoth : other.card ≤ (star \ cFin C0).card := by
        have := Fintype.card_le_of_injective (fun C : ↑other => (⟨f C, hf_in C⟩ : ↑(star \ cFin C0)))
          (fun C1 C2 h => hinj (congrArg Subtype.val h))
        simpa only [Fintype.card_coe] using this
      rw [card_erase_of_mem (mem_univ C0), card_univ, hcomp4] at hoth
      have hbo := hB_out_star hBC0 hvB
      have h3eq : (star \ cFin C0).card = 3 := by omega
      exact ⟨h3eq, (hbo.2 h3eq).trans (biUnion_subset_biUnion_of_subset_left _ sdiff_subset)⟩
    -- If H.card = 12, then |H.biUnion id| ≤ |star.biUnion id| ≤ 11 < 12, contradicting hfull!
    by_cases hH12' : H.card = 12
    · exfalso
      have hHKeq : H = K := eq_of_subset_of_card_le hHK (by omega)
      have hsub : H.biUnion id ⊆ star.biUnion id := by
        intro x hx; obtain ⟨B, hBH, hxB⟩ := mem_biUnion.mp hx
        by_cases hvB : v ∈ B
        · exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hBH, hvB⟩, hxB⟩
        · exact (hB_in_star B hBH hvB).2 hxB
      have hcap := card_le_card hsub
      rw [hstar_union_card, hHKeq, hfull (hHKeq ▸ hH12')] at hcap
      omega
    -- So H.card ∈ {10, 11}!
    -- Subcase star.card = 5: impossible because all H \ star (≥ 5 triples!) lie in the unique component with 2 star triples!
    by_cases hs5 : star.card = 5
    · exfalso
      -- Sum over C of (star ∩ cFin C).card = 5 with 4 components all ≥ 1 → ∃ Cbig with card 2, all others card 1!
      have hpart : ∑ C : Comp, (star ∩ cFin C).card = 5 := by
        have h1 : star = univ.biUnion fun C : Comp => star ∩ cFin C := by
          ext a; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
          constructor
          · intro ha
            let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
            exact ⟨G.connectedComponentMk A, ha, mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
          · rintro ⟨_, ha, _⟩; exact ha
        have hd : ((univ : Finset Comp) : Set Comp).PairwiseDisjoint fun C => star ∩ cFin C :=
          fun C1 _ C2 _ hne => (hcFin_disj C1 C2 hne).mono inter_subset_right inter_subset_right
        rw [← card_biUnion hd, ← h1, hs5]
      have hex_big : ∃ Cbig : Comp, (star ∩ cFin Cbig).card = 2 ∧
          ∀ C : Comp, C ≠ Cbig → (star ∩ cFin C).card = 1 := by
        have hex2 : ∃ Cbig : Comp, 2 ≤ (star ∩ cFin Cbig).card := by
          by_contra! hle1
          have : ∑ C : Comp, (star ∩ cFin C).card ≤ 4 := by
            calc _ ≤ ∑ _C : Comp, 1 := sum_le_sum fun C _ => by have := hle1 C; omega
              _ = Fintype.card Comp := by simp
              _ = 4 := hcomp4
          omega
        obtain ⟨Cbig, hbig⟩ := hex2
        have hrest : 3 ≤ ∑ C ∈ univ.erase Cbig, (star ∩ cFin C).card := by
          calc 3 = (univ.erase Cbig).card := by rw [card_erase_of_mem (mem_univ Cbig), card_univ, hcomp4]
            _ = ∑ _C ∈ univ.erase Cbig, 1 := by simp
            _ ≤ ∑ C ∈ univ.erase Cbig, (star ∩ cFin C).card := sum_le_sum fun C _ => card_pos.mpr (hhit C)
        rw [← add_sum_erase univ _ (mem_univ Cbig)] at hpart
        refine ⟨Cbig, by omega, fun C hne => ?_⟩
        have hpos := card_pos.mpr (hhit C)
        by_contra hne1
        have hge2 : 2 ≤ (star ∩ cFin C).card := by omega
        have hrest' : 4 ≤ ∑ D ∈ univ.erase Cbig, (star ∩ cFin D).card := by
          rw [← add_sum_erase (univ.erase Cbig) _ (mem_erase.mpr ⟨hne, mem_univ C⟩)]
          have h2 : 2 ≤ ∑ D ∈ (univ.erase Cbig).erase C, (star ∩ cFin D).card := by
            calc 2 = ((univ.erase Cbig).erase C).card := by
                    rw [card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ C⟩),
                        card_erase_of_mem (mem_univ Cbig), card_univ, hcomp4]
              _ = ∑ _D ∈ (univ.erase Cbig).erase C, 1 := by simp
              _ ≤ _ := sum_le_sum fun D _ => card_pos.mpr (hhit D)
          omega
        omega
      obtain ⟨Cbig, hbig2, hoth1⟩ := hex_big
      -- Every B ∈ H \ star must lie in cFin Cbig (else |star \ cFin C| = 5 - 1 = 4 > 3)!
      have hall_big : H \ star ⊆ cFin Cbig := by
        intro B hB
        obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
        have hvB : v ∉ B := fun hv => hBn (mem_filter.mpr ⟨hBH, hv⟩)
        let C := G.connectedComponentMk ⟨B, hBH⟩
        have hBC : B ∈ cFin C := mem_image.mpr ⟨⟨B, hBH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have h3eq : (star \ cFin C).card = 3 := (hB_in_star B hBH hvB).1
        have hsp := card_sdiff_add_card_inter star (cFin C)
        have hCeq : C = Cbig := by
          by_contra hne
          have := hoth1 C hne
          omega
        rwa [← hCeq]
      -- The 3 other components have 3 distinct star triples s1, s2, s3; every B ∈ H \ star meets all 3!
      have h3oth : (univ.erase Cbig).card = 3 := by rw [card_erase_of_mem (mem_univ Cbig), card_univ, hcomp4]
      obtain ⟨C1, C2, C3, h12, h13, h23, h3eq⟩ := card_eq_three.mp h3oth
      have hne1 : C1 ≠ Cbig := (mem_erase.mp (h3eq.symm ▸ by simp : C1 ∈ univ.erase Cbig)).1
      have hne2 : C2 ≠ Cbig := (mem_erase.mp (h3eq.symm ▸ by simp : C2 ∈ univ.erase Cbig)).1
      have hne3 : C3 ≠ Cbig := (mem_erase.mp (h3eq.symm ▸ by simp : C3 ∈ univ.erase Cbig)).1
      obtain ⟨s1, hs1⟩ := hhit C1
      obtain ⟨s2, hs2⟩ := hhit C2
      obtain ⟨s3, hs3⟩ := hhit C3
      have hs1' := mem_inter.mp hs1; have hs2' := mem_inter.mp hs2; have hs3' := mem_inter.mp hs3
      have hs12 : s1 ≠ s2 := fun h => disjoint_left.mp (hcFin_disj C1 C2 h12) hs1'.2 (h ▸ hs2'.2)
      have hs13 : s1 ≠ s3 := fun h => disjoint_left.mp (hcFin_disj C1 C3 h13) hs1'.2 (h ▸ hs3'.2)
      have hs23 : s2 ≠ s3 := fun h => disjoint_left.mp (hcFin_disj C2 C3 h23) hs2'.2 (h ▸ hs3'.2)
      have hle4 : (H \ star).card ≤ 4 := by
        refine k22_card_le4 sdiff_subset hHlin (le_of_eq (hstar_er2 hs1'.1)) (le_of_eq (hstar_er2 hs2'.1))
          (hstar_er_disj hs1'.1 hs2'.1 hs12) ?_ ?_
        · intro B hB
          have hvB : v ∉ B := fun hv => (mem_sdiff.mp hB).2 (mem_filter.mpr ⟨(mem_sdiff.mp hB).1, hv⟩)
          obtain ⟨x, hx⟩ := hcFin_meet Cbig C1 hne1.symm B (hall_big hB) s1 hs1'.2
          exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hvB (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
        · intro B hB
          have hvB : v ∉ B := fun hv => (mem_sdiff.mp hB).2 (mem_filter.mpr ⟨(mem_sdiff.mp hB).1, hv⟩)
          obtain ⟨x, hx⟩ := hcFin_meet Cbig C2 hne2.symm B (hall_big hB) s2 hs2'.2
          exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hvB (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
      have hcard_sd := card_sdiff_add_card_eq_card (show star ⊆ H from filter_subset _ _)
      change (H \ star).card + star.card = H.card at hcard_sd
      omega
    -- Now star.card = 4 and Fintype.card Comp = 4! Every component has EXACTLY 1 triple of star!
    have hs4 : star.card = 4 := by omega
    right; left
    let V9 : Block := star.biUnion id
    have hV9_card : V9.card = 9 := by dsimp [V9]; rw [hstar_union_card, hs4]
    have hH_sub_V9 : ∀ a ∈ H, a ⊆ V9 := fun a ha => by
      by_cases hva : v ∈ a
      · exact subset_biUnion_of_mem id (mem_filter.mpr ⟨ha, hva⟩)
      · exact (hB_in_star a ha hva).2
    have htd_le4_V9 (w : V) (hw : w ∈ V9) : (H.filter (w ∈ ·)).card ≤ 4 := by
      have := hdeg_on_sub V9 hH_sub_V9 w hw; omega
    -- Each of the 4 components has exactly 1 star triple!
    have hstar_one (C : Comp) : (star ∩ cFin C).card = 1 := by
      have hpart : ∑ D : Comp, (star ∩ cFin D).card = 4 := by
        have h1 : star = univ.biUnion fun D : Comp => star ∩ cFin D := by
          ext a; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
          constructor
          · intro ha
            let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
            exact ⟨G.connectedComponentMk A, ha, mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
          · rintro ⟨_, ha, _⟩; exact ha
        have hd : ((univ : Finset Comp) : Set Comp).PairwiseDisjoint fun D => star ∩ cFin D :=
          fun C1 _ C2 _ hne => (hcFin_disj C1 C2 hne).mono inter_subset_right inter_subset_right
        rw [← card_biUnion hd, ← h1, hs4]
      have hpos := card_pos.mpr (hhit C)
      by_contra hne1
      have hge2 : 2 ≤ (star ∩ cFin C).card := by omega
      rw [← add_sum_erase univ _ (mem_univ C)] at hpart
      have hrest : 3 ≤ ∑ D ∈ univ.erase C, (star ∩ cFin D).card := by
        calc 3 = (univ.erase C).card := by rw [card_erase_of_mem (mem_univ C), card_univ, hcomp4]
          _ = ∑ _D ∈ univ.erase C, 1 := by simp
          _ ≤ _ := sum_le_sum fun D _ => card_pos.mpr (hhit D)
      omega
    -- For every C, let Q = cFin C \ star and R = (H \ star) \ cFin C!
    -- By k222_pair_budget on the 3 OTHER star triples' pairs: 3 * Q.card + R.card ≤ 12!
    have hbudget_C (C : Comp) : 3 * (cFin C \ star).card + ((H \ star) \ cFin C).card ≤ 12 := by
      have h3oth : (univ.erase C).card = 3 := by rw [card_erase_of_mem (mem_univ C), card_univ, hcomp4]
      obtain ⟨C1, C2, C3, h12, h13, h23, h3eq⟩ := card_eq_three.mp h3oth
      have hne1 : C1 ≠ C := (mem_erase.mp (h3eq.symm ▸ by simp : C1 ∈ univ.erase C)).1
      have hne2 : C2 ≠ C := (mem_erase.mp (h3eq.symm ▸ by simp : C2 ∈ univ.erase C)).1
      have hne3 : C3 ≠ C := (mem_erase.mp (h3eq.symm ▸ by simp : C3 ∈ univ.erase C)).1
      obtain ⟨s1, hs1⟩ := hhit C1
      obtain ⟨s2, hs2⟩ := hhit C2
      obtain ⟨s3, hs3⟩ := hhit C3
      have hs1' := mem_inter.mp hs1; have hs2' := mem_inter.mp hs2; have hs3' := mem_inter.mp hs3
      have hs12 : s1 ≠ s2 := fun h => disjoint_left.mp (hcFin_disj C1 C2 h12) hs1'.2 (h ▸ hs2'.2)
      have hs13 : s1 ≠ s3 := fun h => disjoint_left.mp (hcFin_disj C1 C3 h13) hs1'.2 (h ▸ hs3'.2)
      have hs23 : s2 ≠ s3 := fun h => disjoint_left.mp (hcFin_disj C2 C3 h23) hs2'.2 (h ▸ hs3'.2)
      refine k222_pair_budget (sdiff_subset.trans (hcFin_sub C)) (sdiff_subset.trans sdiff_subset)
        (disjoint_left.mpr fun a h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1) hHlin
        (hstar_er2 hs1'.1) (hstar_er2 hs2'.1) (hstar_er2 hs3'.1)
        (hstar_er_disj hs1'.1 hs2'.1 hs12) (hstar_er_disj hs1'.1 hs3'.1 hs13) (hstar_er_disj hs2'.1 hs3'.1 hs23)
        (fun t ht => by
          have htC := (mem_sdiff.mp ht).1
          have hvt : v ∉ t := fun hv => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub C htC, hv⟩)
          have hm (Cj : Comp) (hnej : Cj ≠ C) (sj : Block) (hsj : sj ∈ cFin Cj) : (t ∩ sj.erase v).Nonempty := by
            obtain ⟨x, hx⟩ := hcFin_meet C Cj hnej.symm t htC sj hsj
            exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hvt (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
          exact ⟨hm C1 hne1 s1 hs1'.2, hm C2 hne2 s2 hs2'.2, hm C3 hne3 s3 hs3'.2⟩)
        (fun u hu => by
          have huH := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
          have hvu : v ∉ u := fun hv => (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (mem_filter.mpr ⟨huH, hv⟩)
          have hu_notC := (mem_sdiff.mp hu).2
          let Cu := G.connectedComponentMk ⟨u, huH⟩
          have huCu : u ∈ cFin Cu := mem_image.mpr ⟨⟨u, huH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          have hCu_ne : Cu ≠ C := fun h => hu_notC (h ▸ huCu)
          have hCu_in : Cu ∈ ({C1, C2, C3} : Finset Comp) := by rw [← h3eq]; exact mem_erase.mpr ⟨hCu_ne, mem_univ _⟩
          have hm (Cj : Comp) (hnej : Cu ≠ Cj) (sj : Block) (hsj : sj ∈ cFin Cj) : (u ∩ sj.erase v).Nonempty := by
            obtain ⟨x, hx⟩ := hcFin_meet Cu Cj hnej u huCu sj hsj
            exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hvu (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
          simp only [mem_insert, mem_singleton] at hCu_in
          rcases hCu_in with rfl | rfl | rfl
          · exact Or.inr (Or.inr ⟨hm C2 h12 s2 hs2'.2, hm C3 h13 s3 hs3'.2⟩)
          · exact Or.inr (Or.inl ⟨hm C1 h12.symm s1 hs1'.2, hm C3 h23 s3 hs3'.2⟩)
          · exact Or.inl ⟨hm C1 h13.symm s1 hs1'.2, hm C2 h23.symm s2 hs2'.2⟩)
    -- From hbudget_C: for EVERY C, (cFin C \ star).card ≤ 2!
    have hC_le2 (C : Comp) : (cFin C \ star).card ≤ 2 := by
      have hb := hbudget_C C
      have htot : (cFin C \ star).card + ((H \ star) \ cFin C).card = (H \ star).card := by
        have hsub : cFin C \ star ⊆ H \ star := fun a ha =>
          mem_sdiff.mpr ⟨hcFin_sub C (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩
        have heq : (H \ star) \ (cFin C \ star) = (H \ star) \ cFin C := by
          ext a; simp only [mem_sdiff]; tauto
        have := card_sdiff_add_card_eq_card hsub
        rw [heq] at this; omega
      have hHsd : (H \ star).card = H.card - 4 := by
        have := card_sdiff_add_card_eq_card (show star ⊆ H from filter_subset _ _)
        change (H \ star).card + star.card = H.card at this
        omega
      by_cases hH11 : H.card = 11
      · omega
      · have hH10 : H.card = 10 := by omega
        have hq4 : oddComps.card = 4 := by omega
        have heq : oddComps = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcomp4, hq4])
        have hCodd : Odd (cFin C).card := (mem_filter.mp (show C ∈ oddComps by rw [heq]; exact mem_univ C)).2
        have hsp := card_sdiff_add_card_inter (cFin C) star
        rw [inter_comm, hstar_one C] at hsp
        obtain ⟨m, hm⟩ := hCodd
        omega
    -- Now prove NineHighTd K using H and H.biUnion id = V9!
    have hHV9_eq : H.biUnion id = V9 :=
      Subset.antisymm (biUnion_subset.mpr hH_sub_V9) (biUnion_subset_biUnion_of_subset_left id (filter_subset _ _))
    have hKH_le2 : (K \ H).card ≤ 2 := by
      have := card_sdiff_add_card_eq_card hHK; omega
    refine ⟨H, hHK, hKH_le2, by rw [hHV9_eq, hV9_card], fun w hw => ?_⟩
    rw [hHV9_eq] at hw
    by_cases hwv : w = v
    · subst hwv; omega
    obtain ⟨sw, hsw_star, hw_sw⟩ := mem_biUnion.mp hw
    dsimp only [id] at hw_sw
    let Cw := G.connectedComponentMk ⟨sw, (mem_filter.mp hsw_star).1⟩
    have hsw_Cw : sw ∈ cFin Cw := mem_image.mpr ⟨⟨sw, (mem_filter.mp hsw_star).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    -- Every u ∈ (H \ star) \ cFin Cw hits sw.erase v (size 2)!
    let Rw := (H \ star) \ cFin Cw
    have hRw_hit : ∀ u ∈ Rw, (u ∩ sw.erase v).Nonempty := fun u hu => by
      have huH := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
      have hvu : v ∉ u := fun hv => (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (mem_filter.mpr ⟨huH, hv⟩)
      let Cu := G.connectedComponentMk ⟨u, huH⟩
      have huCu : u ∈ cFin Cu := mem_image.mpr ⟨⟨u, huH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hne : Cu ≠ Cw := fun h => (mem_sdiff.mp hu).2 (h ▸ huCu)
      obtain ⟨x, hx⟩ := hcFin_meet Cu Cw hne u huCu sw hsw_Cw
      exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hvu (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
    obtain ⟨w', hsw_er_eq⟩ := card_eq_one.mp (show ((sw.erase v).erase w).card = 1 by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hwv, hw_sw⟩), hstar_er2 hsw_star])
    have hw'_in : w' ∈ (sw.erase v).erase w := by rw [hsw_er_eq]; simp
    have hw'ne : w' ≠ w := (mem_erase.mp hw'_in).1
    have hw'_sw : w' ∈ sw := (mem_erase.mp (mem_erase.mp hw'_in).2).2
    have hw'_v : w' ≠ v := (mem_erase.mp (mem_erase.mp hw'_in).2).1
    have hpair_sw : sw.erase v = {w, w'} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hx; by_cases hxw : x = w; exact Or.inl hxw
        right; exact mem_singleton.mp (hsw_er_eq ▸ mem_erase.mpr ⟨hxw, hx⟩)
      · rintro (rfl | rfl); exact mem_erase.mpr ⟨hwv, hw_sw⟩; exact (mem_erase.mp hw'_in).2
    have hRw_split : Rw.card ≤ (Rw.filter (w ∈ ·)).card + (Rw.filter (w' ∈ ·)).card := by
      have hsub : Rw ⊆ Rw.filter (w ∈ ·) ∪ Rw.filter (w' ∈ ·) := fun u hu => by
        obtain ⟨x, hx⟩ := hRw_hit u hu
        have h1 := mem_inter.mp hx
        rw [hpair_sw] at h1
        rcases mem_insert.mp h1.2 with rfl | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨hu, h1.1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_singleton.mp h2) ▸ h1.1⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hH_ge_of_Rw (z : V) (hz_sw : z ∈ sw) :
        1 + (Rw.filter (z ∈ ·)).card ≤ (H.filter (z ∈ ·)).card := by
      have hsub : insert sw (Rw.filter (z ∈ ·)) ⊆ H.filter (z ∈ ·) := by
        rw [insert_subset_iff]
        refine ⟨mem_filter.mpr ⟨(mem_filter.mp hsw_star).1, hz_sw⟩, fun u hu =>
          mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hu).1).1).1, (mem_filter.mp hu).2⟩⟩
      have hnot : sw ∉ Rw.filter (z ∈ ·) := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hsw_Cw
      have := card_le_card hsub
      rw [card_insert_of_notMem hnot] at this
      omega
    have hRw_eq : (cFin Cw \ star).card + Rw.card = H.card - 4 := by
      have hsub : cFin Cw \ star ⊆ H \ star := fun a ha =>
        mem_sdiff.mpr ⟨hcFin_sub Cw (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩
      have heq : (H \ star) \ (cFin Cw \ star) = Rw := by ext a; simp only [Rw, mem_sdiff]; tauto
      have h1 := card_sdiff_add_card_eq_card hsub
      have h2 := card_sdiff_add_card_eq_card (show star ⊆ H from filter_subset _ _)
      rw [heq] at h1; omega
    have hHw'_le4 : (H.filter (w' ∈ ·)).card ≤ 4 := htd_le4_V9 w' (mem_biUnion.mpr ⟨sw, hsw_star, hw'_sw⟩)
    have hRw'_le3 : (Rw.filter (w' ∈ ·)).card ≤ 3 := by have := hH_ge_of_Rw w' hw'_sw; omega
    have hH_w := hH_ge_of_Rw w hw_sw
    by_cases hH11 : H.card = 11
    · have := hC_le2 Cw; omega
    · -- H.card = 10, oddComps.card = 4, so every component is ODD → (cFin C \ star).card is EVEN (0 or 2)!
      have hH10 : H.card = 10 := by omega
      have hq4 : oddComps.card = 4 := by omega
      have hall_odd : ∀ C : Comp, Odd (cFin C).card := fun C => by
        have heq : oddComps = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcomp4, hq4])
        exact (mem_filter.mp (show C ∈ oddComps by rw [heq]; exact mem_univ C)).2
      have hstar_sub_C (C : Comp) : (cFin C \ star).card + 1 = (cFin C).card := by
        have h1 := card_sdiff_add_card_inter (cFin C) star
        rw [inter_comm, hstar_one C] at h1; exact h1
      -- Sum of (cFin C \ star).card over 4 components = 6, each ∈ {0, 2} → ∃ C0 with (cFin C0 \ star).card = 0!
      have hex0 : ∃ C0 : Comp, (cFin C0 \ star).card = 0 := by
        by_contra! hne0
        have hge2 (C : Comp) : 2 ≤ (cFin C \ star).card := by
          have ho := hall_odd C; have h1 := hstar_sub_C C; have h2 := hne0 C
          obtain ⟨m, hm⟩ := ho; omega
        have hsum8 : 8 ≤ ∑ C : Comp, (cFin C \ star).card := by
          calc 8 = 2 * Fintype.card Comp := by omega
            _ = ∑ _C : Comp, 2 := by rw [sum_const, smul_eq_mul, mul_comm, card_univ]
            _ ≤ _ := sum_le_sum fun C _ => hge2 C
        have hsum6 : ∑ C : Comp, (cFin C \ star).card = 6 := by
          have h := hsum_cFin
          have : ∑ C : Comp, ((cFin C \ star).card + 1) = H.card := by
            simpa only [hstar_sub_C] using h
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ, hcomp4] at this
          omega
        omega
      obtain ⟨C0, hC0⟩ := hex0
      by_cases hCw0 : Cw = C0
      · rw [hCw0, hC0] at hRw_eq; omega
      · -- Cw ≠ C0: every u ∈ Rw lies in H \ (star ∪ cFin C0) (since cFin C0 ⊆ star!), so every u ∈ Rw meets s0.erase v!
        obtain ⟨s0, hs0⟩ := hhit C0
        have hs0' := mem_inter.mp hs0
        have hs0_ne : s0 ≠ sw := fun h => disjoint_left.mp (hcFin_disj C0 Cw (Ne.symm hCw0)) hs0'.2 (h ▸ hsw_Cw)
        have hRw'_le2 : (Rw.filter (w' ∈ ·)).card ≤ 2 := by
          refine k2_vertex_deg_le2 ((filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)) hHlin
            (le_of_eq (hstar_er2 hs0'.1))
            (fun h => disjoint_left.mp (hstar_er_disj hs0'.1 hsw_star hs0_ne) h (mem_erase.mpr ⟨hw'_v, hw'_sw⟩))
            (fun u hu => (mem_filter.mp hu).2)
            (fun u hu => by
              have huRw := (mem_filter.mp hu).1
              have huH := (mem_sdiff.mp (mem_sdiff.mp huRw).1).1
              have hvu : v ∉ u := fun hv => (mem_sdiff.mp (mem_sdiff.mp huRw).1).2 (mem_filter.mpr ⟨huH, hv⟩)
              let Cu := G.connectedComponentMk ⟨u, huH⟩
              have huCu : u ∈ cFin Cu := mem_image.mpr ⟨⟨u, huH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
              have hne : Cu ≠ C0 := fun h => by
                have huC0 : u ∈ cFin C0 \ star := mem_sdiff.mpr ⟨h ▸ huCu, (mem_sdiff.mp (mem_sdiff.mp huRw).1).2⟩
                have := card_pos.mpr ⟨u, huC0⟩; omega
              obtain ⟨x, hx⟩ := hcFin_meet Cu C0 hne u huCu s0 hs0'.2
              exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hvu (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
        have := hC_le2 Cw; omega
  -- Now Fintype.card Comp ∈ {2, 3}!
  by_cases hcomp3 : Fintype.card Comp = 3
  · -- Case Fintype.card Comp = 3!
    have hq_le3 : oddComps.card ≤ 3 := by
      have := card_le_univ oddComps; omega
    have hH_ge11 : 11 ≤ H.card := by omega
    -- Subcase star.card = 5:
    by_cases hs5 : star.card = 5
    · -- Split star across 3 components (C1, C2, C3): some C_i has (star ∩ cFin C_i).card = 1!
      obtain ⟨C1, C2, C3, h12, h13, h23, huniv3⟩ := card_eq_three.mp (show (univ : Finset Comp).card = 3 by rw [card_univ, hcomp3])
      have hpart : (star ∩ cFin C1).card + (star ∩ cFin C2).card + (star ∩ cFin C3).card = 5 := by
        have h1 : star = univ.biUnion fun C : Comp => star ∩ cFin C := by
          ext a; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
          constructor
          · intro ha; let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
            exact ⟨G.connectedComponentMk A, ha, mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
          · rintro ⟨_, ha, _⟩; exact ha
        have hd : ((univ : Finset Comp) : Set Comp).PairwiseDisjoint fun C => star ∩ cFin C :=
          fun D1 _ D2 _ hne => (hcFin_disj D1 D2 hne).mono inter_subset_right inter_subset_right
        have hs := card_biUnion hd (t := fun C => star ∩ cFin C)
        rw [← h1, hs5, huniv3, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton] at hs
        omega
      -- Any component C with (star ∩ cFin C).card = 1 has (cFin C \ star) = ∅ (so (cFin C).card = 1)!
      have hsingle_of_star1 (C : Comp) (h1 : (star ∩ cFin C).card = 1) : (cFin C).card = 1 := by
        by_contra hne1
        have hpos : 0 < (cFin C \ star).card := by
          have := card_sdiff_add_card_inter (cFin C) star
          rw [inter_comm, h1] at this; have := hcFin_pos C; omega
        obtain ⟨B, hB⟩ := card_pos.mp hpos
        have hBC := (mem_sdiff.mp hB).1
        have hvB : v ∉ B := fun hv => (mem_sdiff.mp hB).2 (mem_filter.mpr ⟨hcFin_sub C hBC, hv⟩)
        have hle3 := (hB_out_star hBC hvB).1
        have hsp := card_sdiff_add_card_inter star (cFin C)
        omega
      -- If H.card = 12, then since ∃ C with (star ∩ cFin C).card = 1, we IMMEDIATELY get OneEleven K!
      have hex_star1 : ∃ C : Comp, (star ∩ cFin C).card = 1 := by
        have p1 := card_pos.mpr (hhit C1); have p2 := card_pos.mpr (hhit C2); have p3 := card_pos.mpr (hhit C3)
        by_cases h1 : (star ∩ cFin C1).card = 1
        · exact ⟨C1, h1⟩
        · by_cases h2 : (star ∩ cFin C2).card = 1
          · exact ⟨C2, h2⟩
          · exact ⟨C3, by omega⟩
      by_cases hH12' : H.card = 12
      · right; right
        obtain ⟨C, hC1⟩ := hex_star1
        exact h_one_eleven_of_single hH12' C (hsingle_of_star1 C hC1)
      -- Otherwise H.card = 11, oddComps.card = 3 (ALL 3 components are odd!), star.card = 5!
      exfalso
      have hH11 : H.card = 11 := by omega
      have hq3 : oddComps.card = 3 := by omega
      have hall_odd : ∀ C : Comp, Odd (cFin C).card := fun C => by
        have heq : oddComps = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcomp3, hq3])
        exact (mem_filter.mp (show C ∈ oddComps by rw [heq]; exact mem_univ C)).2
      have hsumH : (cFin C1).card + (cFin C2).card + (cFin C3).card = 11 := by
        have h := hsum_cFin
        rw [huniv3, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton] at h
        omega
      -- Helper: kill (3, 1, 1) and (2, 2, 1) for any ordering (Ca, Cb, Cc) with star(Cc) = 1!
      have kill_221_311 (Ca Cb Cc : Comp) (hab : Ca ≠ Cb) (hac : Ca ≠ Cc) (hbc : Cb ≠ Cc)
          (hsum_s : (star ∩ cFin Ca).card + (star ∩ cFin Cb).card + (star ∩ cFin Cc).card = 5)
          (hsum_c : (cFin Ca).card + (cFin Cb).card + (cFin Cc).card = 11)
          (hc1 : (star ∩ cFin Cc).card = 1) : False := by
        have hCc_card : (cFin Cc).card = 1 := hsingle_of_star1 Cc hc1
        obtain ⟨sc, hsc⟩ := hhit Cc; have hsc' := mem_inter.mp hsc
        have pa := card_pos.mpr (hhit Ca); have pb := card_pos.mpr (hhit Cb)
        by_cases ha1 : (star ∩ cFin Ca).card = 1
        · -- (1, 3, 1): all 6 triples of H \ star lie in Cb, meeting sc.erase v and sa.erase v → ≤ 4 < 6!
          have hCa_card : (cFin Ca).card = 1 := hsingle_of_star1 Ca ha1
          obtain ⟨sa, hsa⟩ := hhit Ca; have hsa' := mem_inter.mp hsa
          have hsac : sa ≠ sc := fun h => disjoint_left.mp (hcFin_disj Ca Cc hac) hsa'.2 (h ▸ hsc'.2)
          have hle4 : (cFin Cb \ star).card ≤ 4 :=
            k22_card_le4 (sdiff_subset.trans (hcFin_sub Cb)) hHlin
              (le_of_eq (hstar_er2 hsa'.1)) (le_of_eq (hstar_er2 hsc'.1)) (hstar_er_disj hsa'.1 hsc'.1 hsac)
              (fun t ht => by
                have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp ht).1, h⟩)
                obtain ⟨x, hx⟩ := hcFin_meet Cb Ca hab.symm t (mem_sdiff.mp ht).1 sa hsa'.2
                exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
              (fun t ht => by
                have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp ht).1, h⟩)
                obtain ⟨x, hx⟩ := hcFin_meet Cb Cc hbc t (mem_sdiff.mp ht).1 sc hsc'.2
                exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
          have hsp := card_sdiff_add_card_inter (cFin Cb) star
          rw [inter_comm] at hsp; omega
        · by_cases hb1 : (star ∩ cFin Cb).card = 1
          · -- (3, 1, 1): symmetric!
            have hCb_card : (cFin Cb).card = 1 := hsingle_of_star1 Cb hb1
            obtain ⟨sb, hsb⟩ := hhit Cb; have hsb' := mem_inter.mp hsb
            have hsbc : sb ≠ sc := fun h => disjoint_left.mp (hcFin_disj Cb Cc hbc) hsb'.2 (h ▸ hsc'.2)
            have hle4 : (cFin Ca \ star).card ≤ 4 :=
              k22_card_le4 (sdiff_subset.trans (hcFin_sub Ca)) hHlin
                (le_of_eq (hstar_er2 hsb'.1)) (le_of_eq (hstar_er2 hsc'.1)) (hstar_er_disj hsb'.1 hsc'.1 hsbc)
                (fun t ht => by
                  have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
                  obtain ⟨x, hx⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp ht).1 sb hsb'.2
                  exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
                (fun t ht => by
                  have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
                  obtain ⟨x, hx⟩ := hcFin_meet Ca Cc hac t (mem_sdiff.mp ht).1 sc hsc'.2
                  exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
            have hsp := card_sdiff_add_card_inter (cFin Ca) star
            rw [inter_comm] at hsp; omega
          · -- (2, 2, 1): star(Ca) = 2, star(Cb) = 2, star(Cc) = 1!
            have ha2 : (star ∩ cFin Ca).card = 2 := by omega
            have hb2 : (star ∩ cFin Cb).card = 2 := by omega
            obtain ⟨sa1, sa2, hsa12, hsa_eq⟩ := card_eq_two.mp ha2
            obtain ⟨sb1, sb2, hsb12, hsb_eq⟩ := card_eq_two.mp hb2
            have hsa1' := mem_inter.mp (hsa_eq.symm ▸ by simp : sa1 ∈ star ∩ cFin Ca)
            have hsa2' := mem_inter.mp (hsa_eq.symm ▸ by simp : sa2 ∈ star ∩ cFin Ca)
            have hsb1' := mem_inter.mp (hsb_eq.symm ▸ by simp : sb1 ∈ star ∩ cFin Cb)
            have hsb2' := mem_inter.mp (hsb_eq.symm ▸ by simp : sb2 ∈ star ∩ cFin Cb)
            have hsc_b1 : sc ≠ sb1 := fun h => disjoint_left.mp (hcFin_disj Cc Cb hbc.symm) hsc'.2 (h ▸ hsb1'.2)
            have hsc_a1 : sc ≠ sa1 := fun h => disjoint_left.mp (hcFin_disj Cc Ca hac.symm) hsc'.2 (h ▸ hsa1'.2)
            -- Both |cFin Ca \ star| ≤ 4 and |cFin Cb \ star| ≤ 4, odd, sum = 6 → BOTH = 3!
            have hQa_le4 : (cFin Ca \ star).card ≤ 4 :=
              k22_card_le4 (sdiff_subset.trans (hcFin_sub Ca)) hHlin
                (le_of_eq (hstar_er2 hsc'.1)) (le_of_eq (hstar_er2 hsb1'.1)) (hstar_er_disj hsc'.1 hsb1'.1 hsc_b1)
                (fun t ht => by
                  have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
                  obtain ⟨x, hx⟩ := hcFin_meet Ca Cc hac t (mem_sdiff.mp ht).1 sc hsc'.2
                  exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
                (fun t ht => by
                  have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
                  obtain ⟨x, hx⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp ht).1 sb1 hsb1'.2
                  exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
            have hQb_le4 : (cFin Cb \ star).card ≤ 4 :=
              k22_card_le4 (sdiff_subset.trans (hcFin_sub Cb)) hHlin
                (le_of_eq (hstar_er2 hsc'.1)) (le_of_eq (hstar_er2 hsa1'.1)) (hstar_er_disj hsc'.1 hsa1'.1 hsc_a1)
                (fun t ht => by
                  have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp ht).1, h⟩)
                  obtain ⟨x, hx⟩ := hcFin_meet Cb Cc hbc t (mem_sdiff.mp ht).1 sc hsc'.2
                  exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
                (fun t ht => by
                  have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp ht).1, h⟩)
                  obtain ⟨x, hx⟩ := hcFin_meet Cb Ca hab.symm t (mem_sdiff.mp ht).1 sa1 hsa1'.2
                  exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
            have hspa := card_sdiff_add_card_inter (cFin Ca) star; rw [inter_comm, ha2] at hspa
            have hspb := card_sdiff_add_card_inter (cFin Cb) star; rw [inter_comm, hb2] at hspb
            obtain ⟨ma, hma⟩ := hall_odd Ca; obtain ⟨mb, hmb⟩ := hall_odd Cb
            have hQa3 : (cFin Ca \ star).card = 3 := by omega
            have hQb3 : (cFin Cb \ star).card = 3 := by omega
            -- Every t ∈ Qa = cFin Ca \ star lives in (sc.erase v) ∪ (sb1.erase v) ∪ (sb2.erase v),
            -- and every u ∈ Qb = cFin Cb \ star lives in (sc.erase v) ∪ (sa1.erase v) ∪ (sa2.erase v)!
            -- Those two 6-sets intersect ONLY in sc.erase v = {u1, u2}!
            obtain ⟨u1, u2, hu12, hsc_er⟩ := card_eq_two.mp (hstar_er2 hsc'.1)
            have hu1_sc : u1 ∈ sc.erase v := by rw [hsc_er]; simp
            have hu2_sc : u2 ∈ sc.erase v := by rw [hsc_er]; simp
            have hQa_sub (t : Block) (ht : t ∈ cFin Ca \ star) :
                t ⊆ sc.erase v ∪ sb1.erase v ∪ sb2.erase v := by
              have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
              have hsp : (star \ cFin Ca).card = 3 := by
                have := card_sdiff_add_card_inter star (cFin Ca); omega
              have hsub := (hB_out_star (mem_sdiff.mp ht).1 hv).2 hsp
              intro x hx
              obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp (hsub hx)
              have hxv : x ≠ v := fun h => hv (h ▸ hx)
              have hs_in : s ∈ ({sc, sb1, sb2} : Space) := by
                have hstar_s := (mem_sdiff.mp hs).1
                have hs_notCa := (mem_sdiff.mp hs).2
                let Cs := G.connectedComponentMk ⟨s, (mem_filter.mp hstar_s).1⟩
                have hsCs : s ∈ cFin Cs := mem_image.mpr ⟨⟨s, (mem_filter.mp hstar_s).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
                have hneCa : Cs ≠ Ca := fun h => hs_notCa (h ▸ hsCs)
                have hCs_or : Cs = Cb ∨ Cs = Cc := by
                  have h1 : Cs ∈ ({C1, C2, C3} : Finset Comp) := huniv3 ▸ mem_univ Cs
                  have h2 : ({Ca, Cb, Cc} : Finset Comp) = univ :=
                    eq_of_subset_of_card_le (subset_univ _) (by
                      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, card_univ, hcomp3])
                  have h3 : Cs ∈ ({Ca, Cb, Cc} : Finset Comp) := h2.symm ▸ mem_univ Cs
                  simp only [mem_insert, mem_singleton] at h3
                  exact h3.resolve_left hneCa
                rcases hCs_or with hCs | hCs
                · rw [hCs] at hsCs
                  have : s ∈ star ∩ cFin Cb := mem_inter.mpr ⟨hstar_s, hsCs⟩
                  rw [hsb_eq] at this; simp only [mem_insert, mem_singleton] at this ⊢
                  rcases this with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
                · rw [hCs] at hsCs
                  have : s ∈ star ∩ cFin Cc := mem_inter.mpr ⟨hstar_s, hsCs⟩
                  have hsc_eq : star ∩ cFin Cc = {sc} :=
                    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsc) (by rw [hc1, card_singleton])).symm
                  rw [hsc_eq] at this; simp [mem_singleton.mp this]
              simp only [mem_insert, mem_singleton] at hs_in
              rcases hs_in with rfl | rfl | rfl
              · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hxv, hxs⟩))
              · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩))
              · exact mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩)
            have hQb_sub (u : Block) (hu : u ∈ cFin Cb \ star) :
                u ⊆ sc.erase v ∪ sa1.erase v ∪ sa2.erase v := by
              have hv : v ∉ u := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp hu).1, h⟩)
              have hsp : (star \ cFin Cb).card = 3 := by
                have := card_sdiff_add_card_inter star (cFin Cb); omega
              have hsub := (hB_out_star (mem_sdiff.mp hu).1 hv).2 hsp
              intro x hx
              obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp (hsub hx)
              have hxv : x ≠ v := fun h => hv (h ▸ hx)
              have hs_in : s = sc ∨ s = sa1 ∨ s = sa2 := by
                have hstar_s := (mem_sdiff.mp hs).1
                have hs_notCb := (mem_sdiff.mp hs).2
                let Cs := G.connectedComponentMk ⟨s, (mem_filter.mp hstar_s).1⟩
                have hsCs : s ∈ cFin Cs := mem_image.mpr ⟨⟨s, (mem_filter.mp hstar_s).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
                have hneCb : Cs ≠ Cb := fun h => hs_notCb (h ▸ hsCs)
                have h2 : ({Ca, Cb, Cc} : Finset Comp) = univ :=
                  eq_of_subset_of_card_le (subset_univ _) (by
                    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, card_univ, hcomp3])
                have h3 : Cs ∈ ({Ca, Cb, Cc} : Finset Comp) := h2.symm ▸ mem_univ Cs
                simp only [mem_insert, mem_singleton] at h3
                rcases h3 with hCs | hCs | hCs
                · rw [hCs] at hsCs
                  have : s ∈ star ∩ cFin Ca := mem_inter.mpr ⟨hstar_s, hsCs⟩
                  rw [hsa_eq] at this; simp only [mem_insert, mem_singleton] at this
                  exact Or.inr this
                · exact (hneCb hCs).elim
                · rw [hCs] at hsCs
                  have : s ∈ star ∩ cFin Cc := mem_inter.mpr ⟨hstar_s, hsCs⟩
                  have hsc_eq : star ∩ cFin Cc = {sc} :=
                    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsc) (by rw [hc1, card_singleton])).symm
                  rw [hsc_eq] at this; exact Or.inl (mem_singleton.mp this)
              rcases hs_in with rfl | rfl | rfl
              · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hxv, hxs⟩))
              · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩))
              · exact mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩)
            -- Every t ∈ Qa and u ∈ Qb meet ONLY inside sc.erase v = {u1, u2}!
            -- And Qa has 3 triples; by k2_vertex_deg_le2 with sb1.erase v, at most 2 of Qa contain u1, and at most 2 contain u2!
            have hQa_u_le2 (z : V) (hz : z ∈ sc.erase v) : ((cFin Ca \ star).filter (z ∈ ·)).card ≤ 2 :=
              k2_vertex_deg_le2 ((filter_subset _ _).trans (sdiff_subset.trans (hcFin_sub Ca))) hHlin
                (le_of_eq (hstar_er2 hsb1'.1))
                (fun h => disjoint_left.mp (hstar_er_disj hsc'.1 hsb1'.1 hsc_b1) hz h)
                (fun t ht => (mem_filter.mp ht).2)
                (fun t ht => by
                  have htQ := (mem_filter.mp ht).1
                  have hv : v ∉ t := fun h => (mem_sdiff.mp htQ).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp htQ).1, h⟩)
                  obtain ⟨x, hx⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp htQ).1 sb1 hsb1'.2
                  exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
            have hQb_u_le2 (z : V) (hz : z ∈ sc.erase v) : ((cFin Cb \ star).filter (z ∈ ·)).card ≤ 2 :=
              k2_vertex_deg_le2 ((filter_subset _ _).trans (sdiff_subset.trans (hcFin_sub Cb))) hHlin
                (le_of_eq (hstar_er2 hsa1'.1))
                (fun h => disjoint_left.mp (hstar_er_disj hsc'.1 hsa1'.1 hsc_a1) hz h)
                (fun u hu => (mem_filter.mp hu).2)
                (fun u hu => by
                  have huQ := (mem_filter.mp hu).1
                  have hv : v ∉ u := fun h => (mem_sdiff.mp huQ).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp huQ).1, h⟩)
                  obtain ⟨x, hx⟩ := hcFin_meet Cb Ca hab.symm u (mem_sdiff.mp huQ).1 sa1 hsa1'.2
                  exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
            -- Hence ∃ t1 ∈ Qa with u1 ∉ t1 (so u2 ∈ t1) AND ∃ u_b ∈ Qb with u2 ∉ u_b (so u1 ∈ u_b)!
            have hex_t_no1 : ∃ t ∈ cFin Ca \ star, u1 ∉ t := by
              by_contra! hall
              have := hQa_u_le2 u1 hu1_sc
              rw [filter_true_of_mem hall, hQa3] at this; omega
            have hex_u_no2 : ∃ u ∈ cFin Cb \ star, u2 ∉ u := by
              by_contra! hall
              have := hQb_u_le2 u2 hu2_sc
              rw [filter_true_of_mem hall, hQb3] at this; omega
            obtain ⟨t1, ht1, ht1_no1⟩ := hex_t_no1
            obtain ⟨u_b, hub, hub_no2⟩ := hex_u_no2
            obtain ⟨x, hx⟩ := hcFin_meet Ca Cb hab t1 (mem_sdiff.mp ht1).1 u_b (mem_sdiff.mp hub).1
            have hx1 := hQa_sub t1 ht1 (mem_inter.mp hx).1
            have hx2 := hQb_sub u_b hub (mem_inter.mp hx).2
            have hx_sc : x ∈ sc.erase v := by
              rcases mem_union.mp hx1 with h1 | h1
              · rcases mem_union.mp h1 with h1 | h1
                · exact h1
                · exfalso
                  rcases mem_union.mp hx2 with h2 | h2
                  · rcases mem_union.mp h2 with h2 | h2
                    · exact disjoint_left.mp (hstar_er_disj hsb1'.1 hsc'.1 hsc_b1.symm) h1 h2
                    · exact disjoint_left.mp (hstar_er_disj hsb1'.1 hsa1'.1
                        (fun h => disjoint_left.mp (hcFin_disj Cb Ca hab.symm) hsb1'.2 (h ▸ hsa1'.2))) h1 h2
                  · exact disjoint_left.mp (hstar_er_disj hsb1'.1 hsa2'.1
                      (fun h => disjoint_left.mp (hcFin_disj Cb Ca hab.symm) hsb1'.2 (h ▸ hsa2'.2))) h1 h2
              · exfalso
                rcases mem_union.mp hx2 with h2 | h2
                · rcases mem_union.mp h2 with h2 | h2
                  · exact disjoint_left.mp (hstar_er_disj hsb2'.1 hsc'.1
                      (fun h => disjoint_left.mp (hcFin_disj Cb Cc hbc) hsb2'.2 (h ▸ hsc'.2))) h1 h2
                  · exact disjoint_left.mp (hstar_er_disj hsb2'.1 hsa1'.1
                      (fun h => disjoint_left.mp (hcFin_disj Cb Ca hab.symm) hsb2'.2 (h ▸ hsa1'.2))) h1 h2
                · exact disjoint_left.mp (hstar_er_disj hsb2'.1 hsa2'.1
                    (fun h => disjoint_left.mp (hcFin_disj Cb Ca hab.symm) hsb2'.2 (h ▸ hsa2'.2))) h1 h2
            rw [hsc_er] at hx_sc
            rcases mem_insert.mp hx_sc with rfl | hx_u2
            · exact ht1_no1 (mem_inter.mp hx).1
            · exact hub_no2 ((mem_singleton.mp hx_u2) ▸ (mem_inter.mp hx).2)
      obtain ⟨Cc, hCc1⟩ := hex_star1
      have hCc_in : Cc ∈ ({C1, C2, C3} : Finset Comp) := huniv3 ▸ mem_univ Cc
      simp only [mem_insert, mem_singleton] at hCc_in
      rcases hCc_in with hCc | hCc | hCc
      · rw [hCc] at hCc1; exact kill_221_311 C2 C3 C1 h23 h12.symm h13.symm (by omega) (by omega) hCc1
      · rw [hCc] at hCc1; exact kill_221_311 C1 C3 C2 h13 h12 h23.symm (by omega) (by omega) hCc1
      · rw [hCc] at hCc1; exact kill_221_311 C1 C2 C3 h12 h13 h23 hpart hsumH hCc1
    -- Subcase star.card = 4 and Fintype.card Comp = 3: star splits as (2, 1, 1)!
    have hs4 : star.card = 4 := by omega
    obtain ⟨C1, C2, C3, h12, h13, h23, huniv3⟩ := card_eq_three.mp (show (univ : Finset Comp).card = 3 by rw [card_univ, hcomp3])
    have hpart : (star ∩ cFin C1).card + (star ∩ cFin C2).card + (star ∩ cFin C3).card = 4 := by
      have h1 : star = univ.biUnion fun C : Comp => star ∩ cFin C := by
        ext a; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
        constructor
        · intro ha; let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
          exact ⟨G.connectedComponentMk A, ha, mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
        · rintro ⟨_, ha, _⟩; exact ha
      have hd : ((univ : Finset Comp) : Set Comp).PairwiseDisjoint fun C => star ∩ cFin C :=
        fun D1 _ D2 _ hne => (hcFin_disj D1 D2 hne).mono inter_subset_right inter_subset_right
      have hs := card_biUnion hd (t := fun C => star ∩ cFin C)
      rw [← h1, hs4, huniv3, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton] at hs
      omega
    have hsumH : (cFin C1).card + (cFin C2).card + (cFin C3).card = H.card := by
      have h := hsum_cFin
      rw [huniv3, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton] at h
      omega
    -- Unified handler for (Ca, Cb, Cc) with star = (2, 1, 1)!
    have handle_211 (Ca Cb Cc : Comp) (hab : Ca ≠ Cb) (hac : Ca ≠ Cc) (hbc : Cb ≠ Cc)
        (ha2 : (star ∩ cFin Ca).card = 2) (hb1 : (star ∩ cFin Cb).card = 1) (hc1 : (star ∩ cFin Cc).card = 1)
        (hsum_c : (cFin Ca).card + (cFin Cb).card + (cFin Cc).card = H.card) :
        NineHighTd K ∨ OneEleven K := by
      -- If H.card = 12 and either Cb or Cc has card 1 → OneEleven!
      by_cases h12_s : H.card = 12 ∧ ((cFin Cb).card = 1 ∨ (cFin Cc).card = 1)
      · right
        rcases h12_s.2 with h1 | h1
        · exact h_one_eleven_of_single h12_s.1 Cb h1
        · exact h_one_eleven_of_single h12_s.1 Cc h1
      obtain ⟨sa1, sa2, hsa12, hsa_eq⟩ := card_eq_two.mp ha2
      obtain ⟨sb, hsb⟩ := hhit Cb; have hsb' := mem_inter.mp hsb
      obtain ⟨sc, hsc⟩ := hhit Cc; have hsc' := mem_inter.mp hsc
      have hsa1' := mem_inter.mp (hsa_eq.symm ▸ by simp : sa1 ∈ star ∩ cFin Ca)
      have hsa2' := mem_inter.mp (hsa_eq.symm ▸ by simp : sa2 ∈ star ∩ cFin Ca)
      have hsbc : sb ≠ sc := fun h => disjoint_left.mp (hcFin_disj Cb Cc hbc) hsb'.2 (h ▸ hsc'.2)
      let Qa := cFin Ca \ star
      let Qb := cFin Cb \ star
      let Qc := cFin Cc \ star
      have hQa_le4 : Qa.card ≤ 4 :=
        k22_card_le4 (sdiff_subset.trans (hcFin_sub Ca)) hHlin
          (le_of_eq (hstar_er2 hsb'.1)) (le_of_eq (hstar_er2 hsc'.1)) (hstar_er_disj hsb'.1 hsc'.1 hsbc)
          (fun t ht => by
            have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
            obtain ⟨x, hx⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp ht).1 sb hsb'.2
            exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
          (fun t ht => by
            have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
            obtain ⟨x, hx⟩ := hcFin_meet Ca Cc hac t (mem_sdiff.mp ht).1 sc hsc'.2
            exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
      have hQbc_disj : Disjoint Qb Qc := (hcFin_disj Cb Cc hbc).mono sdiff_subset sdiff_subset
      have hQbc_le4 : (Qb ∪ Qc).card ≤ 4 :=
        k22_card_le4 (union_subset (sdiff_subset.trans (hcFin_sub Cb)) (sdiff_subset.trans (hcFin_sub Cc))) hHlin
          (le_of_eq (hstar_er2 hsa1'.1)) (le_of_eq (hstar_er2 hsa2'.1)) (hstar_er_disj hsa1'.1 hsa2'.1 hsa12)
          (fun t ht => by
            rcases mem_union.mp ht with h | h
            · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp h).1, hv'⟩)
              obtain ⟨x, hx⟩ := hcFin_meet Cb Ca hab.symm t (mem_sdiff.mp h).1 sa1 hsa1'.2
              exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
            · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Cc (mem_sdiff.mp h).1, hv'⟩)
              obtain ⟨x, hx⟩ := hcFin_meet Cc Ca hac.symm t (mem_sdiff.mp h).1 sa1 hsa1'.2
              exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
          (fun t ht => by
            rcases mem_union.mp ht with h | h
            · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp h).1, hv'⟩)
              obtain ⟨x, hx⟩ := hcFin_meet Cb Ca hab.symm t (mem_sdiff.mp h).1 sa2 hsa2'.2
              exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
            · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Cc (mem_sdiff.mp h).1, hv'⟩)
              obtain ⟨x, hx⟩ := hcFin_meet Cc Ca hac.symm t (mem_sdiff.mp h).1 sa2 hsa2'.2
              exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
      rw [card_union_of_disjoint hQbc_disj] at hQbc_le4
      have hspa : Qa.card + 2 = (cFin Ca).card := by
        have h := card_sdiff_add_card_inter (cFin Ca) star; rw [inter_comm, ha2] at h; exact h
      have hspb : Qb.card + 1 = (cFin Cb).card := by
        have h := card_sdiff_add_card_inter (cFin Cb) star; rw [inter_comm, hb1] at h; exact h
      have hspc : Qc.card + 1 = (cFin Cc).card := by
        have h := card_sdiff_add_card_inter (cFin Cc) star; rw [inter_comm, hc1] at h; exact h
      -- Check: Qb.card + Qc.card = 4 and Qa.card ∈ {3, 4}, AND Qb.card = 2, Qc.card = 2 (or Qb = 4, Qc = 0)!
      have hQa_ge3 : 3 ≤ Qa.card := by omega
      have hQbc_eq4 : Qb.card + Qc.card = 4 := by
        by_cases hH12' : H.card = 12
        · omega
        · have hH11 : H.card = 11 := by omega
          have hq3 : oddComps.card = 3 := by omega
          have hodd_a : Odd (cFin Ca).card := by
            have heq : oddComps = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcomp3, hq3])
            exact (mem_filter.mp (show Ca ∈ oddComps by rw [heq]; exact mem_univ Ca)).2
          obtain ⟨m, hm⟩ := hodd_a
          omega
      -- Every t ∈ Qb lives in sa1.erase v ∪ sa2.erase v ∪ sc.erase v; every u ∈ Qc lives in sa1.erase v ∪ sa2.erase v ∪ sb.erase v!
      have hQb_sub (t : Block) (ht : t ∈ Qb) : t ⊆ sa1.erase v ∪ sa2.erase v ∪ sc.erase v := by
        have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp ht).1, h⟩)
        have hsp : (star \ cFin Cb).card = 3 := by have := card_sdiff_add_card_inter star (cFin Cb); omega
        intro x hx
        obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp ((hB_out_star (mem_sdiff.mp ht).1 hv).2 hsp hx)
        have hxv : x ≠ v := fun h => hv (h ▸ hx)
        have hstar_s := (mem_sdiff.mp hs).1
        let Cs := G.connectedComponentMk ⟨s, (mem_filter.mp hstar_s).1⟩
        have hsCs : s ∈ cFin Cs := mem_image.mpr ⟨⟨s, (mem_filter.mp hstar_s).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hneCb : Cs ≠ Cb := fun h => (mem_sdiff.mp hs).2 (h ▸ hsCs)
        have h2 : ({Ca, Cb, Cc} : Finset Comp) = univ :=
          eq_of_subset_of_card_le (subset_univ _) (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, card_univ, hcomp3])
        have h3 : Cs ∈ ({Ca, Cb, Cc} : Finset Comp) := h2.symm ▸ mem_univ Cs
        simp only [mem_insert, mem_singleton] at h3
        rcases h3 with hCs | hCs | hCs
        · rw [hCs] at hsCs
          have : s ∈ star ∩ cFin Ca := mem_inter.mpr ⟨hstar_s, hsCs⟩
          rw [hsa_eq] at this; rcases mem_insert.mp this with rfl | h'
          · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hxv, hxs⟩))
          · rw [mem_singleton.mp h'] at hxs; exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩))
        · exact (hneCb hCs).elim
        · rw [hCs] at hsCs
          have : s ∈ star ∩ cFin Cc := mem_inter.mpr ⟨hstar_s, hsCs⟩
          have hsc_eq : star ∩ cFin Cc = {sc} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsc) (by rw [hc1, card_singleton])).symm
          rw [hsc_eq] at this; rw [mem_singleton.mp this] at hxs; exact mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩)
      have hQc_sub (u : Block) (hu : u ∈ Qc) : u ⊆ sa1.erase v ∪ sa2.erase v ∪ sb.erase v := by
        have hv : v ∉ u := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨hcFin_sub Cc (mem_sdiff.mp hu).1, h⟩)
        have hsp : (star \ cFin Cc).card = 3 := by have := card_sdiff_add_card_inter star (cFin Cc); omega
        intro x hx
        obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp ((hB_out_star (mem_sdiff.mp hu).1 hv).2 hsp hx)
        have hxv : x ≠ v := fun h => hv (h ▸ hx)
        have hstar_s := (mem_sdiff.mp hs).1
        let Cs := G.connectedComponentMk ⟨s, (mem_filter.mp hstar_s).1⟩
        have hsCs : s ∈ cFin Cs := mem_image.mpr ⟨⟨s, (mem_filter.mp hstar_s).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hneCc : Cs ≠ Cc := fun h => (mem_sdiff.mp hs).2 (h ▸ hsCs)
        have h2 : ({Ca, Cb, Cc} : Finset Comp) = univ :=
          eq_of_subset_of_card_le (subset_univ _) (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, card_univ, hcomp3])
        have h3 : Cs ∈ ({Ca, Cb, Cc} : Finset Comp) := h2.symm ▸ mem_univ Cs
        simp only [mem_insert, mem_singleton] at h3
        rcases h3 with hCs | hCs | hCs
        · rw [hCs] at hsCs
          have : s ∈ star ∩ cFin Ca := mem_inter.mpr ⟨hstar_s, hsCs⟩
          rw [hsa_eq] at this; rcases mem_insert.mp this with rfl | h'
          · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hxv, hxs⟩))
          · rw [mem_singleton.mp h'] at hxs; exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩))
        · rw [hCs] at hsCs
          have : s ∈ star ∩ cFin Cb := mem_inter.mpr ⟨hstar_s, hsCs⟩
          have hsb_eq : star ∩ cFin Cb = {sb} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsb) (by rw [hb1, card_singleton])).symm
          rw [hsb_eq] at this; rw [mem_singleton.mp this] at hxs; exact mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩)
        · exact (hneCc hCs).elim
      -- Show Qa ⊆ star.biUnion id! First prove Qb.card = 2 ∧ Qc.card = 2!
      have hQb2_Qc2 : Qb.card = 2 ∧ Qc.card = 2 := by
        have hQb_even : Even Qb.card ∧ Even Qc.card := by
          by_cases hH12' : H.card = 12
          · -- Since h12_s is false, Cb and Cc both have card ≥ 2; Ca has card = 2 + 4 = 6 (even), so Cb, Cc are the 2 ODD components!
            have hQa4 : Qa.card = 4 := by omega
            have hCa_even : ¬ Odd (cFin Ca).card := by rw [Nat.not_odd_iff_even]; exact ⟨3, by omega⟩
            have hCb_odd : Odd (cFin Cb).card := by
              by_contra hno
              have hsub : oddComps ⊆ {Cc} := fun D hD => by
                have h2 : ({Ca, Cb, Cc} : Finset Comp) = univ :=
                  eq_of_subset_of_card_le (subset_univ _) (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, card_univ, hcomp3])
                have h3 : D ∈ ({Ca, Cb, Cc} : Finset Comp) := h2.symm ▸ mem_univ D
                simp only [mem_insert, mem_singleton] at h3 ⊢
                rcases h3 with rfl | rfl | rfl
                · exact (hCa_even (mem_filter.mp hD).2).elim
                · exact (hno (mem_filter.mp hD).2).elim
                · rfl
              have := (card_le_card hsub).trans (le_of_eq (card_singleton Cc)); omega
            have hCc_odd : Odd (cFin Cc).card := by
              by_contra hno
              have hsub : oddComps ⊆ {Cb} := fun D hD => by
                have h2 : ({Ca, Cb, Cc} : Finset Comp) = univ :=
                  eq_of_subset_of_card_le (subset_univ _) (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, card_univ, hcomp3])
                have h3 : D ∈ ({Ca, Cb, Cc} : Finset Comp) := h2.symm ▸ mem_univ D
                simp only [mem_insert, mem_singleton] at h3 ⊢
                rcases h3 with rfl | rfl | rfl
                · exact (hCa_even (mem_filter.mp hD).2).elim
                · rfl
                · exact (hno (mem_filter.mp hD).2).elim
              have := (card_le_card hsub).trans (le_of_eq (card_singleton Cb)); omega
            obtain ⟨mb, hmb⟩ := hCb_odd; obtain ⟨mc, hmc⟩ := hCc_odd
            exact ⟨⟨mb, by omega⟩, ⟨mc, by omega⟩⟩
          · have hq3 : oddComps.card = 3 := by omega
            have heq : oddComps = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcomp3, hq3])
            obtain ⟨mb, hmb⟩ := (mem_filter.mp (show Cb ∈ oddComps by rw [heq]; exact mem_univ Cb)).2
            obtain ⟨mc, hmc⟩ := (mem_filter.mp (show Cc ∈ oddComps by rw [heq]; exact mem_univ Cc)).2
            exact ⟨⟨mb, by omega⟩, ⟨mc, by omega⟩⟩
        -- If Qb.card = 4 (so Qc.card = 0), then every t ∈ Qa meets sc.erase v (size 2) AND all 4 triples of Qb!
        -- Wait: 4 triples of Qb in K_{2,2,2} on (sa1.erase v, sa2.erase v, sc.erase v) → each of Qa meets sc.erase v AND sb.erase v,
        -- AND has to meet all 4 triples of Qb — impossible since for any x ∈ sc.erase v, 2 triples of Qb miss x and form a matching on sa1 × sa2!
        -- Actually even simpler: 4 triples in Qb cover ALL 4 pairs (sa1 × sc) and (sa2 × sc), and Qa has ≥ 3 triples hitting sc.erase v (size 2),
        -- so some vertex u ∈ sc.erase v lies in ≥ 2 triples of Qa AND 2 triples of Qb AND sc itself → td H u ≥ 1 + 2 + 2 = 5... wait,
        -- check u ∈ sc.erase v: Qa meets sb.erase v (size 2) AND sc.erase v, while Qb lives in sa1 ∪ sa2 ∪ sc!
        -- Actually check k222_pair_budget on (sa1.erase v, sa2.erase v, sc.erase v) with Q = Qb (4 triples!) and R = Qa!
        -- Wait: each t ∈ Qa only meets sc.erase v (1 of the 3), unless t also meets sa1 or sa2!
        -- Let's check directly: if Qb.card = 4, then EVERY u ∈ sc.erase v has deg_Qb(u) = 2 (sum = 4, each ≤ 2 by k2_vertex_deg_le2 with sa1)!
        -- So for ANY t ∈ Qa: t hits ONE vertex u ∈ sc.erase v, so t MISSES the other vertex u' ∈ sc.erase v!
        -- The 2 triples q1, q2 ∈ Qb hitting u' MUST be met by t at their sa1/sa2 vertices!
        -- Since q1, q2 BOTH contain u', by linearity q1 \ {u'} and q2 \ {u'} are DISJOINT 2-sets in sa1 ∪ sa2!
        -- Wait: t has ONLY ONE vertex left outside (sb.erase v ∪ sc.erase v)!! One vertex CANNOT hit TWO DISJOINT sets q1\{u'} and q2\{u'}!
        -- CONTRADICTION!!
        have hno_4 (Qb' Qc' : Space) (Cb' Cc' : Comp) (hab' : Ca ≠ Cb') (hac' : Ca ≠ Cc') (hbc' : Cb' ≠ Cc')
            (sb' sc' : Block) (hsb' : sb' ∈ star ∧ sb' ∈ cFin Cb') (hsc' : sc' ∈ star ∧ sc' ∈ cFin Cc')
            (hQb'_def : Qb' = cFin Cb' \ star) (hQb'4 : Qb'.card = 4)
            (hQb'_sub : ∀ t ∈ Qb', t ⊆ sa1.erase v ∪ sa2.erase v ∪ sc'.erase v) : False := by
          have hs_ca1 : sc' ≠ sa1 := fun h => disjoint_left.mp (hcFin_disj Cc' Ca hac'.symm) hsc'.2 (h ▸ hsa1'.2)
          have hs_ca2 : sc' ≠ sa2 := fun h => disjoint_left.mp (hcFin_disj Cc' Ca hac'.symm) hsc'.2 (h ▸ hsa2'.2)
          have hs_cb : sc' ≠ sb' := fun h => disjoint_left.mp (hcFin_disj Cc' Cb' hbc'.symm) hsc'.2 (h ▸ hsb'.2)
          obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < Qa.card)
          have hvt0 : v ∉ t0 := fun h => (mem_sdiff.mp ht0).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht0).1, h⟩)
          obtain ⟨xb, hxb⟩ := hcFin_meet Ca Cb' hab' t0 (mem_sdiff.mp ht0).1 sb' hsb'.2
          obtain ⟨xc, hxc⟩ := hcFin_meet Ca Cc' hac' t0 (mem_sdiff.mp ht0).1 sc' hsc'.2
          have hxb_er : xb ∈ sb'.erase v := mem_erase.mpr ⟨fun h => hvt0 (h ▸ (mem_inter.mp hxb).1), (mem_inter.mp hxb).2⟩
          have hxc_er : xc ∈ sc'.erase v := mem_erase.mpr ⟨fun h => hvt0 (h ▸ (mem_inter.mp hxc).1), (mem_inter.mp hxc).2⟩
          have hxbc_ne : xb ≠ xc := fun h => disjoint_left.mp (hstar_er_disj hsb'.1 hsc'.1 hs_cb.symm) hxb_er (h ▸ hxc_er)
          obtain ⟨xc', hxc'_eq⟩ := card_eq_one.mp (show ((sc'.erase v).erase xc).card = 1 by
            rw [card_erase_of_mem hxc_er, hstar_er2 hsc'.1])
          have hxc'_mem : xc' ∈ (sc'.erase v).erase xc := by rw [hxc'_eq]; simp
          have hxc'_ne : xc' ≠ xc := (mem_erase.mp hxc'_mem).1
          have hxc'_er : xc' ∈ sc'.erase v := (mem_erase.mp hxc'_mem).2
          -- At most 2 triples of Qb' contain xc (by k2_vertex_deg_le2 with sa1.erase v)!
          have hQb'_hit (q : Block) (hq : q ∈ Qb') (s : Block) (hs : s ∈ cFin Ca) : (q ∩ s.erase v).Nonempty := by
            have hvq : v ∉ q := fun h => (mem_sdiff.mp (hQb'_def ▸ hq)).2 (mem_filter.mpr ⟨hcFin_sub Cb' (mem_sdiff.mp (hQb'_def ▸ hq)).1, h⟩)
            obtain ⟨x, hx⟩ := hcFin_meet Cb' Ca hab'.symm q (mem_sdiff.mp (hQb'_def ▸ hq)).1 s hs
            exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hvq (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
          have hdeg_xc : (Qb'.filter (xc ∈ ·)).card ≤ 2 :=
            k2_vertex_deg_le2 ((filter_subset _ _).trans (hQb'_def ▸ sdiff_subset.trans (hcFin_sub Cb'))) hHlin
              (le_of_eq (hstar_er2 hsa1'.1))
              (fun h => disjoint_left.mp (hstar_er_disj hsc'.1 hsa1'.1 hs_ca1) hxc_er h)
              (fun q hq => (mem_filter.mp hq).2) (fun q hq => hQb'_hit q (mem_filter.mp hq).1 sa1 hsa1'.2)
          -- Every q ∈ Qb' meets sc'.erase v = {xc, xc'}, so at least 2 triples of Qb' contain xc' and miss xc!
          have hsub_xc' : Qb' \ Qb'.filter (xc ∈ ·) ⊆ Qb'.filter (xc' ∈ ·) := by
            intro q hq
            obtain ⟨hqQ, hqno⟩ := mem_sdiff.mp hq
            have hvq : v ∉ q := fun h => (mem_sdiff.mp (hQb'_def ▸ hqQ)).2 (mem_filter.mpr ⟨hcFin_sub Cb' (mem_sdiff.mp (hQb'_def ▸ hqQ)).1, h⟩)
            obtain ⟨x, hx⟩ := hcFin_meet Cb' Cc' hbc' q (mem_sdiff.mp (hQb'_def ▸ hqQ)).1 sc' hsc'.2
            have hx_er : x ∈ sc'.erase v := mem_erase.mpr ⟨fun h => hvq (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
            have hx_ne : x ≠ xc := fun h => hqno (mem_filter.mpr ⟨hqQ, h ▸ (mem_inter.mp hx).1⟩)
            have hx_eq : x = xc' := mem_singleton.mp (hxc'_eq ▸ mem_erase.mpr ⟨hx_ne, hx_er⟩)
            exact mem_filter.mpr ⟨hqQ, hx_eq ▸ (mem_inter.mp hx).1⟩
          have hge2 : 2 ≤ (Qb'.filter (xc' ∈ ·)).card := by
            have h1 := card_sdiff_add_card_eq_card (filter_subset (xc ∈ ·) Qb')
            have h2 := card_le_card hsub_xc'
            omega
          obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < (Qb'.filter (xc' ∈ ·)).card)
          have hq1' := mem_filter.mp hq1; have hq2' := mem_filter.mp hq2
          -- t0 must meet BOTH q1 and q2! Since t0 has card 3 and contains xb ∈ sb'.erase v and xc ∈ sc'.erase v,
          -- and neither xb nor xc lies in q1 or q2 (xb ∉ sa1∪sa2∪sc', and xc ∉ q1 since xc'∈q1 and linear with sc'!),
          -- t0's ONLY remaining vertex z must lie in BOTH q1 and q2 — forcing {xc', z} ⊆ q1 ∩ q2, contradicting linearity!
          have hno_xb (q : Block) (hq : q ∈ Qb') : xb ∉ q := fun h => by
            have h1 := hQb'_sub q hq h
            rcases mem_union.mp h1 with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1
              · exact disjoint_left.mp (hstar_er_disj hsb'.1 hsa1'.1
                  (fun he => disjoint_left.mp (hcFin_disj Cb' Ca hab'.symm) hsb'.2 (he ▸ hsa1'.2))) hxb_er h1
              · exact disjoint_left.mp (hstar_er_disj hsb'.1 hsa2'.1
                  (fun he => disjoint_left.mp (hcFin_disj Cb' Ca hab'.symm) hsb'.2 (he ▸ hsa2'.2))) hxb_er h1
            · exact disjoint_left.mp (hstar_er_disj hsb'.1 hsc'.1 hs_cb.symm) hxb_er h1
          have hno_xc (q : Block) (hq : q ∈ Qb') (hxc'_q : xc' ∈ q) : xc ∉ q := fun h => by
            have hqH := hcFin_sub Cb' (mem_sdiff.mp (hQb'_def ▸ hq)).1
            have hq_ne : q ≠ sc' := fun he => disjoint_left.mp (hcFin_disj Cb' Cc' hbc') (mem_sdiff.mp (hQb'_def ▸ hq)).1 (he ▸ hsc'.2)
            have hsub : ({xc, xc'} : Block) ⊆ q ∩ sc' := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_inter.mpr ⟨h, (mem_erase.mp hxc_er).2⟩
              · exact mem_inter.mpr ⟨hxc'_q, (mem_erase.mp hxc'_er).2⟩
            have hc := (card_le_card hsub).trans (hHlin q hqH sc' (mem_filter.mp hsc'.1).1 hq_ne)
            rw [card_pair hxc'_ne.symm] at hc; omega
          obtain ⟨z1, hz1⟩ := hcFin_meet Ca Cb' hab' t0 (mem_sdiff.mp ht0).1 q1 (mem_sdiff.mp (hQb'_def ▸ hq1'.1)).1
          obtain ⟨z2, hz2⟩ := hcFin_meet Ca Cb' hab' t0 (mem_sdiff.mp ht0).1 q2 (mem_sdiff.mp (hQb'_def ▸ hq2'.1)).1
          have hz1_t0 := (mem_inter.mp hz1).1; have hz1_q1 := (mem_inter.mp hz1).2
          have hz2_t0 := (mem_inter.mp hz2).1; have hz2_q2 := (mem_inter.mp hz2).2
          have hz1_in : z1 ∈ (t0.erase xb).erase xc :=
            mem_erase.mpr ⟨fun h => hno_xc q1 hq1'.1 hq1'.2 (h ▸ hz1_q1),
              mem_erase.mpr ⟨fun h => hno_xb q1 hq1'.1 (h ▸ hz1_q1), hz1_t0⟩⟩
          have hz2_in : z2 ∈ (t0.erase xb).erase xc :=
            mem_erase.mpr ⟨fun h => hno_xc q2 hq2'.1 hq2'.2 (h ▸ hz2_q2),
              mem_erase.mpr ⟨fun h => hno_xb q2 hq2'.1 (h ▸ hz2_q2), hz2_t0⟩⟩
          have hcard1 : ((t0.erase xb).erase xc).card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hxbc_ne.symm, (mem_inter.mp hxc).1⟩),
                card_erase_of_mem (mem_inter.mp hxb).1, hH3 t0 (hcFin_sub Ca (mem_sdiff.mp ht0).1)]
          have hz12 : z1 = z2 := card_le_one.mp (le_of_eq hcard1) z1 hz1_in z2 hz2_in
          have hz_ne_xc' : z1 ≠ xc' := fun h => by
            -- xc' ∈ t0 AND xc ∈ t0 → {xc, xc'} ⊆ t0 ∩ sc', contradicting linearity!
            have ht0_ne : t0 ≠ sc' := fun he => disjoint_left.mp (hcFin_disj Ca Cc' hac') (mem_sdiff.mp ht0).1 (he ▸ hsc'.2)
            have hsub : ({xc, xc'} : Block) ⊆ t0 ∩ sc' := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_inter.mpr ⟨(mem_inter.mp hxc).1, (mem_erase.mp hxc_er).2⟩
              · exact mem_inter.mpr ⟨h ▸ hz1_t0, (mem_erase.mp hxc'_er).2⟩
            have hc := (card_le_card hsub).trans (hHlin t0 (hcFin_sub Ca (mem_sdiff.mp ht0).1) sc' (mem_filter.mp hsc'.1).1 ht0_ne)
            rw [card_pair hxc'_ne.symm] at hc; omega
          have hsub : ({xc', z1} : Block) ⊆ q1 ∩ q2 := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_inter.mpr ⟨hq1'.2, hq2'.2⟩
            · exact mem_inter.mpr ⟨hz1_q1, hz12 ▸ hz2_q2⟩
          have hc := (card_le_card hsub).trans
            (hHlin q1 (hcFin_sub Cb' (mem_sdiff.mp (hQb'_def ▸ hq1'.1)).1)
                   q2 (hcFin_sub Cb' (mem_sdiff.mp (hQb'_def ▸ hq2'.1)).1) hq12)
          rw [card_pair hz_ne_xc'.symm] at hc; omega
        obtain ⟨mb, hmb⟩ := hQb_even.1; obtain ⟨mc, hmc⟩ := hQb_even.2
        by_cases hb4 : Qb.card = 4
        · exact (hno_4 Qb Qc Cb Cc hab hac hbc sb sc hsb' hsc' rfl hb4 hQb_sub).elim
        · by_cases hc4 : Qc.card = 4
          · exact (hno_4 Qc Qb Cc Cb hac hab hbc.symm sc sb hsc' hsb' rfl hc4 hQc_sub).elim
          · omega
      -- Now Qb.card = 2 and Qc.card = 2! Show EVERY t ∈ Qa lies in star.biUnion id!
      -- Proof: the 2 triples q1, q2 of Qb must hit DIFFERENT vertices of sc.erase v!
      -- (If both hit the same u1 ∈ sc.erase v, then since Qa.card ≥ 3 and at most 2 of Qa hit u1,
      -- some t ∈ Qa misses u1 → t's single remaining vertex outside sb∪sc must hit BOTH disjoint pairs q1\{u1}, q2\{u1}!)
      have hQa_sub_star : ∀ t ∈ Qa, t ⊆ star.biUnion id := by
        obtain ⟨q1, q2, hq12, hQb_eq⟩ := card_eq_two.mp hQb2_Qc2.1
        have hq1 : q1 ∈ Qb := by rw [hQb_eq]; simp
        have hq2 : q2 ∈ Qb := by rw [hQb_eq]; simp
        have hsc_a1 : sc ≠ sa1 := fun h => disjoint_left.mp (hcFin_disj Cc Ca hac.symm) hsc'.2 (h ▸ hsa1'.2)
        have hsc_a2 : sc ≠ sa2 := fun h => disjoint_left.mp (hcFin_disj Cc Ca hac.symm) hsc'.2 (h ▸ hsa2'.2)
        have hq_sc (q : Block) (hq : q ∈ Qb) : ∃ u ∈ sc.erase v, u ∈ q := by
          have hvq : v ∉ q := fun h => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp hq).1, h⟩)
          obtain ⟨u, hu⟩ := hcFin_meet Cb Cc hbc q (mem_sdiff.mp hq).1 sc hsc'.2
          exact ⟨u, mem_erase.mpr ⟨fun h => hvq (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩, (mem_inter.mp hu).1⟩
        obtain ⟨u1, hu1_er, hu1_q1⟩ := hq_sc q1 hq1
        obtain ⟨u2, hu2_er, hu2_q2⟩ := hq_sc q2 hq2
        have hu12 : u1 ≠ u2 := by
          rintro rfl
          -- Both q1 and q2 contain u1 ∈ sc.erase v!
          -- Since Qa.card ≥ 3 and at most 2 triples of Qa contain u1 (by k2_vertex_deg_le2 with sb.erase v),
          -- pick t0 ∈ Qa with u1 ∉ t0!
          have hdeg_u1 : (Qa.filter (u1 ∈ ·)).card ≤ 2 :=
            k2_vertex_deg_le2 ((filter_subset _ _).trans (sdiff_subset.trans (hcFin_sub Ca))) hHlin
              (le_of_eq (hstar_er2 hsb'.1))
              (fun h => disjoint_left.mp (hstar_er_disj hsc'.1 hsb'.1 hsbc.symm) hu1_er h)
              (fun t ht => (mem_filter.mp ht).2)
              (fun t ht => by
                have htQ := (mem_filter.mp ht).1
                have hv : v ∉ t := fun h => (mem_sdiff.mp htQ).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp htQ).1, h⟩)
                obtain ⟨x, hx⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp htQ).1 sb hsb'.2
                exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
          obtain ⟨t0, ht0⟩ := card_pos.mp (by
            have := card_sdiff_add_card_eq_card (filter_subset (u1 ∈ ·) Qa); omega : 0 < (Qa \ Qa.filter (u1 ∈ ·)).card)
          obtain ⟨ht0Q, ht0_no⟩ := mem_sdiff.mp ht0
          have hu1_not_t0 : u1 ∉ t0 := fun h => ht0_no (mem_filter.mpr ⟨ht0Q, h⟩)
          have hvt0 : v ∉ t0 := fun h => (mem_sdiff.mp ht0Q).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht0Q).1, h⟩)
          obtain ⟨xb, hxb⟩ := hcFin_meet Ca Cb hab t0 (mem_sdiff.mp ht0Q).1 sb hsb'.2
          obtain ⟨xc, hxc⟩ := hcFin_meet Ca Cc hac t0 (mem_sdiff.mp ht0Q).1 sc hsc'.2
          have hxb_er : xb ∈ sb.erase v := mem_erase.mpr ⟨fun h => hvt0 (h ▸ (mem_inter.mp hxb).1), (mem_inter.mp hxb).2⟩
          have hxc_er : xc ∈ sc.erase v := mem_erase.mpr ⟨fun h => hvt0 (h ▸ (mem_inter.mp hxc).1), (mem_inter.mp hxc).2⟩
          have hxbc_ne : xb ≠ xc := fun h => disjoint_left.mp (hstar_er_disj hsb'.1 hsc'.1 hsbc) hxb_er (h ▸ hxc_er)
          have hxc_ne_u1 : xc ≠ u1 := fun h => hu1_not_t0 (h ▸ (mem_inter.mp hxc).1)
          have hno_xb (q : Block) (hq : q ∈ Qb) : xb ∉ q := fun h => by
            have h1 := hQb_sub q hq h
            rcases mem_union.mp h1 with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1
              · exact disjoint_left.mp (hstar_er_disj hsb'.1 hsa1'.1
                  (fun he => disjoint_left.mp (hcFin_disj Cb Ca hab.symm) hsb'.2 (he ▸ hsa1'.2))) hxb_er h1
              · exact disjoint_left.mp (hstar_er_disj hsb'.1 hsa2'.1
                  (fun he => disjoint_left.mp (hcFin_disj Cb Ca hab.symm) hsb'.2 (he ▸ hsa2'.2))) hxb_er h1
            · exact disjoint_left.mp (hstar_er_disj hsb'.1 hsc'.1 hsbc) hxb_er h1
          have hno_xc (q : Block) (hq : q ∈ Qb) (hu1q : u1 ∈ q) : xc ∉ q := fun h => by
            have hqH := hcFin_sub Cb (mem_sdiff.mp hq).1
            have hq_ne : q ≠ sc := fun he => disjoint_left.mp (hcFin_disj Cb Cc hbc) (mem_sdiff.mp hq).1 (he ▸ hsc'.2)
            have hsub : ({xc, u1} : Block) ⊆ q ∩ sc := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_inter.mpr ⟨h, (mem_erase.mp hxc_er).2⟩
              · exact mem_inter.mpr ⟨hu1q, (mem_erase.mp hu1_er).2⟩
            have hc := (card_le_card hsub).trans (hHlin q hqH sc (mem_filter.mp hsc'.1).1 hq_ne)
            rw [card_pair hxc_ne_u1] at hc; omega
          obtain ⟨z1, hz1⟩ := hcFin_meet Ca Cb hab t0 (mem_sdiff.mp ht0Q).1 q1 (mem_sdiff.mp hq1).1
          obtain ⟨z2, hz2⟩ := hcFin_meet Ca Cb hab t0 (mem_sdiff.mp ht0Q).1 q2 (mem_sdiff.mp hq2).1
          have hz1_in : z1 ∈ (t0.erase xb).erase xc :=
            mem_erase.mpr ⟨fun h => hno_xc q1 hq1 hu1_q1 (h ▸ (mem_inter.mp hz1).2),
              mem_erase.mpr ⟨fun h => hno_xb q1 hq1 (h ▸ (mem_inter.mp hz1).2), (mem_inter.mp hz1).1⟩⟩
          have hz2_in : z2 ∈ (t0.erase xb).erase xc :=
            mem_erase.mpr ⟨fun h => hno_xc q2 hq2 hu2_q2 (h ▸ (mem_inter.mp hz2).2),
              mem_erase.mpr ⟨fun h => hno_xb q2 hq2 (h ▸ (mem_inter.mp hz2).2), (mem_inter.mp hz2).1⟩⟩
          have hcard1 : ((t0.erase xb).erase xc).card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hxbc_ne.symm, (mem_inter.mp hxc).1⟩),
                card_erase_of_mem (mem_inter.mp hxb).1, hH3 t0 (hcFin_sub Ca (mem_sdiff.mp ht0Q).1)]
          have hz12 : z1 = z2 := card_le_one.mp (le_of_eq hcard1) z1 hz1_in z2 hz2_in
          have hz_ne_u1 : z1 ≠ u1 := fun h => hu1_not_t0 (h ▸ (mem_inter.mp hz1).1)
          have hsub : ({u1, z1} : Block) ⊆ q1 ∩ q2 := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_inter.mpr ⟨hu1_q1, hu2_q2⟩
            · exact mem_inter.mpr ⟨(mem_inter.mp hz1).2, hz12 ▸ (mem_inter.mp hz2).2⟩
          have hc := (card_le_card hsub).trans
            (hHlin q1 (hcFin_sub Cb (mem_sdiff.mp hq1).1) q2 (hcFin_sub Cb (mem_sdiff.mp hq2).1) hq12)
          rw [card_pair hz_ne_u1.symm] at hc; omega
        -- Now u1 ≠ u2, so sc.erase v = {u1, u2}! Every t ∈ Qa misses at least one of {u1, u2} (linearity with sc!),
        -- so t must meet the corresponding q_i ∈ Qb in sa1.erase v ∪ sa2.erase v → t ⊆ star.biUnion id!
        intro t ht
        have hvt : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
        obtain ⟨xb, hxb⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp ht).1 sb hsb'.2
        obtain ⟨xc, hxc⟩ := hcFin_meet Ca Cc hac t (mem_sdiff.mp ht).1 sc hsc'.2
        have hxb_er : xb ∈ sb.erase v := mem_erase.mpr ⟨fun h => hvt (h ▸ (mem_inter.mp hxb).1), (mem_inter.mp hxb).2⟩
        have hxc_er : xc ∈ sc.erase v := mem_erase.mpr ⟨fun h => hvt (h ▸ (mem_inter.mp hxc).1), (mem_inter.mp hxc).2⟩
        have hxbc_ne : xb ≠ xc := fun h => disjoint_left.mp (hstar_er_disj hsb'.1 hsc'.1 hsbc) hxb_er (h ▸ hxc_er)
        have hnotboth : ¬ (u1 ∈ t ∧ u2 ∈ t) := fun ⟨h1, h2⟩ => by
          have ht_ne : t ≠ sc := fun he => disjoint_left.mp (hcFin_disj Ca Cc hac) (mem_sdiff.mp ht).1 (he ▸ hsc'.2)
          have hsub : ({u1, u2} : Block) ⊆ t ∩ sc := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_inter.mpr ⟨h1, (mem_erase.mp hu1_er).2⟩
            · exact mem_inter.mpr ⟨h2, (mem_erase.mp hu2_er).2⟩
          have hc := (card_le_card hsub).trans (hHlin t (hcFin_sub Ca (mem_sdiff.mp ht).1) sc (mem_filter.mp hsc'.1).1 ht_ne)
          rw [card_pair hu12] at hc; omega
        -- Pick q ∈ {q1, q2} whose sc-vertex u_q is NOT in t!
        have hex_z : ∃ z ∈ t, z ≠ xb ∧ z ≠ xc ∧ z ∈ star.biUnion id := by
          have get_z (q : Block) (hq : q ∈ Qb) (uq : V) (huq_er : uq ∈ sc.erase v) (huq_q : uq ∈ q) (huq_nott : uq ∉ t) :
              ∃ z ∈ t, z ≠ xb ∧ z ≠ xc ∧ z ∈ star.biUnion id := by
            obtain ⟨z, hz⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp ht).1 q (mem_sdiff.mp hq).1
            have hzt := (mem_inter.mp hz).1; have hzq := (mem_inter.mp hz).2
            have hz_sub := hQb_sub q hq hzq
            have hz_ne_xb : z ≠ xb := fun h => by
              rw [h] at hz_sub
              rcases mem_union.mp hz_sub with h1 | h1
              · rcases mem_union.mp h1 with h1 | h1
                · exact disjoint_left.mp (hstar_er_disj hsb'.1 hsa1'.1
                    (fun he => disjoint_left.mp (hcFin_disj Cb Ca hab.symm) hsb'.2 (he ▸ hsa1'.2))) hxb_er h1
                · exact disjoint_left.mp (hstar_er_disj hsb'.1 hsa2'.1
                    (fun he => disjoint_left.mp (hcFin_disj Cb Ca hab.symm) hsb'.2 (he ▸ hsa2'.2))) hxb_er h1
              · exact disjoint_left.mp (hstar_er_disj hsb'.1 hsc'.1 hsbc) hxb_er h1
            have hz_ne_xc : z ≠ xc := fun h => by
              subst h
              have hne : z ≠ uq := fun he => huq_nott (he ▸ hzt)
              have hq_ne : q ≠ sc := fun he => disjoint_left.mp (hcFin_disj Cb Cc hbc) (mem_sdiff.mp hq).1 (he ▸ hsc'.2)
              have hsub : ({z, uq} : Block) ⊆ q ∩ sc := by
                intro w hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact mem_inter.mpr ⟨hzq, (mem_erase.mp hxc_er).2⟩
                · exact mem_inter.mpr ⟨huq_q, (mem_erase.mp huq_er).2⟩
              have hc := (card_le_card hsub).trans (hHlin q (hcFin_sub Cb (mem_sdiff.mp hq).1) sc (mem_filter.mp hsc'.1).1 hq_ne)
              rw [card_pair hne] at hc; omega
            have hz_star : z ∈ star.biUnion id := by
              rcases mem_union.mp hz_sub with h1 | h1
              · rcases mem_union.mp h1 with h1 | h1
                · exact mem_biUnion.mpr ⟨sa1, hsa1'.1, (mem_erase.mp h1).2⟩
                · exact mem_biUnion.mpr ⟨sa2, hsa2'.1, (mem_erase.mp h1).2⟩
              · exact mem_biUnion.mpr ⟨sc, hsc'.1, (mem_erase.mp h1).2⟩
            exact ⟨z, hzt, hz_ne_xb, hz_ne_xc, hz_star⟩
          by_cases hu1t : u1 ∈ t
          · exact get_z q2 hq2 u2 hu2_er hu2_q2 (fun h => hnotboth ⟨hu1t, h⟩)
          · exact get_z q1 hq1 u1 hu1_er hu1_q1 hu1t
        obtain ⟨z, hzt, hzxb, hzxc, hzstar⟩ := hex_z
        have hteq : t = {xb, xc, z} := (eq_of_subset_of_card_le
          (by simp [insert_subset_iff, (mem_inter.mp hxb).1, (mem_inter.mp hxc).1, hzt])
          (by rw [card_insert_of_notMem (by simp [hxbc_ne, hzxb.symm]), card_pair hzxc.symm,
                  hH3 t (hcFin_sub Ca (mem_sdiff.mp ht).1)])).symm
        rw [hteq]
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_biUnion.mpr ⟨sb, hsb'.1, (mem_inter.mp hxb).2⟩,
               mem_biUnion.mpr ⟨sc, hsc'.1, (mem_inter.mp hxc).2⟩, hzstar⟩
      -- Therefore ALL of H lies inside V9 := star.biUnion id (card 9)!
      let V9 : Block := star.biUnion id
      have hV9_card : V9.card = 9 := by dsimp [V9]; rw [hstar_union_card, hs4]
      have hH_sub_V9 : ∀ a ∈ H, a ⊆ V9 := fun a ha => by
        by_cases hva : v ∈ a
        · exact subset_biUnion_of_mem id (mem_filter.mpr ⟨ha, hva⟩)
        · let Ca' := G.connectedComponentMk ⟨a, ha⟩
          have haC : a ∈ cFin Ca' := mem_image.mpr ⟨⟨a, ha⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          have h2 : ({Ca, Cb, Cc} : Finset Comp) = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, card_univ, hcomp3])
          have h3 : Ca' ∈ ({Ca, Cb, Cc} : Finset Comp) := h2.symm ▸ mem_univ Ca'
          simp only [mem_insert, mem_singleton] at h3
          have hns : a ∉ star := fun h => hva (mem_filter.mp h).2
          rcases h3 with rfl | rfl | rfl
          · exact hQa_sub_star a (mem_sdiff.mpr ⟨haC, hns⟩)
          · intro x hx
            have h1 := hQb_sub a (mem_sdiff.mpr ⟨haC, hns⟩) hx
            rcases mem_union.mp h1 with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1
              · exact mem_biUnion.mpr ⟨sa1, hsa1'.1, (mem_erase.mp h1).2⟩
              · exact mem_biUnion.mpr ⟨sa2, hsa2'.1, (mem_erase.mp h1).2⟩
            · exact mem_biUnion.mpr ⟨sc, hsc'.1, (mem_erase.mp h1).2⟩
          · intro x hx
            have h1 := hQc_sub a (mem_sdiff.mpr ⟨haC, hns⟩) hx
            rcases mem_union.mp h1 with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1
              · exact mem_biUnion.mpr ⟨sa1, hsa1'.1, (mem_erase.mp h1).2⟩
              · exact mem_biUnion.mpr ⟨sa2, hsa2'.1, (mem_erase.mp h1).2⟩
            · exact mem_biUnion.mpr ⟨sb, hsb'.1, (mem_erase.mp h1).2⟩
      -- If H.card = 12, contradiction with hfull (9 < 12)!
      by_cases hH12' : H.card = 12
      · exfalso
        have hHKeq : H = K := eq_of_subset_of_card_le hHK (by omega)
        have hsub : H.biUnion id ⊆ V9 := biUnion_subset.mpr hH_sub_V9
        have hcap := card_le_card hsub
        rw [hV9_card, hHKeq, hfull (hHKeq ▸ hH12')] at hcap; omega
      -- Now H.card = 11! Every w ∈ V9 has 3 ≤ td H w!
      have hHV9_eq : H.biUnion id = V9 :=
        Subset.antisymm (biUnion_subset.mpr hH_sub_V9) (biUnion_subset_biUnion_of_subset_left id (filter_subset _ _))
      have hKH_le2 : (K \ H).card ≤ 2 := by
        have := card_sdiff_add_card_eq_card hHK; omega
      left
      refine ⟨H, hHK, hKH_le2, by rw [hHV9_eq, hV9_card], fun w hw => ?_⟩
      rw [hHV9_eq] at hw
      by_cases hwv : w = v
      · subst hwv; omega
      have htd_le4 (z : V) (hz : z ∈ V9) : (H.filter (z ∈ ·)).card ≤ 4 := by
        have := hdeg_on_sub V9 hH_sub_V9 z hz; omega
      -- Helper: if R ⊆ H \ star has R.card ≥ 5 and every t ∈ R meets s.erase v (s ∈ star, w ∈ s.erase v), then td H w ≥ 3!
      have h_ge3_of_R (R : Space) (hRH : R ⊆ H \ star) (hR5 : 5 ≤ R.card)
          (s : Block) (hs : s ∈ star) (hws : w ∈ s) (hhitR : ∀ t ∈ R, (t ∩ s.erase v).Nonempty) :
          3 ≤ (H.filter (w ∈ ·)).card := by
        obtain ⟨w', hsw_eq⟩ := card_eq_one.mp (show ((s.erase v).erase w).card = 1 by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hwv, hws⟩), hstar_er2 hs])
        have hw'_in : w' ∈ (s.erase v).erase w := by rw [hsw_eq]; simp
        have hw'_s : w' ∈ s := (mem_erase.mp (mem_erase.mp hw'_in).2).2
        have hpair : s.erase v = {w, w'} := by
          ext x; simp only [mem_insert, mem_singleton]
          constructor
          · intro hx; by_cases hxw : x = w; exact Or.inl hxw
            right; exact mem_singleton.mp (hsw_eq ▸ mem_erase.mpr ⟨hxw, hx⟩)
          · rintro (rfl | rfl); exact mem_erase.mpr ⟨hwv, hws⟩; exact (mem_erase.mp hw'_in).2
        have hsplit : R.card ≤ (R.filter (w ∈ ·)).card + (R.filter (w' ∈ ·)).card := by
          have hsub : R ⊆ R.filter (w ∈ ·) ∪ R.filter (w' ∈ ·) := fun t ht => by
            obtain ⟨x, hx⟩ := hhitR t ht; have h1 := mem_inter.mp hx; rw [hpair] at h1
            rcases mem_insert.mp h1.2 with rfl | h2
            · exact mem_union_left _ (mem_filter.mpr ⟨ht, h1.1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨ht, (mem_singleton.mp h2) ▸ h1.1⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hge (z : V) (hzs : z ∈ s) : 1 + (R.filter (z ∈ ·)).card ≤ (H.filter (z ∈ ·)).card := by
          have hsub : insert s (R.filter (z ∈ ·)) ⊆ H.filter (z ∈ ·) := by
            rw [insert_subset_iff]
            exact ⟨mem_filter.mpr ⟨(mem_filter.mp hs).1, hzs⟩, fun t ht =>
              mem_filter.mpr ⟨(mem_sdiff.mp (hRH (mem_filter.mp ht).1)).1, (mem_filter.mp ht).2⟩⟩
          have hnot : s ∉ R.filter (z ∈ ·) := fun h => (mem_sdiff.mp (hRH (mem_filter.mp h).1)).2 hs
          have := card_le_card hsub; rw [card_insert_of_notMem hnot] at this; omega
        have hHw' : (H.filter (w' ∈ ·)).card ≤ 4 := htd_le4 w' (mem_biUnion.mpr ⟨s, hs, hw'_s⟩)
        have h1 := hge w hws; have h2 := hge w' hw'_s
        omega
      obtain ⟨sw, hsw, hws⟩ := mem_biUnion.mp hw
      dsimp only [id] at hws
      have hsw_in : sw = sa1 ∨ sw = sa2 ∨ sw = sb ∨ sw = sc := by
        let Cs := G.connectedComponentMk ⟨sw, (mem_filter.mp hsw).1⟩
        have hsCs : sw ∈ cFin Cs := mem_image.mpr ⟨⟨sw, (mem_filter.mp hsw).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have h2 : ({Ca, Cb, Cc} : Finset Comp) = univ :=
          eq_of_subset_of_card_le (subset_univ _) (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, card_univ, hcomp3])
        have h3 : Cs ∈ ({Ca, Cb, Cc} : Finset Comp) := h2.symm ▸ mem_univ Cs
        simp only [mem_insert, mem_singleton] at h3
        rcases h3 with hCs | hCs | hCs
        · rw [hCs] at hsCs
          have : sw ∈ star ∩ cFin Ca := mem_inter.mpr ⟨hsw, hsCs⟩
          rw [hsa_eq] at this; rcases mem_insert.mp this with rfl | h'; exact Or.inl rfl
          exact Or.inr (Or.inl (mem_singleton.mp h'))
        · rw [hCs] at hsCs
          have : sw ∈ star ∩ cFin Cb := mem_inter.mpr ⟨hsw, hsCs⟩
          have heq : star ∩ cFin Cb = {sb} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsb) (by rw [hb1, card_singleton])).symm
          rw [heq] at this; exact Or.inr (Or.inr (Or.inl (mem_singleton.mp this)))
        · rw [hCs] at hsCs
          have : sw ∈ star ∩ cFin Cc := mem_inter.mpr ⟨hsw, hsCs⟩
          have heq : star ∩ cFin Cc = {sc} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsc) (by rw [hc1, card_singleton])).symm
          rw [heq] at this; exact Or.inr (Or.inr (Or.inr (mem_singleton.mp this)))
      rcases hsw_in with hsw_eq | hsw_eq | hsw_eq | hsw_eq
      · rw [hsw_eq] at hsw hws -- w ∈ sa1.erase v: Qb ∪ Qc has 4 triples hitting sa1.erase v AND sa2.erase v (at most 2 per vertex of sa1.erase v)!
        -- So BOTH vertices of sa1.erase v lie in EXACTLY 2 triples of Qb ∪ Qc → td H w ≥ 1 + 2 = 3!
        obtain ⟨w', hsw_eq⟩ := card_eq_one.mp (show ((sa1.erase v).erase w).card = 1 by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hwv, hws⟩), hstar_er2 hsa1'.1])
        have hw'_in : w' ∈ (sa1.erase v).erase w := by rw [hsw_eq]; simp
        have hw'_er : w' ∈ sa1.erase v := (mem_erase.mp hw'_in).2
        have hpair : sa1.erase v = {w, w'} := by
          ext x; simp only [mem_insert, mem_singleton]
          constructor
          · intro hx; by_cases hxw : x = w; exact Or.inl hxw
            right; exact mem_singleton.mp (hsw_eq ▸ mem_erase.mpr ⟨hxw, hx⟩)
          · rintro (rfl | rfl); exact mem_erase.mpr ⟨hwv, hws⟩; exact hw'_er
        have hhit_bc (t : Block) (ht : t ∈ Qb ∪ Qc) (s : Block) (hs : s ∈ cFin Ca) : (t ∩ s.erase v).Nonempty := by
          rcases mem_union.mp ht with h | h
          · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp h).1, hv'⟩)
            obtain ⟨x, hx⟩ := hcFin_meet Cb Ca hab.symm t (mem_sdiff.mp h).1 s hs
            exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
          · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Cc (mem_sdiff.mp h).1, hv'⟩)
            obtain ⟨x, hx⟩ := hcFin_meet Cc Ca hac.symm t (mem_sdiff.mp h).1 s hs
            exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
        have hdeg_w' : ((Qb ∪ Qc).filter (w' ∈ ·)).card ≤ 2 :=
          k2_vertex_deg_le2 ((filter_subset _ _).trans (union_subset (sdiff_subset.trans (hcFin_sub Cb)) (sdiff_subset.trans (hcFin_sub Cc))))
            hHlin (le_of_eq (hstar_er2 hsa2'.1))
            (fun h => disjoint_left.mp (hstar_er_disj hsa1'.1 hsa2'.1 hsa12) hw'_er h)
            (fun t ht => (mem_filter.mp ht).2) (fun t ht => hhit_bc t (mem_filter.mp ht).1 sa2 hsa2'.2)
        have hsplit : (Qb ∪ Qc).card ≤ ((Qb ∪ Qc).filter (w ∈ ·)).card + ((Qb ∪ Qc).filter (w' ∈ ·)).card := by
          have hsub : Qb ∪ Qc ⊆ (Qb ∪ Qc).filter (w ∈ ·) ∪ (Qb ∪ Qc).filter (w' ∈ ·) := fun t ht => by
            obtain ⟨x, hx⟩ := hhit_bc t ht sa1 hsa1'.2; have h1 := mem_inter.mp hx; rw [hpair] at h1
            rcases mem_insert.mp h1.2 with rfl | h2
            · exact mem_union_left _ (mem_filter.mpr ⟨ht, h1.1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨ht, (mem_singleton.mp h2) ▸ h1.1⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hsubH : insert sa1 ((Qb ∪ Qc).filter (w ∈ ·)) ⊆ H.filter (w ∈ ·) := by
          rw [insert_subset_iff]
          exact ⟨mem_filter.mpr ⟨(mem_filter.mp hsa1'.1).1, hws⟩, fun t ht =>
            mem_filter.mpr ⟨(mem_union.mp (mem_filter.mp ht).1).elim
              (fun h => hcFin_sub Cb (mem_sdiff.mp h).1) (fun h => hcFin_sub Cc (mem_sdiff.mp h).1), (mem_filter.mp ht).2⟩⟩
        have hnot : sa1 ∉ (Qb ∪ Qc).filter (w ∈ ·) := fun h =>
          (mem_union.mp (mem_filter.mp h).1).elim (fun h1 => (mem_sdiff.mp h1).2 hsa1'.1) (fun h1 => (mem_sdiff.mp h1).2 hsa1'.1)
        have hcard := card_le_card hsubH; rw [card_insert_of_notMem hnot] at hcard
        rw [card_union_of_disjoint hQbc_disj] at hsplit; omega
      · rw [hsw_eq] at hsw hws
        -- w ∈ sa2.erase v: exact same!
        obtain ⟨w', hsw_eq⟩ := card_eq_one.mp (show ((sa2.erase v).erase w).card = 1 by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hwv, hws⟩), hstar_er2 hsa2'.1])
        have hw'_in : w' ∈ (sa2.erase v).erase w := by rw [hsw_eq]; simp
        have hw'_er : w' ∈ sa2.erase v := (mem_erase.mp hw'_in).2
        have hpair : sa2.erase v = {w, w'} := by
          ext x; simp only [mem_insert, mem_singleton]
          constructor
          · intro hx; by_cases hxw : x = w; exact Or.inl hxw
            right; exact mem_singleton.mp (hsw_eq ▸ mem_erase.mpr ⟨hxw, hx⟩)
          · rintro (rfl | rfl); exact mem_erase.mpr ⟨hwv, hws⟩; exact hw'_er
        have hhit_bc (t : Block) (ht : t ∈ Qb ∪ Qc) (s : Block) (hs : s ∈ cFin Ca) : (t ∩ s.erase v).Nonempty := by
          rcases mem_union.mp ht with h | h
          · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp h).1, hv'⟩)
            obtain ⟨x, hx⟩ := hcFin_meet Cb Ca hab.symm t (mem_sdiff.mp h).1 s hs
            exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
          · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Cc (mem_sdiff.mp h).1, hv'⟩)
            obtain ⟨x, hx⟩ := hcFin_meet Cc Ca hac.symm t (mem_sdiff.mp h).1 s hs
            exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
        have hdeg_w' : ((Qb ∪ Qc).filter (w' ∈ ·)).card ≤ 2 :=
          k2_vertex_deg_le2 ((filter_subset _ _).trans (union_subset (sdiff_subset.trans (hcFin_sub Cb)) (sdiff_subset.trans (hcFin_sub Cc))))
            hHlin (le_of_eq (hstar_er2 hsa1'.1))
            (fun h => disjoint_left.mp (hstar_er_disj hsa2'.1 hsa1'.1 hsa12.symm) hw'_er h)
            (fun t ht => (mem_filter.mp ht).2) (fun t ht => hhit_bc t (mem_filter.mp ht).1 sa1 hsa1'.2)
        have hsplit : (Qb ∪ Qc).card ≤ ((Qb ∪ Qc).filter (w ∈ ·)).card + ((Qb ∪ Qc).filter (w' ∈ ·)).card := by
          have hsub : Qb ∪ Qc ⊆ (Qb ∪ Qc).filter (w ∈ ·) ∪ (Qb ∪ Qc).filter (w' ∈ ·) := fun t ht => by
            obtain ⟨x, hx⟩ := hhit_bc t ht sa2 hsa2'.2; have h1 := mem_inter.mp hx; rw [hpair] at h1
            rcases mem_insert.mp h1.2 with rfl | h2
            · exact mem_union_left _ (mem_filter.mpr ⟨ht, h1.1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨ht, (mem_singleton.mp h2) ▸ h1.1⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hsubH : insert sa2 ((Qb ∪ Qc).filter (w ∈ ·)) ⊆ H.filter (w ∈ ·) := by
          rw [insert_subset_iff]
          exact ⟨mem_filter.mpr ⟨(mem_filter.mp hsa2'.1).1, hws⟩, fun t ht =>
            mem_filter.mpr ⟨(mem_union.mp (mem_filter.mp ht).1).elim
              (fun h => hcFin_sub Cb (mem_sdiff.mp h).1) (fun h => hcFin_sub Cc (mem_sdiff.mp h).1), (mem_filter.mp ht).2⟩⟩
        have hnot : sa2 ∉ (Qb ∪ Qc).filter (w ∈ ·) := fun h =>
          (mem_union.mp (mem_filter.mp h).1).elim (fun h1 => (mem_sdiff.mp h1).2 hsa2'.1) (fun h1 => (mem_sdiff.mp h1).2 hsa2'.1)
        have hcard := card_le_card hsubH; rw [card_insert_of_notMem hnot] at hcard
        rw [card_union_of_disjoint hQbc_disj] at hsplit; omega
      · rw [hsw_eq] at hsw hws
        -- w ∈ sb.erase v: Qa ∪ Qc has 3 + 2 = 5 triples hitting sb.erase v!
        have hd : Disjoint Qa Qc := (hcFin_disj Ca Cc hac).mono sdiff_subset sdiff_subset
        exact h_ge3_of_R (Qa ∪ Qc)
          (union_subset (fun a ha => mem_sdiff.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩)
                        (fun a ha => mem_sdiff.mpr ⟨hcFin_sub Cc (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩))
          (by rw [card_union_of_disjoint hd]; omega) sb hsb'.1 hws fun t ht => by
            rcases mem_union.mp ht with h | h
            · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp h).1, hv'⟩)
              obtain ⟨x, hx⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp h).1 sb hsb'.2
              exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
            · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Cc (mem_sdiff.mp h).1, hv'⟩)
              obtain ⟨x, hx⟩ := hcFin_meet Cc Cb hbc.symm t (mem_sdiff.mp h).1 sb hsb'.2
              exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
      · rw [hsw_eq] at hsw hws
        -- w ∈ sc.erase v: Qa ∪ Qb has 3 + 2 = 5 triples hitting sc.erase v!
        have hd : Disjoint Qa Qb := (hcFin_disj Ca Cb hab).mono sdiff_subset sdiff_subset
        exact h_ge3_of_R (Qa ∪ Qb)
          (union_subset (fun a ha => mem_sdiff.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩)
                        (fun a ha => mem_sdiff.mpr ⟨hcFin_sub Cb (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩))
          (by rw [card_union_of_disjoint hd]; omega) sc hsc'.1 hws fun t ht => by
            rcases mem_union.mp ht with h | h
            · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp h).1, hv'⟩)
              obtain ⟨x, hx⟩ := hcFin_meet Ca Cc hac t (mem_sdiff.mp h).1 sc hsc'.2
              exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
            · have hv : v ∉ t := fun hv' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp h).1, hv'⟩)
              obtain ⟨x, hx⟩ := hcFin_meet Cb Cc hbc t (mem_sdiff.mp h).1 sc hsc'.2
              exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h' => hv (h' ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
    have p1 := card_pos.mpr (hhit C1); have p2 := card_pos.mpr (hhit C2); have p3 := card_pos.mpr (hhit C3)
    right
    by_cases h1 : (star ∩ cFin C1).card = 2
    · exact handle_211 C1 C2 C3 h12 h13 h23 h1 (by omega) (by omega) hsumH
    · by_cases h2 : (star ∩ cFin C2).card = 2
      · exact handle_211 C2 C1 C3 h12.symm h23 h13 h2 (by omega) (by omega) (by omega)
      · exact handle_211 C3 C1 C2 h13.symm h23.symm h12 (by omega) (by omega) (by omega) (by omega)
  -- Finally, Case Fintype.card Comp = 2! Then oddComps.card = 2 and H.card = 12!
  have hcomp2 : Fintype.card Comp = 2 := by omega
  have hq2 : oddComps.card = 2 := by
    have := card_le_univ oddComps; omega
  have hH12' : H.card = 12 := by omega
  obtain ⟨C1, C2, h12, huniv2⟩ := card_eq_two.mp (show (univ : Finset Comp).card = 2 by rw [card_univ, hcomp2])
  have hsum2 : (cFin C1).card + (cFin C2).card = 12 := by
    have h := hsum_cFin; rw [huniv2, sum_pair h12, hH12'] at h; exact h
  have hodd12 : Odd (cFin C1).card ∧ Odd (cFin C2).card := by
    have heq : oddComps = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcomp2, hq2])
    exact ⟨(mem_filter.mp (show C1 ∈ oddComps by rw [heq]; exact mem_univ C1)).2,
           (mem_filter.mp (show C2 ∈ oddComps by rw [heq]; exact mem_univ C2)).2⟩
  -- If either component has card 1 → OneEleven K!
  by_cases h1s : (cFin C1).card = 1 ∨ (cFin C2).card = 1
  · right; right
    rcases h1s with h | h
    · exact h_one_eleven_of_single hH12' C1 h
    · exact h_one_eleven_of_single hH12' C2 h
  -- Otherwise, WLOG (cFin Ca).card ≤ (cFin Cb).card, so (3, 9) or (5, 7)!
  exfalso
  have hHKeq : H = K := eq_of_subset_of_card_le hHK (by omega)
  have hfullH : (H.biUnion id).card = 12 := hHKeq.symm ▸ hfull (hHKeq ▸ hH12')
  have kill_2comp (Ca Cb : Comp) (hab : Ca ≠ Cb) (hsum_c : (cFin Ca).card + (cFin Cb).card = 12)
      (hCa_ge3 : 3 ≤ (cFin Ca).card) (hCa_le5 : (cFin Ca).card ≤ 5) (hCa_odd : Odd (cFin Ca).card) : False := by
    by_cases hCa3 : (cFin Ca).card = 3
    · -- (3, 9): cFin Ca has 3 triples {t1, t2, t3}, connected in disjGraph!
      -- Either pairwise disjoint (union size 9, every u ∈ cFin Cb lies in union → |H.biUnion id| = 9 < 12),
      -- or two meet at x and the third is disjoint from both (union size 8, at most 3 triples of Cb contain x → |H.biUnion id| ≤ 8 + 3 = 11 < 12)!
      obtain ⟨t1, t2, t3, ht12, ht13, ht23, hCa_eq⟩ := card_eq_three.mp hCa3
      have ht1C : t1 ∈ cFin Ca := by rw [hCa_eq]; simp
      have ht2C : t2 ∈ cFin Ca := by rw [hCa_eq]; simp
      have ht3C : t3 ∈ cFin Ca := by rw [hCa_eq]; simp
      have ht1H := hcFin_sub Ca ht1C; have ht2H := hcFin_sub Ca ht2C; have ht3H := hcFin_sub Ca ht3C
      -- Helper: if t_a, t_b, t_c are a permutation of cFin Ca with t_c disjoint from t_a and t_b:
      have kill_39 (ta tb tc : Block) (hta : ta ∈ cFin Ca) (htb : tb ∈ cFin Ca) (htc : tc ∈ cFin Ca)
          (hCa_e : cFin Ca = {ta, tb, tc}) (hdac : Disjoint ta tc) (hdbc : Disjoint tb tc) : False := by
        let U := ta ∪ tb ∪ tc
        by_cases hdab : Disjoint ta tb
        · -- Pairwise disjoint: every u ∈ cFin Cb meets ta, tb, tc → u ⊆ U (card ≤ 9 < 12)!
          have hsub : H.biUnion id ⊆ U := by
            intro x hx; obtain ⟨u, huH, hxu⟩ := mem_biUnion.mp hx
            dsimp only [id] at hxu
            let Cu := G.connectedComponentMk ⟨u, huH⟩
            have huCu : u ∈ cFin Cu := mem_image.mpr ⟨⟨u, huH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have hCu : Cu = Ca ∨ Cu = Cb := by
              have h2 : ({Ca, Cb} : Finset Comp) = univ :=
                eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair hab, card_univ, hcomp2])
              simpa using (h2.symm ▸ mem_univ Cu : Cu ∈ ({Ca, Cb} : Finset Comp))
            rcases hCu with hCu | hCu
            · rw [hCu] at huCu
              rw [hCa_e] at huCu; simp only [mem_insert, mem_singleton] at huCu
              rcases huCu with rfl | rfl | rfl <;> simp [U, hxu]
            · rw [hCu] at huCu
              obtain ⟨xa, hxa⟩ := hcFin_meet Cb Ca hab.symm u huCu ta hta
              obtain ⟨xb, hxb⟩ := hcFin_meet Cb Ca hab.symm u huCu tb htb
              obtain ⟨xc, hxc⟩ := hcFin_meet Cb Ca hab.symm u huCu tc htc
              have h1 := mem_inter.mp hxa; have h2 := mem_inter.mp hxb; have h3' := mem_inter.mp hxc
              have hne1 : xa ≠ xb := fun h => disjoint_left.mp hdab h1.2 (h ▸ h2.2)
              have hne2 : xa ≠ xc := fun h => disjoint_left.mp hdac h1.2 (h ▸ h3'.2)
              have hne3 : xb ≠ xc := fun h => disjoint_left.mp hdbc h2.2 (h ▸ h3'.2)
              have hueq : u = {xa, xb, xc} := (eq_of_subset_of_card_le
                (by simp [insert_subset_iff, h1.1, h2.1, h3'.1])
                (by rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3, hH3 u huH])).symm
              rw [hueq] at hxu; simp only [mem_insert, mem_singleton] at hxu
              rcases hxu with rfl | rfl | rfl <;> simp [U, h1.2, h2.2, h3'.2]
          have hcap := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          rw [hfullH, hH3 ta (hcFin_sub Ca hta), hH3 tb (hcFin_sub Ca htb), hH3 tc (hcFin_sub Ca htc)] at hcap
          omega
        · -- ta and tb intersect at some x0! Then |U| ≤ 8, and every u ∈ Cb with x0 ∉ u lies in U,
          -- while each u ∈ Cb with x0 ∈ u has at most 1 vertex outside U (since u meets tc too!),
          -- and at most 3 triples of Cb contain x0 (since td H x0 ≤ 5 and ta, tb already contain x0)!
          rw [not_disjoint_iff] at hdab
          obtain ⟨x0, hx0a, hx0b⟩ := hdab
          have hU8 : U.card ≤ 8 := by
            have h1 : (ta ∪ tb).card ≤ 5 := by
              have := card_union_add_card_inter ta tb
              have hpos : 1 ≤ (ta ∩ tb).card := card_pos.mpr ⟨x0, mem_inter.mpr ⟨hx0a, hx0b⟩⟩
              rw [hH3 ta (hcFin_sub Ca hta), hH3 tb (hcFin_sub Ca htb)] at this; omega
            have h2 := card_union_le (ta ∪ tb) tc
            rw [hH3 tc (hcFin_sub Ca htc)] at h2
            change (ta ∪ tb ∪ tc).card ≤ 8; omega
          let Xb := (cFin Cb).filter (x0 ∈ ·)
          have hXb_le3 : Xb.card ≤ 3 := by
            have hta_ne_tb : ta ≠ tb := by
              intro heq; rw [heq] at hCa_e
              have := card_le_card (show cFin Ca ⊆ {tb, tc} by rw [hCa_e]; intro w hw; simp at hw ⊢; tauto)
              have hle2 : ({tb, tc} : Space).card ≤ 2 := card_le_two
              omega
            have hsub : insert ta (insert tb Xb) ⊆ H.filter (x0 ∈ ·) := by
              rw [insert_subset_iff, insert_subset_iff]
              exact ⟨mem_filter.mpr ⟨hcFin_sub Ca hta, hx0a⟩, mem_filter.mpr ⟨hcFin_sub Ca htb, hx0b⟩,
                fun u hu => mem_filter.mpr ⟨hcFin_sub Cb (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩⟩
            have hnot1 : ta ∉ Xb := fun h => disjoint_left.mp (hcFin_disj Ca Cb hab) hta (mem_filter.mp h).1
            have hnot2 : tb ∉ Xb := fun h => disjoint_left.mp (hcFin_disj Ca Cb hab) htb (mem_filter.mp h).1
            have hcap := (card_le_card hsub).trans (hdeg5 x0)
            rw [card_insert_of_notMem (by simp [hta_ne_tb, hnot1]), card_insert_of_notMem hnot2] at hcap
            omega
          have hsub : H.biUnion id \ U ⊆ Xb.biUnion fun u => u \ U := by
            intro y hy
            obtain ⟨hyH, hyU⟩ := mem_sdiff.mp hy
            obtain ⟨u, huH, hyu⟩ := mem_biUnion.mp hyH
            dsimp only [id] at hyu
            let Cu := G.connectedComponentMk ⟨u, huH⟩
            have huCu : u ∈ cFin Cu := mem_image.mpr ⟨⟨u, huH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have hCu : Cu = Ca ∨ Cu = Cb := by
              have h2 : ({Ca, Cb} : Finset Comp) = univ :=
                eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair hab, card_univ, hcomp2])
              simpa using (h2.symm ▸ mem_univ Cu : Cu ∈ ({Ca, Cb} : Finset Comp))
            rcases hCu with hCu | hCu
            · rw [hCu] at huCu
              exfalso; apply hyU
              rw [hCa_e] at huCu; simp only [mem_insert, mem_singleton] at huCu
              rcases huCu with rfl | rfl | rfl <;> simp [U, hyu]
            · rw [hCu] at huCu
              have hx0u : x0 ∈ u := by
                by_contra hno
                obtain ⟨xa, hxa⟩ := hcFin_meet Cb Ca hab.symm u huCu ta hta
                obtain ⟨xb, hxb⟩ := hcFin_meet Cb Ca hab.symm u huCu tb htb
                obtain ⟨xc, hxc⟩ := hcFin_meet Cb Ca hab.symm u huCu tc htc
                have h1 := mem_inter.mp hxa; have h2 := mem_inter.mp hxb; have h3' := mem_inter.mp hxc
                have hne1 : xa ≠ xb := by
                  intro heq; subst heq
                  have hne0 : xa ≠ x0 := fun h => hno (h ▸ h1.1)
                  have hta_ne_tb : ta ≠ tb := by
                    intro he; rw [he] at hCa_e
                    have := card_le_card (show cFin Ca ⊆ {tb, tc} by rw [hCa_e]; intro w hw; simp at hw ⊢; tauto)
                    have hle2 : ({tb, tc} : Space).card ≤ 2 := card_le_two; omega
                  have hs : ({x0, xa} : Block) ⊆ ta ∩ tb := by
                    intro w hw; simp only [mem_insert, mem_singleton] at hw
                    rcases hw with rfl | rfl; exact mem_inter.mpr ⟨hx0a, hx0b⟩; exact mem_inter.mpr ⟨h1.2, h2.2⟩
                  have hc := (card_le_card hs).trans (hHlin ta (hcFin_sub Ca hta) tb (hcFin_sub Ca htb) hta_ne_tb)
                  rw [card_pair hne0.symm] at hc; omega
                have hne2 : xa ≠ xc := fun h => disjoint_left.mp hdac h1.2 (h ▸ h3'.2)
                have hne3 : xb ≠ xc := fun h => disjoint_left.mp hdbc h2.2 (h ▸ h3'.2)
                have hueq : u = {xa, xb, xc} := (eq_of_subset_of_card_le
                  (by simp [insert_subset_iff, h1.1, h2.1, h3'.1])
                  (by rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3, hH3 u huH])).symm
                rw [hueq] at hyu; simp only [mem_insert, mem_singleton] at hyu
                apply hyU; rcases hyu with rfl | rfl | rfl <;> simp [U, h1.2, h2.2, h3'.2]
              exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨huCu, hx0u⟩, mem_sdiff.mpr ⟨hyu, hyU⟩⟩
          have hsd_le1 (u : Block) (hu : u ∈ Xb) : (u \ U).card ≤ 1 := by
            have huCb := (mem_filter.mp hu).1; have hx0u := (mem_filter.mp hu).2
            obtain ⟨xc, hxc⟩ := hcFin_meet Cb Ca hab.symm u huCb tc htc
            have h1 := mem_inter.mp hxc
            have hne : x0 ≠ xc := fun h => disjoint_left.mp hdac hx0a (h ▸ h1.2)
            have hsub2 : ({x0, xc} : Block) ⊆ u ∩ U := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_inter.mpr ⟨hx0u, by simp [U, hx0a]⟩
              · exact mem_inter.mpr ⟨h1.1, by simp [U, h1.2]⟩
            have h2 := card_le_card hsub2; rw [card_pair hne] at h2
            have hsp := card_sdiff_add_card_inter u U
            rw [hH3 u (hcFin_sub Cb huCb)] at hsp; omega
          have hle3 : (H.biUnion id \ U).card ≤ 3 :=
            (card_le_card hsub).trans (card_biUnion_le.trans
              ((sum_le_sum hsd_le1).trans (by simp; exact hXb_le3)))
          have hsp := card_sdiff_add_card_inter (H.biUnion id) U
          have hi := (card_le_card (inter_subset_right (s₁ := H.biUnion id) (s₂ := U))).trans hU8
          rw [hfullH] at hsp; omega
      -- Since cFin Ca = {t1, t2, t3} is connected in disjGraph, one of t1, t2, t3 is disjoint from the other two!
      -- Proof: G is connected on 3 vertices, so at least 2 of the 3 pairs are edges in disjGraph!
      have hconn (a b : Block) (ha : a ∈ cFin Ca) (hb : b ∈ cFin Ca) :
          G.Reachable ⟨a, hcFin_sub Ca ha⟩ ⟨b, hcFin_sub Ca hb⟩ := by
        have ha' : G.connectedComponentMk ⟨a, hcFin_sub Ca ha⟩ = Ca := by
          obtain ⟨x, hx, hxe⟩ := mem_image.mp ha
          have : x = ⟨a, hcFin_sub Ca ha⟩ := Subtype.ext hxe
          rw [← this]; exact (mem_filter.mp hx).2
        have hb' : G.connectedComponentMk ⟨b, hcFin_sub Ca hb⟩ = Ca := by
          obtain ⟨x, hx, hxe⟩ := mem_image.mp hb
          have : x = ⟨b, hcFin_sub Ca hb⟩ := Subtype.ext hxe
          rw [← this]; exact (mem_filter.mp hx).2
        exact SimpleGraph.ConnectedComponent.exact (ha'.trans hb'.symm)
      by_cases d12 : Disjoint t1 t2
      · by_cases d13 : Disjoint t1 t3
        · exact kill_39 t2 t3 t1 ht2C ht3C ht1C (by rw [hCa_eq]; ext w; simp [or_comm, or_left_comm]) d12.symm d13.symm
        · by_cases d23 : Disjoint t2 t3
          · exact kill_39 t1 t3 t2 ht1C ht3C ht2C (by rw [hCa_eq]; ext w; simp [or_comm, or_left_comm]) d12 d23.symm
          · -- t3 is isolated from {t1, t2} in disjGraph! Contradicts hconn t3 t1!
            obtain ⟨w⟩ := hconn t3 t1 ht3C ht1C
            cases w with
            | nil => exact ht13 rfl
            | @cons _ v' _ hadj _ =>
              have hv'C : v'.1 ∈ cFin Ca := by
                have hmk : G.connectedComponentMk v' = Ca := by
                  have h1 : G.connectedComponentMk ⟨t3, ht3H⟩ = Ca := by
                    obtain ⟨x, hx, hxe⟩ := mem_image.mp ht3C
                    rw [show (⟨t3, ht3H⟩ : ↑H) = x from Subtype.ext hxe.symm]; exact (mem_filter.mp hx).2
                  rw [← h1]; exact (SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).symm
                exact mem_image.mpr ⟨v', mem_filter.mpr ⟨mem_univ _, hmk⟩, rfl⟩
              rw [hCa_eq] at hv'C; simp only [mem_insert, mem_singleton] at hv'C
              have hd := ((disjGraph_adj _ _).mp hadj).2
              rcases hv'C with h | h | h
              · exact d13 (h ▸ hd).symm
              · exact d23 (h ▸ hd).symm
              · exact ((disjGraph_adj _ _).mp hadj).1 (Subtype.ext h.symm)
      · by_cases d13 : Disjoint t1 t3
        · by_cases d23 : Disjoint t2 t3
          · exact kill_39 t1 t2 t3 ht1C ht2C ht3C hCa_eq d13 d23
          · -- t2 is isolated from {t1, t3}!
            obtain ⟨w⟩ := hconn t2 t1 ht2C ht1C
            cases w with
            | nil => exact ht12 rfl
            | @cons _ v' _ hadj _ =>
              have hv'C : v'.1 ∈ cFin Ca := by
                have hmk : G.connectedComponentMk v' = Ca := by
                  have h1 : G.connectedComponentMk ⟨t2, ht2H⟩ = Ca := by
                    obtain ⟨x, hx, hxe⟩ := mem_image.mp ht2C
                    rw [show (⟨t2, ht2H⟩ : ↑H) = x from Subtype.ext hxe.symm]; exact (mem_filter.mp hx).2
                  rw [← h1]; exact (SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).symm
                exact mem_image.mpr ⟨v', mem_filter.mpr ⟨mem_univ _, hmk⟩, rfl⟩
              rw [hCa_eq] at hv'C; simp only [mem_insert, mem_singleton] at hv'C
              have hd := ((disjGraph_adj _ _).mp hadj).2
              rcases hv'C with h | h | h
              · exact d12 (h ▸ hd).symm
              · exact ((disjGraph_adj _ _).mp hadj).1 (Subtype.ext h.symm)
              · exact d23 (h ▸ hd)
        · -- t1 is isolated from {t2, t3}!
          obtain ⟨w⟩ := hconn t1 t2 ht1C ht2C
          cases w with
          | nil => exact ht12 rfl
          | @cons _ v' _ hadj _ =>
            have hv'C : v'.1 ∈ cFin Ca := by
              have hmk : G.connectedComponentMk v' = Ca := by
                have h1 : G.connectedComponentMk ⟨t1, ht1H⟩ = Ca := by
                  obtain ⟨x, hx, hxe⟩ := mem_image.mp ht1C
                  rw [show (⟨t1, ht1H⟩ : ↑H) = x from Subtype.ext hxe.symm]; exact (mem_filter.mp hx).2
                rw [← h1]; exact (SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).symm
              exact mem_image.mpr ⟨v', mem_filter.mpr ⟨mem_univ _, hmk⟩, rfl⟩
            rw [hCa_eq] at hv'C; simp only [mem_insert, mem_singleton] at hv'C
            have hd := ((disjGraph_adj _ _).mp hadj).2
            rcases hv'C with h | h | h
            · exact ((disjGraph_adj _ _).mp hadj).1 (Subtype.ext h.symm)
            · exact d12 (h ▸ hd)
            · exact d13 (h ▸ hd)
    -- Now (5, 7): cFin Ca has card 5, cFin Cb has card 7!
    have hCa5 : (cFin Ca).card = 5 := by obtain ⟨m, hm⟩ := hCa_odd; omega
    have hCb7 : (cFin Cb).card = 7 := by omega
    have hpart_s : (star ∩ cFin Ca).card + (star ∩ cFin Cb).card = star.card := by
      have h1 : star = (star ∩ cFin Ca) ∪ (star ∩ cFin Cb) := by
        ext a; simp only [mem_union, mem_inter]
        constructor
        · intro ha; let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
          have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          have h2 : ({Ca, Cb} : Finset Comp) = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair hab, card_univ, hcomp2])
          have h3 : G.connectedComponentMk A ∈ ({Ca, Cb} : Finset Comp) := h2.symm ▸ mem_univ _
          simp only [mem_insert, mem_singleton] at h3
          rcases h3 with h | h; exact Or.inl ⟨ha, h ▸ haC⟩; exact Or.inr ⟨ha, h ▸ haC⟩
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      conv_rhs => rw [h1]
      rw [card_union_of_disjoint ((hcFin_disj Ca Cb hab).mono inter_subset_right inter_subset_right)]
    have hpa := card_pos.mpr (hhit Ca); have hpb := card_pos.mpr (hhit Cb)
    have hspa := card_sdiff_add_card_inter (cFin Ca) star; rw [inter_comm] at hspa
    have hspb := card_sdiff_add_card_inter (cFin Cb) star; rw [inter_comm] at hspb
    -- Helper: if (star ∩ cFin Cb).card ≥ 2, then (cFin Ca \ star).card ≤ 4 (and if (star ∩ cFin Ca).card ≥ 2, (cFin Cb \ star).card ≤ 4)!
    have hle4_of_star2 {Cx Cy : Comp} (hxy : Cx ≠ Cy) (hy2 : 2 ≤ (star ∩ cFin Cy).card) :
        (cFin Cx \ star).card ≤ 4 := by
      obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < (star ∩ cFin Cy).card)
      have hs1' := mem_inter.mp hs1; have hs2' := mem_inter.mp hs2
      exact k22_card_le4 (sdiff_subset.trans (hcFin_sub Cx)) hHlin
        (le_of_eq (hstar_er2 hs1'.1)) (le_of_eq (hstar_er2 hs2'.1)) (hstar_er_disj hs1'.1 hs2'.1 hs12)
        (fun t ht => by
          have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Cx (mem_sdiff.mp ht).1, h⟩)
          obtain ⟨x, hx⟩ := hcFin_meet Cx Cy hxy t (mem_sdiff.mp ht).1 s1 hs1'.2
          exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
        (fun t ht => by
          have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Cx (mem_sdiff.mp ht).1, h⟩)
          obtain ⟨x, hx⟩ := hcFin_meet Cx Cy hxy t (mem_sdiff.mp ht).1 s2 hs2'.2
          exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩)
    -- Helper: if (star ∩ cFin Cx).card = 1 and (star ∩ cFin Cy).card = 4 → cFin Cx \ star = ∅!
    have hno_star4 {Cx Cy : Comp} (hxy : Cx ≠ Cy) (hy4 : 4 ≤ (star ∩ cFin Cy).card) :
        (cFin Cx \ star).card = 0 := by
      by_contra hne0
      obtain ⟨B, hB⟩ := card_pos.mp (Nat.pos_of_ne_zero hne0)
      have hvB : v ∉ B := fun h => (mem_sdiff.mp hB).2 (mem_filter.mpr ⟨hcFin_sub Cx (mem_sdiff.mp hB).1, h⟩)
      have hle3 := (hB_out_star (mem_sdiff.mp hB).1 hvB).1
      have hsub : star ∩ cFin Cy ⊆ star \ cFin Cx := fun a ha =>
        mem_sdiff.mpr ⟨(mem_inter.mp ha).1, fun h => disjoint_left.mp (hcFin_disj Cx Cy hxy) h (mem_inter.mp ha).2⟩
      have := card_le_card hsub; omega
    -- Check all (k_a, k_b) with k_a + k_b ∈ {4, 5}:
    -- (1, 4): impossible by hno_star4!
    -- (4, 1): impossible by hno_star4!
    -- (3, 1) and (2, 2) and (3, 2): all have k_a ≥ 2, so (cFin Cb \ star).card ≤ 4 → Cb.card ≤ k_b + 4 ≤ 6 < 7!
    -- ONLY (1, 3) and (2, 3) remain!
    by_cases ha2 : 2 ≤ (star ∩ cFin Ca).card
    · by_cases hb2 : (star ∩ cFin Cb).card ≤ 2
      · have := hle4_of_star2 hab.symm ha2; omega
      · -- (2, 3) with star.card = 5!
        -- Qa = cFin Ca \ star (card 3) meets all 3 triples of star ∩ cFin Cb (K_{2,2,2}!),
        -- Qb = cFin Cb \ star (card 4) meets both triples of star ∩ cFin Ca (sa1, sa2) AND all 3 triples of Qa!
        -- So pick any u ∈ Qb: u has 1 vertex in sa1.erase v, 1 in sa2.erase v, and ONLY 1 remaining vertex z
        -- which must hit ALL 3 triples of Qa — impossible since Qa lives in K_{2,2,2} so max deg in Qa is ≤ 2!
        have ha_eq2 : (star ∩ cFin Ca).card = 2 := by omega
        have hb_eq3 : (star ∩ cFin Cb).card = 3 := by omega
        obtain ⟨sa1, sa2, hsa12, hsa_eq⟩ := card_eq_two.mp ha_eq2
        obtain ⟨sb1, sb2, sb3, hsb12, hsb13, hsb23, hsb_eq⟩ := card_eq_three.mp hb_eq3
        have hsa1' := mem_inter.mp (hsa_eq.symm ▸ by simp : sa1 ∈ star ∩ cFin Ca)
        have hsa2' := mem_inter.mp (hsa_eq.symm ▸ by simp : sa2 ∈ star ∩ cFin Ca)
        have hsb1' := mem_inter.mp (hsb_eq.symm ▸ by simp : sb1 ∈ star ∩ cFin Cb)
        have hsb2' := mem_inter.mp (hsb_eq.symm ▸ by simp : sb2 ∈ star ∩ cFin Cb)
        have hsb3' := mem_inter.mp (hsb_eq.symm ▸ by simp : sb3 ∈ star ∩ cFin Cb)
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (cFin Cb \ star).card)
        have hvu : v ∉ u := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp hu).1, h⟩)
        obtain ⟨x1, hx1⟩ := hcFin_meet Cb Ca hab.symm u (mem_sdiff.mp hu).1 sa1 hsa1'.2
        obtain ⟨x2, hx2⟩ := hcFin_meet Cb Ca hab.symm u (mem_sdiff.mp hu).1 sa2 hsa2'.2
        have hx1_er : x1 ∈ sa1.erase v := mem_erase.mpr ⟨fun h => hvu (h ▸ (mem_inter.mp hx1).1), (mem_inter.mp hx1).2⟩
        have hx2_er : x2 ∈ sa2.erase v := mem_erase.mpr ⟨fun h => hvu (h ▸ (mem_inter.mp hx2).1), (mem_inter.mp hx2).2⟩
        have hx12 : x1 ≠ x2 := fun h => disjoint_left.mp (hstar_er_disj hsa1'.1 hsa2'.1 hsa12) hx1_er (h ▸ hx2_er)
        obtain ⟨z, hzeq⟩ := card_eq_one.mp (show ((u.erase x1).erase x2).card = 1 by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hx12.symm, (mem_inter.mp hx2).1⟩),
              card_erase_of_mem (mem_inter.mp hx1).1, hH3 u (hcFin_sub Cb (mem_sdiff.mp hu).1)])
        have hz_in : z ∈ (u.erase x1).erase x2 := by rw [hzeq]; simp
        have hz_u : z ∈ u := (mem_erase.mp (mem_erase.mp hz_in).2).2
        have hQa_sub (t : Block) (ht : t ∈ cFin Ca \ star) : t ⊆ sb1.erase v ∪ sb2.erase v ∪ sb3.erase v := by
          have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
          have hsp : (star \ cFin Ca).card = 3 := by have := card_sdiff_add_card_inter star (cFin Ca); omega
          intro x hx
          obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp ((hB_out_star (mem_sdiff.mp ht).1 hv).2 hsp hx)
          have hxv : x ≠ v := fun h => hv (h ▸ hx)
          have hsCb : s ∈ star ∩ cFin Cb := by
            have hstar_s := (mem_sdiff.mp hs).1
            let Cs := G.connectedComponentMk ⟨s, (mem_filter.mp hstar_s).1⟩
            have hsCs : s ∈ cFin Cs := mem_image.mpr ⟨⟨s, (mem_filter.mp hstar_s).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have h2 : ({Ca, Cb} : Finset Comp) = univ :=
              eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair hab, card_univ, hcomp2])
            have h3 : Cs ∈ ({Ca, Cb} : Finset Comp) := h2.symm ▸ mem_univ Cs
            simp only [mem_insert, mem_singleton] at h3
            rcases h3 with rfl | rfl
            · exact ((mem_sdiff.mp hs).2 hsCs).elim
            · exact mem_inter.mpr ⟨hstar_s, hsCs⟩
          rw [hsb_eq] at hsCb; simp only [mem_insert, mem_singleton] at hsCb
          rcases hsCb with rfl | rfl | rfl
          · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hxv, hxs⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩))
          · exact mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩)
        -- Every t ∈ cFin Ca \ star MUST contain z (cannot contain x1 or x2)!
        have hall_z : ∀ t ∈ cFin Ca \ star, z ∈ t := fun t ht => by
          obtain ⟨w, hw⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp ht).1 u (mem_sdiff.mp hu).1
          have hwt := (mem_inter.mp hw).1; have hwu := (mem_inter.mp hw).2
          have hw_sub := hQa_sub t ht hwt
          have hw_ne1 : w ≠ x1 := fun h => by
            rw [h] at hw_sub
            rcases mem_union.mp hw_sub with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1
              · exact disjoint_left.mp (hstar_er_disj hsa1'.1 hsb1'.1 (fun he => disjoint_left.mp (hcFin_disj Ca Cb hab) hsa1'.2 (he ▸ hsb1'.2))) hx1_er h1
              · exact disjoint_left.mp (hstar_er_disj hsa1'.1 hsb2'.1 (fun he => disjoint_left.mp (hcFin_disj Ca Cb hab) hsa1'.2 (he ▸ hsb2'.2))) hx1_er h1
            · exact disjoint_left.mp (hstar_er_disj hsa1'.1 hsb3'.1 (fun he => disjoint_left.mp (hcFin_disj Ca Cb hab) hsa1'.2 (he ▸ hsb3'.2))) hx1_er h1
          have hw_ne2 : w ≠ x2 := fun h => by
            rw [h] at hw_sub
            rcases mem_union.mp hw_sub with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1
              · exact disjoint_left.mp (hstar_er_disj hsa2'.1 hsb1'.1 (fun he => disjoint_left.mp (hcFin_disj Ca Cb hab) hsa2'.2 (he ▸ hsb1'.2))) hx2_er h1
              · exact disjoint_left.mp (hstar_er_disj hsa2'.1 hsb2'.1 (fun he => disjoint_left.mp (hcFin_disj Ca Cb hab) hsa2'.2 (he ▸ hsb2'.2))) hx2_er h1
            · exact disjoint_left.mp (hstar_er_disj hsa2'.1 hsb3'.1 (fun he => disjoint_left.mp (hcFin_disj Ca Cb hab) hsa2'.2 (he ▸ hsb3'.2))) hx2_er h1
          have hw_eq : w = z := mem_singleton.mp (hzeq ▸ mem_erase.mpr ⟨hw_ne2, mem_erase.mpr ⟨hw_ne1, hwu⟩⟩)
          exact hw_eq ▸ hwt
        -- Pick t0 ∈ cFin Ca \ star: z ∈ t0 ⊆ sb1.erase v ∪ sb2.erase v ∪ sb3.erase v, so z misses at least one of sb1.erase v, sb2.erase v!
        obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < (cFin Ca \ star).card)
        have hz_sub := hQa_sub t0 ht0 (hall_z t0 ht0)
        have hQa_le2 : (cFin Ca \ star).card ≤ 2 := by
          have hit_sb (s : Block) (hs : s ∈ cFin Cb) : ∀ t ∈ cFin Ca \ star, (t ∩ s.erase v).Nonempty := fun t ht => by
            have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
            obtain ⟨x, hx⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp ht).1 s hs
            exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
          by_cases hz1 : z ∈ sb1.erase v
          · exact k2_vertex_deg_le2 (sdiff_subset.trans (hcFin_sub Ca)) hHlin (le_of_eq (hstar_er2 hsb2'.1))
              (fun h => disjoint_left.mp (hstar_er_disj hsb1'.1 hsb2'.1 hsb12) hz1 h) hall_z (hit_sb sb2 hsb2'.2)
          · exact k2_vertex_deg_le2 (sdiff_subset.trans (hcFin_sub Ca)) hHlin (le_of_eq (hstar_er2 hsb1'.1))
              hz1 hall_z (hit_sb sb1 hsb1'.2)
        omega
    · -- k_a = 1: either k_b = 4 (impossible by hno_star4) or k_b = 3 (star.card = 4)!
      have ha1 : (star ∩ cFin Ca).card = 1 := by omega
      by_cases hb4 : 4 ≤ (star ∩ cFin Cb).card
      · have := hno_star4 hab hb4; omega
      · -- (1, 3) with star.card = 4! Qa (4 triples) meets all 3 of star ∩ cFin Cb (K_{2,2,2}),
        -- and Qb (4 triples!) has every u ∈ Qb meeting sa.erase v AND all 4 triples of Qa!
        -- Just apply k222_pair_budget to Q = Qa (card 4) and R = Qb (card 4)??
        -- Wait: each u ∈ Qb only needs to meet 2 of sb1, sb2, sb3 — let's check: does u ∈ Qb meet 2 of sb1, sb2, sb3?!
        -- YES!! Because Qa has 4 triples in K_{2,2,2}, each vertex of sb1∪sb2∪sb3 hits AT MOST 2 triples of Qa (k2_vertex_deg_le2)!
        -- And u ∈ Qb hits sa.erase v (1 vertex, disjoint from K_{2,2,2}!), leaving 2 vertices of u to hit ALL 4 triples of Qa!
        -- So BOTH of u's other 2 vertices MUST lie in K_{2,2,2} (each hitting 2 triples of Qa)!
        -- Can both lie in the SAME sb_i.erase v? NO — linearity with sb_i!!
        -- Therefore u meets TWO DISTINCT sets among sb1.erase v, sb2.erase v, sb3.erase v!!
        -- Apply k222_pair_budget: 3 * 4 + 4 = 16 ≤ 12, CONTRADICTION!!
        have hb3 : (star ∩ cFin Cb).card = 3 := by omega
        obtain ⟨sa, hsa⟩ := hhit Ca; have hsa' := mem_inter.mp hsa
        obtain ⟨sb1, sb2, sb3, hsb12, hsb13, hsb23, hsb_eq⟩ := card_eq_three.mp hb3
        have hsb1' := mem_inter.mp (hsb_eq.symm ▸ by simp : sb1 ∈ star ∩ cFin Cb)
        have hsb2' := mem_inter.mp (hsb_eq.symm ▸ by simp : sb2 ∈ star ∩ cFin Cb)
        have hsb3' := mem_inter.mp (hsb_eq.symm ▸ by simp : sb3 ∈ star ∩ cFin Cb)
        let Qa := cFin Ca \ star
        let Qb := cFin Cb \ star
        have hQa4 : Qa.card = 4 := by change (cFin Ca \ star).card = 4; omega
        have hQb4 : Qb.card = 4 := by change (cFin Cb \ star).card = 4; omega
        have hQa_hit (s : Block) (hs : s ∈ cFin Cb) : ∀ t ∈ Qa, (t ∩ s.erase v).Nonempty := fun t ht => by
          have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
          obtain ⟨x, hx⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp ht).1 s hs
          exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩⟩
        have hQa_sub (t : Block) (ht : t ∈ Qa) : t ⊆ sb1.erase v ∪ sb2.erase v ∪ sb3.erase v := by
          have hv : v ∉ t := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hcFin_sub Ca (mem_sdiff.mp ht).1, h⟩)
          have hsp : (star \ cFin Ca).card = 3 := by have := card_sdiff_add_card_inter star (cFin Ca); omega
          intro x hx
          obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp ((hB_out_star (mem_sdiff.mp ht).1 hv).2 hsp hx)
          have hxv : x ≠ v := fun h => hv (h ▸ hx)
          have hsCb : s ∈ star ∩ cFin Cb := by
            have hstar_s := (mem_sdiff.mp hs).1
            let Cs := G.connectedComponentMk ⟨s, (mem_filter.mp hstar_s).1⟩
            have hsCs : s ∈ cFin Cs := mem_image.mpr ⟨⟨s, (mem_filter.mp hstar_s).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have h2 : ({Ca, Cb} : Finset Comp) = univ :=
              eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair hab, card_univ, hcomp2])
            have h3 : Cs ∈ ({Ca, Cb} : Finset Comp) := h2.symm ▸ mem_univ Cs
            simp only [mem_insert, mem_singleton] at h3
            rcases h3 with rfl | rfl; exact ((mem_sdiff.mp hs).2 hsCs).elim; exact mem_inter.mpr ⟨hstar_s, hsCs⟩
          rw [hsb_eq] at hsCb; simp only [mem_insert, mem_singleton] at hsCb
          rcases hsCb with rfl | rfl | rfl
          · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hxv, hxs⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩))
          · exact mem_union_right _ (mem_erase.mpr ⟨hxv, hxs⟩)
        have hQb_meets2 (u : Block) (hu : u ∈ Qb) :
            ((u ∩ sb1.erase v).Nonempty ∧ (u ∩ sb2.erase v).Nonempty) ∨
            ((u ∩ sb1.erase v).Nonempty ∧ (u ∩ sb3.erase v).Nonempty) ∨
            ((u ∩ sb2.erase v).Nonempty ∧ (u ∩ sb3.erase v).Nonempty) := by
          have hvu : v ∉ u := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨hcFin_sub Cb (mem_sdiff.mp hu).1, h⟩)
          obtain ⟨xa, hxa⟩ := hcFin_meet Cb Ca hab.symm u (mem_sdiff.mp hu).1 sa hsa'.2
          have hxa_er : xa ∈ sa.erase v := mem_erase.mpr ⟨fun h => hvu (h ▸ (mem_inter.mp hxa).1), (mem_inter.mp hxa).2⟩
          obtain ⟨y1, y2, hy12, hu_er⟩ := card_eq_two.mp (show (u.erase xa).card = 2 by
            rw [card_erase_of_mem (mem_inter.mp hxa).1, hH3 u (hcFin_sub Cb (mem_sdiff.mp hu).1)])
          have hy1_u : y1 ∈ u := (mem_erase.mp (hu_er.symm ▸ by simp : y1 ∈ u.erase xa)).2
          have hy2_u : y2 ∈ u := (mem_erase.mp (hu_er.symm ▸ by simp : y2 ∈ u.erase xa)).2
          -- xa ∉ t for every t ∈ Qa (since t ⊆ sb1∪sb2∪sb3, disjoint from sa.erase v)!
          have hno_xa (t : Block) (ht : t ∈ Qa) : xa ∉ t := fun h => by
            have h1 := hQa_sub t ht h
            rcases mem_union.mp h1 with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1
              · exact disjoint_left.mp (hstar_er_disj hsa'.1 hsb1'.1 (fun he => disjoint_left.mp (hcFin_disj Ca Cb hab) hsa'.2 (he ▸ hsb1'.2))) hxa_er h1
              · exact disjoint_left.mp (hstar_er_disj hsa'.1 hsb2'.1 (fun he => disjoint_left.mp (hcFin_disj Ca Cb hab) hsa'.2 (he ▸ hsb2'.2))) hxa_er h1
            · exact disjoint_left.mp (hstar_er_disj hsa'.1 hsb3'.1 (fun he => disjoint_left.mp (hcFin_disj Ca Cb hab) hsa'.2 (he ▸ hsb3'.2))) hxa_er h1
          -- Every t ∈ Qa meets u in {y1, y2}!
          have hQa_cov : Qa ⊆ Qa.filter (y1 ∈ ·) ∪ Qa.filter (y2 ∈ ·) := fun t ht => by
            obtain ⟨x, hx⟩ := hcFin_meet Ca Cb hab t (mem_sdiff.mp ht).1 u (mem_sdiff.mp hu).1
            have hx_ne : x ≠ xa := fun h => hno_xa t ht (h ▸ (mem_inter.mp hx).1)
            have hx_er : x ∈ u.erase xa := mem_erase.mpr ⟨hx_ne, (mem_inter.mp hx).2⟩
            rw [hu_er] at hx_er
            rcases mem_insert.mp hx_er with rfl | h2
            · exact mem_union_left _ (mem_filter.mpr ⟨ht, (mem_inter.mp hx).1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨ht, (mem_singleton.mp h2) ▸ (mem_inter.mp hx).1⟩)
          have hdeg_Qa (y : V) : (Qa.filter (y ∈ ·)).card ≤ 2 := by
            by_cases hy : y ∈ sb1.erase v
            · exact k2_vertex_deg_le2 ((filter_subset _ _).trans (sdiff_subset.trans (hcFin_sub Ca))) hHlin
                (le_of_eq (hstar_er2 hsb2'.1)) (fun h => disjoint_left.mp (hstar_er_disj hsb1'.1 hsb2'.1 hsb12) hy h)
                (fun t ht => (mem_filter.mp ht).2) (fun t ht => hQa_hit sb2 hsb2'.2 t (mem_filter.mp ht).1)
            · exact k2_vertex_deg_le2 ((filter_subset _ _).trans (sdiff_subset.trans (hcFin_sub Ca))) hHlin
                (le_of_eq (hstar_er2 hsb1'.1)) hy (fun t ht => (mem_filter.mp ht).2)
                (fun t ht => hQa_hit sb1 hsb1'.2 t (mem_filter.mp ht).1)
          have hle := (card_le_card hQa_cov).trans (card_union_le _ _)
          have h1 := hdeg_Qa y1; have h2 := hdeg_Qa y2
          -- Both y1 and y2 lie in ≥ 2 > 0 triples of Qa, so BOTH lie in sb1.erase v ∪ sb2.erase v ∪ sb3.erase v!
          obtain ⟨t1, ht1⟩ := card_pos.mp (by omega : 0 < (Qa.filter (y1 ∈ ·)).card)
          obtain ⟨t2, ht2⟩ := card_pos.mp (by omega : 0 < (Qa.filter (y2 ∈ ·)).card)
          have hy1_U := hQa_sub t1 (mem_filter.mp ht1).1 (mem_filter.mp ht1).2
          have hy2_U := hQa_sub t2 (mem_filter.mp ht2).1 (mem_filter.mp ht2).2
          -- y1 and y2 cannot lie in the SAME sb_i.erase v (linearity with sb_i)!
          have hnot_same (s : Block) (hs : s ∈ star) (hy1s : y1 ∈ s.erase v) (hy2s : y2 ∈ s.erase v) : False := by
            have hu_ne_s : u ≠ s := fun he => (mem_sdiff.mp hu).2 (he ▸ hs)
            have hsub : ({y1, y2} : Block) ⊆ u ∩ s := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_inter.mpr ⟨hy1_u, (mem_erase.mp hy1s).2⟩
              · exact mem_inter.mpr ⟨hy2_u, (mem_erase.mp hy2s).2⟩
            have hc := (card_le_card hsub).trans (hHlin u (hcFin_sub Cb (mem_sdiff.mp hu).1) s (mem_filter.mp hs).1 hu_ne_s)
            rw [card_pair hy12] at hc; omega
          rcases mem_union.mp hy1_U with h1' | h1' <;> rcases mem_union.mp hy2_U with h2' | h2'
          · rcases mem_union.mp h1' with h1'' | h1'' <;> rcases mem_union.mp h2' with h2'' | h2''
            · exact (hnot_same sb1 hsb1'.1 h1'' h2'').elim
            · exact Or.inl ⟨⟨y1, mem_inter.mpr ⟨hy1_u, h1''⟩⟩, ⟨y2, mem_inter.mpr ⟨hy2_u, h2''⟩⟩⟩
            · exact Or.inl ⟨⟨y2, mem_inter.mpr ⟨hy2_u, h2''⟩⟩, ⟨y1, mem_inter.mpr ⟨hy1_u, h1''⟩⟩⟩
            · exact (hnot_same sb2 hsb2'.1 h1'' h2'').elim
          · rcases mem_union.mp h1' with h1'' | h1''
            · exact Or.inr (Or.inl ⟨⟨y1, mem_inter.mpr ⟨hy1_u, h1''⟩⟩, ⟨y2, mem_inter.mpr ⟨hy2_u, h2'⟩⟩⟩)
            · exact Or.inr (Or.inr ⟨⟨y1, mem_inter.mpr ⟨hy1_u, h1''⟩⟩, ⟨y2, mem_inter.mpr ⟨hy2_u, h2'⟩⟩⟩)
          · rcases mem_union.mp h2' with h2'' | h2''
            · exact Or.inr (Or.inl ⟨⟨y2, mem_inter.mpr ⟨hy2_u, h2''⟩⟩, ⟨y1, mem_inter.mpr ⟨hy1_u, h1'⟩⟩⟩)
            · exact Or.inr (Or.inr ⟨⟨y2, mem_inter.mpr ⟨hy2_u, h2''⟩⟩, ⟨y1, mem_inter.mpr ⟨hy1_u, h1'⟩⟩⟩)
          · exact (hnot_same sb3 hsb3'.1 h1' h2').elim
        have hbud := k222_pair_budget (sdiff_subset.trans (hcFin_sub Ca)) (sdiff_subset.trans (hcFin_sub Cb))
          ((hcFin_disj Ca Cb hab).mono sdiff_subset sdiff_subset) hHlin
          (hstar_er2 hsb1'.1) (hstar_er2 hsb2'.1) (hstar_er2 hsb3'.1)
          (hstar_er_disj hsb1'.1 hsb2'.1 hsb12) (hstar_er_disj hsb1'.1 hsb3'.1 hsb13) (hstar_er_disj hsb2'.1 hsb3'.1 hsb23)
          (fun t ht => ⟨hQa_hit sb1 hsb1'.2 t ht, hQa_hit sb2 hsb2'.2 t ht, hQa_hit sb3 hsb3'.2 t ht⟩)
          hQb_meets2
        omega
  by_cases hle : (cFin C1).card ≤ (cFin C2).card
  · exact kill_2comp C1 C2 h12 hsum2 (by have := hcFin_pos C1; obtain ⟨m, hm⟩ := hodd12.1; omega)
      (by obtain ⟨m, hm⟩ := hodd12.1; omega) hodd12.1
  · exact kill_2comp C2 C1 h12.symm (by omega) (by have := hcFin_pos C2; obtain ⟨m, hm⟩ := hodd12.2; omega)
      (by obtain ⟨m, hm⟩ := hodd12.2; omega) hodd12.2

/-- Every linear triple packing K on Fin 12 with |K| ≤ 12 (and full support when |K| = 12)
either admits a paired 6-coloring, or satisfies FanoIn K ∨ NineHighTd K ∨ OneEleven K. -/
theorem paired_six_or_violator (K : Space) (hK : K.card ≤ 12)
    (hfull : K.card = 12 → (K.biUnion id).card = 12)
    (h3 : ∀ a ∈ K, a.card = 3) (hlin : Linear K) :
    (∃ c : ↑K → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      (∀ γ : Fin 6, (K.attach.filter fun A => c A = γ).card ≤ 2)) ∨
    FanoIn K ∨ NineHighTd K ∨ OneEleven K := by
  let d := 12 - K.card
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
  by_cases hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U
  · left
    obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
    have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
    let partner (v : W) : W := Classical.choose (hM_ex v).exists
    have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
    have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
      (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
    have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
      have h' := hpart_adj v; rw [h] at h'
      exact Gaux.loopless.irrefl v (M.adj_sub h')
    let eq12 : W ≃ Fin 12 := Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
    let reps : Finset W := Finset.univ.filter fun v => eq12 v < eq12 (partner v)
    let nonreps : Finset W := Finset.univ.filter fun v => eq12 (partner v) < eq12 v
    have hreps_disj : Disjoint reps nonreps := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hreps_union : reps ∪ nonreps = Finset.univ := by
      ext v; simp only [reps, nonreps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _; trivial
      · intro _
        have hne : eq12 v ≠ eq12 (partner v) := fun h => hpart_ne v (eq12.injective h).symm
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
    have hreps6 : reps.card = 6 := by
      have hsum := Finset.card_union_of_disjoint hreps_disj
      rw [hreps_union, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
      omega
    let eReps : reps ≃ Fin 6 := Finset.equivFinOfCardEq hreps6
    let rep (v : W) : W := if eq12 v < eq12 (partner v) then v else partner v
    have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
      dsimp [rep]; split_ifs with h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; rw [hpart_inv]
        have hne : eq12 v ≠ eq12 (partner v) := fun h => hpart_ne v (eq12.injective h).symm
        omega
    have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
      dsimp [rep] at heq; split_ifs at heq with hu hv
      · exact Or.inl heq
      · right; rw [heq, hpart_inv v]
      · right; exact heq
      · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
    let c3 : ↑K → Fin 6 := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
    refine ⟨c3, ?_, ?_⟩
    · intro A B hAB hinter heq
      have hrep : rep (Sum.inl A) = rep (Sum.inl B) := by
        have := congrArg eReps.symm heq
        simp only [c3, Equiv.symm_apply_apply, Subtype.mk.injEq] at this; exact this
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
          have := congrArg (fun x => x.1) (congrArg eReps.symm hc); simpa [c3, r] using this
        have hrep_rr : rep r = r := by
          dsimp [rep]; rw [if_pos (Finset.mem_filter.mp (eReps.symm γ).2).2]
        rcases hrep_eq r (Sum.inl A) (hrep_rr.trans hrep_r.symm) with h | h
        · rw [← h]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)
      have hcard_le2 : ({r, partner r} : Finset W).card ≤ 2 := Finset.card_le_two
      rw [← Finset.card_image_of_injective (K.attach.filter fun A => c3 A = γ)
        (Sum.inl_injective : Function.Injective (Sum.inl : ↑K → W))]
      exact (Finset.card_le_card hsub).trans hcard_le2
  · right
    push Not at hno_tutte
    obtain ⟨U, hU⟩ := hno_tutte
    rw [SimpleGraph.IsTutteViolator] at hU
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    have hno_apex : ∀ j : Fin d, Sum.inr j ∈ U := by
      by_contra hex_apex
      push Not at hex_apex
      obtain ⟨j0, hj0⟩ := hex_apex
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr j0, by rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]; exact ⟨trivial, hj0⟩⟩
      have hadj_all : ∀ w : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, w ≠ w0 → GU.Adj w w0 := by
        intro w hne
        refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨by simp, w.2.2, by simp, w0.2.2, ?_⟩)
        change gauxAdj K d w.1 (Sum.inr j0)
        cases hw : w.1 with
        | inl A => simp only [gauxAdj]
        | inr i => simp only [gauxAdj]; intro heq; apply hne; apply Subtype.ext; rw [hw, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro C _; rw [Set.mem_singleton_iff]
        obtain ⟨w, hwC⟩ := C.nonempty_supp
        rw [((SimpleGraph.ConnectedComponent.mem_supp_iff C w).mp hwC).symm]
        by_cases hww0 : w = w0
        · rw [hww0]
        · exact SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons (hadj_all w hww0) SimpleGraph.Walk.nil⟩
      have hle1 : GU.oddComponents.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub_comp (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
          refine ⟨6, by omega⟩
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := fun ho =>
          Nat.not_odd_iff_even.mpr heven_verts ((SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho)
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
        omega
      · have hpos : 1 ≤ U.ncard := Nat.pos_of_ne_zero hU0
        omega
    let S : Finset ↑K := Finset.univ.filter fun x => Sum.inl x ∈ U
    let H : Space := K \ S.image Subtype.val
    have hH_sub : H ⊆ K := Finset.sdiff_subset
    have hU_card : U.ncard = S.card + d := by
      have hU_eq : U = ((S.image Sum.inl ∪ Finset.univ.image Sum.inr : Finset W) : Set W) := by
        ext w; simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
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
            · exact hno_apex j
      have hdisj : Disjoint (S.image Sum.inl : Finset W) (Finset.univ.image Sum.inr : Finset W) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2; cases heq
      rw [hU_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    have hH_card : H.card + S.card = K.card := by
      have hsub : S.image Subtype.val ⊆ K := fun b hb => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Subtype.val_injective]
      have : S.card ≤ K.card := by have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
      omega
    have hV_notU : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, x.1 ∉ U := fun x => x.2.2
    let eFun : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → ↑H := fun x =>
      match hw : x.1 with
      | Sum.inl A => ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, fun himg => by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
          have hy' : y = A := Subtype.ext hyx
          exact hV_notU x (hw ▸ hy' ▸ (Finset.mem_filter.mp hy).2)⟩⟩
      | Sum.inr j => False.elim (hV_notU x (hw ▸ hno_apex j))
    let eInv : ↑H → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun ⟨b, hb⟩ =>
      ⟨Sum.inl ⟨b, (Finset.mem_sdiff.mp hb).1⟩, by
        rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
        refine ⟨trivial, fun hU' => (Finset.mem_sdiff.mp hb).2 ?_⟩
        exact Finset.mem_image.mpr ⟨⟨b, (Finset.mem_sdiff.mp hb).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'⟩, rfl⟩⟩
    have heFun_inl : ∀ (A : ↑K) (hx : Sum.inl A ∈ ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
        (eFun ⟨Sum.inl A, hx⟩).1 = A.1 := fun _ _ => rfl
    let iso : GU ≃g disjGraph H :=
      { toFun := eFun, invFun := eInv
        left_inv := fun ⟨w, hw⟩ => by rcases w with A | j; rfl; exact False.elim (hV_notU ⟨Sum.inr j, hw⟩ (hno_apex j))
        right_inv := fun ⟨b, hb⟩ => rfl
        map_rel_iff' := by
          intro x y
          rcases x with ⟨A1 | j1, hx⟩
          · rcases y with ⟨A2 | j2, hy⟩
            · change (disjGraph H).Adj (eFun ⟨Sum.inl A1, hx⟩) (eFun ⟨Sum.inl A2, hy⟩) ↔
                  GU.Adj ⟨Sum.inl A1, hx⟩ ⟨Sum.inl A2, hy⟩
              rw [disjGraph_adj]; constructor
              · rintro ⟨hne, hdisj⟩
                refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                  ⟨by simp, hV_notU ⟨Sum.inl A1, hx⟩, by simp, hV_notU ⟨Sum.inl A2, hy⟩, ?_⟩)
                change Gaux.Adj (Sum.inl A1) (Sum.inl A2); dsimp only [Gaux, gauxAdj]; rw [disjGraph_adj]
                refine ⟨fun h => hne (Subtype.ext ?_), ?_⟩
                · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact congrArg Subtype.val h
                · rw [heFun_inl A1 hx, heFun_inl A2 hy] at hdisj; exact hdisj
              · intro hadj
                have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj (Sum.inl A1) (Sum.inl A2) := hadj
                have hgadj : Gaux.Adj (Sum.inl A1) (Sum.inl A2) :=
                  (SimpleGraph.Subgraph.deleteVerts_adj.mp hsub_adj).2.2.2.2
                dsimp only [Gaux, gauxAdj] at hgadj; rw [disjGraph_adj] at hgadj
                refine ⟨fun h => hgadj.1 (Subtype.ext ?_), ?_⟩
                · have hval := congrArg Subtype.val h; rwa [heFun_inl A1 hx, heFun_inl A2 hy] at hval
                · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact hgadj.2
            · exact False.elim (hV_notU ⟨Sum.inr j2, hy⟩ (hno_apex j2))
          · exact False.elim (hV_notU ⟨Sum.inr j1, hx⟩ (hno_apex j1)) }
    have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
      let f : GU.ConnectedComponent ≃ (disjGraph H).ConnectedComponent := iso.connectedComponentEquiv
      have hf_card : ∀ C : GU.ConnectedComponent, Fintype.card C.supp = Fintype.card (f C).supp := fun C =>
        Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨iso x, by
              change (disjGraph H).connectedComponentMk (iso x) = f C
              rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx]; rfl⟩
            invFun := fun ⟨y, hy⟩ => ⟨iso.symm y, by
              have hy' : (disjGraph H).connectedComponentMk y = f C :=
                (SimpleGraph.ConnectedComponent.mem_supp_iff (f C) y).mp hy
              change GU.connectedComponentMk (iso.symm y) = C
              apply f.injective
              have : f (GU.connectedComponentMk (iso.symm y)) = (disjGraph H).connectedComponentMk (iso (iso.symm y)) := rfl
              rw [this, iso.apply_symm_apply, hy']⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (iso.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ => Subtype.ext (iso.apply_symm_apply y) }
      have h1 : GU.oddComponents.ncard = ∑ C : GU.ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
        have hset : GU.oddComponents =
            ((Finset.univ.filter (fun C : GU.ConnectedComponent => Odd (Fintype.card C.supp)) : Finset _) : Set _) := by
          ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and]; rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        rw [hset, Set.ncard_coe_finset, Finset.card_filter]
      have h2 : (disjGraph H).oddComponents.ncard =
          ∑ C : (disjGraph H).ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
        have hset : (disjGraph H).oddComponents =
            ((Finset.univ.filter (fun C : (disjGraph H).ConnectedComponent => Odd (Fintype.card C.supp)) : Finset _) : Set _) := by
          ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and]; rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        rw [hset, Set.ncard_coe_finset, Finset.card_filter]
      rw [h1, h2]; exact Fintype.sum_equiv f _ _ fun C => by rw [hf_card C]
    have hgt12 : 12 < H.card + (disjGraph H).oddComponents.ncard := by rw [← hodd_eq]; omega
    have heven : Even (H.card + (disjGraph H).oddComponents.ncard) := by
      have h1 : Even (Nat.card ↑H + (disjGraph H).oddComponents.ncard) := by
        rcases Nat.even_or_odd (Nat.card ↑H) with h | h
        · have h2 : ¬ Odd (disjGraph H).oddComponents.ncard :=
            (SimpleGraph.odd_ncard_oddComponents (G := disjGraph H)).not.mpr (Nat.not_odd_iff_even.mpr h)
          exact h.add (Nat.not_odd_iff_even.mp h2)
        · exact h.add_odd ((SimpleGraph.odd_ncard_oddComponents (G := disjGraph H)).mpr h)
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h1
    have h14 : 14 ≤ H.card + (disjGraph H).oddComponents.ncard := by
      rcases heven with ⟨m, hm⟩; omega
    exact classify_tutte6_violator K H hH_sub hK hfull h3 hlin h14

end E19SixPalette

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro K hK hfull h3 hlin
  exact E19SixPalette.paired_six_or_violator K hK hfull h3 hlin
