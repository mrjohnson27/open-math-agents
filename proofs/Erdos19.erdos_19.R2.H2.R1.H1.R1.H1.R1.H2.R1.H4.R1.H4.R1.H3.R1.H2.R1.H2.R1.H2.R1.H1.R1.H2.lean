import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! Standalone proof of H2.R1.H2.R1.H2.R1.H1.R1.H2 (|T_out| <= 7 at |Triples M| = 15). -/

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

private lemma nine_high_of_card12_sub9 {K H : Space} {V9 : Block}
    (hHK : H ⊆ K) (hK : K.card ≤ 12) (hH12 : H.card = 12)
    (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hV9 : V9.card = 9) (hsub : ∀ a ∈ H, a ⊆ V9) : NineHighTd K := by
  have hdeg4 (v : V) (hv : v ∈ V9) : (H.filter (v ∈ ·)).card ≤ 4 := by
    have hdisj : ((H.filter (v ∈ ·)) : Set Block).PairwiseDisjoint (·.erase v) := fun a ha b hb hab => by
      rw [Function.onFun, disjoint_left]; intro w hwa hwb
      have hs : ({v, w} : Block) ⊆ a ∩ b := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩
      have hc := (card_le_card hs).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
      rw [card_pair (mem_erase.mp hwa).1.symm] at hc; omega
    have hbi_sub : (H.filter (v ∈ ·)).biUnion (·.erase v) ⊆ V9.erase v :=
      biUnion_subset.mpr fun a ha => erase_subset_erase v (hsub a (mem_filter.mp ha).1)
    have hbi_c : ((H.filter (v ∈ ·)).biUnion (·.erase v)).card = 2 * (H.filter (v ∈ ·)).card := by
      rw [card_biUnion hdisj]
      calc _ = ∑ _a ∈ H.filter (v ∈ ·), 2 := sum_congr rfl fun a ha => by
                rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
        _ = 2 * (H.filter (v ∈ ·)).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hc := card_le_card hbi_sub
    rw [hbi_c, card_erase_of_mem hv, hV9] at hc; omega
  have hsum36 : ∑ v ∈ V9, (H.filter (v ∈ ·)).card = 36 := by
    simp only [card_filter]; rw [Finset.sum_comm]
    calc _ = ∑ a ∈ H, (a ∩ V9).card := sum_congr rfl fun a _ => by rw [← card_filter]; congr 1; ext v; simp [and_comm]
      _ = ∑ _a ∈ H, 3 := sum_congr rfl fun a ha => by rw [inter_eq_left.mpr (hsub a ha), h3 a ha]
      _ = 36 := by rw [sum_const, smul_eq_mul, hH12]
  have hdeg_eq4 (v : V) (hv : v ∈ V9) : (H.filter (v ∈ ·)).card = 4 := by
    by_contra hne
    have hle3 : (H.filter (v ∈ ·)).card ≤ 3 := by have := hdeg4 v hv; omega
    have hrest : ∑ w ∈ V9.erase v, (H.filter (w ∈ ·)).card ≤ 32 := by
      calc _ ≤ ∑ _w ∈ V9.erase v, 4 := sum_le_sum fun w hw => hdeg4 w (mem_erase.mp hw).2
        _ = 32 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hV9]
    rw [← add_sum_erase _ _ hv] at hsum36; omega
  have hbi_eq : H.biUnion id = V9 := Subset.antisymm (biUnion_subset.mpr hsub) fun v hv => by
    obtain ⟨a, ha⟩ := card_pos.mp (by rw [hdeg_eq4 v hv]; decide : 0 < (H.filter (v ∈ ·)).card)
    exact mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  refine ⟨H, hHK, ?_, by rw [hbi_eq, hV9], fun v hv => by rw [hbi_eq] at hv; rw [hdeg_eq4 v hv]; omega⟩
  have := card_sdiff_add_card_eq_card hHK; omega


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
    by_cases hH12' : H.card = 12
    · exact nine_high_of_card12_sub9 hHK hK hH12' hH3 hHlin hV9_card hH_sub_V9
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
      by_cases hH12' : H.card = 12
      · left
        exact nine_high_of_card12_sub9 hHK hK hH12' hH3 hHlin hV9_card hH_sub_V9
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
  right; left
  have kill_2comp (Ca Cb : Comp) (hab : Ca ≠ Cb) (hsum_c : (cFin Ca).card + (cFin Cb).card = 12)
      (hCa_ge3 : 3 ≤ (cFin Ca).card) (hCa_le5 : (cFin Ca).card ≤ 5) (hCa_odd : Odd (cFin Ca).card) : NineHighTd K := by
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
          (hCa_e : cFin Ca = {ta, tb, tc}) (hdac : Disjoint ta tc) (hdbc : Disjoint tb tc) : NineHighTd K := by
        let U := ta ∪ tb ∪ tc
        by_cases hdab : Disjoint ta tb
        · -- Pairwise disjoint: every u ∈ cFin Cb meets ta, tb, tc → u ⊆ U (card = 9) → NineHighTd K!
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
          have hU9 : U.card = 9 := by
            dsimp [U]
            rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdac, hdbc⟩), card_union_of_disjoint hdab,
                hH3 ta (hcFin_sub Ca hta), hH3 tb (hcFin_sub Ca htb), hH3 tc (hcFin_sub Ca htc)]
          exact nine_high_of_card12_sub9 hHK hK hH12' hH3 hHlin hU9 (fun a ha => (subset_biUnion_of_mem id ha).trans hsub)
        · -- ta and tb intersect at some x0! Then |Xb| ≤ 3 and |Nxb| ≤ 4 (by k22_card_le4 on ta\x0, tb\x0) → |Cb| ≤ 7 < 9!
          exfalso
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
          have hta_ne_tb : ta ≠ tb := by
            intro heq; rw [heq] at hCa_e
            have := card_le_card (show cFin Ca ⊆ {tb, tc} by rw [hCa_e]; intro w hw; simp at hw ⊢; tauto)
            have hle2 : ({tb, tc} : Space).card ≤ 2 := card_le_two; omega
          have hdj_er : Disjoint (ta.erase x0) (tb.erase x0) := disjoint_left.mpr fun w hwa hwb => by
            have hs : ({x0, w} : Block) ⊆ ta ∩ tb := by
              intro q hq; simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl
              · exact mem_inter.mpr ⟨hx0a, hx0b⟩
              · exact mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩
            have hc := (card_le_card hs).trans (hHlin ta (hcFin_sub Ca hta) tb (hcFin_sub Ca htb) hta_ne_tb)
            rw [card_pair (mem_erase.mp hwa).1.symm] at hc; omega
          have hNxb_le4 : ((cFin Cb).filter (x0 ∉ ·)).card ≤ 4 := by
            refine k22_card_le4 ((filter_subset _ _).trans (hcFin_sub Cb)) hHlin
              (by rw [card_erase_of_mem hx0a, hH3 ta (hcFin_sub Ca hta)])
              (by rw [card_erase_of_mem hx0b, hH3 tb (hcFin_sub Ca htb)]) hdj_er ?_ ?_
            · intro u hu
              obtain ⟨w, hw⟩ := hcFin_meet Cb Ca hab.symm u (mem_filter.mp hu).1 ta hta
              exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_erase.mpr ⟨fun h => (mem_filter.mp hu).2 (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩⟩⟩
            · intro u hu
              obtain ⟨w, hw⟩ := hcFin_meet Cb Ca hab.symm u (mem_filter.mp hu).1 tb htb
              exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_erase.mpr ⟨fun h => (mem_filter.mp hu).2 (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩⟩⟩
          have hsp := card_filter_add_card_filter_not (s := cFin Cb) (p := fun u => x0 ∈ u)
          change Xb.card + ((cFin Cb).filter (x0 ∉ ·)).card = (cFin Cb).card at hsp
          omega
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
            exfalso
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
            exfalso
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
          exfalso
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
    exfalso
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
    · exfalso
      by_cases hb2 : (star ∩ cFin Cb).card ≤ 2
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
    exact classify_tutte6_violator K H hH_sub hK h3 hlin h14

end E19SixPalette


/- Close H2.R1.H2.R1.H2.R1.H1.R1.H2: when |T_out| ≤ 7, find a disjoint pair {t1, t2} ⊆ T_out
destroying all Good9 sets of K14, apply paired_six_or_violator to K12 = K14 \ {t1, t2}, and
lift to a (3, 2^6) 7-coloring with v9 in color 0. -/

namespace E19T15ColorLe7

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

private lemma exists_disjoint_pair_of_deg3222222 {F : Space} {V7 : Block}
    (hF5 : F.card = 5) (hV7 : V7.card = 7) (h3 : ∀ t ∈ F, t.card = 3) (hlin : Linear F)
    (hsub : ∀ t ∈ F, t ⊆ V7)
    (hge2 : ∀ v ∈ V7, 2 ≤ (F.filter (v ∈ ·)).card) :
    ∃ f1 ∈ F, ∃ f2 ∈ F, Disjoint f1 f2 := by
  have hle3 (v : V) (hv : v ∈ V7) : (F.filter (v ∈ ·)).card ≤ 3 := by
    have := deg_on_sub h3 hlin hsub hv; omega
  have hsum15 : ∑ v ∈ V7, (F.filter (v ∈ ·)).card = 15 := by
    simp only [card_filter]; rw [Finset.sum_comm]
    calc _ = ∑ t ∈ F, (t ∩ V7).card := sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext v; simp [and_comm]
      _ = ∑ _t ∈ F, 3 := sum_congr rfl fun t ht => by rw [inter_eq_left.mpr (hsub t ht), h3 t ht]
      _ = 15 := by rw [sum_const, smul_eq_mul, hF5]
  obtain ⟨w0, hw0V, hw0_3⟩ : ∃ w0 ∈ V7, (F.filter (w0 ∈ ·)).card = 3 := by
    by_contra! hall
    have hle14 : ∑ v ∈ V7, (F.filter (v ∈ ·)).card ≤ 14 := by
      calc _ ≤ ∑ _v ∈ V7, 2 := sum_le_sum fun v hv => by have := hle3 v hv; have := hall v hv; omega
        _ = 14 := by rw [sum_const, smul_eq_mul, hV7]
    omega
  have hoth_2 (v : V) (hv : v ∈ V7.erase w0) : (F.filter (v ∈ ·)).card = 2 := by
    by_contra hne
    have h3v : (F.filter (v ∈ ·)).card = 3 := by have := hge2 v (mem_erase.mp hv).2; have := hle3 v (mem_erase.mp hv).2; omega
    have hrest : 10 ≤ ∑ u ∈ (V7.erase w0).erase v, (F.filter (u ∈ ·)).card := by
      calc 10 = 2 * ((V7.erase w0).erase v).card := by
              rw [card_erase_of_mem hv, card_erase_of_mem hw0V, hV7]
        _ = ∑ _u ∈ (V7.erase w0).erase v, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun u hu => hge2 u (mem_erase.mp (mem_erase.mp hu).2).2
    rw [← add_sum_erase _ _ hw0V, ← add_sum_erase _ _ hv] at hsum15; omega
  -- The 3 triples through w0 cover ALL 6 vertices of V7.erase w0!
  let Fw := F.filter (w0 ∈ ·)
  have hcov : Fw.biUnion (·.erase w0) = V7.erase w0 := by
    have hdisj : (Fw : Set Block).PairwiseDisjoint (·.erase w0) := fun a ha b hb hab => by
      rw [Function.onFun, disjoint_left]; intro x hxa hxb
      have hs : ({w0, x} : Block) ⊆ a ∩ b := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
      have hc := (card_le_card hs).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hc; omega
    refine eq_of_subset_of_card_le (biUnion_subset.mpr fun a ha => erase_subset_erase w0 (hsub a (mem_filter.mp ha).1)) ?_
    rw [card_biUnion hdisj, card_erase_of_mem hw0V, hV7]
    refine le_of_eq <| calc 6 = 2 * Fw.card := by change 6 = 2 * (F.filter (w0 ∈ ·)).card; omega
      _ = ∑ _a ∈ Fw, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ a ∈ Fw, (a.erase w0).card := sum_congr rfl fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
  -- Remaining 2 triples of F \ Fw are disjoint!
  let Fno := F.filter (w0 ∉ ·)
  have hFno2 : Fno.card = 2 := by
    have := card_filter_add_card_filter_not (s := F) (p := fun t => w0 ∈ t)
    change (F.filter (w0 ∈ ·)).card + Fno.card = F.card at this; omega
  obtain ⟨f1, f2, hf12, hFno_eq⟩ := card_eq_two.mp hFno2
  have hf1m : f1 ∈ Fno := hFno_eq.symm ▸ by simp
  have hf2m : f2 ∈ Fno := hFno_eq.symm ▸ by simp
  refine ⟨f1, (mem_filter.mp hf1m).1, f2, (mem_filter.mp hf2m).1, disjoint_left.mpr fun v hv1 hv2 => ?_⟩
  have hvw0 : v ≠ w0 := fun h => (mem_filter.mp hf1m).2 (h ▸ hv1)
  have hv_er : v ∈ V7.erase w0 := mem_erase.mpr ⟨hvw0, hsub f1 (mem_filter.mp hf1m).1 hv1⟩
  obtain ⟨fw, hfw, hv_fw⟩ := mem_biUnion.mp (hcov.symm ▸ hv_er)
  have h3sub : ({fw, f1, f2} : Space) ⊆ F.filter (v ∈ ·) := by
    simp [insert_subset_iff, (mem_filter.mp hfw).1, (mem_erase.mp hv_fw).2,
      (mem_filter.mp hf1m).1, hv1, (mem_filter.mp hf2m).1, hv2]
  have hn1 : fw ≠ f1 := fun h => (mem_filter.mp hf1m).2 (h ▸ (mem_filter.mp hfw).2)
  have hn2 : fw ≠ f2 := fun h => (mem_filter.mp hf2m).2 (h ▸ (mem_filter.mp hfw).2)
  have hc := card_le_card h3sub
  rw [card_insert_of_notMem (by simp [hn1, hn2]), card_pair hf12, hoth_2 v hv_er] at hc; omega

/-- Pair count: a family Q1 of triples inside U and Q2 of triples each meeting U in 2 vertices
satisfy 3 * Q1.card + Q2.card ≤ U.card.choose 2 (by linearity). -/
private lemma pair_count_disjoint {Q1 Q2 : Space} {U : Block}
    (hdj : Disjoint Q1 Q2) (hlin : Linear (Q1 ∪ Q2))
    (h1 : ∀ t ∈ Q1, t.card = 3 ∧ t ⊆ U)
    (h2 : ∀ t ∈ Q2, 2 ≤ (t ∩ U).card) :
    3 * Q1.card + Q2.card ≤ U.card.choose 2 := by
  have hpair_dj : ((Q1 ∪ Q2 : Space) : Set Block).PairwiseDisjoint (fun t => (t ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]; intro p hp1 hp2
    have hs1 := (mem_powersetCard.mp hp1).1; have hs2 := (mem_powersetCard.mp hp2).1
    have hp_sub : p ⊆ a ∩ b := fun w hw => mem_inter.mpr ⟨(mem_inter.mp (hs1 hw)).1, (mem_inter.mp (hs2 hw)).1⟩
    have hc := (card_le_card hp_sub).trans (hlin a ha b hb hab)
    rw [(mem_powersetCard.mp hp1).2] at hc; omega
  have hbi_sub : (Q1 ∪ Q2).biUnion (fun t => (t ∩ U).powersetCard 2) ⊆ U.powersetCard 2 :=
    biUnion_subset.mpr fun t _ p hp =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans inter_subset_right, (mem_powersetCard.mp hp).2⟩
  have hle := card_le_card hbi_sub
  rw [card_powersetCard, card_biUnion hpair_dj, sum_union hdj] at hle
  have s1 : 3 * Q1.card = ∑ t ∈ Q1, ((t ∩ U).powersetCard 2).card := by
    calc 3 * Q1.card = ∑ _t ∈ Q1, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ t ∈ Q1, ((t ∩ U).powersetCard 2).card := sum_congr rfl fun t ht => by
            rw [card_powersetCard, inter_eq_left.mpr (h1 t ht).2, (h1 t ht).1]; decide
  have s2 : Q2.card ≤ ∑ t ∈ Q2, ((t ∩ U).powersetCard 2).card := by
    calc Q2.card = ∑ _t ∈ Q2, 1 := by simp
      _ ≤ ∑ t ∈ Q2, ((t ∩ U).powersetCard 2).card := sum_le_sum fun t ht => by
            rw [card_powersetCard]; have h2t := h2 t ht
            have h22 : (2 : ℕ).choose 2 = 1 := by decide
            have : (2 : ℕ).choose 2 ≤ (t ∩ U).card.choose 2 := Nat.choose_le_choose 2 h2t
            omega
  omega

/-- No Fano plane lies inside a 14-triple linear packing K14 on 11 vertices. -/
private lemma no_fano_in_K14 {K14 : Space} {v9 : V}
    (hK14 : K14.card = 14) (h3 : ∀ t ∈ K14, t.card = 3) (hlin : Linear K14)
    (hv9 : ∀ t ∈ K14, v9 ∉ t) : ¬ E19SixPalette.FanoIn K14 := by
  rintro ⟨F, hFK, hF7, hV7, hdeg3⟩
  let V7 := F.biUnion id
  have hV7_sub : V7 ⊆ (univ : Block).erase v9 := biUnion_subset.mpr fun t ht w hw =>
    mem_erase.mpr ⟨fun h => hv9 t (hFK ht) (h ▸ hw), mem_univ _⟩
  let O4 := ((univ : Block).erase v9) \ V7
  have hO4_4 : O4.card = 4 := by
    dsimp [O4]; rw [card_sdiff_of_subset hV7_sub, card_erase_of_mem (mem_univ v9), card_univ, Fintype.card_fin, hV7]
  -- F covers ALL 21 pairs of V7, so every t ∈ K14 \ F has (t ∩ V7).card ≤ 1, hence (t ∩ O4).card ≥ 2!
  have hcov_V7 : F.biUnion (fun t => t.powersetCard 2) = V7.powersetCard 2 := by
    have hdj : (F : Set Block).PairwiseDisjoint (·.powersetCard 2) := fun a ha b hb hab => by
      rw [Function.onFun, disjoint_left]; intro p hp1 hp2
      have hc := (card_le_card (subset_inter (mem_powersetCard.mp hp1).1 (mem_powersetCard.mp hp2).1)).trans
        (hlin a (hFK ha) b (hFK hb) hab)
      rw [(mem_powersetCard.mp hp1).2] at hc; omega
    refine eq_of_subset_of_card_le (biUnion_subset.mpr fun t ht p hp =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans (subset_biUnion_of_mem id ht), (mem_powersetCard.mp hp).2⟩) ?_
    rw [card_biUnion hdj, card_powersetCard, hV7]
    refine le_of_eq <| calc Nat.choose 7 2 = 21 := by decide
      _ = 3 * F.card := by omega
      _ = ∑ _t ∈ F, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ t ∈ F, (t.powersetCard 2).card := sum_congr rfl fun t ht => by
            rw [card_powersetCard, h3 t (hFK ht)]; decide
  have hO4_ge2 (t : Block) (ht : t ∈ K14 \ F) : 2 ≤ (t ∩ O4).card := by
    have htK := (mem_sdiff.mp ht).1; have htnF := (mem_sdiff.mp ht).2
    have hV7_le1 : (t ∩ V7).card ≤ 1 := by
      by_contra! hgt1
      obtain ⟨p, hp⟩ := exists_subset_card_eq hgt1
      have hp_in : p ∈ F.biUnion (·.powersetCard 2) :=
        hcov_V7.symm ▸ mem_powersetCard.mpr ⟨hp.1.trans inter_subset_right, hp.2⟩
      obtain ⟨f, hf, hpf⟩ := mem_biUnion.mp hp_in
      have hne : t ≠ f := fun h => htnF (h ▸ hf)
      have hc := (card_le_card (subset_inter (hp.1.trans inter_subset_left) (mem_powersetCard.mp hpf).1)).trans
        (hlin t htK f (hFK hf) hne)
      rw [hp.2] at hc; omega
    have hsp := card_sdiff_add_card_inter t V7
    have hsub : t \ V7 ⊆ t ∩ O4 := fun w hw =>
      mem_inter.mpr ⟨(mem_sdiff.mp hw).1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hv9 t htK (h ▸ (mem_sdiff.mp hw).1), mem_univ _⟩, (mem_sdiff.mp hw).2⟩⟩
    have := card_le_card hsub; rw [h3 t htK] at hsp; omega
  have hpc := pair_count_disjoint (Q1 := ∅) (Q2 := K14 \ F) (U := O4) (disjoint_empty_left _)
    (by rw [empty_union]; exact fun a ha b hb => hlin a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
    (by simp) hO4_ge2
  have hrest7 : (K14 \ F).card = 7 := by have := card_sdiff_add_card_eq_card hFK; omega
  have h42 : (4 : ℕ).choose 2 = 6 := by decide
  rw [card_empty, hO4_4, h42, hrest7] at hpc; omega

/-- In a 15-triple packing with td v9 = 1 and unique triple t0 through v9, T_out always has a disjoint pair. -/

private lemma exists_disjoint_pair_Tout' {K14 T_out T_in : Space} {v9 a b : V} {t0 : Block}
    (hK14 : K14.card = 14) (h3 : ∀ t ∈ K14, t.card = 3) (hlin : Linear K14)
    (ht0_eq : t0 = {v9, a, b}) (hab : a ≠ b) (hav9 : a ≠ v9) (hbv9 : b ≠ v9)
    (hTout_def : T_out = K14.filter (Disjoint · t0))
    (hTin_def : T_in = K14 \ T_out)
    (hK14_nv9 : ∀ t ∈ K14, v9 ∉ t)
    (hK14_lin_t0 : ∀ t ∈ K14, (t ∩ t0).card ≤ 1) :
    ∃ t1 ∈ T_out, ∃ t2 ∈ T_out, Disjoint t1 t2 := by
  have hTout_sub : T_out ⊆ K14 := hTout_def ▸ filter_subset _ _
  have hTin_sub : T_in ⊆ K14 := hTin_def ▸ sdiff_subset
  have hTin_a_le4 : (T_in.filter (a ∈ ·)).card ≤ 4 := by
    have hdisj : ((T_in.filter (a ∈ ·)) : Set Block).PairwiseDisjoint (·.erase a) := fun t1 h1 t2 h2 hne => by
      rw [Function.onFun, disjoint_left]; intro w hw1 hw2
      have hs : ({a, w} : Block) ⊆ t1 ∩ t2 := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
      have hc := (card_le_card hs).trans (hlin t1 (hTin_sub (mem_filter.mp h1).1) t2 (hTin_sub (mem_filter.mp h2).1) hne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hc; omega
    have hbi_sub : (T_in.filter (a ∈ ·)).biUnion (·.erase a) ⊆ (univ : Block) \ t0 := biUnion_subset.mpr fun t ht w hw => by
      have htK := hTin_sub (mem_filter.mp ht).1; have hat := (mem_filter.mp ht).2
      have hwne := (mem_erase.mp hw).1; have hwt := (mem_erase.mp hw).2
      refine mem_sdiff.mpr ⟨mem_univ _, fun hwt0 => ?_⟩
      have hs : ({a, w} : Block) ⊆ t ∩ t0 := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨hat, by rw [ht0_eq]; simp⟩
        · exact mem_inter.mpr ⟨hwt, hwt0⟩
      have hc := (card_le_card hs).trans (hK14_lin_t0 t htK)
      rw [card_pair hwne.symm] at hc; omega
    have hbi_c : ((T_in.filter (a ∈ ·)).biUnion (·.erase a)).card = 2 * (T_in.filter (a ∈ ·)).card := by
      rw [card_biUnion hdisj]
      calc _ = ∑ _t ∈ T_in.filter (a ∈ ·), 2 := sum_congr rfl fun t ht => by
                rw [card_erase_of_mem (mem_filter.mp ht).2, h3 t (hTin_sub (mem_filter.mp ht).1)]
        _ = 2 * (T_in.filter (a ∈ ·)).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have ht0_3 : t0.card = 3 := by rw [ht0_eq, card_insert_of_notMem (by simp [hav9.symm, hbv9.symm]), card_pair hab]
    have hc := card_le_card hbi_sub
    rw [hbi_c, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ht0_3] at hc; omega
  have hTin_b_le4 : (T_in.filter (b ∈ ·)).card ≤ 4 := by
    have hdisj : ((T_in.filter (b ∈ ·)) : Set Block).PairwiseDisjoint (·.erase b) := fun t1 h1 t2 h2 hne => by
      rw [Function.onFun, disjoint_left]; intro w hw1 hw2
      have hs : ({b, w} : Block) ⊆ t1 ∩ t2 := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
      have hc := (card_le_card hs).trans (hlin t1 (hTin_sub (mem_filter.mp h1).1) t2 (hTin_sub (mem_filter.mp h2).1) hne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hc; omega
    have hbi_sub : (T_in.filter (b ∈ ·)).biUnion (·.erase b) ⊆ (univ : Block) \ t0 := biUnion_subset.mpr fun t ht w hw => by
      have htK := hTin_sub (mem_filter.mp ht).1; have hbt := (mem_filter.mp ht).2
      have hwne := (mem_erase.mp hw).1; have hwt := (mem_erase.mp hw).2
      refine mem_sdiff.mpr ⟨mem_univ _, fun hwt0 => ?_⟩
      have hs : ({b, w} : Block) ⊆ t ∩ t0 := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨hbt, by rw [ht0_eq]; simp⟩
        · exact mem_inter.mpr ⟨hwt, hwt0⟩
      have hc := (card_le_card hs).trans (hK14_lin_t0 t htK)
      rw [card_pair hwne.symm] at hc; omega
    have hbi_c : ((T_in.filter (b ∈ ·)).biUnion (·.erase b)).card = 2 * (T_in.filter (b ∈ ·)).card := by
      rw [card_biUnion hdisj]
      calc _ = ∑ _t ∈ T_in.filter (b ∈ ·), 2 := sum_congr rfl fun t ht => by
                rw [card_erase_of_mem (mem_filter.mp ht).2, h3 t (hTin_sub (mem_filter.mp ht).1)]
        _ = 2 * (T_in.filter (b ∈ ·)).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have ht0_3 : t0.card = 3 := by rw [ht0_eq, card_insert_of_notMem (by simp [hav9.symm, hbv9.symm]), card_pair hab]
    have hc := card_le_card hbi_sub
    rw [hbi_c, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ht0_3] at hc; omega
  have hTin_cov : T_in ⊆ T_in.filter (a ∈ ·) ∪ T_in.filter (b ∈ ·) := fun t ht => by
    have htK := hTin_sub ht
    have hndj : ¬ Disjoint t t0 := fun hd => (mem_sdiff.mp (hTin_def ▸ ht)).2 (hTout_def ▸ mem_filter.mpr ⟨htK, hd⟩)
    obtain ⟨w, hw⟩ := not_disjoint_iff_nonempty_inter.mp hndj
    have hwt := (mem_inter.mp hw).1; have hwt0 := (mem_inter.mp hw).2
    rw [ht0_eq] at hwt0; simp only [mem_insert, mem_singleton] at hwt0
    rcases hwt0 with rfl | rfl | rfl
    · exact (hK14_nv9 t htK hwt).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, hwt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, hwt⟩)
  have hTin_le8 : T_in.card ≤ 8 := (card_le_card hTin_cov).trans ((card_union_le _ _).trans (by omega))
  have hsp14 : T_in.card + T_out.card = 14 := by
    rw [hTin_def, card_sdiff_add_card_eq_card hTout_sub, hK14]
  have hTout_ge6 : 6 ≤ T_out.card := by omega
  -- Suppose for contradiction T_out is pairwise intersecting!
  by_contra! hno_dj
  have hmeet_out (t1 t2 : Block) (h1 : t1 ∈ T_out) (h2 : t2 ∈ T_out) : (t1 ∩ t2).Nonempty :=
    not_disjoint_iff_nonempty_inter.mp (hno_dj t1 h1 t2 h2)
  let W9 := (univ : Block) \ t0
  have ht0_3 : t0.card = 3 := by rw [ht0_eq, card_insert_of_notMem (by simp [hav9.symm, hbv9.symm]), card_pair hab]
  have hW9_9 : W9.card = 9 := by dsimp [W9]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ht0_3]
  have hTout_dj (t : Block) (ht : t ∈ T_out) : Disjoint t t0 := by rw [hTout_def] at ht; exact (mem_filter.mp ht).2
  have hTout_sub_W9 (t : Block) (ht : t ∈ T_out) : t ⊆ W9 := fun w hw =>
    mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (hTout_dj t ht) hw⟩
  -- Every v ∈ W9 has deg_{T_out}(v) ≤ 3 (if ≥ 4, any other triple cannot meet 4 disjoint pairs, so |T_out| = deg ≤ 4 < 6)!
  have hdeg_le3 (v : V) (hv : v ∈ W9) : (T_out.filter (v ∈ ·)).card ≤ 3 := by
    by_contra! hgt3
    have hall_v : ∀ t ∈ T_out, v ∈ t := fun t ht => by
      by_contra hnv
      let st := T_out.filter (v ∈ ·)
      have hst_dj : (st : Set Block).PairwiseDisjoint (·.erase v) := fun a ha b hb hab' => by
        rw [Function.onFun, disjoint_left]; intro w hwa hwb
        have hs : ({v, w} : Block) ⊆ a ∩ b := by
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
          · exact mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩
        have hc := (card_le_card hs).trans (hlin a (hTout_sub (mem_filter.mp ha).1) b (hTout_sub (mem_filter.mp hb).1) hab')
        rw [card_pair (mem_erase.mp hwa).1.symm] at hc; omega
      have hpick (a : Block) (ha : a ∈ st) : (t ∩ a.erase v).Nonempty := by
        obtain ⟨w, hw⟩ := hmeet_out t a ht (mem_filter.mp ha).1
        exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_erase.mpr ⟨fun h => hnv (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩⟩⟩
      let f : Block → V := fun a => if ha : a ∈ st then (hpick a ha).choose else 0
      have himg : st.image f ⊆ t := fun w hw => by
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hw; simp only [f, dif_pos ha]; exact (mem_inter.mp (hpick a ha).choose_spec).1
      have hinj : Set.InjOn f (st : Set Block) := fun a ha b hb heq => by
        by_contra hne; dsimp only [f] at heq; rw [dif_pos (mem_coe.mp ha), dif_pos (mem_coe.mp hb)] at heq
        exact disjoint_left.mp (hst_dj ha hb hne) (mem_inter.mp (hpick a ha).choose_spec).2
          (heq ▸ (mem_inter.mp (hpick b hb).choose_spec).2)
      have hc := card_le_card himg; rw [card_image_of_injOn hinj, h3 t (hTout_sub ht)] at hc; change (T_out.filter (v ∈ ·)).card ≤ 3 at hc; omega
    have h4 := deg_on_sub (fun a ha => h3 a (hTout_sub ha)) (fun a ha b hb => hlin a (hTout_sub ha) b (hTout_sub hb)) hTout_sub_W9 hv
    have heq : T_out.filter (v ∈ ·) = T_out := filter_true_of_mem hall_v
    rw [heq, hW9_9] at h4; omega
  -- Pick t1 ∈ T_out; since |T_out.erase t1| ≥ 5 and each v ∈ t1 has ≤ 2 other triples, some x ∈ t1 has deg_{T_out}(x) = 3!
  obtain ⟨t1, ht1⟩ := card_pos.mp (by omega : 0 < T_out.card)
  obtain ⟨x, hx1, hx3⟩ : ∃ x ∈ t1, (T_out.filter (x ∈ ·)).card = 3 := by
    by_contra! hall
    have hcov : T_out.erase t1 ⊆ t1.biUnion fun w => (T_out.filter (w ∈ ·)).erase t1 := fun t ht => by
      obtain ⟨w, hw⟩ := hmeet_out t t1 (mem_erase.mp ht).2 ht1
      exact mem_biUnion.mpr ⟨w, (mem_inter.mp hw).2, mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_filter.mpr ⟨(mem_erase.mp ht).2, (mem_inter.mp hw).1⟩⟩⟩
    have hle3 : (T_out.erase t1).card ≤ 3 := by
      calc _ ≤ (t1.biUnion fun w => (T_out.filter (w ∈ ·)).erase t1).card := card_le_card hcov
        _ ≤ ∑ w ∈ t1, ((T_out.filter (w ∈ ·)).erase t1).card := card_biUnion_le
        _ ≤ ∑ _w ∈ t1, 1 := sum_le_sum fun w hw => by
              rw [card_erase_of_mem (mem_filter.mpr ⟨ht1, hw⟩)]
              have := hdeg_le3 w (hTout_sub_W9 t1 ht1 hw); have := hall w hw; omega
        _ = 3 := by rw [sum_const, smul_eq_mul, h3 t1 (hTout_sub ht1)]
    rw [card_erase_of_mem ht1] at hle3; omega
  -- Let stx := T_out.filter (x ∈ ·) (size 3), V7 := stx.biUnion id (size 7, subset of W9).
  -- Every s ∈ T_out meets all 3 triples of stx -> s ⊆ V7!
  let stx := T_out.filter (x ∈ ·)
  let V7 := stx.biUnion id
  have hstx_dj : (stx : Set Block).PairwiseDisjoint (·.erase x) := fun a ha b hb hab' => by
    rw [Function.onFun, disjoint_left]; intro w hwa hwb
    have hs : ({x, w} : Block) ⊆ a ∩ b := by
      intro q hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩
    have hc := (card_le_card hs).trans (hlin a (hTout_sub (mem_filter.mp ha).1) b (hTout_sub (mem_filter.mp hb).1) hab')
    rw [card_pair (mem_erase.mp hwa).1.symm] at hc; omega
  have hV7_sub_W9 : V7 ⊆ W9 := biUnion_subset.mpr fun t ht => hTout_sub_W9 t (mem_filter.mp ht).1
  have hV7_7 : V7.card = 7 := by
    have hsp : V7 = insert x (stx.biUnion (·.erase x)) := by
      ext w; simp only [V7, mem_biUnion, id_eq, mem_insert, mem_erase]
      constructor
      · rintro ⟨t, ht, hwt⟩
        by_cases hwx : w = x; exact Or.inl hwx; exact Or.inr ⟨t, ht, hwx, hwt⟩
      · rintro (rfl | ⟨t, ht, _, hwt⟩)
        · exact ⟨t1, mem_filter.mpr ⟨ht1, hx1⟩, hx1⟩
        · exact ⟨t, ht, hwt⟩
    have hxn : x ∉ stx.biUnion (·.erase x) := fun h => by obtain ⟨_, _, hx'⟩ := mem_biUnion.mp h; exact (mem_erase.mp hx').1 rfl
    rw [hsp, card_insert_of_notMem hxn, card_biUnion hstx_dj]
    have h6 : ∑ t ∈ stx, (t.erase x).card = 6 := by
      calc _ = ∑ _t ∈ stx, 2 := sum_congr rfl fun t ht => by
                rw [card_erase_of_mem (mem_filter.mp ht).2, h3 t (hTout_sub (mem_filter.mp ht).1)]
        _ = 6 := by rw [sum_const, smul_eq_mul, hx3]
    omega
  have hTout_sub_V7 (s : Block) (hs : s ∈ T_out) : s ⊆ V7 := by
    by_cases hxs : x ∈ s
    · exact subset_biUnion_of_mem id (mem_filter.mpr ⟨hs, hxs⟩)
    · have hpick (t : Block) (ht : t ∈ stx) : (s ∩ t.erase x).Nonempty := by
        obtain ⟨w, hw⟩ := hmeet_out s t hs (mem_filter.mp ht).1
        exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_erase.mpr ⟨fun h => hxs (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩⟩⟩
      let f : Block → V := fun t => if ht : t ∈ stx then (hpick t ht).choose else 0
      have himg : stx.image f ⊆ s ∩ V7 := fun w hw => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hw; simp only [f, dif_pos ht]
        have hsp := (hpick t ht).choose_spec
        exact mem_inter.mpr ⟨(mem_inter.mp hsp).1, mem_biUnion.mpr ⟨t, ht, (mem_erase.mp (mem_inter.mp hsp).2).2⟩⟩
      have hinj : Set.InjOn f (stx : Set Block) := fun a ha b hb heq => by
        by_contra hne; dsimp only [f] at heq; rw [dif_pos (mem_coe.mp ha), dif_pos (mem_coe.mp hb)] at heq
        exact disjoint_left.mp (hstx_dj ha hb hne) (mem_inter.mp (hpick a ha).choose_spec).2
          (heq ▸ (mem_inter.mp (hpick b hb).choose_spec).2)
      have hc := card_le_card himg; rw [card_image_of_injOn hinj, hx3] at hc
      have heq : s ∩ V7 = s := eq_of_subset_of_card_le inter_subset_left (by rw [h3 s (hTout_sub hs)]; exact hc)
      exact heq ▸ inter_subset_right
  -- Split T_in into triples meeting O2 := W9 \ V7 (card 2, so ≤ 2 * 2 = 4 triples!)
  -- and triples with (t ∩ V7).card = 2 (≤ 21 - 3 * T_out.card)!
  let O2 := W9 \ V7
  have hO2_2 : O2.card = 2 := by dsimp [O2]; rw [card_sdiff_of_subset hV7_sub_W9, hW9_9, hV7_7]
  let Tin_O2 := T_in.filter fun t => (t ∩ O2).Nonempty
  let Tin_V7 := T_in.filter fun t => ¬ (t ∩ O2).Nonempty
  have hTinO2_le4 : Tin_O2.card ≤ 4 := by
    have hcov : Tin_O2 ⊆ O2.biUnion fun w => T_in.filter (w ∈ ·) := fun t ht => by
      obtain ⟨w, hw⟩ := (mem_filter.mp ht).2
      exact mem_biUnion.mpr ⟨w, (mem_inter.mp hw).2, mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_inter.mp hw).1⟩⟩
    have hdeg_O2 (w : V) (hw : w ∈ O2) : (T_in.filter (w ∈ ·)).card ≤ 2 := by
      have hsub : T_in.filter (w ∈ ·) ⊆ (T_in.filter fun t => a ∈ t ∧ w ∈ t) ∪ (T_in.filter fun t => b ∈ t ∧ w ∈ t) := fun t ht => by
        have htIn := (mem_filter.mp ht).1; have hwt := (mem_filter.mp ht).2
        rcases mem_union.mp (hTin_cov htIn) with ha' | hb'
        · exact mem_union_left _ (mem_filter.mpr ⟨htIn, (mem_filter.mp ha').2, hwt⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨htIn, (mem_filter.mp hb').2, hwt⟩)
      have hw_nt0 : w ∉ t0 := (mem_sdiff.mp (mem_sdiff.mp hw).1).2
      have hwa : w ≠ a := fun h => hw_nt0 (by rw [ht0_eq, h]; simp)
      have hwb : w ≠ b := fun h => hw_nt0 (by rw [ht0_eq, h]; simp)
      have ha1 : (T_in.filter fun t => a ∈ t ∧ w ∈ t).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
        by_contra hne
        have hs : ({a, w} : Block) ⊆ t1 ∩ t2 := by
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
        have hc := (card_le_card hs).trans (hlin t1 (hTin_sub (mem_filter.mp h1).1) t2 (hTin_sub (mem_filter.mp h2).1) hne)
        rw [card_pair hwa.symm] at hc; omega
      have hb1 : (T_in.filter fun t => b ∈ t ∧ w ∈ t).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
        by_contra hne
        have hs : ({b, w} : Block) ⊆ t1 ∩ t2 := by
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
        have hc := (card_le_card hs).trans (hlin t1 (hTin_sub (mem_filter.mp h1).1) t2 (hTin_sub (mem_filter.mp h2).1) hne)
        rw [card_pair hwb.symm] at hc; omega
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    calc Tin_O2.card ≤ (O2.biUnion fun w => T_in.filter (w ∈ ·)).card := card_le_card hcov
      _ ≤ ∑ w ∈ O2, (T_in.filter (w ∈ ·)).card := card_biUnion_le
      _ ≤ ∑ _w ∈ O2, 2 := sum_le_sum hdeg_O2
      _ = 4 := by rw [sum_const, smul_eq_mul, hO2_2]
  have hpc := pair_count_disjoint (Q1 := T_out) (Q2 := Tin_V7) (U := V7)
    (disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (hTin_def ▸ (mem_filter.mp h2).1)).2 h1)
    (fun t1 h1 t2 h2 => hlin t1 ((mem_union.mp h1).elim (fun h => hTout_sub h) (fun h => hTin_sub (mem_filter.mp h).1))
      t2 ((mem_union.mp h2).elim (fun h => hTout_sub h) (fun h => hTin_sub (mem_filter.mp h).1)))
    (fun t ht => ⟨h3 t (hTout_sub ht), hTout_sub_V7 t ht⟩)
    (fun t ht => by
      have htK := hTin_sub (mem_filter.mp ht).1
      have hnoO2 := (mem_filter.mp ht).2
      have hsub : t \ t0 ⊆ t ∩ V7 := fun w hw => by
        have hwW9 : w ∈ W9 := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩
        have hwV7 : w ∈ V7 := by
          by_contra hnv; exact hnoO2 ⟨w, mem_inter.mpr ⟨(mem_sdiff.mp hw).1, mem_sdiff.mpr ⟨hwW9, hnv⟩⟩⟩
        exact mem_inter.mpr ⟨(mem_sdiff.mp hw).1, hwV7⟩
      have hsp := card_sdiff_add_card_inter t t0
      have h1 := hK14_lin_t0 t htK; have h3t := h3 t htK
      have := card_le_card hsub; omega)
  have h72 : (7 : ℕ).choose 2 = 21 := by decide
  rw [hV7_7, h72] at hpc
  have hTin_sp := card_filter_add_card_filter_not (s := T_in) (p := fun t => (t ∩ O2).Nonempty)
  change Tin_O2.card + Tin_V7.card = T_in.card at hTin_sp
  omega

/-- For any disjoint pair {t1, t2} ⊆ T_out when |T_in| ≥ 7, K12 = K14 \ {t1, t2} has no OneEleven. -/
private lemma no_one_eleven_of_Tout_pair {K14 T_out T_in : Space} {v9 a b : V} {t0 t1 t2 : Block}
    (hK14 : K14.card = 14) (h3 : ∀ t ∈ K14, t.card = 3) (hlin : Linear K14)
    (ht0_eq : t0 = {v9, a, b}) (hab : a ≠ b) (hav9 : a ≠ v9) (hbv9 : b ≠ v9)
    (hTout_def : T_out = K14.filter (Disjoint · t0))
    (hTin_def : T_in = K14 \ T_out) (hTin_ge7 : 7 ≤ T_in.card)
    (hK14_nv9 : ∀ t ∈ K14, v9 ∉ t) (hK14_lin_t0 : ∀ t ∈ K14, (t ∩ t0).card ≤ 1)
    (ht1 : t1 ∈ T_out) (ht2 : t2 ∈ T_out) :
    ¬ E19SixPalette.OneEleven ((K14.erase t1).erase t2) := by
  let K12 := (K14.erase t1).erase t2
  have hTout_sub : T_out ⊆ K14 := hTout_def ▸ filter_subset _ _
  have hTin_sub : T_in ⊆ K14 := hTin_def ▸ sdiff_subset
  have hTin_sub_K12 : T_in ⊆ K12 := fun u hu => by
    have hnot1 : u ≠ t1 := fun h => (mem_sdiff.mp (hTin_def ▸ hu)).2 (h ▸ ht1)
    have hnot2 : u ≠ t2 := fun h => (mem_sdiff.mp (hTin_def ▸ hu)).2 (h ▸ ht2)
    exact mem_erase.mpr ⟨hnot2, mem_erase.mpr ⟨hnot1, hTin_sub hu⟩⟩
  have hTin_cov : T_in ⊆ T_in.filter (a ∈ ·) ∪ T_in.filter (b ∈ ·) := fun t ht => by
    have htK := hTin_sub ht
    obtain ⟨w, hw⟩ := not_disjoint_iff_nonempty_inter.mp
      (fun hd => (mem_sdiff.mp (hTin_def ▸ ht)).2 (hTout_def ▸ mem_filter.mpr ⟨htK, hd⟩))
    have hwt := (mem_inter.mp hw).1; have hwt0 := (mem_inter.mp hw).2
    rw [ht0_eq] at hwt0; simp only [mem_insert, mem_singleton] at hwt0
    rcases hwt0 with rfl | rfl | rfl
    · exact (hK14_nv9 t htK hwt).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, hwt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, hwt⟩)
  -- Helper: for x ∈ {a, b} and any set S avoiding x, at most S.card triples of T_in.filter (x ∈ ·) meet S!
  have hhit_le (x : V) (S : Block) (hxS : x ∉ S) :
      ((T_in.filter (x ∈ ·)).filter fun u => (u ∩ S).Nonempty).card ≤ S.card := by
    let Q := (T_in.filter (x ∈ ·)).filter fun u => (u ∩ S).Nonempty
    let f : Block → V := fun u => if hu : u ∈ Q then (mem_filter.mp hu).2.choose else 0
    have himg : Q.image f ⊆ S := fun w hw => by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hw; simp only [f, dif_pos hu]
      exact (mem_inter.mp (mem_filter.mp hu).2.choose_spec).2
    have hinj : Set.InjOn f (Q : Set Block) := fun u1 h1 u2 h2 heq => by
      by_contra hne; dsimp only [f] at heq; rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at heq
      set w := (mem_filter.mp h1).2.choose
      have hw1 := (mem_filter.mp h1).2.choose_spec
      have hw2 : w ∈ u2 ∩ S := heq ▸ (mem_filter.mp h2).2.choose_spec
      have hwx : w ≠ x := fun h => hxS (h ▸ (mem_inter.mp hw1).2)
      have hs : ({x, w} : Block) ⊆ u1 ∩ u2 := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).2, (mem_filter.mp (mem_filter.mp h2).1).2⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩
      have hc := (card_le_card hs).trans (hlin u1 (hTin_sub (mem_filter.mp (mem_filter.mp h1).1).1)
        u2 (hTin_sub (mem_filter.mp (mem_filter.mp h2).1).1) hne)
      rw [card_pair hwx.symm] at hc; omega
    have := card_le_card himg; rwa [card_image_of_injOn hinj] at this
  rintro ⟨_, ts, hts_K12, hts_meet⟩
  have hts_K14 : ts ∈ K14 := (mem_erase.mp (mem_erase.mp hts_K12).2).2
  by_cases hts_out : ts ∈ T_out
  · -- ts ∈ T_out: a, b ∉ ts, every u ∈ T_in meets ts → |T_in| ≤ 3 + 3 = 6 < 7!
    have hts_dj : Disjoint ts t0 := by rw [hTout_def] at hts_out; exact (mem_filter.mp hts_out).2
    have ha_nts : a ∉ ts := fun h => disjoint_left.mp hts_dj h (by rw [ht0_eq]; simp)
    have hb_nts : b ∉ ts := fun h => disjoint_left.mp hts_dj h (by rw [ht0_eq]; simp)
    have hsub_a : T_in.filter (a ∈ ·) ⊆ (T_in.filter (a ∈ ·)).filter fun u => (u ∩ ts).Nonempty := fun u hu => by
      have hne : u ≠ ts := fun h => (mem_sdiff.mp (hTin_def ▸ (mem_filter.mp hu).1)).2 (h ▸ hts_out)
      have hm := hts_meet u (mem_erase.mpr ⟨hne, hTin_sub_K12 (mem_filter.mp hu).1⟩)
      rw [inter_comm] at hm; exact mem_filter.mpr ⟨hu, hm⟩
    have hsub_b : T_in.filter (b ∈ ·) ⊆ (T_in.filter (b ∈ ·)).filter fun u => (u ∩ ts).Nonempty := fun u hu => by
      have hne : u ≠ ts := fun h => (mem_sdiff.mp (hTin_def ▸ (mem_filter.mp hu).1)).2 (h ▸ hts_out)
      have hm := hts_meet u (mem_erase.mpr ⟨hne, hTin_sub_K12 (mem_filter.mp hu).1⟩)
      rw [inter_comm] at hm; exact mem_filter.mpr ⟨hu, hm⟩
    have ha3 : (T_in.filter (a ∈ ·)).card ≤ 3 := (card_le_card hsub_a).trans ((hhit_le a ts ha_nts).trans (le_of_eq (h3 ts hts_K14)))
    have hb3 : (T_in.filter (b ∈ ·)).card ≤ 3 := (card_le_card hsub_b).trans ((hhit_le b ts hb_nts).trans (le_of_eq (h3 ts hts_K14)))
    have hle6 : T_in.card ≤ 6 := (card_le_card hTin_cov).trans ((card_union_le _ _).trans (by omega))
    omega
  · -- ts ∈ T_in: WLOG x ∈ ts, y ∉ ts ({x, y} = {a, b}); |T_in(x)| ≤ 4 → |T_in(y)| ≥ 3,
    -- yet every u ∈ T_in(y) meets ts.erase x (size 2) → |T_in(y)| ≤ 2!
    have hts_in : ts ∈ T_in := hTin_def ▸ mem_sdiff.mpr ⟨hts_K14, hts_out⟩
    have hkill_xy (x y : V) (hxy : x ≠ y) (hxt0 : x ∈ t0) (hyt0 : y ∈ t0) (hxts : x ∈ ts)
        (hcov_xy : T_in ⊆ T_in.filter (x ∈ ·) ∪ T_in.filter (y ∈ ·)) : False := by
      have hy_nts : y ∉ ts := fun hyts => by
        have hs : ({x, y} : Block) ⊆ ts ∩ t0 := by
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl; exact mem_inter.mpr ⟨hxts, hxt0⟩; exact mem_inter.mpr ⟨hyts, hyt0⟩
        have hc := (card_le_card hs).trans (hK14_lin_t0 ts hts_K14)
        rw [card_pair hxy] at hc; omega
      have hTinx_le4 : (T_in.filter (x ∈ ·)).card ≤ 4 := by
        have hdisj : ((T_in.filter (x ∈ ·)) : Set Block).PairwiseDisjoint (·.erase x) := fun u1 h1 u2 h2 hne => by
          rw [Function.onFun, disjoint_left]; intro w hw1 hw2
          have hs : ({x, w} : Block) ⊆ u1 ∩ u2 := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
            · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
          have hc := (card_le_card hs).trans (hlin u1 (hTin_sub (mem_filter.mp h1).1) u2 (hTin_sub (mem_filter.mp h2).1) hne)
          rw [card_pair (mem_erase.mp hw1).1.symm] at hc; omega
        have hbi_sub : (T_in.filter (x ∈ ·)).biUnion (·.erase x) ⊆ (univ : Block) \ t0 := biUnion_subset.mpr fun u hu w hw => by
          refine mem_sdiff.mpr ⟨mem_univ _, fun hwt0 => ?_⟩
          have hs : ({x, w} : Block) ⊆ u ∩ t0 := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp hu).2, hxt0⟩
            · exact mem_inter.mpr ⟨(mem_erase.mp hw).2, hwt0⟩
          have hc := (card_le_card hs).trans (hK14_lin_t0 u (hTin_sub (mem_filter.mp hu).1))
          rw [card_pair (mem_erase.mp hw).1.symm] at hc; omega
        have hbi_c : ((T_in.filter (x ∈ ·)).biUnion (·.erase x)).card = 2 * (T_in.filter (x ∈ ·)).card := by
          rw [card_biUnion hdisj]
          calc _ = ∑ _u ∈ T_in.filter (x ∈ ·), 2 := sum_congr rfl fun u hu => by
                    rw [card_erase_of_mem (mem_filter.mp hu).2, h3 u (hTin_sub (mem_filter.mp hu).1)]
            _ = 2 * (T_in.filter (x ∈ ·)).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have ht0_3 : t0.card = 3 := by rw [ht0_eq, card_insert_of_notMem (by simp [hav9.symm, hbv9.symm]), card_pair hab]
        have hc := card_le_card hbi_sub
        rw [hbi_c, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ht0_3] at hc; omega
      have hTiny_ge3 : 3 ≤ (T_in.filter (y ∈ ·)).card := by
        have := (card_le_card hcov_xy).trans (card_union_le _ _); omega
      have hsub_y : T_in.filter (y ∈ ·) ⊆ (T_in.filter (y ∈ ·)).filter fun u => (u ∩ ts.erase x).Nonempty := fun u hu => by
        have huIn := (mem_filter.mp hu).1; have hyu := (mem_filter.mp hu).2
        have hne : u ≠ ts := fun h => hy_nts (h ▸ hyu)
        have hx_nu : x ∉ u := fun hxu => by
          have hs : ({x, y} : Block) ⊆ u ∩ t0 := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl; exact mem_inter.mpr ⟨hxu, hxt0⟩; exact mem_inter.mpr ⟨hyu, hyt0⟩
          have hc := (card_le_card hs).trans (hK14_lin_t0 u (hTin_sub huIn))
          rw [card_pair hxy] at hc; omega
        obtain ⟨w, hw⟩ := hts_meet u (mem_erase.mpr ⟨hne, hTin_sub_K12 huIn⟩)
        exact mem_filter.mpr ⟨hu, ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).2,
          mem_erase.mpr ⟨fun h => hx_nu (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩⟩⟩⟩
      have hle2 : (T_in.filter (y ∈ ·)).card ≤ 2 := by
        have h := (card_le_card hsub_y).trans (hhit_le y (ts.erase x) (fun h => hy_nts (mem_erase.mp h).2))
        rwa [card_erase_of_mem hxts, h3 ts hts_K14] at h
      omega
    rcases mem_union.mp (hTin_cov hts_in) with ha' | hb'
    · exact hkill_xy a b hab (by rw [ht0_eq]; simp) (by rw [ht0_eq]; simp) (mem_filter.mp ha').2 hTin_cov
    · exact hkill_xy b a hab.symm (by rw [ht0_eq]; simp) (by rw [ht0_eq]; simp) (mem_filter.mp hb').2
        (by rw [union_comm]; exact hTin_cov)

/-- Case 1 (8 ≤ T_out.card): Tutte perfect matching on disjGraph K14 + pigeonhole on 7 pairs vs |T_in| ≤ 6. -/

private def Good9 (K : Space) (V9 : Block) : Prop :=
  V9.card = 9 ∧ 10 ≤ (K.filter (· ⊆ V9)).card ∧
    ∀ v ∈ V9, 3 ≤ ((K.filter (· ⊆ V9)).filter (v ∈ ·)).card

set_option maxHeartbeats 1600000 in
/-- Case 2 (T_out.card ≤ 7): find a disjoint pair {t1, t2} ⊆ T_out destroying all Good9 sets of K14,
then apply paired_six_or_violator to K12 = K14 \ {t1, t2}. -/

private lemma v9_le11 {K14 : Space} {v9 : V}
    (hK14_14 : K14.card = 14) (hK14_3 : ∀ t ∈ K14, t.card = 3) (hK14_lin : Linear K14)
    (hK14_nv9 : ∀ t ∈ K14, v9 ∉ t)
    (V9 : Block) (hV9 : V9.card = 9) (hV9_sub : V9 ⊆ (univ : Block).erase v9) :
    (K14.filter (· ⊆ V9)).card ≤ 11 := by
  let H := K14.filter (· ⊆ V9)
  have hH_le12 : H.card ≤ 12 := by
    have hpc := pair_count_disjoint (Q1 := H) (Q2 := ∅) (U := V9) (disjoint_empty_right _)
      (by rw [union_empty]; exact fun x hx y hy => hK14_lin x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (fun t ht => ⟨hK14_3 t (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩) (by simp)
    have h92 : (9 : ℕ).choose 2 = 36 := by decide
    rw [card_empty, add_zero, hV9, h92] at hpc; omega
  by_contra! hgt11
  have hH12 : H.card = 12 := by change 11 < H.card at hgt11; omega
  have hcov : H.biUnion (·.powersetCard 2) = V9.powersetCard 2 := by
    have hdj : (H : Set Block).PairwiseDisjoint (·.powersetCard 2) := fun x hx y hy hne => by
      rw [Function.onFun, disjoint_left]; intro p hp1 hp2
      have hc := (card_le_card (subset_inter (mem_powersetCard.mp hp1).1 (mem_powersetCard.mp hp2).1)).trans
        (hK14_lin x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne)
      rw [(mem_powersetCard.mp hp1).2] at hc; omega
    refine eq_of_subset_of_card_le (biUnion_subset.mpr fun t ht p hp =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans (mem_filter.mp ht).2, (mem_powersetCard.mp hp).2⟩) ?_
    rw [card_biUnion hdj, card_powersetCard, hV9]
    refine le_of_eq <| calc Nat.choose 9 2 = 36 := by decide
      _ = 3 * H.card := by omega
      _ = ∑ _t ∈ H, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ t ∈ H, (t.powersetCard 2).card := sum_congr rfl fun t ht => by
            rw [card_powersetCard, hK14_3 t (mem_filter.mp ht).1]; decide
  let O2 := ((univ : Block).erase v9) \ V9
  have hO2_2 : O2.card = 2 := by
    dsimp [O2]; rw [card_sdiff_of_subset hV9_sub, card_erase_of_mem (mem_univ v9), card_univ, Fintype.card_fin, hV9]
  have hrest2 : (K14 \ H).card = 2 := by
    have := card_sdiff_add_card_eq_card (filter_subset (· ⊆ V9) K14); change (K14 \ H).card + H.card = K14.card at this; omega
  obtain ⟨r1, r2, hr12, hreq⟩ := card_eq_two.mp hrest2
  have hr_O2 (r : Block) (hr : r ∈ K14 \ H) : O2 ⊆ r := by
    have hrK := (mem_sdiff.mp hr).1; have hrnH := (mem_sdiff.mp hr).2
    have hle1 : (r ∩ V9).card ≤ 1 := by
      by_contra! hgt1
      obtain ⟨p, hp⟩ := exists_subset_card_eq hgt1
      obtain ⟨f, hf, hpf⟩ := mem_biUnion.mp (hcov.symm ▸ mem_powersetCard.mpr ⟨hp.1.trans inter_subset_right, hp.2⟩)
      have hc := (card_le_card (subset_inter (hp.1.trans inter_subset_left) (mem_powersetCard.mp hpf).1)).trans
        (hK14_lin r hrK f (mem_filter.mp hf).1 (fun h => hrnH (h ▸ hf)))
      rw [hp.2] at hc; omega
    have hsp := card_sdiff_add_card_inter r V9; rw [hK14_3 r hrK] at hsp
    have hsub : r \ V9 ⊆ O2 := fun w hw =>
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hK14_nv9 r hrK (h ▸ (mem_sdiff.mp hw).1), mem_univ _⟩, (mem_sdiff.mp hw).2⟩
    exact (eq_of_subset_of_card_le hsub (by omega)) ▸ sdiff_subset
  have hr1m : r1 ∈ K14 \ H := hreq.symm ▸ by simp
  have hr2m : r2 ∈ K14 \ H := hreq.symm ▸ by simp
  have hc := (card_le_card (subset_inter (hr_O2 r1 hr1m) (hr_O2 r2 hr2m))).trans
    (hK14_lin r1 (mem_sdiff.mp hr1m).1 r2 (mem_sdiff.mp hr2m).1 hr12)
  rw [hO2_2] at hc; omega
-- Helper: any two distinct Good9 sets V1, V2 ⊆ univ.erase v9 satisfy |V1 ∩ V2| = 8, |K14 ∩ V1| = |K14 ∩ V2| = 10,
-- |K14 ∩ (V1 ∩ V2)| = 8, and every v ∈ V1 ∩ V2 has deg_{K14 ∩ (V1 ∩ V2)}(v) = 3!

set_option maxHeartbeats 800000 in
private lemma two_good_nine {K14 : Space} {v9 : V}
    (hK14_14 : K14.card = 14) (hK14_3 : ∀ t ∈ K14, t.card = 3) (hK14_lin : Linear K14)
    (hno_fano : ¬ E19SixPalette.FanoIn K14)
    (V1 V2 : Block) (h12 : V1 ≠ V2)
    (hV1s : V1 ⊆ (univ : Block).erase v9) (hV2s : V2 ⊆ (univ : Block).erase v9)
    (hG1 : Good9 K14 V1) (hG2 : Good9 K14 V2) :
    (V1 ∩ V2).card = 8 ∧ (K14.filter (· ⊆ V1)).card = 10 ∧ (K14.filter (· ⊆ V2)).card = 10 ∧
    (K14.filter (· ⊆ V1 ∩ V2)).card = 8 ∧
    ∀ v ∈ V1 ∩ V2, ((K14.filter (· ⊆ V1 ∩ V2)).filter (v ∈ ·)).card = 3 := by
  let A := K14.filter (· ⊆ V1); let B := K14.filter (· ⊆ V2)
  have hAB_eq : A ∩ B = K14.filter (· ⊆ V1 ∩ V2) := by
    ext t; simp only [A, B, mem_inter, mem_filter, subset_inter_iff]; tauto
  have hAB_sub (t : Block) (ht : t ∈ A ∩ B) : t ⊆ V1 ∩ V2 :=
    subset_inter (mem_filter.mp (mem_inter.mp ht).1).2 (mem_filter.mp (mem_inter.mp ht).2).2
  have hAB_ge6 : 6 ≤ (A ∩ B).card := by
    have h := card_union_add_card_inter A B
    have hu : (A ∪ B).card ≤ 14 := (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (le_of_eq hK14_14)
    have h1g : 10 ≤ A.card := hG1.2.1; have h2g : 10 ≤ B.card := hG2.2.1; omega
  have hI_ge7 : 7 ≤ (V1 ∩ V2).card := by
    have h := card_union_add_card_inter V1 V2
    have hu : (V1 ∪ V2).card ≤ 11 := (card_le_card (union_subset hV1s hV2s)).trans
      (by rw [card_erase_of_mem (mem_univ v9), card_univ, Fintype.card_fin])
    have := hG1.1; have := hG2.1; omega
  have hI_le8 : (V1 ∩ V2).card ≤ 8 := by
    by_contra! hgt8
    have h1 : V1 ∩ V2 = V1 := eq_of_subset_of_card_le inter_subset_left (by have := hG1.1; omega)
    have h2 : V1 ∩ V2 = V2 := eq_of_subset_of_card_le inter_subset_right (by have := hG2.1; omega)
    exact h12 (h1.symm.trans h2)
  -- Eliminate |V1 ∩ V2| = 7!
  have hI8 : (V1 ∩ V2).card = 8 := by
    by_contra hne8
    have hI7 : (V1 ∩ V2).card = 7 := by omega
    -- |A ∩ B| ≤ 6 (cannot be 7: else FanoIn K14)!
    have hAB_le6 : (A ∩ B).card ≤ 6 := by
      have hle7 : (A ∩ B).card ≤ 7 := by
        have hpc := pair_count_disjoint (Q1 := A ∩ B) (Q2 := ∅) (U := V1 ∩ V2) (disjoint_empty_right _)
          (by rw [union_empty]; exact fun x hx y hy => hK14_lin x (mem_filter.mp (mem_inter.mp hx).1).1 y (mem_filter.mp (mem_inter.mp hy).1).1)
          (fun t ht => ⟨hK14_3 t (mem_filter.mp (mem_inter.mp ht).1).1, hAB_sub t ht⟩) (by simp)
        have h72 : (7 : ℕ).choose 2 = 21 := by decide
        rw [card_empty, add_zero, hI7, h72] at hpc; omega
      by_contra! hgt6
      have hAB7 : (A ∩ B).card = 7 := by omega
      -- Every v ∈ V1 ∩ V2 has deg_{A ∩ B}(v) = 3 → FanoIn K14!
      have hd3 (v : V) (hv : v ∈ V1 ∩ V2) : ((A ∩ B).filter (v ∈ ·)).card ≤ 3 := by
        have := deg_on_sub (H := A ∩ B) (fun t ht => hK14_3 t (mem_filter.mp (mem_inter.mp ht).1).1)
          (fun x hx y hy => hK14_lin x (mem_filter.mp (mem_inter.mp hx).1).1 y (mem_filter.mp (mem_inter.mp hy).1).1)
          (fun t ht => hAB_sub t ht) hv
        omega
      have hsum21 : ∑ v ∈ V1 ∩ V2, ((A ∩ B).filter (v ∈ ·)).card = 21 := by
        simp only [card_filter]; rw [Finset.sum_comm]
        calc _ = ∑ t ∈ A ∩ B, (t ∩ (V1 ∩ V2)).card := sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext v; simp [and_comm]
          _ = ∑ _t ∈ A ∩ B, 3 := sum_congr rfl fun t ht => by
                rw [inter_eq_left.mpr (hAB_sub t ht), hK14_3 t (mem_filter.mp (mem_inter.mp ht).1).1]
          _ = 21 := by rw [sum_const, smul_eq_mul, hAB7]
      have hdeq3 (v : V) (hv : v ∈ V1 ∩ V2) : ((A ∩ B).filter (v ∈ ·)).card = 3 := by
        by_contra hne
        have hle2 : ((A ∩ B).filter (v ∈ ·)).card ≤ 2 := by have := hd3 v hv; omega
        have hrest : ∑ w ∈ (V1 ∩ V2).erase v, ((A ∩ B).filter (w ∈ ·)).card ≤ 18 := by
          calc _ ≤ ∑ _w ∈ (V1 ∩ V2).erase v, 3 := sum_le_sum fun w hw => hd3 w (mem_erase.mp hw).2
            _ = 18 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hI7]
        rw [← add_sum_erase _ _ hv] at hsum21; omega
      have hbi : (A ∩ B).biUnion id = V1 ∩ V2 := Subset.antisymm
        (biUnion_subset.mpr fun t ht => hAB_sub t ht) fun v hv => by
          obtain ⟨t, ht⟩ := card_pos.mp (by rw [hdeq3 v hv]; decide : 0 < ((A ∩ B).filter (v ∈ ·)).card)
          exact mem_biUnion.mpr ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
      exact hno_fano ⟨A ∩ B, inter_subset_left.trans (filter_subset _ _), hAB7, by rw [hbi, hI7],
        fun v hv => hdeq3 v (hbi ▸ hv)⟩
    -- So |A ∩ B| = 6! Now (A \ B) (≥ 4) has at most 1 triple containing V1 \ V2 (size 2), so ≥ 3 with 2 verts in V1 ∩ V2;
    -- same for B \ A (≥ 3 more!) → 3 * 6 + 3 + 3 = 24 > 21!
    have hAB6 : (A ∩ B).card = 6 := by omega
    let Q1 := (A \ B).filter fun t => 2 ≤ (t ∩ (V1 ∩ V2)).card
    let Q2 := (B \ A).filter fun t => 2 ≤ (t ∩ (V1 ∩ V2)).card
    have hQ1_ge3 : 3 ≤ Q1.card := by
      have hcomp_le1 : ((A \ B).filter fun t => ¬ 2 ≤ (t ∩ (V1 ∩ V2)).card).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
        by_contra hne
        have hO1_2 : (V1 \ (V1 ∩ V2)).card = 2 := by
          rw [card_sdiff_of_subset inter_subset_left, hG1.1, hI7]
        have hsub_O1 (t : Block) (ht : t ∈ (A \ B).filter fun t => ¬ 2 ≤ (t ∩ (V1 ∩ V2)).card) : V1 \ (V1 ∩ V2) ⊆ t := by
          have htA := (mem_sdiff.mp (mem_filter.mp ht).1).1
          have hle1 : (t ∩ (V1 ∩ V2)).card ≤ 1 := by have := (mem_filter.mp ht).2; omega
          have hsp := card_sdiff_add_card_inter t (V1 ∩ V2); rw [hK14_3 t (mem_filter.mp htA).1] at hsp
          have hs : t \ (V1 ∩ V2) ⊆ V1 \ (V1 ∩ V2) := sdiff_subset_sdiff (mem_filter.mp htA).2 Subset.rfl
          exact (eq_of_subset_of_card_le hs (by omega)) ▸ sdiff_subset
        have hc := (card_le_card (subset_inter (hsub_O1 t1 h1) (hsub_O1 t2 h2))).trans
          (hK14_lin t1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1
            t2 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1 hne)
        rw [hO1_2] at hc; omega
      have hAB_sd : (A \ B).card ≥ 4 := by
        have := card_sdiff_add_card_inter A B; have h1g : 10 ≤ A.card := hG1.2.1; omega
      have hsp := card_filter_add_card_filter_not (s := A \ B) (p := fun t => 2 ≤ (t ∩ (V1 ∩ V2)).card)
      change Q1.card + _ = (A \ B).card at hsp; omega
    have hQ2_ge3 : 3 ≤ Q2.card := by
      have hcomp_le1 : ((B \ A).filter fun t => ¬ 2 ≤ (t ∩ (V1 ∩ V2)).card).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
        by_contra hne
        have hO2_2 : (V2 \ (V1 ∩ V2)).card = 2 := by
          rw [card_sdiff_of_subset inter_subset_right, hG2.1, hI7]
        have hsub_O2 (t : Block) (ht : t ∈ (B \ A).filter fun t => ¬ 2 ≤ (t ∩ (V1 ∩ V2)).card) : V2 \ (V1 ∩ V2) ⊆ t := by
          have htB := (mem_sdiff.mp (mem_filter.mp ht).1).1
          have hle1 : (t ∩ (V1 ∩ V2)).card ≤ 1 := by have := (mem_filter.mp ht).2; omega
          have hsp := card_sdiff_add_card_inter t (V1 ∩ V2); rw [hK14_3 t (mem_filter.mp htB).1] at hsp
          have hs : t \ (V1 ∩ V2) ⊆ V2 \ (V1 ∩ V2) := sdiff_subset_sdiff (mem_filter.mp htB).2 Subset.rfl
          exact (eq_of_subset_of_card_le hs (by omega)) ▸ sdiff_subset
        have hc := (card_le_card (subset_inter (hsub_O2 t1 h1) (hsub_O2 t2 h2))).trans
          (hK14_lin t1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1
            t2 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1 hne)
        rw [hO2_2] at hc; omega
      have hBA_sd : (B \ A).card ≥ 4 := by
        have := card_sdiff_add_card_inter B A; rw [inter_comm] at this; have h2g : 10 ≤ B.card := hG2.2.1; omega
      have hsp := card_filter_add_card_filter_not (s := B \ A) (p := fun t => 2 ≤ (t ∩ (V1 ∩ V2)).card)
      change Q2.card + _ = (B \ A).card at hsp; omega
    have hdj12 : Disjoint Q1 Q2 := disjoint_left.mpr fun t h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_sdiff.mp (mem_filter.mp h2).1).1
    have hdjAB : Disjoint (A ∩ B) (Q1 ∪ Q2) := disjoint_left.mpr fun t h1 h2 =>
      (mem_union.mp h2).elim (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp h1).2)
        (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp h1).1)
    have hpc := pair_count_disjoint (Q1 := A ∩ B) (Q2 := Q1 ∪ Q2) (U := V1 ∩ V2) hdjAB
      (fun x hx y hy => hK14_lin x ((mem_union.mp hx).elim (fun h => (mem_filter.mp (mem_inter.mp h).1).1)
          (fun h => (mem_union.mp h).elim (fun h' => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h').1).1).1)
            (fun h' => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h').1).1).1)))
        y ((mem_union.mp hy).elim (fun h => (mem_filter.mp (mem_inter.mp h).1).1)
          (fun h => (mem_union.mp h).elim (fun h' => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h').1).1).1)
            (fun h' => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h').1).1).1))))
      (fun t ht => ⟨hK14_3 t (mem_filter.mp (mem_inter.mp ht).1).1, hAB_sub t ht⟩)
      (fun t ht => (mem_union.mp ht).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2))
    have h72 : (7 : ℕ).choose 2 = 21 := by decide
    rw [card_union_of_disjoint hdj12, hAB6, hI7, h72] at hpc; omega
  -- Now |V1 ∩ V2| = 8! Let V8 := V1 ∩ V2, x1 ∈ V1 \ V8, x2 ∈ V2 \ V8!
  let V8 := V1 ∩ V2
  obtain ⟨x1, hx1_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset inter_subset_left, hG1.1, hI8] : (V1 \ V8).card = 1)
  obtain ⟨x2, hx2_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset inter_subset_right, hG2.1, hI8] : (V2 \ V8).card = 1)
  have hx1_V1 : x1 ∈ V1 := (mem_sdiff.mp (hx1_eq.symm ▸ mem_singleton_self x1)).1
  have hx1_nV8 : x1 ∉ V8 := (mem_sdiff.mp (hx1_eq.symm ▸ mem_singleton_self x1)).2
  have hx2_V2 : x2 ∈ V2 := (mem_sdiff.mp (hx2_eq.symm ▸ mem_singleton_self x2)).1
  have hx2_nV8 : x2 ∉ V8 := (mem_sdiff.mp (hx2_eq.symm ▸ mem_singleton_self x2)).2
  have hAB_1_x1 (t : Block) (ht : t ∈ A \ B) : x1 ∈ t ∧ t.erase x1 ⊆ V8 := by
    have htV1 := (mem_filter.mp (mem_sdiff.mp ht).1).2
    have hntV8 : ¬ t ⊆ V8 := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp ht).1).1, h.trans inter_subset_right⟩)
    obtain ⟨w, hwt, hwn8⟩ := not_subset.mp hntV8
    have hwx1 : w = x1 := mem_singleton.mp (hx1_eq ▸ mem_sdiff.mpr ⟨htV1 hwt, hwn8⟩)
    refine ⟨hwx1 ▸ hwt, fun u hu => ?_⟩
    by_contra hun8
    exact (mem_erase.mp hu).1 (mem_singleton.mp (hx1_eq ▸ mem_sdiff.mpr ⟨htV1 (mem_erase.mp hu).2, hun8⟩))
  have hBA_1_x2 (t : Block) (ht : t ∈ B \ A) : x2 ∈ t ∧ t.erase x2 ⊆ V8 := by
    have htV2 := (mem_filter.mp (mem_sdiff.mp ht).1).2
    have hntV8 : ¬ t ⊆ V8 := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp ht).1).1, h.trans inter_subset_left⟩)
    obtain ⟨w, hwt, hwn8⟩ := not_subset.mp hntV8
    have hwx2 : w = x2 := mem_singleton.mp (hx2_eq ▸ mem_sdiff.mpr ⟨htV2 hwt, hwn8⟩)
    refine ⟨hwx2 ▸ hwt, fun u hu => ?_⟩
    by_contra hun8
    exact (mem_erase.mp hu).1 (mem_singleton.mp (hx2_eq ▸ mem_sdiff.mpr ⟨htV2 (mem_erase.mp hu).2, hun8⟩))
  -- For every v ∈ V8: deg_{A ∩ B}(v) + d1(v) + d2(v) ≤ 4!
  have hpt4 (v : V) (hv : v ∈ V8) :
      ((A ∩ B).filter (v ∈ ·)).card + ((A \ B).filter (v ∈ ·)).card + ((B \ A).filter (v ∈ ·)).card ≤ 4 := by
    have hd1_le1 : ((A \ B).filter (v ∈ ·)).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
      by_contra hne
      have hvx1 : v ≠ x1 := fun h => hx1_nV8 (h ▸ hv)
      have hs : ({x1, v} : Block) ⊆ t1 ∩ t2 := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(hAB_1_x1 t1 (mem_filter.mp h1).1).1, (hAB_1_x1 t2 (mem_filter.mp h2).1).1⟩
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
      have hc := (card_le_card hs).trans (hK14_lin t1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1
        t2 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1 hne)
      rw [card_pair hvx1.symm] at hc; omega
    have hd2_le1 : ((B \ A).filter (v ∈ ·)).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
      by_contra hne
      have hvx2 : v ≠ x2 := fun h => hx2_nV8 (h ▸ hv)
      have hs : ({x2, v} : Block) ⊆ t1 ∩ t2 := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(hBA_1_x2 t1 (mem_filter.mp h1).1).1, (hBA_1_x2 t2 (mem_filter.mp h2).1).1⟩
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
      have hc := (card_le_card hs).trans (hK14_lin t1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1
        t2 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1 hne)
      rw [card_pair hvx2.symm] at hc; omega
    -- Neighbors of v inside V8 across A ∩ B (2 each), A \ B (1 each), B \ A (1 each) are pairwise disjoint subsets of V8.erase v (size 7)!
    let S_v := ((A ∩ B).filter (v ∈ ·)) ∪ ((A \ B).filter (v ∈ ·)) ∪ ((B \ A).filter (v ∈ ·))
    have hSv_sub : S_v ⊆ K14.filter (v ∈ ·) := fun t ht => by
      rcases mem_union.mp ht with h12' | h3'
      · rcases mem_union.mp h12' with h1' | h2'
        · exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp (mem_filter.mp h1').1).1).1, (mem_filter.mp h1').2⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2').1).1).1, (mem_filter.mp h2').2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp h3').1).1).1, (mem_filter.mp h3').2⟩
    have hSv_dj : (S_v : Set Block).PairwiseDisjoint (fun t => (t ∩ V8).erase v) := fun t1 h1 t2 h2 hne => by
      rw [Function.onFun, disjoint_left]; intro w hw1 hw2
      have hs : ({v, w} : Block) ⊆ t1 ∩ t2 := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp (hSv_sub h1)).2, (mem_filter.mp (hSv_sub h2)).2⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hw1).2).1, (mem_inter.mp (mem_erase.mp hw2).2).1⟩
      have hc := (card_le_card hs).trans (hK14_lin t1 (mem_filter.mp (hSv_sub h1)).1 t2 (mem_filter.mp (hSv_sub h2)).1 hne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hc; omega
    have hbi_le7 : (S_v.biUnion fun t => (t ∩ V8).erase v).card ≤ 7 := by
      have h : (S_v.biUnion fun t => (t ∩ V8).erase v).card ≤ (V8.erase v).card :=
        card_le_card (biUnion_subset.mpr fun t _ => erase_subset_erase v inter_subset_right)
      rwa [card_erase_of_mem hv, hI8] at h
    rw [card_biUnion hSv_dj] at hbi_le7
    have hdj1 : Disjoint ((A ∩ B).filter (v ∈ ·)) ((A \ B).filter (v ∈ ·)) :=
      disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp (mem_filter.mp h1).1).2
    have hdj2 : Disjoint (((A ∩ B).filter (v ∈ ·)) ∪ ((A \ B).filter (v ∈ ·))) ((B \ A).filter (v ∈ ·)) :=
      disjoint_left.mpr fun t h1 h2 => (mem_union.mp h1).elim
        (fun h => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp (mem_filter.mp h).1).1)
        (fun h => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_sdiff.mp (mem_filter.mp h).1).1)
    rw [sum_union hdj2, sum_union hdj1] at hbi_le7
    have s0 : 2 * ((A ∩ B).filter (v ∈ ·)).card = ∑ t ∈ (A ∩ B).filter (v ∈ ·), ((t ∩ V8).erase v).card := by
      calc _ = ∑ _t ∈ (A ∩ B).filter (v ∈ ·), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = _ := sum_congr rfl fun t ht => by
              symm; rw [inter_eq_left.mpr (hAB_sub t (mem_filter.mp ht).1),
                  card_erase_of_mem (mem_filter.mp ht).2, hK14_3 t (mem_filter.mp (mem_inter.mp (mem_filter.mp ht).1).1).1]
    have s1 : ((A \ B).filter (v ∈ ·)).card = ∑ t ∈ (A \ B).filter (v ∈ ·), ((t ∩ V8).erase v).card := by
      calc _ = ∑ _t ∈ (A \ B).filter (v ∈ ·), 1 := by simp
        _ = _ := sum_congr rfl fun t ht => by
              have htv := hAB_1_x1 t (mem_filter.mp ht).1
              have heq : t ∩ V8 = t.erase x1 := eq_of_subset_of_card_le
                (fun w hw => mem_erase.mpr ⟨fun h => hx1_nV8 (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩)
                (by have := card_le_card (subset_inter (erase_subset x1 t) htv.2); exact this)
              symm; rw [heq, card_erase_of_mem (mem_erase.mpr ⟨fun (h : v = x1) => hx1_nV8 (h ▸ hv), (mem_filter.mp ht).2⟩),
                  card_erase_of_mem htv.1, hK14_3 t (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ht).1).1).1]
    have s2 : ((B \ A).filter (v ∈ ·)).card = ∑ t ∈ (B \ A).filter (v ∈ ·), ((t ∩ V8).erase v).card := by
      calc _ = ∑ _t ∈ (B \ A).filter (v ∈ ·), 1 := by simp
        _ = _ := sum_congr rfl fun t ht => by
              have htv := hBA_1_x2 t (mem_filter.mp ht).1
              have heq : t ∩ V8 = t.erase x2 := eq_of_subset_of_card_le
                (fun w hw => mem_erase.mpr ⟨fun h => hx2_nV8 (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩)
                (by have := card_le_card (subset_inter (erase_subset x2 t) htv.2); exact this)
              symm; rw [heq, card_erase_of_mem (mem_erase.mpr ⟨fun (h : v = x2) => hx2_nV8 (h ▸ hv), (mem_filter.mp ht).2⟩),
                  card_erase_of_mem htv.1, hK14_3 t (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ht).1).1).1]
    omega
  -- Sum hpt4 over V8 (size 8): 3 * |A ∩ B| + 2 * |A \ B| + 2 * |B \ A| ≤ 32!
  have hsum32 : 3 * (A ∩ B).card + 2 * (A \ B).card + 2 * (B \ A).card ≤ 32 := by
    have h := sum_le_sum hpt4
    rw [sum_const, smul_eq_mul, hI8, sum_add_distrib, sum_add_distrib] at h
    have s0 : ∑ v ∈ V8, ((A ∩ B).filter (v ∈ ·)).card = 3 * (A ∩ B).card := by
      simp only [card_filter]; rw [Finset.sum_comm]
      calc _ = ∑ t ∈ A ∩ B, (t ∩ V8).card := sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext v; simp [and_comm]
        _ = ∑ _t ∈ A ∩ B, 3 := sum_congr rfl fun t ht => by
              rw [inter_eq_left.mpr (hAB_sub t ht), hK14_3 t (mem_filter.mp (mem_inter.mp ht).1).1]
        _ = 3 * (A ∩ B).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have s1 : ∑ v ∈ V8, ((A \ B).filter (v ∈ ·)).card = 2 * (A \ B).card := by
      simp only [card_filter]; rw [Finset.sum_comm]
      calc _ = ∑ t ∈ A \ B, (t ∩ V8).card := sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext v; simp [and_comm]
        _ = ∑ _t ∈ A \ B, 2 := sum_congr rfl fun t ht => by
              have htv := hAB_1_x1 t ht
              have heq : t ∩ V8 = t.erase x1 := eq_of_subset_of_card_le
                (fun w hw => mem_erase.mpr ⟨fun h => hx1_nV8 (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩)
                (by have := card_le_card (subset_inter (erase_subset x1 t) htv.2); exact this)
              rw [heq, card_erase_of_mem htv.1, hK14_3 t (mem_filter.mp (mem_sdiff.mp ht).1).1]
        _ = 2 * (A \ B).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have s2 : ∑ v ∈ V8, ((B \ A).filter (v ∈ ·)).card = 2 * (B \ A).card := by
      simp only [card_filter]; rw [Finset.sum_comm]
      calc _ = ∑ t ∈ B \ A, (t ∩ V8).card := sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext v; simp [and_comm]
        _ = ∑ _t ∈ B \ A, 2 := sum_congr rfl fun t ht => by
              have htv := hBA_1_x2 t ht
              have heq : t ∩ V8 = t.erase x2 := eq_of_subset_of_card_le
                (fun w hw => mem_erase.mpr ⟨fun h => hx2_nV8 (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩)
                (by have := card_le_card (subset_inter (erase_subset x2 t) htv.2); exact this)
              rw [heq, card_erase_of_mem htv.1, hK14_3 t (mem_filter.mp (mem_sdiff.mp ht).1).1]
        _ = 2 * (B \ A).card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hAB_le8 : (A ∩ B).card ≤ 8 := by
    have h3le : 3 * (A ∩ B).card ≤ 24 := by
      have s0 : ∑ v ∈ V8, ((A ∩ B).filter (v ∈ ·)).card = 3 * (A ∩ B).card := by
        simp only [card_filter]; rw [Finset.sum_comm]
        calc _ = ∑ t ∈ A ∩ B, (t ∩ V8).card := sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext v; simp [and_comm]
          _ = ∑ _t ∈ A ∩ B, 3 := sum_congr rfl fun t ht => by
                rw [inter_eq_left.mpr (hAB_sub t ht), hK14_3 t (mem_filter.mp (mem_inter.mp ht).1).1]
          _ = 3 * (A ∩ B).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hle : ∑ v ∈ V8, ((A ∩ B).filter (v ∈ ·)).card ≤ 24 := by
        calc _ ≤ ∑ _v ∈ V8, 3 := sum_le_sum fun v hv => by
                  have := deg_on_sub (H := A ∩ B) (U := V8) (fun t ht => hK14_3 t (mem_filter.mp (mem_inter.mp ht).1).1)
                    (fun x hx y hy => hK14_lin x (mem_filter.mp (mem_inter.mp hx).1).1 y (mem_filter.mp (mem_inter.mp hy).1).1)
                    (fun t ht => hAB_sub t ht) hv
                  change 2 * ((A ∩ B).filter (v ∈ ·)).card + 1 ≤ (V1 ∩ V2).card at this; omega
          _ = 24 := by rw [sum_const, smul_eq_mul, hI8]
      omega
    omega
  have hspA := card_sdiff_add_card_inter A B
  have hspB := card_sdiff_add_card_inter B A; rw [inter_comm] at hspB
  have hA10 : A.card = 10 := by have h1g : 10 ≤ A.card := hG1.2.1; have h2g : 10 ≤ B.card := hG2.2.1; omega
  have hB10 : B.card = 10 := by have h1g : 10 ≤ A.card := hG1.2.1; have h2g : 10 ≤ B.card := hG2.2.1; omega
  have hAB8 : (A ∩ B).card = 8 := by omega
  have hd_eq3 (v : V) (hv : v ∈ V8) : ((A ∩ B).filter (v ∈ ·)).card = 3 := by
    have hd_le3 (w : V) (hw : w ∈ V8) : ((A ∩ B).filter (w ∈ ·)).card ≤ 3 := by
      have := deg_on_sub (H := A ∩ B) (U := V8) (fun t ht => hK14_3 t (mem_filter.mp (mem_inter.mp ht).1).1)
        (fun x hx y hy => hK14_lin x (mem_filter.mp (mem_inter.mp hx).1).1 y (mem_filter.mp (mem_inter.mp hy).1).1)
        (fun t ht => hAB_sub t ht) hw
      change 2 * ((A ∩ B).filter (w ∈ ·)).card + 1 ≤ (V1 ∩ V2).card at this; omega
    have s0 : ∑ w ∈ V8, ((A ∩ B).filter (w ∈ ·)).card = 24 := by
      simp only [card_filter]; rw [Finset.sum_comm]
      calc _ = ∑ t ∈ A ∩ B, (t ∩ V8).card := sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext w; simp [and_comm]
        _ = ∑ _t ∈ A ∩ B, 3 := sum_congr rfl fun t ht => by
              rw [inter_eq_left.mpr (hAB_sub t ht), hK14_3 t (mem_filter.mp (mem_inter.mp ht).1).1]
        _ = 24 := by rw [sum_const, smul_eq_mul, hAB8]
    by_contra hne
    have hle2 : ((A ∩ B).filter (v ∈ ·)).card ≤ 2 := by have := hd_le3 v hv; omega
    have hrest : ∑ w ∈ V8.erase v, ((A ∩ B).filter (w ∈ ·)).card ≤ 21 := by
      calc _ ≤ ∑ _w ∈ V8.erase v, 3 := sum_le_sum fun w hw => hd_le3 w (mem_erase.mp hw).2
        _ = 21 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hI8]
    rw [← add_sum_erase _ _ hv] at s0; omega
  exact ⟨hI8, hA10, hB10, hAB_eq ▸ hAB8, fun v hv => hAB_eq ▸ hd_eq3 v hv⟩
  -- Find a disjoint pair {t1, t2} ⊆ T_out such that K12 := (K14.erase t1).erase t2 has NO Good9 V9 ⊆ univ.erase v9!
set_option maxHeartbeats 800000 in
private lemma kill_one_good_ab_in {K14 T_out T_in : Space} {v9 a b : V} {t0 V9 : Block}
    (hK14_3 : ∀ t ∈ K14, t.card = 3) (hK14_lin : Linear K14)
    (ht0_eq : t0 = {v9, a, b}) (hab : a ≠ b) (hav9 : a ≠ v9) (hbv9 : b ≠ v9)
    (hTout_def : T_out = K14.filter (Disjoint · t0)) (hTin_def : T_in = K14 \ T_out)
    (hTout_sub : T_out ⊆ K14) (hTin_sub : T_in ⊆ K14)
    (hTout_dj : ∀ t ∈ T_out, Disjoint t t0)
    (hTin_cov : T_in ⊆ T_in.filter (a ∈ ·) ∪ T_in.filter (b ∈ ·))
    (hK14_nv9 : ∀ t ∈ K14, v9 ∉ t) (hK14_lin_t0 : ∀ t ∈ K14, (t ∩ t0).card ≤ 1)
    (hTout_pair_ex : ∃ t1 ∈ T_out, ∃ t2 ∈ T_out, Disjoint t1 t2)
    (hV9_sub : V9 ⊆ (univ : Block).erase v9) (hG9 : Good9 K14 V9)
    (hKV9_le11 : (K14.filter (· ⊆ V9)).card ≤ 11)
    (haV : a ∈ V9) (hbV : b ∈ V9) :
    ∃ t1 ∈ T_out, ∃ t2 ∈ T_out, Disjoint t1 t2 ∧ (((K14.erase t1).erase t2).filter (· ⊆ V9)).card ≤ 9 := by
  let K_V9 := K14.filter (· ⊆ V9)
  let V7 := (V9.erase a).erase b
  have hV7_7 : V7.card = 7 := by
    dsimp [V7]; rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbV⟩), card_erase_of_mem haV, hG9.1]
  let F := T_out.filter (· ⊆ V9)
  let IV := T_in.filter (· ⊆ V9)
  have hF_sub_V7 (t : Block) (ht : t ∈ F) : t ⊆ V7 := fun w hw => by
    have hdj := hTout_dj t (mem_filter.mp ht).1
    have hwa : w ≠ a := fun h => disjoint_left.mp hdj hw (by rw [ht0_eq, h]; simp)
    have hwb : w ≠ b := fun h => disjoint_left.mp hdj hw (by rw [ht0_eq, h]; simp)
    exact mem_erase.mpr ⟨hwb, mem_erase.mpr ⟨hwa, (mem_filter.mp ht).2 hw⟩⟩
  have hIV_le6 : IV.card ≤ 6 := by
    have hIV_x_le3 (x : V) (hxV : x ∈ V9) (hxt0 : x ∈ t0) : (IV.filter (x ∈ ·)).card ≤ 3 := by
      have hdisj : ((IV.filter (x ∈ ·)) : Set Block).PairwiseDisjoint (·.erase x) := fun t1 h1 t2 h2 hne => by
        rw [Function.onFun, disjoint_left]; intro w hw1 hw2
        have hs : ({x, w} : Block) ⊆ t1 ∩ t2 := by
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
          · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
        have hc := (card_le_card hs).trans (hK14_lin t1 (hTin_sub (mem_filter.mp (mem_filter.mp h1).1).1)
          t2 (hTin_sub (mem_filter.mp (mem_filter.mp h2).1).1) hne)
        rw [card_pair (mem_erase.mp hw1).1.symm] at hc; omega
      have hbi_sub : (IV.filter (x ∈ ·)).biUnion (·.erase x) ⊆ V7 := biUnion_subset.mpr fun t ht w hw => by
        have htK := hTin_sub (mem_filter.mp (mem_filter.mp ht).1).1
        have htV9 := (mem_filter.mp (mem_filter.mp ht).1).2
        have hwt := (mem_erase.mp hw).2
        have hwn_t0 : w ∉ t0 := fun hwt0 => by
          have hs : ({x, w} : Block) ⊆ t ∩ t0 := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl; exact mem_inter.mpr ⟨(mem_filter.mp ht).2, hxt0⟩; exact mem_inter.mpr ⟨hwt, hwt0⟩
          have hc := (card_le_card hs).trans (hK14_lin_t0 t htK)
          rw [card_pair (mem_erase.mp hw).1.symm] at hc; omega
        dsimp only [V7]
        exact mem_erase.mpr ⟨fun (h : w = b) => by apply hwn_t0; rw [ht0_eq, h]; simp,
          mem_erase.mpr ⟨fun (h : w = a) => by apply hwn_t0; rw [ht0_eq, h]; simp, htV9 hwt⟩⟩
      have hbi_c : ((IV.filter (x ∈ ·)).biUnion (·.erase x)).card = 2 * (IV.filter (x ∈ ·)).card := by
        rw [card_biUnion hdisj]
        calc _ = ∑ _t ∈ IV.filter (x ∈ ·), 2 := sum_congr rfl fun t ht => by
                  rw [card_erase_of_mem (mem_filter.mp ht).2, hK14_3 t (hTin_sub (mem_filter.mp (mem_filter.mp ht).1).1)]
          _ = 2 * (IV.filter (x ∈ ·)).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hc := card_le_card hbi_sub; rw [hbi_c, hV7_7] at hc; omega
    have hsub : IV ⊆ IV.filter (a ∈ ·) ∪ IV.filter (b ∈ ·) := fun t ht => by
      rcases mem_union.mp (hTin_cov (mem_filter.mp ht).1) with ha' | hb'
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, (mem_filter.mp ha').2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, (mem_filter.mp hb').2⟩)
    have ha3 := hIV_x_le3 a haV (by rw [ht0_eq]; simp)
    have hb3 := hIV_x_le3 b hbV (by rw [ht0_eq]; simp)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hKV9_split : F.card + IV.card = K_V9.card := by
    have hu : F ∪ IV = K_V9 := by
      ext t; simp only [F, IV, K_V9, mem_union, mem_filter]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨hTout_sub h1, h2⟩; exact ⟨hTin_sub h1, h2⟩
      · rintro ⟨htK, htV⟩
        by_cases ho : t ∈ T_out
        · exact Or.inl ⟨ho, htV⟩
        · exact Or.inr ⟨hTin_def ▸ mem_sdiff.mpr ⟨htK, ho⟩, htV⟩
    have hd : Disjoint F IV := disjoint_left.mpr fun t h1 h2 =>
      (mem_sdiff.mp (hTin_def ▸ (mem_filter.mp h2).1)).2 (mem_filter.mp h1).1
    rw [← card_union_of_disjoint hd, hu]
  have hIV_v7_2 (t : Block) (ht : t ∈ IV) : (t ∩ V7).card = 2 := by
    have htK := hTin_sub (mem_filter.mp ht).1
    have htV9 := (mem_filter.mp ht).2
    have hsub : t \ t0 ⊆ t ∩ V7 := fun w hw => by
      have hwt := (mem_sdiff.mp hw).1; have hwn := (mem_sdiff.mp hw).2
      exact mem_inter.mpr ⟨hwt, mem_erase.mpr ⟨fun (h : w = b) => by apply hwn; rw [ht0_eq, h]; simp,
        mem_erase.mpr ⟨fun (h : w = a) => by apply hwn; rw [ht0_eq, h]; simp, htV9 hwt⟩⟩⟩
    have hrev : t ∩ V7 ⊆ t \ t0 := fun w hw => by
      have hwt := (mem_inter.mp hw).1; have hw7 := (mem_inter.mp hw).2
      have hwnb := (mem_erase.mp hw7).1; have hwna := (mem_erase.mp (mem_erase.mp hw7).2).1
      refine mem_sdiff.mpr ⟨hwt, fun hwt0 => ?_⟩
      rw [ht0_eq] at hwt0; simp only [mem_insert, mem_singleton] at hwt0
      rcases hwt0 with rfl | rfl | rfl
      · exact hK14_nv9 t htK hwt
      · exact hwna rfl
      · exact hwnb rfl
    have hsp := card_sdiff_add_card_inter t t0
    have hpos : 1 ≤ (t ∩ t0).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp
      (fun hd => (mem_sdiff.mp (hTin_def ▸ (mem_filter.mp ht).1)).2 (hTout_def ▸ mem_filter.mpr ⟨htK, hd⟩)))
    have hle1 := hK14_lin_t0 t htK; have h3t := hK14_3 t htK
    rw [Subset.antisymm hrev hsub]; omega
  have hpc := pair_count_disjoint (Q1 := F) (Q2 := IV) (U := V7)
    (disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (hTin_def ▸ (mem_filter.mp h2).1)).2 (mem_filter.mp h1).1)
    (fun x hx y hy => hK14_lin x ((mem_union.mp hx).elim (fun h => hTout_sub (mem_filter.mp h).1) (fun h => hTin_sub (mem_filter.mp h).1))
      y ((mem_union.mp hy).elim (fun h => hTout_sub (mem_filter.mp h).1) (fun h => hTin_sub (mem_filter.mp h).1)))
    (fun t ht => ⟨hK14_3 t (hTout_sub (mem_filter.mp ht).1), hF_sub_V7 t ht⟩)
    (fun t ht => le_of_eq (hIV_v7_2 t ht).symm)
  have h72 : (7 : ℕ).choose 2 = 21 := by decide
  rw [hV7_7, h72] at hpc
  by_cases h11 : K_V9.card = 11
  · -- F.card = 5, IV.card = 6, EVERY pair of V7 covered → deg_F(v) ≥ 2 for all v ∈ V7!
    have hF5 : F.card = 5 := by omega
    have hIV6 : IV.card = 6 := by omega
    have hF_ge2 (v : V) (hv : v ∈ V7) : 2 ≤ (F.filter (v ∈ ·)).card := by
      -- 2 * deg_F(v) + deg_IV(v) = 6? Even simpler: sum over V7 is 42 = 7 * 6, and each ≤ 6, with deg_IV(v) ≤ 2!
      have hIV_v_le2 (w : V) (hw : w ∈ V7) : (IV.filter (w ∈ ·)).card ≤ 2 := by
        have hsub : IV.filter (w ∈ ·) ⊆ (IV.filter fun t => a ∈ t ∧ w ∈ t) ∪ (IV.filter fun t => b ∈ t ∧ w ∈ t) := fun t ht => by
          rcases mem_union.mp (hTin_cov (mem_filter.mp (mem_filter.mp ht).1).1) with ha' | hb'
          · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ha').2, (mem_filter.mp ht).2⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp hb').2, (mem_filter.mp ht).2⟩)
        have hwb := (mem_erase.mp hw).1; have hwa := (mem_erase.mp (mem_erase.mp hw).2).1
        have h1_x (x : V) (hNE : w ≠ x) : (IV.filter fun t => x ∈ t ∧ w ∈ t).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
          by_contra hne
          have hs : ({x, w} : Block) ⊆ t1 ∩ t2 := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
            · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
          have hc := (card_le_card hs).trans (hK14_lin t1 (hTin_sub (mem_filter.mp (mem_filter.mp h1).1).1)
            t2 (hTin_sub (mem_filter.mp (mem_filter.mp h2).1).1) hne)
          rw [card_pair hNE.symm] at hc; omega
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (h1_x a hwa) (h1_x b hwb)))
      have hpt6 (w : V) (hw : w ∈ V7) : 2 * (F.filter (w ∈ ·)).card + (IV.filter (w ∈ ·)).card ≤ 6 := by
        let Sw := F.filter (w ∈ ·) ∪ IV.filter (w ∈ ·)
        have hSw_dj : (Sw : Set Block).PairwiseDisjoint (fun t => (t ∩ V7).erase w) := fun t1 h1 t2 h2 hne => by
          rw [Function.onFun, disjoint_left]; intro z hz1 hz2
          have h1K : t1 ∈ K14 := (mem_union.mp h1).elim (fun h => hTout_sub (mem_filter.mp (mem_filter.mp h).1).1)
            (fun h => hTin_sub (mem_filter.mp (mem_filter.mp h).1).1)
          have h2K : t2 ∈ K14 := (mem_union.mp h2).elim (fun h => hTout_sub (mem_filter.mp (mem_filter.mp h).1).1)
            (fun h => hTin_sub (mem_filter.mp (mem_filter.mp h).1).1)
          have hw1 : w ∈ t1 := (mem_union.mp h1).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
          have hw2 : w ∈ t2 := (mem_union.mp h2).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
          have hs : ({w, z} : Block) ⊆ t1 ∩ t2 := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl; exact mem_inter.mpr ⟨hw1, hw2⟩
            exact mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hz1).2).1, (mem_inter.mp (mem_erase.mp hz2).2).1⟩
          have hc := (card_le_card hs).trans (hK14_lin t1 h1K t2 h2K hne)
          rw [card_pair (mem_erase.mp hz1).1.symm] at hc; omega
        have hbi : (Sw.biUnion fun t => (t ∩ V7).erase w).card ≤ 6 := by
          have h : (Sw.biUnion fun t => (t ∩ V7).erase w).card ≤ (V7.erase w).card :=
            card_le_card (biUnion_subset.mpr fun t _ => erase_subset_erase w inter_subset_right)
          rwa [card_erase_of_mem hw, hV7_7] at h
        have hdFI : Disjoint (F.filter (w ∈ ·)) (IV.filter (w ∈ ·)) := disjoint_left.mpr fun t h1 h2 =>
          (mem_sdiff.mp (hTin_def ▸ (mem_filter.mp (mem_filter.mp h2).1).1)).2 (mem_filter.mp (mem_filter.mp h1).1).1
        rw [card_biUnion hSw_dj, sum_union hdFI] at hbi
        have sF : 2 * (F.filter (w ∈ ·)).card = ∑ t ∈ F.filter (w ∈ ·), ((t ∩ V7).erase w).card := by
          calc _ = ∑ _t ∈ F.filter (w ∈ ·), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = _ := sum_congr rfl fun t ht => by
                  rw [inter_eq_left.mpr (hF_sub_V7 t (mem_filter.mp ht).1),
                      card_erase_of_mem (mem_filter.mp ht).2, hK14_3 t (hTout_sub (mem_filter.mp (mem_filter.mp ht).1).1)]
        have sI : (IV.filter (w ∈ ·)).card = ∑ t ∈ IV.filter (w ∈ ·), ((t ∩ V7).erase w).card := by
          calc _ = ∑ _t ∈ IV.filter (w ∈ ·), 1 := by simp
            _ = _ := sum_congr rfl fun t ht => by
                  rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp ht).2, hw⟩), hIV_v7_2 t (mem_filter.mp ht).1]
        omega
      have hsum42 : ∑ w ∈ V7, (2 * (F.filter (w ∈ ·)).card + (IV.filter (w ∈ ·)).card) = 42 := by
        rw [sum_add_distrib, ← mul_sum]
        have s1 : ∑ w ∈ V7, (F.filter (w ∈ ·)).card = 15 := by
          simp only [card_filter]; rw [Finset.sum_comm]
          calc _ = ∑ t ∈ F, (t ∩ V7).card := sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext w; simp [and_comm]
            _ = ∑ _t ∈ F, 3 := sum_congr rfl fun t ht => by rw [inter_eq_left.mpr (hF_sub_V7 t ht), hK14_3 t (hTout_sub (mem_filter.mp ht).1)]
            _ = 15 := by rw [sum_const, smul_eq_mul, hF5]
        have s2 : ∑ w ∈ V7, (IV.filter (w ∈ ·)).card = 12 := by
          simp only [card_filter]; rw [Finset.sum_comm]
          calc _ = ∑ t ∈ IV, (t ∩ V7).card := sum_congr rfl fun t _ => by rw [← card_filter]; congr 1; ext w; simp [and_comm]
            _ = ∑ _t ∈ IV, 2 := sum_congr rfl fun t ht => hIV_v7_2 t ht
            _ = 12 := by rw [sum_const, smul_eq_mul, hIV6]
        omega
      have hrest : ∑ w ∈ V7.erase v, (2 * (F.filter (w ∈ ·)).card + (IV.filter (w ∈ ·)).card) ≤ 36 := by
        calc _ ≤ ∑ _w ∈ V7.erase v, 6 := sum_le_sum fun w hw => hpt6 w (mem_erase.mp hw).2
          _ = 36 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hV7_7]
      rw [← add_sum_erase _ _ hv] at hsum42
      have := hIV_v_le2 v hv; omega
    obtain ⟨f1, hf1, f2, hf2, hdj⟩ := exists_disjoint_pair_of_deg3222222 hF5 hV7_7
      (fun t ht => hK14_3 t (hTout_sub (mem_filter.mp ht).1))
      (fun x hx y hy => hK14_lin x (hTout_sub (mem_filter.mp hx).1) y (hTout_sub (mem_filter.mp hy).1))
      hF_sub_V7 hF_ge2
    have hf12 : f1 ≠ f2 := fun h => by
      obtain ⟨w, hw⟩ := card_pos.mp (by rw [hK14_3 f1 (hTout_sub (mem_filter.mp hf1).1)]; decide : 0 < f1.card)
      exact disjoint_left.mp hdj hw (h ▸ hw)
    refine ⟨f1, (mem_filter.mp hf1).1, f2, (mem_filter.mp hf2).1, hdj, ?_⟩
    have heq : ((K14.erase f1).erase f2).filter (· ⊆ V9) = (K_V9.erase f1).erase f2 := by
      ext t; simp [K_V9, and_assoc, and_left_comm]
    rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hf12.symm, mem_filter.mpr ⟨hTout_sub (mem_filter.mp hf2).1, (mem_filter.mp hf2).2⟩⟩),
        card_erase_of_mem (mem_filter.mpr ⟨hTout_sub (mem_filter.mp hf1).1, (mem_filter.mp hf1).2⟩), h11]
  · -- K_V9.card = 10: need ∃ t1 ∈ F, ∃ t2 ∈ T_out, Disjoint t1 t2!
    have h10 : K_V9.card = 10 := by have hge : 10 ≤ K_V9.card := hG9.2.1; omega
    have hF_ge4 : 4 ≤ F.card := by omega
    obtain ⟨t1, ht1F, t2, ht2_out, hdj⟩ : ∃ t1 ∈ F, ∃ t2 ∈ T_out, Disjoint t1 t2 := by
      by_contra! hno
      by_cases hFeq : F = T_out
      · obtain ⟨x1, hx1, x2, hx2, hd⟩ := hTout_pair_ex
        exact hno x1 (hFeq.symm ▸ hx1) x2 hx2 hd
      · have hsd_ne : (T_out \ F).Nonempty := sdiff_nonempty.mpr fun h => hFeq (Subset.antisymm (filter_subset _ _) h)
        obtain ⟨s, hs⟩ := hsd_ne
        have hs_out := (mem_sdiff.mp hs).1; have hs_nF := (mem_sdiff.mp hs).2
        have hsK := hTout_sub hs_out
        -- s ⊆ W9 = V7 ∪ O2 (|O2| = 2) and ¬ s ⊆ V7 → (s ∩ V7).card ∈ {1, 2}!
        let O2 := ((univ : Block) \ t0) \ V7
        have ht0_3 : t0.card = 3 := by rw [ht0_eq, card_insert_of_notMem (by simp [hav9.symm, hbv9.symm]), card_pair hab]
        have hV7_sub_W9 : V7 ⊆ (univ : Block) \ t0 := fun w hw => by
          have hwb := (mem_erase.mp hw).1; have hwa := (mem_erase.mp (mem_erase.mp hw).2).1
          have hwV9 := (mem_erase.mp (mem_erase.mp hw).2).2
          refine mem_sdiff.mpr ⟨mem_univ _, fun hwt0 => ?_⟩
          rw [ht0_eq] at hwt0; simp only [mem_insert, mem_singleton] at hwt0
          rcases hwt0 with rfl | rfl | rfl
          · exact (mem_erase.mp (hV9_sub hwV9)).1 rfl
          · exact hwa rfl
          · exact hwb rfl
        have hO2_2 : O2.card = 2 := by
          dsimp [O2]; rw [card_sdiff_of_subset hV7_sub_W9, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ht0_3, hV7_7]
        have hs_sub_W9 : s ⊆ (univ : Block) \ t0 := fun w hw =>
          mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (hTout_dj s hs_out) hw⟩
        have hs_int_pos : 1 ≤ (s ∩ V7).card := by
          have hsp := card_sdiff_add_card_inter s V7; rw [hK14_3 s hsK] at hsp
          have hle2 : (s \ V7).card ≤ 2 := (card_le_card (sdiff_subset_sdiff hs_sub_W9 Subset.rfl)).trans (le_of_eq hO2_2)
          omega
        have hs_int_le2 : (s ∩ V7).card ≤ 2 := by
          by_contra! hgt2
          have heq : s ∩ V7 = s := eq_of_subset_of_card_le inter_subset_left (by rw [hK14_3 s hsK]; omega)
          have hsubV9 : s ⊆ V9 := (heq ▸ inter_subset_right).trans ((erase_subset b _).trans (erase_subset a V9))
          exact hs_nF (mem_filter.mpr ⟨hs_out, hsubV9⟩)
        by_cases h1 : (s ∩ V7).card = 1
        · obtain ⟨u, hu_eq⟩ := card_eq_one.mp h1
          have huV7 : u ∈ V7 := (mem_inter.mp (hu_eq.symm ▸ mem_singleton_self u)).2
          have hall_u : F.filter (u ∈ ·) = F := filter_true_of_mem fun t ht => by
            obtain ⟨w, hw⟩ := not_disjoint_iff_nonempty_inter.mp (hno t ht s hs_out)
            have hwin : w ∈ s ∩ V7 := mem_inter.mpr ⟨(mem_inter.mp hw).2, hF_sub_V7 t ht (mem_inter.mp hw).1⟩
            rw [hu_eq] at hwin; exact (mem_singleton.mp hwin) ▸ (mem_inter.mp hw).1
          have hd3 := deg_on_sub (fun t ht => hK14_3 t (hTout_sub (mem_filter.mp ht).1))
            (fun x hx y hy => hK14_lin x (hTout_sub (mem_filter.mp hx).1) y (hTout_sub (mem_filter.mp hy).1))
            hF_sub_V7 huV7
          rw [hall_u, hV7_7] at hd3; omega
        · have h2 : (s ∩ V7).card = 2 := by omega
          obtain ⟨u1, u2, hu12, hs2_eq⟩ := card_eq_two.mp h2
          have hu1_in : u1 ∈ s ∩ V7 := hs2_eq.symm ▸ by simp
          have hu2_in : u2 ∈ s ∩ V7 := hs2_eq.symm ▸ by simp
          have hu1s := (mem_inter.mp hu1_in).1; have hu1V := (mem_inter.mp hu1_in).2
          have hu2s := (mem_inter.mp hu2_in).1; have hu2V := (mem_inter.mp hu2_in).2
          -- No t ∈ F contains both u1 and u2 (by linearity with s); and each u_i has ≤ 2 triples in F (uses V7 \ {u1, u2} of size 5)!
          have hno_both (t : Block) (ht : t ∈ F) : ¬ (u1 ∈ t ∧ u2 ∈ t) := fun ⟨h1', h2'⟩ => by
            have hne : t ≠ s := fun h => hs_nF (h ▸ ht)
            have hs' : ({u1, u2} : Block) ⊆ t ∩ s := by
              intro q hq; simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl; exact mem_inter.mpr ⟨h1', hu1s⟩; exact mem_inter.mpr ⟨h2', hu2s⟩
            have hc := (card_le_card hs').trans (hK14_lin t (hTout_sub (mem_filter.mp ht).1) s hsK hne)
            rw [card_pair hu12] at hc; omega
          have hFu_le2 (u v : V) (huv : u ≠ v) (huV : u ∈ V7) (hvV : v ∈ V7)
              (hnb : ∀ t ∈ F, ¬ (u ∈ t ∧ v ∈ t)) : (F.filter (u ∈ ·)).card ≤ 2 := by
            have hsub : ∀ t ∈ F.filter (u ∈ ·), t ⊆ V7.erase v := fun t ht w hw =>
              mem_erase.mpr ⟨fun h => hnb t (mem_filter.mp ht).1 ⟨(mem_filter.mp ht).2, h ▸ hw⟩, hF_sub_V7 t (mem_filter.mp ht).1 hw⟩
            have hd := deg_on_sub (fun t ht => hK14_3 t (hTout_sub (mem_filter.mp (mem_filter.mp ht).1).1))
              (fun x hx y hy => hK14_lin x (hTout_sub (mem_filter.mp (mem_filter.mp hx).1).1) y (hTout_sub (mem_filter.mp (mem_filter.mp hy).1).1))
              hsub (mem_erase.mpr ⟨huv, huV⟩)
            have heq : (F.filter (u ∈ ·)).filter (u ∈ ·) = F.filter (u ∈ ·) := filter_true_of_mem fun _ h => (mem_filter.mp h).2
            rw [heq, card_erase_of_mem hvV, hV7_7] at hd; omega
          have hFu1_le2 := hFu_le2 u1 u2 hu12 hu1V hu2V hno_both
          have hFu2_le2 := hFu_le2 u2 u1 hu12.symm hu2V hu1V (fun t ht ⟨h2', h1'⟩ => hno_both t ht ⟨h1', h2'⟩)
          have hF_cov : F ⊆ F.filter (u1 ∈ ·) ∪ F.filter (u2 ∈ ·) := fun t ht => by
            obtain ⟨w, hw⟩ := not_disjoint_iff_nonempty_inter.mp (hno t ht s hs_out)
            have hwin : w ∈ s ∩ V7 := mem_inter.mpr ⟨(mem_inter.mp hw).2, hF_sub_V7 t ht (mem_inter.mp hw).1⟩
            rw [hs2_eq] at hwin; rcases mem_insert.mp hwin with rfl | h'
            · exact mem_union_left _ (mem_filter.mpr ⟨ht, (mem_inter.mp hw).1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨ht, (mem_singleton.mp h') ▸ (mem_inter.mp hw).1⟩)
          have hFu1_2 : (F.filter (u1 ∈ ·)).card = 2 := by
            have := (card_le_card hF_cov).trans (card_union_le _ _); omega
          have hFu2_2 : (F.filter (u2 ∈ ·)).card = 2 := by
            have := (card_le_card hF_cov).trans (card_union_le _ _); omega
          -- Extract the 2 triples through u1 (ta, tb); they leave a unique vertex w* in V7 \ {u1, u2}!
          obtain ⟨ta, tb, htab, hFu1_eq⟩ := card_eq_two.mp hFu1_2
          have hta_m : ta ∈ F.filter (u1 ∈ ·) := hFu1_eq.symm ▸ by simp
          have htb_m : tb ∈ F.filter (u1 ∈ ·) := hFu1_eq.symm ▸ by simp
          have htaF := (mem_filter.mp hta_m).1; have htbF := (mem_filter.mp htb_m).1
          have hu1_ta := (mem_filter.mp hta_m).2; have hu1_tb := (mem_filter.mp htb_m).2
          have hdj_ab : Disjoint (ta.erase u1) (tb.erase u1) := disjoint_left.mpr fun w hwa hwb => by
            have hs' : ({u1, w} : Block) ⊆ ta ∩ tb := by
              intro q hq; simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl; exact mem_inter.mpr ⟨hu1_ta, hu1_tb⟩
              exact mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩
            have hc := (card_le_card hs').trans (hK14_lin ta (hTout_sub (mem_filter.mp htaF).1) tb (hTout_sub (mem_filter.mp htbF).1) htab)
            rw [card_pair (mem_erase.mp hwa).1.symm] at hc; omega
          let W5 := (V7.erase u1).erase u2
          have hW5_5 : W5.card = 5 := by
            dsimp [W5]; rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2V⟩), card_erase_of_mem hu1V, hV7_7]
          have hab_sub_W5 : ta.erase u1 ∪ tb.erase u1 ⊆ W5 := union_subset
            (fun w hw => mem_erase.mpr ⟨fun h => hno_both ta htaF ⟨hu1_ta, h ▸ (mem_erase.mp hw).2⟩,
              mem_erase.mpr ⟨(mem_erase.mp hw).1, hF_sub_V7 ta htaF (mem_erase.mp hw).2⟩⟩)
            (fun w hw => mem_erase.mpr ⟨fun h => hno_both tb htbF ⟨hu1_tb, h ▸ (mem_erase.mp hw).2⟩,
              mem_erase.mpr ⟨(mem_erase.mp hw).1, hF_sub_V7 tb htbF (mem_erase.mp hw).2⟩⟩)
          have hab_4 : (ta.erase u1 ∪ tb.erase u1).card = 4 := by
            rw [card_union_of_disjoint hdj_ab, card_erase_of_mem hu1_ta, card_erase_of_mem hu1_tb,
                hK14_3 ta (hTout_sub (mem_filter.mp htaF).1), hK14_3 tb (hTout_sub (mem_filter.mp htbF).1)]
          obtain ⟨ws, hws_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hab_sub_W5, hW5_5, hab_4] :
            (W5 \ (ta.erase u1 ∪ tb.erase u1)).card = 1)
          have hws_m : ws ∈ W5 \ (ta.erase u1 ∪ tb.erase u1) := hws_eq.symm ▸ mem_singleton_self ws
          have hws_W5 := (mem_sdiff.mp hws_m).1; have hws_nab := (mem_sdiff.mp hws_m).2
          have hws_nu2 := (mem_erase.mp hws_W5).1
          have hws_nu1 := (mem_erase.mp (mem_erase.mp hws_W5).2).1
          have hws_V7 := (mem_erase.mp (mem_erase.mp hws_W5).2).2
          -- ws is in ZERO triples of F! (Not in ta, tb; and every tc ∈ F.filter (u2 ∈ ·) meets both ta.erase u1 and tb.erase u1!)
          have hws_nF : ∀ t ∈ F, ws ∉ t := fun t ht hws_t => by
            rcases mem_union.mp (hF_cov ht) with h1' | h2'
            · rw [hFu1_eq] at h1'; rcases mem_insert.mp h1' with rfl | h'
              · exact hws_nab (mem_union_left _ (mem_erase.mpr ⟨hws_nu1, hws_t⟩))
              · exact hws_nab (mem_union_right _ (mem_erase.mpr ⟨hws_nu1, (mem_singleton.mp h') ▸ hws_t⟩))
            · have hu2t := (mem_filter.mp h2').2
              have hu1_nt : u1 ∉ t := fun h1' => hno_both t ht ⟨h1', hu2t⟩
              obtain ⟨wa, hwa⟩ := not_disjoint_iff_nonempty_inter.mp (hno t ht ta (mem_filter.mp htaF).1)
              obtain ⟨wb, hwb⟩ := not_disjoint_iff_nonempty_inter.mp (hno t ht tb (mem_filter.mp htbF).1)
              have hwa_er : wa ∈ ta.erase u1 := mem_erase.mpr ⟨fun h => hu1_nt (h ▸ (mem_inter.mp hwa).1), (mem_inter.mp hwa).2⟩
              have hwb_er : wb ∈ tb.erase u1 := mem_erase.mpr ⟨fun h => hu1_nt (h ▸ (mem_inter.mp hwb).1), (mem_inter.mp hwb).2⟩
              have hwab : wa ≠ wb := fun h => disjoint_left.mp hdj_ab hwa_er (h ▸ hwb_er)
              have hwa_nu2 : wa ≠ u2 := fun h => hno_both ta htaF ⟨hu1_ta, h ▸ (mem_inter.mp hwa).2⟩
              have hwb_nu2 : wb ≠ u2 := fun h => hno_both tb htbF ⟨hu1_tb, h ▸ (mem_inter.mp hwb).2⟩
              have hteq : t = {u2, wa, wb} := (eq_of_subset_of_card_le
                (by simp [insert_subset_iff, hu2t, (mem_inter.mp hwa).1, (mem_inter.mp hwb).1])
                (by rw [card_insert_of_notMem (by simp [hwa_nu2.symm, hwb_nu2.symm]), card_pair hwab, hK14_3 t (hTout_sub (mem_filter.mp ht).1)])).symm
              rw [hteq] at hws_t; simp only [mem_insert, mem_singleton] at hws_t
              rcases hws_t with rfl | rfl | rfl
              · exact hws_nu2 rfl
              · exact hws_nab (mem_union_left _ hwa_er)
              · exact hws_nab (mem_union_right _ hwb_er)
          -- Therefore deg_{K_V9}(ws) = deg_{IV}(ws) ≤ 2 < 3, contradicting hG9.2.2!
          have hws_V9 : ws ∈ V9 := (mem_erase.mp (mem_erase.mp hws_V7).2).2
          have hge3 : 3 ≤ (K_V9.filter (ws ∈ ·)).card := hG9.2.2 ws hws_V9
          have hsub_IV : K_V9.filter (ws ∈ ·) ⊆ (IV.filter fun t => a ∈ t ∧ ws ∈ t) ∪ (IV.filter fun t => b ∈ t ∧ ws ∈ t) := fun t ht => by
            have htKV := (mem_filter.mp ht).1; have hwst := (mem_filter.mp ht).2
            have htK := (mem_filter.mp htKV).1; have htV9 := (mem_filter.mp htKV).2
            have ht_nout : t ∉ T_out := fun ho => hws_nF t (mem_filter.mpr ⟨ho, htV9⟩) hwst
            have htIn : t ∈ T_in := hTin_def ▸ mem_sdiff.mpr ⟨htK, ht_nout⟩
            rcases mem_union.mp (hTin_cov htIn) with ha' | hb'
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨htIn, htV9⟩, (mem_filter.mp ha').2, hwst⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨htIn, htV9⟩, (mem_filter.mp hb').2, hwst⟩)
          have hws_na : ws ≠ a := (mem_erase.mp (mem_erase.mp hws_V7).2).1
          have hws_nb : ws ≠ b := (mem_erase.mp hws_V7).1
          have h1_x (x : V) (hNE : ws ≠ x) : (IV.filter fun t => x ∈ t ∧ ws ∈ t).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
            by_contra hne
            have hs' : ({x, ws} : Block) ⊆ t1 ∩ t2 := by
              intro q hq; simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl
              · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
              · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
            have hc := (card_le_card hs').trans (hK14_lin t1 (hTin_sub (mem_filter.mp (mem_filter.mp h1).1).1)
              t2 (hTin_sub (mem_filter.mp (mem_filter.mp h2).1).1) hne)
            rw [card_pair hNE.symm] at hc; omega
          have hle2 := (card_le_card hsub_IV).trans ((card_union_le _ _).trans (Nat.add_le_add (h1_x a hws_na) (h1_x b hws_nb)))
          omega
    refine ⟨t1, (mem_filter.mp ht1F).1, t2, ht2_out, hdj, ?_⟩
    have hsub : ((K14.erase t1).erase t2).filter (· ⊆ V9) ⊆ K_V9.erase t1 := fun t ht =>
      mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
        mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hTout_sub (mem_filter.mp ht1F).1, (mem_filter.mp ht1F).2⟩), h10] at hc; omega

private lemma kill_one_good_single_in {K14 T_out T_in : Space} {x y : V} {t0 V9 : Block}
    (hK14_3 : ∀ t ∈ K14, t.card = 3) (hK14_lin : Linear K14)
    (ht0_card : t0.card = 3) (hxt0 : x ∈ t0)
    (hTin_def : T_in = K14 \ T_out) (hTout_sub : T_out ⊆ K14) (hTin_sub : T_in ⊆ K14)
    (hTin_cov : T_in ⊆ T_in.filter (x ∈ ·) ∪ T_in.filter (y ∈ ·))
    (hK14_lin_t0 : ∀ t ∈ K14, (t ∩ t0).card ≤ 1)
    (hTout_le7 : T_out.card ≤ 7)
    (hTout_pair_ex : ∃ t1 ∈ T_out, ∃ t2 ∈ T_out, Disjoint t1 t2)
    (hG9 : Good9 K14 V9) (hKV9_le11 : (K14.filter (· ⊆ V9)).card ≤ 11)
    (hxV : x ∈ V9) (hyV : y ∉ V9) :
    ∃ t1 ∈ T_out, ∃ t2 ∈ T_out, Disjoint t1 t2 ∧ (((K14.erase t1).erase t2).filter (· ⊆ V9)).card ≤ 9 := by
  let K_V9 := K14.filter (· ⊆ V9)
  have hTina_le4 : (T_in.filter (x ∈ ·)).card ≤ 4 := by
    have hdisj : ((T_in.filter (x ∈ ·)) : Set Block).PairwiseDisjoint (·.erase x) := fun t1 h1 t2 h2 hne => by
      rw [Function.onFun, disjoint_left]; intro w hw1 hw2
      have hs : ({x, w} : Block) ⊆ t1 ∩ t2 := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
      have hc := (card_le_card hs).trans (hK14_lin t1 (hTin_sub (mem_filter.mp h1).1) t2 (hTin_sub (mem_filter.mp h2).1) hne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hc; omega
    have hbi_sub : (T_in.filter (x ∈ ·)).biUnion (·.erase x) ⊆ (univ : Block) \ t0 := biUnion_subset.mpr fun t ht w hw => by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hwt0 => ?_⟩
      have hs : ({x, w} : Block) ⊆ t ∩ t0 := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl; exact mem_inter.mpr ⟨(mem_filter.mp ht).2, hxt0⟩
        exact mem_inter.mpr ⟨(mem_erase.mp hw).2, hwt0⟩
      have hc := (card_le_card hs).trans (hK14_lin_t0 t (hTin_sub (mem_filter.mp ht).1))
      rw [card_pair (mem_erase.mp hw).1.symm] at hc; omega
    have hbi_c : ((T_in.filter (x ∈ ·)).biUnion (·.erase x)).card = 2 * (T_in.filter (x ∈ ·)).card := by
      rw [card_biUnion hdisj]
      calc _ = ∑ _t ∈ T_in.filter (x ∈ ·), 2 := sum_congr rfl fun t ht => by
                rw [card_erase_of_mem (mem_filter.mp ht).2, hK14_3 t (hTin_sub (mem_filter.mp ht).1)]
        _ = 2 * (T_in.filter (x ∈ ·)).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have ht0_3 : t0.card = 3 := ht0_card
    have hc := card_le_card hbi_sub
    rw [hbi_c, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ht0_3] at hc; omega
  have hKV9_sub : K_V9 ⊆ (T_out.filter (· ⊆ V9)) ∪ T_in.filter (x ∈ ·) := fun t ht => by
    have htK := (mem_filter.mp ht).1; have htV := (mem_filter.mp ht).2
    by_cases ho : t ∈ T_out
    · exact mem_union_left _ (mem_filter.mpr ⟨ho, htV⟩)
    · have htIn : t ∈ T_in := hTin_def ▸ mem_sdiff.mpr ⟨htK, ho⟩
      rcases mem_union.mp (hTin_cov htIn) with hx' | hy'
      · exact mem_union_right _ hx'
      · exact (hyV (htV (mem_filter.mp hy').2)).elim
  have hToutV_ge : K_V9.card - 4 ≤ (T_out.filter (· ⊆ V9)).card := by
    have := (card_le_card hKV9_sub).trans (card_union_le _ _); omega
  obtain ⟨t1, ht1, t2, ht2, hdj⟩ := hTout_pair_ex
  have ht12 : t1 ≠ t2 := fun h => by
    obtain ⟨w, hw⟩ := card_pos.mp (by rw [hK14_3 t1 (hTout_sub ht1)]; decide : 0 < t1.card)
    exact disjoint_left.mp hdj hw (h ▸ hw)
  refine ⟨t1, ht1, t2, ht2, hdj, ?_⟩
  by_cases h11 : K_V9.card = 11
  · have hall : T_out.filter (· ⊆ V9) = T_out := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have ht1V : t1 ∈ K_V9 := by have h1 := ht1; rw [← hall] at h1; exact mem_filter.mpr ⟨hTout_sub ht1, (mem_filter.mp h1).2⟩
    have ht2V : t2 ∈ K_V9 := by have h2 := ht2; rw [← hall] at h2; exact mem_filter.mpr ⟨hTout_sub ht2, (mem_filter.mp h2).2⟩
    have heq : ((K14.erase t1).erase t2).filter (· ⊆ V9) = (K_V9.erase t1).erase t2 := by
      ext t; simp [K_V9, and_assoc, and_left_comm]
    rw [heq, card_erase_of_mem (mem_erase.mpr ⟨ht12.symm, ht2V⟩), card_erase_of_mem ht1V, h11]
  · have h10 : K_V9.card = 10 := by have hge : 10 ≤ K_V9.card := hG9.2.1; have hle11 : K_V9.card ≤ 11 := hKV9_le11; omega
    have hle1 : (T_out \ T_out.filter (· ⊆ V9)).card ≤ 1 := by
      have := card_sdiff_add_card_eq_card (filter_subset (· ⊆ V9) T_out); omega
    have hor : t1 ⊆ V9 ∨ t2 ⊆ V9 := by
      by_contra! hboth
      have h2 := card_le_card (show ({t1, t2} : Space) ⊆ T_out \ T_out.filter (· ⊆ V9) by
        simp [insert_subset_iff, ht1, ht2, hboth.1, hboth.2])
      rw [card_pair ht12] at h2; omega
    rcases hor with h1V | h2V
    · have hsub : ((K14.erase t1).erase t2).filter (· ⊆ V9) ⊆ K_V9.erase t1 := fun t ht =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
          mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
      have hc := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mpr ⟨hTout_sub ht1, h1V⟩), h10] at hc; omega
    · have hsub : ((K14.erase t1).erase t2).filter (· ⊆ V9) ⊆ K_V9.erase t2 := fun t ht =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp ht).1).1,
          mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
      have hc := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mpr ⟨hTout_sub ht2, h2V⟩), h10] at hc; omega

set_option maxHeartbeats 800000 in
private lemma kill_two_good {T K14 T_out : Space} {v9 a b : V} {t0 : Block}
    (hK14_sub : K14 ⊆ T) (hK14_14 : K14.card = 14) (hK14_3 : ∀ t ∈ K14, t.card = 3)
    (hK14_lin : Linear K14) (hlin : Linear T) (ht0T : t0 ∈ T)
    (ht0_eq : t0 = {v9, a, b}) (hab : a ≠ b)
    (hTout_def : T_out = K14.filter (Disjoint · t0)) (hTout_le7 : T_out.card ≤ 7)
    (hK14_nv9 : ∀ t ∈ K14, v9 ∉ t) (hno_fano : ¬ E19SixPalette.FanoIn K14)
    (N9 : Space) (hN9_def : N9 = ((univ : Block).powersetCard 9).filter fun V9 => V9 ⊆ (univ : Block).erase v9 ∧ Good9 K14 V9)
    (hN9_ge2 : 2 ≤ N9.card) :
    ∃ t1 ∈ T_out, ∃ t2 ∈ T_out, Disjoint t1 t2 ∧
      ∀ V9 ∈ N9, (((K14.erase t1).erase t2).filter (· ⊆ V9)).card ≤ 9 := by
  obtain ⟨V1, hV1N, V2, hV2N, hV12⟩ := one_lt_card.mp (by omega : 1 < N9.card)
  have hV1f := hV1N; rw [hN9_def] at hV1f
  have hV2f := hV2N; rw [hN9_def] at hV2f
  have hV1s := (mem_filter.mp hV1f).2.1; have hG1 := (mem_filter.mp hV1f).2.2
  have hV2s := (mem_filter.mp hV2f).2.1; have hG2 := (mem_filter.mp hV2f).2.2
  obtain ⟨hV8_8, hA10, hB10, hin8_8, hdeg8_3⟩ := two_good_nine hK14_14 hK14_3 hK14_lin hno_fano V1 V2 hV12 hV1s hV2s hG1 hG2
  let V8 := V1 ∩ V2
  let in8 := K14.filter (· ⊆ V8)
  change V8.card = 8 at hV8_8
  change in8.card = 8 at hin8_8
  change ∀ v ∈ V8, (in8.filter (v ∈ ·)).card = 3 at hdeg8_3
  -- Prove N9 = {V1, V2}!
  have hN9_eq2 : N9 = {V1, V2} := by
    ext V3; simp only [mem_insert, mem_singleton]
    refine ⟨fun hV3N => ?_, fun h => h.elim (fun h' => h' ▸ hV1N) (fun h' => h' ▸ hV2N)⟩
    by_contra! hne
    have hV3f := hV3N; rw [hN9_def] at hV3f
    have hV3s := (mem_filter.mp hV3f).2.1; have hG3 := (mem_filter.mp hV3f).2.2
    obtain ⟨h13_8, _, _, hin13_8, _⟩ := two_good_nine hK14_14 hK14_3 hK14_lin hno_fano V1 V3 hne.1.symm hV1s hV3s hG1 hG3
    by_cases hsame : V1 ∩ V3 = V8
    · -- V3 = V8 ∪ {x3}, so in3 \ in8 gives 2 MORE uncovered pairs of V8 beyond 24 + 2 + 2 = 28!
      let A1 := K14.filter (· ⊆ V1) \ in8
      let A2 := K14.filter (· ⊆ V2) \ in8
      let A3 := K14.filter (· ⊆ V3) \ in8
      have hA1_2 : A1.card = 2 := by
        have := card_sdiff_add_card_eq_card (show in8 ⊆ K14.filter (· ⊆ V1) from fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.trans inter_subset_left⟩)
        change A1.card + in8.card = (K14.filter (· ⊆ V1)).card at this; omega
      have hA2_2 : A2.card = 2 := by
        have := card_sdiff_add_card_eq_card (show in8 ⊆ K14.filter (· ⊆ V2) from fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.trans inter_subset_right⟩)
        change A2.card + in8.card = (K14.filter (· ⊆ V2)).card at this; omega
      have hA3_2 : A3.card ≥ 2 := by
        have := card_sdiff_add_card_eq_card (show in8 ⊆ K14.filter (· ⊆ V3) from fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, ((hsame ▸ (mem_filter.mp ht).2) : t ⊆ V1 ∩ V3).trans inter_subset_right⟩)
        change A3.card + in8.card = (K14.filter (· ⊆ V3)).card at this
        have := hG3.2.1; omega
      have hdj_pair (U1 U2 : Block) (hU1 : U1.card = 9) (hU2 : U2.card = 9) (hU12 : U1 ≠ U2)
          (h1 : V8 ⊆ U1) (h2 : V8 ⊆ U2) : Disjoint (K14.filter (· ⊆ U1) \ in8) (K14.filter (· ⊆ U2) \ in8) := by
        rw [disjoint_left]; intro t ht1 ht2
        have htU12 : t ⊆ U1 ∩ U2 := subset_inter (mem_filter.mp (mem_sdiff.mp ht1).1).2 (mem_filter.mp (mem_sdiff.mp ht2).1).2
        have hI8' : (U1 ∩ U2).card = 8 := by
          have hge8 : 8 ≤ (U1 ∩ U2).card := hV8_8 ▸ card_le_card (subset_inter h1 h2)
          have hle8 : (U1 ∩ U2).card ≤ 8 := by
            by_contra! hgt8
            exact hU12 ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans (eq_of_subset_of_card_le inter_subset_right (by omega)))
          omega
        have heq : V8 = U1 ∩ U2 := eq_of_subset_of_card_le (subset_inter h1 h2) (by omega)
        exact (mem_sdiff.mp ht1).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp ht1).1).1, heq ▸ htU12⟩)
      have hV8_sub_V3 : V8 ⊆ V3 := hsame ▸ inter_subset_right
      have hd12 := hdj_pair V1 V2 hG1.1 hG2.1 hV12 inter_subset_left inter_subset_right
      have hd13 := hdj_pair V1 V3 hG1.1 hG3.1 hne.1.symm inter_subset_left hV8_sub_V3
      have hd23 := hdj_pair V2 V3 hG2.1 hG3.1 hne.2.symm inter_subset_right hV8_sub_V3
      have hpc := pair_count_disjoint (Q1 := in8) (Q2 := A1 ∪ A2 ∪ A3) (U := V8)
        (disjoint_left.mpr fun t h1 h2 => by
          rcases mem_union.mp h2 with h12' | h3'
          · rcases mem_union.mp h12' with h1' | h2' <;> exact (mem_sdiff.mp ‹_›).2 h1
          · exact (mem_sdiff.mp h3').2 h1)
        (fun x hx y hy => hK14_lin x (by
            rcases mem_union.mp hx with h0 | h123
            · exact (mem_filter.mp h0).1
            · rcases mem_union.mp h123 with h12' | h3'
              · rcases mem_union.mp h12' with h1' | h2' <;> exact (mem_filter.mp (mem_sdiff.mp ‹_›).1).1
              · exact (mem_filter.mp (mem_sdiff.mp h3').1).1)
          y (by
            rcases mem_union.mp hy with h0 | h123
            · exact (mem_filter.mp h0).1
            · rcases mem_union.mp h123 with h12' | h3'
              · rcases mem_union.mp h12' with h1' | h2' <;> exact (mem_filter.mp (mem_sdiff.mp ‹_›).1).1
              · exact (mem_filter.mp (mem_sdiff.mp h3').1).1))
        (fun t ht => ⟨hK14_3 t (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩)
        (fun t ht => by
          have h2of (U : Block) (hU : U.card = 9) (hV8U : V8 ⊆ U) (htU : t ∈ K14.filter (· ⊆ U) \ in8) : 2 ≤ (t ∩ V8).card := by
            have hsp := card_sdiff_add_card_inter t V8; rw [hK14_3 t (mem_filter.mp (mem_sdiff.mp htU).1).1] at hsp
            have h1 : (t \ V8).card ≤ 1 := (card_le_card (sdiff_subset_sdiff (mem_filter.mp (mem_sdiff.mp htU).1).2 Subset.rfl)).trans
              (by rw [card_sdiff_of_subset hV8U, hU, hV8_8])
            omega
          rcases mem_union.mp ht with h12' | h3'
          · rcases mem_union.mp h12' with h1' | h2'
            · exact h2of V1 hG1.1 inter_subset_left h1'
            · exact h2of V2 hG2.1 inter_subset_right h2'
          · exact h2of V3 hG3.1 hV8_sub_V3 h3')
      have h82 : (8 : ℕ).choose 2 = 28 := by decide
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12, hin8_8, hV8_8, h82] at hpc
      change 3 * 8 + (A1.card + A2.card + A3.card) ≤ 28 at hpc
      omega
    · -- V1 ∩ V3 ≠ V8: pick w ∈ V8 \ (V1 ∩ V3); deg_{in8}(w) = 3 → |(K14 ∩ V1).filter (w ∉ ·)| ≤ 10 - 3 = 7 < 8!
      have hne_sub : ¬ V8 ⊆ V1 ∩ V3 := fun h => hsame (eq_of_subset_of_card_le h (by omega)).symm
      obtain ⟨w, hw8, hwn13⟩ := not_subset.mp hne_sub
      have hsub1 : K14.filter (· ⊆ V1 ∩ V3) ⊆ (K14.filter (· ⊆ V1)).filter (w ∉ ·) := fun t ht =>
        mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.trans inter_subset_left⟩,
          fun hwt => hwn13 ((mem_filter.mp ht).2 hwt)⟩
      have hsub2 : in8.filter (w ∈ ·) ⊆ (K14.filter (· ⊆ V1)).filter (w ∈ ·) := fun t ht =>
        mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1, (mem_filter.mp (mem_filter.mp ht).1).2.trans inter_subset_left⟩,
          (mem_filter.mp ht).2⟩
      have hc1 := card_le_card hsub1; have hc2 := card_le_card hsub2
      have hsp := card_filter_add_card_filter_not (s := K14.filter (· ⊆ V1)) (p := fun t => w ∈ t)
      have hw3 := hdeg8_3 w hw8
      omega
  -- On V8: cannot have both a, b ∈ V8 (else {a, b} covered by t0 leaves ≤ 27 pairs in V8, contradicting 24 + 2 + 2 = 28),
  -- and cannot have both a, b ∉ V8 (else in8 ⊆ T_out → 8 ≤ T_out.card ≤ 7)!
  have hnot_both_in : ¬ (a ∈ V8 ∧ b ∈ V8) := fun ⟨ha8, hb8⟩ => by
    let A1 := K14.filter (· ⊆ V1) \ in8
    let A2 := K14.filter (· ⊆ V2) \ in8
    have hA1_2 : A1.card = 2 := by
      have := card_sdiff_add_card_eq_card (show in8 ⊆ K14.filter (· ⊆ V1) from fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.trans inter_subset_left⟩)
      change A1.card + in8.card = (K14.filter (· ⊆ V1)).card at this; omega
    have hA2_2 : A2.card = 2 := by
      have := card_sdiff_add_card_eq_card (show in8 ⊆ K14.filter (· ⊆ V2) from fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.trans inter_subset_right⟩)
      change A2.card + in8.card = (K14.filter (· ⊆ V2)).card at this; omega
    have hd12 : Disjoint A1 A2 := disjoint_left.mpr fun t h1 h2 =>
      (mem_sdiff.mp h1).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h1).1).1,
        subset_inter (mem_filter.mp (mem_sdiff.mp h1).1).2 (mem_filter.mp (mem_sdiff.mp h2).1).2⟩)
    have hpc := pair_count_disjoint (Q1 := in8) (Q2 := insert t0 (A1 ∪ A2)) (U := V8)
      (disjoint_left.mpr fun t h1 h2 => by
        rcases mem_insert.mp h2 with hteq | h12'
        · rw [hteq] at h1; exact hK14_nv9 t0 (mem_filter.mp h1).1 (by rw [ht0_eq]; simp)
        · rcases mem_union.mp h12' with h1' | h2' <;> exact (mem_sdiff.mp ‹_›).2 h1)
      (fun x hx y hy => by
        have hxT : x ∈ T := (mem_union.mp hx).elim (fun h => hK14_sub (mem_filter.mp h).1) (fun h =>
          (mem_insert.mp h).elim (fun h' => h' ▸ ht0T) (fun h' => (mem_union.mp h').elim
            (fun h'' => hK14_sub (mem_filter.mp (mem_sdiff.mp h'').1).1)
            (fun h'' => hK14_sub (mem_filter.mp (mem_sdiff.mp h'').1).1)))
        have hyT : y ∈ T := (mem_union.mp hy).elim (fun h => hK14_sub (mem_filter.mp h).1) (fun h =>
          (mem_insert.mp h).elim (fun h' => h' ▸ ht0T) (fun h' => (mem_union.mp h').elim
            (fun h'' => hK14_sub (mem_filter.mp (mem_sdiff.mp h'').1).1)
            (fun h'' => hK14_sub (mem_filter.mp (mem_sdiff.mp h'').1).1)))
        exact hlin x hxT y hyT)
      (fun t ht => ⟨hK14_3 t (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩)
      (fun t ht => by
        rcases mem_insert.mp ht with hteq | h12'
        · rw [hteq]
          have hsub : ({a, b} : Block) ⊆ t0 ∩ V8 := by simp [insert_subset_iff, ht0_eq, ha8, hb8]
          have := card_le_card hsub; rwa [card_pair hab] at this
        · rcases mem_union.mp h12' with h1' | h2'
          · have hsp := card_sdiff_add_card_inter t V8; rw [hK14_3 t (mem_filter.mp (mem_sdiff.mp h1').1).1] at hsp
            have h1 : (t \ V8).card ≤ (V1 \ V8).card := card_le_card (sdiff_subset_sdiff (mem_filter.mp (mem_sdiff.mp h1').1).2 Subset.rfl)
            rw [card_sdiff_of_subset inter_subset_left, hG1.1, hV8_8] at h1; omega
          · have hsp := card_sdiff_add_card_inter t V8; rw [hK14_3 t (mem_filter.mp (mem_sdiff.mp h2').1).1] at hsp
            have h1 : (t \ V8).card ≤ (V2 \ V8).card := card_le_card (sdiff_subset_sdiff (mem_filter.mp (mem_sdiff.mp h2').1).2 Subset.rfl)
            rw [card_sdiff_of_subset inter_subset_right, hG2.1, hV8_8] at h1; omega)
    have ht0_n12 : t0 ∉ A1 ∪ A2 := fun h => (mem_union.mp h).elim
      (fun h1 => hK14_nv9 t0 (mem_filter.mp (mem_sdiff.mp h1).1).1 (by rw [ht0_eq]; simp))
      (fun h2 => hK14_nv9 t0 (mem_filter.mp (mem_sdiff.mp h2).1).1 (by rw [ht0_eq]; simp))
    have h82 : (8 : ℕ).choose 2 = 28 := by decide
    rw [card_insert_of_notMem ht0_n12, card_union_of_disjoint hd12, hin8_8, hV8_8, h82] at hpc; omega
  have hnot_both_out : ¬ (a ∉ V8 ∧ b ∉ V8) := fun ⟨hna, hnb⟩ => by
    have hsub : in8 ⊆ T_out := fun t ht => hTout_def ▸ mem_filter.mpr ⟨(mem_filter.mp ht).1,
      disjoint_left.mpr fun w hwt hwt0 => by
        rw [ht0_eq] at hwt0; simp only [mem_insert, mem_singleton] at hwt0
        rcases hwt0 with rfl | rfl | rfl
        · exact hK14_nv9 t (mem_filter.mp ht).1 hwt
        · exact hna ((mem_filter.mp ht).2 hwt)
        · exact hnb ((mem_filter.mp ht).2 hwt)⟩
    have := card_le_card hsub; omega
  -- Helper: given x ∈ V8 and y ∉ V8 ({x, y} = {a, b}), F := in8.filter (x ∉ ·) ⊆ T_out ∩ in8 has card 5 on V7 := V8.erase x
  -- with deg_F(v) ≥ 2 for all v ∈ V7 → exists disjoint pair {f1, f2} ⊆ F!
  have hkill_one (x y : V) (hx8 : x ∈ V8) (hy8 : y ∉ V8)
      (hxy_t0 : ∀ w ∈ t0, w = v9 ∨ w = x ∨ w = y) :
      ∃ t1 ∈ T_out, ∃ t2 ∈ T_out, Disjoint t1 t2 ∧
        ∀ W ∈ N9, (((K14.erase t1).erase t2).filter (· ⊆ W)).card ≤ 9 := by
    let V7 := V8.erase x
    have hV7_7 : V7.card = 7 := by dsimp [V7]; rw [card_erase_of_mem hx8, hV8_8]
    let F := in8.filter (x ∉ ·)
    have hF_sub_out : F ⊆ T_out := fun t ht => hTout_def ▸ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1,
      disjoint_left.mpr fun w hwt hwt0 => by
        rcases hxy_t0 w hwt0 with rfl | rfl | rfl
        · exact hK14_nv9 t (mem_filter.mp (mem_filter.mp ht).1).1 hwt
        · exact (mem_filter.mp ht).2 hwt
        · exact hy8 ((mem_filter.mp (mem_filter.mp ht).1).2 hwt)⟩
    have hF5 : F.card = 5 := by
      have := card_filter_add_card_filter_not (s := in8) (p := fun t => x ∈ t)
      change (in8.filter (x ∈ ·)).card + F.card = in8.card at this
      have hx3 := hdeg8_3 x hx8; omega
    have hF_ge2 (v : V) (hv : v ∈ V7) : 2 ≤ (F.filter (v ∈ ·)).card := by
      have hxv : x ≠ v := (mem_erase.mp hv).1.symm
      have hle1 : ((in8.filter (x ∈ ·)).filter (v ∈ ·)).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
        by_contra hne
        have hs : ({x, v} : Block) ⊆ t1 ∩ t2 := by
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).2, (mem_filter.mp (mem_filter.mp h2).1).2⟩
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
        have hc := (card_le_card hs).trans (hK14_lin t1 (mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1).1
          t2 (mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1).1 hne)
        rw [card_pair hxv] at hc; omega
      have hsp := card_filter_add_card_filter_not (s := in8.filter (v ∈ ·)) (p := fun t => x ∈ t)
      have heq1 : (in8.filter (v ∈ ·)).filter (x ∈ ·) = (in8.filter (x ∈ ·)).filter (v ∈ ·) := by ext t; simp [and_comm, and_left_comm]
      have heq2 : (in8.filter (v ∈ ·)).filter (x ∉ ·) = F.filter (v ∈ ·) := by ext t; simp [F, and_comm, and_left_comm]
      rw [heq1, heq2, hdeg8_3 v (mem_erase.mp hv).2] at hsp; omega
    obtain ⟨f1, hf1, f2, hf2, hdj⟩ := exists_disjoint_pair_of_deg3222222 hF5 hV7_7
      (fun t ht => hK14_3 t (mem_filter.mp (mem_filter.mp ht).1).1)
      (fun u hu w hw => hK14_lin u (mem_filter.mp (mem_filter.mp hu).1).1 w (mem_filter.mp (mem_filter.mp hw).1).1)
      (fun t ht w hw => mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2 (h ▸ hw), (mem_filter.mp (mem_filter.mp ht).1).2 hw⟩)
      hF_ge2
    refine ⟨f1, hF_sub_out hf1, f2, hF_sub_out hf2, hdj, fun W hWN => ?_⟩
    rw [hN9_eq2] at hWN
    have hkill_W (U : Block) (hU10 : (K14.filter (· ⊆ U)).card = 10) (hV8U : V8 ⊆ U) :
        (((K14.erase f1).erase f2).filter (· ⊆ U)).card ≤ 9 := by
      have hsub : ((K14.erase f1).erase f2).filter (· ⊆ U) ⊆ (K14.filter (· ⊆ U)).erase f1 := fun t ht =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
          mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
      have hc := card_le_card hsub
      have hf1_in8 : f1 ∈ in8 := (mem_filter.mp hf1).1
      have hf1_K : f1 ∈ K14 := (mem_filter.mp hf1_in8).1
      have hf1_V8 : f1 ⊆ V8 := (mem_filter.mp hf1_in8).2
      rw [card_erase_of_mem (mem_filter.mpr ⟨hf1_K, fun z hz => hV8U (hf1_V8 hz)⟩), hU10] at hc; omega
    rcases mem_insert.mp hWN with hW1 | h2'
    · rw [hW1]; exact hkill_W V1 hA10 inter_subset_left
    · rw [mem_singleton.mp h2']; exact hkill_W V2 hB10 inter_subset_right
  by_cases ha8 : a ∈ V8
  · have hb8 : b ∉ V8 := fun h => hnot_both_in ⟨ha8, h⟩
    exact hkill_one a b ha8 hb8 (fun w hw => by rw [ht0_eq] at hw; simp only [mem_insert, mem_singleton] at hw; exact hw)
  · have hb8 : b ∈ V8 := by by_contra h; exact hnot_both_out ⟨ha8, h⟩
    exact hkill_one b a hb8 ha8 (fun w hw => by rw [ht0_eq] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl))
  -- Now take the killing disjoint pair {t1, t2} ⊆ T_out and apply E19SixPalette.paired_six_or_violator to K12!

set_option maxHeartbeats 800000 in
private lemma color_of_Tout_le7 {T K14 T_out T_in : Space} {v9 a b : V} {t0 : Block}
    (hT15 : T.card = 15) (h3 : ∀ t ∈ T, t.card = 3) (hlin : Linear T)
    (ht0T : t0 ∈ T) (hv9_eq : T.filter (v9 ∈ ·) = {t0})
    (ht0_eq : t0 = {v9, a, b}) (hab : a ≠ b) (hav9 : a ≠ v9) (hbv9 : b ≠ v9)
    (hK14_def : K14 = T.erase t0) (hTout_def : T_out = K14.filter (Disjoint · t0))
    (hTin_def : T_in = K14 \ T_out) (hTout_le7 : T_out.card ≤ 7) :
    ∃ c : ↑T → Fin 7,
      (∀ x y, x ≠ y → (x.1 ∩ y.1).Nonempty → c x ≠ c y) ∧
      (∀ x : ↑T, v9 ∈ x.1 → c x = 0) ∧
      (T.attach.filter fun x => c x = 0).card ≤ 3 ∧
      (∀ i : Fin 7, i ≠ 0 → (T.attach.filter fun x => c x = i).card ≤ 2) := by
  have hK14_sub : K14 ⊆ T := hK14_def ▸ erase_subset t0 T
  have hK14_14 : K14.card = 14 := by rw [hK14_def, card_erase_of_mem ht0T, hT15]
  have hK14_3 : ∀ t ∈ K14, t.card = 3 := fun t ht => h3 t (hK14_sub ht)
  have hK14_lin : Linear K14 := fun x hx y hy => hlin x (hK14_sub hx) y (hK14_sub hy)
  have hK14_nv9 : ∀ t ∈ K14, v9 ∉ t := fun t ht hv9t => by
    have hmem : t ∈ T.filter (v9 ∈ ·) := mem_filter.mpr ⟨hK14_sub ht, hv9t⟩
    rw [hv9_eq] at hmem; exact (mem_erase.mp (hK14_def ▸ ht)).1 (mem_singleton.mp hmem)
  have hK14_lin_t0 : ∀ t ∈ K14, (t ∩ t0).card ≤ 1 := fun t ht =>
    hlin t (hK14_sub ht) t0 ht0T (mem_erase.mp (hK14_def ▸ ht)).1
  have hTout_sub : T_out ⊆ K14 := hTout_def ▸ filter_subset _ _
  have hTout_dj : ∀ t ∈ T_out, Disjoint t t0 := fun t ht => by rw [hTout_def] at ht; exact (mem_filter.mp ht).2
  have hTin_sub : T_in ⊆ K14 := hTin_def ▸ sdiff_subset
  have hTin_ge7 : 7 ≤ T_in.card := by
    have := card_sdiff_add_card_eq_card hTout_sub; rw [← hTin_def, hK14_14] at this; omega
  have hTin_cov : T_in ⊆ T_in.filter (a ∈ ·) ∪ T_in.filter (b ∈ ·) := fun t ht => by
    have htK := hTin_sub ht
    obtain ⟨w, hw⟩ := not_disjoint_iff_nonempty_inter.mp
      (fun hd => (mem_sdiff.mp (hTin_def ▸ ht)).2 (hTout_def ▸ mem_filter.mpr ⟨htK, hd⟩))
    have hwt := (mem_inter.mp hw).1; have hwt0 := (mem_inter.mp hw).2
    rw [ht0_eq] at hwt0; simp only [mem_insert, mem_singleton] at hwt0
    rcases hwt0 with rfl | rfl | rfl
    · exact (hK14_nv9 t htK hwt).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, hwt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, hwt⟩)
  have hTout_pair_ex := exists_disjoint_pair_Tout' hK14_14 hK14_3 hK14_lin ht0_eq hab hav9 hbv9
    hTout_def hTin_def hK14_nv9 hK14_lin_t0
  have hno_fano := no_fano_in_K14 hK14_14 hK14_3 hK14_lin hK14_nv9
  let N9 : Space := ((univ : Block).powersetCard 9).filter fun V9 => V9 ⊆ (univ : Block).erase v9 ∧ Good9 K14 V9
  have hfind_pair : ∃ t1 ∈ T_out, ∃ t2 ∈ T_out, Disjoint t1 t2 ∧
      ∀ V9 ∈ N9, (((K14.erase t1).erase t2).filter (· ⊆ V9)).card ≤ 9 := by
    by_cases hN0 : N9.card = 0
    · obtain ⟨t1, ht1, t2, ht2, hdj⟩ := hTout_pair_ex
      exact ⟨t1, ht1, t2, ht2, hdj, fun V9 hV9 => (notMem_empty V9 (card_eq_zero.mp hN0 ▸ hV9)).elim⟩
    · by_cases hN1 : N9.card = 1
      · obtain ⟨V9, hN9_eq⟩ := card_eq_one.mp hN1
        have hV9_m : V9 ∈ N9 := hN9_eq.symm ▸ mem_singleton_self V9
        have hV9_sub := (mem_filter.mp hV9_m).2.1
        have hG9 := (mem_filter.mp hV9_m).2.2
        have hKV9_le11 := v9_le11 hK14_14 hK14_3 hK14_lin hK14_nv9 V9 hG9.1 hV9_sub
        have ht0_card : t0.card = 3 := by rw [ht0_eq, card_insert_of_notMem (by simp [hav9.symm, hbv9.symm]), card_pair hab]
        have honly : (∃ t1 ∈ T_out, ∃ t2 ∈ T_out, Disjoint t1 t2 ∧ (((K14.erase t1).erase t2).filter (· ⊆ V9)).card ≤ 9) →
            ∃ t1 ∈ T_out, ∃ t2 ∈ T_out, Disjoint t1 t2 ∧ ∀ W ∈ N9, (((K14.erase t1).erase t2).filter (· ⊆ W)).card ≤ 9 := by
          rintro ⟨t1, h1, t2, h2, hd, hk⟩
          exact ⟨t1, h1, t2, h2, hd, fun W hW => (mem_singleton.mp (hN9_eq ▸ hW)) ▸ hk⟩
        apply honly
        by_cases haV : a ∈ V9
        · by_cases hbV : b ∈ V9
          · exact kill_one_good_ab_in hK14_3 hK14_lin ht0_eq hab hav9 hbv9 hTout_def hTin_def hTout_sub hTin_sub
              hTout_dj hTin_cov hK14_nv9 hK14_lin_t0 hTout_pair_ex hV9_sub hG9 hKV9_le11 haV hbV
          · exact kill_one_good_single_in hK14_3 hK14_lin ht0_card (by rw [ht0_eq]; simp) hTin_def hTout_sub hTin_sub
              hTin_cov hK14_lin_t0 hTout_le7 hTout_pair_ex hG9 hKV9_le11 haV hbV
        · by_cases hbV : b ∈ V9
          · exact kill_one_good_single_in hK14_3 hK14_lin ht0_card (by rw [ht0_eq]; simp) hTin_def hTout_sub hTin_sub
              (by rw [union_comm]; exact hTin_cov) hK14_lin_t0 hTout_le7 hTout_pair_ex hG9 hKV9_le11 hbV haV
          · exfalso
            have hsub : K14.filter (· ⊆ V9) ⊆ T_out := fun t ht => hTout_def ▸ mem_filter.mpr ⟨(mem_filter.mp ht).1,
              disjoint_left.mpr fun w hwt hwt0 => by
                rw [ht0_eq] at hwt0; simp only [mem_insert, mem_singleton] at hwt0
                rcases hwt0 with rfl | rfl | rfl
                · exact hK14_nv9 t (mem_filter.mp ht).1 hwt
                · exact haV ((mem_filter.mp ht).2 hwt)
                · exact hbV ((mem_filter.mp ht).2 hwt)⟩
            have := card_le_card hsub; have := hG9.2.1; omega
      · exact kill_two_good hK14_sub hK14_14 hK14_3 hK14_lin hlin ht0T ht0_eq hab hTout_def hTout_le7 hK14_nv9 hno_fano N9 rfl (by omega)
  obtain ⟨t1, ht1, t2, ht2, hdj12, hkill9⟩ := hfind_pair
  have ht12 : t1 ≠ t2 := fun h => by
    obtain ⟨w, hw⟩ := card_pos.mp (by rw [hK14_3 t1 (hTout_sub ht1)]; decide : 0 < t1.card)
    exact disjoint_left.mp hdj12 hw (h ▸ hw)
  let K12 := (K14.erase t1).erase t2
  have hK12_sub : K12 ⊆ K14 := (erase_subset t2 _).trans (erase_subset t1 K14)
  have hK12_12 : K12.card = 12 := by
    dsimp [K12]; rw [card_erase_of_mem (mem_erase.mpr ⟨ht12.symm, hTout_sub ht2⟩), card_erase_of_mem (hTout_sub ht1), hK14_14]
  have hdich := E19SixPalette.paired_six_or_violator K12 (le_of_eq hK12_12)
    (fun t ht => hK14_3 t (hK12_sub ht)) (fun x hx y hy => hK14_lin x (hK12_sub hx) y (hK12_sub hy))
  rcases hdich with ⟨c6, hc6_prop, hc6_le2⟩ | hFano | hNine | hOne11
  · -- Lift c6 : ↑K12 → Fin 6 to c : ↑T → Fin 7 with {t0, t1, t2} mapped to 0 and K12 mapped to (c6 ·).succ!
    let c (x : ↑T) : Fin 7 :=
      if h0 : x.1 = t0 then 0
      else if h1 : x.1 = t1 then 0
      else if h2 : x.1 = t2 then 0
      else (c6 ⟨x.1, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hK14_def ▸ mem_erase.mpr ⟨h0, x.2⟩⟩⟩⟩).succ
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · intro x y hxy hinter heq
      have hdj_t01 : Disjoint t1 t0 := hTout_dj t1 ht1
      have hdj_t02 : Disjoint t2 t0 := hTout_dj t2 ht2
      have h0_iff (z : ↑T) : c z = 0 ↔ z.1 = t0 ∨ z.1 = t1 ∨ z.1 = t2 := by
        constructor
        · intro hz
          by_cases h0 : z.1 = t0; · exact Or.inl h0
          by_cases h1 : z.1 = t1; · exact Or.inr (Or.inl h1)
          by_cases h2 : z.1 = t2; · exact Or.inr (Or.inr h2)
          simp only [c, dif_neg h0, dif_neg h1, dif_neg h2] at hz
          exact (Fin.succ_ne_zero _ hz).elim
        · rintro (h0 | h1 | h2)
          · simp only [c, dif_pos h0]
          · by_cases h0 : z.1 = t0; simp only [c, dif_pos h0]; simp only [c, dif_neg h0, dif_pos h1]
          · by_cases h0 : z.1 = t0; simp only [c, dif_pos h0]
            by_cases h1 : z.1 = t1; simp only [c, dif_neg h0, dif_pos h1]; simp only [c, dif_neg h0, dif_neg h1, dif_pos h2]
      by_cases hcx0 : c x = 0
      · have hcy0 : c y = 0 := heq.symm.trans hcx0
        obtain ⟨w, hw⟩ := hinter
        have hwx := (mem_inter.mp hw).1; have hwy := (mem_inter.mp hw).2
        rcases (h0_iff x).mp hcx0 with hx0 | hx1 | hx2 <;> rcases (h0_iff y).mp hcy0 with hy0 | hy1 | hy2
        · exact hxy (Subtype.ext (hx0.trans hy0.symm))
        · exact disjoint_left.mp hdj_t01 (hy1 ▸ hwy) (hx0 ▸ hwx)
        · exact disjoint_left.mp hdj_t02 (hy2 ▸ hwy) (hx0 ▸ hwx)
        · exact disjoint_left.mp hdj_t01 (hx1 ▸ hwx) (hy0 ▸ hwy)
        · exact hxy (Subtype.ext (hx1.trans hy1.symm))
        · exact disjoint_left.mp hdj12 (hx1 ▸ hwx) (hy2 ▸ hwy)
        · exact disjoint_left.mp hdj_t02 (hx2 ▸ hwx) (hy0 ▸ hwy)
        · exact disjoint_left.mp hdj12 (hy1 ▸ hwy) (hx2 ▸ hwx)
        · exact hxy (Subtype.ext (hx2.trans hy2.symm))
      · have hcy0 : c y ≠ 0 := fun h => hcx0 (heq.trans h)
        have hxn : x.1 ≠ t0 ∧ x.1 ≠ t1 ∧ x.1 ≠ t2 := by
          have := mt (h0_iff x).mpr hcx0; tauto
        have hyn : y.1 ≠ t0 ∧ y.1 ≠ t1 ∧ y.1 ≠ t2 := by
          have := mt (h0_iff y).mpr hcy0; tauto
        simp only [c, dif_neg hxn.1, dif_neg hxn.2.1, dif_neg hxn.2.2,
            dif_neg hyn.1, dif_neg hyn.2.1, dif_neg hyn.2.2] at heq
        exact hc6_prop ⟨x.1, _⟩ ⟨y.1, _⟩ (fun h => hxy (Subtype.ext (congrArg (Subtype.val : ↑K12 → Block) h))) hinter (Fin.succ_inj.mp heq)
    · intro x hv9x
      have hx0 : x.1 = t0 := mem_singleton.mp (hv9_eq ▸ mem_filter.mpr ⟨x.2, hv9x⟩)
      simp only [c, dif_pos hx0]
    · have hsub : (T.attach.filter fun x => c x = 0).image Subtype.val ⊆ {t0, t1, t2} := fun b hb => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
        have hc0 := (mem_filter.mp hx).2
        by_cases h0 : x.1 = t0; · simp [h0]
        by_cases h1 : x.1 = t1; · simp [h1]
        by_cases h2 : x.1 = t2; · simp [h2]
        simp only [c, dif_neg h0, dif_neg h1, dif_neg h2] at hc0
        exact (Fin.succ_ne_zero _ hc0).elim
      have h := card_le_card hsub
      rw [card_image_of_injective _ Subtype.val_injective] at h
      exact h.trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1))
    · intro i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      have hsub : (T.attach.filter fun x => c x = j.succ).image Subtype.val ⊆
          (K12.attach.filter fun y => c6 y = j).image Subtype.val := fun b hb => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
        have hcj := (mem_filter.mp hx).2
        have h0 : x.1 ≠ t0 := fun h => by simp only [c, dif_pos h] at hcj; exact Fin.succ_ne_zero j hcj.symm
        have h1 : x.1 ≠ t1 := fun h => by simp only [c, dif_neg h0, dif_pos h] at hcj; exact Fin.succ_ne_zero j hcj.symm
        have h2 : x.1 ≠ t2 := fun h => by simp only [c, dif_neg h0, dif_neg h1, dif_pos h] at hcj; exact Fin.succ_ne_zero j hcj.symm
        simp only [c, dif_neg h0, dif_neg h1, dif_neg h2] at hcj
        exact mem_image.mpr ⟨⟨x.1, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hK14_def ▸ mem_erase.mpr ⟨h0, x.2⟩⟩⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, Fin.succ_inj.mp hcj⟩, rfl⟩
      have h := card_le_card hsub
      rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ Subtype.val_injective] at h
      exact h.trans (hc6_le2 j)
  · -- FanoIn K12 → FanoIn K14, impossible!
    obtain ⟨F, hFK12, hF7, hV7, hd3⟩ := hFano
    exact (hno_fano ⟨F, hFK12.trans hK12_sub, hF7, hV7, hd3⟩).elim
  · -- NineHighTd K12 → V9 := H.biUnion id ∈ N9 with |K12 ∩ V9| ≥ 10, contradicting hkill9!
    obtain ⟨H, hHK12, hKH2, hV9_9, hd3⟩ := hNine
    let V9 := H.biUnion id
    have hH_ge10 : 10 ≤ H.card := by have := card_sdiff_add_card_eq_card hHK12; omega
    have hV9_sub : V9 ⊆ (univ : Block).erase v9 := biUnion_subset.mpr fun t ht w hw =>
      mem_erase.mpr ⟨fun h => hK14_nv9 t (hK12_sub (hHK12 ht)) (h ▸ hw), mem_univ _⟩
    have hH_sub_K12V : H ⊆ K12.filter (· ⊆ V9) := fun t ht => mem_filter.mpr ⟨hHK12 ht, subset_biUnion_of_mem id ht⟩
    have hH_sub_K14V : H ⊆ K14.filter (· ⊆ V9) := fun t ht => mem_filter.mpr ⟨hK12_sub (hHK12 ht), subset_biUnion_of_mem id ht⟩
    have hV9_N9 : V9 ∈ N9 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hV9_9⟩, hV9_sub,
      hV9_9, hH_ge10.trans (card_le_card hH_sub_K14V),
      fun v hv => (hd3 v hv).trans (card_le_card (filter_subset_filter _ hH_sub_K14V))⟩
    have hle9 : (K12.filter (· ⊆ V9)).card ≤ 9 := by convert hkill9 V9 hV9_N9
    have hge10 : 10 ≤ (K12.filter (· ⊆ V9)).card := hH_ge10.trans (card_le_card hH_sub_K12V)
    omega
  · -- OneEleven K12: impossible!
    exact (no_one_eleven_of_Tout_pair hK14_14 hK14_3 hK14_lin ht0_eq hab hav9 hbv9
      hTout_def hTin_def hTin_ge7 hK14_nv9 hK14_lin_t0 ht1 ht2 hOne11).elim


/-- Main theorem: close H2.R1.H2.R1.H2.R1.H1.R1.H2. -/
theorem solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro L M hC _ _ _ h15 v9 t0 ht0T hv9_t0 hv9 hle7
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
  obtain ⟨a, b, hab, ht0_er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hv9_t0, h3 t0 ht0T] : (t0.erase v9).card = 2)
  have ha_er : a ∈ t0.erase v9 := ht0_er.symm ▸ by simp
  have hb_er : b ∈ t0.erase v9 := ht0_er.symm ▸ by simp
  have hav9 : a ≠ v9 := (mem_erase.mp ha_er).1
  have hbv9 : b ≠ v9 := (mem_erase.mp hb_er).1
  have ht0_eq : t0 = {v9, a, b} := by rw [← insert_erase hv9_t0, ht0_er]
  obtain ⟨c, h1, h2, h3', h4⟩ := color_of_Tout_le7 h15 h3 hlin ht0T ht0_eq_s ht0_eq hab hav9 hbv9 rfl rfl rfl hle7
  exact ⟨c, v9, h1, hv9, h2, h3', h4⟩

end E19T15ColorLe7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  E19T15ColorLe7.solution
