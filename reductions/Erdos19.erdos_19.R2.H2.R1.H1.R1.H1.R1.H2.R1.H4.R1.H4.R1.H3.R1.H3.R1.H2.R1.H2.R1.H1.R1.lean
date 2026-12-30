import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! Split the fifteen-triples (3, 2^6) 7-coloring existence goal by the number of triples
disjoint from the unique triple through a triple-degree-1 vertex: at least 8 vs at most 7. -/

open Finset
open scoped Classical

open private Core Core.size Core.linear Core.cover Core.maxSize Core.triples Core.degreeNine
  Fits PairDegree Pairs Triples Paint Proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-- Case 1: at least 8 triples are disjoint from the unique triple through v9. -/
def H1 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) →
  (∃ v, PairDegree (Pairs M) v = 8) →
  (Triples M).card = 15 →
  ∀ (v9 : Fin 12) (t0 : Finset (Fin 12)),
    t0 ∈ Triples M → v9 ∈ t0 → PairDegree (Triples M) v9 = 1 →
    8 ≤ (((Triples M).erase t0).filter (Disjoint · t0)).card →
  ∃ (c : Paint M 7) (v : Fin 12),
    Proper c ∧
    PairDegree (Triples M) v = 1 ∧
    (∀ T : ↑(Triples M), v ∈ T.1 → c T = 0) ∧
    ((Triples M).attach.filter fun T => c T = 0).card ≤ 3 ∧
    (∀ i : Fin 7, i ≠ 0 → ((Triples M).attach.filter fun T => c T = i).card ≤ 2)

/-- Case 2: at most 7 triples are disjoint from the unique triple through v9. -/
def H2 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) →
  (∃ v, PairDegree (Pairs M) v = 8) →
  (Triples M).card = 15 →
  ∀ (v9 : Fin 12) (t0 : Finset (Fin 12)),
    t0 ∈ Triples M → v9 ∈ t0 → PairDegree (Triples M) v9 = 1 →
    (((Triples M).erase t0).filter (Disjoint · t0)).card ≤ 7 →
  ∃ (c : Paint M 7) (v : Fin 12),
    Proper c ∧
    PairDegree (Triples M) v = 1 ∧
    (∀ T : ↑(Triples M), v ∈ T.1 → c T = 0) ∧
    ((Triples M).attach.filter fun T => c T = 0).card ≤ 3 ∧
    (∀ i : Fin 7, i ≠ 0 → ((Triples M).attach.filter fun T => c T = i).card ≤ 2)

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 L M hC hfit h8 hex8 h15
  obtain ⟨v9, hv9⟩ := Core.degreeNine hC
  have htd1 : PairDegree (Triples M) v9 = 1 := by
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
    change ((Triples M).filter (v9 ∈ ·)).card = 1
    rw [Core.triples hC]; omega
  obtain ⟨t0, ht0_eq⟩ := card_eq_one.mp htd1
  have ht0_m : t0 ∈ (Triples M).filter (v9 ∈ ·) := ht0_eq.symm ▸ mem_singleton_self t0
  have ht0T : t0 ∈ Triples M := (mem_filter.mp ht0_m).1
  have hv9_t0 : v9 ∈ t0 := (mem_filter.mp ht0_m).2
  by_cases h8t : 8 ≤ (((Triples M).erase t0).filter (Disjoint · t0)).card
  · exact h1 L M hC hfit h8 hex8 h15 v9 t0 ht0T hv9_t0 htd1 h8t
  · exact h2 L M hC hfit h8 hex8 h15 v9 t0 ht0T hv9_t0 htd1 (Nat.le_of_lt_succ (Nat.lt_of_not_ge h8t))

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
