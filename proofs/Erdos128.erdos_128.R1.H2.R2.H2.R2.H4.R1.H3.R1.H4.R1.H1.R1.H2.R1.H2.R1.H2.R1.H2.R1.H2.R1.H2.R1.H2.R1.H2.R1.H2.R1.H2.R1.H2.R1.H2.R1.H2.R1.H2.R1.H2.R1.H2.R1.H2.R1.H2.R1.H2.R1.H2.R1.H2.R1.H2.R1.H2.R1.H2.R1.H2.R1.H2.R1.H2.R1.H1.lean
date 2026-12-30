import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Prove the refined rectangle bound and compare it with the previous bound. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B C X Y M L c d
  dsimp only
  intro hTF hM hML hAB hAC hX hY hc hd
  let q (x : V) (D : Finset V) := (D.filter (G.Adj x)).card
  let w (x : V) := q x A
  let cap (m k : ℕ) (x : V) := min k (m-w x)
  let slots (D : Finset V) (x : V) :=
    (D.filter (fun y => ¬∃ a ∈ A, G.Adj x a ∧ G.Adj y a)).card
  let coarse (D : Finset V) (x : V) := (D.filter (fun y => w x+w y ≤ A.card)).card
  let bound (m : ℕ) (s : Finset V → V → ℕ) :=
    (∑ x ∈ B \ X, cap m c x)+(∑ y ∈ C \ Y, cap m d y)+
      min (∑ x ∈ X, min (cap m c x) (s Y x)) (∑ y ∈ Y, min (cap m d y) (s X y))
  change (∑ x ∈ B, q x C) ≤ bound M slots ∧ bound M slots ≤ bound L coarse
  constructor
  · change (∑ x ∈ B, q x C) ≤ (∑ x ∈ B \ X, cap M c x) + (∑ y ∈ C \ Y, cap M d y) +
      min (∑ x ∈ X, min (cap M c x) (slots Y x)) (∑ y ∈ Y, min (cap M d y) (slots X y))
    have fit (x : V) (D : Finset V) (hAD : Disjoint A D) (k : ℕ) (hk : q x D ≤ k) :
        q x D ≤ cap M k x := by
      have hdisj : Disjoint (A.filter (G.Adj x)) (D.filter (G.Adj x)) :=
        hAD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsub : (↑(A.filter (G.Adj x) ∪ D.filter (G.Adj x)) : Set V) ⊆ G.neighborSet x := by
        intro y hy
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyA | hyD
        · exact (Finset.mem_filter.mp hyA).2
        · exact (Finset.mem_filter.mp hyD).2
      have h := (Set.ncard_le_ncard hsub).trans (hM x)
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj] at h
      have hadd : w x + q x D ≤ M := h
      exact le_min hk (by omega)
    have shrink (x : V) {D E : Finset V} (h : D ⊆ E) : q x D ≤ q x E :=
      Finset.card_le_card (Finset.filter_subset_filter _ h)
    have split (D E : Finset V) (hE : E ⊆ D) (f : V → ℕ) :
        (∑ x ∈ D, f x) = (∑ x ∈ D \ E, f x) + ∑ x ∈ E, f x :=
      (Finset.sum_sdiff hE).symm
    have partition (x : V) : q x C = q x (C \ Y) + q x Y := by
      simp only [q, Finset.card_filter]
      exact split C Y hY _
    have swap (D E : Finset V) : (∑ x ∈ D, q x E) = ∑ y ∈ E, q y D := by
      simp only [q, Finset.card_filter]
      rw [Finset.sum_comm]
      simp only [G.adj_comm]
    have outsideB : (∑ x ∈ B \ X, q x C) ≤ ∑ x ∈ B \ X, cap M c x :=
      Finset.sum_le_sum fun x hx => fit x C hAC c (hc x (Finset.sdiff_subset hx))
    have outsideC : (∑ x ∈ X, q x (C \ Y)) ≤ ∑ y ∈ C \ Y, cap M d y := by
      rw [swap]
      exact Finset.sum_le_sum fun y hy =>
        (shrink y hX).trans (fit y B hAB d (hd y (Finset.sdiff_subset hy)))
    have admissible (x : V) (D : Finset V) : q x D ≤ slots D x := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hyD, hxy⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hyD, ?_⟩
      rintro ⟨a, _, hxa, hya⟩
      exact G.isIndepSet_neighborSet_of_triangleFree hTF a (SimpleGraph.Adj.symm hxa) (SimpleGraph.Adj.symm hya) hxy.ne hxy
    have inside : (∑ x ∈ X, q x Y) ≤
        min (∑ x ∈ X, min (cap M c x) (slots Y x)) (∑ y ∈ Y, min (cap M d y) (slots X y)) := by
      apply le_min
      · exact Finset.sum_le_sum fun x hx =>
          le_min ((shrink x hY).trans (fit x C hAC c (hc x (hX hx)))) (admissible x Y)
      · rw [swap]
        exact Finset.sum_le_sum fun y hy =>
          le_min ((shrink y hX).trans (fit y B hAB d (hd y (hY hy)))) (admissible y X)
    have splitX : (∑ x ∈ X, q x C) =
        (∑ x ∈ X, q x (C \ Y)) + ∑ x ∈ X, q x Y :=
      (Finset.sum_congr rfl (fun x _ => partition x)).trans Finset.sum_add_distrib
    rw [split B X hX, splitX]
    omega
  · have slots_le (D : Finset V) (x : V) : slots D x ≤ coarse D x := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hyD, hxy⟩ := Finset.mem_filter.mp hy
      have hdis : Disjoint (A.filter (G.Adj x)) (A.filter (G.Adj y)) := by
        rw [Finset.disjoint_left]
        intro a hx ha
        exact hxy ⟨a, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2,
          (Finset.mem_filter.mp ha).2⟩
      have hcard : w x + w y ≤ A.card := by
        rw [show w x + w y = (A.filter (G.Adj x) ∪ A.filter (G.Adj y)).card from
          (Finset.card_union_of_disjoint hdis).symm]
        exact Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      exact Finset.mem_filter.mpr ⟨hyD, hcard⟩
    have cap_le (k : ℕ) (x : V) : cap M k x ≤ cap L k x :=
      min_le_min le_rfl (Nat.sub_le_sub_right hML _)
    have outside_le (D : Finset V) (k : ℕ) :
        (∑ x ∈ D, cap M k x) ≤ ∑ x ∈ D, cap L k x :=
      Finset.sum_le_sum fun x _ => cap_le k x
    have inside_le (D E : Finset V) (k : ℕ) :
        (∑ x ∈ D, min (cap M k x) (slots E x)) ≤
          ∑ x ∈ D, min (cap L k x) (coarse E x) :=
      Finset.sum_le_sum fun x _ => min_le_min (cap_le k x) (slots_le E x)
    exact add_le_add (add_le_add (outside_le _ _) (outside_le _ _))
      (min_le_min (inside_le _ _ _) (inside_le _ _ _))
