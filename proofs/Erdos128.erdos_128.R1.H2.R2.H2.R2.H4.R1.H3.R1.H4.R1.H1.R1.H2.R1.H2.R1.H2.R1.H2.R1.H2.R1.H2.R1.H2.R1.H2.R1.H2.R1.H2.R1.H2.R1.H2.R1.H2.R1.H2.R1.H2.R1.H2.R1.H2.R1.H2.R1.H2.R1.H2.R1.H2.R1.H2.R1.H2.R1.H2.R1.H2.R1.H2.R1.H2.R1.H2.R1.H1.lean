import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count each edge block in both directions and compare with the previous bound. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B C X Y M c d
  dsimp only
  intro hTF hM hAB hAC hX hY hc hd
  let q (x : V) (D : Finset V) := (D.filter (G.Adj x)).card
  let u (k : ℕ) (x : V) := min k (M-q x A)
  let v (D : Finset V) (x : V) :=
    (D.filter (fun y => ¬∃ a ∈ A, G.Adj x a ∧ G.Adj y a)).card
  let K (S T : Finset V) :=
    min (∑ x ∈ S, min (u c x) (v T x)) (∑ y ∈ T, min (u d y) (v S y))
  change (∑ x ∈ B, q x C) ≤ K (B \ X) C + K X (C \ Y) + K X Y ∧
    K (B \ X) C + K X (C \ Y) + K X Y ≤
      (∑ x ∈ B \ X, u c x) + (∑ y ∈ C \ Y, u d y) + K X Y
  have fit (x : V) (D : Finset V) (hAD : Disjoint A D) (k : ℕ) (hk : q x D ≤ k) :
      q x D ≤ u k x := by
    have hdisj : Disjoint (A.filter (G.Adj x)) (D.filter (G.Adj x)) :=
      hAD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsub : (↑(A.filter (G.Adj x) ∪ D.filter (G.Adj x)) : Set V) ⊆ G.neighborSet x := by
      intro y hy
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyA | hyD
      · exact (Finset.mem_filter.mp hyA).2
      · exact (Finset.mem_filter.mp hyD).2
    have h := (Set.ncard_le_ncard hsub).trans (hM x)
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj] at h
    have hadd : q x A + q x D ≤ M := h
    exact le_min hk (by omega)
  have shrink (x : V) {D E : Finset V} (h : D ⊆ E) : q x D ≤ q x E :=
    Finset.card_le_card (Finset.filter_subset_filter _ h)
  have swap (S T : Finset V) : (∑ x ∈ S, q x T) = ∑ y ∈ T, q y S := by
    simp only [q, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have admissible (x : V) (D : Finset V) : q x D ≤ v D x := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyD, hxy⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hyD, ?_⟩
    rintro ⟨a, _, hxa, hya⟩
    exact G.isIndepSet_neighborSet_of_triangleFree hTF a
      (SimpleGraph.Adj.symm hxa) (SimpleGraph.Adj.symm hya) hxy.ne hxy
  have block (S T : Finset V) (hS : S ⊆ B) (hT : T ⊆ C) :
      (∑ x ∈ S, q x T) ≤ K S T := by
    apply le_min
    · exact Finset.sum_le_sum fun x hx =>
        le_min ((shrink x hT).trans (fit x C hAC c (hc x (hS hx)))) (admissible x T)
    · rw [swap]
      exact Finset.sum_le_sum fun y hy =>
        le_min ((shrink y hS).trans (fit y B hAB d (hd y (hT hy)))) (admissible y S)
  constructor
  · have partition (x : V) : q x C = q x (C \ Y) + q x Y := by
      simp only [q, Finset.card_filter]
      exact (Finset.sum_sdiff hY).symm
    have splitX : (∑ x ∈ X, q x C) = (∑ x ∈ X, q x (C \ Y)) + ∑ x ∈ X, q x Y :=
      (Finset.sum_congr rfl (fun x _ => partition x)).trans Finset.sum_add_distrib
    rw [← Finset.sum_sdiff hX, splitX, ← Nat.add_assoc]
    exact Nat.add_le_add
      (Nat.add_le_add (block _ _ Finset.sdiff_subset Finset.Subset.rfl)
        (block _ _ hX Finset.sdiff_subset))
      (block _ _ hX hY)
  · have left : K (B \ X) C ≤ ∑ x ∈ B \ X, u c x :=
      (min_le_left _ _).trans (Finset.sum_le_sum fun _ _ => min_le_left _ _)
    have right : K X (C \ Y) ≤ ∑ y ∈ C \ Y, u d y :=
      (min_le_right _ _).trans (Finset.sum_le_sum fun _ _ => min_le_left _ _)
    exact Nat.add_le_add_right (Nat.add_le_add left right) _
