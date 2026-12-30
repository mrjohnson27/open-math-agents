import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count cross edges using the available degree at each endpoint. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B C X Y M c d
  dsimp only
  intro hTF hM hAB hAC hX hY hc hd
  let q (x : V) (D : Finset V) := (D.filter (G.Adj x)).card
  let w (x : V) := q x A
  let cap (k : ℕ) (x : V) := min k (M-w x)
  let slots (D : Finset V) (x : V) := (D.filter (fun y => w x+w y ≤ A.card)).card
  change (∑ x ∈ B, q x C) ≤ (∑ x ∈ B \ X, cap c x) + (∑ y ∈ C \ Y, cap d y) +
    min (∑ x ∈ X, min (cap c x) (slots Y x)) (∑ y ∈ Y, min (cap d y) (slots X y))
  have fit (x : V) (D : Finset V) (hAD : Disjoint A D) (k : ℕ) (hk : q x D ≤ k) :
      q x D ≤ cap k x := by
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
  have outsideB : (∑ x ∈ B \ X, q x C) ≤ ∑ x ∈ B \ X, cap c x :=
    Finset.sum_le_sum fun x hx => fit x C hAC c (hc x (Finset.sdiff_subset hx))
  have outsideC : (∑ x ∈ X, q x (C \ Y)) ≤ ∑ y ∈ C \ Y, cap d y := by
    rw [swap]
    exact Finset.sum_le_sum fun y hy =>
      (shrink y hX).trans (fit y B hAB d (hd y (Finset.sdiff_subset hy)))
  have admissible (x : V) (D : Finset V) : q x D ≤ slots D x := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyD, hxy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyD, OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.crossDegree_add_le G hTF A hxy⟩
  have inside : (∑ x ∈ X, q x Y) ≤
      min (∑ x ∈ X, min (cap c x) (slots Y x)) (∑ y ∈ Y, min (cap d y) (slots X y)) := by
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
