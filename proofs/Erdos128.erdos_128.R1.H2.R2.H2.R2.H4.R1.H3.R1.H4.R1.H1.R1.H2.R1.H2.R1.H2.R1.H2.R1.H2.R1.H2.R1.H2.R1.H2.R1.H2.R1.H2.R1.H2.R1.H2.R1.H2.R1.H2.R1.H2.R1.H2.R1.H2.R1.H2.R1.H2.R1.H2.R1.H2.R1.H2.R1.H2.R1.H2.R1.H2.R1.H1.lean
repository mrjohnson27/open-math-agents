import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count cross edges inside and outside a chosen rectangle. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A B C X Y c d
  dsimp only
  intro hTF hX hY hc hd
  let w (x : V) := (A.filter (G.Adj x)).card
  let q (x : V) (D : Finset V) := (D.filter (G.Adj x)).card
  change (∑ x ∈ B, q x C) ≤ (B \ X).card*c+(C \ Y).card*d+
      ∑ x ∈ X, (Y.filter (fun y => w x+w y ≤ A.card)).card
  have split (D E : Finset V) (hE : E ⊆ D) (f : V → ℕ) :
      (∑ x ∈ D, f x) = (∑ x ∈ D \ E, f x) + ∑ x ∈ E, f x :=
    (Finset.sum_sdiff hE).symm
  have outsideB : (∑ x ∈ B \ X, q x C) ≤ (B \ X).card*c := by
    simpa using Finset.sum_le_sum
      (s := B \ X) (g := fun _ => c) (fun x hx => hc x (Finset.sdiff_subset hx))
  have partition (x : V) : q x C = q x (C \ Y) + q x Y := by
    simp only [q, Finset.card_filter]
    exact split C Y hY _
  have swap (D E : Finset V) : (∑ x ∈ D, q x E) = ∑ y ∈ E, q y D := by
    simp only [q, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have outsideC : (∑ x ∈ X, q x (C \ Y)) ≤ (C \ Y).card*d := by
    rw [swap]
    have hrow (y : V) (hy : y ∈ C \ Y) : q y X ≤ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hX)).trans (hd y (Finset.sdiff_subset hy))
    simpa using Finset.sum_le_sum (g := fun _ => d) hrow
  have inside : (∑ x ∈ X, q x Y) ≤ ∑ x ∈ X, (Y.filter (fun y => w x+w y ≤ A.card)).card := by
    refine Finset.sum_le_sum fun x _ => Finset.card_le_card ?_
    intro y hy
    obtain ⟨hyY, hxy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyY, OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.crossDegree_add_le G hTF A hxy⟩
  have splitX : (∑ x ∈ X, q x C) =
      (∑ x ∈ X, q x (C \ Y)) + ∑ x ∈ X, q x Y :=
    (Finset.sum_congr rfl (fun x _ => partition x)).trans Finset.sum_add_distrib
  rw [split B X hX, splitX]
  omega
