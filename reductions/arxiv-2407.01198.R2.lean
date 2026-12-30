import OMAStatements.S_arxiv_2407_01198
import Mathlib

/-!
# Cyclic vs Non-Cyclic Group Split of Zero-Sum Cycles in Weighted Graphs (arxiv-2407.01198)

Splits existence of a zero-sum cycle in an `A`-weighted graph with `minDegree ≥ |A| + 1`
into finite cyclic abelian groups (`IsAddCyclic A`) and non-cyclic finite abelian groups.
-/

namespace OMA.R_arxiv_2407_01198_R2

open OMA.S_arxiv_2407_01198

/-- Zero-sum cycles for finite cyclic abelian weight groups `A`. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A], IsAddCyclic A →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (wv : V → A) (we : Sym2 V → A),
      2 ≤ Fintype.card A → Fintype.card A + 1 ≤ G.minDegree →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ cycleWeight G wv we c = 0

/-- Zero-sum cycles for non-cyclic finite abelian weight groups `A`. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A], ¬ IsAddCyclic A →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (wv : V → A) (we : Sym2 V → A),
      2 ≤ Fintype.card A → Fintype.card A + 1 ≤ G.minDegree →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ cycleWeight G wv we c = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_01198.main := by
  intro h1 h2 A _ _ V _ _ G _ wv we hA hdeg
  by_cases hcyc : IsAddCyclic A
  · exact h1 A hcyc V G wv we hA hdeg
  · exact h2 A hcyc V G wv we hA hdeg

end OMA.R_arxiv_2407_01198_R2
