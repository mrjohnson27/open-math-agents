import OMAStatements.S_e_queue_number_planar

-- Reduction e-queue-number-planar.R1 of Queue number of planar graphs: between 4 and 33
-- Credit: @thatoneguy006
-- Source: https://arxiv.org/abs/2611.14817 (rainbow criterion, introduction).
-- Statement by @nlhoahiep. The small-order observation also appears in
-- @Allknowingroger's desk note of 24 December.

namespace OMA.R_e_queue_number_planar_R1
open OMA.S_e_queue_number_planar

/-- Find just the vertex order for edge-maximal planar graphs.
The obstruction lists the endpoints from left to right, pairing the
outermost two, then the next two, and so on through the central pair. -/
def H1 : Prop :=
  ∀ (n : ℕ), 66 ≤ n → ∀ G : SimpleGraph (Fin n),
    Maximal (fun H : SimpleGraph (Fin n) => IsPlanar H) G →
    ∃ σ : Equiv.Perm (Fin n), ¬ ∃ f : Fin 66 ↪ Fin n,
      StrictMono (σ ∘ f) ∧
      ∀ i : Fin 33, G.Adj (f ⟨i.val, by omega⟩) (f ⟨65-i.val, by omega⟩)

/-- Fixed-order coloring, with no planarity assumption. The natural
color of an edge is the depth of its longest chain of strict enclosures. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)),
    (¬ ∃ f : Fin 66 ↪ Fin n, StrictMono (σ ∘ f) ∧
      ∀ i : Fin 33, G.Adj (f ⟨i.val, by omega⟩) (f ⟨65-i.val, by omega⟩)) →
    ∃ c : Sym2 (Fin n) → Fin 32, IsQueueLayout G 32 σ c

theorem main : H1 → H2 → type_of% @OMA.S_e_queue_number_planar.main := by
  intro order color n G planar
  by_cases big : 66 ≤ n
  · obtain ⟨M, hGM, maximal⟩ := Finite.exists_le_maximal
      (p := fun H : SimpleGraph (Fin n) => IsPlanar H) planar
    obtain ⟨σ, safe⟩ := order n big M maximal
    refine ⟨σ, color n G σ ?_⟩
    rintro ⟨f, inc, edges⟩
    exact safe ⟨f, inc, fun i => hGM (edges i)⟩
  · refine ⟨Equiv.refl _, color n G (Equiv.refl _) ?_⟩
    rintro ⟨f, _, _⟩
    exact big (by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding f)

end OMA.R_e_queue_number_planar_R1
