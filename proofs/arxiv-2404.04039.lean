import OMAStatements.S_arxiv_2404_04039
import Mathlib

namespace OMA.P_arxiv_2404_04039

open OMA.S_arxiv_2404_04039

-- The two distance matrices also specify the graphs, via distance one.
abbrev D := Matrix (Fin 8) (Fin 8) ℕ

private def d1 : D :=
  !![0,1,1,2,1,1,2,1;
     1,0,1,2,1,2,3,2;
     1,1,0,1,2,1,2,1;
     2,2,1,0,3,2,1,2;
     1,1,2,3,0,1,2,1;
     1,2,1,2,1,0,1,2;
     2,3,2,1,2,1,0,3;
     1,2,1,2,1,2,3,0]

private def d2 : D :=
  !![0,2,1,1,2,1,1,2;
     2,0,1,2,1,2,3,2;
     1,1,0,1,2,1,2,1;
     1,2,1,0,3,2,1,2;
     2,1,2,3,0,1,2,1;
     1,2,1,2,1,0,1,2;
     1,3,2,1,2,1,0,3;
     2,2,1,2,1,2,3,0]

def g (d : D) : SimpleGraph (Fin 8) where
  Adj x y := x ≠ y ∧ d x y = 1 ∧ d y x = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d : D) : DecidableRel (g d).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ d x y = 1 ∧ d y x = 1))

-- A path attaining d is obtained by decreasing d at every step.
lemma cert (d : D) (diag : ∀ x, d x x = 0)
    (step : ∀ x y, x ≠ y → ∃ z, (g d).Adj x z ∧ d x y = d z y + 1)
    (lip : ∀ x y z, (g d).Adj x y → d x z ≤ d y z + 1) :
    (g d).Connected ∧ ∀ x y, (g d).dist x y = d x y := by
  have walk (x y) : ∃ p : (g d).Walk x y, p.length = d x y := by
    generalize e : d x y = n
    induction n generalizing x with
    | zero =>
      obtain rfl : x = y := by
        by_contra h
        obtain ⟨_,_,a⟩ := step x y h
        omega
      exact ⟨.nil,rfl⟩
    | succ n ih =>
      obtain ⟨z,hz,h⟩ := step x y (by rintro rfl; simp [diag] at e)
      obtain ⟨p,hp⟩ := ih z (by omega)
      exact ⟨.cons hz p,by simp [hp]⟩
  have c : (g d).Connected := ⟨fun x y => ⟨(walk x y).choose⟩⟩
  refine ⟨c,fun x y => le_antisymm ?_ ?_⟩
  · obtain ⟨p,hp⟩ := walk x y
    exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨p,hp⟩ := c.exists_walk_length_eq_dist x y
    rw [← hp]
    clear hp
    induction p with
    | nil => simp [diag]
    | @cons u v w h q ih => exact (lip u v w h).trans (Nat.add_le_add_right ih 1)

abbrev boundary (d : D) (v : Fin 8) :=
  ∃ u : Fin 8, u ≠ v ∧ ∀ w : Fin 8, (v ≠ w ∧ d v w = 1 ∧ d w v = 1) → d u w ≤ d u v

instance (d : D) (v : Fin 8) : Decidable (boundary d v) := by
  unfold boundary
  refine @Nat.decidableExistsFin 8 _ (fun u => ?_)
  letI : Decidable (∀ w : Fin 8, (v ≠ w ∧ d v w = 1 ∧ d w v = 1) → d u w ≤ d u v) :=
    @Nat.decidableForallFin 8 _ (fun w => by infer_instance)
  exact instDecidableAnd

end OMA.P_arxiv_2404_04039

open OMA.S_arxiv_2404_04039 OMA.P_arxiv_2404_04039 in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2404_04039.main) := by
  intro h
  have a := cert d1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := cert d2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨e⟩ := h 8 (by decide) _ _ a.1 b.1 (by
    ext v
    simp only [boundarySet,Set.mem_ofPred_eq,IsBoundaryVertex,a.2,b.2]
    exact (by decide +kernel : ∀ v, boundary d1 v ↔ boundary d2 v) v) (by
    simp only [boundarySet,Set.mem_ofPred_eq,IsBoundaryVertex,a.2,b.2]
    intro x hx y hy
    have z : ¬ boundary d1 0 := by decide +kernel
    have off : ∀ x y : Fin 8, (x == 0 || y == 0 || d1 x y == d2 x y) = true := by decide +kernel
    have nx : x ≠ 0 := by rintro rfl; exact z hx
    have ny : y ≠ 0 := by rintro rfl; exact z hy
    simpa [nx,ny] using off x y)
  exact absurd e.card_edgeFinset_eq (by decide +kernel)
