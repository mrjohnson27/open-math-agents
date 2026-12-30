import OMAReductions.R_e_topp16_polygonizations_R1

-- Problem: e-topp16-polygonizations.R1.H1
-- Credit: @parton69
-- Uses: @thatoneguy006 for the reduction, @winsid96 for the graph formulation,
-- @isturiz for the successor viewpoint and @Allknowingroger for reversal symmetry.
-- Source: https://lefttosolve.com/r/186970
-- Source: https://topp.openproblem.net/p16

open scoped Classical

/-- Follow the unique nonbacktracking continuation. A reversed arc would
give a shorter reversed pair by deleting the first and last steps. -/
theorem OMA.solution : OMA.R_e_topp16_polygonizations_R1.H1 := by
  intro n G _ conn reg a b hab
  have two (x : Fin n) : ∃ y z, y ≠ z ∧ ∀ t, G.Adj x t ↔ t = y ∨ t = z := by
    obtain ⟨y, z, h, e⟩ := Finset.card_eq_two.mp
      (show (G.neighborFinset x).card = 2 from reg x)
    refine ⟨y, z, h, fun t => ?_⟩
    rw [← G.mem_neighborFinset, e]
    simp
  have exhaust {x y z t : Fin n} (hy : G.Adj x y) (hz : G.Adj x z)
      (ne : y ≠ z) (ht : G.Adj x t) : t = y ∨ t = z := by
    obtain ⟨r, s, _, h⟩ := two x
    have ey := (h y).mp hy
    have ez := (h z).mp hz
    have et := (h t).mp ht
    grind only
  have pick (x y : Fin n) : ∃ z, G.Adj y z ∧ z ≠ x := by
    obtain ⟨r, s, ne, h⟩ := two y
    by_cases hr : r = x
    · exact ⟨s, (h s).mpr (.inr rfl), fun e => ne (hr.trans e.symm)⟩
    exact ⟨r, (h r).mpr (.inl rfl), hr⟩
  choose step hs using pick
  let u : ℕ → Fin n := fun i => Nat.twoStepInduction (motive := fun _ => Fin n)
    a b (fun _ x y => step x y) i
  have edge (i : ℕ) : G.Adj (u i) (u (i+1)) := by
    cases i with
    | zero => exact hab
    | succ i => exact (hs (u i) (u (i+1))).1
  have far (i : ℕ) : u (i+2) ≠ u i := (hs (u i) (u (i+1))).2
  have gap (d : ℕ) : ∀ i, u i = u (i+d+1) → u (i+1) ≠ u (i+d) := by
    induction d using Nat.twoStepInduction with
    | zero => exact fun i h => False.elim ((edge i).ne h)
    | one => exact fun i h => False.elim (far i h.symm)
    | more d ih _ =>
      intro i h k
      have t := (edge (i+d+1)).symm
      rw [show i+d+1+1 = i+(d+2) by omega, ← k] at t
      have l : u (i+d+1) = u (i+2) :=
        (exhaust (edge i).symm (edge (i+1)) (far i).symm t).resolve_left (by
          rw [h, show i+(d+2)+1 = i+d+1+2 by omega]
          exact (far (i+d+1)).symm)
      apply ih (i+1)
      · rwa [show i+1+d+1 = i+(d+2) by omega]
      · rw [show i+1+d = i+d+1 by omega]
        exact l.symm
  have noRev (i j : ℕ) (h : u i = u (j+1)) (k : u (i+1) = u j) : False := by
    rcases le_total i j with ij | ji
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ij
      exact gap d i h k
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ji
      exact gap d j k.symm h.symm
  -- Cancel a repeated directed edge backwards, obtaining a return to the start.
  have cancel (i j : ℕ) (h : u (i+1) = u (j+1)) (k : u (i+2) = u (j+2)) :
      u i = u j := by
    have e := (edge i).symm
    rw [h] at e
    exact (exhaust (edge j).symm (edge (j+1)) (far j).symm e).resolve_right
      (fun t => far i (k.trans t.symm))
  have back : ∃ m, u (m+1) = u 0 := by
    by_contra hb
    have same (i j : ℕ) (h : u i = u j) (k : u (i+1) = u (j+1)) : i = j := by
      induction i generalizing j with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact False.elim (hb ⟨j, h.symm⟩)
      | succ i ih =>
        cases j with
        | zero => exact False.elim (hb ⟨i, h⟩)
        | succ j => exact congrArg Nat.succ (ih j (cancel i j h k) h)
    apply not_injective_infinite_finite (fun i : ℕ => (u i, u (i+1)))
    intro i j e
    exact same i j (congrArg Prod.fst e) (congrArg Prod.snd e)
  have prev (i : ℕ) : ∃ m, u (m+1) = u i := by
    cases i with
    | zero => exact back
    | succ i => exact ⟨i, rfl⟩
  have localCover (i : ℕ) : ∃ m, u (m+1) = u i ∧
      ∀ t, G.Adj (u i) t → t = u (i+1) ∨ t = u m := by
    obtain ⟨m, hm⟩ := prev i
    have e := (edge m).symm
    rw [hm] at e
    exact ⟨m, hm, fun _ => exhaust (edge i) e (fun h => noRev i m hm.symm h)⟩
  have covers (x : Fin n) : ∃ i, u i = x := by
    have reach := conn.preconnected a x
    rw [SimpleGraph.reachable_iff_reflTransGen] at reach
    induction reach with
    | refl => exact ⟨0, rfl⟩
    | tail _ adj ih =>
      obtain ⟨i, rfl⟩ := ih
      obtain ⟨m, _, all⟩ := localCover i
      rcases all _ adj with e | e
      · exact ⟨i+1, e.symm⟩
      · exact ⟨m, e.symm⟩
  have available := covers
  choose idx atIdx using available
  let f := fun x => u (idx x + 1)
  have go (i : ℕ) : f (u i) = u (i+1) := by
    obtain ⟨m, hm, all⟩ := localCover i
    have e := edge (idx (u i))
    rw [atIdx] at e
    exact (all _ e).resolve_right (fun k =>
      noRev (idx (u i)) m ((atIdx _).trans hm.symm) k)
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨i, rfl⟩ := covers x
    obtain ⟨m, hm⟩ := prev i
    exact ⟨u m, (go m).trans hm⟩
  have out (x) : G.Adj x (f x) := by
    obtain ⟨i, rfl⟩ := covers x
    rw [go]
    exact edge i
  refine ⟨f, ⟨go 0, Finite.surjective_iff_bijective.mp onto, ?_⟩, ?_⟩
  · intro x y
    constructor
    · intro adj
      obtain ⟨i, rfl⟩ := covers x
      obtain ⟨m, hm, all⟩ := localCover i
      rcases all _ adj with e | e
      · exact Or.inl ((go i).trans e.symm)
      · rw [e]
        exact Or.inr ((go m).trans hm)
    · rintro (rfl | rfl)
      · exact out _
      · exact (out _).symm
  · rintro g ⟨start, bij, iffG⟩
    have follow (i : ℕ) : g (u i) = u (i+1) := by
      induction i with
      | zero => exact start
      | succ i ih =>
        exact ((iffG _ _).mp (edge (i+1))).resolve_right
          (fun e => far i (bij.1 (e.trans ih.symm)))
    funext x
    obtain ⟨i, rfl⟩ := covers x
    exact (follow i).trans (go i).symm
