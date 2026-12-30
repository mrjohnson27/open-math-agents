import OMAReductions.R_e_queue_number_planar_R1

-- Credit: @mikkolaaks0
-- Source: https://arxiv.org/abs/2611.14817 (fixed-order rainbow criterion)
-- The reduction by @thatoneguy006 suggests nesting depth. Here a color is
-- computed from the first impossible chain length with a given outer edge.

open OMA.S_e_queue_number_planar

namespace QueueDepth
variable {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))

-- The outer edge occupies level 0. Only levels through k are constrained.
private def chain (u v : Fin n) (k : ℕ) : Prop :=
  ∃ L R : ℕ → Fin n, L 0 = u ∧ R 0 = v ∧
    (∀ i, i ≤ k → G.Adj (L i) (R i) ∧ σ (L i) < σ (R i)) ∧
    ∀ i j, i < j → j ≤ k → σ (L i) < σ (L j) ∧ σ (R j) < σ (R i)

private theorem push {u v x y : Fin n} {k : ℕ}
    (huv : G.Adj u v) (hu : σ u < σ x) (hv : σ y < σ v)
    (h : chain G σ x y k) : chain G σ u v (k+1) := by
  obtain ⟨L,R,rfl,rfl,good,inc⟩ := h
  let A : ℕ → Fin n := fun i => if i = 0 then u else L (i-1)
  let B : ℕ → Fin n := fun i => if i = 0 then v else R (i-1)
  refine ⟨A,B,rfl,rfl,?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact ⟨huv, lt_trans hu (lt_trans (good 0 (Nat.zero_le k)).2 hv)⟩
    | succ i => exact good i (by omega)
  · intro i j hij hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        cases j with
        | zero => exact ⟨hu,hv⟩
        | succ j =>
          have h := inc 0 (j+1) (by omega) (by omega)
          exact ⟨lt_trans hu h.1,lt_trans h.2 hv⟩
      | succ i => exact inc i j (by omega) (by omega)

private theorem obstruction {u v : Fin n} (h : chain G σ u v 32) :
    ∃ f : Fin 66 ↪ Fin n, StrictMono (σ ∘ f) ∧
      ∀ i : Fin 33, G.Adj (f ⟨i.val, by omega⟩) (f ⟨65-i.val, by omega⟩) := by
  obtain ⟨L,R,_,_,good,inc⟩ := h
  let F : Fin 66 → Fin n := fun i => if i.val ≤ 32 then L i.val else R (65-i.val)
  have mono : StrictMono (σ ∘ F) := by
    intro i j hij
    change σ (if i.val ≤ 32 then L i.val else R (65-i.val)) <
      σ (if j.val ≤ 32 then L j.val else R (65-j.val))
    have lt : i.val < j.val := hij
    split_ifs with a b b
    · exact (inc i.val j.val lt b).1
    · rcases lt_trichotomy i.val (65-j.val) with e | e | e
      · exact lt_trans (inc _ _ e (by omega)).1 (good _ (by omega)).2
      · rw [e]
        exact (good _ (by omega)).2
      · exact lt_trans (good _ a).2 (inc _ _ e a).2
    · omega
    · exact (inc (65-j.val) (65-i.val) (by omega) (by omega)).2
  have inj : Function.Injective F := fun _ _ he => mono.injective (congrArg σ he)
  refine ⟨⟨F,inj⟩,mono,?_⟩
  intro i
  have a : i.val ≤ 32 := by omega
  have b : ¬ 65-i.val ≤ 32 := by omega
  have c : 65-(65-i.val) = i.val := by omega
  change G.Adj (F ⟨i.val, by omega⟩) (F ⟨65-i.val, by omega⟩)
  simpa only [F, if_pos a, if_neg b, c] using (good i.val a).1

end QueueDepth

open QueueDepth

theorem OMA.solution : OMA.R_e_queue_number_planar_R1.H2 := by
  classical
  intro n G σ safe
  have bound (u v : Fin n) : ¬ chain G σ u v 32 :=
    fun h => safe (obstruction G σ h)
  have stops (u v : Fin n) : ∃ k, ¬ chain G σ u v k := ⟨32,bound u v⟩
  let rank := fun u v => Nat.find (stops u v)
  have upper (u v) : rank u v ≤ 32 := Nat.find_min' (stops u v) (bound u v)
  have pos (u v) (h : G.Adj u v) (hlt : σ u < σ v) : 0 < rank u v := by
    by_contra! hz
    have e : Nat.find (stops u v) = 0 := Nat.eq_zero_of_le_zero hz
    have bad := Nat.find_spec (stops u v)
    rw [e] at bad
    exact bad ⟨fun _ => u, fun _ => v, rfl,rfl,fun _ _ => ⟨h,hlt⟩,fun i j a b => by omega⟩
  let col := fun u v => (⟨rank u v - 1, by have := upper u v; omega⟩ : Fin 32)
  let ordered := fun u v => if σ u < σ v then col u v else col v u
  have symm (u v) : ordered u v = ordered v u := by
    rcases lt_trichotomy (σ u) (σ v) with a | a | a
    · simp [ordered,a,not_lt.mpr a.le]
    · rw [σ.injective a]
    · simp [ordered,a,not_lt.mpr a.le]
  refine ⟨Sym2.lift ⟨ordered,symm⟩,?_⟩
  intro u v x y huv hxy ux xy yv eq
  have uv := lt_trans ux (lt_trans xy yv)
  change ordered u v = ordered x y at eq
  simp only [ordered, if_pos uv, if_pos xy] at eq
  have pc := pos u v huv uv
  have qc := pos x y hxy xy
  have ce : rank u v - 1 = rank x y - 1 := congrArg Fin.val eq
  have hi : rank u v - 1 < rank x y := by omega
  have inner : chain G σ x y (rank u v - 1) :=
    Classical.byContradiction (Nat.find_min (stops x y) hi)
  have outer := push G σ huv ux yv inner
  rw [Nat.sub_add_cancel pc] at outer
  exact Nat.find_spec (stops u v) outer
