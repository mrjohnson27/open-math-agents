import OMAStatements.S_mo_126672

-- Problem: Shared stock dimensions for rectangular cutting (mo-126672)
-- Credit: @Sprengmeister-dev

namespace MaterialCut
open OMA.S_mo_126672
open scoped BigOperators

/-- For each left endpoint, maximize the total length of a subset of earlier
intervals, subject to the original coordinate as a budget. Appending the
current interval preserves admissibility at every later separated interval. -/
private theorem compressAxis {I : Type*} [Fintype I] (x w : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 < w i) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ x i) ∧
      (∀ i, ∃ s : Finset I, u i = ∑ k ∈ s, w k) ∧
      (∀ i, ∃ s : Finset I, u i + w i = ∑ k ∈ s, w k) ∧
      (∀ i j, x i + w i ≤ x j → u i + w i ≤ u j) := by
  classical
  let length := fun s : Finset I => ∑ k ∈ s, w k
  let valid := fun (i : I) (s : Finset I) =>
    length s ≤ x i ∧ ∀ k ∈ s, x k + w k ≤ x i
  let family := fun i => (Finset.univ : Finset I).powerset.filter (valid i)
  have mem_family (i : I) (s : Finset I) : s ∈ family i ↔ valid i s := by
    simp [family]
  have empty_valid (i : I) : valid i ∅ := by
    simp [valid, length, hx i]
  have exists_best (i : I) := Finset.exists_max_image (family i) length
    ⟨∅, (mem_family i ∅).2 (empty_valid i)⟩
  let best := fun i => (exists_best i).choose
  have good (i : I) : valid i (best i) :=
    (mem_family i _).1 (exists_best i).choose_spec.1
  have maximal (i : I) (s : Finset I) (hs : valid i s) : length s ≤ length (best i) :=
    (exists_best i).choose_spec.2 s ((mem_family i s).2 hs)
  have fresh (i : I) : i ∉ best i := by
    intro hi
    have h := (good i).2 i hi
    exact (not_lt_of_ge h) (lt_add_of_pos_right _ (hw i))
  have append_length (i : I) :
      length (insert i (best i)) = length (best i) + w i := by
    simp [length, Finset.sum_insert (fresh i), add_comm]
  refine ⟨fun i => length (best i), ?_, fun i => (good i).1,
    fun i => ⟨best i, rfl⟩, fun i => ⟨insert i (best i), (append_length i).symm⟩, ?_⟩
  · intro i
    have h := maximal i ∅ (empty_valid i)
    simpa [length] using h
  · intro i j hij
    rw [← append_length]
    apply maximal
    constructor
    · rw [append_length]
      exact (add_le_add (good i).1 (le_refl (w i))).trans hij
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hij
      · exact ((good i).2 k hk).trans ((le_add_of_nonneg_right (hw i).le).trans hij)

/-- The largest grid value below the old dimension dominates all compressed
edges that fit within that dimension. The lower bound also covers unused types. -/
private theorem gridFloor (G : Finset ℝ) (lo old : ℝ) (h : lo ≤ old) :
    ∃ a ∈ insert lo G, lo ≤ a ∧ a ≤ old ∧ ∀ z ∈ G, z ≤ old → z ≤ a := by
  classical
  let s := (insert lo G).filter (· ≤ old)
  have hlo : lo ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., h⟩
  have hne : s.Nonempty := ⟨lo, hlo⟩
  have ha := Finset.mem_filter.mp (s.max'_mem hne)
  refine ⟨s.max' hne, ha.1, s.le_max' lo hlo, ha.2, ?_⟩
  intro z hz hzle
  exact s.le_max' z (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz, hzle⟩)

private theorem gridOfSum {I : Type*} [Fintype I] (w : I → ℝ) {z : ℝ}
    (hz : ∃ s : Finset I, z = ∑ k ∈ s, w k) : z ∈ subsetSums w := by
  classical
  obtain ⟨s, rfl⟩ := hz
  exact Finset.mem_image.mpr ⟨s, Finset.mem_powerset.mpr (Finset.subset_univ _), rfl⟩

end MaterialCut

private lemma both {A B : Prop} (a : A) (b : A → B) : A ∧ B := ⟨a,b a⟩

open MaterialCut OMA.S_mo_126672 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_126672.main := by
  intro I S T _ _ sheet kind w h minW maxW minH maxH hw hh
  classical
  refine both ?_ ?_
  · intro p hp
    obtain ⟨bounds, fits, sep⟩ := hp
    obtain ⟨x, hx0, hxl, hxg, hxe, hxs⟩ := compressAxis p.x w (fun i => (fits i).1) hw
    obtain ⟨y, hy0, hyl, hyg, hye, hys⟩ := compressAxis p.y h (fun i => (fits i).2.1) hh
    choose W hWg hWlo hWle hWedge using
      fun t => gridFloor (subsetSums w) (minW t) (p.width t) (bounds t).1
    choose H hHg hHlo hHle hHedge using
      fun t => gridFloor (subsetSums h) (minH t) (p.height t) (bounds t).2.2.1
    refine ⟨⟨x, y, W, H⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact fun t => ⟨hWlo t, (hWle t).trans (bounds t).2.1, hHlo t,
        (hHle t).trans (bounds t).2.2.2⟩
    · intro i
      exact ⟨hx0 i, hy0 i,
        hWedge _ _ (gridOfSum w (hxe i)) ((add_le_add (hxl i) le_rfl).trans (fits i).2.2.1),
        hHedge _ _ (gridOfSum h (hye i)) ((add_le_add (hyl i) le_rfl).trans (fits i).2.2.2)⟩
    · intro i j hne hs
      rcases sep i j hne hs with h1 | h2 | h3 | h4
      · exact Or.inl (hxs _ _ h1)
      · exact Or.inr (Or.inl (hxs _ _ h2))
      · exact Or.inr (Or.inr (Or.inl (hys _ _ h3)))
      · exact Or.inr (Or.inr (Or.inr (hys _ _ h4)))
    · exact fun i => ⟨gridOfSum w (hxg i), gridOfSum h (hyg i)⟩
    · exact fun t => ⟨hWg t, hHg t⟩
    · exact fun i => ⟨hxl i, hyl i⟩
    · exact fun t => ⟨hWle t, hHle t⟩


  · rintro compress cost mono ⟨p,hp⟩
    -- Only the two dimension vectors affect the objective.
    let P := {c | ∃ q : Packing I T, Feasible sheet kind w h minW maxW minH maxH q ∧
      OnGrid w h minW minH q ∧ cost q.width q.height = c}
    let D := ((t : T) → ↥(insert (minW t) (subsetSums w))) ×
      ((t : T) → ↥(insert (minH t) (subsetSums h)))
    let C := (Finset.univ.image (fun d : D => cost (fun t => (d.1 t).val)
      (fun t => (d.2 t).val))).filter (· ∈ P)
    have mem (q : Packing I T) (hq : Feasible sheet kind w h minW maxW minH maxH q)
        (hg : OnGrid w h minW minH q) : cost q.width q.height ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨⟨fun t => ⟨q.width t,(hg.2 t).1⟩,fun t => ⟨q.height t,(hg.2 t).2⟩⟩,Finset.mem_univ _,rfl⟩,
        q,hq,hg,rfl⟩
    obtain ⟨q,hq,hg,_⟩ := compress p hp
    obtain ⟨m,hm,hl⟩ := C.exists_min_image id ⟨_,mem q hq hg⟩
    obtain ⟨r,hr,rg,rfl⟩ := (Finset.mem_filter.mp hm).2
    refine ⟨r,hr,rg,?_⟩
    intro z hz
    obtain ⟨y,hy,yg,_,hs⟩ := compress z hz
    exact (hl _ (mem y hy yg)).trans (mono _ _ _ _ (fun t => (hs t).1) (fun t => (hs t).2))
