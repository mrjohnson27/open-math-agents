import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R3_H1_R1

-- Step opg-decomposing-a-connected-graph-into-paths.R3.H1.R1.H1: Gallai path decomposition for connected Eulerian graphs on 3 <= n <= 10 vertices
-- Credit: @PythonProgrammer77
-- Source: Reuses HajosJ (Granville-Moisiadis Delta <= 4 cycle decomposition) from main proofs/opg-decomposing-an-eulerian-graph-into-cycles.R1.H1.lean (Apache-2.0, adapted from PR #188847 by @irreg).
-- Source: Reuses GallaiLovaszR2H2R1H1 (Lovasz 1968 path-and-cycle decomposition theorem) from main proofs/opg-decomposing-a-connected-graph-into-paths.R2.H2.R1.H1.lean (by Xavier Butler).

namespace HajosJ

open Finset

variable {V : Type} [DecidableEq V]

/-- cycle edge sets, walks taken in the complete graph -/
def IsCyc (S : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (c : (⊤ : SimpleGraph V).Walk v v), c.IsCycle ∧ c.edges.toFinset = S

/-- open a cycle at one of its edges -/
lemma cyc_open {S : Finset (Sym2 V)} (hS : IsCyc S) {x y : V} (hxy : s(x, y) ∈ S) :
    ∃ p : (⊤ : SimpleGraph V).Walk y x, p.IsPath ∧ s(x, y) ∉ p.edges ∧
      p.edges.toFinset = S.erase s(x, y) := by
  obtain ⟨v, c, hc, rfl⟩ := hS
  have hxe : s(x, y) ∈ c.edges := by simpa using hxy
  have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges hxe
  set c1 := c.rotate x hx with hc1
  have hc1c : c1.IsCycle := hc.rotate hx
  have he1 : c1.edges.toFinset = c.edges.toFinset := by
    ext e; simp only [List.mem_toFinset]
    exact (c.rotate_edges x hx).mem_iff
  have hxe1 : s(x, y) ∈ c1.edges := by
    rw [← List.mem_toFinset, he1, List.mem_toFinset]; exact hxe
  -- get a cycle at x whose second vertex is y with the same edges
  obtain ⟨c2, hc2, hsnd, he2⟩ : ∃ c2 : (⊤ : SimpleGraph V).Walk x x, c2.IsCycle ∧ c2.snd = y ∧
      c2.edges.toFinset = c1.edges.toFinset := by
    have hadj : c1.toSubgraph.Adj x y := by
      rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]; exact hxe1
    have : y ∈ c1.toSubgraph.neighborSet x := hadj
    rw [hc1c.neighborSet_toSubgraph_endpoint] at this
    rcases this with hl | hr
    · exact ⟨c1, hc1c, hl.symm, rfl⟩
    · refine ⟨c1.reverse, hc1c.reverse, ?_, ?_⟩
      · rw [Set.mem_singleton_iff] at hr
        rw [hr, SimpleGraph.Walk.penultimate, ← SimpleGraph.Walk.getVert_reverse]
      · ext e; simp
  cases c2 with
  | nil => exact absurd hc2 SimpleGraph.Walk.not_isCycle_nil
  | cons h p =>
    rename_i z
    have hz : z = y := by simpa using hsnd
    subst hz
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc2
    refine ⟨p, hc2.1, hc2.2, ?_⟩
    rw [← he1, ← he2]
    simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons]
    rw [Finset.erase_insert (by simpa using hc2.2)]


lemma top_ne_of_mem_edges {u v x y : V} {p : (⊤ : SimpleGraph V).Walk u v}
    (h : s(x, y) ∈ p.edges) : x ≠ y := by
  have := p.edges_subset_edgeSet h
  simpa using this

/-- close a path into a cycle -/
lemma cyc_close {x y : V} (p : (⊤ : SimpleGraph V).Walk y x) (hp : p.IsPath)
    (hne : x ≠ y) (hxy : s(x, y) ∉ p.edges) :
    IsCyc (insert s(x, y) p.edges.toFinset) := by
  have hadj : (⊤ : SimpleGraph V).Adj x y := by simpa using hne
  refine ⟨x, SimpleGraph.Walk.cons hadj p, ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]; exact ⟨hp, hxy⟩
  · simp

lemma cyc_ne_of_mem {S : Finset (Sym2 V)} (hS : IsCyc S) {x y : V} (h : s(x, y) ∈ S) : x ≠ y := by
  obtain ⟨v, c, _, rfl⟩ := hS
  exact top_ne_of_mem_edges (by simpa using h)

/-- subdivide the edge xy of a cycle by a vertex w not on the cycle -/
lemma cyc_subdivide {S : Finset (Sym2 V)} (hS : IsCyc S) {x y w : V} (hxy : s(x, y) ∈ S)
    (hw : ∀ e ∈ S, w ∉ e) :
    IsCyc (insert s(x, w) (insert s(w, y) (S.erase s(x, y)))) := by
  obtain ⟨p, hp, hxyp, hpe⟩ := cyc_open hS hxy
  have hxy' : x ≠ y := cyc_ne_of_mem hS hxy
  have hwx : w ≠ x := fun h => hw _ hxy (by simp [h])
  have hwy : w ≠ y := fun h => hw _ hxy (by simp [h])
  have hwp : w ∉ p.support := by
    intro hmem
    have hnil : ¬ p.Nil := by
      intro hn; exact hxy' (hn.eq).symm
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil] at hmem
    obtain ⟨e, he, hwe⟩ := hmem
    have : e ∈ S.erase s(x, y) := by rw [← hpe]; simpa using he
    exact hw e (Finset.mem_of_mem_erase this) hwe
  have hadj : (⊤ : SimpleGraph V).Adj w y := by simpa using hwy
  set q := SimpleGraph.Walk.cons hadj p with hq
  have hqp : q.IsPath := by rw [hq, SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hp, hwp⟩
  have hxwq : s(x, w) ∉ q.edges := by
    rw [hq, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (h | h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwx h1.symm
      · exact hxy' h1
    · exact hwp (p.snd_mem_support_of_mem_edges h)
  have := cyc_close q hqp hwx.symm hxwq
  convert this using 1
  rw [hq, SimpleGraph.Walk.edges_cons, List.toFinset_cons, ← hpe]


/-- contract the path x-w-y of a cycle to an edge xy -/
lemma cyc_contract {S : Finset (Sym2 V)} (hS : IsCyc S) {x y w : V} (hxw : s(x, w) ∈ S)
    (hwy : s(w, y) ∈ S) (hxy : x ≠ y) (hxyS : s(x, y) ∉ S) :
    IsCyc (insert s(x, y) ((S.erase s(x, w)).erase s(w, y))) ∧
      ∀ e ∈ insert s(x, y) ((S.erase s(x, w)).erase s(w, y)), w ∉ e := by
  obtain ⟨p, hp, hxwp, hpe⟩ := cyc_open hS hxw
  have hwx : w ≠ x := (cyc_ne_of_mem hS hxw).symm
  have hwy' : w ≠ y := cyc_ne_of_mem hS hwy
  have hne : s(w, y) ≠ s(x, w) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hwx h1
    · exact hxy h2.symm
  have hwyp : s(w, y) ∈ p.edges := by
    rw [← List.mem_toFinset, hpe]; exact Finset.mem_erase.mpr ⟨hne, hwy⟩
  cases p with
  | nil => exact absurd rfl hwx
  | cons h q =>
    rename_i z
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hz : y = z := by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hwyp
      rcases hwyp with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, h2⟩ | ⟨_, h3⟩
        · exact h2
        · exact (hwy' h3.symm).elim
      · exact (hp.2 (q.fst_mem_support_of_mem_edges h1)).elim
    subst hz
    have hqS : ∀ e ∈ q.edges, e ∈ S := by
      intro e he
      have : e ∈ S.erase s(x, w) := by rw [← hpe]; simp [he]
      exact Finset.mem_of_mem_erase this
    have hxyq : s(x, y) ∉ q.edges := fun h => hxyS (hqS _ h)
    have hqe : q.edges.toFinset = (S.erase s(x, w)).erase s(w, y) := by
      rw [← hpe, SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.erase_insert]
      intro h; exact hp.2 (q.fst_mem_support_of_mem_edges (by simpa using h))
    refine ⟨?_, ?_⟩
    · rw [← hqe]; exact cyc_close q hp.1 hxy hxyq
    · intro e he hwe
      rw [← hqe, Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [Sym2.mem_iff] at hwe
        rcases hwe with h1 | h1
        · exact hwx h1
        · exact hwy' h1
      · have hnil : ¬ q.Nil := by intro hn; exact hxy hn.eq.symm
        exact hp.2 ((SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mpr
          ⟨e, by simpa using he, hwe⟩)

variable [Fintype V]

/-- neighbours of v in an edge set -/
def nbrs (E : Finset (Sym2 V)) (v : V) : Finset V := univ.filter (fun w => s(v, w) ∈ E)

@[simp] lemma mem_nbrs {E : Finset (Sym2 V)} {v w : V} : w ∈ nbrs E v ↔ s(v, w) ∈ E := by
  simp [nbrs]

lemma cyc_deg {S : Finset (Sym2 V)} (hS : IsCyc S) (v : V) :
    (nbrs S v).card = 0 ∨ (nbrs S v).card = 2 := by
  obtain ⟨u, c, hc, rfl⟩ := hS
  by_cases hv : v ∈ c.support
  · right
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hv
    have hset : (c.toSubgraph.neighborSet v) = ((nbrs c.edges.toFinset v : Finset V) : Set V) := by
      ext w
      simp [SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
    rw [hset, Set.ncard_coe_finset] at h2
    exact h2
  · left
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_nbrs, List.mem_toFinset] at hw
    exact hv (c.fst_mem_support_of_mem_edges hw)


lemma cyc_nonempty {S : Finset (Sym2 V)} (hS : IsCyc S) : S.Nonempty := by
  obtain ⟨u, c, hc, rfl⟩ := hS
  cases c with
  | nil => exact absurd hc SimpleGraph.Walk.not_isCycle_nil
  | cons h p => simp

/-- D is a decomposition of E into cycles -/
def IsDecomp (D : Finset (Finset (Sym2 V))) (E : Finset (Sym2 V)) : Prop :=
  (∀ S ∈ D, IsCyc S) ∧ (∀ S ∈ D, ∀ T ∈ D, S ≠ T → Disjoint S T) ∧ D.sup id = E

lemma decomp_mem {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {e : Sym2 V} : e ∈ E ↔ ∃ S ∈ D, e ∈ S := by
  rw [← hD.2.2, Finset.mem_sup]; simp

lemma decomp_subset {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {S : Finset (Sym2 V)} (hS : S ∈ D) : S ⊆ E := by
  intro e he; exact (decomp_mem hD).mpr ⟨S, hS, he⟩

lemma decomp_empty : IsDecomp (∅ : Finset (Finset (Sym2 V))) ∅ := by
  refine ⟨by simp, by simp, by simp⟩

lemma decomp_single {S : Finset (Sym2 V)} (hS : IsCyc S) : IsDecomp {S} S := by
  refine ⟨by simpa using hS, by simp, by simp⟩

lemma decomp_union {D1 D2 : Finset (Finset (Sym2 V))} {E1 E2 : Finset (Sym2 V)}
    (h1 : IsDecomp D1 E1) (h2 : IsDecomp D2 E2) (hE : Disjoint E1 E2) :
    IsDecomp (D1 ∪ D2) (E1 ∪ E2) ∧ (D1 ∪ D2).card = D1.card + D2.card := by
  have hDD : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨e, he⟩ := cyc_nonempty (h1.1 S hS1)
    exact Finset.disjoint_left.mp hE (decomp_subset h1 hS1 he) (decomp_subset h2 hS2 he)
  refine ⟨⟨?_, ?_, ?_⟩, Finset.card_union_of_disjoint hDD⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with h | h
    · exact h1.1 S h
    · exact h2.1 S h
  · intro S hS T hT hST
    rcases Finset.mem_union.mp hS with hS' | hS' <;> rcases Finset.mem_union.mp hT with hT' | hT'
    · exact h1.2.1 S hS' T hT' hST
    · exact hE.mono (decomp_subset h1 hS') (decomp_subset h2 hT')
    · exact hE.symm.mono (decomp_subset h2 hS') (decomp_subset h1 hT')
    · exact h2.2.1 S hS' T hT' hST
  · rw [Finset.sup_union, h1.2.2, h2.2.2]; rfl

/-- remove a subfamily -/
lemma decomp_sdiff {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    (A : Finset (Finset (Sym2 V))) (hA : A ⊆ D) :
    IsDecomp (D \ A) (E \ A.sup id) := by
  refine ⟨fun S hS => hD.1 S (Finset.mem_sdiff.mp hS).1,
    fun S hS T hT hST => hD.2.1 S (Finset.mem_sdiff.mp hS).1 T (Finset.mem_sdiff.mp hT).1 hST, ?_⟩
  ext e
  simp only [Finset.mem_sup, Finset.mem_sdiff, id]
  constructor
  · rintro ⟨S, ⟨hSD, hSA⟩, heS⟩
    refine ⟨(decomp_mem hD).mpr ⟨S, hSD, heS⟩, ?_⟩
    rintro ⟨T, hTA, heT⟩
    have hST : S ≠ T := fun h => hSA (h ▸ hTA)
    exact Finset.disjoint_left.mp (hD.2.1 S hSD T (hA hTA) hST) heS heT
  · rintro ⟨heE, hnot⟩
    obtain ⟨S, hSD, heS⟩ := (decomp_mem hD).mp heE
    refine ⟨S, ⟨hSD, fun hSA => hnot ⟨S, hSA, heS⟩⟩, heS⟩

/-- replace a subfamily A of D by a decomposition B of a set disjoint from the rest -/
lemma decomp_replace {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    (A : Finset (Finset (Sym2 V))) (hA : A ⊆ D) (B : Finset (Finset (Sym2 V))) (F : Finset (Sym2 V))
    (hB : IsDecomp B F) (hF : Disjoint (E \ A.sup id) F) :
    IsDecomp ((D \ A) ∪ B) ((E \ A.sup id) ∪ F) ∧
      ((D \ A) ∪ B).card = D.card - A.card + B.card := by
  obtain ⟨h1, h2⟩ := decomp_union (decomp_sdiff hD A hA) hB hF
  refine ⟨h1, ?_⟩
  rw [h2, Finset.card_sdiff_of_subset hA]

lemma decomp_exists_mem {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {e : Sym2 V} (he : e ∈ E) : ∃ S ∈ D, e ∈ S := (decomp_mem hD).mp he

lemma decomp_unique {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hD : IsDecomp D E)
    {e : Sym2 V} {S T : Finset (Sym2 V)} (hS : S ∈ D) (hT : T ∈ D) (heS : e ∈ S) (heT : e ∈ T) :
    S = T := by
  by_contra h
  exact Finset.disjoint_left.mp (hD.2.1 S hS T hT h) heS heT


/-- a cycle containing a triangle is that triangle -/
lemma cyc_triangle {S : Finset (Sym2 V)} (hS : IsCyc S) {a b c : V} (hab : s(a, b) ∈ S)
    (hbc : s(b, c) ∈ S) (hca : s(c, a) ∈ S) {e : Sym2 V} (he : e ∈ S) :
    e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a) := by
  have hab' : a ≠ b := cyc_ne_of_mem hS hab
  have hbc' : b ≠ c := cyc_ne_of_mem hS hbc
  have hca' : c ≠ a := cyc_ne_of_mem hS hca
  obtain ⟨p, hp, habp, hpe⟩ := cyc_open hS hab
  have hmem : ∀ f, f ∈ S → f ≠ s(a, b) → f ∈ p.edges := by
    intro f hf hne
    rw [← List.mem_toFinset, hpe]; exact Finset.mem_erase.mpr ⟨hne, hf⟩
  have hbcp := hmem _ hbc (by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab' h1.symm
    · exact hca' h2)
  have hcap := hmem _ hca (by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hca' h1
    · exact hbc' h1.symm)
  cases p with
  | nil => exact absurd rfl hab'
  | cons h q =>
    rename_i z
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hz : c = z := by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hbcp
      rcases hbcp with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, h2⟩ | ⟨_, h3⟩
        · exact h2
        · exact (hbc' h3.symm).elim
      · exact (hp.2 (q.fst_mem_support_of_mem_edges h1)).elim
    subst hz
    have hcaq : s(c, a) ∈ q.edges := by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hcap
      rcases hcap with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h2, _⟩ | ⟨_, h2⟩
        · exact (hbc' h2.symm).elim
        · exact (hab' h2).elim
      · exact h1
    have hq := hp.1
    cases q with
    | nil => exact absurd rfl hca'
    | cons h' r =>
      rename_i z'
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq
      have hz' : a = z' := by
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hcaq
        rcases hcaq with h1 | h1
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, h2⟩ | ⟨_, h3⟩
          · exact h2
          · exact (hca' h3.symm).elim
        · exact (hq.2 (r.fst_mem_support_of_mem_edges h1)).elim
      subst hz'
      have hr : r = SimpleGraph.Walk.nil := SimpleGraph.Walk.isPath_iff_eq_nil.mp hq.1
      subst hr
      by_cases h0 : e = s(a, b)
      · exact Or.inl h0
      · have : e ∈ S.erase s(a, b) := Finset.mem_erase.mpr ⟨h0, he⟩
        rw [← hpe] at this
        simp at this
        rcases this with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)


/-- split off the pair vx, vy at v, replacing it by xy -/
def SO (E : Finset (Sym2 V)) (v x y : V) : Finset (Sym2 V) :=
  insert s(x, y) ((E.erase s(v, x)).erase s(v, y))

lemma mem_SO {E : Finset (Sym2 V)} {v x y : V} {e : Sym2 V} :
    e ∈ SO E v x y ↔ e = s(x, y) ∨ (e ≠ s(v, y) ∧ e ≠ s(v, x) ∧ e ∈ E) := by
  simp [SO]

/-- lift through the split-off when v carries no edge of the smaller set -/
lemma lift_SO_iso {E : Finset (Sym2 V)} {v x y : V} (hvx : s(v, x) ∈ E) (hvy : s(v, y) ∈ E)
    (hxyE : s(x, y) ∉ E) (hvxne : v ≠ x) (hvyne : v ≠ y)
    (hiso : ∀ e ∈ SO E v x y, v ∉ e)
    {D' : Finset (Finset (Sym2 V))} (hD' : IsDecomp D' (SO E v x y)) :
    ∃ D, IsDecomp D E ∧ D.card = D'.card := by
  have hxyE' : s(x, y) ∈ SO E v x y := by simp [SO]
  obtain ⟨S0, hS0, hxyS0⟩ := decomp_exists_mem hD' hxyE'
  have hS0E := decomp_subset hD' hS0
  have hvS0 : ∀ e ∈ S0, v ∉ e := fun e he => hiso e (hS0E he)
  have hS0' := cyc_subdivide (hD'.1 S0 hS0) hxyS0 hvS0
  set T := insert s(x, v) (insert s(v, y) (S0.erase s(x, y))) with hT
  have hxv : s(x, v) = s(v, x) := Sym2.eq_swap
  have hdisj : Disjoint (SO E v x y \ ({S0} : Finset (Finset (Sym2 V))).sup id) T := by
    rw [Finset.disjoint_left]
    intro e he heT
    simp only [Finset.sup_singleton, id, Finset.mem_sdiff] at he
    rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase] at heT
    rcases heT with rfl | rfl | ⟨_, h⟩
    · exact hiso _ he.1 (by simp)
    · exact hiso _ he.1 (by simp)
    · exact he.2 h
  obtain ⟨h1, h2⟩ := decomp_replace hD' {S0} (by simpa using hS0) {T} T (decomp_single hS0') hdisj
  refine ⟨D' \ {S0} ∪ {T}, ?_, ?_⟩
  · convert h1 using 1
    ext e
    simp only [Finset.sup_singleton, id, Finset.mem_union, Finset.mem_sdiff, hT,
      Finset.mem_insert, Finset.mem_erase, mem_SO]
    constructor
    · intro he
      by_cases h1 : e = s(v, x)
      · right; left; rw [h1, hxv]
      by_cases h2 : e = s(v, y)
      · right; right; left; exact h2
      by_cases h3 : e ∈ S0
      · right; right; right; exact ⟨fun h => hxyE (h ▸ he), h3⟩
      · left; exact ⟨Or.inr ⟨h2, h1, he⟩, h3⟩
    · rintro (⟨h | ⟨_, _, h⟩, hn⟩ | h | h | ⟨hne, h⟩)
      · exact absurd (h ▸ hxyS0) hn
      · exact h
      · rw [h, hxv]; exact hvx
      · rw [h]; exact hvy
      · rcases (mem_SO.mp (hS0E h)) with h' | ⟨_, _, h'⟩
        · exact absurd h' hne
        · exact h'
  · have := Finset.card_pos.mpr ⟨S0, hS0⟩
    rw [h2]; simp; omega


lemma decomp_pair {A B : Finset (Sym2 V)} (hA : IsCyc A) (hB : IsCyc B) (hAB : Disjoint A B) :
    IsDecomp {A, B} (A ∪ B) ∧ ({A, B} : Finset (Finset (Sym2 V))).card = 2 := by
  have hne : A ≠ B := by
    intro h; subst h
    obtain ⟨e, he⟩ := cyc_nonempty hA
    exact Finset.disjoint_left.mp hAB he he
  obtain ⟨h1, h2⟩ := decomp_union (decomp_single hA) (decomp_single hB) hAB
  have : ({A} : Finset (Finset (Sym2 V))) ∪ {B} = {A, B} := by ext; simp
  rw [this] at h1 h2
  exact ⟨h1, by simpa using h2⟩

/-- lift through the split-off, Granville-Moisiadis swap case -/
lemma lift_SO_swap {E : Finset (Sym2 V)} {v x y x1 x2 : V} (hvx : s(v, x) ∈ E)
    (hvy : s(v, y) ∈ E) (hxyE : s(x, y) ∉ E) (hvxne : v ≠ x) (hvyne : v ≠ y)
    (hx1 : v ≠ x1) (hx2 : v ≠ x2) (hx12 : x1 ≠ x2) (hx12E : s(x1, x2) ∈ E)
    (hxx1 : x ≠ x1) (hxx2 : x ≠ x2) (hyx1 : y ≠ x1) (hyx2 : y ≠ x2)
    (hv1 : s(v, x1) ∈ E) (hv2 : s(v, x2) ∈ E)
    (hvE : ∀ e ∈ SO E v x y, v ∈ e → e = s(v, x1) ∨ e = s(v, x2))
    {D' : Finset (Finset (Sym2 V))} (hD' : IsDecomp D' (SO E v x y)) :
    ∃ D, IsDecomp D E ∧ D.card = D'.card := by
  have hxyE' : s(x, y) ∈ SO E v x y := by simp [SO]
  have hne_vx1 : s(v, x1) ≠ s(v, x) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxx1 h.symm
    · exact hvxne h
  have hne_vx2 : s(v, x2) ≠ s(v, x) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxx2 h.symm
    · exact hvxne h
  have hne_vy1 : s(v, x1) ≠ s(v, y) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hyx1 h.symm
    · exact hvyne h
  have hne_vy2 : s(v, x2) ≠ s(v, y) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hyx2 h.symm
    · exact hvyne h
  have hv1' : s(v, x1) ∈ SO E v x y := mem_SO.mpr (Or.inr ⟨hne_vy1, hne_vx1, hv1⟩)
  have hv2' : s(v, x2) ∈ SO E v x y := mem_SO.mpr (Or.inr ⟨hne_vy2, hne_vx2, hv2⟩)
  have hx12ne_xy : s(x1, x2) ≠ s(x, y) := fun h => hxyE (h ▸ hx12E)
  have hx12' : s(x1, x2) ∈ SO E v x y := by
    refine mem_SO.mpr (Or.inr ⟨?_, ?_, hx12E⟩)
    · intro h; have : v ∈ s(x1, x2) := h ▸ Sym2.mem_mk_left v y
      rw [Sym2.mem_iff] at this; rcases this with h | h
      · exact hx1 h
      · exact hx2 h
    · intro h; have : v ∈ s(x1, x2) := h ▸ Sym2.mem_mk_left v x
      rw [Sym2.mem_iff] at this; rcases this with h | h
      · exact hx1 h
      · exact hx2 h
  obtain ⟨S0, hS0, hxyS0⟩ := decomp_exists_mem hD' hxyE'
  have hS0E := decomp_subset hD' hS0
  have hS0c := hD'.1 S0 hS0
  by_cases hvS0 : ∀ e ∈ S0, v ∉ e
  · -- same as the isolated case
    have hS0' := cyc_subdivide hS0c hxyS0 hvS0
    set T := insert s(x, v) (insert s(v, y) (S0.erase s(x, y))) with hT
    have hxv : s(x, v) = s(v, x) := Sym2.eq_swap
    have hxvSO : s(x, v) ∉ SO E v x y := by
      rw [hxv]; intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vx1 h'.symm
      · exact hne_vx2 h'.symm
    have hvySO : s(v, y) ∉ SO E v x y := by
      intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vy1 h'.symm
      · exact hne_vy2 h'.symm
    have hdisj : Disjoint (SO E v x y \ ({S0} : Finset (Finset (Sym2 V))).sup id) T := by
      rw [Finset.disjoint_left]
      intro e he heT
      simp only [Finset.sup_singleton, id, Finset.mem_sdiff] at he
      rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase] at heT
      rcases heT with rfl | rfl | ⟨_, h⟩
      · exact hxvSO he.1
      · exact hvySO he.1
      · exact he.2 h
    obtain ⟨h1, h2⟩ := decomp_replace hD' {S0} (by simpa using hS0) {T} T (decomp_single hS0') hdisj
    refine ⟨D' \ {S0} ∪ {T}, ?_, ?_⟩
    · convert h1 using 1
      ext e
      simp only [Finset.sup_singleton, id, Finset.mem_union, Finset.mem_sdiff, hT,
        Finset.mem_insert, Finset.mem_erase, mem_SO]
      constructor
      · intro he
        by_cases h1 : e = s(v, x)
        · right; left; rw [h1, hxv]
        by_cases h2 : e = s(v, y)
        · right; right; left; exact h2
        by_cases h3 : e ∈ S0
        · right; right; right; exact ⟨fun h => hxyE (h ▸ he), h3⟩
        · left; exact ⟨Or.inr ⟨h2, h1, he⟩, h3⟩
      · rintro (⟨h | ⟨_, _, h⟩, hn⟩ | h | h | ⟨hne, h⟩)
        · exact absurd (h ▸ hxyS0) hn
        · exact h
        · rw [h, hxv]; exact hvx
        · rw [h]; exact hvy
        · rcases (mem_SO.mp (hS0E h)) with h' | ⟨_, _, h'⟩
          · exact absurd h' hne
          · exact h'
    · have := Finset.card_pos.mpr ⟨S0, hS0⟩
      rw [h2]; simp; omega
  · push Not at hvS0
    obtain ⟨e0, he0S0, hve0⟩ := hvS0
    -- v has both SO-edges in S0
    have hsub : nbrs S0 v ⊆ {x1, x2} := by
      intro w hw
      rw [mem_nbrs] at hw
      rcases hvE _ (hS0E hw) (Sym2.mem_mk_left _ _) with h | h
      · rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · simp [h]
        · exact absurd h hx1
      · rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · simp [h]
        · exact absurd h hx2
    have hnz : (nbrs S0 v).Nonempty := by
      rcases hvE _ (hS0E he0S0) hve0 with h | h
      · exact ⟨x1, by rw [mem_nbrs]; exact h ▸ he0S0⟩
      · exact ⟨x2, by rw [mem_nbrs]; exact h ▸ he0S0⟩
    have hcard : (nbrs S0 v).card = 2 := by
      rcases cyc_deg hS0c v with h | h
      · exact absurd (Finset.card_pos.mpr hnz) (by omega)
      · exact h
    have heq : nbrs S0 v = {x1, x2} := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard, Finset.card_pair hx12]
    have hv1S0 : s(v, x1) ∈ S0 := by
      have : x1 ∈ nbrs S0 v := by rw [heq]; simp
      simpa using this
    have hv2S0 : s(v, x2) ∈ S0 := by
      have : x2 ∈ nbrs S0 v := by rw [heq]; simp
      simpa using this
    have hv1S0' : s(x1, v) ∈ S0 := by rw [Sym2.eq_swap]; exact hv1S0
    obtain ⟨C2, hC2, hx12C2⟩ := decomp_exists_mem hD' hx12'
    have hC2E := decomp_subset hD' hC2
    have hC2c := hD'.1 C2 hC2
    have hC2ne : C2 ≠ S0 := by
      intro h
      rw [h] at hx12C2
      rcases cyc_triangle hS0c hv1S0 hx12C2 (by rw [Sym2.eq_swap]; exact hv2S0) hxyS0 with
        h' | h' | h'
      · have : v ∈ s(x, y) := h' ▸ Sym2.mem_mk_left v x1
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
      · exact hx12ne_xy h'.symm
      · have : v ∈ s(x, y) := h' ▸ Sym2.mem_mk_right x2 v
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
    have hdisj02 : Disjoint S0 C2 := hD'.2.1 S0 hS0 C2 hC2 hC2ne.symm
    have hx12S0 : s(x1, x2) ∉ S0 := fun h => Finset.disjoint_left.mp hdisj02 h hx12C2
    -- contract S0 at x1 - v - x2
    obtain ⟨hK, hvK⟩ := cyc_contract hS0c (x := x1) (w := v) (y := x2)
      (by rw [Sym2.eq_swap]; exact hv1S0) hv2S0 hx12 hx12S0
    set K := insert s(x1, x2) ((S0.erase s(x1, v)).erase s(v, x2)) with hKdef
    have hxyK : s(x, y) ∈ K := by
      rw [hKdef, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
      right
      refine ⟨?_, ?_, hxyS0⟩
      · intro h; have : v ∈ s(x, y) := h ▸ Sym2.mem_mk_left v x2
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
      · intro h; have : v ∈ s(x, y) := h ▸ Sym2.mem_mk_right x1 v
        rw [Sym2.mem_iff] at this; rcases this with h'' | h''
        · exact hvxne h''
        · exact hvyne h''
    have hK' := cyc_subdivide hK hxyK hvK
    set K' := insert s(x, v) (insert s(v, y) (K.erase s(x, y))) with hK'def
    have hvC2 : ∀ e ∈ C2, v ∉ e := by
      intro e he hve
      rcases hvE _ (hC2E he) hve with h | h
      · exact Finset.disjoint_left.mp hdisj02 hv1S0 (h ▸ he)
      · exact Finset.disjoint_left.mp hdisj02 hv2S0 (h ▸ he)
    have hC3 := cyc_subdivide hC2c hx12C2 hvC2
    set C3 := insert s(x1, v) (insert s(v, x2) (C2.erase s(x1, x2))) with hC3def
    have hxv : s(x, v) = s(v, x) := Sym2.eq_swap
    have hx1v : s(x1, v) = s(v, x1) := Sym2.eq_swap
    have hxvSO : s(x, v) ∉ SO E v x y := by
      rw [hxv]; intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vx1 h'.symm
      · exact hne_vx2 h'.symm
    have hvySO : s(v, y) ∉ SO E v x y := by
      intro h; rcases hvE _ h (Sym2.mem_mk_left _ _) with h' | h'
      · exact hne_vy1 h'.symm
      · exact hne_vy2 h'.symm
    have hxv_ne1 : s(x, v) ≠ s(x1, v) := by
      rw [hxv, hx1v]; exact hne_vx1.symm
    have hxv_ne2 : s(x, v) ≠ s(v, x2) := by
      rw [hxv]; exact hne_vx2.symm
    have hvy_ne1 : s(v, y) ≠ s(x1, v) := by
      rw [hx1v]; exact hne_vy1.symm
    have hvy_ne2 : s(v, y) ≠ s(v, x2) := hne_vy2.symm
    have hdKC : Disjoint K' C3 := by
      rw [Finset.disjoint_left]
      intro e heK heC
      rw [hK'def, hKdef] at heK
      rw [hC3def] at heC
      simp only [Finset.mem_insert, Finset.mem_erase] at heK heC
      rcases heC with rfl | rfl | ⟨hne3, he3⟩
      · rcases heK with h | h | ⟨_, h | ⟨_, h1, _⟩⟩
        · exact hxv_ne1 h.symm
        · exact hvy_ne1 h.symm
        · have h' : v = x2 ∨ (x1 = x2 ∧ v = x1) := by simpa using h
          rcases h' with h' | ⟨_, h'⟩
          · exact hx2 h'
          · exact hx1 h'
        · exact h1 rfl
      · rcases heK with h | h | ⟨_, h | ⟨h1, _, _⟩⟩
        · exact hxv_ne2 h.symm
        · exact hvy_ne2 h.symm
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h4, _⟩ | ⟨h4, _⟩
          · exact hx1 h4
          · exact hx2 h4
        · exact h1 rfl
      · rcases heK with rfl | rfl | ⟨_, h | ⟨_, _, h⟩⟩
        · exact hxvSO (hC2E he3)
        · exact hvySO (hC2E he3)
        · exact hne3 h
        · exact Finset.disjoint_left.mp hdisj02 h he3
    obtain ⟨hB, hBc⟩ := decomp_pair hK' hC3 hdKC
    have hA : ({S0, C2} : Finset (Finset (Sym2 V))) ⊆ D' := by
      intro T hT; simp at hT; rcases hT with rfl | rfl
      · exact hS0
      · exact hC2
    have hAc : ({S0, C2} : Finset (Finset (Sym2 V))).card = 2 := Finset.card_pair hC2ne.symm
    have hsupA : ({S0, C2} : Finset (Finset (Sym2 V))).sup id = S0 ∪ C2 := by simp
    have hdisj : Disjoint (SO E v x y \ ({S0, C2} : Finset (Finset (Sym2 V))).sup id) (K' ∪ C3) := by
      rw [hsupA, Finset.disjoint_left]
      intro e he heF
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at he
      rw [Finset.mem_union, hK'def, hKdef, hC3def] at heF
      simp only [Finset.mem_insert, Finset.mem_erase] at heF
      rcases heF with (rfl | rfl | ⟨_, rfl | ⟨_, _, h⟩⟩) | (rfl | rfl | ⟨_, h⟩)
      · exact hxvSO he.1
      · exact hvySO he.1
      · exact he.2.2 hx12C2
      · exact he.2.1 h
      · exact he.2.1 hv1S0' |>.elim
      · exact he.2.1 hv2S0
      · exact he.2.2 h
    obtain ⟨h1, h2⟩ := decomp_replace hD' {S0, C2} hA {K', C3} (K' ∪ C3) hB hdisj
    refine ⟨D' \ {S0, C2} ∪ {K', C3}, ?_, ?_⟩
    · convert h1 using 1
      rw [hsupA]
      ext e
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, hK'def, hKdef, hC3def]
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro he
        by_cases ha : e = s(v, x)
        · right; left; left; rw [ha, hxv]
        by_cases hb : e = s(v, y)
        · right; left; right; left; exact hb
        have heSO : e ∈ SO E v x y := mem_SO.mpr (Or.inr ⟨hb, ha, he⟩)
        have hexy : e ≠ s(x, y) := fun h => hxyE (h ▸ he)
        by_cases hc : e ∈ S0
        · by_cases hd : e = s(x1, v)
          · right; right; left; exact hd
          by_cases hf : e = s(v, x2)
          · right; right; right; left; exact hf
          · right; left; right; right; exact ⟨hexy, Or.inr ⟨hf, hd, hc⟩⟩
        by_cases hg : e ∈ C2
        · by_cases hh : e = s(x1, x2)
          · right; left; right; right; exact ⟨hexy, Or.inl hh⟩
          · right; right; right; right; exact ⟨hh, hg⟩
        · left; exact ⟨heSO, fun h => h.elim hc hg⟩
      · have hSOE : ∀ f, f ∈ SO E v x y → f ≠ s(x, y) → f ∈ E := by
          intro f hf hne
          rcases mem_SO.mp hf with h | ⟨_, _, h⟩
          · exact absurd h hne
          · exact h
        have hxyC2 : s(x, y) ∉ C2 := fun h => Finset.disjoint_left.mp hdisj02 hxyS0 h
        rintro (⟨heSO, hn⟩ | (h | h | ⟨hne, h | ⟨_, _, h⟩⟩) | (h | h | ⟨_, h⟩))
        · exact hSOE e heSO (fun h => hn (Or.inl (h ▸ hxyS0)))
        · rw [h, hxv]; exact hvx
        · rw [h]; exact hvy
        · rw [h]; exact hx12E
        · exact hSOE e (hS0E h) hne
        · rw [h, hx1v]; exact hv1
        · rw [h]; exact hv2
        · exact hSOE e (hC2E h) (fun h' => hxyC2 (h' ▸ h))
    · rw [h2, hAc, hBc]
      have : 2 ≤ D'.card := hAc ▸ Finset.card_le_card hA
      omega


/-! ## degrees, support, goodness -/

lemma nbrs_SO_other {E : Finset (Sym2 V)} {v x y w : V} (hwv : w ≠ v) (hwx : w ≠ x) (hwy : w ≠ y) :
    nbrs (SO E v x y) w = nbrs E w := by
  ext t; simp only [mem_nbrs, mem_SO]; grind

lemma nbrs_SO_left {E : Finset (Sym2 V)} {v x y : V} (hxv : x ≠ v) (hxy : x ≠ y) :
    nbrs (SO E v x y) x = insert y ((nbrs E x).erase v) := by
  ext t; simp only [mem_nbrs, mem_SO, Finset.mem_insert, Finset.mem_erase]; grind

lemma nbrs_SO_right {E : Finset (Sym2 V)} {v x y : V} (hyv : y ≠ v) (hxy : x ≠ y) :
    nbrs (SO E v x y) y = insert x ((nbrs E y).erase v) := by
  ext t; simp only [mem_nbrs, mem_SO, Finset.mem_insert, Finset.mem_erase]; grind

lemma nbrs_SO_self {E : Finset (Sym2 V)} {v x y : V} (hxv : x ≠ v) (hyv : y ≠ v) :
    nbrs (SO E v x y) v = ((nbrs E v).erase x).erase y := by
  ext t; simp only [mem_nbrs, mem_SO, Finset.mem_erase]; grind

lemma nbrs_sdiff {E C : Finset (Sym2 V)} (w : V) : nbrs (E \ C) w = nbrs E w \ nbrs C w := by
  ext t; simp

lemma nbrs_mono {E C : Finset (Sym2 V)} (h : C ⊆ E) (w : V) : nbrs C w ⊆ nbrs E w := by
  intro t; simp only [mem_nbrs]; exact fun ht => h ht

def Good (E : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E, ¬ e.IsDiag) ∧
    ∀ v, (nbrs E v).card = 0 ∨ (nbrs E v).card = 2 ∨ (nbrs E v).card = 4

def supp (E : Finset (Sym2 V)) : Finset V := univ.filter (fun v => (nbrs E v).Nonempty)

@[simp] lemma mem_supp {E : Finset (Sym2 V)} {v : V} : v ∈ supp E ↔ (nbrs E v).Nonempty := by
  simp [supp]

def nv (E : Finset (Sym2 V)) : ℕ := (supp E).card

def Claim (E : Finset (Sym2 V)) : Prop := ∃ D, IsDecomp D E ∧ 2 * D.card + 1 ≤ nv E

def IHfor (E : Finset (Sym2 V)) : Prop :=
  ∀ E' : Finset (Sym2 V), E'.card < E.card → Good E' → E'.Nonempty → Claim E'

lemma not_mem_nbrs_self {E : Finset (Sym2 V)} (hE : Good E) (v : V) : v ∉ nbrs E v := by
  intro h; rw [mem_nbrs] at h; exact hE.1 _ h (Sym2.mk_isDiag_iff.mpr rfl)

lemma good_SO {E : Finset (Sym2 V)} (hE : Good E) {v x y : V} (hvx : s(v, x) ∈ E)
    (hvy : s(v, y) ∈ E) (hxy : x ≠ y) (hxyE : s(x, y) ∉ E) :
    Good (SO E v x y) ∧ (SO E v x y).card + 1 = E.card ∧ supp (SO E v x y) ⊆ supp E := by
  have hxv : x ≠ v := fun h => hE.1 _ hvx (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hyv : y ≠ v := fun h => hE.1 _ hvy (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hvxE : v ∈ nbrs E x := by rw [mem_nbrs, Sym2.eq_swap]; exact hvx
  have hvyE : v ∈ nbrs E y := by rw [mem_nbrs, Sym2.eq_swap]; exact hvy
  have hyx : y ∉ nbrs E x := by rw [mem_nbrs]; exact hxyE
  have hxy' : x ∉ nbrs E y := by rw [mem_nbrs, Sym2.eq_swap]; exact hxyE
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases mem_SO.mp he with rfl | ⟨_, _, h⟩
    · simpa using hxy
    · exact hE.1 e h
  · intro w
    by_cases hwv : w = v
    · subst hwv
      rw [nbrs_SO_self hxv hyv]
      have hx : x ∈ nbrs E w := by simpa using hvx
      have hy : y ∈ (nbrs E w).erase x := by simp [hxy.symm, hvy]
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
      have h2 : 2 ≤ (nbrs E w).card := by
        have : ({x, y} : Finset V) ⊆ nbrs E w := by
          intro t ht; simp at ht; rcases ht with rfl | rfl
          · exact hx
          · simpa using hvy
        simpa [Finset.card_pair hxy] using Finset.card_le_card this
      rcases hE.2 w with h | h | h <;> omega
    by_cases hwx : w = x
    · subst hwx
      rw [nbrs_SO_left hxv hxy, Finset.card_insert_of_notMem (by simp [hyx]),
        Finset.card_erase_of_mem hvxE]
      have := Finset.card_pos.mpr ⟨v, hvxE⟩
      rcases hE.2 w with h | h | h <;> omega
    by_cases hwy : w = y
    · subst hwy
      rw [nbrs_SO_right hyv hxy, Finset.card_insert_of_notMem (by simp [hxy']),
        Finset.card_erase_of_mem hvyE]
      have := Finset.card_pos.mpr ⟨v, hvyE⟩
      rcases hE.2 w with h | h | h <;> omega
    rw [nbrs_SO_other hwv hwx hwy]; exact hE.2 w
  · have hne : s(v, y) ≠ s(v, x) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hxy h.symm
      · exact hxv h.symm |>.elim
    have h1 : s(v, y) ∈ E.erase s(v, x) := Finset.mem_erase.mpr ⟨hne, hvy⟩
    have h2 : s(x, y) ∉ (E.erase s(v, x)).erase s(v, y) := by
      intro h; exact hxyE (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rw [SO, Finset.card_insert_of_notMem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem hvx]
    have : 2 ≤ E.card := by
      have : ({s(v, x), s(v, y)} : Finset (Sym2 V)) ⊆ E := by
        intro t ht; simp at ht; rcases ht with rfl | rfl
        · exact hvx
        · exact hvy
      have := Finset.card_le_card this
      rwa [Finset.card_pair hne.symm] at this
    omega
  · intro w hw
    rw [mem_supp] at hw ⊢
    by_cases hwv : w = v
    · subst hwv; rw [nbrs_SO_self hxv hyv] at hw
      obtain ⟨t, ht⟩ := hw; exact ⟨t, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)⟩
    by_cases hwx : w = x
    · subst hwx; exact ⟨v, hvxE⟩
    by_cases hwy : w = y
    · subst hwy; exact ⟨v, hvyE⟩
    rwa [nbrs_SO_other hwv hwx hwy] at hw

lemma good_sdiff {E C : Finset (Sym2 V)} (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C) :
    Good (E \ C) ∧ supp (E \ C) ⊆ supp E := by
  refine ⟨⟨fun e he => hE.1 e (Finset.mem_sdiff.mp he).1, ?_⟩, ?_⟩
  · intro w
    rw [nbrs_sdiff, Finset.card_sdiff_of_subset (nbrs_mono hCE w)]
    have hle := Finset.card_le_card (nbrs_mono hCE w)
    rcases hE.2 w with h | h | h <;> rcases cyc_deg hC w with h' | h' <;> omega
  · intro w hw
    rw [mem_supp] at hw ⊢
    obtain ⟨t, ht⟩ := hw
    rw [nbrs_sdiff] at ht
    exact ⟨t, (Finset.mem_sdiff.mp ht).1⟩

lemma isolated_iff {E : Finset (Sym2 V)} {v : V} : nbrs E v = ∅ ↔ ∀ e ∈ E, v ∉ e := by
  constructor
  · intro h e he hve
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have : t ∈ nbrs E v := by simpa using he
    rw [h] at this; simp at this
  · intro h
    ext t; simp only [mem_nbrs, Finset.notMem_empty, iff_false]
    intro ht; exact h _ ht (Sym2.mem_mk_left _ _)


lemma card_add_two_le {S T : Finset V} {a b : V} (hST : S ⊆ T) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b)
    (haT : a ∈ T) (hbT : b ∈ T) : S.card + 2 ≤ T.card := by
  have h1 : S ⊆ (T.erase a).erase b := by
    intro t ht
    refine Finset.mem_erase.mpr ⟨fun h => hb (h ▸ ht), Finset.mem_erase.mpr ⟨fun h => ha (h ▸ ht), hST ht⟩⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbT⟩), Finset.card_erase_of_mem haT] at h2
  have : 2 ≤ T.card := by
    have : ({a, b} : Finset V) ⊆ T := by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact haT
      · exact hbT
    simpa [Finset.card_pair hab] using Finset.card_le_card this
  omega

lemma decomp_add_cycle {E C : Finset (Sym2 V)} {D0 : Finset (Finset (Sym2 V))}
    (hD0 : IsDecomp D0 (E \ C)) (hCE : C ⊆ E) (hC : IsCyc C) :
    IsDecomp (D0 ∪ {C}) E ∧ (D0 ∪ {C}).card = D0.card + 1 := by
  obtain ⟨h1, h2⟩ := decomp_union hD0 (decomp_single hC) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hCE] at h1
  exact ⟨h1, by simpa using h2⟩

lemma claim_R1 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {v x y : V}
    (hv : nbrs E v = {x, y}) (hxy : x ≠ y) (hxyE : s(x, y) ∉ E) : Claim E := by
  have hvx : s(v, x) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvy : s(v, y) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvv := not_mem_nbrs_self hE v
  rw [hv] at hvv
  have hvxne : v ≠ x := fun h => hvv (by simp [h])
  have hvyne : v ≠ y := fun h => hvv (by simp [h])
  obtain ⟨hG', hcard, hsupp⟩ := good_SO hE hvx hvy hxy hxyE
  obtain ⟨D', hD', hb⟩ := IH _ (by omega) hG' ⟨s(x, y), by simp [SO]⟩
  have hiso : ∀ e ∈ SO E v x y, v ∉ e := by
    rw [← isolated_iff, nbrs_SO_self (Ne.symm hvxne) (Ne.symm hvyne), hv]
    ext t; simp; grind
  obtain ⟨D, hD, hc⟩ := lift_SO_iso hvx hvy hxyE hvxne hvyne hiso hD'
  refine ⟨D, hD, ?_⟩
  have := Finset.card_le_card hsupp
  unfold nv at hb ⊢
  omega

lemma claim_R2 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u x1 x2 x3 x4 : V}
    (hu : nbrs E u = {x1, x2, x3, x4}) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (he12 : s(x1, x2) ∈ E) (he34 : s(x3, x4) ∉ E) : Claim E := by
  have hmem : ∀ t, t ∈ ({x1, x2, x3, x4} : Finset V) → s(u, t) ∈ E := by
    intro t ht; rw [← mem_nbrs, hu]; exact ht
  have hu1 := hmem x1 (by simp)
  have hu2 := hmem x2 (by simp)
  have hu3 := hmem x3 (by simp)
  have hu4 := hmem x4 (by simp)
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hux1 : u ≠ x1 := fun h => huu (by simp [h])
  have hux2 : u ≠ x2 := fun h => huu (by simp [h])
  have hux3 : u ≠ x3 := fun h => huu (by simp [h])
  have hux4 : u ≠ x4 := fun h => huu (by simp [h])
  obtain ⟨hG', hcard, hsupp⟩ := good_SO hE hu3 hu4 h34 he34
  obtain ⟨D', hD', hb⟩ := IH _ (by omega) hG' ⟨s(x3, x4), by simp [SO]⟩
  have hvE : ∀ e ∈ SO E u x3 x4, u ∈ e → e = s(u, x1) ∨ e = s(u, x2) := by
    intro e he hue
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hue
    have ht : t ∈ nbrs (SO E u x3 x4) u := by simpa using he
    rw [nbrs_SO_self (Ne.symm hux3) (Ne.symm hux4), hu] at ht
    simp at ht
    rcases ht with ⟨_, _, h⟩
    rcases h with rfl | rfl | rfl | rfl
    · left; rfl
    · right; rfl
    · grind
    · grind
  obtain ⟨D, hD, hc⟩ := lift_SO_swap hu3 hu4 he34 hux3 hux4 hux1 hux2 h12 he12
    (Ne.symm h13) (Ne.symm h23) (Ne.symm h14) (Ne.symm h24) hu1 hu2 hvE hD'
  refine ⟨D, hD, ?_⟩
  have := Finset.card_le_card hsupp
  unfold nv at hb ⊢
  omega

/-- remove a cycle that leaves two vertices isolated -/
lemma claim_cyc0 {E C : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C)
    {w1 w2 : V} (hw : w1 ≠ w2) (hw1 : w1 ∈ supp E) (hw2 : w2 ∈ supp E)
    (hi1 : nbrs (E \ C) w1 = ∅) (hi2 : nbrs (E \ C) w2 = ∅)
    (hempty : E \ C = ∅ → 3 ≤ nv E) : Claim E := by
  by_cases h0 : E \ C = ∅
  · have hEC : E = C := by
      apply le_antisymm _ hCE
      intro e he; by_contra h; have : e ∈ E \ C := Finset.mem_sdiff.mpr ⟨he, h⟩
      rw [h0] at this; simp at this
    refine ⟨{C}, by rw [hEC]; exact decomp_single hC, ?_⟩
    have := hempty h0; simp; omega
  · obtain ⟨hG0, hs0⟩ := good_sdiff hE hCE hC
    have hlt : (E \ C).card < E.card := by
      obtain ⟨e, he⟩ := cyc_nonempty hC
      exact Finset.card_lt_card (Finset.sdiff_ssubset hCE ⟨e, he⟩)
    obtain ⟨D0, hD0, hb⟩ := IH _ hlt hG0 (Finset.nonempty_iff_ne_empty.mpr h0)
    obtain ⟨hD, hc⟩ := decomp_add_cycle hD0 hCE hC
    refine ⟨_, hD, ?_⟩
    have : nv (E \ C) + 2 ≤ nv E := by
      apply card_add_two_le hs0 _ _ hw hw1 hw2
      · rw [mem_supp, hi1]; simp
      · rw [mem_supp, hi2]; simp
    omega


/-- one suppression step, packaged -/
lemma suppress {E : Finset (Sym2 V)} (hE : Good E) {v x y : V}
    (hv : nbrs E v = {x, y}) (hxy : x ≠ y) (hxyE : s(x, y) ∉ E) :
    Good (SO E v x y) ∧ (SO E v x y).card + 1 = E.card ∧ supp (SO E v x y) ⊆ supp E ∧
      v ∉ supp (SO E v x y) ∧ v ∈ supp E ∧ (SO E v x y).Nonempty ∧
      ∀ D', IsDecomp D' (SO E v x y) → ∃ D, IsDecomp D E ∧ D.card = D'.card := by
  have hvx : s(v, x) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvy : s(v, y) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvv := not_mem_nbrs_self hE v
  rw [hv] at hvv
  have hvxne : v ≠ x := fun h => hvv (by simp [h])
  have hvyne : v ≠ y := fun h => hvv (by simp [h])
  obtain ⟨hG', hcard, hsupp⟩ := good_SO hE hvx hvy hxy hxyE
  have hiso0 : nbrs (SO E v x y) v = ∅ := by
    rw [nbrs_SO_self (Ne.symm hvxne) (Ne.symm hvyne), hv]
    ext t; simp; grind
  have hiso : ∀ e ∈ SO E v x y, v ∉ e := isolated_iff.mp hiso0
  refine ⟨hG', hcard, hsupp, ?_, ?_, ⟨s(x, y), by simp [SO]⟩, ?_⟩
  · rw [mem_supp, hiso0]; simp
  · rw [mem_supp, hv]; simp
  · intro D' hD'
    exact lift_SO_iso hvx hvy hxyE hvxne hvyne hiso hD'

/-- remove a cycle, then suppress two vertices -/
lemma claim_cyc2 {E C : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C)
    {u y z a r t : V}
    (hu : nbrs (E \ C) u = {y, z}) (hyz : y ≠ z) (hyzE : s(y, z) ∉ E \ C)
    (ha : nbrs (SO (E \ C) u y z) a = {r, t}) (hrt : r ≠ t) (hrtE : s(r, t) ∉ SO (E \ C) u y z)
    (hua : u ≠ a) : Claim E := by
  obtain ⟨hG0, hs0⟩ := good_sdiff hE hCE hC
  obtain ⟨hG1, hc1, hs1, hu1, hu0, _, hl1⟩ := suppress hG0 hu hyz hyzE
  obtain ⟨hG2, hc2, hs2, ha2, ha1, hne2, hl2⟩ := suppress hG1 ha hrt hrtE
  have hc0 : (E \ C).card < E.card := by
    obtain ⟨e, he⟩ := cyc_nonempty hC
    exact Finset.card_lt_card (Finset.sdiff_ssubset hCE ⟨e, he⟩)
  obtain ⟨D2, hD2, hb⟩ := IH _ (by omega) hG2 hne2
  obtain ⟨D1, hD1, hd1⟩ := hl2 D2 hD2
  obtain ⟨D0, hD0, hd0⟩ := hl1 D1 hD1
  obtain ⟨hD, hc⟩ := decomp_add_cycle hD0 hCE hC
  refine ⟨_, hD, ?_⟩
  have : nv (SO (SO (E \ C) u y z) a r t) + 2 ≤ nv E := by
    apply card_add_two_le (hs2.trans (hs1.trans hs0)) (fun h => hu1 (hs2 h)) ha2 hua
      (hs0 hu0) (hs0 (hs1 ha1))
  omega

/-- remove a cycle that isolates one vertex, then suppress one vertex -/
lemma claim_cyc1 {E C : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hCE : C ⊆ E) (hC : IsCyc C)
    {u y z w : V}
    (hu : nbrs (E \ C) u = {y, z}) (hyz : y ≠ z) (hyzE : s(y, z) ∉ E \ C)
    (hw : nbrs (E \ C) w = ∅) (hwE : w ∈ supp E) (huw : u ≠ w) : Claim E := by
  obtain ⟨hG0, hs0⟩ := good_sdiff hE hCE hC
  obtain ⟨hG1, hc1, hs1, hu1, hu0, hne1, hl1⟩ := suppress hG0 hu hyz hyzE
  have hc0 : (E \ C).card < E.card := by
    obtain ⟨e, he⟩ := cyc_nonempty hC
    exact Finset.card_lt_card (Finset.sdiff_ssubset hCE ⟨e, he⟩)
  obtain ⟨D1, hD1, hb⟩ := IH _ (by omega) hG1 hne1
  obtain ⟨D0, hD0, hd0⟩ := hl1 D1 hD1
  obtain ⟨hD, hc⟩ := decomp_add_cycle hD0 hCE hC
  refine ⟨_, hD, ?_⟩
  have : nv (SO (E \ C) u y z) + 2 ≤ nv E := by
    apply card_add_two_le (hs1.trans hs0) hu1 (fun h => by
      have := hs1 h; rw [mem_supp, hw] at this; simp at this) huw (hs0 hu0) hwE
  omega

/-- split into two edge-disjoint parts sharing at most one vertex -/
lemma claim_split {E E1 E2 : Finset (Sym2 V)} (IH : IHfor E) (hE : E = E1 ∪ E2)
    (hdisj : Disjoint E1 E2) (hG1 : Good E1) (hG2 : Good E2) (hn1 : E1.Nonempty) (hn2 : E2.Nonempty)
    (hcount : nv E1 + nv E2 ≤ nv E + 1) : Claim E := by
  have hc1 : E1.card < E.card := by
    rw [hE, Finset.card_union_of_disjoint hdisj]; have := Finset.card_pos.mpr hn2; omega
  have hc2 : E2.card < E.card := by
    rw [hE, Finset.card_union_of_disjoint hdisj]; have := Finset.card_pos.mpr hn1; omega
  obtain ⟨D1, hD1, hb1⟩ := IH _ hc1 hG1 hn1
  obtain ⟨D2, hD2, hb2⟩ := IH _ hc2 hG2 hn2
  obtain ⟨hD, hc⟩ := decomp_union hD1 hD2 hdisj
  refine ⟨_, hE ▸ hD, ?_⟩
  omega


/-- handshake inside a vertex set -/
lemma even_inner {E : Finset (Sym2 V)} (hE : Good E) (L : Finset V) :
    Even (∑ x ∈ L, ((nbrs E x).filter (· ∈ L)).card) := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromRel (fun x t => x ∈ L ∧ t ∈ L ∧ s(x, t) ∈ E)
  have hdeg : ∀ x, H.degree x = if x ∈ L then ((nbrs E x).filter (· ∈ L)).card else 0 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hx
    · congr 1
      ext t
      simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.fromRel_adj, Finset.mem_filter,
        mem_nbrs]
      constructor
      · rintro ⟨_, ⟨_, ht, h⟩ | ⟨ht, _, h⟩⟩
        · exact ⟨h, ht⟩
        · exact ⟨by rw [Sym2.eq_swap]; exact h, ht⟩
      · rintro ⟨h, ht⟩
        refine ⟨?_, Or.inl ⟨hx, ht, h⟩⟩
        rintro rfl; exact hE.1 _ h (Sym2.mk_isDiag_iff.mpr rfl)
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.fromRel_adj] at ht
      rcases ht with ⟨_, ⟨h, _⟩ | ⟨_, h, _⟩⟩ <;> exact hx h
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsum
  rw [Finset.sum_ite_mem, Finset.univ_inter] at hsum
  rw [hsum]; exact even_two_mul _

lemma even_card_nbrs {E : Finset (Sym2 V)} (hE : Good E) (v : V) : Even (nbrs E v).card := by
  rcases hE.2 v with h | h | h <;> rw [h] <;> decide

/-- cut along a vertex set closed except for one boundary vertex -/
lemma claim_cut {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (L : Finset V) (s : V)
    (hsL : s ∉ L) (hcl : ∀ x ∈ L, ∀ w, s(x, w) ∈ E → w ∈ L ∨ w = s)
    (hin : ∃ x ∈ L, (nbrs E x).Nonempty) (hout : ∃ e ∈ E, ∀ x ∈ L, x ∉ e) : Claim E := by
  classical
  set E1 := E.filter (fun e => ∃ x ∈ L, x ∈ e) with hE1
  set E2 := E.filter (fun e => ¬ ∃ x ∈ L, x ∈ e) with hE2
  have hU : E = E1 ∪ E2 := (Finset.filter_union_filter_not_eq _ E).symm
  have hD : Disjoint E1 E2 := Finset.disjoint_filter_filter_not _ _ _
  -- edge at w with other end in L forces w in L or w = s
  have hfar : ∀ w t, s(w, t) ∈ E → t ∈ L → w ∈ L ∨ w = s := by
    intro w t h ht; exact hcl t ht w (by rw [Sym2.eq_swap]; exact h)
  have n1L : ∀ w ∈ L, nbrs E1 w = nbrs E w := by
    intro w hw; ext t; simp only [mem_nbrs, hE1, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, w, hw, Sym2.mem_mk_left _ _⟩⟩
  have n2L : ∀ w ∈ L, nbrs E2 w = ∅ := by
    intro w hw; ext t; simp only [mem_nbrs, hE2, Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun h => h.2 ⟨w, hw, Sym2.mem_mk_left _ _⟩
  have n1o : ∀ w, w ∉ L → w ≠ s → nbrs E1 w = ∅ := by
    intro w hw hws; ext t; simp only [mem_nbrs, hE1, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨h, x, hx, hxe⟩
    rw [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hw hx
    · rcases hfar w x h hx with h' | h'
      · exact hw h'
      · exact hws h'
  have n2o : ∀ w, w ∉ L → w ≠ s → nbrs E2 w = nbrs E w := by
    intro w hw hws; ext t; simp only [mem_nbrs, hE2, Finset.mem_filter]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro ⟨x, hx, hxe⟩
    rw [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hw hx
    · rcases hfar w x h hx with h' | h'
      · exact hw h'
      · exact hws h'
  have n1s : nbrs E1 s = (nbrs E s).filter (· ∈ L) := by
    ext t; simp only [mem_nbrs, hE1, Finset.mem_filter]
    constructor
    · rintro ⟨h, x, hx, hxe⟩
      refine ⟨h, ?_⟩
      rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact absurd hx hsL
      · exact hx
    · rintro ⟨h, ht⟩; exact ⟨h, t, ht, Sym2.mem_mk_right _ _⟩
  have n2s : nbrs E2 s = (nbrs E s).filter (· ∉ L) := by
    ext t; simp only [mem_nbrs, hE2, Finset.mem_filter]
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨h, fun ht => hn ⟨t, ht, Sym2.mem_mk_right _ _⟩⟩
    · rintro ⟨h, ht⟩
      refine ⟨h, ?_⟩
      rintro ⟨x, hx, hxe⟩
      rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hsL hx
      · exact ht hx
  -- parity of the number of edges from s into L
  have hpar : Even ((nbrs E s).filter (· ∈ L)).card := by
    have h1 : ∀ x ∈ L, (nbrs E x).card = ((nbrs E x).filter (· ∈ L)).card +
        (if x ∈ nbrs E s then 1 else 0) := by
      intro x hx
      rw [← Finset.card_filter_add_card_filter_not (p := (· ∈ L))]
      congr 1
      split_ifs with hxs
      · rw [Finset.card_eq_one]; refine ⟨s, ?_⟩
        ext t; simp only [Finset.mem_filter, mem_nbrs, Finset.mem_singleton]
        constructor
        · rintro ⟨h, ht⟩
          rcases hcl x hx t h with h' | h'
          · exact absurd h' ht
          · exact h'
        · rintro rfl; exact ⟨by rw [Sym2.eq_swap]; simpa using hxs, hsL⟩
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht
        simp only [Finset.mem_filter, mem_nbrs] at ht
        rcases hcl x hx t ht.1 with h' | rfl
        · exact ht.2 h'
        · exact hxs (by rw [mem_nbrs, Sym2.eq_swap]; exact ht.1)
    have h2 : ∑ x ∈ L, (nbrs E x).card = ∑ x ∈ L, ((nbrs E x).filter (· ∈ L)).card +
        ∑ x ∈ L, (if x ∈ nbrs E s then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl h1
    have h3 : ∑ x ∈ L, (if x ∈ nbrs E s then 1 else 0) = ((nbrs E s).filter (· ∈ L)).card := by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext t; simp [and_comm]
    have h4 : Even (∑ x ∈ L, (nbrs E x).card) :=
      Finset.even_sum _ (fun x _ => even_card_nbrs hE x)
    rw [h2, h3] at h4
    exact (Nat.even_add.mp h4).mp (even_inner hE L)
  have hs4 : (nbrs E s).card ≤ 4 := by rcases hE.2 s with h | h | h <;> omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := nbrs E s) (p := (· ∈ L))
  have hparE := even_card_nbrs hE s
  have hG1 : Good E1 := by
    refine ⟨fun e he => hE.1 e (Finset.mem_filter.mp he).1, fun w => ?_⟩
    by_cases hw : w ∈ L
    · rw [n1L w hw]; exact hE.2 w
    by_cases hws : w = s
    · subst hws; rw [n1s]
      obtain ⟨k, hk⟩ := hpar
      omega
    · rw [n1o w hw hws]; simp
  have hG2 : Good E2 := by
    refine ⟨fun e he => hE.1 e (Finset.mem_filter.mp he).1, fun w => ?_⟩
    by_cases hw : w ∈ L
    · rw [n2L w hw]; simp
    by_cases hws : w = s
    · subst hws; rw [n2s]
      obtain ⟨k, hk⟩ := hpar
      obtain ⟨m, hm⟩ := hparE
      omega
    · rw [n2o w hw hws]; exact hE.2 w
  have hn1 : E1.Nonempty := by
    obtain ⟨x, hx, t, ht⟩ := hin
    exact ⟨s(x, t), Finset.mem_filter.mpr ⟨by simpa using ht, x, hx, Sym2.mem_mk_left _ _⟩⟩
  have hn2 : E2.Nonempty := by
    obtain ⟨e, he, hn⟩ := hout
    exact ⟨e, Finset.mem_filter.mpr ⟨he, fun ⟨x, hx, hxe⟩ => hn x hx hxe⟩⟩
  refine claim_split IH hU hD hG1 hG2 hn1 hn2 ?_
  -- counting
  have hs1 : supp E1 ⊆ supp E := by
    intro w hw; rw [mem_supp] at hw ⊢; obtain ⟨t, ht⟩ := hw
    exact ⟨t, by simp only [mem_nbrs] at ht ⊢; exact (Finset.mem_filter.mp ht).1⟩
  have hs2 : supp E2 ⊆ supp E := by
    intro w hw; rw [mem_supp] at hw ⊢; obtain ⟨t, ht⟩ := hw
    exact ⟨t, by simp only [mem_nbrs] at ht ⊢; exact (Finset.mem_filter.mp ht).1⟩
  have hinter : supp E1 ∩ supp E2 ⊆ {s} := by
    intro w hw
    rw [Finset.mem_inter, mem_supp, mem_supp] at hw
    by_cases hwL : w ∈ L
    · rw [n2L w hwL] at hw; simp at hw
    by_cases hws : w = s
    · simp [hws]
    · rw [n1o w hwL hws] at hw; simp at hw
  have := Finset.card_union_add_card_inter (supp E1) (supp E2)
  have h5 := Finset.card_le_card (Finset.union_subset hs1 hs2)
  have h6 := Finset.card_le_card hinter
  simp at h6
  unfold nv
  omega


/-! ## reachability avoiding a set, and cycles through a path -/

open Classical in
/-- vertices reachable from p by E-walks avoiding X -/
noncomputable def reach (E : Finset (Sym2 V)) (X : Finset V) (p : V) : Finset V :=
  univ.filter (fun q => ∃ W : (⊤ : SimpleGraph V).Walk p q,
    (∀ e ∈ W.edges, e ∈ E) ∧ ∀ z ∈ W.support, z ∉ X)

lemma mem_reach_self {E : Finset (Sym2 V)} {X : Finset V} {p : V} (hp : p ∉ X) :
    p ∈ reach E X p := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨SimpleGraph.Walk.nil, by simp, by simpa using hp⟩

lemma reach_not_mem {E : Finset (Sym2 V)} {X : Finset V} {p q : V} (hq : q ∈ reach E X p) :
    q ∉ X := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  obtain ⟨W, _, hW⟩ := hq
  exact hW q W.end_mem_support

lemma reach_closed {E : Finset (Sym2 V)} (hE : Good E) {X : Finset V} {p q w : V}
    (hq : q ∈ reach E X p) (hqw : s(q, w) ∈ E) (hw : w ∉ X) : w ∈ reach E X p := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  obtain ⟨W, hWE, hWX⟩ := hq
  have hne : q ≠ w := by
    rintro rfl; exact hE.1 _ hqw (Sym2.mk_isDiag_iff.mpr rfl)
  have hadj : (⊤ : SimpleGraph V).Adj q w := by simpa using hne
  refine ⟨W.concat hadj, ?_, ?_⟩
  · intro e he
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · exact hWE e he
    · exact hqw
  · intro z hz
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hWX z hz
    · exact hw

lemma reach_path {E : Finset (Sym2 V)} {X : Finset V} {p q : V} (hq : q ∈ reach E X p) :
    ∃ P : (⊤ : SimpleGraph V).Walk p q, P.IsPath ∧ (∀ e ∈ P.edges, e ∈ E) ∧
      ∀ z ∈ P.support, z ∉ X := by
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  obtain ⟨W, hWE, hWX⟩ := hq
  refine ⟨W.bypass, W.bypass_isPath, fun e he => hWE e (W.edges_bypass_subset_edges he),
    fun z hz => hWX z (W.support_bypass_subset_support hz)⟩

/-- the cycle a → b → c ⇝ d → a -/
lemma cyc_of_path {a b c d : V} (P : (⊤ : SimpleGraph V).Walk c d) (hP : P.IsPath)
    (ha : a ∉ P.support) (hb : b ∉ P.support) (hab : a ≠ b) :
    IsCyc (insert s(a, b) (insert s(b, c) (insert s(d, a) P.edges.toFinset))) := by
  have hbc : b ≠ c := fun h => hb (h ▸ P.start_mem_support)
  have hda : d ≠ a := fun h => ha (h ▸ P.end_mem_support)
  have hadj1 : (⊤ : SimpleGraph V).Adj b c := by simpa using hbc
  have hadj2 : (⊤ : SimpleGraph V).Adj d a := by simpa using hda
  set Q := SimpleGraph.Walk.cons hadj1 P with hQ
  have hQp : Q.IsPath := by rw [hQ, SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hP, hb⟩
  set R := Q.concat hadj2 with hR
  have haQ : a ∉ Q.support := by
    rw [hQ, SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (h | h)
    · exact hab h
    · exact ha h
  have hRp : R.IsPath := hQp.concat haQ hadj2
  have habR : s(a, b) ∉ R.edges := by
    rw [hR, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton, hQ, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro ((h | h) | h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact ha (by rw [h1]; exact P.start_mem_support)
    · exact ha (P.fst_mem_support_of_mem_edges h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact hab h1.symm
      · exact hb (by rw [h1]; exact P.end_mem_support)
  have := cyc_close R hRp hab habR
  convert this using 1
  ext e
  simp [hR, hQ, SimpleGraph.Walk.edges_concat]


lemma nbrs_two {E : Finset (Sym2 V)} (hE : Good E) {v x y : V} (hx : s(v, x) ∈ E) (hy : s(v, y) ∈ E)
    (hxy : x ≠ y) (h2 : (nbrs E v).card = 2) : nbrs E v = {x, y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht; simp at ht; rcases ht with rfl | rfl <;> simpa
  · rw [h2, Finset.card_pair hxy]

/-- the four neighbours of a degree-4 vertex, two of them prescribed -/
lemma nbrs_four {E : Finset (Sym2 V)} {v x y : V} (hx : s(v, x) ∈ E) (hy : s(v, y) ∈ E)
    (hxy : x ≠ y) (h4 : (nbrs E v).card = 4) :
    ∃ x3 x4, x3 ≠ x4 ∧ x3 ≠ x ∧ x3 ≠ y ∧ x4 ≠ x ∧ x4 ≠ y ∧ nbrs E v = {x, y, x3, x4} := by
  have hxm : x ∈ nbrs E v := by simpa using hx
  have hym : y ∈ (nbrs E v).erase x := by simp [hxy.symm, hy]
  have hc : (((nbrs E v).erase x).erase y).card = 2 := by
    rw [Finset.card_erase_of_mem hym, Finset.card_erase_of_mem hxm, h4]
  obtain ⟨x3, x4, h34, heq⟩ := Finset.card_eq_two.mp hc
  have h3 : x3 ∈ ((nbrs E v).erase x).erase y := by rw [heq]; simp
  have h4' : x4 ∈ ((nbrs E v).erase x).erase y := by rw [heq]; simp
  simp only [Finset.mem_erase] at h3 h4'
  refine ⟨x3, x4, h34, h3.2.1, h3.1, h4'.2.1, h4'.1, ?_⟩
  ext t
  constructor
  · intro ht
    by_cases htx : t = x
    · simp [htx]
    by_cases hty : t = y
    · simp [hty]
    have : t ∈ ((nbrs E v).erase x).erase y := by simp [htx, hty, ht]
    rw [heq] at this; simp at this; simp; tauto
  · intro ht; simp at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hxm
    · simpa using hy
    · exact h3.2.2
    · exact h4'.2.2

lemma mem_cyc_of_path {a b c d : V} {P : (⊤ : SimpleGraph V).Walk c d} {e : Sym2 V} :
    e ∈ (insert s(a, b) (insert s(b, c) (insert s(d, a) P.edges.toFinset))) ↔
      e = s(a, b) ∨ e = s(b, c) ∨ e = s(d, a) ∨ e ∈ P.edges := by
  simp

lemma not_mem_edge_of_not_support {c d z : V} {P : (⊤ : SimpleGraph V).Walk c d}
    (hz : z ∉ P.support) : ∀ e ∈ P.edges, z ∉ e := by
  intro e he hze
  exact hz ((SimpleGraph.Walk.mem_support_iff_exists_mem_edges).mpr (Or.inr ⟨e, he, hze⟩))

/-! ## the case of a degree-2 vertex -/

lemma claim_deg2 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {v x y : V}
    (hv : nbrs E v = {x, y}) (hxy : x ≠ y) : Claim E := by
  by_cases hxyE : s(x, y) ∈ E
  swap
  · exact claim_R1 IH hE hv hxy hxyE
  have hvx : s(v, x) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvy : s(v, y) ∈ E := by rw [← mem_nbrs, hv]; simp
  have hvv := not_mem_nbrs_self hE v
  rw [hv] at hvv
  have hvxne : v ≠ x := fun h => hvv (by simp [h])
  have hvyne : v ≠ y := fun h => hvv (by simp [h])
  have hxv : s(x, v) ∈ E := by rw [Sym2.eq_swap]; exact hvx
  have hyv : s(y, v) ∈ E := by rw [Sym2.eq_swap]; exact hvy
  have hvs : v ∈ supp E := by rw [mem_supp, hv]; simp
  have hxs : x ∈ supp E := by rw [mem_supp]; exact ⟨v, by simpa using hxv⟩
  have hys : y ∈ supp E := by rw [mem_supp]; exact ⟨v, by simpa using hyv⟩
  by_cases hx2 : (nbrs E x).card = 2
  · -- triangle with two degree-2 vertices
    have hnx : nbrs E x = {v, y} := nbrs_two hE hxv hxyE hvyne hx2
    have hT := cyc_of_path (SimpleGraph.Walk.nil : (⊤ : SimpleGraph V).Walk y y)
      SimpleGraph.Walk.IsPath.nil (a := v) (b := x) (by simpa using hvyne) (by simpa using hxy) hvxne
    set T := insert s(v, x) (insert s(x, y) (insert s(y, v)
      (SimpleGraph.Walk.nil : (⊤ : SimpleGraph V).Walk y y).edges.toFinset)) with hTdef
    have hTE : T ⊆ E := by
      intro e he; rw [hTdef, mem_cyc_of_path] at he
      rcases he with rfl | rfl | rfl | he
      · exact hvx
      · exact hxyE
      · exact hyv
      · simp at he
    refine claim_cyc0 IH hE hTE hT hvxne hvs hxs ?_ ?_ ?_
    · rw [nbrs_sdiff, Finset.sdiff_eq_empty_iff_subset, hv]
      intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp [hTdef, Sym2.eq_swap]
    · rw [nbrs_sdiff, Finset.sdiff_eq_empty_iff_subset, hnx]
      intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp [hTdef, Sym2.eq_swap]
    · intro _
      have : ({v, x, y} : Finset V) ⊆ supp E := by
        intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> assumption
      have h3 := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem (by simp [hvxne, hvyne]), Finset.card_pair hxy] at h3
      exact h3
  -- x has degree 4
  have hx4 : (nbrs E x).card = 4 := by
    rcases hE.2 x with h | h | h
    · exact absurd h (Finset.card_ne_zero.mpr ⟨v, by simpa using hxv⟩)
    · exact absurd h hx2
    · exact h
  obtain ⟨x3, x4, h34, h3v, h3y, h4v, h4y, hnx⟩ := nbrs_four hxv hxyE hvyne hx4
  have hxx := not_mem_nbrs_self hE x
  rw [hnx] at hxx
  have h3x : x3 ≠ x := fun h => hxx (by simp [h])
  have h4x : x4 ≠ x := fun h => hxx (by simp [h])
  have hx3 : s(x, x3) ∈ E := by rw [← mem_nbrs, hnx]; simp
  have hx4' : s(x, x4) ∈ E := by rw [← mem_nbrs, hnx]; simp
  have hv3 : s(v, x3) ∉ E := by
    rw [← mem_nbrs, hv]; simp [h3x, h3y]
  by_cases hy4 : s(y, x4) ∈ E
  · -- Granville-Moisiadis swap at x with pairing (y x4 | v x3)
    exact claim_R2 IH hE (x1 := y) (x2 := x4) (x3 := v) (x4 := x3)
      (by rw [hnx]; ext t; simp; tauto) h4y.symm hvyne.symm h3y.symm h4v h34.symm h3v.symm hy4 hv3
  set X : Finset V := {v, x} with hX
  have h3X : x3 ∉ X := by simp [hX, h3v, h3x]
  have hvX : v ∈ X := by simp [hX]
  have hxX : x ∈ X := by simp [hX]
  set K := reach E X x3 with hK
  by_cases hyK : y ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hyK
    have hvP : v ∉ P.support := fun h => hPX v h hvX
    have hxP : x ∉ P.support := fun h => hPX x h hxX
    have hC := cyc_of_path P hP hvP hxP hvxne
    set C := insert s(v, x) (insert s(x, x3) (insert s(y, v) P.edges.toFinset)) with hCdef
    have hCE : C ⊆ E := by
      intro e he; rw [hCdef, mem_cyc_of_path] at he
      rcases he with rfl | rfl | rfl | he
      · exact hvx
      · exact hx3
      · exact hyv
      · exact hPE e he
    have hxPe := not_mem_edge_of_not_support hxP
    refine claim_cyc1 IH hE hCE hC (u := x) (y := y) (z := x4) (w := v) ?_ h4y.symm
      (fun h => hy4 (Finset.mem_sdiff.mp h).1) ?_ hvs hvxne.symm
    · ext t
      have key : s(x, t) ∉ P.edges := fun h => hxPe _ h (Sym2.mem_mk_left _ _)
      have ht : t ∈ nbrs E x ↔ t = v ∨ t = y ∨ t = x3 ∨ t = x4 := by rw [hnx]; simp
      rw [nbrs_sdiff, Finset.mem_sdiff, ht, mem_nbrs, hCdef, mem_cyc_of_path]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      grind
    · rw [nbrs_sdiff, Finset.sdiff_eq_empty_iff_subset, hv]
      intro t ht; simp at ht
      rw [mem_nbrs, hCdef, mem_cyc_of_path]
      rcases ht with rfl | rfl
      · left; rfl
      · right; right; left; exact Sym2.eq_swap
  · have hxK : x ∉ K := fun h => reach_not_mem h hxX
    refine claim_cut IH hE K x hxK ?_ ⟨x3, mem_reach_self h3X, x, by
      rw [mem_nbrs, Sym2.eq_swap]; exact hx3⟩ ⟨s(v, x), hvx, ?_⟩
    · intro z hz w hzw
      by_cases hwX : w ∈ X
      · rw [hX] at hwX; simp at hwX
        rcases hwX with rfl | rfl
        · exfalso
          have : z ∈ nbrs E w := by rw [mem_nbrs, Sym2.eq_swap]; exact hzw
          rw [hv] at this; simp at this
          rcases this with rfl | rfl
          · exact reach_not_mem hz hxX
          · exact hyK hz
        · right; rfl
      · left; exact reach_closed hE hz hzw hwX
    · intro z hz hze
      rw [Sym2.mem_iff] at hze
      rcases hze with rfl | rfl
      · exact reach_not_mem hz hvX
      · exact reach_not_mem hz hxX


/-! ## the degree-4 cases -/

/-- cycle u → a → a1 ⇝ t → u, then suppress u (other neighbours p q) and a (others r1 r2) -/
lemma claim_ua {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a a1 t p q r1 r2 : V}
    (P : (⊤ : SimpleGraph V).Walk a1 t) (hP : P.IsPath) (hPE : ∀ e ∈ P.edges, e ∈ E)
    (huP : u ∉ P.support) (haP : a ∉ P.support)
    (hnu : nbrs E u = {a, t, p, q}) (hna : nbrs E a = {u, a1, r1, r2})
    (hua : u ≠ a) (hat : a ≠ t) (hap : a ≠ p) (haq : a ≠ q) (htp : t ≠ p) (htq : t ≠ q)
    (hpq : p ≠ q) (hr12 : r1 ≠ r2) (hr1u : r1 ≠ u) (hr1a : r1 ≠ a1) (hr2u : r2 ≠ u) (hr2a : r2 ≠ a1)
    (hpqE : s(p, q) ∉ E) (hrE : s(r1, r2) ∉ E) (hrpq : s(r1, r2) ≠ s(p, q)) : Claim E := by
  have hua1 : u ≠ a1 := fun h => huP (h ▸ P.start_mem_support)
  have hut : u ≠ t := fun h => huP (h ▸ P.end_mem_support)
  have haa1 : a ≠ a1 := fun h => haP (h ▸ P.start_mem_support)
  have hC := cyc_of_path P hP huP haP hua
  set C := insert s(u, a) (insert s(a, a1) (insert s(t, u) P.edges.toFinset)) with hCdef
  have hCE : C ⊆ E := by
    intro e he; rw [hCdef, mem_cyc_of_path] at he
    rcases he with rfl | rfl | rfl | he
    · rw [← mem_nbrs, hnu]; simp
    · rw [← mem_nbrs, hna]; simp
    · rw [Sym2.eq_swap, ← mem_nbrs, hnu]; simp
    · exact hPE e he
  have huPe := not_mem_edge_of_not_support huP
  have haPe := not_mem_edge_of_not_support haP
  have hnu' : nbrs (E \ C) u = {p, q} := by
    ext w
    have key : s(u, w) ∉ P.edges := fun h => huPe _ h (Sym2.mem_mk_left _ _)
    have hw : w ∈ nbrs E u ↔ w = a ∨ w = t ∨ w = p ∨ w = q := by rw [hnu]; simp
    rw [nbrs_sdiff, Finset.mem_sdiff, hw, mem_nbrs, hCdef, mem_cyc_of_path]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    grind
  have hna' : nbrs (SO (E \ C) u p q) a = {r1, r2} := by
    rw [nbrs_SO_other hua.symm hap haq]
    ext w
    have key : s(a, w) ∉ P.edges := fun h => haPe _ h (Sym2.mem_mk_left _ _)
    have hw : w ∈ nbrs E a ↔ w = u ∨ w = a1 ∨ w = r1 ∨ w = r2 := by rw [hna]; simp
    rw [nbrs_sdiff, Finset.mem_sdiff, hw, mem_nbrs, hCdef, mem_cyc_of_path]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    grind
  refine claim_cyc2 IH hE hCE hC hnu' hpq (fun h => hpqE (Finset.mem_sdiff.mp h).1) hna' hr12 ?_ hua
  intro h
  rcases mem_SO.mp h with h | ⟨_, _, h⟩
  · exact hrpq h
  · exact hrE (Finset.mem_sdiff.mp h).1


lemma deg_four {E : Finset (Sym2 V)} (hE : Good E) (hno2 : ∀ w, (nbrs E w).card ≠ 2) {w t : V}
    (h : s(w, t) ∈ E) : (nbrs E w).card = 4 := by
  rcases hE.2 w with h' | h' | h'
  · exact absurd h' (Finset.card_ne_zero.mpr ⟨t, by simpa using h⟩)
  · exact absurd h' (hno2 w)
  · exact h'

/-- u's neighbourhood is a perfect matching ab, cd -/
lemma claim_PM {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∈ E) (hcd : s(c, d) ∈ E) (hac : s(a, c) ∉ E) (had : s(a, d) ∉ E)
    (hbc : s(b, c) ∉ E) (hbd : s(b, d) ∉ E) : Claim E := by
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hub : u ≠ b := fun h => huu (by simp [h])
  have huc : u ≠ c := fun h => huu (by simp [h])
  have hud : u ≠ d := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hau : s(a, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have ha4 := deg_four hE hno2 hau
  obtain ⟨a1, a2, h12, h1u, h1b, h2u, h2b, hna⟩ := nbrs_four hau hab hub ha4
  have hma : ∀ t, s(a, t) ∈ E ↔ t = u ∨ t = b ∨ t = a1 ∨ t = a2 := by
    intro t; rw [← mem_nbrs, hna]; simp
  have haa := not_mem_nbrs_self hE a
  rw [hna] at haa
  have h1a : a1 ≠ a := fun h => haa (by simp [h])
  have h2a : a2 ≠ a := fun h => haa (by simp [h])
  have h1c : a1 ≠ c := fun h => hac (by rw [hma]; simp [h])
  have h1d : a1 ≠ d := fun h => had (by rw [hma]; simp [h])
  have h2c : a2 ≠ c := fun h => hac (by rw [hma]; simp [h])
  have h2d : a2 ≠ d := fun h => had (by rw [hma]; simp [h])
  have hua1 : s(u, a1) ∉ E := by rw [hmu]; simp [h1a, h1b, h1c, h1d]
  by_cases hba2 : s(b, a2) ∈ E
  · have e0 : nbrs E a = {b, a2, u, a1} := by
      rw [hna]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    exact claim_R2 IH hE e0 h2b.symm hub.symm h1b.symm h2u (Ne.symm h12)
      (fun h => h1u h.symm) hba2 hua1
  have hub' : s(u, b) ∈ E := by rw [hmu]; simp
  by_cases ha12 : s(a1, a2) ∉ E
  · exact claim_R2 IH hE (x1 := u) (x2 := b) (x3 := a1) (x4 := a2)
      (by rw [hna]) hub (fun h => h1u h.symm) (fun h => h2u h.symm) (fun h => h1b h.symm)
      (fun h => h2b h.symm) h12 hub' ha12
  push Not at ha12
  set X : Finset V := {u, a} with hX
  have h1X : a1 ∉ X := by simp [hX, h1u, h1a]
  have huX : u ∈ X := by simp [hX]
  have haX : a ∈ X := by simp [hX]
  set K := reach E X a1 with hK
  have hcutK : ∀ z ∈ K, ∀ w, s(z, w) ∈ E → w ∈ K ∨ w = u ∨ w = a := by
    intro z hz w hzw
    by_cases hwX : w ∈ X
    · rw [hX] at hwX; simp at hwX; right; exact hwX
    · left; exact reach_closed hE hz hzw hwX
  by_cases hcK : c ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hcK
    have e1 : nbrs E u = {a, c, b, d} := by rw [hu, Finset.insert_comm b c]
    have e2 : nbrs E a = {u, a1, b, a2} := by rw [hna, Finset.insert_comm b a1]
    have e3 : s(b, a2) ≠ s(b, d) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact h2d h
      · exact hbd' h
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 e2
      hua hac' hab' had' hbc'.symm hcd' hbd' h2b.symm hub.symm h1b.symm h2u (Ne.symm h12)
      hbd hba2 e3
  by_cases hdK : d ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hdK
    have e1 : nbrs E u = {a, d, b, c} := by
      rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    have e2 : nbrs E a = {u, a1, b, a2} := by rw [hna, Finset.insert_comm b a1]
    have e3 : s(b, a2) ≠ s(b, c) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact h2c h
      · exact hbc' h
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 e2
      hua had' hab' hac' hbd'.symm hcd'.symm hbc' h2b.symm hub.symm h1b.symm h2u (Ne.symm h12)
      hbc hba2 e3
  have hnotK : ∀ z ∈ K, z ≠ u ∧ z ≠ a := by
    intro z hz; exact ⟨fun h => reach_not_mem hz (h ▸ huX), fun h => reach_not_mem hz (h ▸ haX)⟩
  have h1K : a1 ∈ K := mem_reach_self h1X
  have hout : ∃ e ∈ E, ∀ x ∈ K, x ∉ e := ⟨s(u, c), by rw [hmu]; simp, by
    intro z hz hze; rw [Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact (hnotK _ hz).1 rfl
    · exact hcK hz⟩
  by_cases hbK : b ∈ K
  · -- cut at u, with L = K ∪ {a}
    have h2K : a2 ∈ K := reach_closed hE h1K ha12 (by simp [hX, h2u, h2a])
    have huK : u ∉ K := fun h => (hnotK u h).1 rfl
    refine claim_cut IH hE (insert a K) u (by simp [hua, huK]) ?_
      ⟨a, by simp, u, by rw [mem_nbrs]; exact hau⟩ ?_
    · intro z hz w hzw
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · rw [hma] at hzw
        rcases hzw with rfl | rfl | rfl | rfl
        · right; rfl
        · left; simp [hbK]
        · left; simp [h1K]
        · left; simp [h2K]
      · rcases hcutK z hz w hzw with h | h | h
        · left; simp [h]
        · right; exact h
        · left; simp [h]
    · obtain ⟨e, he, hK'⟩ := hout
      refine ⟨s(u, c), by rw [hmu]; simp, ?_⟩
      intro z hz hze
      rw [Finset.mem_insert] at hz
      rw [Sym2.mem_iff] at hze
      rcases hz with rfl | hz <;> rcases hze with rfl | rfl
      · exact hua rfl
      · exact hac' rfl
      · exact (hnotK _ hz).1 rfl
      · exact hcK hz
  · -- cut at a
    refine claim_cut IH hE K a (fun h => (hnotK a h).2 rfl) ?_
      ⟨a1, h1K, a, by rw [mem_nbrs, Sym2.eq_swap, hma]; simp⟩ hout
    intro z hz w hzw
    rcases hcutK z hz w hzw with h | rfl | h
    · left; exact h
    · exfalso
      have : z ∈ nbrs E w := by rw [mem_nbrs, Sym2.eq_swap]; exact hzw
      rw [hu] at this; simp at this
      rcases this with rfl | rfl | rfl | rfl
      · exact (hnotK _ hz).2 rfl
      · exact hbK hz
      · exact hcK hz
      · exact hdK hz
    · right; exact h


/-- u's neighbourhood is independent -/
lemma claim_EMPTY {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∉ E) (hcd : s(c, d) ∉ E) (hac : s(a, c) ∉ E) (had : s(a, d) ∉ E)
    (hbc : s(b, c) ∉ E) (hbd : s(b, d) ∉ E) : Claim E := by
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hau : s(a, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have ha4 := deg_four hE hno2 hau
  have hum : u ∈ nbrs E a := by simpa using hau
  have h3 : ((nbrs E a).erase u).card = 3 := by rw [Finset.card_erase_of_mem hum, ha4]
  obtain ⟨a1, a2, a3, h12, h13, h23, heq⟩ := Finset.card_eq_three.mp h3
  have hna : nbrs E a = {u, a1, a2, a3} := by
    rw [← heq, Finset.insert_erase hum]
  have hm1 : a1 ∈ (nbrs E a).erase u := by rw [heq]; simp
  have hm2 : a2 ∈ (nbrs E a).erase u := by rw [heq]; simp
  have hm3 : a3 ∈ (nbrs E a).erase u := by rw [heq]; simp
  simp only [Finset.mem_erase, mem_nbrs] at hm1 hm2 hm3
  have haa := not_mem_nbrs_self hE a
  rw [hna] at haa
  have h1a : a1 ≠ a := fun h => haa (by simp [h])
  have h2a : a2 ≠ a := fun h => haa (by simp [h])
  have h3a : a3 ≠ a := fun h => haa (by simp [h])
  have hfar : ∀ t, s(a, t) ∈ E → t ≠ b ∧ t ≠ c ∧ t ≠ d := by
    intro t ht
    refine ⟨fun h => hab (h ▸ ht), fun h => hac (h ▸ ht), fun h => had (h ▸ ht)⟩
  obtain ⟨h1b, h1c, h1d⟩ := hfar a1 hm1.2
  obtain ⟨h2b, h2c, h2d⟩ := hfar a2 hm2.2
  obtain ⟨h3b, h3c, h3d⟩ := hfar a3 hm3.2
  have hua1 : s(u, a1) ∉ E := by rw [hmu]; simp [h1a, h1b, h1c, h1d]
  by_cases h23E : s(a2, a3) ∈ E
  · have e0 : nbrs E a = {a2, a3, u, a1} := by
      rw [hna]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    exact claim_R2 IH hE e0 h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13) (Ne.symm hm1.1)
      h23E hua1
  set X : Finset V := {u, a} with hX
  have h1X : a1 ∉ X := by simp [hX, hm1.1, h1a]
  have huX : u ∈ X := by simp [hX]
  have haX : a ∈ X := by simp [hX]
  set K := reach E X a1 with hK
  have hnotK : ∀ z ∈ K, z ≠ u ∧ z ≠ a := by
    intro z hz; exact ⟨fun h => reach_not_mem hz (h ▸ huX), fun h => reach_not_mem hz (h ▸ haX)⟩
  have hrpq : ∀ p q, p ≠ a2 → q ≠ a2 → s(a2, a3) ≠ s(p, q) := by
    intro p q hp hq h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hp h.symm
    · exact hq h.symm
  by_cases hbK : b ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hbK
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) hu hna
      hua hab' hac' had' hbc' hbd' hcd' h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13)
      hcd h23E (hrpq c d (Ne.symm h2c) (Ne.symm h2d))
  by_cases hcK : c ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hcK
    have e1 : nbrs E u = {a, c, b, d} := by rw [hu, Finset.insert_comm b c]
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 hna
      hua hac' hab' had' hbc'.symm hcd' hbd' h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13)
      hbd h23E (hrpq b d (Ne.symm h2b) (Ne.symm h2d))
  by_cases hdK : d ∈ K
  · obtain ⟨P, hP, hPE, hPX⟩ := reach_path hdK
    have e1 : nbrs E u = {a, d, b, c} := by
      rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
    exact claim_ua IH hE P hP hPE (fun h => hPX u h huX) (fun h => hPX a h haX) e1 hna
      hua had' hab' hac' hbd'.symm hcd'.symm hbc' h23 hm2.1 (Ne.symm h12) hm3.1 (Ne.symm h13)
      hbc h23E (hrpq b c (Ne.symm h2b) (Ne.symm h2c))
  have h1K : a1 ∈ K := mem_reach_self h1X
  refine claim_cut IH hE K a (fun h => (hnotK a h).2 rfl) ?_
    ⟨a1, h1K, a, by rw [mem_nbrs, Sym2.eq_swap]; exact hm1.2⟩ ⟨s(u, b), by rw [hmu]; simp, ?_⟩
  · intro z hz w hzw
    by_cases hwX : w ∈ X
    · rw [hX] at hwX; simp at hwX
      rcases hwX with rfl | rfl
      · exfalso
        have : z ∈ nbrs E w := by rw [mem_nbrs, Sym2.eq_swap]; exact hzw
        rw [hu] at this; simp at this
        rcases this with rfl | rfl | rfl | rfl
        · exact (hnotK _ hz).2 rfl
        · exact hbK hz
        · exact hcK hz
        · exact hdK hz
      · right; rfl
    · left; exact reach_closed hE hz hzw hwX
  · intro z hz hze; rw [Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact (hnotK _ hz).1 rfl
    · exact hbK hz


/-! ## closed components -/

lemma claim_closed {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (S : Finset V)
    (hS : S ⊆ supp E) (hcl : ∀ x ∈ S, ∀ w, s(x, w) ∈ E → w ∈ S)
    {D : Finset (Finset (Sym2 V))} (hD : IsDecomp D (E.filter (fun e => ∃ x ∈ S, x ∈ e)))
    (hb : 2 * D.card + 1 ≤ S.card) : Claim E := by
  classical
  set F := E.filter (fun e => ∃ x ∈ S, x ∈ e) with hF
  have hFE : F ⊆ E := Finset.filter_subset _ _
  have hnvS : S.card ≤ nv E := Finset.card_le_card hS
  by_cases h0 : E \ F = ∅
  · have : E = F := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp h0) hFE
    refine ⟨D, this ▸ hD, by omega⟩
  -- the rest
  have hfar : ∀ x t, s(x, t) ∈ E → t ∈ S → x ∈ S := by
    intro x t h ht; exact hcl t ht x (by rw [Sym2.eq_swap]; exact h)
  have hnS : ∀ x ∈ S, nbrs (E \ F) x = ∅ := by
    intro x hx; ext t
    simp only [mem_nbrs, Finset.mem_sdiff, hF, Finset.mem_filter, Finset.notMem_empty, iff_false,
      not_and]
    intro h h'; exact h' h ⟨x, hx, Sym2.mem_mk_left _ _⟩
  have hnO : ∀ x, x ∉ S → nbrs (E \ F) x = nbrs E x := by
    intro x hx; ext t
    simp only [mem_nbrs, Finset.mem_sdiff, hF, Finset.mem_filter, not_and]
    refine ⟨fun h => h.1, fun h => ⟨h, fun _ => ?_⟩⟩
    rintro ⟨z, hz, hze⟩
    rw [Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact hx hz
    · exact hx (hfar x z h hz)
  have hG : Good (E \ F) := by
    refine ⟨fun e he => hE.1 e (Finset.mem_sdiff.mp he).1, fun x => ?_⟩
    by_cases hx : x ∈ S
    · rw [hnS x hx]; simp
    · rw [hnO x hx]; exact hE.2 x
  have hlt : (E \ F).card < E.card := by
    have : F.Nonempty := by
      obtain ⟨x, hx⟩ : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨t, ht⟩ := (mem_supp.mp (hS hx))
      exact ⟨s(x, t), Finset.mem_filter.mpr ⟨by simpa using ht, x, hx, Sym2.mem_mk_left _ _⟩⟩
    obtain ⟨e, he⟩ := this
    exact Finset.card_lt_card (Finset.sdiff_ssubset hFE ⟨e, he⟩)
  obtain ⟨D2, hD2, hb2⟩ := IH _ hlt hG (Finset.nonempty_iff_ne_empty.mpr h0)
  obtain ⟨hU, hc⟩ := decomp_union hD hD2 Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hFE] at hU
  refine ⟨_, hU, ?_⟩
  have hs : supp (E \ F) ⊆ supp E \ S := by
    intro x hx
    rw [mem_supp] at hx
    rw [Finset.mem_sdiff, mem_supp]
    by_cases hxS : x ∈ S
    · rw [hnS x hxS] at hx; simp at hx
    · rw [hnO x hxS] at hx; exact ⟨hx, hxS⟩
  have h1 := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset hS] at h1
  unfold nv at hb2 hnvS ⊢
  omega


lemma path3_isPath {p q r : V} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : p ≠ r) :
    (SimpleGraph.Walk.cons (by simpa using h1 : (⊤ : SimpleGraph V).Adj p q)
      (SimpleGraph.Walk.cons (by simpa using h2 : (⊤ : SimpleGraph V).Adj q r)
        SimpleGraph.Walk.nil)).IsPath := by
  simp [SimpleGraph.Walk.cons_isPath_iff, h1, h2, h3]

lemma path4_isPath {p q r w : V} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : r ≠ w) (h4 : p ≠ r) (h5 : p ≠ w)
    (h6 : q ≠ w) :
    (SimpleGraph.Walk.cons (by simpa using h1 : (⊤ : SimpleGraph V).Adj p q)
      (SimpleGraph.Walk.cons (by simpa using h2 : (⊤ : SimpleGraph V).Adj q r)
        (SimpleGraph.Walk.cons (by simpa using h3 : (⊤ : SimpleGraph V).Adj r w)
        SimpleGraph.Walk.nil))).IsPath := by
  simp [SimpleGraph.Walk.cons_isPath_iff, h1, h2, h3, h4, h5, h6]

/-- K5 component -/
lemma claim_K5 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a b c d : V}
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnu : nbrs E u = {a, b, c, d}) (hna : nbrs E a = {u, b, c, d}) (hnb : nbrs E b = {u, a, c, d})
    (hnc : nbrs E c = {u, a, b, d}) (hnd : nbrs E d = {u, a, b, c}) : Claim E := by
  classical
  have hm : ∀ x t, s(x, t) ∈ E ↔ t ∈ nbrs E x := fun x t => by simp
  set S : Finset V := {u, a, b, c, d} with hSdef
  have hcl : ∀ x ∈ S, ∀ w, s(x, w) ∈ E → w ∈ S := by
    intro x hx w hw
    rw [hm] at hw
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hna] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hnb] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hnc] at hw; simp at hw; simp [hSdef]; tauto
    · rw [hnd] at hw; simp at hw; simp [hSdef]; tauto
  have hS : S ⊆ supp E := by
    intro x hx
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_supp]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hnu]; simp
    · rw [hna]; simp
    · rw [hnb]; simp
    · rw [hnc]; simp
    · rw [hnd]; simp
  have hP1 := path3_isPath hbc hcd hbd
  have hC1 := cyc_of_path _ hP1 (a := u) (b := a) (by simp [hub, huc, hud]) (by simp [hab, hac, had]) hua
  have hP2 := path3_isPath had.symm hac hcd.symm
  have hC2 := cyc_of_path _ hP2 (a := u) (b := b) (by simp [hua, huc, hud]) (by simp [hab.symm, hbc, hbd]) hub
  set C1 := insert s(u, a) (insert s(a, b) (insert s(d, u)
    (SimpleGraph.Walk.cons (by simpa using hbc : (⊤ : SimpleGraph V).Adj b c)
      (SimpleGraph.Walk.cons (by simpa using hcd : (⊤ : SimpleGraph V).Adj c d)
        SimpleGraph.Walk.nil)).edges.toFinset)) with hC1def
  set C2 := insert s(u, b) (insert s(b, d) (insert s(c, u)
    (SimpleGraph.Walk.cons (by simpa using had.symm : (⊤ : SimpleGraph V).Adj d a)
      (SimpleGraph.Walk.cons (by simpa using hac : (⊤ : SimpleGraph V).Adj a c)
        SimpleGraph.Walk.nil)).edges.toFinset)) with hC2def
  have hdisj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [hC1def, hC2def, Finset.mem_insert, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sym2.eq_iff] at h2 <;> grind
  obtain ⟨hD, hc⟩ := decomp_pair hC1 hC2 hdisj
  refine claim_closed IH hE S hS hcl (D := {C1, C2}) ?_ (by rw [hc]; simp [hSdef, hua, hub, huc,
    hud, hab, hac, had, hbc, hbd, hcd])
  convert hD using 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_union, hC1def, hC2def, Finset.mem_insert,
    SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons,
    List.toFinset_nil, Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨he, x, hx, hxe⟩
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    rw [hm] at he
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hna] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnb] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnc] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnd] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
  · intro h
    have hmem : e ∈ E := by
      rcases h with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
      all_goals first
        | (rw [hm, hnu]; simp) | (rw [hm, hna]; simp) | (rw [hm, hnb]; simp)
        | (rw [hm, hnc]; simp) | (rw [hm, hnd]; simp)
    refine ⟨hmem, ?_⟩
    rcases h with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
    all_goals first
      | exact ⟨_, by simp [hSdef], Sym2.mem_mk_left _ _⟩


/-- octahedron component -/
lemma claim_OCT {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a b c d w : V}
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (huw : u ≠ w) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (haw : a ≠ w) (hbc : b ≠ c) (hbd : b ≠ d) (hbw : b ≠ w)
    (hcd : c ≠ d) (hcw : c ≠ w) (hdw : d ≠ w)
    (hnu : nbrs E u = {a, b, c, d}) (hna : nbrs E a = {u, b, d, w}) (hnb : nbrs E b = {u, a, c, w})
    (hnc : nbrs E c = {u, b, d, w}) (hnd : nbrs E d = {u, a, c, w})
    (hnw : nbrs E w = {a, b, c, d}) : Claim E := by
  classical
  have hm : ∀ x t, s(x, t) ∈ E ↔ t ∈ nbrs E x := fun x t => by simp
  set S : Finset V := {u, a, b, c, d, w} with hSdef
  have hcl : ∀ x ∈ S, ∀ y, s(x, y) ∈ E → y ∈ S := by
    intro x hx y hy
    rw [hm] at hy
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hna] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnb] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnc] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnd] at hy; simp at hy; simp [hSdef]; tauto
    · rw [hnw] at hy; simp at hy; simp [hSdef]; tauto
  have hS : S ⊆ supp E := by
    intro x hx
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_supp]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu]; simp
    · rw [hna]; simp
    · rw [hnb]; simp
    · rw [hnc]; simp
    · rw [hnd]; simp
    · rw [hnw]; simp
  have hP1 := path4_isPath hbc hcw hdw.symm hbw hbd hcd
  have hC1 := cyc_of_path _ hP1 (a := u) (b := a) (by simp [hub, huc, hud, huw])
    (by simp [hab, hac, had, haw]) hua
  have hP2 := path4_isPath haw.symm had hcd.symm hdw.symm hcw.symm hac
  have hC2 := cyc_of_path _ hP2 (a := u) (b := b) (by simp [hua, huc, hud, huw])
    (by simp [hab.symm, hbc, hbd, hbw]) hub
  set C1 := insert s(u, a) (insert s(a, b) (insert s(d, u)
    (SimpleGraph.Walk.cons (by simpa using hbc : (⊤ : SimpleGraph V).Adj b c)
      (SimpleGraph.Walk.cons (by simpa using hcw : (⊤ : SimpleGraph V).Adj c w)
        (SimpleGraph.Walk.cons (by simpa using hdw.symm : (⊤ : SimpleGraph V).Adj w d)
        SimpleGraph.Walk.nil))).edges.toFinset)) with hC1def
  set C2 := insert s(u, b) (insert s(b, w) (insert s(c, u)
    (SimpleGraph.Walk.cons (by simpa using haw.symm : (⊤ : SimpleGraph V).Adj w a)
      (SimpleGraph.Walk.cons (by simpa using had : (⊤ : SimpleGraph V).Adj a d)
        (SimpleGraph.Walk.cons (by simpa using hcd.symm : (⊤ : SimpleGraph V).Adj d c)
        SimpleGraph.Walk.nil))).edges.toFinset)) with hC2def
  have hdisj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [hC1def, hC2def, Finset.mem_insert, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sym2.eq_iff] at h2 <;> grind
  obtain ⟨hD, hc⟩ := decomp_pair hC1 hC2 hdisj
  refine claim_closed IH hE S hS hcl (D := {C1, C2}) ?_ (by rw [hc]; simp [hSdef, hua, hub, huc,
    hud, huw, hab, hac, had, haw, hbc, hbd, hbw, hcd, hcw, hdw])
  convert hD using 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_union, hC1def, hC2def, Finset.mem_insert,
    SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons,
    List.toFinset_nil, Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨he, x, hx, hxe⟩
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    rw [hm] at he
    rw [hSdef] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hna] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnb] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnc] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnd] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
    · rw [hnw] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff]
  · intro h
    have hmem : e ∈ E := by
      rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals first
        | (rw [hm, hnu]; simp) | (rw [hm, hna]; simp) | (rw [hm, hnb]; simp)
        | (rw [hm, hnc]; simp) | (rw [hm, hnd]; simp) | (rw [hm, hnw]; simp)
    refine ⟨hmem, ?_⟩
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first
      | exact ⟨_, by simp [hSdef], Sym2.mem_mk_left _ _⟩


lemma nbrs_eq_four {E : Finset (Sym2 V)} (hE : Good E) {x p q r t : V}
    (hp : s(x, p) ∈ E) (hq : s(x, q) ∈ E) (hr : s(x, r) ∈ E) (ht : s(x, t) ∈ E)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t) :
    nbrs E x = {p, q, r, t} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simpa
  · have : ({p, q, r, t} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hpt]),
        Finset.card_insert_of_notMem (by simp [hqr, hqt]), Finset.card_pair hrt]
    rw [this]
    rcases hE.2 x with h | h | h <;> omega

lemma claim_K4 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) {u a b c d : V}
    (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∈ E) (hac : s(a, c) ∈ E) (had : s(a, d) ∈ E) (hbc : s(b, c) ∈ E)
    (hbd : s(b, d) ∈ E) (hcd : s(c, d) ∈ E) : Claim E := by
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hub : u ≠ b := fun h => huu (by simp [h])
  have huc : u ≠ c := fun h => huu (by simp [h])
  have hud : u ≠ d := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hau : s(a, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have hbu : s(b, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have hcu : s(c, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have hdu : s(d, u) ∈ E := by rw [Sym2.eq_swap, hmu]; simp
  have sw : ∀ x y, s(x, y) ∈ E → s(y, x) ∈ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  exact claim_K5 IH hE hua hub huc hud hab' hac' had' hbc' hbd' hcd' hu
    (nbrs_eq_four hE hau hab hac had hub huc hud hbc' hbd' hcd')
    (nbrs_eq_four hE hbu (sw _ _ hab) hbc hbd hua huc hud hac' had' hcd')
    (nbrs_eq_four hE hcu (sw _ _ hac) (sw _ _ hbc) hcd hua hub hud hab' had' hbd')
    (nbrs_eq_four hE hdu (sw _ _ had) (sw _ _ hbd) (sw _ _ hcd) hua hub huc hab' hac' hbc')

lemma claim_C4 {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : s(a, b) ∈ E) (hbc : s(b, c) ∈ E) (hcd : s(c, d) ∈ E) (hda : s(d, a) ∈ E)
    (hac : s(a, c) ∉ E) (hbd : s(b, d) ∉ E) : Claim E := by
  have sw : ∀ x y, s(x, y) ∈ E → s(y, x) ∈ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  have huu := not_mem_nbrs_self hE u
  rw [hu] at huu
  have hua : u ≠ a := fun h => huu (by simp [h])
  have hub : u ≠ b := fun h => huu (by simp [h])
  have huc : u ≠ c := fun h => huu (by simp [h])
  have hud : u ≠ d := fun h => huu (by simp [h])
  have hmu : ∀ t, s(u, t) ∈ E ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t; rw [← mem_nbrs, hu]; simp
  have hua' : s(u, a) ∈ E := by rw [hmu]; simp
  have hub' : s(u, b) ∈ E := by rw [hmu]; simp
  have huc' : s(u, c) ∈ E := by rw [hmu]; simp
  have hud' : s(u, d) ∈ E := by rw [hmu]; simp
  -- the fourth neighbour w of a
  have ha4 := deg_four hE hno2 (sw _ _ hua')
  obtain ⟨x3, x4, h34, h3u, h3b, h4u, h4b, hna0⟩ := nbrs_four (sw _ _ hua') hab hub ha4
  have hdm : d ∈ nbrs E a := by simpa using sw _ _ hda
  rw [hna0] at hdm; simp only [Finset.mem_insert, Finset.mem_singleton] at hdm
  obtain ⟨w, hna, hwu, hwb, hwd⟩ : ∃ w, nbrs E a = {u, b, d, w} ∧ w ≠ u ∧ w ≠ b ∧ w ≠ d := by
    rcases hdm with h | h | h | h
    · exact absurd h hud.symm
    · exact absurd h hbd'.symm
    · subst h; exact ⟨x4, by rw [hna0], h4u, h4b, h34.symm⟩
    · subst h; refine ⟨x3, by rw [hna0, Finset.pair_comm], h3u, h3b, h34⟩
  have hma : ∀ t, s(a, t) ∈ E ↔ t = u ∨ t = b ∨ t = d ∨ t = w := by
    intro t; rw [← mem_nbrs, hna]; simp
  have haw : s(a, w) ∈ E := by rw [hma]; simp
  have haa := not_mem_nbrs_self hE a
  rw [hna] at haa
  have hwa : w ≠ a := fun h => haa (by simp [h])
  have hwc : w ≠ c := fun h => hac (by rw [hma]; simp [h])
  by_cases hdw : s(d, w) ∉ E
  · exact claim_R2 IH hE hna hub hud (Ne.symm hwu) hbd' (Ne.symm hwb) (Ne.symm hwd) hub' hdw
  push Not at hdw
  by_cases hbw : s(b, w) ∉ E
  · have e0 : nbrs E a = {u, d, b, w} := by rw [hna, Finset.insert_comm b d]
    exact claim_R2 IH hE e0 hud hub (Ne.symm hwu) hbd'.symm (Ne.symm hwd) (Ne.symm hwb) hud' hbw
  push Not at hbw
  have hnb := nbrs_eq_four hE (sw _ _ hub') (sw _ _ hab) hbc hbw hua huc (Ne.symm hwu) hac'
    (Ne.symm hwa) (Ne.symm hwc)
  have hnd := nbrs_eq_four hE (sw _ _ hud') hda (sw _ _ hcd) hdw hua huc (Ne.symm hwu) hac'
    (Ne.symm hwa) (Ne.symm hwc)
  -- the fourth neighbour z of w
  have hw4 := deg_four hE hno2 (sw _ _ haw)
  obtain ⟨y3, y4, h34', h3a, h3b', h4a, h4b', hnw0⟩ := nbrs_four (sw _ _ haw) (sw _ _ hbw) hab' hw4
  have hdm' : d ∈ nbrs E w := by simpa using sw _ _ hdw
  rw [hnw0] at hdm'; simp only [Finset.mem_insert, Finset.mem_singleton] at hdm'
  obtain ⟨z, hnw, hza, hzb, hzd⟩ : ∃ z, nbrs E w = {a, b, d, z} ∧ z ≠ a ∧ z ≠ b ∧ z ≠ d := by
    rcases hdm' with h | h | h | h
    · exact absurd h had'.symm
    · exact absurd h hbd'.symm
    · subst h; exact ⟨y4, by rw [hnw0], h4a, h4b', h34'.symm⟩
    · subst h; refine ⟨y3, by rw [hnw0, Finset.pair_comm], h3a, h3b', h34'⟩
  by_cases hdz : s(d, z) ∉ E
  · exact claim_R2 IH hE hnw hab' had' (Ne.symm hza) hbd' (Ne.symm hzb) (Ne.symm hzd) hab hdz
  push Not at hdz
  have hz : z = c := by
    have : z ∈ nbrs E d := by simpa using hdz
    rw [hnd] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h
    · exfalso
      have : w ∈ nbrs E u := by
        rw [mem_nbrs, Sym2.eq_swap, ← mem_nbrs, hnw, h]; simp
      rw [hu] at this; simp at this
      rcases this with h' | h' | h' | h'
      · exact hwa h'
      · exact hwb h'
      · exact hwc h'
      · exact hwd h'
    · exact absurd h hza
    · exact h
    · exfalso
      have := not_mem_nbrs_self hE w
      rw [hnw, h] at this; simp at this
  subst hz
  have hwz : s(w, z) ∈ E := by rw [← mem_nbrs, hnw]; simp
  have hnc := nbrs_eq_four hE (sw _ _ huc') (sw _ _ hbc) hcd (sw _ _ hwz) hub hud hwu.symm hbd'
    hwb.symm hwd.symm
  exact claim_OCT IH hE hua hub huc hud hwu.symm hab' hac' had' hwa.symm hbc' hbd' hwb.symm hcd'
    hwc.symm hwd.symm hu hna hnb hnc hnd (by rw [hnw, Finset.pair_comm])


/-! ## dispatch and induction -/

lemma claim_reg {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E)
    (hno2 : ∀ w, (nbrs E w).card ≠ 2) {u a b c d : V} (hu : nbrs E u = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d) :
    Claim E := by
  have e_acbd : nbrs E u = {a, c, b, d} := by rw [hu, Finset.insert_comm b c]
  have e_adbc : nbrs E u = {a, d, b, c} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_cdab : nbrs E u = {c, d, a, b} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_bdac : nbrs E u = {b, d, a, c} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_bcad : nbrs E u = {b, c, a, d} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have e_abdc : nbrs E u = {a, b, d, c} := by rw [hu, Finset.pair_comm]
  have e_acdb : nbrs E u = {a, c, d, b} := by
    rw [hu]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; tauto
  have sw : ∀ x y, s(x, y) ∈ E → s(y, x) ∈ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  have swn : ∀ x y, s(x, y) ∉ E → s(y, x) ∉ E := fun x y h => by rw [Sym2.eq_swap]; exact h
  -- pairing ab | cd
  by_cases h1 : s(a, b) ∈ E ∧ s(c, d) ∉ E
  · exact claim_R2 IH hE hu hab' hac' had' hbc' hbd' hcd' h1.1 h1.2
  by_cases h1' : s(c, d) ∈ E ∧ s(a, b) ∉ E
  · exact claim_R2 IH hE e_cdab hcd' hac'.symm hbc'.symm had'.symm hbd'.symm hab' h1'.1 h1'.2
  -- pairing ac | bd
  by_cases h2 : s(a, c) ∈ E ∧ s(b, d) ∉ E
  · exact claim_R2 IH hE e_acbd hac' hab' had' hbc'.symm hcd' hbd' h2.1 h2.2
  by_cases h2' : s(b, d) ∈ E ∧ s(a, c) ∉ E
  · exact claim_R2 IH hE e_bdac hbd' hab'.symm hbc' had'.symm hcd'.symm hac' h2'.1 h2'.2
  -- pairing ad | bc
  by_cases h3 : s(a, d) ∈ E ∧ s(b, c) ∉ E
  · exact claim_R2 IH hE e_adbc had' hab' hac' hbd'.symm hcd'.symm hbc' h3.1 h3.2
  by_cases h3' : s(b, c) ∈ E ∧ s(a, d) ∉ E
  · exact claim_R2 IH hE e_bcad hbc' hab'.symm hbd' hac'.symm hcd' had' h3'.1 h3'.2
  have q1 : s(a, b) ∈ E ↔ s(c, d) ∈ E := by clear * - h1 h1'; tauto
  have q2 : s(a, c) ∈ E ↔ s(b, d) ∈ E := by clear * - h2 h2'; tauto
  have q3 : s(a, d) ∈ E ↔ s(b, c) ∈ E := by clear * - h3 h3'; tauto
  by_cases hab : s(a, b) ∈ E <;> by_cases hac : s(a, c) ∈ E <;> by_cases had : s(a, d) ∈ E
  · exact claim_K4 IH hE hu hab' hac' had' hbc' hbd' hcd' hab hac had (q3.mp had) (q2.mp hac)
      (q1.mp hab)
  · -- ab, cd, ac, bd edges; ad, bc not: C4 a-b-d-c
    exact claim_C4 IH hE hno2 e_abdc hab' had' hac' hbd' hbc' hcd'.symm hab (q2.mp hac)
      (sw _ _ (q1.mp hab)) (sw _ _ hac) had (fun h => had (q3.mpr h))
  · -- ab, cd, ad, bc edges; ac, bd not: C4 a-b-c-d
    exact claim_C4 IH hE hno2 hu hab' hac' had' hbc' hbd' hcd' hab (q3.mp had) (q1.mp hab)
      (sw _ _ had) hac (fun h => hac (q2.mpr h))
  · -- PM ab | cd
    exact claim_PM IH hE hno2 hu hab' hac' had' hbc' hbd' hcd' hab (q1.mp hab) hac had
      (fun h => had (q3.mpr h)) (fun h => hac (q2.mpr h))
  · -- ac, bd, ad, bc edges; ab, cd not: C4 a-c-b-d
    exact claim_C4 IH hE hno2 e_acbd hac' hab' had' hbc'.symm hcd' hbd' hac (sw _ _ (q3.mp had))
      (q2.mp hac) (sw _ _ had) hab (fun h => hab (q1.mpr h))
  · -- PM ac | bd
    exact claim_PM IH hE hno2 e_acbd hac' hab' had' hbc'.symm hcd' hbd' hac (q2.mp hac) hab had
      (fun h => had (q3.mpr (sw _ _ h))) (fun h => hab (q1.mpr h))
  · -- PM ad | bc
    exact claim_PM IH hE hno2 e_adbc had' hab' hac' hbd'.symm hcd'.symm hbc' had
      (q3.mp had) hab hac (fun h => hac (q2.mpr (sw _ _ h)))
      (fun h => hab (q1.mpr (sw _ _ h)))
  · exact claim_EMPTY IH hE hno2 hu hab' hac' had' hbc' hbd' hcd' hab (fun h => hab (q1.mpr h))
      hac had (fun h => had (q3.mpr h)) (fun h => hac (q2.mpr h))

lemma claim_step {E : Finset (Sym2 V)} (IH : IHfor E) (hE : Good E) (hne : E.Nonempty) :
    Claim E := by
  by_cases h2 : ∃ v, (nbrs E v).card = 2
  · obtain ⟨v, hv⟩ := h2
    obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp hv
    exact claim_deg2 IH hE hxy' hxy
  push Not at h2
  obtain ⟨e, he⟩ := hne
  obtain ⟨p, q⟩ := e
  have hpq : s(p, q) ∈ E := he
  have h4 := deg_four hE h2 hpq
  have hpm : q ∈ nbrs E p := by simpa using hpq
  have h3 : ((nbrs E p).erase q).card = 3 := by rw [Finset.card_erase_of_mem hpm, h4]
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := Finset.card_eq_three.mp h3
  have hnp : nbrs E p = {q, b, c, d} := by rw [← heq, Finset.insert_erase hpm]
  have hb : b ∈ (nbrs E p).erase q := by rw [heq]; simp
  have hc : c ∈ (nbrs E p).erase q := by rw [heq]; simp
  have hd : d ∈ (nbrs E p).erase q := by rw [heq]; simp
  simp only [Finset.mem_erase] at hb hc hd
  exact claim_reg IH hE h2 hnp (Ne.symm hb.1) (Ne.symm hc.1) (Ne.symm hd.1) hbc hbd hcd

theorem claim_all : ∀ (n : ℕ) (E : Finset (Sym2 V)), E.card = n → Good E → E.Nonempty →
    Claim E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hn hE hne
    refine claim_step ?_ hE hne
    intro E' hlt hG' hne'
    exact ih _ (hn ▸ hlt) E' rfl hG' hne'

end HajosJ

namespace GallaiLovaszR2H2R1H1

open scoped Sym2 Classical

section ListPathsAndCycles

variable {V : Type}

/-- Consecutive undirected edges along a vertex list. -/
def pathEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: pathEdges (b :: t)

/-- Edges of a closed cycle represented by its distinct vertex list `[v₀, ..., v_{k-1}]`. -/
def cycleEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => pathEdges (a :: b :: t) ++ [s((a :: b :: t).getLast (by simp), a)]

/-- A list represents a simple path (of length ≥ 1) in `G`. -/
def IsLPath (G : SimpleGraph V) (p : List V) : Prop :=
  2 ≤ p.length ∧ p.Nodup ∧ ∀ e ∈ pathEdges p, e ∈ G.edgeSet

/-- A list represents a simple cycle (of length ≥ 3) in `G`. -/
def IsLCycle (G : SimpleGraph V) (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ ∀ e ∈ cycleEdges c, e ∈ G.edgeSet

/-- All edges appearing in a decomposition `(P, C)` as a list. -/
def decompEdgeList (P C : List (List V)) : List (Sym2 V) :=
  P.flatMap pathEdges ++ C.flatMap cycleEdges

/-- `(P, C)` is a valid path-and-cycle edge decomposition of `G`. -/
def IsDecomp [Fintype V] (G : SimpleGraph V) (P C : List (List V)) : Prop :=
  (∀ p ∈ P, IsLPath G p) ∧
  (∀ c ∈ C, IsLCycle G c) ∧
  ((decompEdgeList P C : List (Sym2 V)) : Multiset (Sym2 V)) = G.edgeSet.toFinite.toFinset.val

lemma pathEdges_nil : pathEdges ([] : List V) = [] := rfl
lemma pathEdges_singleton (a : V) : pathEdges [a] = [] := rfl
lemma pathEdges_cons_cons (a b : V) (t : List V) :
    pathEdges (a :: b :: t) = s(a, b) :: pathEdges (b :: t) := rfl

lemma pathEdges_length (l : List V) : (pathEdges l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [pathEdges_cons_cons, List.length_cons, ih]
      omega

lemma pathEdges_append_cons (l : List V) (a : V) (r : List V) :
    pathEdges (l ++ a :: r) = pathEdges (l ++ [a]) ++ pathEdges (a :: r) := by
  induction l with
  | nil => simp [pathEdges]
  | cons x t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons y rest =>
      change s(x, y) :: pathEdges ((y :: rest) ++ a :: r) =
        s(x, y) :: (pathEdges ((y :: rest) ++ [a]) ++ pathEdges (a :: r))
      rw [ih]

lemma pathEdges_snoc (l : List V) (hl : l ≠ []) (b : V) :
    pathEdges (l ++ [b]) = pathEdges l ++ [s(l.getLast hl, b)] := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons y rest =>
      change s(x, y) :: pathEdges ((y :: rest) ++ [b]) =
        s(x, y) :: (pathEdges (y :: rest) ++ [s((x :: y :: rest).getLast hl, b)])
      rw [List.getLast_cons (List.cons_ne_nil y rest), ih (List.cons_ne_nil y rest)]

lemma pathEdges_reverse (l : List V) :
    pathEdges l.reverse = (pathEdges l).reverse := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      have hne : (b :: r).reverse ≠ [] := by simp
      rw [List.reverse_cons, pathEdges_snoc _ hne a, ih, pathEdges_cons_cons]
      have hlast : (b :: r).reverse.getLast hne = b := by simp
      rw [hlast, Sym2.eq_swap, List.reverse_cons]

private lemma pathEdges_reverse_perm (l : List V) :
    (pathEdges l.reverse).Perm (pathEdges l) := by
  rw [pathEdges_reverse]
  exact List.reverse_perm _

private lemma mem_pathEdges_iff_exists_adj (l : List V) (e : Sym2 V) :
    e ∈ pathEdges l ↔ ∃ i : ℕ, ∃ h : i + 1 < l.length,
      e = s(l[i]'(by omega), l[i + 1]'h) := by
  induction l with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b r =>
      rw [pathEdges_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, h, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simpa using Nat.succ_lt_succ h, rfl⟩
      · rintro ⟨i, h, rfl⟩
        cases i with
        | zero => left; rfl
        | succ j =>
          right
          exact ⟨j, by simpa using Nat.lt_of_succ_lt_succ h, rfl⟩

private lemma mem_support_of_mem_pathEdges {l : List V} {u v : V}
    (h : s(u, v) ∈ pathEdges l) : u ∈ l ∧ v ∈ l := by
  rw [mem_pathEdges_iff_exists_adj] at h
  rcases h with ⟨i, hi, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩

private lemma mem_support_of_mem_cycleEdges {c : List V} {u v : V}
    (h : s(u, v) ∈ cycleEdges c) : u ∈ c ∧ v ∈ c := by
  cases c with
  | nil => simp [cycleEdges] at h
  | cons a t =>
    cases t with
    | nil => simp [cycleEdges] at h
    | cons b r =>
      simp only [cycleEdges, List.mem_append, List.mem_singleton] at h
      rcases h with h1 | h2
      · exact mem_support_of_mem_pathEdges h1
      · rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.getLast_mem _, List.mem_cons_self⟩
        · exact ⟨List.mem_cons_self, List.getLast_mem _⟩

/- Bridge from `IsLPath` / `IsLCycle` to `SimpleGraph.Path` and `SimpleGraph.Walk.IsCycle`. -/

private def listToWalk (G : SimpleGraph V) :
    (l : List V) → (hl : l ≠ []) → (∀ e ∈ pathEdges l, e ∈ G.edgeSet) →
      G.Walk (l.head hl) (l.getLast hl)
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => .nil
  | a :: b :: t, _, hadj =>
    let hab : G.Adj a b := hadj s(a, b) (by simp [pathEdges])
    let rest := listToWalk G (b :: t) (by simp) (fun e he => hadj e (by simp [pathEdges, he]))
    .cons hab rest

private lemma listToWalk_support (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) :
    (listToWalk G l hl hadj).support = l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [listToWalk]
      exact congrArg (a :: ·) (ih (by simp) _)

private lemma listToWalk_edges (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) :
    (listToWalk G l hl hadj).edges = pathEdges l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [listToWalk, pathEdges_cons_cons]
      exact congrArg (s(a, b) :: ·) (ih (by simp) _)

private lemma listToWalk_isPath (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hnodup : l.Nodup) (hadj : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) :
    (listToWalk G l hl hadj).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, listToWalk_support]
  exact hnodup

def lpathToSigma (G : SimpleGraph V) (p : List V) (hp : IsLPath G p) :
    Σ u v, G.Path u v :=
  have hne : p ≠ [] := by
    intro h; rw [h] at hp; exact absurd hp.1 (by simp)
  ⟨p.head hne, p.getLast hne,
    ⟨listToWalk G p hne hp.2.2, listToWalk_isPath G p hne hp.2.1 hp.2.2⟩⟩

lemma lpathToSigma_edges (G : SimpleGraph V) (p : List V) (hp : IsLPath G p) :
    (lpathToSigma G p hp).2.2.val.edges = pathEdges p := by
  unfold lpathToSigma
  exact listToWalk_edges G p _ hp.2.2

private lemma exists_lcycle_sigma (G : SimpleGraph V) (c : List V) (hc : IsLCycle G c) :
    ∃ s : Σ u, {w : G.Walk u u // w.IsCycle}, s.2.val.edges = cycleEdges c := by
  cases c with
  | nil => exact absurd hc.1 (by simp)
  | cons a t =>
    cases t with
    | nil => exact absurd hc.1 (by simp)
    | cons b r =>
      rcases hc with ⟨hlen, hnodup, hadj⟩
      have hne : a :: b :: r ≠ [] := List.cons_ne_nil _ _
      have hpathAdj : ∀ e ∈ pathEdges (a :: b :: r), e ∈ G.edgeSet :=
        fun e he => hadj e (by simp [cycleEdges, he])
      have hclose : G.Adj ((a :: b :: r).getLast hne) a :=
        hadj s((a :: b :: r).getLast hne, a) (by simp [cycleEdges])
      let pWalk : G.Walk a ((a :: b :: r).getLast hne) := listToWalk G (a :: b :: r) hne hpathAdj
      let w : G.Walk a a := pWalk.append (.cons hclose .nil)
      have hw_edges : w.edges = cycleEdges (a :: b :: r) := by
        have h1 : w.edges = pWalk.edges ++ (SimpleGraph.Walk.cons hclose SimpleGraph.Walk.nil).edges :=
          SimpleGraph.Walk.edges_append pWalk _
        rw [h1]
        have h2 : pWalk.edges = pathEdges (a :: b :: r) := listToWalk_edges G (a :: b :: r) hne hpathAdj
        rw [h2]
        rfl
      have hw_supp : w.support = (a :: b :: r) ++ [a] := by
        have h1 : w.support = pWalk.support ++ (SimpleGraph.Walk.cons hclose SimpleGraph.Walk.nil).support.tail :=
          SimpleGraph.Walk.support_append pWalk _
        rw [h1]
        have h2 : pWalk.support = a :: b :: r := listToWalk_support G (a :: b :: r) hne hpathAdj
        rw [h2]
        rfl
      have hne_nil : w ≠ SimpleGraph.Walk.nil := by
        intro hnil
        have := congrArg List.length hw_edges
        rw [hnil] at this
        simp [cycleEdges, pathEdges_length] at this
      have hsupp_tail : w.support.tail.Nodup := by
        rw [hw_supp]
        change ((b :: r) ++ [a]).Nodup
        have hbr_nodup : (b :: r).Nodup := (List.nodup_cons.mp hnodup).2
        have ha_not : a ∉ b :: r := (List.nodup_cons.mp hnodup).1
        rw [List.nodup_append]
        exact ⟨hbr_nodup, List.nodup_singleton a, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; intro h; exact ha_not (h ▸ hx)⟩
      have hedges_nodup : w.edges.Nodup := by
        rw [hw_edges]
        have hpe_nodup : (pathEdges (a :: b :: r)).Nodup := by
          rw [← listToWalk_edges G (a :: b :: r) hne hpathAdj]
          exact (listToWalk_isPath G (a :: b :: r) hne hnodup hpathAdj).edges_nodup
        rw [cycleEdges, List.nodup_append]
        refine ⟨hpe_nodup, List.nodup_singleton _, fun e he e' he' => ?_⟩
        simp only [List.mem_singleton] at he'
        subst he'
        intro heq
        subst heq
        rw [mem_pathEdges_iff_exists_adj] at he
        rcases he with ⟨i, hi, heq⟩
        have hlast_idx : (a :: b :: r).getLast hne = (a :: b :: r)[(a :: b :: r).length - 1]'(by simp) :=
          List.getLast_eq_getElem hne
        rw [hlast_idx, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change (a :: b :: r)[0]'(by simp) = (a :: b :: r)[i + 1]'hi at h2
          have := hnodup.getElem_inj_iff.mp h2
          omega
        · change (a :: b :: r)[0]'(by simp) = (a :: b :: r)[i]'(by omega) at h2
          have hi0 : 0 = i := hnodup.getElem_inj_iff.mp h2
          have hi1 : (a :: b :: r).length - 1 = i + 1 := hnodup.getElem_inj_iff.mp h1
          omega
      exact ⟨⟨a, ⟨w, { edges_nodup := hedges_nodup, ne_nil := hne_nil, support_nodup := hsupp_tail }⟩⟩,
        hw_edges⟩

private theorem bridge_decomp [Fintype V] (J : SimpleGraph V)
    (P C : List (List V)) (hD : IsDecomp J P C)
    (hbound : 2 * (P.length + C.length) ≤ Fintype.card V + 1) :
    ∃ (P' : List (Σ u v, J.Path u v)) (C' : List (Σ u, {w : J.Walk u u // w.IsCycle})),
      2 * (P'.length + C'.length) ≤ Fintype.card V + 1 ∧
      ((P'.flatMap (fun p => p.2.2.val.edges) ++ C'.flatMap (fun c => c.2.val.edges) : List _) :
        Multiset _) = J.edgeSet.toFinite.toFinset.val := by
  let P' : List (Σ u v, J.Path u v) := P.attach.map (fun ⟨p, hp⟩ => lpathToSigma J p (hD.1 p hp))
  let C' : List (Σ u, {w : J.Walk u u // w.IsCycle}) :=
    C.attach.map (fun ⟨c, hc⟩ => Classical.choose (exists_lcycle_sigma J c (hD.2.1 c hc)))
  refine ⟨P', C', ?_, ?_⟩
  · simpa [P', C'] using hbound
  · have hPeq : P'.flatMap (fun p => p.2.2.val.edges) = P.flatMap pathEdges := by
      simp only [P', List.flatMap_map]
      trans P.attach.flatMap (fun x => pathEdges x.1)
      · congr 1; funext ⟨p, hp⟩; exact lpathToSigma_edges J p (hD.1 p hp)
      · rw [← List.flatMap_map, List.map_attach_eq_pmap]
        simp
    have hCeq : C'.flatMap (fun c => c.2.val.edges) = C.flatMap cycleEdges := by
      simp only [C', List.flatMap_map]
      trans C.attach.flatMap (fun x => cycleEdges x.1)
      · congr 1; funext ⟨c, hc⟩; exact Classical.choose_spec (exists_lcycle_sigma J c (hD.2.1 c hc))
      · rw [← List.flatMap_map, List.map_attach_eq_pmap]
        simp
    rw [hPeq, hCeq]
    exact hD.2.2

end ListPathsAndCycles

section ParityAndSplitting

noncomputable section

variable {V : Type}

/-- Count of edges in an edge list `es` incident to vertex `x`. -/
private def incCount (es : List (Sym2 V)) (x : V) : ℕ :=
  (es.filter (fun e => decide (x ∈ e))).length

private lemma incCount_nil (x : V) : incCount ([] : List (Sym2 V)) x = 0 := rfl

private lemma incCount_cons (e : Sym2 V) (es : List (Sym2 V)) (x : V) :
    incCount (e :: es) x = (if x ∈ e then 1 else 0) + incCount es x := by
  unfold incCount
  by_cases hx : x ∈ e <;> simp [hx, Nat.add_comm]

private lemma incCount_append (es₁ es₂ : List (Sym2 V)) (x : V) :
    incCount (es₁ ++ es₂) x = incCount es₁ x + incCount es₂ x := by
  unfold incCount
  rw [List.filter_append, List.length_append]

private lemma incCount_flatMap {α : Type} (L : List α) (f : α → List (Sym2 V)) (x : V) :
    incCount (L.flatMap f) x = (L.map (fun a => incCount (f a) x)).sum := by
  induction L with
  | nil => simp [incCount]
  | cons a t ih =>
    simp only [List.flatMap_cons, incCount_append, List.map_cons, List.sum_cons, ih]

private lemma incCount_perm {es₁ es₂ : List (Sym2 V)} (h : es₁.Perm es₂) (x : V) :
    incCount es₁ x = incCount es₂ x := by
  unfold incCount
  exact (h.filter _).length_eq

/-- For a nodup list `p` of length ≥ 2, the incidence count of `x` in `pathEdges p` is:
`1` if `x` is an endpoint, `2` if `x` is internal, `0` if `x ∉ p`. -/
private lemma incCount_pathEdges {p : List V} (hlen : 2 ≤ p.length) (hnodup : p.Nodup) (x : V) :
    incCount (pathEdges p) x =
      (if x = p.head (by intro h; rw [h] at hlen; simp at hlen) then 1 else 0) +
      (if x = p.getLast (by intro h; rw [h] at hlen; simp at hlen) then 1 else 0) +
      (if x ∈ p ∧ x ≠ p.head (by intro h; rw [h] at hlen; simp at hlen) ∧
          x ≠ p.getLast (by intro h; rw [h] at hlen; simp at hlen) then 2 else 0) := by
  induction p with
  | nil => simp at hlen
  | cons a t ih =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      rcases List.nodup_cons.mp hnodup with ⟨ha_not, hbr_nodup⟩
      cases r with
      | nil =>
        have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
        simp only [pathEdges_cons_cons, pathEdges_singleton, incCount_cons, incCount_nil,
          List.head_cons, List.getLast_cons (List.cons_ne_nil b []), List.getLast_singleton,
          Sym2.mem_iff, List.mem_cons, List.not_mem_nil, or_false]
        by_cases hxa : x = a
        · subst hxa; simp [hab]
        · by_cases hxb : x = b
          · subst hxb; simp [Ne.symm hab]
          · simp [hxa, hxb]
      | cons c rest =>
        have hbr_len : 2 ≤ (b :: c :: rest).length := by simp
        have hih := ih hbr_len hbr_nodup
        rw [pathEdges_cons_cons, incCount_cons, hih]
        have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
        have ha_not_cr : a ∉ c :: rest := fun h => ha_not (List.mem_cons_of_mem _ h)
        have hb_not_cr : b ∉ c :: rest := (List.nodup_cons.mp hbr_nodup).1
        have ha_last : a ≠ (c :: rest).getLast (List.cons_ne_nil c rest) :=
          fun h => ha_not_cr (h ▸ List.getLast_mem _)
        have hb_last : b ≠ (c :: rest).getLast (List.cons_ne_nil c rest) :=
          fun h => hb_not_cr (h ▸ List.getLast_mem _)
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b (c :: rest)),
          List.getLast_cons (List.cons_ne_nil c rest), Sym2.mem_iff, List.mem_cons]
        by_cases hxa : x = a
        · subst hxa
          simp [hab, ha_last]
          exact ⟨fun h => ha_not_cr (h ▸ List.mem_cons_self),
            fun h => ha_not_cr (List.mem_cons_of_mem _ h)⟩
        · by_cases hxb : x = b
          · subst hxb
            simp [Ne.symm hab, hb_last]
          · by_cases hxl : x = (c :: rest).getLast (List.cons_ne_nil c rest)
            · subst hxl
              simp [Ne.symm ha_last, Ne.symm hb_last]
            · by_cases hxm : x ∈ c :: rest
              · simp [hxa, hxb, hxl]
              · simp [hxa, hxb, hxl]

/-- For a simple cycle `c`, every vertex has even incidence count (0 or 2). -/
private lemma even_incCount_cycleEdges {c : List V} (hlen : 3 ≤ c.length) (hnodup : c.Nodup)
    (x : V) : Even (incCount (cycleEdges c) x) := by
  cases c with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      have hne : a :: b :: r ≠ [] := List.cons_ne_nil _ _
      have hbr : b :: r ≠ [] := List.cons_ne_nil _ _
      have hlen2 : 2 ≤ (a :: b :: r).length := by omega
      have hne_al : a ≠ (b :: r).getLast hbr := by
        rcases List.nodup_cons.mp hnodup with ⟨ha_not, _⟩
        exact fun h => ha_not (h ▸ List.getLast_mem _)
      simp only [cycleEdges, incCount_append, incCount_cons, incCount_nil, Sym2.mem_iff]
      rw [incCount_pathEdges hlen2 hnodup x]
      simp only [List.head_cons, List.getLast_cons hbr]
      by_cases hxa : x = a
      · subst hxa; simp [hne_al]
      · by_cases hxl : x = (b :: r).getLast hbr
        · subst hxl; simp [Ne.symm hne_al]
        · by_cases hxm : x ∈ a :: b :: r
          · simp [hxa, hxl, hxm]
          · simp [hxa, hxl, hxm]

/-- Whether a path `p` (assumed length ≥ 2) has `x` as its left (`false`) or right (`true`) endpoint. -/
private def pathEnd (p : List V) (hp : p ≠ []) (side : Bool) : V :=
  if side then p.getLast hp else p.head hp

/-- Number of path-ends of `P` located at vertex `x`. -/
def endCount (P : List (List V)) (x : V) : ℕ :=
  (P.map (fun p =>
    match p with
    | [] => 0
    | a :: t => (if x = a then 1 else 0) + (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0))).sum

private lemma endCount_eq_card_ends (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (x : V) :
    endCount P x = (Finset.univ.filter (fun ps : Fin P.length × Bool =>
      pathEnd (P[ps.1.val]'ps.1.isLt)
        (by have := hP _ (List.getElem_mem ps.1.isLt); intro h; rw [h] at this; simp at this)
        ps.2 = x)).card := by
  induction P with
  | nil => simp [endCount]
  | cons p ps ih =>
    have hp2 : 2 ≤ p.length := hP p List.mem_cons_self
    have hps2 : ∀ q ∈ ps, 2 ≤ q.length := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    cases p with
    | nil => simp at hp2
    | cons a t =>
      change ((if x = a then 1 else 0) +
        (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) + endCount ps x = _
      rw [ih hps2]
      have hcard :
          (Finset.univ.filter (fun q : Fin ((a :: t) :: ps).length × Bool =>
            pathEnd (((a :: t) :: ps)[q.1.val]'q.1.isLt)
              (by have := hP _ (List.getElem_mem q.1.isLt); intro h; rw [h] at this; simp at this)
              q.2 = x)).card =
          ((if x = a then 1 else 0) +
            (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) +
          (Finset.univ.filter (fun q : Fin ps.length × Bool =>
            pathEnd (ps[q.1.val]'q.1.isLt)
              (by have := hps2 _ (List.getElem_mem q.1.isLt); intro h; rw [h] at this; simp at this)
              q.2 = x)).card := by
        rw [Finset.card_filter, Finset.card_filter]
        rw [Fintype.sum_prod_type]
        change (∑ i : Fin (ps.length + 1), ∑ b : Bool,
          if pathEnd (((a :: t) :: ps)[i.val]'i.isLt) _ b = x then 1 else 0) = _
        rw [Fin.sum_univ_succ, Fintype.sum_prod_type]
        congr 1
        · simp only [Fin.val_zero, List.getElem_cons_zero, Fintype.sum_bool, pathEnd,
            List.head_cons, ↓reduceIte]
          by_cases h1 : x = a <;> by_cases h2 : x = (a :: t).getLast (List.cons_ne_nil _ _) <;>
            simp [h1, h2, eq_comm, Nat.add_comm]
      exact hcard.symm

/-- Incidence count of `x` in `G.edgeFinset.val` equals `G.degree x`. -/
private lemma incCount_edgeFinset [Fintype V] (G : SimpleGraph V) (es : List (Sym2 V))
    (hes : (es : Multiset (Sym2 V)) = G.edgeSet.toFinite.toFinset.val) (x : V) :
    incCount es x = G.degree x := by
  have h1 : (incCount es x : ℕ) =
      (Multiset.filter (fun e : Sym2 V => x ∈ e) (es : Multiset (Sym2 V))).card := by
    unfold incCount
    rw [Multiset.filter_coe, Multiset.coe_card]
  rw [h1, hes]
  have h2 : (Multiset.filter (fun e : Sym2 V => x ∈ e) G.edgeSet.toFinite.toFinset.val).card =
      (G.edgeSet.toFinite.toFinset.filter (fun e : Sym2 V => x ∈ e)).card := rfl
  rw [h2]
  have h3 : G.edgeSet.toFinite.toFinset.filter (fun e : Sym2 V => x ∈ e) = G.incidenceFinset x := by
    ext e
    simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  rw [h3, SimpleGraph.card_incidenceFinset_eq_degree]

/-- Degree parity in any valid decomposition: `G.degree x ≡ endCount P x (mod 2)`. -/
lemma degree_parity_endCount [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) (x : V) :
    G.degree x % 2 = endCount P x % 2 := by
  rw [← incCount_edgeFinset G (decompEdgeList P C) hD.2.2 x]
  unfold decompEdgeList
  rw [incCount_append, incCount_flatMap, incCount_flatMap]
  have hCeven : Even (C.map (fun c => incCount (cycleEdges c) x)).sum := by
    have hall : ∀ c ∈ C, Even (incCount (cycleEdges c) x) := fun c hc =>
      even_incCount_cycleEdges (hD.2.1 c hc).1 (hD.2.1 c hc).2.1 x
    clear hD
    induction C with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hall c List.mem_cons_self).add (ih fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
  have hPmod : (P.map (fun p => incCount (pathEdges p) x)).sum % 2 = endCount P x % 2 := by
    have hall : ∀ p ∈ P, IsLPath G p := hD.1
    clear hD hCeven
    induction P with
    | nil => simp [endCount]
    | cons p ps ih =>
      have hp := hall p List.mem_cons_self
      have hps := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      cases p with
      | nil => exact absurd hp.1 (by simp)
      | cons a t =>
        change (incCount (pathEdges (a :: t)) x +
          (ps.map (fun p => incCount (pathEdges p) x)).sum) % 2 =
          (((if x = a then 1 else 0) +
            (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) +
            endCount ps x) % 2
        have hinc := incCount_pathEdges hp.1 hp.2.1 x
        simp only [List.head_cons] at hinc
        have hhead_mod : incCount (pathEdges (a :: t)) x % 2 =
            ((if x = a then 1 else 0) +
              (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) % 2 := by
          rw [hinc]
          by_cases h1 : x = a <;>
            by_cases h2 : x = (a :: t).getLast (List.cons_ne_nil _ _) <;>
            by_cases h3 : x ∈ a :: t <;>
            simp [h1, h2, h3]
        omega
  rcases hCeven with ⟨k, hk⟩
  omega

/-- Every odd-degree vertex has at least one path endpoint in any valid decomposition. -/
lemma endCount_pos_of_odd_degree [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) {x : V} (hodd : Odd (G.degree x)) :
    1 ≤ endCount P x := by
  have hpar := degree_parity_endCount hD x
  rcases hodd with ⟨k, hk⟩
  omega

/-- In any valid decomposition, the combined edge list is duplicate-free (`Nodup`). -/
private lemma decompEdgeList_nodup [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) : (decompEdgeList P C).Nodup := by
  rw [← Multiset.coe_nodup, hD.2.2]
  exact G.edgeSet.toFinite.toFinset.nodup

/-- Splitting a path `p` at an internal vertex `v`: `p = L ++ v :: R` with `L ≠ []` and `R ≠ []`. -/
private lemma split_internal_vertex {p : List V} (hne : p ≠ [])
    {v : V} (hv : v ∈ p) (hhead : v ≠ p.head hne) (hlast : v ≠ p.getLast hne) :
    ∃ L R : List V, L ≠ [] ∧ R ≠ [] ∧ p = L ++ v :: R := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hv
  refine ⟨L, R, ?_, ?_, rfl⟩
  · intro hL; subst hL; exact hhead rfl
  · intro hR; subst hR
    have : (L ++ [v]).getLast hne = v := List.getLast_append_singleton L
    exact hlast this.symm

private lemma pathEdges_cons_ne_nil (v : V) (R : List V) (hR : R ≠ []) :
    pathEdges (v :: R) = s(v, R.head hR) :: pathEdges R := by
  cases R with
  | nil => exact absurd rfl hR
  | cons r0 rs => rfl

/-- Reversing the left half `L` of `L ++ v :: R` keeps `Nodup`, keeps the same right half,
and replaces edge `s(L.getLast, v)` with `s(L.head, v)` in the edge multiset. -/
private lemma rotate_left_edges (L R : List V) (hL : L ≠ []) (v : V) :
    (pathEdges (L.reverse ++ v :: R) : Multiset (Sym2 V)) + {s(L.getLast hL, v)} =
    (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) + {s(L.head hL, v)} := by
  have hLr : L.reverse ≠ [] := by simpa using hL
  rw [pathEdges_append_cons L.reverse v R, pathEdges_append_cons L v R]
  rw [pathEdges_snoc L.reverse hLr v, pathEdges_snoc L hL v]
  have hlast_rev : L.reverse.getLast hLr = L.head hL := List.getLast_reverse hLr
  rw [hlast_rev]
  have hperm : (pathEdges L.reverse : Multiset (Sym2 V)) = (pathEdges L : Multiset (Sym2 V)) :=
    Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm L)
  simp only [← Multiset.coe_add, hperm, Multiset.coe_singleton]
  ac_rfl

/-- Reversing the right half `R` of `L ++ v :: R` replaces edge `s(v, R.head)` with `s(v, R.getLast)`. -/
private lemma rotate_right_edges (L R : List V) (hR : R ≠ []) (v : V) :
    (pathEdges (L ++ v :: R.reverse) : Multiset (Sym2 V)) + {s(v, R.head hR)} =
    (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) + {s(v, R.getLast hR)} := by
  have hRr : R.reverse ≠ [] := by simpa using hR
  rw [pathEdges_append_cons L v R.reverse, pathEdges_append_cons L v R]
  rw [pathEdges_cons_ne_nil v R hR, pathEdges_cons_ne_nil v R.reverse hRr, List.head_reverse hRr]
  have hperm : (pathEdges R.reverse : Multiset (Sym2 V)) = (pathEdges R : Multiset (Sym2 V)) :=
    Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm R)
  have hcons1 : ((s(v, R.getLast hR) :: pathEdges R.reverse : List (Sym2 V)) : Multiset (Sym2 V)) =
      {s(v, R.getLast hR)} + (pathEdges R.reverse : Multiset (Sym2 V)) := by
    rw [Multiset.singleton_add]; rfl
  have hcons2 : ((s(v, R.head hR) :: pathEdges R : List (Sym2 V)) : Multiset (Sym2 V)) =
      {s(v, R.head hR)} + (pathEdges R : Multiset (Sym2 V)) := by
    rw [Multiset.singleton_add]; rfl
  simp only [← Multiset.coe_add, hcons1, hcons2, hperm]
  ac_rfl

/-- Reversing both halves `L` and `R` simultaneously replaces `{s(L.getLast, v), s(v, R.head)}`
with `{s(L.head, v), s(v, R.getLast)}`. -/
private lemma rotate_both_edges (L R : List V) (hL : L ≠ []) (hR : R ≠ []) (v : V) :
    (pathEdges (L.reverse ++ v :: R.reverse) : Multiset (Sym2 V)) +
        {s(L.getLast hL, v)} + {s(v, R.head hR)} =
    (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) +
        {s(L.head hL, v)} + {s(v, R.getLast hR)} := by
  have h1 := rotate_left_edges L R.reverse hL v
  have h2 := rotate_right_edges L R hR v
  calc
    (pathEdges (L.reverse ++ v :: R.reverse) : Multiset (Sym2 V)) +
        {s(L.getLast hL, v)} + {s(v, R.head hR)}
      = ((pathEdges (L ++ v :: R.reverse) : Multiset (Sym2 V)) + {s(L.head hL, v)}) +
        {s(v, R.head hR)} := by rw [h1]
    _ = ((pathEdges (L ++ v :: R.reverse) : Multiset (Sym2 V)) + {s(v, R.head hR)}) +
        {s(L.head hL, v)} := by ac_rfl
    _ = ((pathEdges (L ++ v :: R) : Multiset (Sym2 V)) + {s(v, R.getLast hR)}) +
        {s(L.head hL, v)} := by rw [h2]
    _ = (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) +
        {s(L.head hL, v)} + {s(v, R.getLast hR)} := by ac_rfl

private lemma nodup_rotate_sides {L R : List V} {v : V}
    (h : (L ++ v :: R).Nodup) (revL revR : Bool) :
    ((if revL then L.reverse else L) ++ v :: (if revR then R.reverse else R)).Nodup := by
  rw [List.nodup_append] at h ⊢
  rcases h with ⟨hL, hvR, hdisj⟩
  rcases List.nodup_cons.mp hvR with ⟨hv_not, hR⟩
  refine ⟨?_, ?_, ?_⟩
  · cases revL <;> simpa using hL
  · rw [List.nodup_cons]
    cases revR <;> simp [hv_not, hR]
  · intro a ha b hb
    have ha' : a ∈ L := by cases revL <;> simpa using ha
    have hb' : b ∈ v :: R := by cases revR <;> simpa using hb
    exact hdisj a ha' b hb'

end

end ParityAndSplitting

/- Section 3: Rotation Graph, Predecessor Uniqueness, Disjoint Reachability, and Chains -/
section RotationGraph

open scoped Classical

variable {V : Type}

private lemma split_unique_of_nodup {L₁ R₁ L₂ R₂ : List V} {v : V}
    (hnodup : (L₁ ++ v :: R₁).Nodup) (heq : L₁ ++ v :: R₁ = L₂ ++ v :: R₂) :
    L₁ = L₂ ∧ R₁ = R₂ := by
  have hlen : L₁.length = L₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (L₁ ++ v :: R₁)[L₁.length]'(by simp) = (L₂ ++ v :: R₂)[L₁.length]'(by simp; omega) := by
        simp only [heq]
      rw [List.getElem_append_right (Nat.le_refl _)] at hget
      rw [List.getElem_append_left hlt] at hget
      simp only [Nat.sub_self, List.getElem_cons_zero] at hget
      have hvL₂ : v ∈ L₂ := by rw [hget]; exact List.getElem_mem hlt
      rw [heq, List.nodup_append] at hnodup
      exact hnodup.2.2 v hvL₂ v List.mem_cons_self rfl
    · have hget : (L₁ ++ v :: R₁)[L₂.length]'(by simp; omega) = (L₂ ++ v :: R₂)[L₂.length]'(by simp) := by
        simp only [heq]
      rw [List.getElem_append_left hgt] at hget
      rw [List.getElem_append_right (Nat.le_refl _)] at hget
      simp only [Nat.sub_self, List.getElem_cons_zero] at hget
      have hvL₁ : v ∈ L₁ := by rw [← hget]; exact List.getElem_mem hgt
      rw [List.nodup_append] at hnodup
      exact hnodup.2.2 v hvL₁ v List.mem_cons_self rfl
  have ⟨hL, hvR⟩ := List.append_inj heq hlen
  exact ⟨hL, List.cons.inj hvR |>.2⟩

private lemma nodup_flatMap_getElem_eq {α β : Type} {L : List α} {f : α → List β}
    (hnd : (L.flatMap f).Nodup) {i j : Fin L.length} {x : β}
    (hi : x ∈ f (L[i.val]'i.isLt)) (hj : x ∈ f (L[j.val]'j.isLt)) :
    i = j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp only [Fin.val_zero, List.getElem_cons_zero] at hi
        simp only [Fin.val_succ, List.getElem_cons_succ] at hj
        have hmem : x ∈ t.flatMap f := List.mem_flatMap.mpr ⟨t[j'.val]'j'.isLt, List.getElem_mem j'.isLt, hj⟩
        exact absurd rfl (hnd.2.2 x hi x hmem)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_succ, List.getElem_cons_succ] at hi
        simp only [Fin.val_zero, List.getElem_cons_zero] at hj
        have hmem : x ∈ t.flatMap f := List.mem_flatMap.mpr ⟨t[i'.val]'i'.isLt, List.getElem_mem i'.isLt, hi⟩
        exact absurd rfl (hnd.2.2 x hj x hmem)
      | succ j' =>
        simp only [Fin.val_succ, List.getElem_cons_succ] at hi hj
        congr 1
        exact ih hnd.2.1 hi hj

/-- `v` is strictly internal to path `p`. -/
private def isInternal (p : List V) (v : V) : Prop :=
  v ∈ p ∧ ∀ h : p ≠ [], v ≠ p.head h ∧ v ≠ p.getLast h

private lemma isInternal_ne_nil {p : List V} {v : V} (h : isInternal p v) : p ≠ [] := by
  intro hp; subst hp; simp [isInternal] at h

private noncomputable def splitAtV (p : List V) (v : V) (h : isInternal p v) : List V × List V :=
  let hne := isInternal_ne_nil h
  let hex := split_internal_vertex hne h.1 (h.2 hne).1 (h.2 hne).2
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

private lemma splitAtV_spec (p : List V) (v : V) (h : isInternal p v) :
    (splitAtV p v h).1 ≠ [] ∧ (splitAtV p v h).2 ≠ [] ∧
    p = (splitAtV p v h).1 ++ v :: (splitAtV p v h).2 := by
  unfold splitAtV
  exact Classical.choose_spec (Classical.choose_spec
    (split_internal_vertex (isInternal_ne_nil h) h.1 (h.2 (isInternal_ne_nil h)).1 (h.2 (isInternal_ne_nil h)).2))

private lemma splitAtV_left_ne (p : List V) (v : V) (h : isInternal p v) : (splitAtV p v h).1 ≠ [] :=
  (splitAtV_spec p v h).1

private lemma splitAtV_right_ne (p : List V) (v : V) (h : isInternal p v) : (splitAtV p v h).2 ≠ [] :=
  (splitAtV_spec p v h).2.1

private lemma splitAtV_eq (p : List V) (v : V) (h : isInternal p v) :
    p = (splitAtV p v h).1 ++ v :: (splitAtV p v h).2 :=
  (splitAtV_spec p v h).2.2

private lemma length_ge_two_ne_nil {p : List V} (h : 2 ≤ p.length) : p ≠ [] := by
  intro hp; subst hp; simp at h

/-- Endpoint of path `P[e.1]` on side `e.2` (`false` = head, `true` = getLast). -/
private def endPt (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length)
    (e : Fin P.length × Bool) : V :=
  pathEnd (P[e.1.val]'e.1.isLt) (length_ge_two_ne_nil (hP _ (List.getElem_mem e.1.isLt))) e.2

/-- Opposite endpoint of path `P[e.1]` from side `e.2`. -/
private def otherEndPt (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length)
    (e : Fin P.length × Bool) : V :=
  endPt P hP (e.1, !e.2)

private lemma endPt_ne_otherEndPt {P : List (List V)} {hP : ∀ p ∈ P, 2 ≤ p.length}
    (hnd : ∀ p ∈ P, p.Nodup) (e : Fin P.length × Bool) :
    endPt P hP e ≠ otherEndPt P hP e := by
  have hpnd := hnd _ (List.getElem_mem e.1.isLt)
  have hplen := hP _ (List.getElem_mem e.1.isLt)
  have hhead_ne_last_aux : ∀ (p : List V) (h2 : 2 ≤ p.length), p.Nodup →
      p.head (length_ge_two_ne_nil h2) ≠ p.getLast (length_ge_two_ne_nil h2) := by
    intro p h2 hndp
    cases p with
    | nil => simp at h2
    | cons a t =>
      cases t with
      | nil => simp at h2
      | cons b r =>
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]
        intro heq
        have hmem : a ∈ b :: r := by rw [heq]; exact List.getLast_mem _
        exact (List.nodup_cons.mp hndp).1 hmem
  have hhead_ne_last := hhead_ne_last_aux (P[e.1.val]'e.1.isLt) hplen hpnd
  cases hb : e.2 <;> simp [endPt, otherEndPt, pathEnd, hb, hhead_ne_last, Ne.symm hhead_ne_last]

private lemma endCount_eq_card_endPt (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (x : V) :
    endCount P x = (Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP e = x)).card :=
  endCount_eq_card_ends P hP x

/-- Target vertex of the rotation arc out of path-end `e` around pivot `v` (if `v` is internal). -/
private noncomputable def arcTarget (P : List (List V)) (v : V)
    (e : Fin P.length × Bool) : Option V :=
  let p := P[e.1.val]'e.1.isLt
  if h : isInternal p v then
    let lr := splitAtV p v h
    if e.2 then some (lr.2.head (splitAtV_right_ne p v h))
    else some (lr.1.getLast (splitAtV_left_ne p v h))
  else none

private lemma arcTarget_isSome_iff (P : List (List V)) (v : V) (e : Fin P.length × Bool) :
    (arcTarget P v e).isSome ↔ isInternal (P[e.1.val]'e.1.isLt) v := by
  unfold arcTarget
  by_cases h : isInternal (P[e.1.val]'e.1.isLt) v
  · cases e.2 <;> simp [h]
  · simp [h]

private lemma arcTarget_eq_some_internal {P : List (List V)} {v : V} {e : Fin P.length × Bool}
    {y : V} (h : arcTarget P v e = some y) :
    isInternal (P[e.1.val]'e.1.isLt) v := by
  have : (arcTarget P v e).isSome := by simp [h]
  exact (arcTarget_isSome_iff P v e).mp this

private lemma arcTarget_edge_mem {P : List (List V)} {v : V} {e : Fin P.length × Bool}
    {y : V} (h : arcTarget P v e = some y) :
    s(v, y) ∈ pathEdges (P[e.1.val]'e.1.isLt) := by
  have hint := arcTarget_eq_some_internal h
  unfold arcTarget at h
  simp only [hint, ↓reduceDIte] at h
  have hpeq := splitAtV_eq (P[e.1.val]'e.1.isLt) v hint
  have hLne := splitAtV_left_ne (P[e.1.val]'e.1.isLt) v hint
  have hRne := splitAtV_right_ne (P[e.1.val]'e.1.isLt) v hint
  rw [hpeq, pathEdges_append_cons]
  cases hb : e.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [pathEdges_snoc _ hLne v]
    simp [Sym2.eq_swap]
  · simp only [hb, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [pathEdges_cons_ne_nil v _ hRne]
    simp

private lemma arcTarget_adj {G' : SimpleGraph V} {P : List (List V)}
    (hP : ∀ p ∈ P, IsLPath G' p) {v : V} {e : Fin P.length × Bool} {y : V}
    (h : arcTarget P v e = some y) : G'.Adj v y := by
  have hmem := arcTarget_edge_mem h
  have hp := hP _ (List.getElem_mem e.1.isLt)
  exact hp.2.2 _ hmem

private lemma arcTarget_ne_v {G' : SimpleGraph V} {P : List (List V)}
    (hP : ∀ p ∈ P, IsLPath G' p) {v : V} {e : Fin P.length × Bool} {y : V}
    (h : arcTarget P v e = some y) : y ≠ v :=
  (arcTarget_adj hP h).ne.symm

/-- Predecessor uniqueness in the rotation graph `H`: at most one path-end maps to any vertex `y`. -/
private lemma arcTarget_inj [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {v : V} {e₁ e₂ : Fin P.length × Bool} {y : V}
    (h₁ : arcTarget P v e₁ = some y) (h₂ : arcTarget P v e₂ = some y) :
    e₁ = e₂ := by
  have hnd_all := decompEdgeList_nodup hD
  unfold decompEdgeList at hnd_all
  have hnd_P : (P.flatMap pathEdges).Nodup := (List.nodup_append.mp hnd_all).1
  have he₁ := arcTarget_edge_mem h₁
  have he₂ := arcTarget_edge_mem h₂
  have hidx : e₁.1 = e₂.1 := nodup_flatMap_getElem_eq hnd_P he₁ he₂
  rcases e₁ with ⟨i₁, b₁⟩
  rcases e₂ with ⟨i₂, b₂⟩
  simp only at hidx
  subst hidx
  have hint := arcTarget_eq_some_internal h₁
  have hpnd : (P[i₁.val]'i₁.isLt).Nodup := (hD.1 _ (List.getElem_mem i₁.isLt)).2.1
  have hpeq := splitAtV_eq (P[i₁.val]'i₁.isLt) v hint
  have hLne := splitAtV_left_ne (P[i₁.val]'i₁.isLt) v hint
  have hRne := splitAtV_right_ne (P[i₁.val]'i₁.isLt) v hint
  rw [hpeq, List.nodup_append] at hpnd
  have hLR_ne : (splitAtV (P[i₁.val]'i₁.isLt) v hint).1.getLast hLne ≠
      (splitAtV (P[i₁.val]'i₁.isLt) v hint).2.head hRne :=
    hpnd.2.2 _ (List.getLast_mem hLne) _ (List.mem_cons_of_mem v (List.head_mem hRne))
  unfold arcTarget at h₁ h₂
  simp only [hint, ↓reduceDIte] at h₁ h₂
  cases b₁ <;> cases b₂
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hLR_ne
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h₁ h₂
    exact absurd (h₂.trans h₁.symm) hLR_ne
  · rfl

/-- Directed edge `x → y` in the rotation graph `H` around `v`. -/
private def StepEdge (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (v : V) (x y : V) : Prop :=
  ∃ e : Fin P.length × Bool, endPt P hP e = x ∧ arcTarget P v e = some y

/-- Reachability `w →* x` in the rotation graph `H`. -/
private def Reachable (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (v : V) : V → V → Prop :=
  Relation.ReflTransGen (StepEdge P hP v)

private lemma stepEdge_left_unique [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP : ∀ p ∈ P, 2 ≤ p.length} {v a₁ a₂ y : V}
    (h₁ : StepEdge P hP v a₁ y) (h₂ : StepEdge P hP v a₂ y) : a₁ = a₂ := by
  rcases h₁ with ⟨e₁, he₁, ht₁⟩
  rcases h₂ with ⟨e₂, he₂, ht₂⟩
  have heq := arcTarget_inj hD ht₁ ht₂
  subst heq
  exact he₁.symm.trans he₂

/-- Reachable sets from distinct sources `w₁, w₂` (non-neighbors of `v` in `G'`) are disjoint. -/
private lemma reachable_disjoint [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP : ∀ p ∈ P, 2 ≤ p.length} {v w₁ w₂ x : V}
    (hw₁ : ¬ G'.Adj v w₁) (hw₂ : ¬ G'.Adj v w₂)
    (hr₁ : Reachable P hP v w₁ x) (hr₂ : Reachable P hP v w₂ x) : w₁ = w₂ := by
  induction hr₁ with
  | refl =>
    rcases Relation.ReflTransGen.cases_tail hr₂ with rfl | ⟨u, _, e, _, ht⟩
    · rfl
    · exact absurd (arcTarget_adj hD.1 ht) hw₁
  | tail _ hstep₁ ih =>
    rcases Relation.ReflTransGen.cases_tail hr₂ with rfl | ⟨u', hr₂', hstep₂⟩
    · rcases hstep₁ with ⟨e, _, ht⟩
      exact absurd (arcTarget_adj hD.1 ht) hw₂
    · have hu : _ = u' := stepEdge_left_unique hD hstep₁ hstep₂
      subst hu
      exact ih hr₂'

private lemma reachable_ne_v {G' : SimpleGraph V} {P : List (List V)}
    (hP : ∀ p ∈ P, IsLPath G' p) {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v w x : V}
    (hwv : w ≠ v) (hr : Reachable P hP2 v w x) : x ≠ v := by
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨_, _, _, _, ht⟩
  · exact hwv
  · exact arcTarget_ne_v hP ht

/-- Every source `w` whose reachable set has `endCount P x ≥ 1` reaches a stopping path-end. -/
private lemma exists_stopping_reachable [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v w : V}
    (hw : ¬ G'.Adj v w)
    (hend : ∀ x, Reachable P hP2 v w x → 1 ≤ endCount P x) :
    ∃ x, Reachable P hP2 v w x ∧ ∃ e : Fin P.length × Bool,
      endPt P hP2 e = x ∧ ¬ isInternal (P[e.1.val]'e.1.isLt) v := by
  by_contra hno
  push Not at hno
  let Rw : Finset V := Finset.univ.filter (fun x => Reachable P hP2 v w x)
  let Ew : Finset (Fin P.length × Bool) := Finset.univ.filter (fun e => endPt P hP2 e ∈ Rw)
  have hw_mem : w ∈ Rw := by
    simp only [Rw, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hRw_le_Ew : Rw.card ≤ Ew.card := by
    have hcard_Ew : Ew.card = ∑ x ∈ Rw, (Finset.univ.filter (fun e : Fin P.length × Bool =>
        endPt P hP2 e = x)).card := by
      have hbi : Ew = Rw.biUnion (fun x => Finset.univ.filter (fun e : Fin P.length × Bool =>
          endPt P hP2 e = x)) := by
        ext e; simp [Ew]
      rw [hbi, Finset.card_biUnion]
      intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hxy (h1.symm.trans h2)
    rw [hcard_Ew]
    calc
      Rw.card = ∑ _x ∈ Rw, 1 := by simp
      _ ≤ ∑ x ∈ Rw, endCount P x := by
        apply Finset.sum_le_sum
        intro x hx
        simp only [Rw, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hend x hx
      _ = ∑ x ∈ Rw, (Finset.univ.filter (fun e : Fin P.length × Bool =>
            endPt P hP2 e = x)).card := by
        apply Finset.sum_congr rfl
        intro x _
        exact endCount_eq_card_endPt P hP2 x
  have hEw_le : Ew.card ≤ (Rw.erase w).card := by
    let f : Fin P.length × Bool → V := fun e => (arcTarget P v e).getD w
    have hmaps : ∀ e ∈ Ew, f e ∈ Rw.erase w := by
      intro e he
      simp only [Ew, Rw, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hint : isInternal (P[e.1.val]'e.1.isLt) v := hno (endPt P hP2 e) he e rfl
      have hisSome : (arcTarget P v e).isSome := (arcTarget_isSome_iff P v e).mpr hint
      rcases Option.isSome_iff_exists.mp hisSome with ⟨y, hy⟩
      have hfy : f e = y := by simp [f, hy]
      rw [hfy, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hyw; subst hyw; exact hw (arcTarget_adj hD.1 hy)
      · simp only [Rw, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.ReflTransGen.tail he ⟨e, rfl, hy⟩
    have hinj : Set.InjOn f Ew := by
      intro e₁ he₁ e₂ he₂ hfeq
      rw [Finset.mem_coe] at he₁ he₂
      simp only [Ew, Rw, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      have hint₁ := hno (endPt P hP2 e₁) he₁ e₁ rfl
      have hint₂ := hno (endPt P hP2 e₂) he₂ e₂ rfl
      rcases Option.isSome_iff_exists.mp ((arcTarget_isSome_iff P v e₁).mpr hint₁) with ⟨y₁, hy₁⟩
      rcases Option.isSome_iff_exists.mp ((arcTarget_isSome_iff P v e₂).mpr hint₂) with ⟨y₂, hy₂⟩
      have hy12 : y₁ = y₂ := by simpa [f, hy₁, hy₂] using hfeq
      subst hy12
      exact arcTarget_inj hD hy₁ hy₂
    exact Finset.card_le_card_of_injOn f hmaps hinj
  have herase : (Rw.erase w).card + 1 = Rw.card := Finset.card_erase_add_one hw_mem
  omega

private lemma not_isInternal_iff_not_mem_or_otherEnd {P : List (List V)}
    {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v : V} {e : Fin P.length × Bool}
    (hne : endPt P hP2 e ≠ v) :
    ¬ isInternal (P[e.1.val]'e.1.isLt) v ↔
      v ∉ (P[e.1.val]'e.1.isLt) ∨ v = otherEndPt P hP2 e := by
  have hpne := length_ge_two_ne_nil (hP2 _ (List.getElem_mem e.1.isLt))
  constructor
  · intro hni
    by_cases hmem : v ∈ P[e.1.val]'e.1.isLt
    · right
      unfold isInternal at hni
      by_cases hh : v = (P[e.1.val]'e.1.isLt).head hpne
      · cases hb : e.2
        · simp [endPt, pathEnd, hb] at hne
          exact absurd hh.symm hne
        · simp [otherEndPt, endPt, pathEnd, hb, hh]
      · have hl : v = (P[e.1.val]'e.1.isLt).getLast hpne := by
          by_contra hnl
          exact hni ⟨hmem, fun _ => ⟨hh, hnl⟩⟩
        cases hb : e.2
        · simp [otherEndPt, endPt, pathEnd, hb, hl]
        · simp [endPt, pathEnd, hb] at hne
          exact absurd hl.symm hne
    · exact Or.inl hmem
  · intro h hint
    rcases h with hnot | hoth
    · exact hnot hint.1
    · rcases hint.2 hpne with ⟨hh, hl⟩
      cases hb : e.2
      · simp [otherEndPt, endPt, pathEnd, hb] at hoth
        exact hl hoth
      · simp [otherEndPt, endPt, pathEnd, hb] at hoth
        exact hh hoth

/-- If a stopping path-end `e` reachable from `w` has `v` as its opposite endpoint,
then `P[e.1]` has length at least 3 (so closing it with `s(v, endPt e)` gives a valid cycle). -/
private lemma stopping_length_ge_three [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v w : V}
    (hw : ¬ G'.Adj v w) {e : Fin P.length × Bool}
    (hr : Reachable P hP2 v w (endPt P hP2 e))
    (hni : ¬ isInternal (P[e.1.val]'e.1.isLt) v)
    (hoth : v = otherEndPt P hP2 e) :
    3 ≤ (P[e.1.val]'e.1.isLt).length := by
  have hlen2 := hP2 _ (List.getElem_mem e.1.isLt)
  by_contra hlt
  have hlen_eq : (P[e.1.val]'e.1.isLt).length = 2 := by omega
  have hmem_edge : s(v, endPt P hP2 e) ∈ pathEdges (P[e.1.val]'e.1.isLt) := by
    cases hp : P[e.1.val]'e.1.isLt with
    | nil => simp [hp] at hlen_eq
    | cons a t =>
      cases t with
      | nil => simp [hp] at hlen_eq
      | cons b r =>
        cases r with
        | cons c r' => simp [hp] at hlen_eq
        | nil =>
          cases hb : e.2
          · have h1 : endPt P hP2 e = a := by simp [endPt, pathEnd, hb, hp]
            have h2 : otherEndPt P hP2 e = b := by simp [otherEndPt, endPt, pathEnd, hb, hp]
            rw [h1, hoth, h2]
            simp [pathEdges, Sym2.eq_swap]
          · have h1 : endPt P hP2 e = b := by simp [endPt, pathEnd, hb, hp]
            have h2 : otherEndPt P hP2 e = a := by simp [otherEndPt, endPt, pathEnd, hb, hp]
            rw [h1, hoth, h2]
            simp [pathEdges]
  rcases Relation.ReflTransGen.cases_tail hr with hweq | ⟨_, _, e', _, ht'⟩
  · rw [hweq] at hmem_edge
    have hp := hD.1 _ (List.getElem_mem e.1.isLt)
    exact hw (hp.2.2 _ hmem_edge)
  · have hmem' := arcTarget_edge_mem ht'
    have hnd_P : (P.flatMap pathEdges).Nodup :=
      (List.nodup_append.mp (decompEdgeList_nodup hD)).1
    have hidx : e.1 = e'.1 := nodup_flatMap_getElem_eq hnd_P hmem_edge hmem'
    have hint' := arcTarget_eq_some_internal ht'
    rw [← hidx] at hint'
    exact hni hint'

/-- Two-source stopping variant: if `endCount P v ≤ 1`, at least one of two distinct sources
reaches a stopping path-end whose path completely avoids `v`. -/
private lemma exists_stopping_avoid_v_of_two_sources [Fintype V] {G' : SimpleGraph V}
    {P C : List (List V)} (hD : IsDecomp G' P C) {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w₁ w₂ : V} (hwne : w₁ ≠ w₂) (hw₁v : w₁ ≠ v) (hw₂v : w₂ ≠ v)
    (hw₁ : ¬ G'.Adj v w₁) (hw₂ : ¬ G'.Adj v w₂)
    (hv_le : endCount P v ≤ 1)
    (hend : ∀ x, (Reachable P hP2 v w₁ x ∨ Reachable P hP2 v w₂ x) → 1 ≤ endCount P x) :
    ∃ w, (w = w₁ ∨ w = w₂) ∧ ∃ x, Reachable P hP2 v w x ∧
      ∃ e : Fin P.length × Bool, endPt P hP2 e = x ∧ v ∉ (P[e.1.val]'e.1.isLt) := by
  obtain ⟨x₁, hr₁, e₁, he₁, hni₁⟩ :=
    exists_stopping_reachable hD hw₁ (fun x hx => hend x (Or.inl hx))
  obtain ⟨x₂, hr₂, e₂, he₂, hni₂⟩ :=
    exists_stopping_reachable hD hw₂ (fun x hx => hend x (Or.inr hx))
  have hx₁v : endPt P hP2 e₁ ≠ v := by rw [he₁]; exact reachable_ne_v hD.1 hw₁v hr₁
  have hx₂v : endPt P hP2 e₂ ≠ v := by rw [he₂]; exact reachable_ne_v hD.1 hw₂v hr₂
  rcases (not_isInternal_iff_not_mem_or_otherEnd hx₁v).mp hni₁ with hnot₁ | hoth₁
  · exact ⟨w₁, Or.inl rfl, x₁, hr₁, e₁, he₁, hnot₁⟩
  · rcases (not_isInternal_iff_not_mem_or_otherEnd hx₂v).mp hni₂ with hnot₂ | hoth₂
    · exact ⟨w₂, Or.inr rfl, x₂, hr₂, e₂, he₂, hnot₂⟩
    · exfalso
      let f₁ : Fin P.length × Bool := (e₁.1, !e₁.2)
      let f₂ : Fin P.length × Bool := (e₂.1, !e₂.2)
      have hf₁ : f₁ ∈ Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP2 e = v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hoth₁.symm
      have hf₂ : f₂ ∈ Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP2 e = v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hoth₂.symm
      have hcard_le : (Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP2 e = v)).card ≤ 1 := by
        rw [← endCount_eq_card_endPt P hP2 v]; exact hv_le
      have hfeq : f₁ = f₂ := Finset.card_le_one.mp hcard_le f₁ hf₁ f₂ hf₂
      have heeq : e₁ = e₂ := by
        rcases e₁ with ⟨i₁, b₁⟩
        rcases e₂ with ⟨i₂, b₂⟩
        simp only [f₁, f₂, Prod.mk.injEq, Bool.not_inj_iff] at hfeq
        exact Prod.ext hfeq.1 hfeq.2
      have hx12 : x₁ = x₂ := by rw [← he₁, ← he₂, heeq]
      subst hx12
      exact hwne (reachable_disjoint hD hw₁ hw₂ hr₁ hr₂)

/-- A valid directed rotation chain from `w` through `arcs` to stopping path-end `stop`. -/
private def ValidChain (P : List (List V)) (hP2 : ∀ p ∈ P, 2 ≤ p.length) (v : V) :
    V → List (Fin P.length × Bool) → Fin P.length × Bool → Prop
  | w, [], stop => endPt P hP2 stop = w ∧ ¬ isInternal (P[stop.1.val]'stop.1.isLt) v
  | w, a :: rest, stop =>
      endPt P hP2 a = w ∧ ∃ y, arcTarget P v a = some y ∧ ValidChain P hP2 v y rest stop

private lemma validChain_verts_reachable {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ∀ u ∈ arcs.map (endPt P hP2) ++ [endPt P hP2 stop], Reachable P hP2 v w u := by
  induction arcs generalizing w with
  | nil =>
    intro u hu
    simp only [List.map_nil, List.nil_append, List.mem_singleton] at hu
    rw [hu, hc.1]
    exact Relation.ReflTransGen.refl
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    intro u hu
    simp only [List.map_cons, List.cons_append, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · rw [ha_end]; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head ⟨a, ha_end, ha_tgt⟩ (ih hrest u hu')

private lemma validChain_arcs_internal {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ∀ a ∈ arcs, isInternal (P[a.1.val]'a.1.isLt) v := by
  induction arcs generalizing w with
  | nil => intro _ ha; simp at ha
  | cons a rest ih =>
    rcases hc with ⟨_, _, ha_tgt, hrest⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact arcTarget_eq_some_internal ha_tgt
    · exact ih hrest b hb'

private lemma validChain_stop_not_internal {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ¬ isInternal (P[stop.1.val]'stop.1.isLt) v := by
  induction arcs generalizing w with
  | nil => exact hc.2
  | cons _ rest ih =>
    rcases hc with ⟨_, _, _, hrest⟩
    exact ih hrest

private lemma validChain_suffix_of_mem {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w u : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop)
    (hnd : (arcs.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup)
    (hu : u ∈ arcs.map (endPt P hP2) ++ [endPt P hP2 stop]) :
    ∃ arcs', ValidChain P hP2 v u arcs' stop ∧
      (arcs'.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup := by
  induction arcs generalizing w with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.mem_singleton] at hu
    refine ⟨[], ?_, List.nodup_singleton _⟩
    exact ⟨hu.symm, hc.2⟩
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    simp only [List.map_cons, List.cons_append, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ⟨a :: rest, ⟨rfl, y, ha_tgt, hrest⟩, hnd⟩
    · simp only [List.map_cons, List.cons_append, List.nodup_cons] at hnd
      exact ih hrest hnd.2 hu'

private lemma validChain_to_nodup {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ∃ arcs', ValidChain P hP2 v w arcs' stop ∧
      (arcs'.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup := by
  induction arcs generalizing w with
  | nil => exact ⟨[], hc, List.nodup_singleton _⟩
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    obtain ⟨rest', hrest', hnd'⟩ := ih hrest
    by_cases hw : w ∈ rest'.map (endPt P hP2) ++ [endPt P hP2 stop]
    · exact validChain_suffix_of_mem hrest' hnd' hw
    · refine ⟨a :: rest', ⟨ha_end, y, ha_tgt, hrest'⟩, ?_⟩
      simp only [List.map_cons, List.cons_append, List.nodup_cons, ha_end]
      exact ⟨hw, hnd'⟩

/-- Every reachable stopping path-end has a vertex-disjoint (`Nodup`) rotation chain. -/
private lemma exists_nodup_chain_of_reachable {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w x : V} (hr : Reachable P hP2 v w x) {stop : Fin P.length × Bool}
    (hstop_end : endPt P hP2 stop = x) (hstop_ni : ¬ isInternal (P[stop.1.val]'stop.1.isLt) v) :
    ∃ arcs : List (Fin P.length × Bool), ValidChain P hP2 v w arcs stop ∧
      (arcs.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup := by
  have hex : ∃ arcs, ValidChain P hP2 v w arcs stop := by
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], hstop_end, hstop_ni⟩
    | head hstep _ ih =>
      rcases hstep with ⟨a, ha_end, ha_tgt⟩
      rcases ih with ⟨rest, hrest⟩
      exact ⟨a :: rest, ha_end, _, ha_tgt, hrest⟩
  rcases hex with ⟨arcs, harcs⟩
  exact validChain_to_nodup harcs

/-- Telescoping edge multiset balance along a valid rotation chain from `w`. -/
private lemma chain_edges_balance {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ((arcs.map (fun a => s(v, endPt P hP2 a)) ++ [s(v, endPt P hP2 stop)] : List (Sym2 V)) :
      Multiset (Sym2 V)) =
    ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
      Multiset (Sym2 V)) + {s(v, w)} := by
  induction arcs generalizing w with
  | nil =>
    simp [hc.1]
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    have hih := ih hrest
    simp only [List.map_cons, List.cons_append, List.filterMap_cons, ha_tgt, Option.map_some,
      ha_end]
    change (s(v, w) ::ₘ
      ((rest.map (fun a => s(v, endPt P hP2 a)) ++ [s(v, endPt P hP2 stop)] : List (Sym2 V)) :
        Multiset (Sym2 V))) =
      (s(v, y) ::ₘ ((rest.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) :
        List (Sym2 V)) : Multiset (Sym2 V))) + {s(v, w)}
    rw [hih, ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl

/-- Telescoping endpoint multiset balance along a valid rotation chain from `w`. -/
private lemma chain_ends_balance {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ((arcs.map (endPt P hP2) ++ [endPt P hP2 stop] : List V) : Multiset V) =
    ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {w} := by
  induction arcs generalizing w with
  | nil =>
    simp [hc.1]
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    have hih := ih hrest
    simp only [List.map_cons, List.cons_append, List.filterMap_cons, ha_tgt, ha_end]
    change (w ::ₘ ((rest.map (endPt P hP2) ++ [endPt P hP2 stop] : List V) : Multiset V)) =
      (y ::ₘ ((rest.filterMap (arcTarget P v) : List V) : Multiset V)) + {w}
    rw [hih, ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl

end RotationGraph

/- Section 4: Simultaneous Star-Fan Absorption and Single-Edge Extension -/
section SimultaneousAbsorption

open scoped Classical

variable {V : Type}

private lemma filterMap_arcTarget_eq_map {P : List (List V)} {v : V} {β : Type}
    (f : V → β) (arcs : List (Fin P.length × Bool))
    (hall : ∀ a ∈ arcs, isInternal (P[a.1.val]'a.1.isLt) v) :
    arcs.map (fun a => f ((arcTarget P v a).getD v)) =
    arcs.filterMap (fun a => (arcTarget P v a).map f) := by
  induction arcs with
  | nil => rfl
  | cons a rest ih =>
    have hint := hall a List.mem_cons_self
    rcases Option.isSome_iff_exists.mp ((arcTarget_isSome_iff P v a).mpr hint) with ⟨y, hy⟩
    simp only [List.map_cons, List.filterMap_cons, hy, Option.getD_some, Option.map_some]
    congr 1
    exact ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))

private lemma filterMap_arcTarget_id_eq_map {P : List (List V)} {v : V}
    (arcs : List (Fin P.length × Bool))
    (hall : ∀ a ∈ arcs, isInternal (P[a.1.val]'a.1.isLt) v) :
    arcs.map (fun a => (arcTarget P v a).getD v) =
    arcs.filterMap (arcTarget P v) := by
  have h := filterMap_arcTarget_eq_map id arcs hall
  simpa using h

private lemma sym2_mk_left_injective (v : V) : Function.Injective (fun w : V => s(v, w)) := by
  intro w₁ w₂ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact h₂.trans h₁

private lemma head_eq_split_left {p : List V} {v : V} (hpne : p ≠ []) (hint : isInternal p v) :
    p.head hpne = (splitAtV p v hint).1.head (splitAtV_left_ne p v hint) := by
  have h : ∀ (q L R : List V) (hq : q ≠ []) (hL : L ≠ []),
      q = L ++ v :: R → q.head hq = L.head hL := by
    rintro _ L R hq hL rfl
    exact List.head_append_of_ne_nil hL
  exact h p _ _ hpne (splitAtV_left_ne p v hint) (splitAtV_eq p v hint)

private lemma getLast_eq_split_right {p : List V} {v : V} (hpne : p ≠ []) (hint : isInternal p v) :
    p.getLast hpne = (splitAtV p v hint).2.getLast (splitAtV_right_ne p v hint) := by
  have h : ∀ (q L R : List V) (hq : q ≠ []) (hR : R ≠ []),
      q = L ++ v :: R → q.getLast hq = R.getLast hR := by
    rintro _ L R hq hR rfl
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v R), List.getLast_cons hR]
  exact h p _ _ hpne (splitAtV_right_ne p v hint) (splitAtV_eq p v hint)

private lemma bool_filter_map_multiset {β : Type} (P : Bool → Prop) [DecidablePred P] (f : Bool → β) :
    (((Finset.univ : Finset Bool).filter P).val.map f) =
    (if P false then {f false} else 0) + (if P true then {f true} else 0) := by
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv]
  by_cases hf : P false <;> by_cases ht : P true <;>
    simp [hf, ht, Finset.filter_insert, Finset.filter_singleton]

private lemma list_toFinset_val_of_nodup {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) :
    L.toFinset.val = (L : Multiset α) := by
  rw [List.toFinset_val]
  exact Multiset.dedup_eq_self.mpr (Multiset.coe_nodup.mpr hnd)

private lemma multiset_map_eq_sum_singleton {α β : Type} (S : Finset α) (f : α → β) :
    S.val.map f = ∑ x ∈ S, ({f x} : Multiset β) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Finset.sum_insert ha, ← ih,
      Multiset.singleton_add]

private lemma multiset_map_finset_sum {α β γ : Type} (S : Finset α) (m : α → Multiset β) (f : β → γ) :
    (∑ x ∈ S, m x).map f = ∑ x ∈ S, (m x).map f := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]

private lemma biUnion_val_of_pairwise_disjoint {α β : Type} [DecidableEq β]
    (S : Finset α) (t : α → Finset β)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (t a) (t b)) :
    (S.biUnion t).val = ∑ a ∈ S, (t a).val := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hd : Disjoint (t a) (s.biUnion t) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun hab => ha (hab ▸ hb))
    rw [← Finset.disjUnion_eq_union _ _ hd, Finset.disjUnion_val]
    congr 1
    exact ih (fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy) hxy)

private lemma list_finRange_flatMap_multiset {α β : Type} (L : List α) (f : α → List β) :
    ((L.flatMap f : List β) : Multiset β) =
    ∑ i : Fin L.length, ((f (L[i.val]'i.isLt) : List β) : Multiset β) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, ← Multiset.coe_add, ih]
    change ((f a : List β) : Multiset β) + ∑ i : Fin t.length, ((f (t[i.val]'i.isLt) : List β) : Multiset β) =
      ∑ i : Fin (t.length + 1), ((f ((a :: t)[i.val]'i.isLt) : List β) : Multiset β)
    rw [Fin.sum_univ_succ]
    simp

private def sumInl {α β : Type} : Sum α β → Option α
  | Sum.inl a => some a
  | Sum.inr _ => none

private def sumInr {α β : Type} : Sum α β → Option β
  | Sum.inl _ => none
  | Sum.inr b => some b

private lemma filterMap_inl_inr_length {α β : Type} (L : List (Sum α β)) :
    (L.filterMap sumInl).length + (L.filterMap sumInr).length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp only [List.filterMap_cons, sumInl, sumInr, List.length_cons] <;> omega

private lemma filterMap_inl_inr_edges {α β γ : Type} (L : List (Sum α β))
    (f : α → List γ) (g : β → List γ) :
    (((L.filterMap sumInl).flatMap f ++ (L.filterMap sumInr).flatMap g :
      List γ) : Multiset γ) =
    ∑ i : Fin L.length,
      ((match L[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | inl a =>
      simp only [List.filterMap_cons, sumInl, sumInr, List.flatMap_cons]
      have hcomm :
          (((f a ++ (xs.filterMap sumInl).flatMap f) ++ (xs.filterMap sumInr).flatMap g :
            List γ) : Multiset γ) =
          ((f a : List γ) : Multiset γ) +
          (((xs.filterMap sumInl).flatMap f ++ (xs.filterMap sumInr).flatMap g :
            List γ) : Multiset γ) := by
        simp only [← Multiset.coe_add]
        ac_rfl
      rw [hcomm, ih]
      change ((f a : List γ) : Multiset γ) +
        ∑ i : Fin xs.length,
          ((match xs[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ) =
        ∑ i : Fin (xs.length + 1),
          ((match (Sum.inl a :: xs)[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ)
      rw [Fin.sum_univ_succ]
      simp
    | inr b =>
      simp only [List.filterMap_cons, sumInl, sumInr, List.flatMap_cons]
      have hcomm :
          (((xs.filterMap sumInl).flatMap f ++ (g b ++ (xs.filterMap sumInr).flatMap g) :
            List γ) : Multiset γ) =
          ((g b : List γ) : Multiset γ) +
          (((xs.filterMap sumInl).flatMap f ++ (xs.filterMap sumInr).flatMap g :
            List γ) : Multiset γ) := by
        simp only [← Multiset.coe_add]
        ac_rfl
      rw [hcomm, ih]
      change ((g b : List γ) : Multiset γ) +
        ∑ i : Fin xs.length,
          ((match xs[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ) =
        ∑ i : Fin (xs.length + 1),
          ((match (Sum.inr b :: xs)[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ)
      rw [Fin.sum_univ_succ]
      simp

private lemma sum_fin_bool_multiset {n : ℕ} {β : Type} (A : Finset (Fin n × Bool))
    (f : Fin n × Bool → β) :
    ∑ i : Fin n, (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ A)).val.map
      (fun b => f (i, b))) =
    A.val.map f := by
  rw [multiset_map_eq_sum_singleton]
  trans (∑ i : Fin n, ∑ b : Bool, if (i, b) ∈ A then ({f (i, b)} : Multiset β) else 0)
  · apply Finset.sum_congr rfl
    intro i _
    rw [bool_filter_map_multiset, Fintype.sum_bool, add_comm]
  · rw [← Fintype.sum_prod_type (fun x : Fin n × Bool => if x ∈ A then ({f x} : Multiset β) else 0),
      ← Finset.sum_filter]
    congr 1; ext x; simp

private lemma cycleEdges_cons_eq (v : V) (p : List V) (hp : p ≠ []) :
    (cycleEdges (v :: p) : Multiset (Sym2 V)) =
    (pathEdges p : Multiset (Sym2 V)) + {s(v, p.head hp)} + {s(v, p.getLast hp)} := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a t =>
    unfold cycleEdges
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil a t), pathEdges]
    have hcons : ((s(v, a) :: pathEdges (a :: t) : List (Sym2 V)) : Multiset (Sym2 V)) =
        {s(v, a)} + (pathEdges (a :: t) : Multiset (Sym2 V)) := by
      rw [Multiset.singleton_add]; rfl
    simp only [← Multiset.coe_add, hcons, Multiset.coe_singleton, Sym2.eq_swap]
    ac_rfl

private lemma cycleEdges_eq_pathEdges_add (p : List V) (hp2 : 2 ≤ p.length) :
    (cycleEdges p : Multiset (Sym2 V)) =
    (pathEdges p : Multiset (Sym2 V)) +
      {s(p.getLast (length_ge_two_ne_nil hp2), p.head (length_ge_two_ne_nil hp2))} := by
  cases p with
  | nil => simp at hp2
  | cons a t =>
    cases t with
    | nil => simp at hp2
    | cons b r =>
      unfold cycleEdges
      simp only [List.head_cons, ← Multiset.coe_add, Multiset.coe_singleton]

private lemma reachable_adj_of_le {G G' : SimpleGraph V} (hle : G' ≤ G)
    {P : List (List V)} (hP : ∀ p ∈ P, IsLPath G' p) {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w x : V} (hw : G.Adj v w) (hr : Reachable P hP2 v w x) : G.Adj v x := by
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨_, _, _, _, ht⟩
  · exact hw
  · exact hle (arcTarget_adj hP ht)

private lemma rotate_len_eq {L R : List V} {v : V} (revL revR : Bool) :
    ((if revL then L.reverse else L) ++ v :: (if revR then R.reverse else R)).length =
    (L ++ v :: R).length := by
  cases revL <;> cases revR <;> simp

/-- Simultaneous Star-Fan Absorption: absorbs a star `S` at `v` into `(P', C')` without
increasing `P'.length + C'.length`. -/
private lemma star_fan_absorb [Fintype V] {G G' : SimpleGraph V}
    {P' C' : List (List V)} (hD : IsDecomp G' P' C')
    (hle : G' ≤ G) {v : V} {S : Finset V}
    (hS_adj : ∀ w ∈ S, G.Adj v w)
    (hS_not_adj : ∀ w ∈ S, ¬ G'.Adj v w)
    (hEdges_eq : G'.edgeSet.toFinite.toFinset.val + (S.image (fun w => s(v, w))).val =
      G.edgeSet.toFinite.toFinset.val)
    (hend : ∀ x, G.Adj v x → 1 ≤ endCount P' x) :
    ∃ P C : List (List V), IsDecomp G P C ∧ P.length + C.length = P'.length + C'.length := by
  have hP2 : ∀ p ∈ P', 2 ≤ p.length := fun p hp => (hD.1 p hp).1
  have hchain_ex : ∀ w : V, w ∈ S →
      ∃ (arcs : List (Fin P'.length × Bool)) (stop : Fin P'.length × Bool),
        ValidChain P' hP2 v w arcs stop ∧
        (arcs.map (endPt P' hP2) ++ [endPt P' hP2 stop]).Nodup := by
    intro w hw
    obtain ⟨x, hr, stop, hstop_end, hstop_ni⟩ :=
      exists_stopping_reachable hD (hS_not_adj w hw)
        (fun x hx => hend x (reachable_adj_of_le hle hD.1 (hS_adj w hw) hx))
    obtain ⟨arcs, hc, hnd⟩ := exists_nodup_chain_of_reachable hr hstop_end hstop_ni
    exact ⟨arcs, stop, hc, hnd⟩
  by_cases hSempty : S = ∅
  · subst hSempty
    have hGe : G'.edgeSet.toFinite.toFinset.val = G.edgeSet.toFinite.toFinset.val := by
      simpa using hEdges_eq
    refine ⟨P', C', ⟨?_, ?_, hD.2.2.trans hGe⟩, rfl⟩
    · intro p hp
      exact ⟨(hD.1 p hp).1, (hD.1 p hp).2.1, fun e he => SimpleGraph.edgeSet_mono hle ((hD.1 p hp).2.2 e he)⟩
    · intro c hc
      exact ⟨(hD.2.1 c hc).1, (hD.2.1 c hc).2.1, fun e he => SimpleGraph.edgeSet_mono hle ((hD.2.1 c hc).2.2 e he)⟩
  · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
    have hP'pos : 0 < P'.length := by
      have h1 := hend w₀ (hS_adj w₀ hw₀)
      rw [endCount_eq_card_endPt P' hP2 w₀] at h1
      obtain ⟨e₀, _⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) e₀.1.isLt
    let dummyEnd : Fin P'.length × Bool := (⟨0, hP'pos⟩, false)
    let arcsF : V → List (Fin P'.length × Bool) := fun w =>
      if hw : w ∈ S then Classical.choose (hchain_ex w hw) else []
    let stopF : V → Fin P'.length × Bool := fun w =>
      if hw : w ∈ S then Classical.choose (Classical.choose_spec (hchain_ex w hw)) else dummyEnd
    have hspec : ∀ w ∈ S,
        ValidChain P' hP2 v w (arcsF w) (stopF w) ∧
        ((arcsF w).map (endPt P' hP2) ++ [endPt P' hP2 (stopF w)]).Nodup := by
      intro w hw
      simp only [arcsF, stopF, hw, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hchain_ex w hw))
    have harcs_nodup : ∀ w ∈ S, (arcsF w).Nodup := fun w hw =>
      List.Nodup.of_map (endPt P' hP2) (List.nodup_append.mp (hspec w hw).2).1
    let rotSet : Finset (Fin P'.length × Bool) := S.biUnion (fun w => (arcsF w).toFinset)
    let stopSet : Finset (Fin P'.length × Bool) := S.image stopF
    have hrot_disj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ →
        Disjoint (arcsF w₁).toFinset (arcsF w₂).toFinset := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rw [List.mem_toFinset] at ha₁ ha₂
      have hr₁ := validChain_verts_reachable (hspec w₁ hw₁).1 (endPt P' hP2 a)
        (List.mem_append_left _ (List.mem_map_of_mem ha₁))
      have hr₂ := validChain_verts_reachable (hspec w₂ hw₂).1 (endPt P' hP2 a)
        (List.mem_append_left _ (List.mem_map_of_mem ha₂))
      exact hne (reachable_disjoint hD (hS_not_adj w₁ hw₁) (hS_not_adj w₂ hw₂) hr₁ hr₂)
    have hstop_inj : Set.InjOn stopF S := by
      intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe] at hw₁ hw₂
      have hr₁ := validChain_verts_reachable (hspec w₁ hw₁).1 (endPt P' hP2 (stopF w₁))
        (List.mem_append_right _ List.mem_cons_self)
      have hr₂ := validChain_verts_reachable (hspec w₂ hw₂).1 (endPt P' hP2 (stopF w₁))
        (by rw [heq]; exact List.mem_append_right _ List.mem_cons_self)
      exact reachable_disjoint hD (hS_not_adj w₁ hw₁) (hS_not_adj w₂ hw₂) hr₁ hr₂
    have hrot_int : ∀ a ∈ rotSet, isInternal (P'[a.1.val]'a.1.isLt) v := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨w, hw, haw⟩
      exact validChain_arcs_internal (hspec w hw).1 a (List.mem_toFinset.mp haw)
    have hstop_ni : ∀ e ∈ stopSet, ¬ isInternal (P'[e.1.val]'e.1.isLt) v := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      exact validChain_stop_not_internal (hspec w hw).1
    have hrot_adj : ∀ a ∈ rotSet, G.Adj v (endPt P' hP2 a) := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨w, hw, haw⟩
      have hr := validChain_verts_reachable (hspec w hw).1 (endPt P' hP2 a)
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_toFinset.mp haw)))
      exact reachable_adj_of_le hle hD.1 (hS_adj w hw) hr
    have hstop_reach : ∀ e ∈ stopSet, ∃ w ∈ S, Reachable P' hP2 v w (endPt P' hP2 e) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      exact ⟨w, hw, validChain_verts_reachable (hspec w hw).1 _
        (List.mem_append_right _ List.mem_cons_self)⟩
    have hstop_adj : ∀ e ∈ stopSet, G.Adj v (endPt P' hP2 e) := by
      intro e he
      rcases hstop_reach e he with ⟨w, hw, hr⟩
      exact reachable_adj_of_le hle hD.1 (hS_adj w hw) hr
    let transformIdx : Fin P'.length → Sum (List V) (List V) := fun i =>
      if h : isInternal (P'[i.val]'i.isLt) v then
        let lr := splitAtV (P'[i.val]'i.isLt) v h
        Sum.inl ((if decide ((i, false) ∈ rotSet) then lr.1.reverse else lr.1) ++
          v :: (if decide ((i, true) ∈ rotSet) then lr.2.reverse else lr.2))
      else if decide ((i, false) ∈ stopSet) && decide ((i, true) ∈ stopSet) then
        Sum.inr (v :: P'[i.val]'i.isLt)
      else if decide ((i, false) ∈ stopSet) then
        if v ∈ P'[i.val]'i.isLt then Sum.inr (P'[i.val]'i.isLt) else Sum.inl (v :: P'[i.val]'i.isLt)
      else if decide ((i, true) ∈ stopSet) then
        if v ∈ P'[i.val]'i.isLt then Sum.inr (P'[i.val]'i.isLt) else Sum.inl (P'[i.val]'i.isLt ++ [v])
      else Sum.inl (P'[i.val]'i.isLt)
    let itemEdges : Sum (List V) (List V) → List (Sym2 V) := fun s =>
      match s with | Sum.inl p => pathEdges p | Sum.inr c => cycleEdges c
    let addedAt : Fin P'.length → Multiset (Sym2 V) := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) ∈ stopSet)).val.map
        (fun b => s(v, endPt P' hP2 (i, b))))
    let removedAt : Fin P'.length → Multiset (Sym2 V) := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
        (fun b => s(v, (arcTarget P' v (i, b)).getD v)))
    -- Local edge balance at every path index i
    have hlocal_edges : ∀ i : Fin P'.length,
        ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedAt i =
        ((pathEdges (P'[i.val]'i.isLt) : List (Sym2 V)) : Multiset (Sym2 V)) + addedAt i := by
      intro i
      have hp2 : 2 ≤ (P'[i.val]'i.isLt).length := hP2 _ (List.getElem_mem i.isLt)
      have hpne : P'[i.val]'i.isLt ≠ [] := length_ge_two_ne_nil hp2
      by_cases hint : isInternal (P'[i.val]'i.isLt) v
      · have hno_stop_f : (i, false) ∉ stopSet := fun h => hstop_ni _ h hint
        have hno_stop_t : (i, true) ∉ stopSet := fun h => hstop_ni _ h hint
        have hLne := splitAtV_left_ne (P'[i.val]'i.isLt) v hint
        have hRne := splitAtV_right_ne (P'[i.val]'i.isLt) v hint
        have hpeq := splitAtV_eq (P'[i.val]'i.isLt) v hint
        have hendF : endPt P' hP2 (i, false) = (splitAtV (P'[i.val]'i.isLt) v hint).1.head hLne :=
          head_eq_split_left hpne hint
        have hendT : endPt P' hP2 (i, true) = (splitAtV (P'[i.val]'i.isLt) v hint).2.getLast hRne :=
          getLast_eq_split_right hpne hint
        have htgtF : (arcTarget P' v (i, false)).getD v = (splitAtV (P'[i.val]'i.isLt) v hint).1.getLast hLne := by
          unfold arcTarget; simp [hint]
        have htgtT : (arcTarget P' v (i, true)).getD v = (splitAtV (P'[i.val]'i.isLt) v hint).2.head hRne := by
          unfold arcTarget; simp [hint]
        have hbool_add : addedAt i =
            (if (i, false) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).1.head hLne)} else 0) +
            (if (i, true) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).2.getLast hRne)} else 0) := by
          unfold addedAt
          rw [bool_filter_map_multiset]
          simp only [hno_stop_f, hno_stop_t, or_false, hendF, hendT]
        have hbool_rem : removedAt i =
            (if (i, false) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).1.getLast hLne)} else 0) +
            (if (i, true) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).2.head hRne)} else 0) := by
          unfold removedAt
          rw [bool_filter_map_multiset]
          simp only [htgtF, htgtT]
        dsimp only [transformIdx, itemEdges]
        rw [dif_pos hint, hbool_add, hbool_rem]
        by_cases hf : (i, false) ∈ rotSet <;> by_cases ht : (i, true) ∈ rotSet
        · simp only [hf, ht, decide_true, ↓reduceIte]
          have hrb := rotate_both_edges _ _ hLne hRne v
          rw [← hpeq] at hrb
          simpa [Sym2.eq_swap, add_assoc] using hrb
        · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true]
          have hrl := rotate_left_edges _ (splitAtV (P'[i.val]'i.isLt) v hint).2 hLne v
          rw [← hpeq] at hrl
          simpa [Sym2.eq_swap] using hrl
        · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, zero_add, Bool.false_eq_true]
          have hrr := rotate_right_edges (splitAtV (P'[i.val]'i.isLt) v hint).1 _ hRne v
          rw [← hpeq] at hrr
          simpa using hrr
        · simp only [hf, ht, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true, ← hpeq]
      · have hno_rot_f : (i, false) ∉ rotSet := fun h => hint (hrot_int _ h)
        have hno_rot_t : (i, true) ∉ rotSet := fun h => hint (hrot_int _ h)
        have hrem0 : removedAt i = 0 := by
          unfold removedAt
          rw [bool_filter_map_multiset]
          simp [hno_rot_f, hno_rot_t]
        have hbool_add : addedAt i =
            (if (i, false) ∈ stopSet then {s(v, (P'[i.val]'i.isLt).head hpne)} else 0) +
            (if (i, true) ∈ stopSet then {s(v, (P'[i.val]'i.isLt).getLast hpne)} else 0) := by
          unfold addedAt
          rw [bool_filter_map_multiset]
          have hf_eq : endPt P' hP2 (i, false) = (P'[i.val]'i.isLt).head hpne := rfl
          have ht_eq : endPt P' hP2 (i, true) = (P'[i.val]'i.isLt).getLast hpne := rfl
          simp only [hno_rot_f, hno_rot_t, false_or, hf_eq, ht_eq]
        rw [hrem0, add_zero, hbool_add]
        dsimp only [transformIdx, itemEdges]
        rw [dif_neg hint]
        by_cases hf : (i, false) ∈ stopSet <;> by_cases ht : (i, true) ∈ stopSet
        · simp only [hf, ht, decide_true, Bool.and_self, ↓reduceIte]
          rw [cycleEdges_cons_eq v _ hpne]
          ac_rfl
        · simp only [hf, ht, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, add_zero]
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp only [hvp, ↓reduceIte]
            have hne_f : endPt P' hP2 (i, false) ≠ v := (hstop_adj _ hf).ne.symm
            have hoth : v = otherEndPt P' hP2 (i, false) :=
              ((not_isInternal_iff_not_mem_or_otherEnd hne_f).mp hint).resolve_left (not_not.mpr hvp)
            have hvlast : v = (P'[i.val]'i.isLt).getLast hpne := hoth
            rw [cycleEdges_eq_pathEdges_add _ hp2, ← hvlast]
          · simp only [hvp, ↓reduceIte, pathEdges_cons_ne_nil v _ hpne]
            have hcons : ((s(v, (P'[i.val]'i.isLt).head hpne) :: pathEdges (P'[i.val]'i.isLt) :
                List (Sym2 V)) : Multiset (Sym2 V)) =
                {s(v, (P'[i.val]'i.isLt).head hpne)} + (pathEdges (P'[i.val]'i.isLt) : Multiset (Sym2 V)) := by
              rw [Multiset.singleton_add]; rfl
            rw [hcons, add_comm]
        · simp only [hf, ht, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, zero_add]
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp only [hvp, ↓reduceIte]
            have hne_t : endPt P' hP2 (i, true) ≠ v := (hstop_adj _ ht).ne.symm
            have hoth : v = otherEndPt P' hP2 (i, true) :=
              ((not_isInternal_iff_not_mem_or_otherEnd hne_t).mp hint).resolve_left (not_not.mpr hvp)
            have hvhead : v = (P'[i.val]'i.isLt).head hpne := hoth
            rw [cycleEdges_eq_pathEdges_add _ hp2, ← hvhead, Sym2.eq_swap]
          · simp only [hvp, ↓reduceIte, pathEdges_snoc _ hpne v]
            simp only [← Multiset.coe_add, Multiset.coe_singleton, Sym2.eq_swap]
        · simp only [hf, ht, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hlocal_mem_G : ∀ i : Fin P'.length, ∀ e ∈ itemEdges (transformIdx i), e ∈ G.edgeSet := by
      intro i e he
      have he_m : e ∈ ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedAt i :=
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr he))
      rw [hlocal_edges i, Multiset.mem_add] at he_m
      rcases he_m with hp_mem | hadd_mem
      · exact SimpleGraph.edgeSet_mono hle ((hD.1 _ (List.getElem_mem i.isLt)).2.2 e (Multiset.mem_coe.mp hp_mem))
      · unfold addedAt at hadd_mem
        rcases Multiset.mem_map.mp hadd_mem with ⟨b, hb, rfl⟩
        have hb' : (i, b) ∈ rotSet ∨ (i, b) ∈ stopSet :=
          (Finset.mem_filter.mp (show b ∈ (Finset.univ : Finset Bool).filter _ from hb)).2
        rcases hb' with hrot | hstop
        · exact hrot_adj (i, b) hrot
        · exact hstop_adj (i, b) hstop
    let items : List (Sum (List V) (List V)) := (List.finRange P'.length).map transformIdx
    let addedP : List (List V) := items.filterMap sumInl
    let addedC : List (List V) := items.filterMap sumInr
    refine ⟨addedP, addedC ++ C', ⟨?_, ?_, ?_⟩, ?_⟩
    -- 1. All paths in `addedP` satisfy `IsLPath G`
    · intro q hq
      rcases List.mem_filterMap.mp hq with ⟨s, hs, hsq⟩
      rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      have hedge : ∀ e ∈ pathEdges q, e ∈ G.edgeSet := by
        intro e he
        cases hti : transformIdx i with
        | inl p' =>
          rw [hti] at hsq
          have hqp : p' = q := Option.some.inj hsq
          subst hqp
          have hmem : e ∈ itemEdges (transformIdx i) := by rw [hti]; exact he
          exact hlocal_mem_G i e hmem
        | inr c' => rw [hti] at hsq; simp [sumInl] at hsq
      have hp_valid := hD.1 (P'[i.val]'i.isLt) (List.getElem_mem i.isLt)
      dsimp only [transformIdx] at hsq
      by_cases hint : isInternal (P'[i.val]'i.isLt) v
      · rw [dif_pos hint] at hsq
        have hqeq : q = (if decide ((i, false) ∈ rotSet) then (splitAtV (P'[i.val]'i.isLt) v hint).1.reverse
              else (splitAtV (P'[i.val]'i.isLt) v hint).1) ++
            v :: (if decide ((i, true) ∈ rotSet) then (splitAtV (P'[i.val]'i.isLt) v hint).2.reverse
              else (splitAtV (P'[i.val]'i.isLt) v hint).2) := (Option.some.inj hsq).symm
        have hpeq := splitAtV_eq (P'[i.val]'i.isLt) v hint
        refine ⟨?_, ?_, hedge⟩
        · rw [hqeq, rotate_len_eq, ← hpeq]; exact hp_valid.1
        · rw [hqeq]; exact nodup_rotate_sides (hpeq ▸ hp_valid.2.1) _ _
      · rw [dif_neg hint] at hsq
        by_cases hf : (i, false) ∈ stopSet <;> by_cases ht : (i, true) ∈ stopSet
        · simp [hf, ht, sumInl] at hsq
        · simp only [hf, ht, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte] at hsq
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp [hvp, sumInl] at hsq
          · simp only [hvp, ↓reduceIte, sumInl, Option.some.injEq] at hsq
            subst hsq
            exact ⟨by simp; have := hp_valid.1; omega, List.nodup_cons.mpr ⟨hvp, hp_valid.2.1⟩, hedge⟩
        · simp only [hf, ht, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] at hsq
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp [hvp, sumInl] at hsq
          · simp only [hvp, ↓reduceIte, sumInl, Option.some.injEq] at hsq
            subst hsq
            refine ⟨by simp; have := hp_valid.1; omega, ?_, hedge⟩
            rw [List.nodup_append]
            exact ⟨hp_valid.2.1, List.nodup_singleton v, fun a ha b hb => by
              rw [List.mem_singleton.mp hb]; intro hab; exact hvp (hab ▸ ha)⟩
        · simp only [hf, ht, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
            sumInl, Option.some.injEq] at hsq
          subst hsq
          exact ⟨hp_valid.1, hp_valid.2.1, hedge⟩
    -- 2. All cycles in `addedC ++ C'` satisfy `IsLCycle G`
    · intro c hc
      rcases List.mem_append.mp hc with hc_new | hc_old
      · rcases List.mem_filterMap.mp hc_new with ⟨s, hs, hsc⟩
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        have hedge : ∀ e ∈ cycleEdges c, e ∈ G.edgeSet := by
          intro e he
          cases hti : transformIdx i with
          | inl p' => rw [hti] at hsc; simp [sumInr] at hsc
          | inr c' =>
            rw [hti] at hsc
            have hcp : c' = c := Option.some.inj hsc
            subst hcp
            have hmem : e ∈ itemEdges (transformIdx i) := by rw [hti]; exact he
            exact hlocal_mem_G i e hmem
        have hp_valid := hD.1 (P'[i.val]'i.isLt) (List.getElem_mem i.isLt)
        dsimp only [transformIdx] at hsc
        by_cases hint : isInternal (P'[i.val]'i.isLt) v
        · rw [dif_pos hint] at hsc; simp [sumInr] at hsc
        · rw [dif_neg hint] at hsc
          by_cases hf : (i, false) ∈ stopSet <;> by_cases ht : (i, true) ∈ stopSet
          · simp only [hf, ht, decide_true, Bool.and_self, ↓reduceIte, sumInr, Option.some.injEq] at hsc
            subst hsc
            have hne_f : endPt P' hP2 (i, false) ≠ v := (hstop_adj _ hf).ne.symm
            have hne_t : endPt P' hP2 (i, true) ≠ v := (hstop_adj _ ht).ne.symm
            have hv_not : v ∉ P'[i.val]'i.isLt := by
              rcases (not_isInternal_iff_not_mem_or_otherEnd hne_f).mp hint with hnot | hoth
              · exact hnot
              · exact absurd hoth.symm hne_t
            exact ⟨by simp; have := hp_valid.1; omega,
              List.nodup_cons.mpr ⟨hv_not, hp_valid.2.1⟩, hedge⟩
          · simp only [hf, ht, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte] at hsc
            by_cases hvp : v ∈ P'[i.val]'i.isLt
            · simp only [hvp, ↓reduceIte, sumInr, Option.some.injEq] at hsc
              subst hsc
              have hne_f : endPt P' hP2 (i, false) ≠ v := (hstop_adj _ hf).ne.symm
              have hoth : v = otherEndPt P' hP2 (i, false) :=
                ((not_isInternal_iff_not_mem_or_otherEnd hne_f).mp hint).resolve_left (not_not.mpr hvp)
              rcases hstop_reach _ hf with ⟨w, hw, hr⟩
              exact ⟨stopping_length_ge_three hD (hS_not_adj w hw) hr hint hoth, hp_valid.2.1, hedge⟩
            · simp [hvp, sumInr] at hsc
          · simp only [hf, ht, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte] at hsc
            by_cases hvp : v ∈ P'[i.val]'i.isLt
            · simp only [hvp, ↓reduceIte, sumInr, Option.some.injEq] at hsc
              subst hsc
              have hne_t : endPt P' hP2 (i, true) ≠ v := (hstop_adj _ ht).ne.symm
              have hoth : v = otherEndPt P' hP2 (i, true) :=
                ((not_isInternal_iff_not_mem_or_otherEnd hne_t).mp hint).resolve_left (not_not.mpr hvp)
              rcases hstop_reach _ ht with ⟨w, hw, hr⟩
              exact ⟨stopping_length_ge_three hD (hS_not_adj w hw) hr hint hoth, hp_valid.2.1, hedge⟩
            · simp [hvp, sumInr] at hsc
          · simp [hf, ht, sumInr] at hsc
      · exact ⟨(hD.2.1 c hc_old).1, (hD.2.1 c hc_old).2.1,
          fun e he => SimpleGraph.edgeSet_mono hle ((hD.2.1 c hc_old).2.2 e he)⟩
    -- 3. Global edge multiset identity
    · unfold decompEdgeList
      rw [List.flatMap_append]
      have hitems_edges :
          ((addedP.flatMap pathEdges ++ addedC.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
          ∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V)) := by
        dsimp only [addedP, addedC]
        rw [filterMap_inl_inr_edges items pathEdges cycleEdges]
        have hlen_items : items.length = P'.length := by simp [items]
        refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hlen_items]; exact i.isLt⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, by rw [hlen_items]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_)
        simp only [items, itemEdges, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        cases transformIdx ⟨i.val, by rw [← hlen_items]; exact i.isLt⟩ <;> rfl
      have hsum_local :
          (∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V))) +
            (∑ i : Fin P'.length, removedAt i) =
          ((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
            (∑ i : Fin P'.length, addedAt i) := by
        rw [← Finset.sum_add_distrib, list_finRange_flatMap_multiset P' pathEdges,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => hlocal_edges i)
      have hsum_added : ∑ i : Fin P'.length, addedAt i =
          (rotSet.val.map (fun a => s(v, endPt P' hP2 a))) +
          (stopSet.val.map (fun e => s(v, endPt P' hP2 e))) := by
        have hdisj_rs : Disjoint rotSet stopSet := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hstop_ni e h2 (hrot_int e h1)
        have hunion : ∑ i : Fin P'.length, addedAt i =
            (rotSet ∪ stopSet).val.map (fun e => s(v, endPt P' hP2 e)) := by
          rw [← sum_fin_bool_multiset (rotSet ∪ stopSet) (fun e => s(v, endPt P' hP2 e))]
          apply Finset.sum_congr rfl
          intro i _
          have hfilt : (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) ∈ stopSet) =
              (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∪ stopSet) := by
            ext b; simp [Finset.mem_union]
          unfold addedAt; rw [hfilt]
        rw [hunion, ← Finset.disjUnion_eq_union _ _ hdisj_rs, Finset.disjUnion_val, Multiset.map_add]
      have hsum_removed : ∑ i : Fin P'.length, removedAt i =
          rotSet.val.map (fun a => s(v, (arcTarget P' v a).getD v)) :=
        sum_fin_bool_multiset rotSet (fun a => s(v, (arcTarget P' v a).getD v))
      have hrot_val : rotSet.val = ∑ w ∈ S, ((arcsF w : List (Fin P'.length × Bool)) : Multiset _) := by
        unfold rotSet
        rw [biUnion_val_of_pairwise_disjoint S (fun w => (arcsF w).toFinset) hrot_disj]
        apply Finset.sum_congr rfl
        intro w hw
        exact list_toFinset_val_of_nodup (harcs_nodup w hw)
      have hstop_val : stopSet.val = S.val.map stopF :=
        Finset.image_val_of_injOn hstop_inj
      have htelescope : ∑ i : Fin P'.length, addedAt i =
          (∑ i : Fin P'.length, removedAt i) + (S.image (fun w => s(v, w))).val := by
        rw [hsum_added, hsum_removed, hrot_val, hstop_val]
        have hS_img : (S.image (fun w => s(v, w))).val = S.val.map (fun w => s(v, w)) :=
          Finset.image_val_of_injOn (fun _ _ _ _ h => sym2_mk_left_injective v h)
        rw [hS_img]
        have hmap_sum1 :
            (∑ w ∈ S, ((arcsF w : List (Fin P'.length × Bool)) : Multiset _)).map
              (fun a => s(v, endPt P' hP2 a)) =
            ∑ w ∈ S, (((arcsF w).map (fun a => s(v, endPt P' hP2 a)) : List (Sym2 V)) : Multiset _) := by
          rw [multiset_map_finset_sum]
          exact Finset.sum_congr rfl (fun _ _ => Multiset.map_coe _ _)
        have hmap_sum2 :
            (∑ w ∈ S, ((arcsF w : List (Fin P'.length × Bool)) : Multiset _)).map
              (fun a => s(v, (arcTarget P' v a).getD v)) =
            ∑ w ∈ S, (((arcsF w).filterMap (fun a => (arcTarget P' v a).map (fun y => s(v, y))) :
              List (Sym2 V)) : Multiset _) := by
          rw [multiset_map_finset_sum]
          apply Finset.sum_congr rfl
          intro w hw
          rw [Multiset.map_coe]
          congr 1
          exact filterMap_arcTarget_eq_map (fun y => s(v, y)) (arcsF w)
            (validChain_arcs_internal (hspec w hw).1)
        have hstop_sum :
            (S.val.map stopF).map (fun e => s(v, endPt P' hP2 e)) =
            ∑ w ∈ S, ({s(v, endPt P' hP2 (stopF w))} : Multiset (Sym2 V)) := by
          rw [Multiset.map_map]
          exact multiset_map_eq_sum_singleton S (fun w => s(v, endPt P' hP2 (stopF w)))
        have hS_sum :
            S.val.map (fun w => s(v, w)) = ∑ w ∈ S, ({s(v, w)} : Multiset (Sym2 V)) :=
          multiset_map_eq_sum_singleton S (fun w => s(v, w))
        rw [hmap_sum1, hmap_sum2, hstop_sum, hS_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w hw
        have hbal := chain_edges_balance (hspec w hw).1
        simpa [← Multiset.coe_add, Multiset.coe_singleton] using hbal
      rw [htelescope, ← add_assoc] at hsum_local
      have hcancel :
          (∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V))) =
          ((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
            (S.image (fun w => s(v, w))).val := by
        have hswap :
            (∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V))) +
              (∑ i : Fin P'.length, removedAt i) =
            (((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
              (S.image (fun w => s(v, w))).val) + (∑ i : Fin P'.length, removedAt i) := by
          rw [hsum_local]; ac_rfl
        exact add_right_cancel hswap
      have hgoal :
          ((addedP.flatMap pathEdges ++ (addedC.flatMap cycleEdges ++ C'.flatMap cycleEdges) :
            List (Sym2 V)) : Multiset (Sym2 V)) =
          ((decompEdgeList P' C' : List (Sym2 V)) : Multiset (Sym2 V)) +
            (S.image (fun w => s(v, w))).val := by
        have h1 :
            ((addedP.flatMap pathEdges ++ (addedC.flatMap cycleEdges ++ C'.flatMap cycleEdges) :
              List (Sym2 V)) : Multiset (Sym2 V)) =
            ((addedP.flatMap pathEdges ++ addedC.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
            ((C'.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) := by
          simp only [← Multiset.coe_add]; ac_rfl
        rw [h1, hitems_edges, hcancel]
        unfold decompEdgeList
        simp only [← Multiset.coe_add]
        ac_rfl
      rw [hgoal, hD.2.2, hEdges_eq]
    -- 4. Total count conservation
    · have hlen_items : addedP.length + addedC.length = P'.length := by
        have h1 := filterMap_inl_inr_length items
        rw [List.length_map, List.length_finRange] at h1
        exact h1
      rw [List.length_append]
      omega

/-- Endpoint pair of a path (empty if path is empty). -/
private def pathEndPair (p : List V) : List V :=
  match p with
  | [] => []
  | a :: t => [a, (a :: t).getLast (List.cons_ne_nil _ _)]

/-- Multiset of all `2 * P.length` path endpoints in `P`. -/
private def endMultiset (P : List (List V)) : Multiset V :=
  ((P.flatMap pathEndPair : List V) : Multiset V)

private lemma count_endMultiset (P : List (List V)) (x : V) :
    Multiset.count x (endMultiset P) = endCount P x := by
  induction P with
  | nil => simp [endMultiset, endCount]
  | cons p ps ih =>
    cases p with
    | nil =>
      change Multiset.count x (endMultiset ps) = 0 + endCount ps x
      rw [zero_add]; exact ih
    | cons a t =>
      change Multiset.count x
          ((([a, (a :: t).getLast (List.cons_ne_nil _ _)] : List V) : Multiset V) + endMultiset ps) =
        ((if x = a then 1 else 0) +
          (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) + endCount ps x
      rw [Multiset.count_add, ih]
      change Multiset.count x (a ::ₘ (a :: t).getLast (List.cons_ne_nil _ _) ::ₘ 0) + endCount ps x = _
      rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_zero]
      by_cases h1 : x = a <;> by_cases h2 : x = (a :: t).getLast (List.cons_ne_nil _ _) <;>
        simp [h1, h2, eq_comm, Nat.add_comm]

private lemma pathEnds_eq_pair (p : List V) (hp : p ≠ []) :
    ((pathEndPair p : List V) : Multiset V) = {p.head hp} + {p.getLast hp} := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a t =>
    simp only [pathEndPair, List.head_cons]
    change (a ::ₘ (a :: t).getLast (List.cons_ne_nil _ _) ::ₘ 0) = _
    rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_zero]

/-- Single-Edge Extension (no cycle closing): absorbs a single edge `s(v, w)` into a path-only
decomposition `P` along a nodup chain ending at a path avoiding `v`, preserving `P.length`
and shifting `endCount` by `+1` at `v` and `-1` at `w`. -/
private lemma single_edge_ext [Fintype V] {G G' : SimpleGraph V}
    {P : List (List V)} (hD : IsDecomp G' P [])
    (hle : G' ≤ G) {v w : V} (hvw : G.Adj v w)
    (hEdges_eq : G'.edgeSet.toFinite.toFinset.val + {s(v, w)} = G.edgeSet.toFinite.toFinset.val)
    {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop)
    (hnd : (arcs.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup)
    (hv_not : v ∉ P[stop.1.val]'stop.1.isLt) :
    ∃ P' : List (List V), IsDecomp G P' [] ∧ P'.length = P.length ∧
      ∀ x : V, endCount P' x + (if x = w then 1 else 0) = endCount P x + (if x = v then 1 else 0) := by
  have harcs_nodup : arcs.Nodup :=
    List.Nodup.of_map (endPt P hP2) (List.nodup_append.mp hnd).1
  let rotSet : Finset (Fin P.length × Bool) := arcs.toFinset
  have hrot_int : ∀ a ∈ rotSet, isInternal (P[a.1.val]'a.1.isLt) v := fun a ha =>
    validChain_arcs_internal hc a (List.mem_toFinset.mp ha)
  have hstop_ni : ¬ isInternal (P[stop.1.val]'stop.1.isLt) v := validChain_stop_not_internal hc
  have hrot_adj : ∀ a ∈ rotSet, G.Adj v (endPt P hP2 a) := fun a ha =>
    reachable_adj_of_le hle hD.1 hvw
      (validChain_verts_reachable hc _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_toFinset.mp ha))))
  have hstop_adj : G.Adj v (endPt P hP2 stop) :=
    reachable_adj_of_le hle hD.1 hvw
      (validChain_verts_reachable hc _ (List.mem_append_right _ List.mem_cons_self))
  let newPath : Fin P.length → List V := fun i =>
    if h : isInternal (P[i.val]'i.isLt) v then
      let lr := splitAtV (P[i.val]'i.isLt) v h
      (if decide ((i, false) ∈ rotSet) then lr.1.reverse else lr.1) ++
        v :: (if decide ((i, true) ∈ rotSet) then lr.2.reverse else lr.2)
    else if i = stop.1 then
      if stop.2 then (P[i.val]'i.isLt) ++ [v] else v :: (P[i.val]'i.isLt)
    else P[i.val]'i.isLt
  let P' : List (List V) := (List.finRange P.length).map newPath
  let addedEdgesAt : Fin P.length → Multiset (Sym2 V) := fun i =>
    (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop)).val.map
      (fun b => s(v, endPt P hP2 (i, b))))
  let removedEdgesAt : Fin P.length → Multiset (Sym2 V) := fun i =>
    (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
      (fun b => s(v, (arcTarget P v (i, b)).getD v)))
  have hlocal_edges : ∀ i : Fin P.length,
      ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedEdgesAt i =
      ((pathEdges (P[i.val]'i.isLt) : List (Sym2 V)) : Multiset (Sym2 V)) + addedEdgesAt i := by
    intro i
    have hpne : P[i.val]'i.isLt ≠ [] := length_ge_two_ne_nil (hP2 _ (List.getElem_mem i.isLt))
    by_cases hint : isInternal (P[i.val]'i.isLt) v
    · have hne_stop : i ≠ stop.1 := fun h => hstop_ni (h ▸ hint)
      have hLne := splitAtV_left_ne (P[i.val]'i.isLt) v hint
      have hRne := splitAtV_right_ne (P[i.val]'i.isLt) v hint
      have hpeq := splitAtV_eq (P[i.val]'i.isLt) v hint
      have hendF : endPt P hP2 (i, false) = (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne :=
        head_eq_split_left hpne hint
      have hendT : endPt P hP2 (i, true) = (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne :=
        getLast_eq_split_right hpne hint
      have htgtF : (arcTarget P v (i, false)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne := by
        unfold arcTarget; simp [hint]
      have htgtT : (arcTarget P v (i, true)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne := by
        unfold arcTarget; simp [hint]
      have hbool_add : addedEdgesAt i =
          (if (i, false) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne)} else 0) +
          (if (i, true) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne)} else 0) := by
        unfold addedEdgesAt
        rw [bool_filter_map_multiset]
        have hnf : (i, false) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
        have hnt : (i, true) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
        simp only [hnf, hnt, or_false, hendF, hendT]
      have hbool_rem : removedEdgesAt i =
          (if (i, false) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne)} else 0) +
          (if (i, true) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne)} else 0) := by
        unfold removedEdgesAt
        rw [bool_filter_map_multiset]
        simp only [htgtF, htgtT]
      dsimp only [newPath]
      rw [dif_pos hint, hbool_add, hbool_rem]
      by_cases hf : (i, false) ∈ rotSet <;> by_cases ht : (i, true) ∈ rotSet
      · simp only [hf, ht, decide_true, ↓reduceIte]
        have hrb := rotate_both_edges _ _ hLne hRne v
        rw [← hpeq] at hrb
        simpa [Sym2.eq_swap, add_assoc] using hrb
      · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true]
        have hrl := rotate_left_edges _ (splitAtV (P[i.val]'i.isLt) v hint).2 hLne v
        rw [← hpeq] at hrl
        simpa [Sym2.eq_swap] using hrl
      · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, zero_add, Bool.false_eq_true]
        have hrr := rotate_right_edges (splitAtV (P[i.val]'i.isLt) v hint).1 _ hRne v
        rw [← hpeq] at hrr
        simpa using hrr
      · simp only [hf, ht, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true, ← hpeq]
    · have hno_rot_f : (i, false) ∉ rotSet := fun h => hint (hrot_int _ h)
      have hno_rot_t : (i, true) ∉ rotSet := fun h => hint (hrot_int _ h)
      have hrem0 : removedEdgesAt i = 0 := by
        unfold removedEdgesAt
        rw [bool_filter_map_multiset]
        simp [hno_rot_f, hno_rot_t]
      rw [hrem0, add_zero]
      dsimp only [newPath]
      rw [dif_neg hint]
      by_cases his : i = stop.1
      · rw [if_pos his]
        have hadd : addedEdgesAt i = {s(v, endPt P hP2 (i, stop.2))} := by
          unfold addedEdgesAt
          rw [bool_filter_map_multiset]
          cases hb : stop.2
          · have h1 : (i, false) = stop := Prod.ext his hb.symm
            have h2 : (i, true) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
            simp [hno_rot_t, h1, h2]
          · have h1 : (i, false) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
            have h2 : (i, true) = stop := Prod.ext his hb.symm
            simp [hno_rot_f, h1, h2]
        rw [hadd]
        cases hb : stop.2
        · simp only [Bool.false_eq_true, ↓reduceIte, pathEdges_cons_ne_nil v _ hpne]
          have hcons : ((s(v, (P[i.val]'i.isLt).head hpne) :: pathEdges (P[i.val]'i.isLt) :
              List (Sym2 V)) : Multiset (Sym2 V)) =
              {s(v, (P[i.val]'i.isLt).head hpne)} + (pathEdges (P[i.val]'i.isLt) : Multiset (Sym2 V)) := by
            rw [Multiset.singleton_add]; rfl
          rw [hcons, add_comm]; rfl
        · simp only [↓reduceIte, pathEdges_snoc _ hpne v]
          simp only [← Multiset.coe_add, Multiset.coe_singleton, Sym2.eq_swap]; rfl
      · rw [if_neg his]
        have hadd0 : addedEdgesAt i = 0 := by
          unfold addedEdgesAt
          rw [bool_filter_map_multiset]
          have hnf : (i, false) ≠ stop := fun h => his (congr_arg Prod.fst h)
          have hnt : (i, true) ≠ stop := fun h => his (congr_arg Prod.fst h)
          simp [hno_rot_f, hno_rot_t, hnf, hnt]
        rw [hadd0, add_zero]
  have hlocal_mem_G : ∀ i : Fin P.length, ∀ e ∈ pathEdges (newPath i), e ∈ G.edgeSet := by
    intro i e he
    have he_m : e ∈ ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedEdgesAt i :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr he))
    rw [hlocal_edges i, Multiset.mem_add] at he_m
    rcases he_m with hp_mem | hadd_mem
    · exact SimpleGraph.edgeSet_mono hle ((hD.1 _ (List.getElem_mem i.isLt)).2.2 e (Multiset.mem_coe.mp hp_mem))
    · unfold addedEdgesAt at hadd_mem
      rcases Multiset.mem_map.mp hadd_mem with ⟨b, hb, rfl⟩
      have hb' : (i, b) ∈ rotSet ∨ (i, b) = stop :=
        (Finset.mem_filter.mp (show b ∈ (Finset.univ : Finset Bool).filter _ from hb)).2
      rcases hb' with hrot | rfl
      · exact hrot_adj (i, b) hrot
      · exact hstop_adj
  have hnewPath_valid : ∀ i : Fin P.length, IsLPath G (newPath i) := by
    intro i
    have hp_valid := hD.1 (P[i.val]'i.isLt) (List.getElem_mem i.isLt)
    refine ⟨?_, ?_, hlocal_mem_G i⟩
    · dsimp only [newPath]
      by_cases hint : isInternal (P[i.val]'i.isLt) v
      · rw [dif_pos hint, rotate_len_eq, ← splitAtV_eq _ _ hint]; exact hp_valid.1
      · rw [dif_neg hint]
        by_cases his : i = stop.1
        · rw [if_pos his]
          cases stop.2 <;> simp <;> have := hp_valid.1 <;> omega
        · rw [if_neg his]; exact hp_valid.1
    · dsimp only [newPath]
      by_cases hint : isInternal (P[i.val]'i.isLt) v
      · rw [dif_pos hint]
        exact nodup_rotate_sides (splitAtV_eq (P[i.val]'i.isLt) v hint ▸ hp_valid.2.1) _ _
      · rw [dif_neg hint]
        by_cases his : i = stop.1
        · rw [if_pos his]
          have hv_not_p : v ∉ P[i.val]'i.isLt := his ▸ hv_not
          cases stop.2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact List.nodup_cons.mpr ⟨hv_not_p, hp_valid.2.1⟩
          · simp only [↓reduceIte]
            rw [List.nodup_append]
            exact ⟨hp_valid.2.1, List.nodup_singleton v, fun a ha b hb' => by
              rw [List.mem_singleton.mp hb']; intro hab; exact hv_not_p (hab ▸ ha)⟩
        · rw [if_neg his]; exact hp_valid.2.1
  -- Global edge balance
  have hglobal_edges : ((decompEdgeList P' [] : List (Sym2 V)) : Multiset (Sym2 V)) =
      G.edgeSet.toFinite.toFinset.val := by
    unfold decompEdgeList
    simp only [List.flatMap_nil, List.append_nil]
    have hP'_sum : ((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        ∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V)) := by
      rw [list_finRange_flatMap_multiset P' pathEdges]
      have hlen : P'.length = P.length := by simp [P']
      refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hlen]; exact i.isLt⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, by rw [hlen]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      simp [P']
    have hsum_local :
        (∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V))) +
          (∑ i : Fin P.length, removedEdgesAt i) =
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
          (∑ i : Fin P.length, addedEdgesAt i) := by
      rw [← Finset.sum_add_distrib, list_finRange_flatMap_multiset P pathEdges,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hlocal_edges i)
    have hstop_not_rot : stop ∉ rotSet := fun h => hstop_ni (hrot_int stop h)
    have hsum_add : ∑ i : Fin P.length, addedEdgesAt i =
        ((arcs.map (fun a => s(v, endPt P hP2 a)) ++ [s(v, endPt P hP2 stop)] : List (Sym2 V)) :
          Multiset (Sym2 V)) := by
      have heq : ∑ i : Fin P.length, addedEdgesAt i =
          (insert stop rotSet).val.map (fun e => s(v, endPt P hP2 e)) := by
        rw [← sum_fin_bool_multiset (insert stop rotSet) (fun e => s(v, endPt P hP2 e))]
        apply Finset.sum_congr rfl
        intro i _
        have hfilt : (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop) =
            (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ insert stop rotSet) := by
          ext b; simp [or_comm]
        unfold addedEdgesAt; rw [hfilt]
      rw [heq, Finset.insert_val_of_notMem hstop_not_rot]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      simp only [Multiset.map_cons, ← Multiset.coe_add, Multiset.coe_singleton, Multiset.map_coe]
      rw [← Multiset.singleton_add, add_comm]
    have hsum_rem : ∑ i : Fin P.length, removedEdgesAt i =
        ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
          Multiset (Sym2 V)) := by
      rw [sum_fin_bool_multiset rotSet (fun a => s(v, (arcTarget P v a).getD v))]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      rw [Multiset.map_coe]
      congr 1
      exact filterMap_arcTarget_eq_map (fun y => s(v, y)) arcs (validChain_arcs_internal hc)
    rw [hsum_add, hsum_rem, chain_edges_balance hc] at hsum_local
    have hcancel :
        (∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V))) =
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) + {s(v, w)} := by
      have hswap :
          (∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V))) +
            ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
              Multiset (Sym2 V)) =
          (((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) + {s(v, w)}) +
            ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
              Multiset (Sym2 V)) := by
        rw [hsum_local]; ac_rfl
      exact add_right_cancel hswap
    rw [hP'_sum, hcancel]
    have hD22 := hD.2.2
    unfold decompEdgeList at hD22
    simp only [List.flatMap_nil, List.append_nil] at hD22
    rw [hD22, hEdges_eq]
  -- Global endpoint multiset balance
  have hend_bal : endMultiset P' + {w} = endMultiset P + {v} := by
    let remEndsAt : Fin P.length → Multiset V := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop)).val.map
        (fun b => endPt P hP2 (i, b)))
    let addEndsAt : Fin P.length → Multiset V := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
        (fun b => (arcTarget P v (i, b)).getD v)) +
      (if i = stop.1 then {v} else 0)
    have hlocal_ends : ∀ i : Fin P.length,
        ((pathEndPair (newPath i) : List V) : Multiset V) + remEndsAt i =
        ((pathEndPair (P[i.val]'i.isLt) : List V) : Multiset V) + addEndsAt i := by
      intro i
      have hpne : P[i.val]'i.isLt ≠ [] := length_ge_two_ne_nil (hP2 _ (List.getElem_mem i.isLt))
      have hnew_ne : newPath i ≠ [] := length_ge_two_ne_nil (hnewPath_valid i).1
      rw [pathEnds_eq_pair (newPath i) hnew_ne, pathEnds_eq_pair (P[i.val]'i.isLt) hpne]
      by_cases hint : isInternal (P[i.val]'i.isLt) v
      · have hne_stop : i ≠ stop.1 := fun h => hstop_ni (h ▸ hint)
        have hLne := splitAtV_left_ne (P[i.val]'i.isLt) v hint
        have hRne := splitAtV_right_ne (P[i.val]'i.isLt) v hint
        have hp_head := head_eq_split_left hpne hint
        have hp_last := getLast_eq_split_right hpne hint
        have htgtF : (arcTarget P v (i, false)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne := by
          unfold arcTarget; simp [hint]
        have htgtT : (arcTarget P v (i, true)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne := by
          unfold arcTarget; simp [hint]
        have hrem_i : remEndsAt i =
            (if (i, false) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).1.head hLne} else 0) +
            (if (i, true) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne} else 0) := by
          unfold remEndsAt
          rw [bool_filter_map_multiset]
          have hnf : (i, false) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
          have hnt : (i, true) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
          have hf_eq : endPt P hP2 (i, false) = (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne := hp_head
          have ht_eq : endPt P hP2 (i, true) = (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne := hp_last
          simp only [hnf, hnt, or_false, hf_eq, ht_eq]
        have hadd_i : addEndsAt i =
            (if (i, false) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne} else 0) +
            (if (i, true) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).2.head hRne} else 0) := by
          unfold addEndsAt
          rw [if_neg hne_stop, add_zero, bool_filter_map_multiset]
          simp only [htgtF, htgtT]
        have hdef : newPath i =
            (if decide ((i, false) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).1.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).1) ++
              v :: (if decide ((i, true) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).2.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).2) := by
          dsimp only [newPath]; rw [dif_pos hint]
        have hnew_head : (newPath i).head hnew_ne =
            if (i, false) ∈ rotSet then (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne
            else (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne := by
          have hL' : (if decide ((i, false) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).1.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).1) ≠ [] := by
            cases decide ((i, false) ∈ rotSet) <;> simpa using hLne
          have hh : (newPath i).head hnew_ne =
              (if decide ((i, false) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).1.reverse
                else (splitAtV (P[i.val]'i.isLt) v hint).1).head hL' := by
            generalize hq : newPath i = q at hnew_ne hdef ⊢
            subst hdef
            exact List.head_append_of_ne_nil hL'
          rw [hh]
          by_cases hf : (i, false) ∈ rotSet
          · simp only [hf, decide_true, ↓reduceIte]
            exact List.head_reverse (by simpa using hLne)
          · simp [hf]
        have hnew_last : (newPath i).getLast hnew_ne =
            if (i, true) ∈ rotSet then (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne
            else (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne := by
          have hR' : (if decide ((i, true) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).2.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).2) ≠ [] := by
            cases decide ((i, true) ∈ rotSet) <;> simpa using hRne
          have hl : (newPath i).getLast hnew_ne =
              (if decide ((i, true) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).2.reverse
                else (splitAtV (P[i.val]'i.isLt) v hint).2).getLast hR' := by
            generalize hq : newPath i = q at hnew_ne hdef ⊢
            subst hdef
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v _), List.getLast_cons hR']
          rw [hl]
          by_cases ht : (i, true) ∈ rotSet
          · simp only [ht, decide_true, ↓reduceIte]
            exact List.getLast_reverse (by simpa using hRne)
          · simp [ht]
        rw [hnew_head, hnew_last, hp_head, hp_last, hrem_i, hadd_i]
        by_cases hf : (i, false) ∈ rotSet <;> by_cases ht : (i, true) ∈ rotSet <;>
          simp only [hf, ht, ↓reduceIte, add_zero, zero_add] <;> ac_rfl
      · have hno_rot_f : (i, false) ∉ rotSet := fun h => hint (hrot_int _ h)
        have hno_rot_t : (i, true) ∉ rotSet := fun h => hint (hrot_int _ h)
        by_cases his : i = stop.1
        · have hrem_i : remEndsAt i = {endPt P hP2 (i, stop.2)} := by
            unfold remEndsAt
            rw [bool_filter_map_multiset]
            cases hb : stop.2
            · have h1 : (i, false) = stop := Prod.ext his hb.symm
              have h2 : (i, true) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
              simp [hno_rot_t, h1, h2]
            · have h1 : (i, false) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
              have h2 : (i, true) = stop := Prod.ext his hb.symm
              simp [hno_rot_f, h1, h2]
          have hadd_i : addEndsAt i = {v} := by
            unfold addEndsAt
            rw [bool_filter_map_multiset, if_pos his]
            simp [hno_rot_f, hno_rot_t]
          rw [hrem_i, hadd_i]
          cases hb : stop.2
          · have hdef : newPath i = v :: (P[i.val]'i.isLt) := by
              dsimp only [newPath]; rw [dif_neg hint, if_pos his, hb]; rfl
            have hh : (newPath i).head hnew_ne = v := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef; rfl
            have hl : (newPath i).getLast hnew_ne = (P[i.val]'i.isLt).getLast hpne := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef
              exact List.getLast_cons hpne
            have he_eq : endPt P hP2 (i, false) = (P[i.val]'i.isLt).head hpne := rfl
            rw [hh, hl, he_eq]; ac_rfl
          · have hdef : newPath i = (P[i.val]'i.isLt) ++ [v] := by
              dsimp only [newPath]; rw [dif_neg hint, if_pos his, hb]; rfl
            have hh : (newPath i).head hnew_ne = (P[i.val]'i.isLt).head hpne := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef
              exact List.head_append_of_ne_nil hpne
            have hl : (newPath i).getLast hnew_ne = v := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef
              exact List.getLast_append_singleton _
            have he_eq : endPt P hP2 (i, true) = (P[i.val]'i.isLt).getLast hpne := rfl
            rw [hh, hl, he_eq]; ac_rfl
        · have hrem_i : remEndsAt i = 0 := by
            unfold remEndsAt
            rw [bool_filter_map_multiset]
            have hnf : (i, false) ≠ stop := fun h => his (congr_arg Prod.fst h)
            have hnt : (i, true) ≠ stop := fun h => his (congr_arg Prod.fst h)
            simp [hno_rot_f, hno_rot_t, hnf, hnt]
          have hadd_i : addEndsAt i = 0 := by
            unfold addEndsAt
            rw [bool_filter_map_multiset, if_neg his]
            simp [hno_rot_f, hno_rot_t]
          have hdef : newPath i = P[i.val]'i.isLt := by
            dsimp only [newPath]; rw [dif_neg hint, if_neg his]
          rw [hrem_i, hadd_i, add_zero, add_zero]
          generalize hq : newPath i = q at hnew_ne hdef ⊢
          subst hdef; rfl
    have hsum_ends :
        endMultiset P' + (∑ i : Fin P.length, remEndsAt i) =
        endMultiset P + (∑ i : Fin P.length, addEndsAt i) := by
      have h1 : endMultiset P' = ∑ i : Fin P.length, ((pathEndPair (newPath i) : List V) : Multiset V) := by
        unfold endMultiset
        rw [list_finRange_flatMap_multiset P' pathEndPair]
        have hlen : P'.length = P.length := by simp [P']
        refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hlen]; exact i.isLt⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, by rw [hlen]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_)
        simp [P']
      have h2 : endMultiset P = ∑ i : Fin P.length, ((pathEndPair (P[i.val]'i.isLt) : List V) : Multiset V) :=
        list_finRange_flatMap_multiset P pathEndPair
      rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hlocal_ends i)
    have hstop_not_rot : stop ∉ rotSet := fun h => hstop_ni (hrot_int stop h)
    have hsum_rem_ends : ∑ i : Fin P.length, remEndsAt i =
        ((arcs.map (endPt P hP2) ++ [endPt P hP2 stop] : List V) : Multiset V) := by
      have heq : ∑ i : Fin P.length, remEndsAt i =
          (insert stop rotSet).val.map (endPt P hP2) := by
        rw [← sum_fin_bool_multiset (insert stop rotSet) (endPt P hP2)]
        apply Finset.sum_congr rfl
        intro i _
        have hfilt : (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop) =
            (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ insert stop rotSet) := by
          ext b; simp [or_comm]
        unfold remEndsAt; rw [hfilt]
      rw [heq, Finset.insert_val_of_notMem hstop_not_rot]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      simp only [Multiset.map_cons, ← Multiset.coe_add, Multiset.coe_singleton, Multiset.map_coe]
      rw [← Multiset.singleton_add, add_comm]
    have hsum_add_ends : ∑ i : Fin P.length, addEndsAt i =
        ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {v} := by
      have hsplit : ∑ i : Fin P.length, addEndsAt i =
          (∑ i : Fin P.length, (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
            (fun b => (arcTarget P v (i, b)).getD v))) +
          (∑ i : Fin P.length, if i = stop.1 then ({v} : Multiset V) else 0) :=
        Finset.sum_add_distrib
      rw [hsplit, Finset.sum_ite_eq' Finset.univ stop.1 (fun _ => ({v} : Multiset V))]
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [sum_fin_bool_multiset rotSet (fun a => (arcTarget P v a).getD v)]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      rw [Multiset.map_coe]
      congr 1
      exact filterMap_arcTarget_id_eq_map arcs (validChain_arcs_internal hc)
    rw [hsum_rem_ends, hsum_add_ends, chain_ends_balance hc] at hsum_ends
    have hswap :
        (endMultiset P' + {w}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) =
        (endMultiset P + {v}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) := by
      calc
        (endMultiset P' + {w}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V)
          = endMultiset P' + (((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {w}) := by ac_rfl
        _ = endMultiset P + (((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {v}) := hsum_ends
        _ = (endMultiset P + {v}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) := by ac_rfl
    exact add_right_cancel hswap
  refine ⟨P', ⟨?_, by simp, hglobal_edges⟩, by simp [P'], ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
    exact hnewPath_valid i
  · intro x
    have hcnt := congr_arg (Multiset.count x) hend_bal
    simp only [Multiset.count_add, Multiset.count_singleton, count_endMultiset] at hcnt
    simpa [eq_comm] using hcnt

end SimultaneousAbsorption

/- Section 5: Edge Deletion, Forest Decomposition, Cycle Absorption, and All-Odd Theorem -/
section AllOddTheorem

open scoped Classical

variable {V : Type}

/-- Instance-free degree of vertex `x` in `G` (avoids `Fintype (G.neighborSet x)` mismatches). -/
noncomputable def deg [Fintype V] (G : SimpleGraph V) (x : V) : ℕ :=
  (Finset.univ.filter (fun y => G.Adj x y)).card

lemma deg_eq_degree [Fintype V] (G : SimpleGraph V) (x : V) :
    deg G x = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold deg
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset]

private lemma deg_eq_card_incidence [Fintype V] (G : SimpleGraph V) (x : V) :
    deg G x = (G.edgeSet.toFinite.toFinset.filter (fun e => x ∈ e)).card := by
  rw [deg_eq_degree, ← SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]

private lemma deg_pos_iff_exists_adj [Fintype V] (G : SimpleGraph V) (x : V) :
    0 < deg G x ↔ ∃ y : V, G.Adj x y := by
  unfold deg
  rw [Finset.card_pos]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩

private lemma deg_mono [Fintype V] {G' G : SimpleGraph V} (hle : G' ≤ G) (x : V) :
    deg G' x ≤ deg G x := by
  unfold deg
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle (Finset.mem_filter.mp hy).2⟩

private lemma endCount_pos_of_odd_deg [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) {x : V} (hodd : Odd (deg G x)) :
    1 ≤ endCount P x :=
  endCount_pos_of_odd_degree hD (deg_eq_degree G x ▸ hodd)

private noncomputable def oddVerts [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun x => Odd (deg G x))

private noncomputable def posEvenVerts [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun x => 0 < deg G x ∧ Even (deg G x))

noncomputable def activeVerts [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun x => 0 < deg G x)

private lemma activeVerts_card_eq [Fintype V] (G : SimpleGraph V) :
    (activeVerts G).card = (oddVerts G).card + (posEvenVerts G).card := by
  have hunion : activeVerts G = oddVerts G ∪ posEvenVerts G := by
    ext x
    simp only [activeVerts, oddVerts, posEvenVerts, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hpos
      rcases Nat.even_or_odd (deg G x) with he | ho
      · exact Or.inr ⟨hpos, he⟩
      · exact Or.inl ho
    · intro h
      rcases h with ho | ⟨hpos, _⟩
      · rcases ho with ⟨k, hk⟩; omega
      · exact hpos
  have hdisj : Disjoint (oddVerts G) (posEvenVerts G) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [oddVerts, posEvenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (Nat.not_even_iff_odd.mpr h1) h2.2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma activeVerts_mono [Fintype V] {G' G : SimpleGraph V} (hle : G' ≤ G) :
    activeVerts G' ⊆ activeVerts G := by
  intro x hx
  simp only [activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact Nat.lt_of_lt_of_le hx (deg_mono hle x)

lemma sum_endCount_eq_twice_length [Fintype V] (P : List (List V))
    (hP : ∀ p ∈ P, 2 ≤ p.length) :
    ∑ x : V, endCount P x = 2 * P.length := by
  induction P with
  | nil => simp [endCount]
  | cons p ps ih =>
    have hp2 : 2 ≤ p.length := hP p List.mem_cons_self
    have hps2 : ∀ q ∈ ps, 2 ≤ q.length := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    cases p with
    | nil => simp at hp2
    | cons a t =>
      have hsplit : ∑ x : V, endCount ((a :: t) :: ps) x =
          (∑ x : V, (if x = a then 1 else 0)) +
          (∑ x : V, (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) +
          (∑ x : V, endCount ps x) := by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rfl
      rw [hsplit, ih hps2]
      simp [Finset.sum_ite_eq']
      omega

private lemma deleteEdges_edgeFinset_eq [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    (G.deleteEdges (E : Set (Sym2 V))).edgeSet.toFinite.toFinset =
    G.edgeSet.toFinite.toFinset \ E := by
  ext e
  simp [SimpleGraph.edgeSet_deleteEdges]

private lemma deleteEdges_edgeFinset_val_add [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeSet.toFinite.toFinset) :
    (G.deleteEdges (E : Set (Sym2 V))).edgeSet.toFinite.toFinset.val + E.val =
    G.edgeSet.toFinite.toFinset.val := by
  rw [deleteEdges_edgeFinset_eq]
  have hdisj : Disjoint (G.edgeSet.toFinite.toFinset \ E) E := Finset.sdiff_disjoint
  rw [← Finset.disjUnion_val (G.edgeSet.toFinite.toFinset \ E) E hdisj,
    Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hE]

private lemma deleteEdges_card_add [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeSet.toFinite.toFinset) :
    (G.deleteEdges (E : Set (Sym2 V))).edgeSet.toFinite.toFinset.card + E.card =
    G.edgeSet.toFinite.toFinset.card := by
  rw [deleteEdges_edgeFinset_eq]
  exact Finset.card_sdiff_add_card_eq_card hE

private lemma deleteEdges_deg_add [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeSet.toFinite.toFinset) (x : V) :
    deg (G.deleteEdges (E : Set (Sym2 V))) x + (E.filter (fun e => x ∈ e)).card =
    deg G x := by
  rw [deg_eq_card_incidence, deg_eq_card_incidence, deleteEdges_edgeFinset_eq]
  have hdisj : Disjoint ((G.edgeSet.toFinite.toFinset \ E).filter (fun e => x ∈ e))
      (E.filter (fun e => x ∈ e)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro (⟨⟨heG, _⟩, hx⟩ | ⟨heE, hx⟩)
    · exact ⟨heG, hx⟩
    · exact ⟨hE heE, hx⟩
  · rintro ⟨heG, hx⟩
    by_cases heE : e ∈ E
    · exact Or.inr ⟨heE, hx⟩
    · exact Or.inl ⟨⟨heG, heE⟩, hx⟩

private lemma mem_pathEdges_mem_list {p : List V} {u w : V} (h : s(u, w) ∈ pathEdges p) :
    u ∈ p ∧ w ∈ p := by
  induction p with
  | nil => simp [pathEdges] at h
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges] at h
    | cons b r =>
      simp only [pathEdges, List.mem_cons] at h
      rcases h with heq | htail
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
      · rcases ih htail with ⟨hu, hw⟩
        exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hw⟩

private lemma pathEdges_nodup_of_nodup {p : List V} (hnd : p.Nodup) : (pathEdges p).Nodup := by
  induction p with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b r =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hbr⟩
      simp only [pathEdges, List.nodup_cons]
      exact ⟨fun hmem => ha_not (mem_pathEdges_mem_list hmem).1, ih hbr⟩

private lemma cycleEdges_nodup_of_nodup {c : List V} (h3 : 3 ≤ c.length) (hnd : c.Nodup) :
    (cycleEdges c).Nodup := by
  cases c with
  | nil => simp at h3
  | cons a t =>
    cases t with
    | nil => simp at h3
    | cons b r =>
      cases r with
      | nil => simp at h3
      | cons d r' =>
        unfold cycleEdges
        rw [List.nodup_append]
        refine ⟨pathEdges_nodup_of_nodup hnd, List.nodup_singleton _, ?_⟩
        intro e he e' he'
        rw [List.mem_singleton.mp he']
        intro heq
        subst heq
        rcases List.nodup_cons.mp hnd with ⟨ha_not, hbr⟩
        change s((a :: b :: d :: r').getLast _, a) ∈ s(a, b) :: pathEdges (b :: d :: r') at he
        rcases List.mem_cons.mp he with he_ab | he_tail
        · rw [Sym2.eq_iff] at he_ab
          have hlast_eq : (a :: b :: d :: r').getLast (List.cons_ne_nil _ _) =
              (d :: r').getLast (List.cons_ne_nil _ _) := by
            simp [List.getLast_cons]
          rcases he_ab with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [hlast_eq] at h1
            exact ha_not (List.mem_cons_of_mem b (h1 ▸ List.getLast_mem (List.cons_ne_nil d r')))
          · rw [hlast_eq] at h1
            exact (List.nodup_cons.mp hbr).1 (h1 ▸ List.getLast_mem (List.cons_ne_nil d r'))
        · exact ha_not (mem_pathEdges_mem_list he_tail).2

private lemma incCount_eq_card_filter_toFinset (es : List (Sym2 V)) (hnd : es.Nodup) (x : V) :
    (es.toFinset.filter (fun e => x ∈ e)).card = incCount es x := by
  have h1 : (es.toFinset.filter (fun e => x ∈ e)).val =
      Multiset.filter (fun e => x ∈ e) es.toFinset.val := rfl
  rw [Finset.card_def, h1, list_toFinset_val_of_nodup hnd, Multiset.filter_coe, Multiset.coe_card]
  rfl

/-- Acyclicity predicate for simple graphs (no `Walk.IsCycle`). -/
private def IsAcyclicG (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (w : G.Walk v v), ¬ w.IsCycle

private lemma isAcyclicG_anti {G' G : SimpleGraph V} (hle : G' ≤ G) (h : IsAcyclicG G) :
    IsAcyclicG G' := by
  intro v w hw
  exact h (w.mapLe hle) (hw.mapLe hle)

private lemma walk_edges_eq_pathEdges_support {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.edges = pathEdges w.support := by
  induction w with
  | nil => rfl
  | @cons a b c hadj p ih =>
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons]
    cases hp : p.support with
    | nil => exact absurd hp (SimpleGraph.Walk.support_ne_nil p)
    | cons b' t =>
      have hbb : b' = b := by
        have hhd := SimpleGraph.Walk.head_support p
        simp [hp] at hhd
        exact hhd
      subst hbb
      rw [pathEdges, ih, hp]

/-- Extract a list-cycle `IsLCycle G c` from a graph that is not acyclic. -/
private lemma extract_lcycle_of_not_acyclic {G : SimpleGraph V} (h : ¬ IsAcyclicG G) :
    ∃ c : List V, IsLCycle G c := by
  unfold IsAcyclicG at h
  push Not at h
  rcases h with ⟨u, w, hw⟩
  let c : List V := w.support.dropLast
  have hsupp_len : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hclen : 3 ≤ c.length := by
    simp only [c, List.length_dropLast, hsupp_len]
    omega
  have hsupp_eq : w.support = c ++ [u] := by
    have hne : w.support ≠ [] := SimpleGraph.Walk.support_ne_nil w
    have hlast : w.support.getLast hne = u := SimpleGraph.Walk.getLast_support w
    have hdrop := (List.dropLast_append_getLast hne).symm
    simp only [c, hlast] at hdrop ⊢
    exact hdrop
  have hc_head : ∀ hne : c ≠ [], c.head hne = u := by
    intro hne
    have h1 := SimpleGraph.Walk.head_support w
    have haux : ∀ (s : List V) (hs : s ≠ []), s = c ++ [u] → s.head hs = c.head hne := by
      rintro _ hs rfl
      exact List.head_append_of_ne_nil hne
    exact (haux w.support (SimpleGraph.Walk.support_ne_nil w) hsupp_eq).symm.trans h1
  have hc_nodup : c.Nodup := by
    have htail_nd : w.support.tail.Nodup := hw.support_nodup
    cases hc : c with
    | nil => simp [hc] at hclen
    | cons a t =>
      have ha : a = u := by
        have := hc_head (by rw [hc]; exact List.cons_ne_nil _ _)
        simpa [hc] using this
      subst a
      rw [hc] at hsupp_eq
      have htail_eq : w.support.tail = t ++ [u] := by
        rw [hsupp_eq]; rfl
      rw [htail_eq, List.nodup_append] at htail_nd
      rw [List.nodup_cons]
      refine ⟨?_, htail_nd.1⟩
      intro hu_mem
      exact htail_nd.2.2 u hu_mem u List.mem_cons_self rfl
  have hce_eq : cycleEdges c = w.edges := by
    rw [walk_edges_eq_pathEdges_support w, hsupp_eq]
    have hc2 : 2 ≤ c.length := by omega
    have hcne : c ≠ [] := length_ge_two_ne_nil hc2
    rw [pathEdges_snoc c hcne u]
    have hce_aux : ∀ (q : List V) (hq2 : 2 ≤ q.length),
        q.head (length_ge_two_ne_nil hq2) = u →
        cycleEdges q = pathEdges q ++ [s(q.getLast (length_ge_two_ne_nil hq2), u)] := by
      intro q hq2 hqh
      cases q with
      | nil => simp at hq2
      | cons a t =>
        cases t with
        | nil => simp at hq2
        | cons b r =>
          simp only [List.head_cons] at hqh
          subst a
          rfl
    exact hce_aux c hc2 (hc_head hcne)
  refine ⟨c, hclen, hc_nodup, ?_⟩
  intro e he
  rw [hce_eq] at he
  exact SimpleGraph.Walk.edges_subset_edgeSet w he

/-- Helper: in an acyclic graph, any maximal-length simple path has degree-1 head endpoint. -/
private lemma max_path_head_deg_one [Fintype V] {G : SimpleGraph V} (hacyc : IsAcyclicG G)
    {p : List V} (hp : IsLPath G p)
    (hmax : ∀ q : List V, IsLPath G q → q.length ≤ p.length) :
    deg G (p.head (length_ge_two_ne_nil hp.1)) = 1 := by
  cases p with
  | nil => exact absurd hp.1 (by simp)
  | cons a t =>
    cases t with
    | nil => exact absurd hp.1 (by simp)
    | cons b r =>
      simp only [List.head_cons]
      have hab : G.Adj a b := hp.2.2 s(a, b) (by simp [pathEdges])
      unfold deg
      have hsub : Finset.univ.filter (fun w => G.Adj a w) = {b} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro haw
          by_contra hwb
          by_cases hwm : w ∈ a :: b :: r
          · have hwa : w ≠ a := haw.ne.symm
            have hwr : w ∈ r := by
              rcases List.mem_cons.mp hwm with rfl | hwm'
              · exact absurd rfl hwa
              · rcases List.mem_cons.mp hwm' with rfl | hwr'
                · exact absurd rfl hwb
                · exact hwr'
            obtain ⟨L, R, rfl⟩ := List.append_of_mem hwr
            let cyc : List V := a :: b :: (L ++ [w])
            have hcyc_len : 3 ≤ cyc.length := by simp [cyc]
            have hcyc_nd : cyc.Nodup := by
              have hpref : cyc <+: a :: b :: (L ++ w :: R) := by
                refine ⟨R, ?_⟩
                simp [cyc, List.append_assoc]
              exact hp.2.1.sublist hpref.sublist
            have hcyc_edges : ∀ e ∈ cycleEdges cyc, e ∈ G.edgeSet := by
              intro e he
              have hce := cycleEdges_eq_pathEdges_add cyc (by omega)
              have he_m : e ∈ (cycleEdges cyc : Multiset (Sym2 V)) := Multiset.mem_coe.mpr he
              rw [hce, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_singleton] at he_m
              rcases he_m with hpe | heq
              · have hsub_pe : pathEdges cyc ⊆ pathEdges (a :: b :: (L ++ w :: R)) := by
                  have hsplit : a :: b :: (L ++ w :: R) = cyc ++ R := by
                    simp [cyc, List.append_assoc]
                  rw [hsplit]
                  cases R with
                  | nil => simp
                  | cons r0 rs =>
                    rw [pathEdges_append_cons]
                    intro x hx
                    exact List.mem_append_left _ (by
                      have hsnoc := pathEdges_snoc cyc (by simp [cyc]) r0
                      rw [hsnoc]; exact List.mem_append_left _ hx)
                exact hp.2.2 e (hsub_pe hpe)
              · subst heq
                have hlast : cyc.getLast (length_ge_two_ne_nil (by omega)) = w := by
                  simp [cyc]
                have hhead : cyc.head (length_ge_two_ne_nil (by omega)) = a := rfl
                rw [hlast, hhead]
                exact haw.symm
            obtain ⟨⟨_, ⟨wcyc, hwcyc⟩⟩, _⟩ := exists_lcycle_sigma G cyc ⟨hcyc_len, hcyc_nd, hcyc_edges⟩
            exact hacyc wcyc hwcyc
          · have hlonger : IsLPath G (w :: a :: b :: r) := by
              refine ⟨by simp, List.nodup_cons.mpr ⟨hwm, hp.2.1⟩, ?_⟩
              intro e he
              change e ∈ s(w, a) :: pathEdges (a :: b :: r) at he
              rcases List.mem_cons.mp he with rfl | htail
              · exact haw.symm
              · exact hp.2.2 e htail
            have hle := hmax _ hlonger
            simp at hle
        · rintro rfl; exact hab
      rw [hsub, Finset.card_singleton]

private lemma isLPath_reverse {G : SimpleGraph V} {p : List V} (hp : IsLPath G p) :
    IsLPath G p.reverse := by
  refine ⟨by simpa using hp.1, List.nodup_reverse.mpr hp.2.1, ?_⟩
  intro e he
  exact hp.2.2 e ((pathEdges_reverse_perm p).mem_iff.mp he)

/-- Forest Decomposition: every acyclic graph with no positive even-degree vertices
decomposes into edge-disjoint paths with `endCount P x = 1` on odd-degree vertices and `0` elsewhere. -/
private lemma forest_decomp [Fintype V] (G : SimpleGraph V) (hacyc : IsAcyclicG G)
    (heven0 : posEvenVerts G = ∅) :
    ∃ P : List (List V), IsDecomp G P [] ∧
      ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  suffices h : ∀ m : ℕ, ∀ (G : SimpleGraph V),
      G.edgeSet.toFinite.toFinset.card = m → IsAcyclicG G → posEvenVerts G = ∅ →
      ∃ P : List (List V), IsDecomp G P [] ∧
        ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 by
    exact h G.edgeSet.toFinite.toFinset.card G rfl hacyc heven0
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm hacyc heven0
    by_cases hempty : G.edgeSet.toFinite.toFinset = ∅
    · refine ⟨[], ⟨by simp, by simp, ?_⟩, ?_⟩
      · unfold decompEdgeList
        change (0 : Multiset (Sym2 V)) = G.edgeSet.toFinite.toFinset.val
        rw [hempty]; rfl
      · intro x
        have hdeg0 : deg G x = 0 := by
          rw [deg_eq_card_incidence, hempty]; simp
        simp [endCount, hdeg0]
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have he₀_mem : e₀ ∈ G.edgeSet := (Set.Finite.mem_toFinset _).mp he₀
      have hex2 : ∃ p : List V, IsLPath G p ∧ p.length = 2 := by
        induction e₀ using Sym2.ind with
        | _ a₀ b₀ =>
          have hab₀ : G.Adj a₀ b₀ := he₀_mem
          refine ⟨[a₀, b₀], ⟨by simp, ?_, ?_⟩, rfl⟩
          · simp [hab₀.ne]
          · intro e he; simp only [pathEdges, List.mem_singleton] at he; subst he; exact hab₀
      let maxLen : ℕ := Nat.findGreatest (fun k => ∃ p : List V, IsLPath G p ∧ p.length = k)
        (Fintype.card V)
      have h2le : 2 ≤ Fintype.card V := by
        rcases hex2 with ⟨p0, hp0, hp0len⟩
        have hcard : p0.length ≤ Fintype.card V := by
          simpa [List.toFinset_card_of_nodup hp0.2.1] using Finset.card_le_univ p0.toFinset
        omega
      have hmax_spec : ∃ p : List V, IsLPath G p ∧ p.length = maxLen :=
        Nat.findGreatest_spec (P := fun k => ∃ p : List V, IsLPath G p ∧ p.length = k) (m := 2) h2le hex2
      rcases hmax_spec with ⟨p, hp, hplen⟩
      have hmax : ∀ q : List V, IsLPath G q → q.length ≤ p.length := by
        intro q hq
        have hqle : q.length ≤ Fintype.card V := by
          simpa [List.toFinset_card_of_nodup hq.2.1] using Finset.card_le_univ q.toFinset
        rw [hplen]
        exact Nat.le_findGreatest hqle ⟨q, hq, rfl⟩
      have hpne : p ≠ [] := length_ge_two_ne_nil hp.1
      have hdeg_head : deg G (p.head hpne) = 1 := max_path_head_deg_one hacyc hp hmax
      have hdeg_last : deg G (p.getLast hpne) = 1 := by
        have hrev_ne : p.reverse ≠ [] := by simpa using hpne
        have hrev_deg := max_path_head_deg_one hacyc (isLPath_reverse hp)
          (fun q hq => by rw [List.length_reverse]; exact hmax q hq)
        simpa [List.head_reverse hrev_ne] using hrev_deg
      have hhead_ne_last : p.head hpne ≠ p.getLast hpne := by
        cases p with
        | nil => exact absurd rfl hpne
        | cons a t =>
          cases t with
          | nil => exact absurd hp.1 (by simp)
          | cons b r =>
            simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]
            intro heq
            exact (List.nodup_cons.mp hp.2.1).1 (heq ▸ List.getLast_mem _)
      let E : Finset (Sym2 V) := (pathEdges p).toFinset
      have hE_sub : E ⊆ G.edgeSet.toFinite.toFinset := by
        intro e he
        exact (Set.Finite.mem_toFinset _).mpr (hp.2.2 e (List.mem_toFinset.mp he))
      let G' : SimpleGraph V := G.deleteEdges (E : Set (Sym2 V))
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hpe_nd : (pathEdges p).Nodup := pathEdges_nodup_of_nodup hp.2.1
      have hE_pos : 0 < E.card := by
        rw [List.toFinset_card_of_nodup hpe_nd]
        cases p with
        | nil => exact absurd rfl hpne
        | cons a t =>
          cases t with
          | nil => exact absurd hp.1 (by simp)
          | cons b r => simp [pathEdges]
      have hcard_lt : G'.edgeSet.toFinite.toFinset.card < m := by
        have := deleteEdges_card_add G E hE_sub
        omega
      have hdeg' : ∀ x : V, deg G' x + incCount (pathEdges p) x = deg G x := by
        intro x
        rw [← incCount_eq_card_filter_toFinset (pathEdges p) hpe_nd x]
        exact deleteEdges_deg_add G E hE_sub x
      have heven0' : posEvenVerts G' = ∅ := by
        ext x
        simp only [posEvenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hpos heven
        have hinc := incCount_pathEdges hp.1 hp.2.1 x
        have hdx := hdeg' x
        by_cases h1 : x = p.head hpne
        · have hinc1 : incCount (pathEdges p) x = 1 := by
            rw [hinc, h1]; simp [hhead_ne_last]
          have hG1 : deg G x = 1 := h1 ▸ hdeg_head
          omega
        · by_cases h2 : x = p.getLast hpne
          · have hinc1 : incCount (pathEdges p) x = 1 := by
              rw [hinc, h2]; simp [Ne.symm hhead_ne_last]
            have hG1 : deg G x = 1 := h2 ▸ hdeg_last
            omega
          · have hinc_even : Even (incCount (pathEdges p) x) := by
              rw [hinc]; simp only [h1, h2, ↓reduceIte, add_zero]
              split_ifs <;> simp
            have hG_even : Even (deg G x) := by
              rw [← hdx]; exact heven.add hinc_even
            have hG_pos : 0 < deg G x := by omega
            have hmem : x ∈ posEvenVerts G := by
              simp [posEvenVerts, hG_pos, hG_even]
            rw [heven0] at hmem
            exact Finset.notMem_empty x hmem
      obtain ⟨P', hD', hend'⟩ := ih G'.edgeSet.toFinite.toFinset.card hcard_lt G' rfl
        (isAcyclicG_anti hle hacyc) heven0'
      refine ⟨p :: P', ⟨?_, by simp, ?_⟩, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · have hq'' := hD'.1 q hq'
          exact ⟨hq''.1, hq''.2.1, fun e he => SimpleGraph.edgeSet_mono hle (hq''.2.2 e he)⟩
      · unfold decompEdgeList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [← Multiset.coe_add]
        have hD'22 := hD'.2.2
        unfold decompEdgeList at hD'22
        simp only [List.flatMap_nil, List.append_nil] at hD'22
        rw [hD'22, ← list_toFinset_val_of_nodup hpe_nd, add_comm]
        exact deleteEdges_edgeFinset_val_add G E hE_sub
      · intro x
        have hend_cons : endCount (p :: P') x =
            (if x = p.head hpne then 1 else 0) + (if x = p.getLast hpne then 1 else 0) + endCount P' x := by
          cases p with
          | nil => exact absurd rfl hpne
          | cons a t => rfl
        rw [hend_cons, hend' x]
        have hinc := incCount_pathEdges hp.1 hp.2.1 x
        have hdx := hdeg' x
        by_cases h1 : x = p.head hpne
        · have hinc1 : incCount (pathEdges p) x = 1 := by rw [hinc, h1]; simp [hhead_ne_last]
          have hG1 : deg G x = 1 := h1 ▸ hdeg_head
          have hG'0 : deg G' x = 0 := by omega
          rw [hG1, hG'0]
          simp [h1, hhead_ne_last]
        · by_cases h2 : x = p.getLast hpne
          · have hinc1 : incCount (pathEdges p) x = 1 := by rw [hinc, h2]; simp [Ne.symm hhead_ne_last]
            have hG1 : deg G x = 1 := h2 ▸ hdeg_last
            have hG'0 : deg G' x = 0 := by omega
            rw [hG1, hG'0]
            simp [h2, Ne.symm hhead_ne_last]
          · have hinc_even : Even (incCount (pathEdges p) x) := by
              rw [hinc]; simp only [h1, h2, ↓reduceIte, add_zero]
              split_ifs <;> simp
            have hodd_iff : Odd (deg G' x) ↔ Odd (deg G x) := by
              rcases hinc_even with ⟨k, hk⟩
              constructor <;> rintro ⟨m', hm'⟩
              · exact ⟨m' + k, by omega⟩
              · exact ⟨m' - k, by omega⟩
            simp [h1, h2, hodd_iff]

/-- Inductive helper for absorbing the remaining `m - 1` edges of a cycle in the All-Odd case. -/
private lemma absorb_chain_tail [Fintype V] {G : SimpleGraph V} (heven0 : posEvenVerts G = ∅)
    (v₀ : V) :
    ∀ (rem : List V) (cur : V) (curG : SimpleGraph V) (curP : List (List V)),
      ∀ (hrem_ne : rem ≠ []),
      rem.getLast hrem_ne = v₀ →
      cur ∉ rem →
      rem.Nodup →
      curG ≤ G →
      (∀ e ∈ pathEdges (cur :: rem), e ∈ G.edgeSet ∧ e ∉ curG.edgeSet) →
      curG.edgeSet.toFinite.toFinset.val + ((pathEdges (cur :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) =
        G.edgeSet.toFinite.toFinset.val →
      IsDecomp curG curP [] →
      (∀ x : V, endCount curP x + (if x = cur then 1 else 0) =
        (if Odd (deg G x) then 1 else 0) + (if x = v₀ then 1 else 0)) →
      ∃ P : List (List V), IsDecomp G P [] ∧
        ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  intro rem
  induction rem with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons nxt more ih =>
    intro cur curG curP hrem_ne hlast hcur_not hrem_nd hle hpe_spec hEdges_eq hD hend
    have hP2 : ∀ p ∈ curP, 2 ≤ p.length := fun p hp => (hD.1 p hp).1
    have hcur_ne_nxt : cur ≠ nxt := fun h => hcur_not (h ▸ List.mem_cons_self)
    have hcur_ne_v0 : cur ≠ v₀ := fun h => hcur_not (h ▸ hlast ▸ List.getLast_mem hrem_ne)
    have hedge_step : s(cur, nxt) ∈ G.edgeSet ∧ s(cur, nxt) ∉ curG.edgeSet :=
      hpe_spec s(cur, nxt) (by simp [pathEdges])
    have hadj_G : G.Adj cur nxt := hedge_step.1
    have hnot_curG : ¬ curG.Adj cur nxt := hedge_step.2
    have hcur_odd : Odd (deg G cur) := by
      have hpos : 0 < deg G cur := (deg_pos_iff_exists_adj G cur).mpr ⟨nxt, hadj_G⟩
      rcases Nat.even_or_odd (deg G cur) with he | ho
      · exfalso
        have : cur ∈ posEvenVerts G := by simp [posEvenVerts, hpos, he]
        rw [heven0] at this; exact Finset.notMem_empty cur this
      · exact ho
    have hend_cur0 : endCount curP cur = 0 := by
      have h := hend cur
      simp only [↓reduceIte, hcur_odd, hcur_ne_v0] at h
      omega
    have hend_adj : ∀ x : V, G.Adj cur x → 1 ≤ endCount curP x := by
      intro x hx
      have hx_ne : x ≠ cur := hx.ne.symm
      have hx_odd : Odd (deg G x) := by
        have hpos : 0 < deg G x := (deg_pos_iff_exists_adj G x).mpr ⟨cur, hx.symm⟩
        rcases Nat.even_or_odd (deg G x) with he | ho
        · exfalso
          have : x ∈ posEvenVerts G := by simp [posEvenVerts, hpos, he]
          rw [heven0] at this; exact Finset.notMem_empty x this
        · exact ho
      have h := hend x
      simp only [hx_ne, hx_odd, ↓reduceIte, add_zero] at h
      omega
    obtain ⟨x_stop, hr, stop, hstop_end, hstop_ni⟩ :=
      exists_stopping_reachable hD hnot_curG
        (fun x hx => hend_adj x (reachable_adj_of_le hle hD.1 hadj_G hx))
    have hstop_ne_cur : endPt curP hP2 stop ≠ cur := by
      rw [hstop_end]; exact reachable_ne_v hD.1 hcur_ne_nxt.symm hr
    have hcur_not_stop : cur ∉ curP[stop.1.val]'stop.1.isLt := by
      rcases (not_isInternal_iff_not_mem_or_otherEnd hstop_ne_cur).mp hstop_ni with hnot | hoth
      · exact hnot
      · exfalso
        have h1 : 1 ≤ endCount curP cur := by
          rw [endCount_eq_card_endPt curP hP2 cur]
          exact Finset.card_pos.mpr ⟨(stop.1, !stop.2), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hoth.symm⟩
        omega
    obtain ⟨arcs, hchain, hnd_chain⟩ := exists_nodup_chain_of_reachable hr hstop_end hstop_ni
    cases more with
    | nil =>
      have hnxt_eq : nxt = v₀ := by simpa using hlast
      subst hnxt_eq
      have hpe_sing : ((pathEdges [cur, nxt] : List (Sym2 V)) : Multiset (Sym2 V)) = {s(cur, nxt)} := rfl
      rw [hpe_sing] at hEdges_eq
      obtain ⟨P', hD', _, hend'⟩ := single_edge_ext hD hle hadj_G hEdges_eq hchain hnd_chain hcur_not_stop
      refine ⟨P', hD', ?_⟩
      intro x
      have h1 := hend' x
      have h2 := hend x
      omega
    | cons nxt2 more' =>
      let remEdges : Finset (Sym2 V) := (pathEdges (nxt :: nxt2 :: more')).toFinset
      have hrem_nd_pe : (pathEdges (nxt :: nxt2 :: more')).Nodup :=
        pathEdges_nodup_of_nodup hrem_nd
      have hrem_sub : remEdges ⊆ G.edgeSet.toFinite.toFinset := by
        intro e he
        exact (Set.Finite.mem_toFinset _).mpr
          (hpe_spec e (List.mem_cons_of_mem _ (List.mem_toFinset.mp he))).1
      let midG : SimpleGraph V := G.deleteEdges (remEdges : Set (Sym2 V))
      have hmid_le_G : midG ≤ G := SimpleGraph.deleteEdges_le _
      have hcur_le_mid : curG ≤ midG := by
        intro a b hab
        simp only [midG, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remEdges, List.mem_toFinset]
        exact ⟨hle hab, fun hmem => (hpe_spec s(a, b) (List.mem_cons_of_mem _ hmem)).2 hab⟩
      have hcur_add_mid : curG.edgeSet.toFinite.toFinset.val + {s(cur, nxt)} =
          midG.edgeSet.toFinite.toFinset.val := by
        have h1 : curG.edgeSet.toFinite.toFinset.val + {s(cur, nxt)} + remEdges.val =
            G.edgeSet.toFinite.toFinset.val := by
          rw [list_toFinset_val_of_nodup hrem_nd_pe]
          have hcons : ((pathEdges (cur :: nxt :: nxt2 :: more') : List (Sym2 V)) : Multiset (Sym2 V)) =
              {s(cur, nxt)} + ((pathEdges (nxt :: nxt2 :: more') : List (Sym2 V)) : Multiset (Sym2 V)) := by
            simp only [pathEdges]; rw [Multiset.singleton_add]; rfl
          rw [← hEdges_eq, hcons, add_assoc]
        have h2 := deleteEdges_edgeFinset_val_add G remEdges hrem_sub
        exact add_right_cancel (h1.trans h2.symm)
      have hmid_adj : midG.Adj cur nxt := by
        have hpe_nd : (pathEdges (cur :: nxt :: nxt2 :: more')).Nodup :=
          pathEdges_nodup_of_nodup (List.nodup_cons.mpr ⟨hcur_not, hrem_nd⟩)
        have hnot_rem : s(cur, nxt) ∉ pathEdges (nxt :: nxt2 :: more') :=
          (List.nodup_cons.mp hpe_nd).1
        simp only [midG, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remEdges, List.mem_toFinset]
        exact ⟨hadj_G, hnot_rem⟩
      obtain ⟨midP, hmidD, _, hmid_end⟩ :=
        single_edge_ext hD hcur_le_mid hmid_adj hcur_add_mid hchain hnd_chain hcur_not_stop
      have hrem_ne' : nxt2 :: more' ≠ [] := List.cons_ne_nil _ _
      have hlast' : (nxt2 :: more').getLast hrem_ne' = v₀ := by
        simpa [List.getLast_cons hrem_ne'] using hlast
      have hmid_edges_eq : midG.edgeSet.toFinite.toFinset.val +
          ((pathEdges (nxt :: nxt2 :: more') : List (Sym2 V)) : Multiset (Sym2 V)) =
          G.edgeSet.toFinite.toFinset.val := by
        rw [← list_toFinset_val_of_nodup hrem_nd_pe]
        exact deleteEdges_edgeFinset_val_add G remEdges hrem_sub
      exact ih nxt midG midP hrem_ne' hlast'
        (List.nodup_cons.mp hrem_nd).1 (List.nodup_cons.mp hrem_nd).2
        hmid_le_G
        (fun e he => ⟨(hpe_spec e (List.mem_cons_of_mem _ he)).1,
          by simp [midG, SimpleGraph.edgeSet_deleteEdges, remEdges, he]⟩)
        hmid_edges_eq hmidD
        (fun x => by have h1 := hmid_end x; have h2 := hend x; omega)

private lemma cycleEdges_reverse_tail_multiset (v₀ : V) (t : List V) (ht : 2 ≤ t.length) :
    ((cycleEdges (v₀ :: t.reverse) : List (Sym2 V)) : Multiset (Sym2 V)) =
    ((cycleEdges (v₀ :: t) : List (Sym2 V)) : Multiset (Sym2 V)) := by
  have htne : t ≠ [] := length_ge_two_ne_nil ht
  have htrne : t.reverse ≠ [] := by simpa using htne
  rw [cycleEdges_cons_eq v₀ t.reverse htrne, cycleEdges_cons_eq v₀ t htne]
  have hperm : (pathEdges t.reverse : Multiset (Sym2 V)) = (pathEdges t : Multiset (Sym2 V)) :=
    Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm t)
  rw [hperm, List.head_reverse htrne, List.getLast_reverse htrne]
  ac_rfl

/-- Absorbs a simple cycle `c` into a path-only decomposition `P₀` of `G \ cycleEdges c`
when `G` has no positive even-degree vertices. -/
private lemma absorb_cycle_all_odd [Fintype V] {G : SimpleGraph V} (heven0 : posEvenVerts G = ∅)
    {c : List V} (hc : IsLCycle G c)
    {P₀ : List (List V)}
    (hD₀ : IsDecomp (G.deleteEdges ((cycleEdges c).toFinset : Set (Sym2 V))) P₀ [])
    (hend₀ : ∀ x : V, endCount P₀ x = if Odd (deg G x) then 1 else 0) :
    ∃ P : List (List V), IsDecomp G P [] ∧
      ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  cases c with
  | nil => exact absurd hc.1 (by simp)
  | cons v₀ t =>
    cases t with
    | nil => exact absurd hc.1 (by simp)
    | cons v₁ r =>
      cases r with
      | nil => exact absurd hc.1 (by simp)
      | cons v₂ r' =>
        let G₀ : SimpleGraph V := G.deleteEdges ((cycleEdges (v₀ :: v₁ :: v₂ :: r')).toFinset : Set (Sym2 V))
        have hle₀ : G₀ ≤ G := SimpleGraph.deleteEdges_le _
        have hP2 : ∀ p ∈ P₀, 2 ≤ p.length := fun p hp => (hD₀.1 p hp).1
        let vlast : V := (v₂ :: r').getLast (List.cons_ne_nil _ _)
        have hv0_not : v₀ ∉ v₁ :: v₂ :: r' := (List.nodup_cons.mp hc.2.1).1
        have hv1_not : v₁ ∉ v₂ :: r' := (List.nodup_cons.mp (List.nodup_cons.mp hc.2.1).2).1
        have hvlast_mem : vlast ∈ v₂ :: r' := List.getLast_mem (List.cons_ne_nil v₂ r')
        have hwne : v₁ ≠ vlast := fun h => hv1_not (h ▸ hvlast_mem)
        have hv1_ne_v0 : v₁ ≠ v₀ := fun h => hv0_not (h ▸ List.mem_cons_self)
        have hvlast_ne_v0 : vlast ≠ v₀ := fun h => hv0_not (h ▸ List.mem_cons_of_mem v₁ hvlast_mem)
        have hmem_e1 : s(v₀, v₁) ∈ cycleEdges (v₀ :: v₁ :: v₂ :: r') := by
          simp [cycleEdges, pathEdges]
        have hmem_e2 : s(v₀, vlast) ∈ cycleEdges (v₀ :: v₁ :: v₂ :: r') := by
          have hlast_eq : (v₀ :: v₁ :: v₂ :: r').getLast (List.cons_ne_nil _ _) = vlast := by
            simp [vlast]
          simp [cycleEdges, hlast_eq, Sym2.eq_swap]
        have hadj_1 : G.Adj v₀ v₁ := hc.2.2 _ hmem_e1
        have hadj_2 : G.Adj v₀ vlast := hc.2.2 _ hmem_e2
        have hnot_1 : ¬ G₀.Adj v₀ v₁ := by
          simp [G₀, SimpleGraph.deleteEdges_adj, hmem_e1]
        have hnot_2 : ¬ G₀.Adj v₀ vlast := by
          simp [G₀, SimpleGraph.deleteEdges_adj, hmem_e2]
        have hv0_le1 : endCount P₀ v₀ ≤ 1 := by rw [hend₀ v₀]; split_ifs <;> omega
        have hend_adj : ∀ x : V, G.Adj v₀ x → 1 ≤ endCount P₀ x := by
          intro x hx
          have hpos : 0 < deg G x := (deg_pos_iff_exists_adj G x).mpr ⟨v₀, hx.symm⟩
          have hodd : Odd (deg G x) := by
            rcases Nat.even_or_odd (deg G x) with he | ho
            · exfalso
              have : x ∈ posEvenVerts G := by simp [posEvenVerts, hpos, he]
              rw [heven0] at this; exact Finset.notMem_empty x this
            · exact ho
          rw [hend₀ x]; simp [hodd]
        obtain ⟨w, hw_or, x_stop, hr, stop, hstop_end, hv0_not_stop⟩ :=
          exists_stopping_avoid_v_of_two_sources hD₀ hwne hv1_ne_v0 hvlast_ne_v0 hnot_1 hnot_2 hv0_le1
            (fun x hx => by
              rcases hx with hx1 | hx2
              · exact hend_adj x (reachable_adj_of_le hle₀ hD₀.1 hadj_1 hx1)
              · exact hend_adj x (reachable_adj_of_le hle₀ hD₀.1 hadj_2 hx2))
        have hstop_ni : ¬ isInternal (P₀[stop.1.val]'stop.1.isLt) v₀ := fun hint => hv0_not_stop hint.1
        obtain ⟨arcs, hchain, hnd_chain⟩ := exists_nodup_chain_of_reachable hr hstop_end hstop_ni
        have horient : ∃ (rest : List V),
            rest ≠ [] ∧ (v₀ :: w :: rest).Nodup ∧
            ((cycleEdges (v₀ :: w :: rest) : List (Sym2 V)) : Multiset (Sym2 V)) =
              ((cycleEdges (v₀ :: v₁ :: v₂ :: r') : List (Sym2 V)) : Multiset (Sym2 V)) := by
          rcases hw_or with rfl | rfl
          · exact ⟨v₂ :: r', List.cons_ne_nil _ _, hc.2.1, rfl⟩
          · let t := v₁ :: v₂ :: r'
            have htlen : 2 ≤ t.length := by simp [t]
            have htrne : t.reverse ≠ [] := by simp [t]
            have htr_head : t.reverse.head htrne = vlast := by
              rw [List.head_reverse htrne]; simp [t, vlast]
            cases htr : t.reverse with
            | nil => exact absurd htr htrne
            | cons a rest =>
              have ha : a = vlast := by simpa [htr] using htr_head
              subst ha
              have hrest_ne : rest ≠ [] := by
                have hlen : (vlast :: rest).length = t.length := by
                  have hrev := List.length_reverse (as := t)
                  rw [htr] at hrev
                  exact hrev
                intro h; subst h; simp at hlen; omega
              have hnd' : (v₀ :: vlast :: rest).Nodup := by
                rw [← htr, List.nodup_cons]
                refine ⟨by rw [List.mem_reverse]; exact hv0_not,
                  List.nodup_reverse.mpr (List.nodup_cons.mp hc.2.1).2⟩
              refine ⟨rest, hrest_ne, hnd', ?_⟩
              rw [← htr]
              exact cycleEdges_reverse_tail_multiset v₀ t htlen
        rcases horient with ⟨rest, hrest_ne, hnd_orient, hce_perm⟩
        have hce_len_orient : 3 ≤ (v₀ :: w :: rest).length := by
          cases rest with
          | nil => exact absurd rfl hrest_ne
          | cons _ _ => simp
        have hce_nodup_orient : (cycleEdges (v₀ :: w :: rest)).Nodup :=
          cycleEdges_nodup_of_nodup hce_len_orient hnd_orient
        have hce_toFinset_eq : (cycleEdges (v₀ :: w :: rest)).toFinset =
            (cycleEdges (v₀ :: v₁ :: v₂ :: r')).toFinset := by
          ext e
          simp only [List.mem_toFinset]
          have := congr_arg (e ∈ ·) hce_perm
          simpa using this
        have hce_edges_G : ∀ e ∈ cycleEdges (v₀ :: w :: rest), e ∈ G.edgeSet := by
          intro e he
          have : e ∈ cycleEdges (v₀ :: v₁ :: v₂ :: r') := by
            have := congr_arg (e ∈ ·) hce_perm
            exact (by simpa using this : e ∈ cycleEdges (v₀ :: w :: rest) ↔ _).mp he
          exact hc.2.2 e this
        let rem : List V := rest ++ [v₀]
        have hrem_ne : rem ≠ [] := by simp [rem]
        have hce_split : cycleEdges (v₀ :: w :: rest) = s(v₀, w) :: pathEdges (w :: rem) := by
          have hwrest_ne : w :: rest ≠ [] := List.cons_ne_nil _ _
          have h1 : cycleEdges (v₀ :: w :: rest) =
              pathEdges (v₀ :: w :: rest) ++ [s((v₀ :: w :: rest).getLast (List.cons_ne_nil _ _), v₀)] := by
            cases rest with
            | nil => exact absurd rfl hrest_ne
            | cons _ _ => rfl
          rw [h1]
          have hlast_eq : (v₀ :: w :: rest).getLast (List.cons_ne_nil _ _) =
              (w :: rest).getLast hwrest_ne := List.getLast_cons hwrest_ne
          rw [hlast_eq, pathEdges, List.cons_append, ← pathEdges_snoc (w :: rest) hwrest_ne v₀]
          rfl
        have hrem_pe_nd : (pathEdges (w :: rem)).Nodup := by
          rw [hce_split] at hce_nodup_orient
          exact (List.nodup_cons.mp hce_nodup_orient).2
        have he1_not_rem : s(v₀, w) ∉ pathEdges (w :: rem) := by
          rw [hce_split] at hce_nodup_orient
          exact (List.nodup_cons.mp hce_nodup_orient).1
        let remE : Finset (Sym2 V) := (pathEdges (w :: rem)).toFinset
        have hremE_sub : remE ⊆ G.edgeSet.toFinite.toFinset := by
          intro e he
          exact (Set.Finite.mem_toFinset _).mpr
            (hce_edges_G e (by rw [hce_split]; exact List.mem_cons_of_mem _ (List.mem_toFinset.mp he)))
        let G₁ : SimpleGraph V := G.deleteEdges (remE : Set (Sym2 V))
        have hG₁_le_G : G₁ ≤ G := SimpleGraph.deleteEdges_le _
        have hG₀_le_G₁ : G₀ ≤ G₁ := by
          intro a b hab
          simp only [G₀, SimpleGraph.deleteEdges_adj, Finset.mem_coe] at hab
          rw [← hce_toFinset_eq, List.mem_toFinset, hce_split, List.mem_cons, not_or] at hab
          simp only [G₁, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remE, List.mem_toFinset]
          exact ⟨hab.1, hab.2.2⟩
        have hG₁_adj : G₁.Adj v₀ w := by
          have hadj_w : G.Adj v₀ w := hce_edges_G _ (by rw [hce_split]; exact List.mem_cons_self)
          simp only [G₁, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remE, List.mem_toFinset]
          exact ⟨hadj_w, he1_not_rem⟩
        have hG₀_add_G₁ : G₀.edgeSet.toFinite.toFinset.val + {s(v₀, w)} =
            G₁.edgeSet.toFinite.toFinset.val := by
          have hG₀_eq : G₀ = G.deleteEdges ((cycleEdges (v₀ :: w :: rest)).toFinset : Set (Sym2 V)) := by
            simp [G₀, hce_toFinset_eq]
          have hce_sub : (cycleEdges (v₀ :: w :: rest)).toFinset ⊆ G.edgeSet.toFinite.toFinset := by
            intro e he; exact (Set.Finite.mem_toFinset _).mpr (hce_edges_G e (List.mem_toFinset.mp he))
          have h1 : G₀.edgeSet.toFinite.toFinset.val + {s(v₀, w)} + remE.val =
              G.edgeSet.toFinite.toFinset.val := by
            have htot := deleteEdges_edgeFinset_val_add G (cycleEdges (v₀ :: w :: rest)).toFinset hce_sub
            rw [← hG₀_eq] at htot
            rw [list_toFinset_val_of_nodup hce_nodup_orient, hce_split] at htot
            rw [list_toFinset_val_of_nodup hrem_pe_nd]
            have hcons : ((s(v₀, w) :: pathEdges (w :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) =
                {s(v₀, w)} + ((pathEdges (w :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) := by
              rw [Multiset.singleton_add]; rfl
            rw [hcons, ← add_assoc] at htot
            exact htot
          have h2 := deleteEdges_edgeFinset_val_add G remE hremE_sub
          exact add_right_cancel (h1.trans h2.symm)
        obtain ⟨P₁, hD₁, _, hend₁⟩ :=
          single_edge_ext hD₀ hG₀_le_G₁ hG₁_adj hG₀_add_G₁ (hP2 := hP2) hchain hnd_chain hv0_not_stop
        have hrem_nd : rem.Nodup := by
          rcases List.nodup_cons.mp hnd_orient with ⟨hv0_not', hw_nd⟩
          rcases List.nodup_cons.mp hw_nd with ⟨_, hrest_nd⟩
          rw [List.nodup_append]
          refine ⟨hrest_nd, List.nodup_singleton v₀, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]
          intro hab; subst hab
          exact hv0_not' (List.mem_cons_of_mem w ha)
        have hw_not_rem : w ∉ rem := by
          rcases List.nodup_cons.mp hnd_orient with ⟨hv0_not', hw_nd⟩
          rcases List.nodup_cons.mp hw_nd with ⟨hw_not_rest, _⟩
          simp only [rem, List.mem_append, List.mem_singleton, not_or]
          exact ⟨hw_not_rest, fun h => hv0_not' (h ▸ List.mem_cons_self)⟩
        have hG₁_edges_eq : G₁.edgeSet.toFinite.toFinset.val +
            ((pathEdges (w :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) =
            G.edgeSet.toFinite.toFinset.val := by
          rw [← list_toFinset_val_of_nodup hrem_pe_nd]
          exact deleteEdges_edgeFinset_val_add G remE hremE_sub
        exact absorb_chain_tail heven0 v₀ rem w G₁ P₁ hrem_ne
          (List.getLast_append_singleton rest) hw_not_rem hrem_nd hG₁_le_G
          (fun e he => ⟨hce_edges_G e (by rw [hce_split]; exact List.mem_cons_of_mem _ he),
            by simp [G₁, SimpleGraph.edgeSet_deleteEdges, remE, he]⟩)
          hG₁_edges_eq hD₁
          (fun x => by rw [hend₁ x, hend₀ x])

/-- All-Odd Theorem: every finite simple graph with no positive even-degree vertices
decomposes into `|oddVerts G| / 2` edge-disjoint simple paths (and no cycles). -/
private lemma all_odd_theorem [Fintype V] (G : SimpleGraph V) (heven0 : posEvenVerts G = ∅) :
    ∃ P : List (List V), IsDecomp G P [] ∧
      ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  suffices h : ∀ m : ℕ, ∀ (G : SimpleGraph V),
      G.edgeSet.toFinite.toFinset.card = m → posEvenVerts G = ∅ →
      ∃ P : List (List V), IsDecomp G P [] ∧
        ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 by
    exact h G.edgeSet.toFinite.toFinset.card G rfl heven0
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm heven0
    by_cases hacyc : IsAcyclicG G
    · exact forest_decomp G hacyc heven0
    · obtain ⟨c, hc⟩ := extract_lcycle_of_not_acyclic hacyc
      let E : Finset (Sym2 V) := (cycleEdges c).toFinset
      have hce_nd : (cycleEdges c).Nodup := cycleEdges_nodup_of_nodup hc.1 hc.2.1
      have hE_sub : E ⊆ G.edgeSet.toFinite.toFinset := fun e he =>
        (Set.Finite.mem_toFinset _).mpr (hc.2.2 e (List.mem_toFinset.mp he))
      let G₀ : SimpleGraph V := G.deleteEdges (E : Set (Sym2 V))
      have hE_pos : 0 < E.card := by
        rw [List.toFinset_card_of_nodup hce_nd]
        cases c with
        | nil => exact absurd hc.1 (by simp)
        | cons a t =>
          cases t with
          | nil => exact absurd hc.1 (by simp)
          | cons b r => simp [cycleEdges, pathEdges]
      have hcard_lt : G₀.edgeSet.toFinite.toFinset.card < m := by
        have := deleteEdges_card_add G E hE_sub; omega
      have hdeg₀ : ∀ x : V, deg G₀ x + incCount (cycleEdges c) x = deg G x := fun x => by
        rw [← incCount_eq_card_filter_toFinset (cycleEdges c) hce_nd x]
        exact deleteEdges_deg_add G E hE_sub x
      have heven₀ : posEvenVerts G₀ = ∅ := by
        ext x
        simp only [posEvenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hpos heven
        have hinc_even := even_incCount_cycleEdges hc.1 hc.2.1 x
        have hdx := hdeg₀ x
        have hG_even : Even (deg G x) := by rw [← hdx]; exact heven.add hinc_even
        have hG_pos : 0 < deg G x := by omega
        have hmem : x ∈ posEvenVerts G := by simp [posEvenVerts, hG_pos, hG_even]
        rw [heven0] at hmem
        exact Finset.notMem_empty x hmem
      have hodd_iff : ∀ x : V, Odd (deg G₀ x) ↔ Odd (deg G x) := by
        intro x
        have hdx := hdeg₀ x
        rcases even_incCount_cycleEdges hc.1 hc.2.1 x with ⟨k, hk⟩
        constructor <;> rintro ⟨m', hm'⟩
        · exact ⟨m' + k, by omega⟩
        · exact ⟨m' - k, by omega⟩
      obtain ⟨P₀, hD₀, hend₀⟩ := ih G₀.edgeSet.toFinite.toFinset.card hcard_lt G₀ rfl heven₀
      exact absorb_cycle_all_odd heven0 hc hD₀ (fun x => by simp only [hend₀ x, hodd_iff x])

end AllOddTheorem

/- Section 6: Main Lovasz (1968) Theorem and OMA.solution Bridge -/
section MainLovaszTheorem

open scoped Classical

variable {V : Type}

/-- Strong form of Lovasz's 1968 Theorem: every finite simple graph `G` decomposes into
paths `P` and cycles `C` with `2 * (P.length + C.length) ≤ |activeVerts G|`. -/
lemma lovasz_strong [Fintype V] (G : SimpleGraph V) :
    ∃ P C : List (List V), IsDecomp G P C ∧
      2 * (P.length + C.length) ≤ (activeVerts G).card := by
  let M : ℕ := Fintype.card (Sym2 V) + 1
  let measure : SimpleGraph V → ℕ := fun H =>
    (posEvenVerts H).card * M + H.edgeSet.toFinite.toFinset.card
  suffices h : ∀ k : ℕ, ∀ (G : SimpleGraph V), measure G = k →
      ∃ P C : List (List V), IsDecomp G P C ∧
        2 * (P.length + C.length) ≤ (activeVerts G).card by
    exact h (measure G) G rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G hk
    by_cases heven0 : posEvenVerts G = ∅
    · obtain ⟨P, hD, hend⟩ := all_odd_theorem G heven0
      refine ⟨P, [], hD, ?_⟩
      have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hD.1 p hp).1
      have hsum := sum_endCount_eq_twice_length P hP2
      have hcard_odd : ∑ x : V, endCount P x = (oddVerts G).card := by
        calc
          ∑ x : V, endCount P x = ∑ x : V, if Odd (deg G x) then 1 else 0 :=
            Finset.sum_congr rfl (fun x _ => hend x)
          _ = (oddVerts G).card := by rw [oddVerts, Finset.card_filter]
      have hact := activeVerts_card_eq G
      simp only [heven0, Finset.card_empty, add_zero] at hact
      simp only [List.length_nil, add_zero]
      omega
    · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr heven0
      have hw₀_pos : 0 < deg G w₀ := (Finset.mem_filter.mp hw₀).2.1
      obtain ⟨v, hv_adj⟩ := (deg_pos_iff_exists_adj G w₀).mp hw₀_pos
      have hv_adj_w0 : G.Adj v w₀ := hv_adj.symm
      let S : Finset V := Finset.univ.filter (fun w => G.Adj v w ∧ w ∈ posEvenVerts G)
      have hw₀_S : w₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hv_adj_w0, hw₀⟩
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨w₀, hw₀_S⟩
      have hS_sub_even : S ⊆ posEvenVerts G := fun w hw => (Finset.mem_filter.mp hw).2.2
      have hS_adj : ∀ w ∈ S, G.Adj v w := fun w hw => (Finset.mem_filter.mp hw).2.1
      let E : Finset (Sym2 V) := S.image (fun w => s(v, w))
      have hE_card : E.card = S.card :=
        Finset.card_image_of_injective S (sym2_mk_left_injective v)
      have hE_sub : E ⊆ G.edgeSet.toFinite.toFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
        exact (Set.Finite.mem_toFinset _).mpr (hS_adj w hw)
      let G' : SimpleGraph V := G.deleteEdges (E : Set (Sym2 V))
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hS_not_adj : ∀ w ∈ S, ¬ G'.Adj v w := fun w hw => by
        simp only [G', SimpleGraph.deleteEdges_adj, Finset.mem_coe, E, not_and, not_not]
        intro _; exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
      have hdeg_S : ∀ w ∈ S, deg G' w + 1 = deg G w := by
        intro w hw
        have hfilt : E.filter (fun e => w ∈ e) = {s(v, w)} := by
          ext e
          simp only [E, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hwu⟩
            rw [Sym2.mem_iff] at hwu
            rcases hwu with rfl | rfl
            · exact absurd rfl (hS_adj w hw).ne
            · rfl
          · rintro rfl
            exact ⟨⟨w, hw, rfl⟩, Sym2.mem_mk_right v w⟩
        have h := deleteEdges_deg_add G E hE_sub w
        rw [hfilt, Finset.card_singleton] at h
        exact h
      have hdeg_other : ∀ x : V, x ≠ v → x ∉ S → deg G' x = deg G x := by
        intro x hxv hxS
        have hfilt : E.filter (fun e => x ∈ e) = ∅ := by
          ext e
          simp only [E, Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false,
            not_and]
          rintro ⟨u, hu, rfl⟩ hxu
          rw [Sym2.mem_iff] at hxu
          rcases hxu with rfl | rfl
          · exact hxv rfl
          · exact hxS hu
        have h := deleteEdges_deg_add G E hE_sub x
        rw [hfilt, Finset.card_empty, add_zero] at h
        exact h
      have hG'_even_sub : posEvenVerts G' ⊆ insert v (posEvenVerts G \ S) := by
        intro x hx
        by_cases hxv : x = v
        · rw [hxv]; exact Finset.mem_insert_self v _
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_sdiff]
          by_cases hxS : x ∈ S
          · exfalso
            have hx_even_G : Even (deg G x) := (Finset.mem_filter.mp (hS_sub_even hxS)).2.2
            have hx_even_G' : Even (deg G' x) := (Finset.mem_filter.mp hx).2.2
            have hdx := hdeg_S x hxS
            rcases hx_even_G with ⟨a, ha⟩
            rcases hx_even_G' with ⟨b, hb⟩
            omega
          · have hdx := hdeg_other x hxv hxS
            have hx' := (Finset.mem_filter.mp hx).2
            rw [hdx] at hx'
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx'⟩, hxS⟩
      have heven_le : (posEvenVerts G').card ≤ (posEvenVerts G).card := by
        have h1 : (posEvenVerts G').card ≤ (insert v (posEvenVerts G \ S)).card :=
          Finset.card_le_card hG'_even_sub
        have h2 : (insert v (posEvenVerts G \ S)).card ≤ (posEvenVerts G \ S).card + 1 :=
          Finset.card_insert_le _ _
        have h3 : (posEvenVerts G \ S).card + S.card = (posEvenVerts G).card :=
          Finset.card_sdiff_add_card_eq_card hS_sub_even
        omega
      have hedges_lt : G'.edgeSet.toFinite.toFinset.card < G.edgeSet.toFinite.toFinset.card := by
        have h := deleteEdges_card_add G E hE_sub
        omega
      have hedges_le_M : G'.edgeSet.toFinite.toFinset.card < M := by
        have : G'.edgeSet.toFinite.toFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
        omega
      have hmeas_lt : measure G' < k := by
        rw [← hk]
        dsimp only [measure]
        rcases Nat.lt_or_eq_of_le heven_le with hlt | heq
        · have hmul : (posEvenVerts G').card * M + M ≤ (posEvenVerts G).card * M := by
            have : ((posEvenVerts G').card + 1) * M ≤ (posEvenVerts G).card * M :=
              Nat.mul_le_mul_right M hlt
            linarith
          omega
        · rw [heq]; omega
      obtain ⟨P', C', hD', hbound'⟩ := ih (measure G') hmeas_lt G' rfl
      have hend_adj : ∀ x : V, G.Adj v x → 1 ≤ endCount P' x := by
        intro x hx
        apply endCount_pos_of_odd_deg hD'
        by_cases hxS : x ∈ S
        · have hx_pos : 0 < deg G x := (Finset.mem_filter.mp (hS_sub_even hxS)).2.1
          have hx_even : Even (deg G x) := (Finset.mem_filter.mp (hS_sub_even hxS)).2.2
          have hdx := hdeg_S x hxS
          rcases hx_even with ⟨a, ha⟩
          exact ⟨a - 1, by omega⟩
        · have hxv : x ≠ v := hx.ne.symm
          rw [hdeg_other x hxv hxS]
          have hpos : 0 < deg G x := (deg_pos_iff_exists_adj G x).mpr ⟨v, hx.symm⟩
          rcases Nat.even_or_odd (deg G x) with he | ho
          · exfalso
            exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx,
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos, he⟩⟩)
          · exact ho
      obtain ⟨P, C, hD, hlen⟩ := star_fan_absorb hD' hle hS_adj hS_not_adj
        (deleteEdges_edgeFinset_val_add G E hE_sub) hend_adj
      have hact_le : (activeVerts G').card ≤ (activeVerts G).card :=
        Finset.card_le_card (activeVerts_mono hle)
      refine ⟨P, C, hD, by omega⟩

end MainLovaszTheorem

end GallaiLovaszR2H2R1H1



namespace GallaiR3H1R1H1

open GallaiLovaszR2H2R1H1
open scoped Sym2 Classical

variable {V : Type}

/-! ### Section 1: Basic pathEdges / cycleEdges toolkit -/

lemma pathEdges_append_ne_nil (p q : List V) (hp : p ≠ []) (hq : q ≠ []) :
    pathEdges (p ++ q) = pathEdges p ++ [s(p.getLast hp, q.head hq)] ++ pathEdges q := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a t ih =>
    cases t with
    | nil =>
      cases q with
      | nil => exact absurd rfl hq
      | cons b r =>
        simp [pathEdges]
    | cons b r =>
      have hne : b :: r ≠ [] := List.cons_ne_nil _ _
      change s(a, b) :: pathEdges ((b :: r) ++ q) =
        s(a, b) :: pathEdges (b :: r) ++ [s((a :: b :: r).getLast hp, q.head hq)] ++ pathEdges q
      rw [ih hne]
      simp [List.getLast_cons hne]

lemma pathEdges_append_shared (p q : List V) (hp : p ≠ []) (hq : q ≠ [])
    (h : p.getLast hp = q.head hq) :
    pathEdges (p ++ q.tail) = pathEdges p ++ pathEdges q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons b r =>
    simp only [List.head_cons] at h
    cases r with
    | nil => simp [pathEdges]
    | cons c t =>
      simp only [List.tail_cons]
      rw [pathEdges_append_ne_nil p (c :: t) hp (List.cons_ne_nil _ _)]
      simp only [List.head_cons, h, pathEdges, List.append_assoc, List.cons_append, List.nil_append]

lemma pathEdges_cons_ne_nil (a : V) (p : List V) (hp : p ≠ []) :
    pathEdges (a :: p) = s(a, p.head hp) :: pathEdges p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons b t => rfl

lemma pathEdges_reverse_perm (p : List V) :
    (pathEdges p.reverse).Perm (pathEdges p) := by
  rw [pathEdges_reverse]
  exact List.reverse_perm _

lemma cycleEdges_cons_cons (a b : V) (t : List V) :
    cycleEdges (a :: b :: t) =
      pathEdges (a :: b :: t) ++ [s((a :: b :: t).getLast (by simp), a)] := rfl

lemma cycleEdges_rotate_one_perm (c : List V) (hc : 3 ≤ c.length) :
    (cycleEdges (c.rotate 1)).Perm (cycleEdges c) := by
  rcases c with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hc
  · simp at hc
  · cases t with
    | nil => simp at hc
    | cons d r =>
      have hne : b :: d :: r ≠ [] := List.cons_ne_nil _ _
      have hrot : (a :: b :: d :: r).rotate 1 = (b :: d :: r) ++ [a] := by
        simp [List.rotate_cons_succ, List.rotate_zero]
      rw [hrot]
      have hce1 : cycleEdges ((b :: d :: r) ++ [a]) =
          pathEdges ((b :: d :: r) ++ [a]) ++ [s(a, b)] := by
        change pathEdges (b :: (d :: r ++ [a])) ++
          [s((b :: (d :: r ++ [a])).getLast (by simp), b)] = _
        have hlast : (b :: (d :: r ++ [a])).getLast (by simp) = a := by
          simp
        rw [hlast]; rfl
      rw [hce1, pathEdges_snoc (b :: d :: r) hne a]
      rw [cycleEdges_cons_cons, pathEdges_cons_cons]
      have hlast2 : (a :: b :: d :: r).getLast (by simp) = (b :: d :: r).getLast hne :=
        List.getLast_cons hne
      rw [hlast2, Sym2.eq_swap (a := a) (b := b)]
      have hperm := List.perm_append_comm
        (l₁ := pathEdges (b :: d :: r) ++ [s((b :: d :: r).getLast hne, a)]) (l₂ := [s(b, a)])
      simpa [List.append_assoc, pathEdges_cons_cons, Sym2.eq_swap (a := a) (b := b)] using hperm

lemma cycleEdges_rotate_perm (c : List V) (hc : 3 ≤ c.length) (k : ℕ) :
    (cycleEdges (c.rotate k)).Perm (cycleEdges c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show c.rotate (k + 1) = (c.rotate k).rotate 1 by rw [List.rotate_rotate]]
    have hlen : 3 ≤ (c.rotate k).length := by simpa using hc
    exact (cycleEdges_rotate_one_perm (c.rotate k) hlen).trans ih

lemma cycleEdges_reverse_perm (c : List V) (hc : 3 ≤ c.length) :
    (cycleEdges c.reverse).Perm (cycleEdges c) := by
  rcases c with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hc
  · simp at hc
  · cases t with
    | nil => simp at hc
    | cons d r =>
      have hne : (a :: b :: d :: r).reverse ≠ [] := by simp
      have hlen_rev : 3 ≤ (a :: b :: d :: r).reverse.length := by simp
      -- getLast and head of reverse
      rcases hrev : (a :: b :: d :: r).reverse with _ | ⟨x, _ | ⟨y, s⟩⟩
      · simp [hrev] at hlen_rev
      · simp [hrev] at hlen_rev
      · rw [cycleEdges_cons_cons]
        have hhead : x = (a :: b :: d :: r).getLast (by simp) := by
          have := List.head_reverse (l := a :: b :: d :: r) (by simp)
          simpa [hrev] using this
        have hlast : (x :: y :: s).getLast (by simp) = a := by
          have := List.getLast_reverse (l := a :: b :: d :: r) (by simp)
          simpa [hrev] using this
        have hpe_rev : pathEdges (x :: y :: s) = pathEdges (a :: b :: d :: r).reverse := by
          rw [hrev]
        rw [hpe_rev, hlast, hhead, cycleEdges_cons_cons]
        have hswap : s(a, (a :: b :: d :: r).getLast (by simp)) =
            s((a :: b :: d :: r).getLast (by simp), a) := Sym2.eq_swap
        rw [hswap]
        exact (pathEdges_reverse_perm (a :: b :: d :: r)).append_right _

lemma isLCycle_rotate {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c) (k : ℕ) :
    IsLCycle G (c.rotate k) := by
  refine ⟨by simpa using hc.1, List.nodup_rotate.mpr hc.2.1, fun e he => ?_⟩
  exact hc.2.2 e ((cycleEdges_rotate_perm c hc.1 k).subset he)

lemma isLCycle_reverse {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c) :
    IsLCycle G c.reverse := by
  refine ⟨by simpa using hc.1, List.nodup_reverse.mpr hc.2.1, fun e he => ?_⟩
  exact hc.2.2 e ((cycleEdges_reverse_perm c hc.1).subset he)

lemma isLPath_reverse {G : SimpleGraph V} {p : List V} (hp : IsLPath G p) :
    IsLPath G p.reverse := by
  refine ⟨by simpa using hp.1, List.nodup_reverse.mpr hp.2.1, fun e he => ?_⟩
  exact hp.2.2 e ((pathEdges_reverse_perm p).subset he)

lemma cycle_rotate_to_head {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c) {x : V}
    (hx : x ∈ c) :
    ∃ c' : List V, IsLCycle G c' ∧ c'.Perm c ∧ (cycleEdges c').Perm (cycleEdges c) ∧
      c'.head? = some x := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  refine ⟨(l₁ ++ x :: l₂).rotate l₁.length, isLCycle_rotate hc _, List.rotate_perm _ _,
    cycleEdges_rotate_perm _ hc.1 _, ?_⟩
  have hrot : (l₁ ++ x :: l₂).rotate l₁.length = x :: l₂ ++ l₁ := by
    rw [List.rotate_eq_drop_append_take (by simp)]
    simp
  rw [hrot]; rfl

lemma mem_pathEdges_endpoints_adj {p : List V} (hp : p.Nodup) {u v : V}
    (h : s(u, v) ∈ pathEdges p) :
    ∃ i : ℕ, ∃ hi : i + 1 < p.length, s(p[i]'(by omega), p[i + 1]'hi) = s(u, v) := by
  induction p with
  | nil => simp [pathEdges] at h
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges] at h
    | cons b r =>
      simp only [pathEdges_cons_cons, List.mem_cons] at h
      rcases h with h1 | hrest
      · exact ⟨0, by simp, h1.symm⟩
      · obtain ⟨i, hi, heq⟩ := ih (List.nodup_cons.mp hp).2 hrest
        exact ⟨i + 1, by simp at hi ⊢; omega, heq⟩

lemma mem_pathEdges_head_iff {a : V} {t : List V} (hnodup : (a :: t).Nodup) {v : V} :
    s(a, v) ∈ pathEdges (a :: t) ↔ ∃ b r, t = b :: r ∧ v = b := by
  constructor
  · intro h
    cases t with
    | nil => simp [pathEdges] at h
    | cons b r =>
      simp only [pathEdges_cons_cons, List.mem_cons] at h
      rcases h with h1 | h2
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, hvb⟩ | ⟨hab, _⟩
        · exact ⟨b, r, rfl, hvb⟩
        · exfalso
          exact (List.nodup_cons.mp hnodup).1 (hab ▸ List.mem_cons_self)
      · exfalso
        have ha_not : a ∉ b :: r := (List.nodup_cons.mp hnodup).1
        obtain ⟨i, hi, heq⟩ := mem_pathEdges_endpoints_adj (List.nodup_cons.mp hnodup).2 h2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha_not (h1 ▸ List.getElem_mem _)
        · exact ha_not (h2 ▸ List.getElem_mem _)
  · rintro ⟨b, r, rfl, rfl⟩
    simp [pathEdges]

lemma cycle_head_nbr_iff {a b : V} {r : List V} (hnodup : (a :: b :: r).Nodup)
    (_hlen : 3 ≤ (a :: b :: r).length) {v : V} :
    s(a, v) ∈ cycleEdges (a :: b :: r) ↔ v = b ∨ v = (a :: b :: r).getLast (by simp) := by
  rw [cycleEdges_cons_cons, List.mem_append, List.mem_singleton, mem_pathEdges_head_iff hnodup]
  constructor
  · rintro (⟨b', r', hbr, rfl⟩ | hlast)
    · injection hbr with h1 _; exact Or.inl h1.symm
    · rw [Sym2.eq_iff] at hlast
      rcases hlast with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exfalso
        have ha_not : a ∉ b :: r := (List.nodup_cons.mp hnodup).1
        rw [List.getLast_cons (List.cons_ne_nil _ _)] at h1
        exact ha_not (h1 ▸ List.getLast_mem (List.cons_ne_nil _ _))
      · exact Or.inr h2
  · rintro (hvb | hvlast)
    · exact Or.inl ⟨b, r, rfl, hvb⟩
    · subst hvlast; exact Or.inr Sym2.eq_swap

lemma cycle_open_at_edge {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c) {u v : V}
    (he : s(u, v) ∈ cycleEdges c) :
    ∃ p : List V, IsLPath G p ∧ p.head? = some u ∧ p.getLast? = some v ∧ p.Perm c ∧
      ((cycleEdges c : Multiset (Sym2 V)) = (pathEdges p : Multiset (Sym2 V)) + {s(u, v)}) := by
  have hu : u ∈ c := by
    rcases c with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp [cycleEdges] at he
    · simp [cycleEdges] at he
    · rw [cycleEdges_cons_cons, List.mem_append, List.mem_singleton] at he
      rcases he with h1 | h2
      · obtain ⟨i, hi, heq⟩ := mem_pathEdges_endpoints_adj hc.2.1 h1
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact h ▸ List.getElem_mem _
      · rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact List.getLast_mem _
        · exact List.mem_cons_self
  obtain ⟨c1, hc1, hperm1, hedge1, hhead1⟩ := cycle_rotate_to_head hc hu
  rcases c1 with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at hhead1
  · exfalso; have := hc1.1; simp at this
  · simp only [List.head?_cons, Option.some.injEq] at hhead1
    subst a
    have he1 : s(u, v) ∈ cycleEdges (u :: b :: r) := hedge1.symm.subset he
    have hnbr := (cycle_head_nbr_iff hc1.2.1 hc1.1).mp he1
    rcases hnbr with hvb | hvlast
    · subst v
      let c2 := (u :: b :: r).reverse.rotate (b :: r).length
      have hc2_eq : c2 = u :: (b :: r).reverse := by
        have h1 : (u :: b :: r).reverse = (b :: r).reverse ++ [u] := List.reverse_cons
        have hlen_br : (b :: r).length = (b :: r).reverse.length := by simp
        dsimp only [c2]
        rw [h1, List.rotate_eq_drop_append_take (by simp), hlen_br,
          List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append,
          List.take_append_of_le_length (le_refl _), List.take_length]
        rfl
      have hc2_cyc : IsLCycle G c2 := isLCycle_rotate (isLCycle_reverse hc1) _
      have hc2_perm : c2.Perm c := ((List.rotate_perm _ _).trans (List.reverse_perm _)).trans hperm1
      have hc2_edge : (cycleEdges c2).Perm (cycleEdges c) :=
        ((cycleEdges_rotate_perm _ (by simpa using hc1.1) _).trans
          (cycleEdges_reverse_perm _ hc1.1)).trans hedge1
      have hlast : c2.getLast (by rw [hc2_eq]; simp) = b := by
        simp [hc2_eq]
      refine ⟨c2, ⟨by have := hc2_cyc.1; omega, hc2_cyc.2.1, fun e he =>
        hc2_cyc.2.2 e (by
          rw [hc2_eq] at he ⊢
          rcases hrrev : (b :: r).reverse with _ | ⟨x, t⟩
          · simp at hrrev
          · rw [hrrev] at he; simp [cycleEdges, he])⟩,
        by simp [hc2_eq], by rw [List.getLast?_eq_some_getLast (by rw [hc2_eq]; simp), hlast],
        hc2_perm, ?_⟩
      rw [← Multiset.coe_eq_coe.mpr hc2_edge]
      have hce2 : cycleEdges c2 = pathEdges c2 ++ [s(b, u)] := by
        rw [hc2_eq]
        rcases hrrev : (b :: r).reverse with _ | ⟨x, t⟩
        · simp at hrrev
        · rw [cycleEdges_cons_cons]
          have : (u :: x :: t).getLast (by simp) = b := by
            have := hlast; simpa [hc2_eq, hrrev] using this
          rw [this]
      rw [hce2, Sym2.eq_swap (a := b) (b := u), ← Multiset.coe_add, Multiset.coe_singleton]
    · subst v
      refine ⟨u :: b :: r, ⟨by have := hc1.1; omega, hc1.2.1, fun e he =>
        hc1.2.2 e (by simp [cycleEdges, he])⟩,
        rfl, List.getLast?_eq_some_getLast (by simp), hperm1, ?_⟩
      rw [← Multiset.coe_eq_coe.mpr hedge1, cycleEdges_cons_cons, Sym2.eq_swap,
        ← Multiset.coe_add, Multiset.coe_singleton]

lemma cycle_split_two_arcs {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c) {a b : V}
    (ha : a ∈ c) (hb : b ∈ c) (hab : a ≠ b) :
    ∃ A B : List V,
      IsLPath G A ∧ IsLPath G B ∧
      A.head? = some a ∧ A.getLast? = some b ∧
      B.head? = some b ∧ B.getLast? = some a ∧
      (∀ x, x ∈ A ∨ x ∈ B ↔ x ∈ c) ∧
      (∀ x, x ∈ A → x ∈ B → x = a ∨ x = b) ∧
      ((cycleEdges c : Multiset (Sym2 V)) =
        (pathEdges A : Multiset (Sym2 V)) + (pathEdges B : Multiset (Sym2 V))) := by
  obtain ⟨c1, hc1, hperm1, hedge1, hhead1⟩ := cycle_rotate_to_head hc ha
  rcases c1 with _ | ⟨a', t⟩
  · simp at hhead1
  · simp only [List.head?_cons, Option.some.injEq] at hhead1
    subst a'
    have hb1 : b ∈ t := by
      have : b ∈ a :: t := hperm1.symm.subset hb
      simp only [List.mem_cons] at this
      exact this.resolve_left hab.symm
    obtain ⟨r1, r2, rfl⟩ := List.append_of_mem hb1
    let A : List V := (a :: r1) ++ [b]
    let B : List V := (b :: r2) ++ [a]
    have hnod : (a :: (r1 ++ b :: r2)).Nodup := hc1.2.1
    have hnod_A : A.Nodup := by
      have h1 : (a :: r1 ++ [b]).Nodup := by
        have hsub : (a :: r1 ++ [b]).Sublist (a :: r1 ++ b :: r2) := by
          simp only [List.cons_append]
          exact List.Sublist.cons_cons a (List.Sublist.append (List.Sublist.refl r1)
            (List.Sublist.cons_cons b (List.nil_sublist r2)))
        exact hnod.sublist hsub
      simpa [A] using h1
    have hnod_B : B.Nodup := by
      have h1 : (a :: b :: r2).Nodup :=
        hnod.sublist (List.Sublist.cons_cons a (List.sublist_append_right r1 (b :: r2)))
      have hrot : B = (a :: b :: r2).rotate 1 := by
        simp [B, List.rotate_cons_succ, List.rotate_zero]
      rw [hrot]; exact List.nodup_rotate.mpr h1
    have hce_eq : cycleEdges (a :: (r1 ++ b :: r2)) = pathEdges A ++ pathEdges B := by
      have hne_c : a :: (r1 ++ b :: r2) ≠ [] := List.cons_ne_nil _ _
      have hlen_c : 2 ≤ (a :: (r1 ++ b :: r2)).length := by have := hc1.1; omega
      have hce : cycleEdges (a :: (r1 ++ b :: r2)) =
          pathEdges (a :: (r1 ++ b :: r2)) ++ [s((b :: r2).getLast (by simp), a)] := by
        rcases h : r1 ++ b :: r2 with _ | ⟨y, ys⟩
        · simp [h] at hlen_c
        · rw [cycleEdges_cons_cons]
          have hlast : (a :: y :: ys).getLast (by simp) = (b :: r2).getLast (by simp) := by
            have h1 : (a :: y :: ys) = (a :: r1) ++ (b :: r2) := by
              change a :: (y :: ys) = a :: (r1 ++ b :: r2); rw [h]
            calc (a :: y :: ys).getLast (by simp)
                = ((a :: r1) ++ (b :: r2)).getLast (by simp) := by congr 1
              _ = (b :: r2).getLast (by simp) := List.getLast_append_of_ne_nil _ (by simp)
          rw [hlast]
      rw [hce]
      have hsplit : a :: (r1 ++ b :: r2) = (a :: r1) ++ (b :: r2) := rfl
      rw [hsplit, pathEdges_append_ne_nil (a :: r1) (b :: r2) (by simp) (by simp)]
      simp only [List.head_cons, List.append_assoc]
      have hA : pathEdges A = pathEdges (a :: r1) ++ [s((a :: r1).getLast (by simp), b)] :=
        pathEdges_snoc (a :: r1) (by simp) b
      have hB : pathEdges B = pathEdges (b :: r2) ++ [s((b :: r2).getLast (by simp), a)] :=
        pathEdges_snoc (b :: r2) (by simp) a
      rw [hA, hB, List.append_assoc]
    refine ⟨A, B, ?_, ?_, by simp [A],
      by rw [List.getLast?_eq_some_getLast (by simp [A])]; simp [A],
      by simp [B],
      by rw [List.getLast?_eq_some_getLast (by simp [B])]; simp [B], ?_, ?_, ?_⟩
    · refine ⟨by simp [A], hnod_A, fun e he => hc1.2.2 e (by rw [hce_eq]; exact List.mem_append_left _ he)⟩
    · refine ⟨by simp [B], hnod_B, fun e he => hc1.2.2 e (by rw [hce_eq]; exact List.mem_append_right _ he)⟩
    · intro x
      rw [← hperm1.mem_iff]
      simp [A, B]; tauto
    · intro x hxA hxB
      simp only [A, B, List.mem_append, List.mem_cons] at hxA hxB
      by_cases hxa : x = a
      · exact Or.inl hxa
      by_cases hxb : x = b
      · exact Or.inr hxb
      exfalso
      have hxr1 : x ∈ r1 := by tauto
      have hxr2 : x ∈ r2 := by tauto
      have hnod_t : (r1 ++ b :: r2).Nodup := (List.nodup_cons.mp hnod).2
      exact (List.nodup_append.mp hnod_t).2.2 x hxr1 x (List.mem_cons_of_mem b hxr2) rfl
    · rw [← Multiset.coe_eq_coe.mpr hedge1, hce_eq, ← Multiset.coe_add]

lemma path_split_at {G : SimpleGraph V} {p : List V} (hp : IsLPath G p) {x : V}
    (hx : x ∈ p) (hx_head : p.head? ≠ some x) (hx_last : p.getLast? ≠ some x) :
    ∃ p1 p2 : List V,
      IsLPath G p1 ∧ IsLPath G p2 ∧
      p1.head? = p.head? ∧ p1.getLast? = some x ∧
      p2.head? = some x ∧ p2.getLast? = p.getLast? ∧
      (∀ z, z ∈ p1 ∨ z ∈ p2 ↔ z ∈ p) ∧
      (∀ z, z ∈ p1 → z ∈ p2 → z = x) ∧
      ((pathEdges p : Multiset (Sym2 V)) =
        (pathEdges p1 : Multiset (Sym2 V)) + (pathEdges p2 : Multiset (Sym2 V))) := by
  obtain ⟨r1, r2, rfl⟩ := List.append_of_mem hx
  have hr1 : r1 ≠ [] := by
    intro h; subst h; simp at hx_head
  have hr2 : r2 ≠ [] := by
    intro h; subst h; simp at hx_last
  let p1 := r1 ++ [x]
  let p2 := x :: r2
  have hpe : pathEdges (r1 ++ x :: r2) = pathEdges p1 ++ pathEdges p2 :=
    pathEdges_append_cons r1 x r2
  have hnod1 : p1.Nodup := hp.2.1.sublist (List.Sublist.append (List.Sublist.refl r1)
    (List.Sublist.cons_cons x (List.nil_sublist r2)))
  have hnod2 : p2.Nodup := hp.2.1.sublist (List.sublist_append_right r1 (x :: r2))
  refine ⟨p1, p2, ?_, ?_, ?_, by simp [p1], rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨by cases r1 with | nil => exact absurd rfl hr1 | cons _ _ => simp [p1],
      hnod1, fun e he => hp.2.2 e (by rw [hpe]; exact List.mem_append_left _ he)⟩
  · refine ⟨by cases r2 with | nil => exact absurd rfl hr2 | cons _ _ => simp [p2],
      hnod2, fun e he => hp.2.2 e (by rw [hpe]; exact List.mem_append_right _ he)⟩
  · cases r1 with
    | nil => exact absurd rfl hr1
    | cons a t => simp [p1]
  · simp [p2, List.getLast?_append_of_ne_nil r1 (List.cons_ne_nil x r2)]
  · intro z; simp [p1, p2]; tauto
  · intro z hz1 hz2
    simp only [p1, p2, List.mem_append, List.mem_singleton, List.mem_cons] at hz1 hz2
    by_cases hzx : z = x
    · exact hzx
    exfalso
    have hzr1 : z ∈ r1 := by tauto
    have hzr2 : z ∈ r2 := by tauto
    exact (List.nodup_append.mp hp.2.1).2.2 z hzr1 z (List.mem_cons_of_mem x hzr2) rfl
  · rw [hpe, ← Multiset.coe_add]

/-! ### Section 2: Cycle neighbors and Bridges -/

noncomputable def cycNbrs [Fintype V] (c : List V) (u : V) : Finset V :=
  Finset.univ.filter (fun w => s(u, w) ∈ cycleEdges c)

lemma mem_cycNbrs [Fintype V] {c : List V} {u w : V} :
    w ∈ cycNbrs c u ↔ s(u, w) ∈ cycleEdges c := by
  simp [cycNbrs]

lemma cycNbrs_card_eq_two [Fintype V] {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c)
    {u : V} (hu : u ∈ c) : (cycNbrs c u).card = 2 := by
  obtain ⟨c1, hc1, _, hedge1, hhead1⟩ := cycle_rotate_to_head hc hu
  rcases c1 with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at hhead1
  · exfalso; have := hc1.1; simp at this
  · simp only [List.head?_cons, Option.some.injEq] at hhead1
    subst a
    have hne_b : b ≠ (u :: b :: r).getLast (by simp) := by
      cases r with
      | nil => exfalso; have := hc1.1; simp at this
      | cons d s =>
        rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)]
        intro h
        have hnod_br : (b :: d :: s).Nodup := (List.nodup_cons.mp hc1.2.1).2
        exact (List.nodup_cons.mp hnod_br).1 (h ▸ List.getLast_mem (List.cons_ne_nil _ _))
    have hset : cycNbrs c u = {b, (u :: b :: r).getLast (by simp)} := by
      ext w
      simp only [mem_cycNbrs, Finset.mem_insert, Finset.mem_singleton]
      rw [← hedge1.mem_iff]
      exact cycle_head_nbr_iff hc1.2.1 hc1.1
    rw [hset, Finset.card_pair hne_b]

lemma cycNbrs_subset_toFinset [Fintype V] {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c)
    {u : V} : cycNbrs c u ⊆ c.toFinset := by
  intro w hw
  rw [mem_cycNbrs] at hw
  rw [List.mem_toFinset]
  rcases c with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp [cycleEdges] at hw
  · simp [cycleEdges] at hw
  · rw [cycleEdges_cons_cons, List.mem_append, List.mem_singleton] at hw
    rcases hw with h1 | h2
    · obtain ⟨i, hi, heq⟩ := mem_pathEdges_endpoints_adj hc.2.1 h1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h ▸ List.getElem_mem _
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact List.mem_cons_self
      · exact List.getLast_mem _

lemma not_mem_cycNbrs_self [Fintype V] {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c)
    (u : V) : u ∉ cycNbrs c u := by
  intro h
  rw [mem_cycNbrs] at h
  exact G.not_isDiag_of_mem_edgeSet (hc.2.2 _ h) (Sym2.mk_isDiag_iff.mpr rfl)

lemma cycNbrs_symm [Fintype V] {c : List V} {u w : V} :
    w ∈ cycNbrs c u ↔ u ∈ cycNbrs c w := by
  simp [mem_cycNbrs, Sym2.eq_swap]

lemma isDecomp_to_hasPathDecomposition [Fintype V] (G : SimpleGraph V) (P : List (List V))
    (hD : IsDecomp G P []) :
    OMA.S_opg_decomposing_a_connected_graph_into_paths.HasPathDecomposition G P.length := by
  let f : Fin P.length → Σ u v : V, G.Walk u v := fun i =>
    let s := lpathToSigma G (P[i.val]'i.isLt) (hD.1 _ (List.getElem_mem i.isLt))
    ⟨s.1, s.2.1, s.2.2.val⟩
  refine ⟨f, fun i => (lpathToSigma G (P[i.val]'i.isLt) (hD.1 _ (List.getElem_mem i.isLt))).2.2.property, ?_⟩
  have hflat : ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
      G.edgeSet.toFinite.toFinset.val := by
    have := hD.2.2
    simpa [decompEdgeList] using this
  have hnod : (P.flatMap pathEdges).Nodup := by
    rw [← Multiset.coe_nodup, hflat]
    exact G.edgeSet.toFinite.toFinset.nodup
  have hf_edges : ∀ i : Fin P.length, (f i).2.2.edges = pathEdges (P[i.val]'i.isLt) := fun i =>
    lpathToSigma_edges G (P[i.val]'i.isLt) (hD.1 _ (List.getElem_mem i.isLt))
  intro e he
  have he_mem : e ∈ P.flatMap pathEdges := by
    have : e ∈ ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) := by
      rw [hflat]; exact (Set.Finite.mem_toFinset _).mpr he
    simpa using this
  rw [List.mem_flatMap] at he_mem
  obtain ⟨p, hpP, hep⟩ := he_mem
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpP
  refine ⟨⟨idx, hidx⟩, ?_, fun j hj => ?_⟩
  · change e ∈ (f ⟨idx, hidx⟩).2.2.edges
    rw [hf_edges]; exact hep
  change e ∈ (f j).2.2.edges at hj
  rw [hf_edges] at hj
  by_contra hne
  have hne_val : j.val ≠ idx := fun h => hne (Fin.ext h)
  -- Count occurrences of e in P.flatMap pathEdges >= 2, contradicting hnod
  have hcnt_le : (P.flatMap pathEdges).count e ≤ 1 := List.nodup_iff_count_le_one.mp hnod e
  have hsum : (P.flatMap pathEdges).count e =
      ∑ k : Fin P.length, (pathEdges (P[k.val]'k.isLt)).count e := by
    clear * -
    induction P with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, List.count_append, ih]
      symm
      exact Fin.sum_univ_succ (fun k : Fin (t.length + 1) =>
        (pathEdges ((a :: t)[k.val]'k.isLt)).count e)
  have hc1 : 1 ≤ (pathEdges (P[j.val]'j.isLt)).count e := List.count_pos_iff.mpr hj
  have hc2 : 1 ≤ (pathEdges (P[idx]'hidx)).count e := List.count_pos_iff.mpr hep
  have hge2 : 2 ≤ ∑ k : Fin P.length, (pathEdges (P[k.val]'k.isLt)).count e := by
    have hsub : ({j, ⟨idx, hidx⟩} : Finset (Fin P.length)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin P.length => (pathEdges (P[k.val]'k.isLt)).count e) hsub
    have hne' : j ≠ ⟨idx, hidx⟩ := fun h => hne_val (congrArg Fin.val h)
    rw [Finset.sum_pair hne'] at hle
    dsimp only at hle
    omega
  omega

lemma walk_pathEdges_support {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    pathEdges w.support = w.edges := by
  induction w with
  | nil => rfl
  | @cons a b c hab p ih =>
    have hne : p.support ≠ [] := SimpleGraph.Walk.support_ne_nil p
    change pathEdges (a :: p.support) = s(a, b) :: p.edges
    rw [pathEdges_cons_ne_nil a p.support hne, SimpleGraph.Walk.head_support, ih]

lemma hajos_to_cycleDecomp [Fintype V] (G : SimpleGraph V) (D : Finset (Finset (Sym2 V)))
    (hD : HajosJ.IsDecomp D G.edgeFinset) :
    ∃ C : List (List V), C.length = D.card ∧ IsDecomp G [] C := by
  have hex : ∀ S ∈ D, ∃ c : List V, IsLCycle G c ∧
      ((cycleEdges c : List (Sym2 V)) : Multiset (Sym2 V)) = S.val := by
    intro S hS
    obtain ⟨v, w, hw, hwe⟩ := hD.1 S hS
    have hlen3 : 3 ≤ w.length := hw.three_le_length
    have hsupp_len : w.support.length = w.length + 1 := w.length_support
    let c : List V := w.support.dropLast
    have hc_len : 3 ≤ c.length := by
      simp only [c, List.length_dropLast, hsupp_len]; omega
    have hsupp_eq : w.support = c ++ [v] := by
      have hne : w.support ≠ [] := w.support_ne_nil
      have hlast : w.support.getLast hne = v := w.getLast_support
      conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
    have hc_perm : c.Perm w.support.tail := by
      have h1 : w.support = v :: w.support.tail := by
        have hne : w.support ≠ [] := w.support_ne_nil
        conv_lhs => rw [← List.cons_head_tail hne, w.head_support]
      have h2 : (v :: w.support.tail).Perm (c ++ [v]) := by rw [← h1, hsupp_eq]
      have h3 : (c ++ [v]).Perm (v :: c) := List.perm_append_singleton v c
      exact ((h2.trans h3).symm.cons_inv)
    have hc_nodup : c.Nodup := hc_perm.nodup_iff.mpr hw.support_nodup
    have hc_edges : cycleEdges c = w.edges := by
      have hne_c : c ≠ [] := by intro h; rw [h] at hc_len; simp at hc_len
      have hc_head : c.head hne_c = v := by
        have h1 : (c ++ [v]).head (by simp) = v := by
          have := w.head_support
          simpa [hsupp_eq] using this
        rwa [List.head_append_of_ne_nil hne_c] at h1
      have hce : cycleEdges c = pathEdges c ++ [s(c.getLast hne_c, v)] := by
        have haux : ∀ (l : List V) (hl : 3 ≤ l.length) (hne : l ≠ []),
            l.head hne = v → cycleEdges l = pathEdges l ++ [s(l.getLast hne, v)] := by
          intro l hl hne hh
          rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
          · simp at hl
          · simp at hl
          · rw [cycleEdges_cons_cons]
            simp only [List.head_cons] at hh
            subst a
            rfl
        exact haux c hc_len hne_c hc_head
      rw [hce, ← pathEdges_snoc c hne_c v, ← hsupp_eq, walk_pathEdges_support]
    have hval : ((cycleEdges c : List (Sym2 V)) : Multiset (Sym2 V)) = S.val := by
      rw [hc_edges, ← hwe]
      change ((w.edges : Multiset (Sym2 V))) = (w.edges.dedup : Multiset (Sym2 V))
      rw [List.dedup_eq_self.mpr hw.edges_nodup]
    refine ⟨c, ⟨hc_len, hc_nodup, fun e he => ?_⟩, hval⟩
    have heS : e ∈ S := by
      have : e ∈ S.val := by rw [← hval]; exact Multiset.mem_coe.mpr he
      exact this
    exact (SimpleGraph.mem_edgeFinset).mp (HajosJ.decomp_subset hD hS heS)
  let C : List (List V) := D.toList.attach.map (fun ⟨S, hS⟩ =>
    Classical.choose (hex S (Finset.mem_toList.mp hS)))
  refine ⟨C, by simp [C], fun p hp => by simp at hp, ?_, ?_⟩
  · intro c hc
    simp only [C, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
    obtain ⟨S, hS, rfl⟩ := hc
    exact (Classical.choose_spec (hex S (Finset.mem_toList.mp hS))).1
  · unfold decompEdgeList
    simp only [List.flatMap_nil, List.nil_append]
    have hC_ms : ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (D.toList.map (fun S => S.val)).sum := by
      have h1 : ∀ (L : List (Finset (Sym2 V))) (hL : ∀ S ∈ L, S ∈ D),
          (((L.attach.map (fun ⟨S, hS⟩ => Classical.choose (hex S (hL S hS)))).flatMap cycleEdges :
            List (Sym2 V)) : Multiset (Sym2 V)) = (L.map (fun S => S.val)).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons S L ih =>
          intro hL
          simp only [List.attach_cons, List.map_cons, List.flatMap_cons, ← Multiset.coe_add,
            List.sum_cons]
          have hhead := (Classical.choose_spec (hex S (hL S List.mem_cons_self))).2
          rw [hhead]
          congr 1
          have htail : (List.map (fun x : {x // x ∈ S :: L} => Classical.choose (hex x.1 (hL x.1 x.2)))
              (List.map (fun x : {x // x ∈ L} => ⟨x.1, List.mem_cons_of_mem S x.2⟩) L.attach)) =
              L.attach.map (fun x : {x // x ∈ L} =>
                Classical.choose (hex x.1 (hL x.1 (List.mem_cons_of_mem S x.2)))) := by
            rw [List.map_map]; rfl
          rw [htail]
          exact ih (fun T hT => hL T (List.mem_cons_of_mem S hT))
      exact h1 D.toList (fun S hS => Finset.mem_toList.mp hS)
    rw [hC_ms]
    have hsum_eq : (D.toList.map (fun S => S.val)).sum = ∑ S ∈ D, S.val := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sum, Finset.coe_toList]
    rw [hsum_eq]
    have hsup : ∑ S ∈ D, S.val = (D.biUnion id).val := by
      have haux : ∀ (F : Finset (Finset (Sym2 V))),
          (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) →
          ∑ S ∈ F, S.val = (F.biUnion id).val := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simp
        | @insert A F hAF ih =>
          intro hdisj
          rw [Finset.sum_insert hAF, ih (fun S hS T hT =>
            hdisj S (Finset.mem_insert_of_mem hS) T (Finset.mem_insert_of_mem hT)),
            Finset.biUnion_insert]
          have hdisj_AF : Disjoint A (F.biUnion id) := by
            rw [Finset.disjoint_biUnion_right]
            intro T hT
            exact hdisj A (Finset.mem_insert_self A F) T (Finset.mem_insert_of_mem hT)
              (fun h => hAF (h ▸ hT))
          exact (Finset.disjUnion_val _ _ hdisj_AF).symm.trans (by
            rw [Finset.disjUnion_eq_union]; rfl)
      exact haux D hD.2.1
    rw [hsup]
    have hbi : D.biUnion id = D.sup id := by
      ext e; simp [Finset.mem_biUnion, Finset.mem_sup]
    rw [hbi, hD.2.2]
    congr 1
    ext e
    simp

/-! ### Section 3: Cycle-to-Path Lemmas for c = 1, 2, L3, C+2e, 3 -/

lemma one_cycle_to_two_paths {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c) :
    ∃ P : List (List V), P.length = 2 ∧ (∀ p ∈ P, IsLPath G p) ∧
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges c : Multiset (Sym2 V)) := by
  rcases c with _ | ⟨a, _ | ⟨b, r⟩⟩
  · exfalso; have := hc.1; simp at this
  · exfalso; have := hc.1; simp at this
  · have hlast_ne : (a :: b :: r).getLast (by simp) ≠ a := by
      rw [List.getLast_cons (List.cons_ne_nil _ _)]
      intro h
      exact (List.nodup_cons.mp hc.2.1).1 (h ▸ List.getLast_mem (List.cons_ne_nil _ _))
    refine ⟨[a :: b :: r, [(a :: b :: r).getLast (by simp), a]], rfl, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by have := hc.1; omega, hc.2.1, fun e he => hc.2.2 e (by simp [cycleEdges, he])⟩
      · refine ⟨by simp, by simp [show (b :: r).getLast (by simp) ≠ a by
            simpa [List.getLast_cons (List.cons_ne_nil b r)] using hlast_ne], fun e he => ?_⟩
        simp only [pathEdges, List.mem_singleton] at he
        subst he
        exact hc.2.2 _ (by simp [cycleEdges])
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, cycleEdges_cons_cons,
        pathEdges]

lemma two_cycles_inter_to_three_paths {G : SimpleGraph V} {c0 c1 : List V}
    (hc0 : IsLCycle G c0) (hc1 : IsLCycle G c1)
    (hdisj : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c1)
    {x : V} (hx0 : x ∈ c0) (hx1 : x ∈ c1) :
    ∃ P : List (List V), P.length = 3 ∧ (∀ p ∈ P, IsLPath G p) ∧
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges c1 : Multiset (Sym2 V)) := by
  obtain ⟨d0, hd0, _, he0, hh0⟩ := cycle_rotate_to_head hc0 hx0
  obtain ⟨d1, hd1, _, he1, hh1⟩ := cycle_rotate_to_head hc1 hx1
  rcases d0 with _ | ⟨x0, _ | ⟨y0, r0⟩⟩
  · simp at hh0
  · exfalso; have := hd0.1; simp at this
  · rcases d1 with _ | ⟨x1, _ | ⟨y1, r1⟩⟩
    · simp at hh1
    · exfalso; have := hd1.1; simp at this
    · simp only [List.head?_cons, Option.some.injEq] at hh0 hh1
      subst x0; subst x1
      let a := (x :: y0 :: r0).getLast (by simp)
      let b := (x :: y1 :: r1).getLast (by simp)
      have hax : a ≠ x := by
        dsimp only [a]; rw [List.getLast_cons (List.cons_ne_nil _ _)]
        intro h; exact (List.nodup_cons.mp hd0.2.1).1 (h ▸ List.getLast_mem (List.cons_ne_nil _ _))
      have hbx : b ≠ x := by
        dsimp only [b]; rw [List.getLast_cons (List.cons_ne_nil _ _)]
        intro h; exact (List.nodup_cons.mp hd1.2.1).1 (h ▸ List.getLast_mem (List.cons_ne_nil _ _))
      have hab : a ≠ b := by
        intro h
        have hae : s(a, x) ∈ cycleEdges c0 := he0.subset (by simp [a, cycleEdges])
        have hbe : s(b, x) ∈ cycleEdges c1 := he1.subset (by simp [b, cycleEdges])
        rw [← h] at hbe
        exact hdisj _ hae hbe
      refine ⟨[x :: y0 :: r0, x :: y1 :: r1, [a, x, b]], rfl, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by have := hd0.1; omega, hd0.2.1, fun e he => hd0.2.2 e (by simp [cycleEdges, he])⟩
        · exact ⟨by have := hd1.1; omega, hd1.2.1, fun e he => hd1.2.2 e (by simp [cycleEdges, he])⟩
        · refine ⟨by simp, by simp [hax, hab, hbx.symm], fun e he => ?_⟩
          simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact hd0.2.2 _ (by simp [a, cycleEdges])
          · rw [Sym2.eq_swap]; exact hd1.2.2 _ (by simp [b, cycleEdges])
      · rw [← Multiset.coe_eq_coe.mpr he0, ← Multiset.coe_eq_coe.mpr he1]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pathEdges,
          cycleEdges_cons_cons, Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil,
          Multiset.coe_singleton, Sym2.eq_swap (a := x) (b := b)]
        change (pathEdges (x :: y0 :: r0) : Multiset _) +
          ((pathEdges (x :: y1 :: r1) : Multiset _) + (s(a, x) ::ₘ s(b, x) ::ₘ 0)) =
          (pathEdges (x :: y0 :: r0) : Multiset _) + {s(a, x)} +
            ((pathEdges (x :: y1 :: r1) : Multiset _) + {s(b, x)})
        simp only [← Multiset.singleton_add, add_zero]
        ac_rfl

lemma two_cycles_small_inter_to_two_paths [Fintype V] {G : SimpleGraph V} {c0 c1 : List V}
    (hc0 : IsLCycle G c0) (hc1 : IsLCycle G c1)
    (hdisj : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c1)
    (hpos : 1 ≤ (c0.toFinset ∩ c1.toFinset).card)
    (hle : (c0.toFinset ∩ c1.toFinset).card ≤ 2) :
    ∃ P : List (List V), P.length = 2 ∧ (∀ p ∈ P, IsLPath G p) ∧
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges c1 : Multiset (Sym2 V)) := by
  have hcases : (c0.toFinset ∩ c1.toFinset).card = 1 ∨ (c0.toFinset ∩ c1.toFinset).card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hx_mem : x ∈ c0.toFinset ∩ c1.toFinset := by rw [hx]; simp
    have hx0 : x ∈ c0 := List.mem_toFinset.mp (Finset.mem_inter.mp hx_mem).1
    have hx1 : x ∈ c1 := List.mem_toFinset.mp (Finset.mem_inter.mp hx_mem).2
    obtain ⟨d0, hd0, hp0, he0, hh0⟩ := cycle_rotate_to_head hc0 hx0
    obtain ⟨d1, hd1, hp1, he1, hh1⟩ := cycle_rotate_to_head hc1 hx1
    rcases d0 with _ | ⟨x0, _ | ⟨y0, r0⟩⟩
    · simp at hh0
    · exfalso; have := hd0.1; simp at this
    · rcases d1 with _ | ⟨x1, _ | ⟨y1, r1⟩⟩
      · simp at hh1
      · exfalso; have := hd1.1; simp at this
      · simp only [List.head?_cons, Option.some.injEq] at hh0 hh1
        subst x0; subst x1
        let a := (x :: y0 :: r0).getLast (by simp)
        let b := (x :: y1 :: r1).getLast (by simp)
        have hax : a ≠ x := by
          dsimp only [a]; rw [List.getLast_cons (List.cons_ne_nil _ _)]
          intro h; exact (List.nodup_cons.mp hd0.2.1).1 (h ▸ List.getLast_mem (List.cons_ne_nil _ _))
        have hbx : b ≠ x := by
          dsimp only [b]; rw [List.getLast_cons (List.cons_ne_nil _ _)]
          intro h; exact (List.nodup_cons.mp hd1.2.1).1 (h ▸ List.getLast_mem (List.cons_ne_nil _ _))
        have hab : a ≠ b := by
          intro h
          have hae : s(a, x) ∈ cycleEdges c0 := he0.subset (by simp [a, cycleEdges])
          have hbe : s(b, x) ∈ cycleEdges c1 := he1.subset (by simp [b, cycleEdges])
          rw [← h] at hbe
          exact hdisj _ hae hbe
        let P1 := (x :: y0 :: r0).reverse ++ (y1 :: r1)
        have hP1_pe : pathEdges P1 = pathEdges (x :: y0 :: r0).reverse ++ pathEdges (x :: y1 :: r1) := by
          have := pathEdges_append_shared (x :: y0 :: r0).reverse (x :: y1 :: r1) (by simp) (by simp) (by simp)
          simpa [P1] using this
        have hP1_nod : P1.Nodup := by
          rw [List.nodup_append]
          refine ⟨List.nodup_reverse.mpr hd0.2.1, (List.nodup_cons.mp hd1.2.1).2, fun u hu v hv => ?_⟩
          intro huv; subst huv
          have hu0 : u ∈ c0 := hp0.subset (List.mem_reverse.mp hu)
          have hu1 : u ∈ c1 := hp1.subset (List.mem_cons_of_mem x hv)
          have hu_eq : u = x := by
            have : u ∈ ({x} : Finset V) := hx ▸ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hu0, List.mem_toFinset.mpr hu1⟩
            exact Finset.mem_singleton.mp this
          subst hu_eq
          exact (List.nodup_cons.mp hd1.2.1).1 hv
        refine ⟨[P1, [a, x, b]], rfl, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · refine ⟨by simp [P1]; omega, hP1_nod, fun e he => ?_⟩
            rw [hP1_pe, List.mem_append] at he
            rcases he with h | h
            · exact hd0.2.2 e (by simp [cycleEdges, (pathEdges_reverse_perm _).subset h])
            · exact hd1.2.2 e (by simp [cycleEdges, h])
          · refine ⟨by simp, by simp [hax, hab, hbx.symm], fun e he => ?_⟩
            simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact hd0.2.2 _ (by simp [a, cycleEdges])
            · rw [Sym2.eq_swap]; exact hd1.2.2 _ (by simp [b, cycleEdges])
        · rw [← Multiset.coe_eq_coe.mpr he0, ← Multiset.coe_eq_coe.mpr he1]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hP1_pe, pathEdges,
            cycleEdges_cons_cons, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil,
            Multiset.coe_singleton, Sym2.eq_swap (a := x) (b := b)]
          rw [Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm _)]
          change ((pathEdges (x :: y0 :: r0) : Multiset _) + (pathEdges (x :: y1 :: r1) : Multiset _)) +
            (s(a, x) ::ₘ s(b, x) ::ₘ 0) =
            (pathEdges (x :: y0 :: r0) : Multiset _) + {s(a, x)} +
              ((pathEdges (x :: y1 :: r1) : Multiset _) + {s(b, x)})
          simp only [← Multiset.singleton_add, add_zero]
          ac_rfl
  · -- |V0 ∩ V1| = 2
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp h2
    have ha_mem : a ∈ c0.toFinset ∩ c1.toFinset := by rw [hpair]; simp
    have hb_mem : b ∈ c0.toFinset ∩ c1.toFinset := by rw [hpair]; simp
    have ha0 : a ∈ c0 := List.mem_toFinset.mp (Finset.mem_inter.mp ha_mem).1
    have hb0 : b ∈ c0 := List.mem_toFinset.mp (Finset.mem_inter.mp hb_mem).1
    have ha1 : a ∈ c1 := List.mem_toFinset.mp (Finset.mem_inter.mp ha_mem).2
    have hb1 : b ∈ c1 := List.mem_toFinset.mp (Finset.mem_inter.mp hb_mem).2
    -- Helper: split a cycle into A (from a to b, length >= 3) and B (from b to a)
    have hsplit_long : ∀ {c : List V}, IsLCycle G c → a ∈ c → b ∈ c →
        ∃ (x : V) (t B : List V),
          IsLPath G (x :: t) ∧ IsLPath G B ∧
          (x :: t).getLast? = some b ∧ B.head? = some b ∧ B.getLast? = some a ∧
          x ∈ c ∧ x ≠ a ∧ x ≠ b ∧ x ∉ B ∧
          (∀ z, z ∈ x :: t → z ∈ c ∧ z ≠ a) ∧
          (∀ z, z ∈ B → z ∈ c) ∧
          (∀ z, z ∈ x :: t → z ∈ B → z = b) ∧
          s(a, x) ∈ G.edgeSet ∧
          ((cycleEdges c : Multiset (Sym2 V)) =
            {s(a, x)} + (pathEdges (x :: t) : Multiset (Sym2 V)) +
              (pathEdges B : Multiset (Sym2 V))) := by
      intro c hc ha hb
      obtain ⟨A0, B0, hA0, hB0, hAh, hAl, hBh, hBl, hcov, hinter, hedge⟩ :=
        cycle_split_two_arcs hc ha hb hab
      have hlen_sum : A0.length + B0.length = c.length + 2 := by
        have he_len := congrArg Multiset.card hedge
        simp only [Multiset.card_add, Multiset.coe_card, pathEdges_length] at he_len
        have hce_len : (cycleEdges c).length = c.length := by
          rcases c with _ | ⟨u, _ | ⟨v, r⟩⟩
          · exfalso; have := hc.1; simp at this
          · exfalso; have := hc.1; simp at this
          · simp [cycleEdges, pathEdges_length]
        rw [hce_len] at he_len
        have := hA0.1; have := hB0.1; omega
      have hbig : 3 ≤ A0.length ∨ 3 ≤ B0.length := by have := hc.1; omega
      -- Pick the arc of length >= 3 as A (oriented from a to b), other as B (from b to a)
      suffices hmain : ∀ (A B : List V),
          IsLPath G A → IsLPath G B → 3 ≤ A.length →
          A.head? = some a → A.getLast? = some b →
          B.head? = some b → B.getLast? = some a →
          (∀ z, z ∈ A → z ∈ c) → (∀ z, z ∈ B → z ∈ c) →
          (∀ z, z ∈ A → z ∈ B → z = a ∨ z = b) →
          ((cycleEdges c : Multiset (Sym2 V)) =
            (pathEdges A : Multiset (Sym2 V)) + (pathEdges B : Multiset (Sym2 V))) →
          ∃ (x : V) (t B' : List V),
            IsLPath G (x :: t) ∧ IsLPath G B' ∧
            (x :: t).getLast? = some b ∧ B'.head? = some b ∧ B'.getLast? = some a ∧
            x ∈ c ∧ x ≠ a ∧ x ≠ b ∧ x ∉ B' ∧
            (∀ z, z ∈ x :: t → z ∈ c ∧ z ≠ a) ∧
            (∀ z, z ∈ B' → z ∈ c) ∧
            (∀ z, z ∈ x :: t → z ∈ B' → z = b) ∧
            s(a, x) ∈ G.edgeSet ∧
            ((cycleEdges c : Multiset (Sym2 V)) =
              {s(a, x)} + (pathEdges (x :: t) : Multiset (Sym2 V)) +
                (pathEdges B' : Multiset (Sym2 V))) by
        rcases hbig with hA3 | hB3
        · exact hmain A0 B0 hA0 hB0 hA3 hAh hAl hBh hBl
            (fun z hz => (hcov z).mp (Or.inl hz)) (fun z hz => (hcov z).mp (Or.inr hz)) hinter hedge
        · refine hmain B0.reverse A0.reverse (isLPath_reverse hB0) (isLPath_reverse hA0)
            (by simpa using hB3) (by rw [List.head?_reverse, hBl]) (by rw [List.getLast?_reverse, hBh])
            (by rw [List.head?_reverse, hAl]) (by rw [List.getLast?_reverse, hAh])
            (fun z hz => (hcov z).mp (Or.inr (List.mem_reverse.mp hz)))
            (fun z hz => (hcov z).mp (Or.inl (List.mem_reverse.mp hz)))
            (fun z hzB hzA => hinter z (List.mem_reverse.mp hzA) (List.mem_reverse.mp hzB)) ?_
          rw [hedge, Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm B0),
            Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm A0), add_comm]
      intro A B hA hB hA3 hAh hAl hBh hBl hAc hBc hAB hce
      rcases A with _ | ⟨a', _ | ⟨x, t⟩⟩
      · simp at hA3
      · simp at hA3
      · simp only [List.head?_cons, Option.some.injEq] at hAh
        subst a'
        have hnodA := hA.2.1
        have hxt_len : 2 ≤ (x :: t).length := by simp at hA3 ⊢; omega
        have hxt_ne : x :: t ≠ [] := List.cons_ne_nil _ _
        have hxt_last : (x :: t).getLast? = some b := by
          simpa [List.getLast?_cons_cons] using hAl
        have hxa : x ≠ a := fun h => (List.nodup_cons.mp hnodA).1 (h ▸ List.mem_cons_self)
        have hxb : x ≠ b := by
          intro h; subst h
          have ht_ne : t ≠ [] := by intro ht; rw [ht] at hxt_len; simp at hxt_len
          have hb_t : x ∈ t := by
            have := List.mem_of_getLast? (show t.getLast? = some x by
              cases t with
              | nil => exact absurd rfl ht_ne
              | cons y ys => simpa [List.getLast?_cons_cons] using hxt_last)
            exact this
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnodA).2).1 hb_t
        have hx_not_B : x ∉ B := by
          intro hxB
          rcases hAB x (List.mem_cons_of_mem a List.mem_cons_self) hxB with h1 | h2
          · exact hxa h1
          · exact hxb h2
        refine ⟨x, t, B, ⟨hxt_len, (List.nodup_cons.mp hnodA).2, fun e he => hA.2.2 e (by simp [pathEdges, he])⟩,
          hB, hxt_last, hBh, hBl, hAc x (by simp), hxa, hxb, hx_not_B,
          fun z hz => ⟨hAc z (List.mem_cons_of_mem a hz), fun hza => (List.nodup_cons.mp hnodA).1 (hza ▸ hz)⟩,
          hBc,
          fun z hz1 hz2 => (hAB z (List.mem_cons_of_mem a hz1) hz2).resolve_left
            (fun hza => (List.nodup_cons.mp hnodA).1 (hza ▸ hz1)),
          hA.2.2 s(a, x) (by simp [pathEdges]), ?_⟩
        rw [hce, pathEdges_cons_cons]
        simp only [← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc]
    obtain ⟨x, t0, B0, hxt0, hB0, hxt0_l, hB0_h, hB0_l, hx0, hxa, hxb, hx_not_B0, hxt0_c, hB0_c, hxt0_B0, hax_e, hce0⟩ :=
      hsplit_long hc0 ha0 hb0
    obtain ⟨y, t1, B1, hyt1, hB1, hyt1_l, hB1_h, hB1_l, hy1, hya, hyb, hy_not_B1, hyt1_c, hB1_c, hyt1_B1, hay_e, hce1⟩ :=
      hsplit_long hc1 ha1 hb1
    have hinter_c01 : ∀ z, z ∈ c0 → z ∈ c1 → z = a ∨ z = b := by
      intro z hz0 hz1
      have : z ∈ ({a, b} : Finset V) :=
        hpair ▸ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz0, List.mem_toFinset.mpr hz1⟩
      simpa using this
    -- Path 1: (x :: t0) ++ B1.tail ++ [y]
    -- Path 2: (y :: t1) ++ B0.tail ++ [x]
    have hbuild : ∀ {u v : V} {tu Bv : List V} {cu cv : List V},
        IsLPath G (u :: tu) → IsLPath G Bv →
        (u :: tu).getLast? = some b → Bv.head? = some b → Bv.getLast? = some a →
        v ∈ cv → v ≠ a → v ≠ b → v ∉ Bv →
        (∀ z, z ∈ u :: tu → z ∈ cu ∧ z ≠ a) →
        (∀ z, z ∈ Bv → z ∈ cv) →
        (∀ z, z ∈ cu → z ∈ cv → z = a ∨ z = b) →
        s(a, v) ∈ G.edgeSet →
        IsLPath G (((u :: tu) ++ Bv.tail) ++ [v]) ∧
        ((pathEdges (((u :: tu) ++ Bv.tail) ++ [v]) : List (Sym2 V)) : Multiset (Sym2 V)) =
          (pathEdges (u :: tu) : Multiset (Sym2 V)) + (pathEdges Bv : Multiset (Sym2 V)) + {s(a, v)} := by
      intro u v tu Bv cu cv hut hBv hut_l hBv_h hBv_l hv_cv hva hvb hv_not_Bv hut_c hBv_c hcu_cv hav_e
      have hBv_ne : Bv ≠ [] := by intro h; rw [h] at hBv_h; simp at hBv_h
      have hBv_tail_ne : Bv.tail ≠ [] := by
        cases Bv with
        | nil => exact absurd rfl hBv_ne
        | cons b' r' =>
          cases r' with
          | nil => exfalso; have := hBv.1; simp at this
          | cons _ _ => simp
      have hut_last_eq : (u :: tu).getLast (by simp) = Bv.head hBv_ne := by
        have h1 : some ((u :: tu).getLast (by simp)) = some b := by
          rw [← List.getLast?_eq_some_getLast (by simp), hut_l]
        have h2 : some (Bv.head hBv_ne) = some b := by
          rw [← List.head?_eq_some_head hBv_ne, hBv_h]
        exact Option.some.inj (h1.trans h2.symm)
      have hmid_last : ((u :: tu) ++ Bv.tail).getLast (by simp) = a := by
        rw [List.getLast_append_of_ne_nil _ hBv_tail_ne]
        have h1 : Bv.tail.getLast hBv_tail_ne = Bv.getLast hBv_ne := by
          cases Bv with
          | nil => exact absurd rfl hBv_ne
          | cons _ r' =>
            simp only [List.tail_cons]
            exact (List.getLast_cons hBv_tail_ne).symm
        rw [h1]
        exact Option.some.inj (by rw [← List.getLast?_eq_some_getLast hBv_ne, hBv_l])
      have hpe : pathEdges (((u :: tu) ++ Bv.tail) ++ [v]) =
          pathEdges (u :: tu) ++ pathEdges Bv ++ [s(a, v)] := by
        rw [pathEdges_snoc _ (by simp) v, hmid_last, pathEdges_append_shared _ _ (by simp) hBv_ne hut_last_eq]
      have hBv_eq : Bv = b :: Bv.tail := by
        conv_lhs => rw [← List.cons_head_tail hBv_ne]
        congr 1
        exact Option.some.inj (by rw [← List.head?_eq_some_head hBv_ne, hBv_h])
      have hnod_mid : ((u :: tu) ++ Bv.tail).Nodup := by
        rw [List.nodup_append]
        refine ⟨hut.2.1, ?_, fun z hz1 w hw2 => ?_⟩
        · have := hBv.2.1; rw [hBv_eq] at this; exact (List.nodup_cons.mp this).2
        · intro hzw; subst hzw
          have hzc := (hut_c z hz1).1
          have hza := (hut_c z hz1).2
          have hz_Bv : z ∈ Bv := by rw [hBv_eq]; exact List.mem_cons_of_mem b hw2
          have hzb : z = b := (hcu_cv z hzc (hBv_c z hz_Bv)).resolve_left hza
          subst hzb
          have := hBv.2.1; rw [hBv_eq] at this
          exact (List.nodup_cons.mp this).1 hw2
      have hv_not_mid : v ∉ (u :: tu) ++ Bv.tail := by
        rw [List.mem_append]; rintro (h1 | h2)
        · rcases hcu_cv v (hut_c v h1).1 hv_cv with h | h
          · exact hva h
          · exact hvb h
        · exact hv_not_Bv (by rw [hBv_eq]; exact List.mem_cons_of_mem b h2)
      have hnod_all : (((u :: tu) ++ Bv.tail) ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnod_mid, List.nodup_singleton v, fun z hz w hw => by
          simp only [List.mem_singleton] at hw; subst hw; intro h; exact hv_not_mid (h ▸ hz)⟩
      refine ⟨⟨by simp; omega, hnod_all, fun e he => ?_⟩, ?_⟩
      · rw [hpe, List.mem_append, List.mem_append, List.mem_singleton] at he
        rcases he with (h1 | h2) | rfl
        · exact hut.2.2 e h1
        · exact hBv.2.2 e h2
        · exact hav_e
      · rw [hpe, ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_singleton]
    obtain ⟨hP1, hP1_e⟩ := hbuild hxt0 hB1 hxt0_l hB1_h hB1_l hy1 hya hyb hy_not_B1 hxt0_c hB1_c hinter_c01 hay_e
    obtain ⟨hP2, hP2_e⟩ := hbuild hyt1 hB0 hyt1_l hB0_h hB0_l hx0 hxa hxb hx_not_B0 hyt1_c hB0_c
      (fun z h1 h2 => hinter_c01 z h2 h1) hax_e
    refine ⟨[((x :: t0) ++ B1.tail) ++ [y], ((y :: t1) ++ B0.tail) ++ [x]], rfl, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hP1
      · exact hP2
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add]
      rw [hP1_e, hP2_e, hce0, hce1]
      ac_rfl

end GallaiR3H1R1H1


namespace GallaiR3H1R1H1

open GallaiLovaszR2H2R1H1
open scoped Sym2 Classical

variable {V : Type}

/-! ### Section 3B: Cycle + 2 edges -> 2 paths, and 3 connected cycles -> 4 paths -/

lemma isLPath_ne_nil {G : SimpleGraph V} {p : List V} (hp : IsLPath G p) : p ≠ [] := by
  intro h; have := hp.1; rw [h] at this; simp at this

lemma isLPath_reverse_ne_nil {G : SimpleGraph V} {p : List V} (hp : IsLPath G p) : p.reverse ≠ [] := by
  simp [isLPath_ne_nil hp]

lemma isLPath_cons_of_not_mem {G : SimpleGraph V} {a : V} {p : List V}
    (hp : IsLPath G p) (ha : a ∉ p) (hhead : ∀ h, s(a, p.head h) ∈ G.edgeSet) :
    IsLPath G (a :: p) := by
  have hne : p ≠ [] := by intro h; rw [h] at hp; exact absurd hp.1 (by simp)
  refine ⟨by have := hp.1; simp; omega, List.nodup_cons.mpr ⟨ha, hp.2.1⟩, fun e he => ?_⟩
  rw [pathEdges_cons_ne_nil a p hne, List.mem_cons] at he
  rcases he with rfl | h
  · exact hhead hne
  · exact hp.2.2 e h

lemma isLPath_snoc_of_not_mem {G : SimpleGraph V} {p : List V} {b : V}
    (hp : IsLPath G p) (hb : b ∉ p) (hlast : ∀ h, s(p.getLast h, b) ∈ G.edgeSet) :
    IsLPath G (p ++ [b]) := by
  have hne : p ≠ [] := by intro h; rw [h] at hp; exact absurd hp.1 (by simp)
  refine ⟨by have := hp.1; simp; omega, ?_, fun e he => ?_⟩
  · rw [List.nodup_append]
    exact ⟨hp.2.1, List.nodup_singleton b, fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy; intro h; exact hb (h ▸ hx)⟩
  · rw [pathEdges_snoc p hne b, List.mem_append, List.mem_singleton] at he
    rcases he with h | rfl
    · exact hp.2.2 e h
    · exact hlast hne

lemma isLPath_append_disjoint {G : SimpleGraph V} {p q : List V}
    (hp : IsLPath G p) (hq : IsLPath G q) (hdisj : ∀ x, x ∈ p → x ∉ q)
    (hbridge : ∀ (hpne : p ≠ []) (hqne : q ≠ []), s(p.getLast hpne, q.head hqne) ∈ G.edgeSet) :
    IsLPath G (p ++ q) := by
  have hpne : p ≠ [] := by intro h; rw [h] at hp; exact absurd hp.1 (by simp)
  have hqne : q ≠ [] := by intro h; rw [h] at hq; exact absurd hq.1 (by simp)
  refine ⟨by have := hp.1; have := hq.1; simp; omega, ?_, fun e he => ?_⟩
  · rw [List.nodup_append]
    exact ⟨hp.2.1, hq.2.1, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
  · rw [pathEdges_append_ne_nil p q hpne hqne, List.mem_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with (h1 | rfl) | h2
    · exact hp.2.2 e h1
    · exact hbridge hpne hqne
    · exact hq.2.2 e h2

lemma isLPath_append_shared {G : SimpleGraph V} {p q : List V} {m : V}
    (hp : IsLPath G p) (hq : IsLPath G q)
    (hpl : p.getLast? = some m) (hqh : q.head? = some m)
    (hinter : ∀ x, x ∈ p → x ∈ q → x = m) :
    IsLPath G (p ++ q.tail) ∧
      ((pathEdges (p ++ q.tail) : List (Sym2 V)) : Multiset (Sym2 V)) =
        (pathEdges p : Multiset (Sym2 V)) + (pathEdges q : Multiset (Sym2 V)) := by
  have hpne : p ≠ [] := by intro h; rw [h] at hpl; simp at hpl
  have hqne : q ≠ [] := by intro h; rw [h] at hqh; simp at hqh
  have hpm : p.getLast hpne = m := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hpne, hpl])
  have hqm : q.head hqne = m := Option.some.inj (by rw [← List.head?_eq_some_head hqne, hqh])
  have hq_eq : q = m :: q.tail := by
    conv_lhs => rw [← List.cons_head_tail hqne, hqm]
  have hpe : pathEdges (p ++ q.tail) = pathEdges p ++ pathEdges q :=
    pathEdges_append_shared p q hpne hqne (hpm.trans hqm.symm)
  have hnod : (p ++ q.tail).Nodup := by
    rw [List.nodup_append]
    have hqnod := hq.2.1; rw [hq_eq] at hqnod
    refine ⟨hp.2.1, (List.nodup_cons.mp hqnod).2, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hxm : x = m := hinter x hx (by rw [hq_eq]; exact List.mem_cons_of_mem m hy)
    subst hxm
    exact (List.nodup_cons.mp hqnod).1 hy
  refine ⟨⟨by have := hp.1; simp; omega, hnod, fun e he => ?_⟩, by rw [hpe, ← Multiset.coe_add]⟩
  rw [hpe, List.mem_append] at he
  rcases he with h1 | h2
  · exact hp.2.2 e h1
  · exact hq.2.2 e h2

lemma cycle_three_arcs {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c) {s b1 b2 : V}
    (hs : s ∈ c) (hb1 : b1 ∈ c) (hb2 : b2 ∈ c)
    (hs1 : s ≠ b1) (hs2 : s ≠ b2) (h12 : b1 ≠ b2) :
    ∃ (u1 u2 : V) (P1 P2 P3 : List V),
      ((u1 = b1 ∧ u2 = b2) ∨ (u1 = b2 ∧ u2 = b1)) ∧
      IsLPath G P1 ∧ IsLPath G P2 ∧ IsLPath G P3 ∧
      P1.head? = some s ∧ P1.getLast? = some u1 ∧
      P2.head? = some u1 ∧ P2.getLast? = some u2 ∧
      P3.head? = some u2 ∧ P3.getLast? = some s ∧
      (∀ x, x ∈ P1 → x ∈ P2 → x = u1) ∧
      (∀ x, x ∈ P2 → x ∈ P3 → x = u2) ∧
      (∀ x, x ∈ P1 → x ∈ P3 → x = s) ∧
      ((cycleEdges c : Multiset (Sym2 V)) =
        (pathEdges P1 : Multiset (Sym2 V)) + (pathEdges P2 : Multiset (Sym2 V)) +
          (pathEdges P3 : Multiset (Sym2 V))) := by
  obtain ⟨A, B, hA, hB, hAh, hAl, hBh, hBl, hcov, hAB, hedge⟩ :=
    cycle_split_two_arcs hc hs hb1 hs1
  have hb2_in : b2 ∈ A ∨ b2 ∈ B := (hcov b2).mpr hb2
  rcases hb2_in with hb2A | hb2B
  · have hnh : A.head? ≠ some b2 := by rw [hAh]; simp [hs2]
    have hnl : A.getLast? ≠ some b2 := by rw [hAl]; simp [h12]
    obtain ⟨P1, P2, hP1, hP2, hP1h, hP1l, hP2h, hP2l, hP12cov, hP12int, hP12e⟩ :=
      path_split_at hA hb2A hnh hnl
    refine ⟨b2, b1, P1, P2, B, Or.inr ⟨rfl, rfl⟩, hP1, hP2, hB,
      hP1h.trans hAh, hP1l, hP2h, hP2l.trans hAl, hBh, hBl, hP12int, ?_, ?_, ?_⟩
    · intro x hx2 hxB
      have hxA : x ∈ A := (hP12cov x).mp (Or.inr hx2)
      rcases hAB x hxA hxB with hxs | hxb1
      · subst x
        exfalso
        have : s ∈ P1 := List.mem_of_head? (hP1h.trans hAh)
        exact hs2 (hP12int s this hx2)
      · exact hxb1
    · intro x hx1 hxB
      have hxA : x ∈ A := (hP12cov x).mp (Or.inl hx1)
      rcases hAB x hxA hxB with hxs | hxb1
      · exact hxs
      · subst x
        exfalso
        have : b1 ∈ P2 := List.mem_of_getLast? (hP2l.trans hAl)
        exact h12 (hP12int b1 hx1 this)
    · rw [hedge, hP12e]
  · have hnh : B.head? ≠ some b2 := by rw [hBh]; simp [h12]
    have hnl : B.getLast? ≠ some b2 := by rw [hBl]; simp [hs2]
    obtain ⟨P2, P3, hP2, hP3, hP2h, hP2l, hP3h, hP3l, hP23cov, hP23int, hP23e⟩ :=
      path_split_at hB hb2B hnh hnl
    refine ⟨b1, b2, A, P2, P3, Or.inl ⟨rfl, rfl⟩, hA, hP2, hP3,
      hAh, hAl, hP2h.trans hBh, hP2l, hP3h, hP3l.trans hBl, ?_, hP23int, ?_, ?_⟩
    · intro x hxA hx2
      have hxB : x ∈ B := (hP23cov x).mp (Or.inl hx2)
      rcases hAB x hxA hxB with hxs | hxb1
      · subst x
        exfalso
        have : s ∈ P3 := List.mem_of_getLast? (hP3l.trans hBl)
        exact hs2 (hP23int s hx2 this)
      · exact hxb1
    · intro x hxA hx3
      have hxB : x ∈ B := (hP23cov x).mp (Or.inr hx3)
      rcases hAB x hxA hxB with hxs | hxb1
      · exact hxs
      · subst x
        exfalso
        have : b1 ∈ P2 := List.mem_of_head? (hP2h.trans hBh)
        exact h12 (hP23int b1 this hx3)
    · rw [hedge, hP23e, add_assoc]

lemma path_drop_last_edge {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsLPath G p) (hhead : p.head? = some u) (hlast : p.getLast? = some v)
    (hnot_edge : s(u, v) ∉ pathEdges p) :
    ∃ (y : V) (q : List V),
      IsLPath G q ∧ q.head? = some u ∧ q.getLast? = some y ∧
      y ≠ u ∧ y ≠ v ∧ v ∉ q ∧
      (∀ z, z ∈ q → z ∈ p ∧ z ≠ v) ∧
      s(y, v) ∈ G.edgeSet ∧
      ((pathEdges p : Multiset (Sym2 V)) = (pathEdges q : Multiset (Sym2 V)) + {s(y, v)}) := by
  have hlen3 : 3 ≤ p.length := by
    by_contra hlt
    have h2 : p.length = 2 := by have := hp.1; omega
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · simp at h2
    · simp at h2
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst a; subst b
      exact hnot_edge (by simp [pathEdges])
    · simp at h2
  have hp_ne : p ≠ [] := by intro h; rw [h] at hlen3; simp at hlen3
  have hp_eq : p = p.dropLast ++ [v] := by
    have hlv : p.getLast hp_ne = v := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hp_ne, hlast])
    conv_lhs => rw [← List.dropLast_append_getLast hp_ne, hlv]
  let q := p.dropLast
  have hq_len : 2 ≤ q.length := by simp only [q, List.length_dropLast]; omega
  have hq_ne : q ≠ [] := by intro h; rw [h] at hq_len; simp at hq_len
  let y := q.getLast hq_ne
  have hpe : pathEdges p = pathEdges q ++ [s(y, v)] := by
    conv_lhs => rw [hp_eq]
    exact pathEdges_snoc q hq_ne v
  have hnod_qv : (q ++ [v]).Nodup := hp_eq ▸ hp.2.1
  have hq_nod : q.Nodup := (List.nodup_append.mp hnod_qv).1
  have hv_not_q : v ∉ q := fun h =>
    (List.nodup_append.mp hnod_qv).2.2 v h v (List.mem_singleton_self v) rfl
  have hq_head : q.head? = some u := by
    have : (q ++ [v]).head? = some u := hp_eq ▸ hhead
    rwa [List.head?_append_of_ne_nil _ hq_ne] at this
  have hy_ne_u : y ≠ u := by
    intro h
    have hq_head_eq : q.head hq_ne = u := Option.some.inj (by rw [← List.head?_eq_some_head hq_ne, hq_head])
    have haux : ∀ (l : List V) (hl2 : 2 ≤ l.length) (hlne : l ≠ []),
        l.Nodup → l.getLast hlne ≠ l.head hlne := by
      intro l hl2 hlne hlnod
      rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
      · simp at hl2
      · simp at hl2
      · rw [List.getLast_cons (List.cons_ne_nil b r), List.head_cons]
        intro heq
        exact (List.nodup_cons.mp hlnod).1 (heq ▸ List.getLast_mem (List.cons_ne_nil b r))
    exact haux q hq_len hq_ne hq_nod (h.trans hq_head_eq.symm)
  have hy_ne_v : y ≠ v := fun h => hv_not_q (h ▸ List.getLast_mem hq_ne)
  refine ⟨y, q, ⟨hq_len, hq_nod, fun e he => hp.2.2 e (by rw [hpe]; exact List.mem_append_left _ he)⟩,
    hq_head, List.getLast?_eq_some_getLast hq_ne, hy_ne_u, hy_ne_v, hv_not_q,
    fun z hz => ⟨by rw [hp_eq]; exact List.mem_append_left _ hz, fun hzv => hv_not_q (hzv ▸ hz)⟩,
    hp.2.2 s(y, v) (by rw [hpe]; simp), by rw [hpe, ← Multiset.coe_add, Multiset.coe_singleton]⟩

/-- Case 1B helper: one outside edge `s(x1, y1)` (`y1 ∉ c`) and one chord `s(x2, y2)` (`x2, y2 ∈ c`). -/
lemma cycle_plus_two_edges_1B {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c)
    {x1 y1 x2 y2 : V} (hx1 : x1 ∈ c) (hy1 : y1 ∉ c) (hx2 : x2 ∈ c) (hy2 : y2 ∈ c)
    (hex1 : s(x1, y1) ∈ G.edgeSet) (hex2 : s(x2, y2) ∈ G.edgeSet)
    (hnx2 : s(x2, y2) ∉ cycleEdges c) (hxy2 : x2 ≠ y2) :
    ∃ P : List (List V), P.length = 2 ∧ (∀ p ∈ P, IsLPath G p) ∧
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges c : Multiset (Sym2 V)) + {s(x1, y1)} + {s(x2, y2)} := by
  obtain ⟨A, B, hA, hB, hAh, hAl, hBh, hBl, hcov, hAB, hedge⟩ :=
    cycle_split_two_arcs hc hx2 hy2 hxy2
  have hnotA : s(x2, y2) ∉ pathEdges A := fun h =>
    hnx2 (Multiset.mem_coe.mp (by rw [hedge]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr h))))
  by_cases h1 : x1 = x2 ∨ x1 = y2
  · suffices hsub : ∀ (p0 p1 : V) (Q R : List V),
        IsLPath G Q → IsLPath G R →
        Q.head? = some p0 → Q.getLast? = some p1 →
        R.head? = some p1 → R.getLast? = some p0 →
        (∀ z, z ∈ Q → z ∈ c) → (∀ z, z ∈ R → z ∈ c) →
        (∀ z, z ∈ Q → z ∈ R → z = p0 ∨ z = p1) →
        s(p0, y1) ∈ G.edgeSet → s(p0, p1) = s(x2, y2) →
        s(p0, p1) ∉ pathEdges Q →
        ((cycleEdges c : Multiset (Sym2 V)) =
          (pathEdges Q : Multiset (Sym2 V)) + (pathEdges R : Multiset (Sym2 V))) →
        ∃ P : List (List V), P.length = 2 ∧ (∀ p ∈ P, IsLPath G p) ∧
          ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
            (cycleEdges c : Multiset (Sym2 V)) + {s(p0, y1)} + {s(x2, y2)} by
      rcases h1 with rfl | rfl
      · exact hsub x1 y2 A B hA hB hAh hAl hBh hBl
          (fun z hz => (hcov z).mp (Or.inl hz)) (fun z hz => (hcov z).mp (Or.inr hz))
          hAB hex1 rfl hnotA hedge
      · have hnotB : s(x1, x2) ∉ pathEdges B := fun h => hnx2 (Multiset.mem_coe.mp (by
          rw [hedge, Sym2.eq_swap]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr h))))
        exact hsub x1 x2 B A hB hA hBh hBl hAh hAl
          (fun z hz => (hcov z).mp (Or.inr hz)) (fun z hz => (hcov z).mp (Or.inl hz))
          (fun z h1' h2' => (hAB z h2' h1').symm) hex1 Sym2.eq_swap hnotB (by rw [hedge, add_comm])
    intro p0 p1 Q R hQ hR hQh hQl hRh hRl hQc hRc hQR hp0y hp01 hnotQ hce_QR
    have hnotQrev : s(p1, p0) ∉ pathEdges Q.reverse := fun h =>
      hnotQ (by rw [Sym2.eq_swap]; exact (pathEdges_reverse_perm Q).subset h)
    obtain ⟨y, Q', hQ', hQ'h, hQ'l, hyp1, hyp0, hp0_not_Q', hQ'_sub, hyp0_e, hQrev_eq⟩ :=
      path_drop_last_edge (isLPath_reverse hQ)
        (by rw [List.head?_reverse, hQl]) (by rw [List.getLast?_reverse, hQh]) hnotQrev
    have hy1_not_Q' : y1 ∉ Q' := fun h => hy1 (hQc y1 (List.mem_reverse.mp (hQ'_sub y1 h).1))
    have hy1_ne_p0 : y1 ≠ p0 := fun h => hy1 (h ▸ hQc p0 (List.mem_of_head? hQh))
    have hp0Q' : IsLPath G (p0 :: Q') := by
      refine isLPath_cons_of_not_mem hQ' hp0_not_Q' ?_
      intro hne
      have h1 : Q'.head hne = p1 := Option.some.inj (by rw [← List.head?_eq_some_head hne, hQ'h])
      rw [h1, hp01]; exact hex2
    have hPath1 : IsLPath G (y1 :: p0 :: Q') := by
      refine isLPath_cons_of_not_mem hp0Q' (by simp [hy1_ne_p0, hy1_not_Q']) ?_
      intro _; simp only [List.head_cons]; rw [Sym2.eq_swap]; exact hp0y
    have hy_not_R : y ∉ R.reverse := by
      intro h; rw [List.mem_reverse] at h
      rcases hQR y (List.mem_reverse.mp (hQ'_sub y (List.mem_of_getLast? hQ'l)).1) h with rfl | rfl
      · exact hyp0 rfl
      · exact hyp1 rfl
    have hPath2 : IsLPath G (y :: R.reverse) := by
      refine isLPath_cons_of_not_mem (isLPath_reverse hR) hy_not_R ?_
      intro hne
      have h1 : R.reverse.head hne = p0 := Option.some.inj (by
        rw [← List.head?_eq_some_head hne, List.head?_reverse, hRl])
      rw [h1]; exact hyp0_e
    refine ⟨[y1 :: p0 :: Q', y :: R.reverse], rfl, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption
    · have hQ'ne : Q' ≠ [] := isLPath_ne_nil hQ'
      have hRne : R.reverse ≠ [] := isLPath_reverse_ne_nil hR
      have hQ'head : Q'.head hQ'ne = p1 := Option.some.inj (by rw [← List.head?_eq_some_head hQ'ne, hQ'h])
      have hRhead : R.reverse.head hRne = p0 := Option.some.inj (by
        rw [← List.head?_eq_some_head hRne, List.head?_reverse, hRl])
      have hQe : (pathEdges Q : Multiset (Sym2 V)) = (pathEdges Q' : Multiset (Sym2 V)) + {s(y, p0)} := by
        rw [← Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm Q), hQrev_eq]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        pathEdges_cons_ne_nil y1 _ (List.cons_ne_nil _ _),
        pathEdges_cons_ne_nil p0 _ hQ'ne,
        pathEdges_cons_ne_nil y _ hRne,
        List.head_cons, hQ'head, hRhead, ← Multiset.coe_add, ← Multiset.cons_coe]
      rw [Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm R),
        Sym2.eq_swap (a := y1) (b := p0), hp01, hce_QR, hQe]
      simp only [← Multiset.singleton_add]
      ac_rfl
  · push Not at h1
    suffices hsub : ∀ (p0 p1 : V) (Q R : List V),
        IsLPath G Q → IsLPath G R →
        Q.head? = some p0 → Q.getLast? = some p1 →
        R.head? = some p1 → R.getLast? = some p0 →
        (∀ z, z ∈ Q → z ∈ c) → (∀ z, z ∈ R → z ∈ c) →
        (∀ z, z ∈ Q → z ∈ R → z = p0 ∨ z = p1) →
        x1 ∈ Q → x1 ≠ p0 → x1 ≠ p1 → s(p0, p1) = s(x2, y2) →
        ((cycleEdges c : Multiset (Sym2 V)) =
          (pathEdges Q : Multiset (Sym2 V)) + (pathEdges R : Multiset (Sym2 V))) →
        ∃ P : List (List V), P.length = 2 ∧ (∀ p ∈ P, IsLPath G p) ∧
          ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
            (cycleEdges c : Multiset (Sym2 V)) + {s(x1, y1)} + {s(x2, y2)} by
      rcases (hcov x1).mpr hx1 with hx1A | hx1B
      · exact hsub x2 y2 A B hA hB hAh hAl hBh hBl
          (fun z hz => (hcov z).mp (Or.inl hz)) (fun z hz => (hcov z).mp (Or.inr hz))
          hAB hx1A h1.1 h1.2 rfl hedge
      · exact hsub y2 x2 B A hB hA hBh hBl hAh hAl
          (fun z hz => (hcov z).mp (Or.inr hz)) (fun z hz => (hcov z).mp (Or.inl hz))
          (fun z h1' h2' => (hAB z h2' h1').symm) hx1B h1.2 h1.1 Sym2.eq_swap (by rw [hedge, add_comm])
    intro p0 p1 Q R hQ hR hQh hQl hRh hRl hQc hRc hQR hx1Q hx10 hx11 hp01 hce_QR
    obtain ⟨Q1, Q2, hQ1, hQ2, hQ1h, hQ1l, hQ2h, hQ2l, hQ12cov, hQ12int, hQ12e⟩ :=
      path_split_at hQ hx1Q (by rw [hQh]; simp [hx10.symm]) (by rw [hQl]; simp [hx11.symm])
    have hy1_not_Q1 : y1 ∉ Q1.reverse := fun h =>
      hy1 (hQc y1 ((hQ12cov y1).mp (Or.inl (List.mem_reverse.mp h))))
    have hp1_not_Q1 : p1 ∉ Q1.reverse := by
      intro h; rw [List.mem_reverse] at h
      exact hx11 (hQ12int p1 h (List.mem_of_getLast? (hQ2l.trans hQl))).symm
    have hQ1_snoc : IsLPath G (Q1.reverse ++ [p1]) := by
      refine isLPath_snoc_of_not_mem (isLPath_reverse hQ1) hp1_not_Q1 ?_
      intro hne
      have h1 : Q1.reverse.getLast hne = p0 := Option.some.inj (by
        rw [← List.getLast?_eq_some_getLast hne, List.getLast?_reverse, hQ1h, hQh])
      rw [h1, hp01]; exact hex2
    have hy1_ne_p1 : y1 ≠ p1 := fun h => hy1 (h ▸ hQc p1 (List.mem_of_getLast? hQl))
    have hPath1 : IsLPath G (y1 :: (Q1.reverse ++ [p1])) := by
      refine isLPath_cons_of_not_mem hQ1_snoc (by simp [hy1_not_Q1, hy1_ne_p1]) ?_
      intro hne
      have hQ1ne : Q1.reverse ≠ [] := isLPath_reverse_ne_nil hQ1
      have h1 : (Q1.reverse ++ [p1]).head hne = x1 := by
        rw [List.head_append_of_ne_nil hQ1ne]
        exact Option.some.inj (by rw [← List.head?_eq_some_head hQ1ne, List.head?_reverse, hQ1l])
      rw [h1, Sym2.eq_swap]; exact hex1
    have hQ2R_int : ∀ z, z ∈ Q2 → z ∈ R → z = p1 := by
      intro z hz2 hzR
      rcases hQR z ((hQ12cov z).mp (Or.inr hz2)) hzR with hz0 | hz1
      · subst z
        exfalso
        exact hx10 (hQ12int p0 (List.mem_of_head? (hQ1h.trans hQh)) hz2).symm
      · exact hz1
    obtain ⟨hPath2, hPath2_e⟩ := isLPath_append_shared hQ2 hR (hQ2l.trans hQl) hRh hQ2R_int
    refine ⟨[y1 :: (Q1.reverse ++ [p1]), Q2 ++ R.tail], rfl, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption
    · have hQ1ne : Q1.reverse ≠ [] := isLPath_reverse_ne_nil hQ1
      have h1ne : Q1.reverse ++ [p1] ≠ [] := by simp
      have hh1 : (Q1.reverse ++ [p1]).head h1ne = x1 := by
        rw [List.head_append_of_ne_nil hQ1ne]
        exact Option.some.inj (by rw [← List.head?_eq_some_head hQ1ne, List.head?_reverse, hQ1l])
      have hl1 : Q1.reverse.getLast hQ1ne = p0 := Option.some.inj (by
        rw [← List.getLast?_eq_some_getLast hQ1ne, List.getLast?_reverse, hQ1h, hQh])
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        pathEdges_cons_ne_nil y1 _ h1ne, hh1, pathEdges_snoc _ hQ1ne p1, hl1,
        ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_singleton]
      rw [hPath2_e, Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm Q1),
        Sym2.eq_swap (a := y1) (b := x1), hp01, hce_QR, hQ12e]
      simp only [← Multiset.singleton_add]
      ac_rfl

/-- Core C + 2e -> 2p lemma (all 6 cases). -/
lemma cycle_plus_two_edges_to_two_paths {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c)
    {a1 b1 a2 b2 : V} (ha1 : a1 ∈ c) (ha2 : a2 ∈ c)
    (he1 : s(a1, b1) ∈ G.edgeSet) (he2 : s(a2, b2) ∈ G.edgeSet)
    (hne12 : s(a1, b1) ≠ s(a2, b2))
    (hn1 : s(a1, b1) ∉ cycleEdges c) (hn2 : s(a2, b2) ∉ cycleEdges c) :
    ∃ P : List (List V), P.length = 2 ∧ (∀ p ∈ P, IsLPath G p) ∧
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges c : Multiset (Sym2 V)) + {s(a1, b1)} + {s(a2, b2)} := by
  have hab1 : a1 ≠ b1 := fun h => G.not_isDiag_of_mem_edgeSet he1 (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hab2 : a2 ≠ b2 := fun h => G.not_isDiag_of_mem_edgeSet he2 (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  by_cases hb1 : b1 ∈ c
  · by_cases hb2 : b2 ∈ c
    · -- Case 1C: BOTH e1, e2 are chords of c
      have hcase_shared : ∀ (s x1 x2 : V), s ∈ c → x1 ∈ c → x2 ∈ c →
          s ≠ x1 → s ≠ x2 → x1 ≠ x2 →
          s(s, x1) ∈ G.edgeSet → s(s, x2) ∈ G.edgeSet →
          s(s, x1) ∉ cycleEdges c → s(s, x2) ∉ cycleEdges c →
          ∃ P : List (List V), P.length = 2 ∧ (∀ p ∈ P, IsLPath G p) ∧
            ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
              (cycleEdges c : Multiset (Sym2 V)) + {s(s, x1)} + {s(s, x2)} := by
        intro s x1 x2 hs hx1 hx2 hs1 hs2 h12 hex1 hex2 hnx1 hnx2
        obtain ⟨u1, u2, P1, P2, P3, huord, hP1, hP2, hP3, hP1h, hP1l, hP2h, hP2l, hP3h, hP3l,
          h12int, h23int, h13int, hedge⟩ := cycle_three_arcs hc hs hx1 hx2 hs1 hs2 h12
        have hsu1_e : s(s, u1) ∈ G.edgeSet ∧ s(s, u1) ∉ cycleEdges c := by
          rcases huord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hex1, hnx1⟩
          · exact ⟨hex2, hnx2⟩
        have hsu2_e : s(s, u2) ∈ G.edgeSet ∧ s(s, u2) ∉ cycleEdges c := by
          rcases huord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hex2, hnx2⟩
          · exact ⟨hex1, hnx1⟩
        have hsu1_notP1 : s(s, u1) ∉ pathEdges P1 := fun h => hsu1_e.2 (Multiset.mem_coe.mp (by
          rw [hedge]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr h))))))
        obtain ⟨y, Q1, hQ1, hQ1h, hQ1l, hys, hyu1, hu1_not_Q1, hQ1_sub, hyv_e, hP1_eq⟩ :=
          path_drop_last_edge hP1 hP1h hP1l hsu1_notP1
        have hQ1_P2_disj : ∀ z, z ∈ Q1.reverse → z ∉ P2.reverse := by
          intro z hz1 hz2
          rw [List.mem_reverse] at hz1 hz2
          have hzP1 := hQ1_sub z hz1
          exact hzP1.2 (h12int z hzP1.1 hz2)
        have hPath1 : IsLPath G (Q1.reverse ++ P2.reverse) := by
          refine isLPath_append_disjoint (isLPath_reverse hQ1) (isLPath_reverse hP2) hQ1_P2_disj ?_
          intro hpne hqne
          have h1 : Q1.reverse.getLast hpne = s := Option.some.inj (by
            rw [← List.getLast?_eq_some_getLast hpne, List.getLast?_reverse, hQ1h])
          have h2 : P2.reverse.head hqne = u2 := Option.some.inj (by
            rw [← List.head?_eq_some_head hqne, List.head?_reverse, hP2l])
          rw [h1, h2]; exact hsu2_e.1
        have hu1_not_P3 : u1 ∉ P3.reverse := by
          intro h; rw [List.mem_reverse] at h
          have : u1 ∈ P1 := List.mem_of_getLast? hP1l
          have hsu1 : u1 = s := h13int u1 this h
          rcases huord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hs1 hsu1.symm
          · exact hs2 hsu1.symm
        have hy_not_P3 : y ∉ P3.reverse := by
          intro h; rw [List.mem_reverse] at h
          exact hys (h13int y (hQ1_sub y (List.mem_of_getLast? hQ1l)).1 h)
        have hu1P3 : IsLPath G (u1 :: P3.reverse) := by
          refine isLPath_cons_of_not_mem (isLPath_reverse hP3) hu1_not_P3 ?_
          intro hne
          have h1 : P3.reverse.head hne = s := Option.some.inj (by
            rw [← List.head?_eq_some_head hne, List.head?_reverse, hP3l])
          rw [h1, Sym2.eq_swap]; exact hsu1_e.1
        have hPath2 : IsLPath G (y :: u1 :: P3.reverse) := by
          refine isLPath_cons_of_not_mem hu1P3 (by simp [hyu1, hy_not_P3]) ?_
          intro _; simp [hyv_e]
        refine ⟨[Q1.reverse ++ P2.reverse, y :: u1 :: P3.reverse], rfl, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
        · have hQ1_ne : Q1.reverse ≠ [] := isLPath_reverse_ne_nil hQ1
          have hP2_ne : P2.reverse ≠ [] := isLPath_reverse_ne_nil hP2
          have hP3_ne : P3.reverse ≠ [] := isLPath_reverse_ne_nil hP3
          have hpe1 : pathEdges (Q1.reverse ++ P2.reverse) =
              pathEdges Q1.reverse ++ [s(s, u2)] ++ pathEdges P2.reverse := by
            rw [pathEdges_append_ne_nil _ _ hQ1_ne hP2_ne]
            have h1 : Q1.reverse.getLast hQ1_ne = s := Option.some.inj (by
              rw [← List.getLast?_eq_some_getLast hQ1_ne, List.getLast?_reverse, hQ1h])
            have h2 : P2.reverse.head hP2_ne = u2 := Option.some.inj (by
              rw [← List.head?_eq_some_head hP2_ne, List.head?_reverse, hP2l])
            rw [h1, h2]
          have hpe2 : pathEdges (y :: u1 :: P3.reverse) =
              s(y, u1) :: s(u1, s) :: pathEdges P3.reverse := by
            rw [pathEdges_cons_ne_nil y _ (List.cons_ne_nil _ _),
              pathEdges_cons_ne_nil u1 _ hP3_ne]
            have h1 : P3.reverse.head hP3_ne = s := Option.some.inj (by
              rw [← List.head?_eq_some_head hP3_ne, List.head?_reverse, hP3l])
            simp [h1]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hpe1, hpe2,
            ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_singleton]
          rw [Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm Q1),
            Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm P2),
            Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm P3),
            Sym2.eq_swap (a := u1) (b := s), hedge, hP1_eq]
          rcases huord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · simp only [← Multiset.singleton_add]; ac_rfl
      by_cases h1 : a1 = a2
      · subst a2
        have hbb : b1 ≠ b2 := fun h => hne12 (by rw [h])
        exact hcase_shared a1 b1 b2 ha1 hb1 hb2 hab1 hab2 hbb he1 he2 hn1 hn2
      by_cases h2 : a1 = b2
      · subst b2
        have hba : b1 ≠ a2 := fun h => hne12 (by rw [h, Sym2.eq_swap])
        simpa [Sym2.eq_swap (a := a1) (b := a2)] using
          hcase_shared a1 b1 a2 ha1 hb1 ha2 hab1 hab2.symm hba he1 (by rwa [Sym2.eq_swap])
            hn1 (by rwa [Sym2.eq_swap])
      by_cases h3 : b1 = a2
      · subst a2
        have hab' : a1 ≠ b2 := fun h => hne12 (by rw [h, Sym2.eq_swap])
        simpa [Sym2.eq_swap (a := a1) (b := b1)] using
          hcase_shared b1 a1 b2 hb1 ha1 hb2 hab1.symm hab2 hab' (by rwa [Sym2.eq_swap]) he2
            (by rwa [Sym2.eq_swap]) hn2
      by_cases h4 : b1 = b2
      · subst b2
        have haa : a1 ≠ a2 := h1
        simpa [Sym2.eq_swap (a := a1) (b := b1), Sym2.eq_swap (a := a2) (b := b1)] using
          hcase_shared b1 a1 a2 hb1 ha1 ha2 hab1.symm hab2.symm haa
            (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
            (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
      obtain ⟨A, B, hA, hB, hAh, hAl, hBh, hBl, hcov, hAB, hedge⟩ :=
        cycle_split_two_arcs hc ha1 hb1 hab1
      have ha2_in : a2 ∈ A ∨ a2 ∈ B := (hcov a2).mpr ha2
      have hb2_in : b2 ∈ A ∨ b2 ∈ B := (hcov b2).mpr hb2
      have hcross : ∀ (u2 v2 : V), u2 ∈ A → v2 ∈ B →
          u2 ≠ a1 → u2 ≠ b1 → v2 ≠ a1 → v2 ≠ b1 →
          s(u2, v2) = s(a2, b2) →
          ∃ P : List (List V), P.length = 2 ∧ (∀ p ∈ P, IsLPath G p) ∧
            ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
              (cycleEdges c : Multiset (Sym2 V)) + {s(a1, b1)} + {s(a2, b2)} := by
        intro u2 v2 hu2A hv2B hu2a hu2b hv2a hv2b huv_eq
        obtain ⟨P1, P2, hP1, hP2, hP1h, hP1l, hP2h, hP2l, hP12cov, hP12int, hP12e⟩ :=
          path_split_at hA hu2A (by rw [hAh]; simp [hu2a.symm]) (by rw [hAl]; simp [hu2b.symm])
        obtain ⟨P3, P4, hP3, hP4, hP3h, hP3l, hP4h, hP4l, hP34cov, hP34int, hP34e⟩ :=
          path_split_at hB hv2B (by rw [hBh]; simp [hv2b.symm]) (by rw [hBl]; simp [hv2a.symm])
        have hP13_disj : ∀ z, z ∈ P1.reverse → z ∉ P3 := by
          intro z hz1 hz3
          rw [List.mem_reverse] at hz1
          rcases hAB z ((hP12cov z).mp (Or.inl hz1)) ((hP34cov z).mp (Or.inl hz3)) with hza | hzb
          · subst z
            have : a1 ∈ P4 := List.mem_of_getLast? (hP4l.trans hBl)
            exact hv2a (hP34int a1 hz3 this).symm
          · subst z
            have : b1 ∈ P2 := List.mem_of_getLast? (hP2l.trans hAl)
            exact hu2b (hP12int b1 hz1 this).symm
        have hP24_disj : ∀ z, z ∈ P2.reverse → z ∉ P4 := by
          intro z hz2 hz4
          rw [List.mem_reverse] at hz2
          rcases hAB z ((hP12cov z).mp (Or.inr hz2)) ((hP34cov z).mp (Or.inr hz4)) with hza | hzb
          · subst z
            have : a1 ∈ P1 := List.mem_of_head? (hP1h.trans hAh)
            exact hu2a (hP12int a1 this hz2).symm
          · subst z
            have : b1 ∈ P3 := List.mem_of_head? (hP3h.trans hBh)
            exact hv2b (hP34int b1 this hz4).symm
        have hPath1 : IsLPath G (P1.reverse ++ P3) := by
          refine isLPath_append_disjoint (isLPath_reverse hP1) hP3 hP13_disj ?_
          intro hpne hqne
          have h1 : P1.reverse.getLast hpne = a1 := Option.some.inj (by
            rw [← List.getLast?_eq_some_getLast hpne, List.getLast?_reverse, hP1h, hAh])
          have h2 : P3.head hqne = b1 := Option.some.inj (by
            rw [← List.head?_eq_some_head hqne, hP3h, hBh])
          rw [h1, h2]; exact he1
        have hPath2 : IsLPath G (P2.reverse ++ P4) := by
          refine isLPath_append_disjoint (isLPath_reverse hP2) hP4 hP24_disj ?_
          intro hpne hqne
          have h1 : P2.reverse.getLast hpne = u2 := Option.some.inj (by
            rw [← List.getLast?_eq_some_getLast hpne, List.getLast?_reverse, hP2h])
          have h2 : P4.head hqne = v2 := Option.some.inj (by
            rw [← List.head?_eq_some_head hqne, hP4h])
          rw [h1, h2, huv_eq]; exact he2
        refine ⟨[P1.reverse ++ P3, P2.reverse ++ P4], rfl, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
        · have h1ne : P1.reverse ≠ [] := isLPath_reverse_ne_nil hP1
          have h2ne : P2.reverse ≠ [] := isLPath_reverse_ne_nil hP2
          have h3ne : P3 ≠ [] := isLPath_ne_nil hP3
          have h4ne : P4 ≠ [] := isLPath_ne_nil hP4
          have hpe1 : pathEdges (P1.reverse ++ P3) =
              pathEdges P1.reverse ++ [s(a1, b1)] ++ pathEdges P3 := by
            rw [pathEdges_append_ne_nil _ _ h1ne h3ne]
            have h1 : P1.reverse.getLast h1ne = a1 := Option.some.inj (by
              rw [← List.getLast?_eq_some_getLast h1ne, List.getLast?_reverse, hP1h, hAh])
            have h2 : P3.head h3ne = b1 := Option.some.inj (by
              rw [← List.head?_eq_some_head h3ne, hP3h, hBh])
            rw [h1, h2]
          have hpe2 : pathEdges (P2.reverse ++ P4) =
              pathEdges P2.reverse ++ [s(a2, b2)] ++ pathEdges P4 := by
            rw [pathEdges_append_ne_nil _ _ h2ne h4ne]
            have h1 : P2.reverse.getLast h2ne = u2 := Option.some.inj (by
              rw [← List.getLast?_eq_some_getLast h2ne, List.getLast?_reverse, hP2h])
            have h2 : P4.head h4ne = v2 := Option.some.inj (by
              rw [← List.head?_eq_some_head h4ne, hP4h])
            rw [h1, h2, huv_eq]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hpe1, hpe2,
            ← Multiset.coe_add, Multiset.coe_singleton]
          rw [Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm P1),
            Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm P2), hedge, hP12e, hP34e]
          ac_rfl
      have hnoncross : ∀ (p0 p1 : V) (Q R : List V),
          IsLPath G Q → IsLPath G R →
          Q.head? = some p0 → Q.getLast? = some p1 →
          R.head? = some p1 → R.getLast? = some p0 →
          (∀ z, z ∈ Q → z ∈ R → z = p0 ∨ z = p1) →
          s(p0, p1) = s(a1, b1) →
          a2 ∈ Q → b2 ∈ Q → a2 ≠ p0 → a2 ≠ p1 → b2 ≠ p0 → b2 ≠ p1 →
          ((cycleEdges c : Multiset (Sym2 V)) =
            (pathEdges Q : Multiset (Sym2 V)) + (pathEdges R : Multiset (Sym2 V))) →
          ∃ P : List (List V), P.length = 2 ∧ (∀ p ∈ P, IsLPath G p) ∧
            ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
              (cycleEdges c : Multiset (Sym2 V)) + {s(a1, b1)} + {s(a2, b2)} := by
        intro p0 p1 Q R hQ hR hQh hQl hRh hRl hQR hp01 ha2Q hb2Q ha20 ha21 hb20 hb21 hce_QR
        obtain ⟨Q1, Q2, hQ1, hQ2, hQ1h, hQ1l, hQ2h, hQ2l, hQ12cov, hQ12int, hQ12e⟩ :=
          path_split_at hQ ha2Q (by rw [hQh]; simp [ha20.symm]) (by rw [hQl]; simp [ha21.symm])
        have h3split : ∃ (u2 v2 : V) (M1 M2 M3 : List V),
            s(u2, v2) = s(a2, b2) ∧
            IsLPath G M1 ∧ IsLPath G M2 ∧ IsLPath G M3 ∧
            M1.head? = some p0 ∧ M1.getLast? = some u2 ∧
            M2.head? = some u2 ∧ M2.getLast? = some v2 ∧
            M3.head? = some v2 ∧ M3.getLast? = some p1 ∧
            (∀ z, z ∈ M1 → z ∈ Q) ∧ (∀ z, z ∈ M2 → z ∈ Q) ∧ (∀ z, z ∈ M3 → z ∈ Q) ∧
            (∀ z, z ∈ M1 → z ∈ M2 → z = u2) ∧
            (∀ z, z ∈ M2 → z ∈ M3 → z = v2) ∧
            (∀ z, z ∈ M1 → z ∈ M3 → False) ∧
            u2 ≠ p0 ∧ u2 ≠ p1 ∧ v2 ≠ p0 ∧ v2 ≠ p1 ∧ u2 ≠ v2 ∧
            ((pathEdges Q : Multiset (Sym2 V)) =
              (pathEdges M1 : Multiset (Sym2 V)) + (pathEdges M2 : Multiset (Sym2 V)) +
                (pathEdges M3 : Multiset (Sym2 V))) := by
          rcases (hQ12cov b2).mpr hb2Q with hb2Q1 | hb2Q2
          · obtain ⟨M1, M2, hM1, hM2, hM1h, hM1l, hM2h, hM2l, hM12cov, hM12int, hM12e⟩ :=
              path_split_at hQ1 hb2Q1 (by rw [hQ1h, hQh]; simp [hb20.symm]) (by rw [hQ1l]; simp [hab2])
            refine ⟨b2, a2, M1, M2, Q2, Sym2.eq_swap, hM1, hM2, hQ2,
              hM1h.trans (hQ1h.trans hQh), hM1l, hM2h, hM2l.trans hQ1l, hQ2h, hQ2l.trans hQl,
              fun z hz => (hQ12cov z).mp (Or.inl ((hM12cov z).mp (Or.inl hz))),
              fun z hz => (hQ12cov z).mp (Or.inl ((hM12cov z).mp (Or.inr hz))),
              fun z hz => (hQ12cov z).mp (Or.inr hz),
              hM12int,
              fun z hz2 hz3 => hQ12int z ((hM12cov z).mp (Or.inr hz2)) hz3,
              fun z hz1 hz3 => by
                have hza2 : z = a2 := hQ12int z ((hM12cov z).mp (Or.inl hz1)) hz3
                subst z
                have ha2M2 : a2 ∈ M2 := List.mem_of_getLast? (hM2l.trans hQ1l)
                exact hab2 (hM12int a2 hz1 ha2M2),
              hb20, hb21, ha20, ha21, hab2.symm, by rw [hQ12e, hM12e]⟩
          · obtain ⟨M2, M3, hM2, hM3, hM2h, hM2l, hM3h, hM3l, hM23cov, hM23int, hM23e⟩ :=
              path_split_at hQ2 hb2Q2 (by rw [hQ2h]; simp [hab2]) (by rw [hQ2l, hQl]; simp [hb21.symm])
            refine ⟨a2, b2, Q1, M2, M3, rfl, hQ1, hM2, hM3,
              hQ1h.trans hQh, hQ1l, hM2h.trans hQ2h, hM2l, hM3h, hM3l.trans (hQ2l.trans hQl),
              fun z hz => (hQ12cov z).mp (Or.inl hz),
              fun z hz => (hQ12cov z).mp (Or.inr ((hM23cov z).mp (Or.inl hz))),
              fun z hz => (hQ12cov z).mp (Or.inr ((hM23cov z).mp (Or.inr hz))),
              fun z hz1 hz2 => hQ12int z hz1 ((hM23cov z).mp (Or.inl hz2)),
              hM23int,
              fun z hz1 hz3 => by
                have hza2 : z = a2 := hQ12int z hz1 ((hM23cov z).mp (Or.inr hz3))
                subst z
                have ha2M2 : a2 ∈ M2 := List.mem_of_head? (hM2h.trans hQ2h)
                exact hab2 (hM23int a2 ha2M2 hz3),
              ha20, ha21, hb20, hb21, hab2, by rw [hQ12e, hM23e, add_assoc]⟩
        obtain ⟨u2, v2, M1, M2, M3, huv_eq, hM1, hM2, hM3, hM1h, hM1l, hM2h, hM2l, hM3h, hM3l,
          hM1Q, hM2Q, hM3Q, hM12int, hM23int, hM13disj, hu20, hu21, hv20, hv21, huv_ne, hQe⟩ := h3split
        obtain ⟨hM12, hM12_e⟩ := isLPath_append_shared hM1 hM2 hM1l hM2h hM12int
        have hp1_not_M12 : p1 ∉ M1 ++ M2.tail := by
          rw [List.mem_append]; rintro (h1 | h2)
          · exact hM13disj p1 h1 (List.mem_of_getLast? hM3l)
          · have hp1M2 : p1 ∈ M2 := List.mem_of_mem_tail h2
            exact hv21 (hM23int p1 hp1M2 (List.mem_of_getLast? hM3l)).symm
        have hPath1 : IsLPath G (p1 :: (M1 ++ M2.tail)) := by
          refine isLPath_cons_of_not_mem hM12 hp1_not_M12 ?_
          intro hne
          have hM1ne : M1 ≠ [] := isLPath_ne_nil hM1
          have h1 : (M1 ++ M2.tail).head hne = p0 := by
            rw [List.head_append_of_ne_nil hM1ne]
            exact Option.some.inj (by rw [← List.head?_eq_some_head hM1ne, hM1h])
          rw [h1, Sym2.eq_swap, hp01]; exact he1
        have hM3R_int : ∀ z, z ∈ M3 → z ∈ R → z = p1 := by
          intro z hz3 hzR
          rcases hQR z (hM3Q z hz3) hzR with hz0 | hz1
          · subst z; exact absurd (hM13disj p0 (List.mem_of_head? hM1h) hz3) id
          · exact hz1
        obtain ⟨hM3R, hM3R_e⟩ := isLPath_append_shared hM3 hR hM3l hRh hM3R_int
        have hu2_not_M3R : u2 ∉ M3 ++ R.tail := by
          rw [List.mem_append]; rintro (h1 | h2)
          · exact hM13disj u2 (List.mem_of_getLast? hM1l) h1
          · rcases hQR u2 (hM1Q u2 (List.mem_of_getLast? hM1l)) (List.mem_of_mem_tail h2) with h | h
            · exact hu20 h
            · exact hu21 h
        have hPath2 : IsLPath G (u2 :: (M3 ++ R.tail)) := by
          refine isLPath_cons_of_not_mem hM3R hu2_not_M3R ?_
          intro hne
          have hM3ne : M3 ≠ [] := isLPath_ne_nil hM3
          have h1 : (M3 ++ R.tail).head hne = v2 := by
            rw [List.head_append_of_ne_nil hM3ne]
            exact Option.some.inj (by rw [← List.head?_eq_some_head hM3ne, hM3h])
          rw [h1, huv_eq]; exact he2
        refine ⟨[p1 :: (M1 ++ M2.tail), u2 :: (M3 ++ R.tail)], rfl, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
        · have h1ne : M1 ++ M2.tail ≠ [] := isLPath_ne_nil hM12
          have h2ne : M3 ++ R.tail ≠ [] := isLPath_ne_nil hM3R
          have hM1ne : M1 ≠ [] := isLPath_ne_nil hM1
          have hM3ne : M3 ≠ [] := isLPath_ne_nil hM3
          have hhead1 : (M1 ++ M2.tail).head h1ne = p0 := by
            rw [List.head_append_of_ne_nil hM1ne]
            exact Option.some.inj (by rw [← List.head?_eq_some_head hM1ne, hM1h])
          have hhead2 : (M3 ++ R.tail).head h2ne = v2 := by
            rw [List.head_append_of_ne_nil hM3ne]
            exact Option.some.inj (by rw [← List.head?_eq_some_head hM3ne, hM3h])
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            pathEdges_cons_ne_nil p1 _ h1ne, pathEdges_cons_ne_nil u2 _ h2ne,
            hhead1, hhead2, ← Multiset.coe_add, ← Multiset.cons_coe]
          rw [hM12_e, hM3R_e, Sym2.eq_swap (a := p1) (b := p0), hp01, huv_eq, hce_QR, hQe]
          simp only [← Multiset.singleton_add]
          ac_rfl
      rcases ha2_in with ha2A | ha2B <;> rcases hb2_in with hb2A | hb2B
      · exact hnoncross a1 b1 A B hA hB hAh hAl hBh hBl hAB rfl ha2A hb2A (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4) hedge
      · exact hcross a2 b2 ha2A hb2B (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4) rfl
      · exact hcross b2 a2 hb2A ha2B (Ne.symm h2) (Ne.symm h4) (Ne.symm h1) (Ne.symm h3) Sym2.eq_swap
      · exact hnoncross b1 a1 B A hB hA hBh hBl hAh hAl (fun z h1' h2' => (hAB z h2' h1').symm)
          Sym2.eq_swap ha2B hb2B (Ne.symm h3) (Ne.symm h1) (Ne.symm h4) (Ne.symm h2) (by rw [hedge, add_comm])
    · -- Case 1B: b1 ∈ c, b2 ∉ c
      obtain ⟨P, hPlen, hPval, hPedges⟩ := cycle_plus_two_edges_1B hc ha2 hb2 ha1 hb1 he2 he1 hn1 hab1
      exact ⟨P, hPlen, hPval, by rw [hPedges]; ac_rfl⟩
  · by_cases hb2 : b2 ∈ c
    · -- Case 1B: b1 ∉ c, b2 ∈ c
      exact cycle_plus_two_edges_1B hc ha1 hb1 ha2 hb2 he1 he2 hn2 hab2
    · -- Case 1A: b1 ∉ c AND b2 ∉ c
      by_cases ha12 : a1 = a2
      · subst a2
        obtain ⟨c1, hc1, hperm1, hedge1, hhead1⟩ := cycle_rotate_to_head hc ha1
        rcases c1 with _ | ⟨u, _ | ⟨x, r⟩⟩
        · simp at hhead1
        · exfalso; have := hc1.1; simp at this
        · simp only [List.head?_cons, Option.some.injEq] at hhead1
          subst u
          let Q : List V := (x :: r) ++ [a1]
          have hQ_nod : Q.Nodup := by
            have : Q = (a1 :: x :: r).rotate 1 := by simp [Q, List.rotate_cons_succ, List.rotate_zero]
            rw [this]; exact List.nodup_rotate.mpr hc1.2.1
          have hQ_pe : pathEdges Q = pathEdges (x :: r) ++ [s((x :: r).getLast (by simp), a1)] :=
            pathEdges_snoc (x :: r) (by simp) a1
          have hce1 : (cycleEdges (a1 :: x :: r) : Multiset (Sym2 V)) =
              {s(a1, x)} + (pathEdges Q : Multiset (Sym2 V)) := by
            rw [cycleEdges_cons_cons, pathEdges_cons_cons, hQ_pe,
              List.getLast_cons (List.cons_ne_nil x r)]
            simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_singleton,
              ← Multiset.singleton_add]
            ac_rfl
          have hQ_path : IsLPath G Q := by
            refine ⟨by simp [Q], hQ_nod, fun e he => hc1.2.2 e ?_⟩
            have : e ∈ (cycleEdges (a1 :: x :: r) : Multiset (Sym2 V)) := by
              rw [hce1]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr he))
            exact Multiset.mem_coe.mp this
          have hb1_not_Q : b1 ∉ Q.reverse := by
            intro h; rw [List.mem_reverse] at h
            have : b1 ∈ a1 :: x :: r := by
              have hq : Q = (a1 :: x :: r).rotate 1 := by simp [Q, List.rotate_cons_succ, List.rotate_zero]
              rw [hq] at h; exact List.mem_rotate.mp h
            exact hb1 (hperm1.subset this)
          have hPath1 : IsLPath G (b1 :: Q.reverse) := by
            refine isLPath_cons_of_not_mem (isLPath_reverse hQ_path) hb1_not_Q ?_
            intro hne
            have h1 : Q.reverse.head hne = a1 := by simp [Q]
            rw [h1, Sym2.eq_swap]; exact he1
          have hx_in_c : x ∈ c := hperm1.subset (by simp)
          have hb2_ne_x : b2 ≠ x := fun h => hb2 (h ▸ hx_in_c)
          have ha1_ne_x : a1 ≠ x := fun h => (List.nodup_cons.mp hc1.2.1).1 (h ▸ List.mem_cons_self)
          have hPath2 : IsLPath G [b2, a1, x] := by
            refine ⟨by simp, by simp [hab2.symm, hb2_ne_x, ha1_ne_x], fun e he => ?_⟩
            simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · rw [Sym2.eq_swap]; exact he2
            · exact hc1.2.2 _ (by simp [cycleEdges, pathEdges])
          refine ⟨[b1 :: Q.reverse, [b2, a1, x]], rfl, ?_, ?_⟩
          · intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> assumption
          · have hQne : Q.reverse ≠ [] := by simp [Q]
            have hQhead : Q.reverse.head hQne = a1 := by simp [Q]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              pathEdges_cons_ne_nil b1 _ hQne, hQhead, pathEdges,
              ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil]
            rw [Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm Q),
              ← Multiset.coe_eq_coe.mpr hedge1, hce1,
              Sym2.eq_swap (a := b1) (b := a1), Sym2.eq_swap (a := b2) (b := a1)]
            simp only [← Multiset.singleton_add, add_zero]
            ac_rfl
      · obtain ⟨A, B, hA, hB, hAh, hAl, hBh, hBl, hcov, _, hedge⟩ :=
          cycle_split_two_arcs hc ha1 ha2 ha12
        have hb1_not_A : b1 ∉ A := fun h => hb1 ((hcov b1).mp (Or.inl h))
        have hb2_not_A : b2 ∉ A := fun h => hb2 ((hcov b2).mp (Or.inl h))
        have hb2_not_B : b2 ∉ B := fun h => hb2 ((hcov b2).mp (Or.inr h))
        by_cases hb12 : b1 = b2
        · subst b2
          have hPath1 : IsLPath G (b1 :: A) := by
            refine isLPath_cons_of_not_mem hA hb1_not_A ?_
            intro hne
            have h1 : A.head hne = a1 := Option.some.inj (by rw [← List.head?_eq_some_head hne, hAh])
            rw [h1, Sym2.eq_swap]; exact he1
          have hPath2 : IsLPath G (b1 :: B) := by
            refine isLPath_cons_of_not_mem hB hb2_not_B ?_
            intro hne
            have h1 : B.head hne = a2 := Option.some.inj (by rw [← List.head?_eq_some_head hne, hBh])
            rw [h1, Sym2.eq_swap]; exact he2
          refine ⟨[b1 :: A, b1 :: B], rfl, ?_, ?_⟩
          · intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> assumption
          · have hAne : A ≠ [] := isLPath_ne_nil hA
            have hBne : B ≠ [] := isLPath_ne_nil hB
            have hhA : A.head hAne = a1 := Option.some.inj (by rw [← List.head?_eq_some_head hAne, hAh])
            have hhB : B.head hBne = a2 := Option.some.inj (by rw [← List.head?_eq_some_head hBne, hBh])
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              pathEdges_cons_ne_nil b1 A hAne, pathEdges_cons_ne_nil b1 B hBne,
              hhA, hhB, ← Multiset.coe_add, ← Multiset.cons_coe]
            rw [Sym2.eq_swap (a := b1) (b := a1), Sym2.eq_swap (a := b1) (b := a2), hedge]
            simp only [← Multiset.singleton_add]
            ac_rfl
        · have hA_snoc : IsLPath G (A ++ [b2]) := by
            refine isLPath_snoc_of_not_mem hA hb2_not_A ?_
            intro hne
            have h1 : A.getLast hne = a2 := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne, hAl])
            rw [h1]; exact he2
          have hPath1 : IsLPath G (b1 :: (A ++ [b2])) := by
            refine isLPath_cons_of_not_mem hA_snoc (by simp [hb1_not_A, hb12]) ?_
            intro hne
            have hAne : A ≠ [] := isLPath_ne_nil hA
            have h1 : (A ++ [b2]).head hne = a1 := by
              rw [List.head_append_of_ne_nil hAne]
              exact Option.some.inj (by rw [← List.head?_eq_some_head hAne, hAh])
            rw [h1, Sym2.eq_swap]; exact he1
          refine ⟨[b1 :: (A ++ [b2]), B], rfl, ?_, ?_⟩
          · intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> assumption
          · have hAne : A ≠ [] := isLPath_ne_nil hA
            have h1ne : A ++ [b2] ≠ [] := by simp
            have hh1 : (A ++ [b2]).head h1ne = a1 := by
              rw [List.head_append_of_ne_nil hAne]
              exact Option.some.inj (by rw [← List.head?_eq_some_head hAne, hAh])
            have hlA : A.getLast hAne = a2 := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hAne, hAl])
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              pathEdges_cons_ne_nil b1 _ h1ne, hh1, pathEdges_snoc A hAne b2, hlA,
              ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_singleton]
            rw [Sym2.eq_swap (a := b1) (b := a1), hedge]
            simp only [← Multiset.singleton_add]
            ac_rfl

/-- 3 edge-disjoint cycles with c1 meeting both c0 and c2 decompose into 4 paths. -/
lemma three_cycles_star_to_four_paths [Fintype V] {G : SimpleGraph V} {c0 c1 c2 : List V}
    (hc0 : IsLCycle G c0) (hc1 : IsLCycle G c1) (hc2 : IsLCycle G c2)
    (hd01 : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c1)
    (hd02 : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c2)
    (hd12 : ∀ e, e ∈ cycleEdges c1 → e ∉ cycleEdges c2)
    {a0 a2 : V} (ha0_0 : a0 ∈ c0) (ha0_1 : a0 ∈ c1) (ha2_2 : a2 ∈ c2) (ha2_1 : a2 ∈ c1) :
    ∃ P : List (List V), P.length = 4 ∧ (∀ p ∈ P, IsLPath G p) ∧
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges c1 : Multiset (Sym2 V)) +
          (cycleEdges c2 : Multiset (Sym2 V)) := by
  have hnb0 : (cycNbrs c0 a0).Nonempty := Finset.card_pos.mp (by rw [cycNbrs_card_eq_two hc0 ha0_0]; omega)
  have hnb2 : (cycNbrs c2 a2).Nonempty := Finset.card_pos.mp (by rw [cycNbrs_card_eq_two hc2 ha2_2]; omega)
  obtain ⟨b0, hb0⟩ := hnb0
  obtain ⟨b2, hb2⟩ := hnb2
  rw [mem_cycNbrs] at hb0 hb2
  obtain ⟨P0, hP0, _, _, _, hP0e⟩ := cycle_open_at_edge hc0 hb0
  obtain ⟨P2, hP2, _, _, _, hP2e⟩ := cycle_open_at_edge hc2 hb2
  have hne02 : s(a0, b0) ≠ s(a2, b2) := fun h => hd02 _ hb0 (h ▸ hb2)
  have hn01 : s(a0, b0) ∉ cycleEdges c1 := hd01 _ hb0
  have hn21 : s(a2, b2) ∉ cycleEdges c1 := fun h => hd12 _ h hb2
  obtain ⟨Q, hQlen, hQval, hQe⟩ :=
    cycle_plus_two_edges_to_two_paths hc1 ha0_1 ha2_1 (hc0.2.2 _ hb0) (hc2.2.2 _ hb2) hne02 hn01 hn21
  refine ⟨P0 :: P2 :: Q, by simp [hQlen], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hpQ
    · exact hP0
    · exact hP2
    · exact hQval p hpQ
  · simp only [List.flatMap_cons, ← Multiset.coe_add]
    rw [hQe, hP0e, hP2e]
    ac_rfl

end GallaiR3H1R1H1


namespace GallaiR3H1R1H1

open GallaiLovaszR2H2R1H1
open scoped Sym2 Classical

variable {V : Type}

/-! ### Section 4: Four-cycle constructive lemmas (rainbow4, L6a, L6b) and exhaustion -/

lemma rainbow2_to_five_paths [Fintype V] {G : SimpleGraph V} {ca cb cc cd : List V}
    (ha : IsLCycle G ca) (hb : IsLCycle G cb) (hc : IsLCycle G cc) (hd : IsLCycle G cd)
    (hab : ∀ e, e ∈ cycleEdges ca → e ∉ cycleEdges cb)
    (hac : ∀ e, e ∈ cycleEdges ca → e ∉ cycleEdges cc)
    (had : ∀ e, e ∈ cycleEdges ca → e ∉ cycleEdges cd)
    (hbc : ∀ e, e ∈ cycleEdges cb → e ∉ cycleEdges cc)
    (hbd : ∀ e, e ∈ cycleEdges cb → e ∉ cycleEdges cd)
    (hcd : ∀ e, e ∈ cycleEdges cc → e ∉ cycleEdges cd)
    {v1 v2 v3 : V} (hv1a : v1 ∈ ca) (hv3d : v3 ∈ cd)
    (he_b : s(v1, v2) ∈ cycleEdges cb) (he_c : s(v2, v3) ∈ cycleEdges cc) :
    ∃ P : List (List V), P.length = 5 ∧ (∀ p ∈ P, IsLPath G p) ∧
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges ca : Multiset (Sym2 V)) + (cycleEdges cb : Multiset (Sym2 V)) +
          (cycleEdges cc : Multiset (Sym2 V)) + (cycleEdges cd : Multiset (Sym2 V)) := by
  have hv12 : v1 ≠ v2 := fun h =>
    G.not_isDiag_of_mem_edgeSet (hb.2.2 _ he_b) (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hv23 : v2 ≠ v3 := fun h =>
    G.not_isDiag_of_mem_edgeSet (hc.2.2 _ he_c) (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hv13 : v1 ≠ v3 := fun h => hbc _ he_b (by rw [h, Sym2.eq_swap]; exact he_c)
  -- Find v0 ∈ cycNbrs ca v1 and v4 ∈ cycNbrs cd v3 making [v0, v1, v2, v3, v4] Nodup
  obtain ⟨x1, x2, hx12, hNa⟩ := Finset.card_eq_two.mp (cycNbrs_card_eq_two ha hv1a)
  obtain ⟨y1, y2, hy12, hNd⟩ := Finset.card_eq_two.mp (cycNbrs_card_eq_two hd hv3d)
  have hx_mem : ∀ x, x ∈ ({x1, x2} : Finset V) → x ≠ v1 ∧ x ≠ v2 := by
    intro x hx
    have hxn : x ∈ cycNbrs ca v1 := hNa ▸ hx
    refine ⟨fun h => not_mem_cycNbrs_self ha v1 (h ▸ hxn), fun h => ?_⟩
    rw [h, mem_cycNbrs] at hxn
    exact hab _ hxn he_b
  have hy_mem : ∀ y, y ∈ ({y1, y2} : Finset V) → y ≠ v3 ∧ y ≠ v2 := by
    intro y hy
    have hyn : y ∈ cycNbrs cd v3 := hNd ▸ hy
    refine ⟨fun h => not_mem_cycNbrs_self hd v3 (h ▸ hyn), fun h => ?_⟩
    rw [h, mem_cycNbrs, Sym2.eq_swap] at hyn
    exact hcd _ he_c hyn
  have hnot_both : ¬ (v3 ∈ cycNbrs ca v1 ∧ v1 ∈ cycNbrs cd v3) := by
    rintro ⟨h1, h2⟩
    rw [mem_cycNbrs] at h1 h2
    rw [Sym2.eq_swap] at h2
    exact had _ h1 h2
  have hex_ends : ∃ v0 v4 : V,
      v0 ∈ cycNbrs ca v1 ∧ v4 ∈ cycNbrs cd v3 ∧
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧
      v4 ≠ v1 ∧ v4 ≠ v2 ∧ v4 ≠ v3 := by
    by_cases hv3_not_a : v3 ∉ cycNbrs ca v1
    · -- Pick v4 ∈ {y1, y2} with v4 ≠ v1, then v0 ∈ {x1, x2} with v0 ≠ v4
      have hv4_ex : ∃ v4 ∈ ({y1, y2} : Finset V), v4 ≠ v1 := by
        by_cases h : y1 = v1
        · exact ⟨y2, by simp, fun h2 => hy12 (h.trans h2.symm)⟩
        · exact ⟨y1, by simp, h⟩
      obtain ⟨v4, hv4S, hv41⟩ := hv4_ex
      have hv0_ex : ∃ v0 ∈ ({x1, x2} : Finset V), v0 ≠ v4 := by
        by_cases h : x1 = v4
        · exact ⟨x2, by simp, fun h2 => hx12 (h.trans h2.symm)⟩
        · exact ⟨x1, by simp, h⟩
      obtain ⟨v0, hv0S, hv04⟩ := hv0_ex
      have hv0N : v0 ∈ cycNbrs ca v1 := hNa ▸ hv0S
      have hv4N : v4 ∈ cycNbrs cd v3 := hNd ▸ hv4S
      exact ⟨v0, v4, hv0N, hv4N, (hx_mem v0 hv0S).1, (hx_mem v0 hv0S).2,
        fun h => hv3_not_a (h ▸ hv0N), hv04, hv41, (hy_mem v4 hv4S).2, (hy_mem v4 hv4S).1⟩
    · push Not at hv3_not_a
      have hv1_not_d : v1 ∉ cycNbrs cd v3 := fun h => hnot_both ⟨hv3_not_a, h⟩
      have hv0_ex : ∃ v0 ∈ ({x1, x2} : Finset V), v0 ≠ v3 := by
        by_cases h : x1 = v3
        · exact ⟨x2, by simp, fun h2 => hx12 (h.trans h2.symm)⟩
        · exact ⟨x1, by simp, h⟩
      obtain ⟨v0, hv0S, hv03⟩ := hv0_ex
      have hv4_ex : ∃ v4 ∈ ({y1, y2} : Finset V), v4 ≠ v0 := by
        by_cases h : y1 = v0
        · exact ⟨y2, by simp, fun h2 => hy12 (h.trans h2.symm)⟩
        · exact ⟨y1, by simp, h⟩
      obtain ⟨v4, hv4S, hv40⟩ := hv4_ex
      have hv0N : v0 ∈ cycNbrs ca v1 := hNa ▸ hv0S
      have hv4N : v4 ∈ cycNbrs cd v3 := hNd ▸ hv4S
      exact ⟨v0, v4, hv0N, hv4N, (hx_mem v0 hv0S).1, (hx_mem v0 hv0S).2,
        hv03, hv40.symm, fun h => hv1_not_d (h ▸ hv4N), (hy_mem v4 hv4S).2, (hy_mem v4 hv4S).1⟩
  obtain ⟨v0, v4, hv0N, hv4N, h01, h02, h03, h04, h41, h42, h43⟩ := hex_ends
  rw [mem_cycNbrs, Sym2.eq_swap] at hv0N
  rw [mem_cycNbrs] at hv4N
  obtain ⟨Pa, hPa, _, _, _, hPae⟩ := cycle_open_at_edge ha hv0N
  obtain ⟨Pb, hPb, _, _, _, hPbe⟩ := cycle_open_at_edge hb he_b
  obtain ⟨Pc, hPc, _, _, _, hPce⟩ := cycle_open_at_edge hc he_c
  obtain ⟨Pd, hPd, _, _, _, hPde⟩ := cycle_open_at_edge hd hv4N
  have hrain : IsLPath G [v0, v1, v2, v3, v4] := by
    refine ⟨by simp, by simp [h01, h02, h03, h04, hv12, hv13, h41.symm, hv23, h42.symm, h43.symm], fun e he => ?_⟩
    simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ha.2.2 _ hv0N
    · exact hb.2.2 _ he_b
    · exact hc.2.2 _ he_c
    · exact hd.2.2 _ hv4N
  refine ⟨[Pa, Pb, Pc, Pd, [v0, v1, v2, v3, v4]], rfl, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pathEdges,
      ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil]
    rw [hPae, hPbe, hPce, hPde]
    simp only [← Multiset.singleton_add, add_zero]
    ac_rfl

/-- L6a: disjoint ca, cb meeting c0 along a minimal arc A (u ∈ ca, v ∈ cb), with wa ∈ cycNbrs ca u outside c0. -/
lemma l6a_to_five_paths [Fintype V] {G : SimpleGraph V} {c0 ca cb cd : List V}
    (h0 : IsLCycle G c0) (ha : IsLCycle G ca) (hb : IsLCycle G cb) (hd : IsLCycle G cd)
    (hdisj_ab : ∀ x, x ∈ ca → x ∉ cb)
    {u v wa : V} {A B : List V}
    (hu : u ∈ ca) (hv : v ∈ cb)
    (hA : IsLPath G A) (hB : IsLPath G B)
    (hAh : A.head? = some u) (hAl : A.getLast? = some v)
    (hBh : B.head? = some u) (hBl : B.getLast? = some v)
    (hAB_cov : ∀ x, x ∈ A ∨ x ∈ B ↔ x ∈ c0)
    (hA_min_a : ∀ x, x ∈ A → x ∈ ca → x = u)
    (hA_min_b : ∀ x, x ∈ A → x ∈ cb → x = v)
    (hce0 : (cycleEdges c0 : Multiset (Sym2 V)) =
      (pathEdges A : Multiset (Sym2 V)) + (pathEdges B : Multiset (Sym2 V)))
    (hwa : wa ∈ cycNbrs ca u) (hwa0 : wa ∉ c0) :
    ∃ P : List (List V), P.length = 5 ∧ (∀ p ∈ P, IsLPath G p) ∧
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges ca : Multiset (Sym2 V)) +
          (cycleEdges cb : Multiset (Sym2 V)) + (cycleEdges cd : Multiset (Sym2 V)) := by
  have hwb_ex : (cycNbrs cb v).Nonempty := Finset.card_pos.mp (by rw [cycNbrs_card_eq_two hb hv]; omega)
  obtain ⟨wb, hwb⟩ := hwb_ex
  rw [mem_cycNbrs, Sym2.eq_swap] at hwa
  rw [mem_cycNbrs] at hwb
  obtain ⟨Pa, hPa, hPah, hPal, hPa_perm, hPae⟩ := cycle_open_at_edge ha hwa
  obtain ⟨Pb, hPb, hPbh, hPbl, hPb_perm, hPbe⟩ := cycle_open_at_edge hb hwb
  -- Path 1: (Pa ++ A.tail) ++ Pb.tail
  have hPaA_int : ∀ x, x ∈ Pa → x ∈ A → x = u := fun x hxPa hxA => hA_min_a x hxA (hPa_perm.subset hxPa)
  obtain ⟨hPaA, hPaA_e⟩ := isLPath_append_shared hPa hA hPal hAh hPaA_int
  have hPaA_last : (Pa ++ A.tail).getLast? = some v := by
    have hAtne : A.tail ≠ [] := by
      rcases hA_eq : A with _ | ⟨x, _ | ⟨y, r⟩⟩
      · exfalso; have := hA.1; simp [hA_eq] at this
      · exfalso; have := hA.1; simp [hA_eq] at this
      · simp
    rw [List.getLast?_append_of_ne_nil _ hAtne]
    rcases hA_eq : A with _ | ⟨x, _ | ⟨y, r⟩⟩
    · exfalso; have := hA.1; simp [hA_eq] at this
    · exfalso; have := hA.1; simp [hA_eq] at this
    · simpa [hA_eq, List.getLast?_cons_cons] using hAl
  have hPaA_Pb_int : ∀ x, x ∈ Pa ++ A.tail → x ∈ Pb → x = v := by
    intro x hx1 hxPb
    have hxcb : x ∈ cb := hPb_perm.subset hxPb
    rw [List.mem_append] at hx1
    rcases hx1 with hxPa | hxAt
    · exact absurd hxcb (hdisj_ab x (hPa_perm.subset hxPa))
    · exact hA_min_b x (List.mem_of_mem_tail hxAt) hxcb
  obtain ⟨hPath1, hPath1_e⟩ := isLPath_append_shared hPaA hPb hPaA_last hPbh hPaA_Pb_int
  -- Path 2: wa :: B
  have hwa_not_B : wa ∉ B := fun h => hwa0 ((hAB_cov wa).mp (Or.inr h))
  have hPath2 : IsLPath G (wa :: B) := by
    refine isLPath_cons_of_not_mem hB hwa_not_B ?_
    intro hne
    have h1 : B.head hne = u := Option.some.inj (by rw [← List.head?_eq_some_head hne, hBh])
    rw [h1]; exact ha.2.2 _ hwa
  -- Path 3: [v, wb]
  have hvwb : v ≠ wb := fun h =>
    G.not_isDiag_of_mem_edgeSet (hb.2.2 _ hwb) (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hPath3 : IsLPath G [v, wb] := by
    refine ⟨by simp, by simp [hvwb], fun e he => ?_⟩
    simp only [pathEdges, List.mem_singleton] at he
    subst he; exact hb.2.2 _ hwb
  -- Paths 4, 5: one_cycle_to_two_paths hd
  obtain ⟨Qd, hQd_len, hQd_val, hQd_e⟩ := one_cycle_to_two_paths hd
  refine ⟨((Pa ++ A.tail) ++ Pb.tail) :: (wa :: B) :: [v, wb] :: Qd, by simp [hQd_len], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hpQ
    · exact hPath1
    · exact hPath2
    · exact hPath3
    · exact hQd_val p hpQ
  · have hBne : B ≠ [] := isLPath_ne_nil hB
    have hBhead : B.head hBne = u := Option.some.inj (by rw [← List.head?_eq_some_head hBne, hBh])
    simp only [List.flatMap_cons, pathEdges_cons_ne_nil wa B hBne, hBhead, pathEdges,
      ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil]
    rw [hPath1_e, hPaA_e, hQd_e, hce0, hPae, hPbe]
    simp only [← Multiset.singleton_add, add_zero]
    ac_rfl

/-- L6b: disjoint ca, cb meeting c0 along minimal arc A (u ∈ ca, v ∈ cb), with B split as
    B1 (u..wb), B2 (wb..wa), B3 (wa..v) where wb ∈ cycNbrs cb v, wa ∈ cycNbrs ca u. -/
lemma l6b_to_five_paths [Fintype V] {G : SimpleGraph V} {c0 ca cb cd : List V}
    (ha : IsLCycle G ca) (hb : IsLCycle G cb) (hd : IsLCycle G cd)
    (hdisj_ab : ∀ x, x ∈ ca → x ∉ cb)
    {u v wa wb : V} {A B1 B2 B3 : List V}
    (hA : IsLPath G A) (hB1 : IsLPath G B1) (hB2 : IsLPath G B2) (hB3 : IsLPath G B3)
    (hAh : A.head? = some u) (hAl : A.getLast? = some v)
    (hB1h : B1.head? = some u) (hB1l : B1.getLast? = some wb)
    (hB2h : B2.head? = some wb) (hB2l : B2.getLast? = some wa)
    (hB3h : B3.head? = some wa) (hB3l : B3.getLast? = some v)
    (hB13_disj : ∀ x, x ∈ B1 → x ∉ B3)
    (hu_not_B2 : u ∉ B2)
    (hA_min_a : ∀ x, x ∈ A → x ∈ ca → x = u)
    (hA_min_b : ∀ x, x ∈ A → x ∈ cb → x = v)
    (hce0 : (cycleEdges c0 : Multiset (Sym2 V)) =
      (pathEdges A : Multiset (Sym2 V)) + (pathEdges B1 : Multiset (Sym2 V)) +
        (pathEdges B2 : Multiset (Sym2 V)) + (pathEdges B3 : Multiset (Sym2 V)))
    (hwa : wa ∈ cycNbrs ca u) (hwb : wb ∈ cycNbrs cb v) :
    ∃ P : List (List V), P.length = 5 ∧ (∀ p ∈ P, IsLPath G p) ∧
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges ca : Multiset (Sym2 V)) +
          (cycleEdges cb : Multiset (Sym2 V)) + (cycleEdges cd : Multiset (Sym2 V)) := by
  rw [mem_cycNbrs, Sym2.eq_swap] at hwa
  rw [mem_cycNbrs] at hwb
  obtain ⟨Pa, hPa, _, hPal, hPa_perm, hPae⟩ := cycle_open_at_edge ha hwa
  obtain ⟨Pb, hPb, hPbh, _, hPb_perm, hPbe⟩ := cycle_open_at_edge hb hwb
  -- Path 1: (Pa ++ A.tail) ++ Pb.tail
  have hPaA_int : ∀ x, x ∈ Pa → x ∈ A → x = u := fun x hxPa hxA => hA_min_a x hxA (hPa_perm.subset hxPa)
  obtain ⟨hPaA, hPaA_e⟩ := isLPath_append_shared hPa hA hPal hAh hPaA_int
  have hPaA_last : (Pa ++ A.tail).getLast? = some v := by
    rcases hA_eq : A with _ | ⟨x, _ | ⟨y, r⟩⟩
    · exfalso; have := hA.1; simp [hA_eq] at this
    · exfalso; have := hA.1; simp [hA_eq] at this
    · rw [List.getLast?_append_of_ne_nil _ (by simp)]
      simpa [hA_eq, List.getLast?_cons_cons] using hAl
  have hPaA_Pb_int : ∀ x, x ∈ Pa ++ A.tail → x ∈ Pb → x = v := by
    intro x hx1 hxPb
    have hxcb : x ∈ cb := hPb_perm.subset hxPb
    rw [List.mem_append] at hx1
    rcases hx1 with hxPa | hxAt
    · exact absurd hxcb (hdisj_ab x (hPa_perm.subset hxPa))
    · exact hA_min_b x (List.mem_of_mem_tail hxAt) hxcb
  obtain ⟨hPath1, hPath1_e⟩ := isLPath_append_shared hPaA hPb hPaA_last hPbh hPaA_Pb_int
  -- Path 2: B1 ++ B3.reverse (u..wb -> v..wa via s(wb, v))
  have hPath2 : IsLPath G (B1 ++ B3.reverse) := by
    refine isLPath_append_disjoint hB1 (isLPath_reverse hB3) (fun x hx1 hx3 =>
      hB13_disj x hx1 (List.mem_reverse.mp hx3)) ?_
    intro hpne hqne
    have h1 : B1.getLast hpne = wb := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hpne, hB1l])
    have h2 : B3.reverse.head hqne = v := Option.some.inj (by
      rw [← List.head?_eq_some_head hqne, List.head?_reverse, hB3l])
    rw [h1, h2, Sym2.eq_swap]; exact hb.2.2 _ hwb
  -- Path 3: u :: B2.reverse (u -> wa..wb via s(u, wa))
  have hPath3 : IsLPath G (u :: B2.reverse) := by
    refine isLPath_cons_of_not_mem (isLPath_reverse hB2) (by simpa using hu_not_B2) ?_
    intro hne
    have h1 : B2.reverse.head hne = wa := Option.some.inj (by
      rw [← List.head?_eq_some_head hne, List.head?_reverse, hB2l])
    rw [h1, Sym2.eq_swap]; exact ha.2.2 _ hwa
  -- Paths 4, 5: one_cycle_to_two_paths hd
  obtain ⟨Qd, hQd_len, hQd_val, hQd_e⟩ := one_cycle_to_two_paths hd
  refine ⟨((Pa ++ A.tail) ++ Pb.tail) :: (B1 ++ B3.reverse) :: (u :: B2.reverse) :: Qd,
    by simp [hQd_len], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hpQ
    · exact hPath1
    · exact hPath2
    · exact hPath3
    · exact hQd_val p hpQ
  · have hB1ne : B1 ≠ [] := isLPath_ne_nil hB1
    have hB2ne : B2.reverse ≠ [] := isLPath_reverse_ne_nil hB2
    have hB3ne : B3.reverse ≠ [] := isLPath_reverse_ne_nil hB3
    have hB1_last : B1.getLast hB1ne = wb := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hB1ne, hB1l])
    have hB3_head : B3.reverse.head hB3ne = v := Option.some.inj (by
      rw [← List.head?_eq_some_head hB3ne, List.head?_reverse, hB3l])
    have hB2_head : B2.reverse.head hB2ne = wa := Option.some.inj (by
      rw [← List.head?_eq_some_head hB2ne, List.head?_reverse, hB2l])
    simp only [List.flatMap_cons, pathEdges_append_ne_nil B1 B3.reverse hB1ne hB3ne,
      pathEdges_cons_ne_nil u B2.reverse hB2ne, hB1_last, hB3_head, hB2_head,
      ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_singleton]
    rw [hPath1_e, hPaA_e, hQd_e, Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm B3),
      Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm B2),
      Sym2.eq_swap (a := wb) (b := v), Sym2.eq_swap (a := u) (b := wa),
      hce0, hPae, hPbe]
    simp only [← Multiset.singleton_add]
    ac_rfl

/-- Double-counting lemma: if two edge-disjoint cycles share at least 3 vertices,
    the neighborhood U of their intersection has size >= 6, OR size = 5 and covers both cycles. -/
lemma card_U_ge_six [Fintype V] {G : SimpleGraph V} {c0 c1 : List V}
    (h0 : IsLCycle G c0) (h1 : IsLCycle G c1)
    (hdisj : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c1)
    (hX3 : 3 ≤ (c0.toFinset ∩ c1.toFinset).card) :
    let X := c0.toFinset ∩ c1.toFinset
    let U := X.biUnion (fun x => cycNbrs c0 x ∪ cycNbrs c1 x)
    6 ≤ U.card ∨ (U.card = 5 ∧ c0.toFinset ⊆ U ∧ c1.toFinset ⊆ U) := by
  intro X U
  by_cases hU6 : 6 ≤ U.card
  · exact Or.inl hU6
  right
  have hU5 : U.card ≤ 5 := by omega
  let A : Finset V := X ∩ U
  let B : Finset V := X \ U
  let R : Finset V := U \ X
  have hAB : A.card + B.card = X.card := Finset.card_inter_add_card_sdiff X U
  have hAR : A.card + R.card = U.card := by
    have := Finset.card_inter_add_card_sdiff U X
    rw [Finset.inter_comm] at this
    exact this
  -- Neighborhood of each x ∈ X in c0 ∪ c1 has size 4, lies in U, and excludes x
  have hN4 : ∀ x ∈ X, (cycNbrs c0 x ∪ cycNbrs c1 x).card = 4 := by
    intro x hx
    have hx0 : x ∈ c0 := List.mem_toFinset.mp (Finset.mem_inter.mp hx).1
    have hx1 : x ∈ c1 := List.mem_toFinset.mp (Finset.mem_inter.mp hx).2
    have hdisj_N : Disjoint (cycNbrs c0 x) (cycNbrs c1 x) := by
      rw [Finset.disjoint_left]
      intro w hw0 hw1
      rw [mem_cycNbrs] at hw0 hw1
      exact hdisj _ hw0 hw1
    rw [Finset.card_union_of_disjoint hdisj_N, cycNbrs_card_eq_two h0 hx0, cycNbrs_card_eq_two h1 hx1]
  have hN_sub_U : ∀ x ∈ X, cycNbrs c0 x ∪ cycNbrs c1 x ⊆ U := fun x hx w hw =>
    Finset.mem_biUnion.mpr ⟨x, hx, hw⟩
  have hnot_self : ∀ x ∈ X, x ∉ cycNbrs c0 x ∪ cycNbrs c1 x := by
    intro x _ hx
    rw [Finset.mem_union] at hx
    rcases hx with h | h
    · exact not_mem_cycNbrs_self h0 x h
    · exact not_mem_cycNbrs_self h1 x h
  -- Count pairs (x, w) ∈ X × R with w ∈ N0(x) ∪ N1(x)
  let N : V → Finset V := fun x => cycNbrs c0 x ∪ cycNbrs c1 x
  -- Every x ∈ B has ALL 4 neighbors in R (no neighbor in A, because y ∈ A -> N(y) ⊆ U, while x ∉ U)
  have hB_in_R : ∀ x ∈ B, N x ⊆ R := by
    intro x hxB w hw
    have hxX : x ∈ X := (Finset.mem_sdiff.mp hxB).1
    have hxU : x ∉ U := (Finset.mem_sdiff.mp hxB).2
    refine Finset.mem_sdiff.mpr ⟨hN_sub_U x hxX hw, fun hwX => hxU ?_⟩
    refine Finset.mem_biUnion.mpr ⟨w, hwX, ?_⟩
    rw [Finset.mem_union] at hw ⊢
    rcases hw with h | h
    · exact Or.inl (cycNbrs_symm.mp h)
    · exact Or.inr (cycNbrs_symm.mp h)
  -- Every x ∈ A has N x ⊆ (A.erase x) ∪ R, so (N x ∩ R).card ≥ 5 - A.card
  have hA_in_R : ∀ x ∈ A, 5 - A.card ≤ (N x ∩ R).card := by
    intro x hxA
    have hxX : x ∈ X := (Finset.mem_inter.mp hxA).1
    have hsub : N x ⊆ A.erase x ∪ (N x ∩ R) := by
      intro w hw
      have hwU : w ∈ U := hN_sub_U x hxX hw
      have hwx : w ≠ x := fun h => hnot_self x hxX (h ▸ hw)
      by_cases hwX : w ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwx, Finset.mem_inter.mpr ⟨hwX, hwU⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwU, hwX⟩⟩)
    have hle := Finset.card_le_card hsub
    have hun := Finset.card_union_le (A.erase x) (N x ∩ R)
    have her : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hxA
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
    have h4 : (N x).card = 4 := hN4 x hxX
    omega
  -- Every w ∈ R has (N w).card ≤ 2 (since w ∉ X = V0 ∩ V1, so w belongs to at most one of c0, c1)
  have hR_deg : ∀ w ∈ R, (N w).card ≤ 2 := by
    intro w hwR
    have hw_not_X : w ∉ X := (Finset.mem_sdiff.mp hwR).2
    have hnot_both : w ∉ c0 ∨ w ∉ c1 := by
      by_contra h; push Not at h
      exact hw_not_X (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h.1, List.mem_toFinset.mpr h.2⟩)
    rcases hnot_both with hw0 | hw1
    · have hempty : cycNbrs c0 w = ∅ := by
        ext z; simp only [mem_cycNbrs, Finset.notMem_empty, iff_false]
        intro h; exact hw0 (List.mem_toFinset.mp (cycNbrs_subset_toFinset h0 (mem_cycNbrs.mpr (by rwa [Sym2.eq_swap]))))
      have h1le : (cycNbrs c1 w).card ≤ 2 := by
        by_cases h : w ∈ c1
        · rw [cycNbrs_card_eq_two h1 h]
        · have : cycNbrs c1 w = ∅ := by
            ext z; simp only [mem_cycNbrs, Finset.notMem_empty, iff_false]
            intro hz; exact h (List.mem_toFinset.mp (cycNbrs_subset_toFinset h1 (mem_cycNbrs.mpr (by rwa [Sym2.eq_swap]))))
          rw [this]; simp
      simpa [N, hempty] using h1le
    · have hempty : cycNbrs c1 w = ∅ := by
        ext z; simp only [mem_cycNbrs, Finset.notMem_empty, iff_false]
        intro h; exact hw1 (List.mem_toFinset.mp (cycNbrs_subset_toFinset h1 (mem_cycNbrs.mpr (by rwa [Sym2.eq_swap]))))
      have h0le : (cycNbrs c0 w).card ≤ 2 := by
        by_cases h : w ∈ c0
        · rw [cycNbrs_card_eq_two h0 h]
        · have : cycNbrs c0 w = ∅ := by
            ext z; simp only [mem_cycNbrs, Finset.notMem_empty, iff_false]
            intro hz; exact h (List.mem_toFinset.mp (cycNbrs_subset_toFinset h0 (mem_cycNbrs.mpr (by rwa [Sym2.eq_swap]))))
          rw [this]; simp
      simpa [N, hempty] using h0le
  -- Double count S := ∑ x ∈ X, (N x ∩ R).card = ∑ w ∈ R, (N w ∩ X).card
  have hdouble : ∑ x ∈ X, (N x ∩ R).card = ∑ w ∈ R, (N w ∩ X).card := by
    have h1 : ∀ x, (N x ∩ R).card = ∑ w ∈ R, if w ∈ N x then 1 else 0 := by
      intro x; rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w; simp [and_comm]
    have h2 : ∀ w, (N w ∩ X).card = ∑ x ∈ X, if x ∈ N w then 1 else 0 := by
      intro w; rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext x; simp [and_comm]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
    have hsym : w ∈ N x ↔ x ∈ N w := by
      simp only [N, Finset.mem_union, mem_cycNbrs, Sym2.eq_swap]
    simp [hsym]
  have hX_split : ∑ x ∈ X, (N x ∩ R).card = (∑ x ∈ A, (N x ∩ R).card) + ∑ x ∈ B, (N x ∩ R).card := by
    have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr (fun x hA hB => (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hA).2)
    have hunion_AB : A ∪ B = X := by ext z; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← hunion_AB, Finset.sum_union hdisj_AB]
  have hlow_A : A.card * (5 - A.card) ≤ ∑ x ∈ A, (N x ∩ R).card := by
    calc A.card * (5 - A.card) = ∑ _x ∈ A, (5 - A.card) := by simp
      _ ≤ ∑ x ∈ A, (N x ∩ R).card := Finset.sum_le_sum hA_in_R
  have hlow_B : B.card * 4 ≤ ∑ x ∈ B, (N x ∩ R).card := by
    calc B.card * 4 = ∑ _x ∈ B, 4 := by simp
      _ ≤ ∑ x ∈ B, (N x ∩ R).card := Finset.sum_le_sum (fun x hxB => by
        rw [Finset.inter_eq_left.mpr (hB_in_R x hxB), hN4 x (Finset.mem_sdiff.mp hxB).1])
  have hup_R : ∑ w ∈ R, (N w ∩ X).card ≤ R.card * 2 := by
    calc ∑ w ∈ R, (N w ∩ X).card ≤ ∑ w ∈ R, (N w).card :=
          Finset.sum_le_sum (fun w _ => Finset.card_le_card Finset.inter_subset_left)
      _ ≤ ∑ _w ∈ R, 2 := Finset.sum_le_sum hR_deg
      _ = R.card * 2 := by simp
  have hineq : A.card * (5 - A.card) + B.card * 4 ≤ (5 - A.card) * 2 := by
    have hRle : R.card ≤ 5 - A.card := by omega
    have hRmul : R.card * 2 ≤ (5 - A.card) * 2 := Nat.mul_le_mul_right 2 hRle
    omega
  have hX3' : 3 ≤ X.card := hX3
  have hA5 : A.card = 5 := by
    have hAle5 : A.card ≤ 5 := by omega
    interval_cases hA_val : A.card
    · omega
    · omega
    · omega
    · omega
    · omega
    · rfl
  have hUeq5 : U.card = 5 := by omega
  have hR0 : R.card = 0 := by omega
  have hB0 : B.card = 0 := by omega
  have hX_eq_U : X = U := by
    have hsub : A ⊆ U := Finset.inter_subset_right
    have hAU : A = U := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hBempty : B = ∅ := Finset.card_eq_zero.mp hB0
    have hun : A ∪ B = X := by ext z; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hBempty, Finset.union_empty, hAU] at hun
    exact hun.symm
  -- Helper: adjacent elements in a cycle lie in cycleEdges
  have hmem_pe_idx : ∀ (l : List V) (i : ℕ) (hi : i + 1 < l.length),
      s(l[i]'(by omega), l[i + 1]'hi) ∈ pathEdges l := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons a t ih =>
      intro i hi
      cases t with
      | nil => simp at hi
      | cons b r =>
        cases i with
        | zero => simp [pathEdges]
        | succ m =>
          simp only [pathEdges_cons_cons, List.mem_cons]
          exact Or.inr (ih m (by simp at hi ⊢; omega))
  have hmem_ce_of_pe : ∀ (l : List V) (hl : 3 ≤ l.length) (e : Sym2 V),
      e ∈ pathEdges l → e ∈ cycleEdges l := by
    intro l hl e he
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at hl
    · simp at hl
    · simp [cycleEdges, he]
  -- Now X = U is nonempty and closed under cycNbrs c0 and cycNbrs c1, so c0 ⊆ U and c1 ⊆ U!
  have hclosed : ∀ {c : List V}, IsLCycle G c → (c.toFinset ∩ U).Nonempty →
      (∀ x ∈ U, cycNbrs c x ⊆ U) → c.toFinset ⊆ U := by
    intro c hc hne hcl
    obtain ⟨x0, hx0⟩ := hne
    have hx0c : x0 ∈ c := List.mem_toFinset.mp (Finset.mem_inter.mp hx0).1
    have hx0U : x0 ∈ U := (Finset.mem_inter.mp hx0).2
    obtain ⟨d, hd, hperm, hedge, hhead⟩ := cycle_rotate_to_head hc hx0c
    have hall_d : ∀ i (hi : i < d.length), d[i]'hi ∈ U := by
      intro i
      induction i with
      | zero =>
        intro hi
        have : d[0]'hi = x0 := by
          cases d with
          | nil => simp at hi
          | cons a t => simp at hhead; exact hhead
        rw [this]; exact hx0U
      | succ k ih =>
        intro hi
        have hk : k < d.length := by omega
        have hprev : d[k]'hk ∈ U := ih hk
        have hadj : s(d[k]'hk, d[k + 1]'hi) ∈ cycleEdges d :=
          hmem_ce_of_pe d hd.1 _ (hmem_pe_idx d k hi)
        exact hcl (d[k]'hk) hprev (mem_cycNbrs.mpr (hedge.subset hadj))
    intro z hz
    have hzd : z ∈ d := hperm.symm.subset (List.mem_toFinset.mp hz)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzd
    exact hall_d i hi
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x0, hx0⟩ := hXne
  refine ⟨hUeq5, ?_, ?_⟩
  · refine hclosed h0 ⟨x0, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx0).1, hX_eq_U ▸ hx0⟩⟩ ?_
    intro x hxU w hw
    exact hN_sub_U x (hX_eq_U.symm ▸ hxU) (Finset.mem_union_left _ hw)
  · refine hclosed h1 ⟨x0, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx0).2, hX_eq_U ▸ hx0⟩⟩ ?_
    intro x hxU w hw
    exact hN_sub_U x (hX_eq_U.symm ▸ hxU) (Finset.mem_union_right _ hw)

/-- Helper: extract consecutive sub-paths from an indexed cycle `d` (`d.Nodup`, `3 ≤ d.length`). -/
lemma cycle_subarc_from_indices {G : SimpleGraph V} {d : List V} (hc : IsLCycle G d)
    {k : ℕ} (hk0 : 0 < k) (hk : k < d.length) :
    let A := d.take (k + 1)
    let B := (d.drop k ++ [d[0]'(by omega)]).reverse
    IsLPath G A ∧ IsLPath G B ∧
    A.head? = some (d[0]'(by omega)) ∧ A.getLast? = some (d[k]'hk) ∧
    B.head? = some (d[0]'(by omega)) ∧ B.getLast? = some (d[k]'hk) ∧
    (∀ x, x ∈ A ↔ ∃ i, ∃ hi : i < d.length, i ≤ k ∧ d[i]'hi = x) ∧
    (∀ x, x ∈ B ↔ x = d[0]'(by omega) ∨ ∃ i, ∃ hi : i < d.length, k ≤ i ∧ d[i]'hi = x) ∧
    ((cycleEdges d : Multiset (Sym2 V)) =
      (pathEdges A : Multiset (Sym2 V)) + (pathEdges B : Multiset (Sym2 V))) := by
  intro A B
  let v0 : V := d[0]'(by omega)
  let vk : V := d[k]'hk
  have hc_ne : d ≠ [] := by intro h; have := hc.1; rw [h] at this; simp at this
  have htake_ne : d.take k ≠ [] := by simp [hk0.ne', hc_ne]
  have hdrop_ne : d.drop k ≠ [] := by simp [not_le.mpr hk]
  have hc_split : d = d.take k ++ d.drop k := (List.take_append_drop k d).symm
  have hA_eq : A = d.take k ++ [vk] := List.take_succ_eq_append_getElem hk
  have hdrop_head : (d.drop k).head hdrop_ne = vk := by
    simp [List.head_drop, vk]
  have htake_head : (d.take k).head htake_ne = v0 := by
    rw [List.head_eq_getElem]; simp [v0]
  have hA_nod : A.Nodup := hc.2.1.sublist (List.take_sublist _ _)
  have hB_rev_nod : (d.drop k ++ [v0]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hc.2.1.sublist (List.drop_sublist _ _), List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy; subst hxy
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, hjeq⟩ := hx
    simp only [List.getElem_drop] at hjeq
    have : k + j = 0 := hc.2.1.getElem_inj_iff.mp hjeq
    omega
  have hB_nod : B.Nodup := List.nodup_reverse.mpr hB_rev_nod
  have hce : cycleEdges d = pathEdges A ++ pathEdges (d.drop k ++ [v0]) := by
    have hce_gen : ∀ (l : List V) (hl : 3 ≤ l.length),
        cycleEdges l = pathEdges l ++ [s(l.getLast (by intro h; simp [h] at hl), l[0]'(by omega))] := by
      intro l hl
      rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
      · simp at hl
      · simp at hl
      · rfl
    have hce0 : cycleEdges d = pathEdges d ++ [s(d.getLast hc_ne, v0)] := hce_gen d hc.1
    rw [hce0]
    have hlast_eq : d.getLast hc_ne = (d.drop k).getLast hdrop_ne := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp only [List.length_drop, List.getElem_drop]
      congr 1; omega
    rw [hlast_eq]
    have hpe_split : pathEdges d = pathEdges (d.take k ++ d.drop k) := by rw [← hc_split]
    rw [hpe_split, pathEdges_append_ne_nil (d.take k) (d.drop k) htake_ne hdrop_ne, hdrop_head,
      hA_eq, pathEdges_snoc (d.take k) htake_ne vk,
      pathEdges_snoc (d.drop k) hdrop_ne v0]
    simp [List.append_assoc]
  have hB_pe_perm : (pathEdges B).Perm (pathEdges (d.drop k ++ [v0])) :=
    pathEdges_reverse_perm _
  have hA_len : 2 ≤ A.length := by simp only [A, List.length_take]; omega
  have hB_len : 2 ≤ B.length := by simp only [B, List.length_reverse, List.length_append, List.length_drop, List.length_singleton]; omega
  refine ⟨⟨hA_len, hA_nod, fun e he => hc.2.2 e (by rw [hce]; exact List.mem_append_left _ he)⟩,
    ⟨hB_len, hB_nod, fun e he => hc.2.2 e (by rw [hce]; exact List.mem_append_right _ (hB_pe_perm.subset he))⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_eq_some_head (by intro h; rw [h] at hA_len; simp at hA_len), List.head_eq_getElem]
    simp [A]
  · rw [hA_eq, List.getLast?_append_of_ne_nil _ (by simp)]; simp [vk]
  · rw [List.head?_reverse, List.getLast?_append_of_ne_nil _ (by simp)]; simp
  · rw [List.getLast?_reverse, List.head?_eq_some_head (by simp [hdrop_ne]),
      List.head_append_of_ne_nil hdrop_ne, hdrop_head]
  · intro x
    simp only [A, List.mem_iff_getElem, List.length_take, List.getElem_take]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, by omega, rfl⟩
    · rintro ⟨i, hi, hik, rfl⟩; exact ⟨i, by omega, rfl⟩
  · intro x
    simp only [B, List.mem_reverse, List.mem_append, List.mem_singleton]
    constructor
    · rintro (hx | rfl)
      · right
        rw [List.mem_iff_getElem] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        simp only [List.length_drop] at hj
        exact ⟨k + j, by omega, by omega, by simp⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨i, hi, hki, rfl⟩)
      · exact Or.inr rfl
      · left
        rw [List.mem_iff_getElem]
        exact ⟨i - k, by simp; omega, by simp [Nat.add_sub_of_le hki]⟩
  · rw [hce, ← Multiset.coe_add, Multiset.coe_eq_coe.mpr hB_pe_perm]

lemma triangle_nbrs_eq_erase [Fintype V] {G : SimpleGraph V} {c : List V} (hc : IsLCycle G c)
    (hlen3 : c.length = 3) {u w : V} (hu : u ∈ c) (hw : w ∈ c) (hneq : w ≠ u) :
    w ∈ cycNbrs c u := by
  have hsub : cycNbrs c u ⊆ c.toFinset.erase u := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun h => not_mem_cycNbrs_self hc u (h ▸ hz), cycNbrs_subset_toFinset hc hz⟩
  have hcard_er : (c.toFinset.erase u).card = 2 := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hu), List.toFinset_card_of_nodup hc.2.1, hlen3]
  have heq : cycNbrs c u = c.toFinset.erase u :=
    Finset.eq_of_subset_of_card_le hsub (by rw [cycNbrs_card_eq_two hc hu, hcard_er])
  rw [heq]
  exact Finset.mem_erase.mpr ⟨hneq, List.mem_toFinset.mpr hw⟩

lemma not_adj_on_cycle_of_edge_disj {G : SimpleGraph V} {c0 c1 : List V}
    (hc0 : IsLCycle G c0) (hdisj : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c1)
    (hc1_len3 : c1.length = 3) (hc1 : IsLCycle G c1) [Fintype V]
    {i j : ℕ} (hi : i < c0.length) (hj : j < c0.length)
    (h1 : c0[i]'hi ∈ c1) (h2 : c0[j]'hj ∈ c1) :
    j ≠ i + 1 ∧ ¬ (i = 0 ∧ j = c0.length - 1) := by
  have hne_ij : i ≠ j → c0[i]'hi ≠ c0[j]'hj := fun hne heq => hne (hc0.2.1.getElem_inj_iff.mp heq)
  have hmem_pe_idx : ∀ (l : List V) (m : ℕ) (hm : m + 1 < l.length),
      s(l[m]'(by omega), l[m + 1]'hm) ∈ pathEdges l := by
    intro l
    induction l with
    | nil => intro m hm; simp at hm
    | cons a t ih =>
      intro m hm
      cases t with
      | nil => simp at hm
      | cons b r =>
        cases m with
        | zero => simp [pathEdges]
        | succ k' =>
          simp only [pathEdges_cons_cons, List.mem_cons]
          exact Or.inr (ih k' (by simp at hm ⊢; omega))
  have hmem_ce_of_pe : ∀ (l : List V) (hl : 3 ≤ l.length) (e : Sym2 V),
      e ∈ pathEdges l → e ∈ cycleEdges l := by
    intro l hl e he
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at hl
    · simp at hl
    · simp [cycleEdges, he]
  have hmem_ce_last : ∀ (l : List V) (hl : 3 ≤ l.length),
      s(l[l.length - 1]'(by omega), l[0]'(by omega)) ∈ cycleEdges l := by
    intro l hl
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at hl
    · simp at hl
    · rw [cycleEdges_cons_cons, List.mem_append, List.mem_singleton]
      right
      have hlast : (a :: b :: r).getLast (by simp) = (a :: b :: r)[(a :: b :: r).length - 1]'(by simp) :=
        List.getLast_eq_getElem (by simp)
      rw [hlast]; rfl
  constructor
  · intro hji
    subst j
    have hne : c0[i]'hi ≠ c0[i + 1]'hj := hne_ij (by omega)
    have hmem1 : s(c0[i]'hi, c0[i + 1]'hj) ∈ cycleEdges c1 :=
      mem_cycNbrs.mp (triangle_nbrs_eq_erase hc1 hc1_len3 h1 h2 hne.symm)
    have hmem0 : s(c0[i]'hi, c0[i + 1]'hj) ∈ cycleEdges c0 :=
      hmem_ce_of_pe c0 hc0.1 _ (hmem_pe_idx c0 i hj)
    exact hdisj _ hmem0 hmem1
  · rintro ⟨rfl, rfl⟩
    have hlen3 : 3 ≤ c0.length := hc0.1
    have hne : c0[0]'hi ≠ c0[c0.length - 1]'hj := hne_ij (by omega)
    have hmem1 : s(c0[c0.length - 1]'hj, c0[0]'hi) ∈ cycleEdges c1 :=
      mem_cycNbrs.mp (triangle_nbrs_eq_erase hc1 hc1_len3 h2 h1 hne)
    exact hdisj _ (hmem_ce_last c0 hlen3) hmem1

/-- Star K_{1,3} case on n <= 10: c1, c2, c3 are pairwise vertex-disjoint and each meets c0 -> 5 paths! -/
lemma star_K13_four_cycles [Fintype V] {G : SimpleGraph V} {c0 c1 c2 c3 : List V}
    (hn : Fintype.card V ≤ 10)
    (h0 : IsLCycle G c0) (h1 : IsLCycle G c1) (h2 : IsLCycle G c2) (h3 : IsLCycle G c3)
    (hd01 : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c1)
    (hd02 : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c2)
    (hd03 : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c3)
    (hv12 : ∀ x, x ∈ c1 → x ∉ c2)
    (hv13 : ∀ x, x ∈ c1 → x ∉ c3)
    (hv23 : ∀ x, x ∈ c2 → x ∉ c3)
    (hm1 : (c0.toFinset ∩ c1.toFinset).Nonempty)
    (hm2 : (c0.toFinset ∩ c2.toFinset).Nonempty)
    (hm3 : (c0.toFinset ∩ c3.toFinset).Nonempty) :
    ∃ P : List (List V), P.length = 5 ∧ (∀ p ∈ P, IsLPath G p) ∧
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges c1 : Multiset (Sym2 V)) +
          (cycleEdges c2 : Multiset (Sym2 V)) + (cycleEdges c3 : Multiset (Sym2 V)) := by
  -- First, at least two of c1, c2, c3 have length 3 (since their lengths sum to <= 10 and each >= 3).
  have hsum_le : c1.length + c2.length + c3.length ≤ 10 := by
    have hd12 : Disjoint c1.toFinset c2.toFinset :=
      Finset.disjoint_left.mpr (fun x h1' h2' => hv12 x (List.mem_toFinset.mp h1') (List.mem_toFinset.mp h2'))
    have hd13 : Disjoint c1.toFinset c3.toFinset :=
      Finset.disjoint_left.mpr (fun x h1' h3' => hv13 x (List.mem_toFinset.mp h1') (List.mem_toFinset.mp h3'))
    have hd23 : Disjoint c2.toFinset c3.toFinset :=
      Finset.disjoint_left.mpr (fun x h2' h3' => hv23 x (List.mem_toFinset.mp h2') (List.mem_toFinset.mp h3'))
    have hcard : (c1.toFinset ∪ c2.toFinset ∪ c3.toFinset).card =
        c1.toFinset.card + c2.toFinset.card + c3.toFinset.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12]
    rw [List.toFinset_card_of_nodup h1.2.1, List.toFinset_card_of_nodup h2.2.1,
      List.toFinset_card_of_nodup h3.2.1] at hcard
    have hle := Finset.card_le_univ (c1.toFinset ∪ c2.toFinset ∪ c3.toFinset)
    omega
  -- Reduce to WLOG ca.length = 3 and cb.length = 3
  suffices hmain : ∀ (ca cb cc : List V),
      IsLCycle G ca → IsLCycle G cb → IsLCycle G cc →
      ca.length = 3 → cb.length = 3 →
      (∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges ca) →
      (∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges cb) →
      (∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges cc) →
      (∀ x, x ∈ ca → x ∉ cb) → (∀ x, x ∈ ca → x ∉ cc) → (∀ x, x ∈ cb → x ∉ cc) →
      (c0.toFinset ∩ ca.toFinset).Nonempty →
      (c0.toFinset ∩ cb.toFinset).Nonempty →
      (c0.toFinset ∩ cc.toFinset).Nonempty →
      ∃ P : List (List V), P.length = 5 ∧ (∀ p ∈ P, IsLPath G p) ∧
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
          (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges ca : Multiset (Sym2 V)) +
            (cycleEdges cb : Multiset (Sym2 V)) + (cycleEdges cc : Multiset (Sym2 V)) by
    by_cases h13 : c1.length = 3 ∧ c2.length = 3
    · exact hmain c1 c2 c3 h1 h2 h3 h13.1 h13.2 hd01 hd02 hd03 hv12 hv13 hv23 hm1 hm2 hm3
    · by_cases h13' : c1.length = 3 ∧ c3.length = 3
      · obtain ⟨P, hPl, hPv, hPe⟩ := hmain c1 c3 c2 h1 h3 h2 h13'.1 h13'.2 hd01 hd03 hd02
          hv13 hv12 (fun x h3' h2' => hv23 x h2' h3') hm1 hm3 hm2
        exact ⟨P, hPl, hPv, by rw [hPe]; ac_rfl⟩
      · have h23 : c2.length = 3 ∧ c3.length = 3 := by
          have := h1.1; have := h2.1; have := h3.1; omega
        obtain ⟨P, hPl, hPv, hPe⟩ := hmain c2 c3 c1 h2 h3 h1 h23.1 h23.2 hd02 hd03 hd01
          hv23 (fun x h2' h1' => hv12 x h1' h2') (fun x h3' h1' => hv13 x h1' h3') hm2 hm3 hm1
        exact ⟨P, hPl, hPv, by rw [hPe]; ac_rfl⟩
  intro ca cb cc hca hcb hcc hca3 hcb3 hd0a hd0b hd0c hvab hvac hvbc hma hmb hmc
  -- Helper: find a minimal arc on c0 between ca and cb
  have hmin_arc : ∀ (ha_ne : (c0.toFinset ∩ ca.toFinset).Nonempty)
      (hb_ne : (c0.toFinset ∩ cb.toFinset).Nonempty),
      ∃ (u v : V) (A B : List V),
        u ∈ ca ∧ v ∈ cb ∧ IsLPath G A ∧ IsLPath G B ∧
        A.head? = some u ∧ A.getLast? = some v ∧
        B.head? = some u ∧ B.getLast? = some v ∧
        (∀ x, x ∈ A ∨ x ∈ B ↔ x ∈ c0) ∧
        (∀ x, x ∈ A → x ∈ ca → x = u) ∧
        (∀ x, x ∈ A → x ∈ cb → x = v) ∧
        ((cycleEdges c0 : Multiset (Sym2 V)) =
          (pathEdges A : Multiset (Sym2 V)) + (pathEdges B : Multiset (Sym2 V))) := by
    intro ha_ne hb_ne
    -- Rotate c0 to start at some a0 ∈ c0 ∩ ca, pick smallest index k > 0 with d[k] ∈ cb,
    -- then largest index j < k with d[j] ∈ ca, rotate d by j!
    obtain ⟨a0, ha0⟩ := ha_ne
    obtain ⟨d, hd, hperm, hedge, hhead⟩ :=
      cycle_rotate_to_head h0 (List.mem_toFinset.mp (Finset.mem_inter.mp ha0).1)
    have hb_idx_ex : ∃ k : ℕ, ∃ hk : k < d.length, d[k]'hk ∈ cb := by
      obtain ⟨b0, hb0⟩ := hb_ne
      have hb0d : b0 ∈ d := hperm.symm.subset (List.mem_toFinset.mp (Finset.mem_inter.mp hb0).1)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb0d
      exact ⟨k, hk, List.mem_toFinset.mp (Finset.mem_inter.mp hb0).2⟩
    have hex_b : ∃ m : ℕ, m < d.length ∧ ∃ hm : m < d.length, d[m]'hm ∈ cb := by
      obtain ⟨m, hm, hmb'⟩ := hb_idx_ex; exact ⟨m, hm, hm, hmb'⟩
    let k := Nat.find hex_b
    have hk_spec := Nat.find_spec hex_b
    have hk_lt : k < d.length := hk_spec.1
    have hk_cb : d[k]'hk_lt ∈ cb := hk_spec.2.2
    have h0_ca : d[0]'(by omega) ∈ ca := by
      have : d[0]'(by omega) = a0 := by
        cases d with | nil => simp at hk_lt | cons x t => simp at hhead; exact hhead
      rw [this]; exact List.mem_toFinset.mp (Finset.mem_inter.mp ha0).2
    have hk_pos : 0 < k := by
      by_contra h; have hk0 : k = 0 := by omega
      have h0b : d[0]'(by omega) ∈ cb := by simpa [hk0] using hk_cb
      exact hvab _ h0_ca h0b
    have hk_min : ∀ t (ht : t < d.length), t < k → d[t]'ht ∉ cb := fun t ht htk hcb_t =>
      Nat.find_min hex_b htk ⟨ht, ht, hcb_t⟩
    -- Largest j < k with d[j] ∈ ca
    let Sa : Finset ℕ := (Finset.range k).filter (fun j => ∃ hj : j < d.length, d[j]'hj ∈ ca)
    have hSa_ne : Sa.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_pos, by omega, h0_ca⟩⟩
    let j := Sa.max' hSa_ne
    have hj_mem : j ∈ Sa := Finset.max'_mem Sa hSa_ne
    have hj_lt_k : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_ca : d[j]'(by omega) ∈ ca := (Finset.mem_filter.mp hj_mem).2.2
    have hj_max : ∀ t (ht : t < d.length), j < t → t < k → d[t]'ht ∉ ca := by
      intro t ht hjt htk hca_t
      have hmem : t ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htk, ht, hca_t⟩
      have := Finset.le_max' Sa t hmem
      omega
    -- Rotate d by j: let d' = d.rotate j, index k - j has d'[k - j] = d[k] ∈ cb
    let d' := d.rotate j
    have hd'_cyc : IsLCycle G d' := isLCycle_rotate hd j
    have hd'_len : d'.length = d.length := by simp [d']
    have hd'_get : ∀ t (ht : t < d.length) (htk : t ≤ k - j),
        d'[t]'(by omega) = d[j + t]'(by omega) := by
      intro t ht htk
      dsimp only [d']
      rw [List.getElem_rotate]
      congr 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    let A := d'.take (k - j + 1)
    let B := (d'.drop (k - j) ++ (d'[0]'(by omega) :: [])).reverse
    obtain ⟨hA, hB, hAh, hAl, hBh, hBl, hAmem, hBmem, hd'ce⟩ :=
      cycle_subarc_from_indices hd'_cyc (k := k - j) (by omega) (by omega)
    have hu_eq : d'[0]'(by omega) = d[j]'(by omega) := by
      simpa using hd'_get 0 (by omega) (by omega)
    have hv_eq : d'[k - j]'(by omega) = d[k]'hk_lt := by
      have := hd'_get (k - j) (by omega) (le_refl _)
      simpa [Nat.add_sub_of_le (le_of_lt hj_lt_k)] using this
    refine ⟨d[j]'(by omega), d[k]'hk_lt, A, B, hj_ca, hk_cb, hA, hB,
      by rw [hAh, hu_eq], by rw [hAl, hv_eq], by rw [hBh, hu_eq], by rw [hBl, hv_eq], ?_, ?_, ?_, ?_⟩
    · intro x
      rw [hAmem, hBmem]
      have hperm' : d'.Perm c0 := (List.rotate_perm d j).trans hperm
      rw [← hperm'.mem_iff, List.mem_iff_getElem]
      constructor
      · rintro (⟨i, hi, _, rfl⟩ | rfl | ⟨i, hi, _, rfl⟩)
        · exact ⟨i, hi, rfl⟩
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases hik : i ≤ k - j
        · exact Or.inl ⟨i, hi, hik, rfl⟩
        · exact Or.inr (Or.inr ⟨i, hi, by omega, rfl⟩)
    · intro x hxA hxca
      obtain ⟨i, hi, hik, rfl⟩ := (hAmem x).mp hxA
      have hget := hd'_get i (by omega) hik
      rw [hget] at hxca ⊢
      by_cases hi0 : i = 0
      · subst hi0; rfl
      · exfalso
        by_cases hik_eq : i = k - j
        · subst hik_eq
          have : d[j + (k - j)]'(by omega) = d[k]'hk_lt := by congr 1; omega
          rw [this] at hxca
          exact hvab _ hxca hk_cb
        · exact hj_max (j + i) (by omega) (by omega) (by omega) hxca
    · intro x hxA hxcb
      obtain ⟨i, hi, hik, rfl⟩ := (hAmem x).mp hxA
      have hget := hd'_get i (by omega) hik
      rw [hget] at hxcb ⊢
      by_cases hik_eq : i = k - j
      · subst hik_eq; congr 1; omega
      · exfalso; exact hk_min (j + i) (by omega) (by omega) hxcb
    · rw [← Multiset.coe_eq_coe.mpr ((cycleEdges_rotate_perm d hd.1 j).trans hedge), hd'ce]
  -- Step 1: if ¬ (ca ⊆ c0) or ¬ (cb ⊆ c0), apply L6a immediately!
  by_cases ha_sub : ca.toFinset ⊆ c0.toFinset
  swap
  · rw [Finset.not_subset] at ha_sub
    obtain ⟨wa, hwa_ca, hwa_not0⟩ := ha_sub
    rw [List.mem_toFinset] at hwa_ca hwa_not0
    obtain ⟨u, v, A, B, hu, hv, hA, hB, hAh, hAl, hBh, hBl, hcov, hmina, hminb, hce⟩ := hmin_arc hma hmb
    have hu0 : u ∈ c0 := (hcov u).mp (Or.inl (List.mem_of_head? hAh))
    have hwa_ne_u : wa ≠ u := fun h => hwa_not0 (h ▸ hu0)
    exact l6a_to_five_paths h0 hca hcb hcc hvab hu hv hA hB hAh hAl hBh hBl hcov hmina hminb hce
      (triangle_nbrs_eq_erase hca hca3 hu hwa_ca hwa_ne_u) hwa_not0
  by_cases hb_sub : cb.toFinset ⊆ c0.toFinset
  swap
  · rw [Finset.not_subset] at hb_sub
    obtain ⟨wb, hwb_cb, hwb_not0⟩ := hb_sub
    rw [List.mem_toFinset] at hwb_cb hwb_not0
    obtain ⟨u, v, A, B, hu, hv, hA, hB, hAh, hAl, hBh, hBl, hcov, hmina, hminb, hce⟩ := hmin_arc hma hmb
    have hv0 : v ∈ c0 := (hcov v).mp (Or.inl (List.mem_of_getLast? hAl))
    have hwb_ne_v : wb ≠ v := fun h => hwb_not0 (h ▸ hv0)
    obtain ⟨P, hPl, hPv, hPe⟩ := l6a_to_five_paths h0 hcb hca hcc (fun x h1' h2' => hvab x h2' h1')
      hv hu (isLPath_reverse hA) (isLPath_reverse hB)
      (by rw [List.head?_reverse, hAl]) (by rw [List.getLast?_reverse, hAh])
      (by rw [List.head?_reverse, hBl]) (by rw [List.getLast?_reverse, hBh])
      (fun x => by simpa [List.mem_reverse] using hcov x)
      (fun x hx hx' => hminb x (List.mem_reverse.mp hx) hx')
      (fun x hx hx' => hmina x (List.mem_reverse.mp hx) hx')
      (by rw [hce, Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm A),
        Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm B)])
      (triangle_nbrs_eq_erase hcb hcb3 hv hwb_cb hwb_ne_v) hwb_not0
    exact ⟨P, hPl, hPv, by rw [hPe]; ac_rfl⟩
  -- Step 2: Both ca ⊆ c0 and cb ⊆ c0!
  -- Rotate c0 to start at some vertex of ca; let the 3 indices of ca be 0 < i1 < i2 < L.
  obtain ⟨a0, ha0⟩ := hma
  obtain ⟨d, hd, hd_perm, hd_edge, hd_head⟩ :=
    cycle_rotate_to_head h0 (List.mem_toFinset.mp (Finset.mem_inter.mp ha0).1)
  have hd_le10 : d.length ≤ 10 := by
    have := Finset.card_le_univ d.toFinset
    rw [List.toFinset_card_of_nodup hd.2.1] at this
    omega
  have hd_disj_a : ∀ e, e ∈ cycleEdges d → e ∉ cycleEdges ca := fun e he => hd0a e (hd_edge.subset he)
  have hd_disj_b : ∀ e, e ∈ cycleEdges d → e ∉ cycleEdges cb := fun e he => hd0b e (hd_edge.subset he)
  have hd_sub_a : ∀ x ∈ ca, x ∈ d := fun x hx => hd_perm.symm.subset (List.mem_toFinset.mp (ha_sub (List.mem_toFinset.mpr hx)))
  have hd_sub_b : ∀ x ∈ cb, x ∈ d := fun x hx => hd_perm.symm.subset (List.mem_toFinset.mp (hb_sub (List.mem_toFinset.mpr hx)))
  -- Helper: given a rotated cycle d' (Perm c0) and indices 0 < k < p < q < d'.length,
  -- apply l6b_to_five_paths directly via explicit take/drop arcs!
  have hl6b_gen : ∀ (ca' cb' cc' : List V) (hca' : IsLCycle G ca') (hcb' : IsLCycle G cb')
      (hcc' : IsLCycle G cc') (hdisj' : ∀ x, x ∈ ca' → x ∉ cb')
      (d' : List V) (hd' : IsLCycle G d') (hd'_edge : (cycleEdges d').Perm (cycleEdges c0))
      (k p q : ℕ) (hk0 : 0 < k) (hkp : k < p) (hpq : p < q) (hq : q < d'.length),
      d'[p]'(by omega) ∈ cycNbrs ca' (d'[0]'(by omega)) →
      d'[q]'hq ∈ cycNbrs cb' (d'[k]'(by omega)) →
      (∀ t (ht : t < d'.length), 0 < t → t < k → d'[t]'ht ∉ ca' ∧ d'[t]'ht ∉ cb') →
      d'[0]'(by omega) ∈ ca' → d'[k]'(by omega) ∈ cb' →
      ∃ P : List (List V), P.length = 5 ∧ (∀ r ∈ P, IsLPath G r) ∧
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
          (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges ca' : Multiset (Sym2 V)) +
            (cycleEdges cb' : Multiset (Sym2 V)) + (cycleEdges cc' : Multiset (Sym2 V)) := by
    intro ca' cb' cc' hca' hcb' hcc' hdisj' d' hd' hd'_edge k p q hk0 hkp hpq hq hwa hwb hmin h0a hkb
    let u := d'[0]'(by omega)
    let v := d'[k]'(by omega)
    let wa := d'[p]'(by omega)
    let wb := d'[q]'hq
    let A := d'.take (k + 1)
    let B := (d'.drop k ++ [u]).reverse
    obtain ⟨hA, hB, hAh, hAl, hBh, hBl, hAmem, hBmem, hd'ce⟩ :=
      cycle_subarc_from_indices hd' hk0 (by omega)
    let R3 : List V := (d'.drop k).take (p - k + 1)
    let R2 : List V := (d'.drop p).take (q - p + 1)
    let R1 : List V := d'.drop q ++ [u]
    have hR3_mem : ∀ x, x ∈ R3 ↔ ∃ i, ∃ hi : i < d'.length, k ≤ i ∧ i ≤ p ∧ d'[i]'hi = x := by
      intro x
      simp only [R3, List.mem_iff_getElem, List.length_take, List.length_drop, List.getElem_take,
        List.getElem_drop]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨k + j, by omega, by omega, by omega, rfl⟩
      · rintro ⟨i, hi, hki, hip, rfl⟩; exact ⟨i - k, by omega, by simp [Nat.add_sub_of_le hki]⟩
    have hR2_mem : ∀ x, x ∈ R2 ↔ ∃ i, ∃ hi : i < d'.length, p ≤ i ∧ i ≤ q ∧ d'[i]'hi = x := by
      intro x
      simp only [R2, List.mem_iff_getElem, List.length_take, List.length_drop, List.getElem_take,
        List.getElem_drop]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨p + j, by omega, by omega, by omega, rfl⟩
      · rintro ⟨i, hi, hpi, hiq, rfl⟩; exact ⟨i - p, by omega, by simp [Nat.add_sub_of_le hpi]⟩
    have hR1_mem : ∀ x, x ∈ R1 ↔ x = u ∨ ∃ i, ∃ hi : i < d'.length, q ≤ i ∧ d'[i]'hi = x := by
      intro x
      simp only [R1, List.mem_append, List.mem_singleton]
      constructor
      · rintro (hx | rfl)
        · right; rw [List.mem_iff_getElem] at hx; obtain ⟨j, hj, rfl⟩ := hx
          simp only [List.length_drop] at hj
          exact ⟨q + j, by omega, by omega, by simp⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨i, hi, hqi, rfl⟩)
        · exact Or.inr rfl
        · left; rw [List.mem_iff_getElem]
          exact ⟨i - q, by simp; omega, by simp [Nat.add_sub_of_le hqi]⟩
    have hR3_len : R3.length = p - k + 1 := by simp [R3]; omega
    have hR2_len : R2.length = q - p + 1 := by simp [R2]; omega
    have hR1_len : R1.length = d'.length - q + 1 := by simp [R1]
    have hR3_ne : R3 ≠ [] := by intro h; rw [h] at hR3_len; simp at hR3_len
    have hR2_ne : R2 ≠ [] := by intro h; rw [h] at hR2_len; simp at hR2_len
    have hR1_ne : R1 ≠ [] := by intro h; rw [h] at hR1_len; simp at hR1_len
    have hR3_h : R3.head? = some v := by
      rw [List.head?_eq_some_head hR3_ne, List.head_eq_getElem]; simp [R3, v]
    have hR3_l : R3.getLast? = some wa := by
      rw [List.getLast?_eq_some_getLast hR3_ne, List.getLast_eq_getElem]
      simp [R3, wa, hR3_len, Nat.add_sub_of_le (le_of_lt hkp)]
    have hR2_h : R2.head? = some wa := by
      rw [List.head?_eq_some_head hR2_ne, List.head_eq_getElem]; simp [R2, wa]
    have hR2_l : R2.getLast? = some wb := by
      rw [List.getLast?_eq_some_getLast hR2_ne, List.getLast_eq_getElem]
      simp [R2, wb, hR2_len, Nat.add_sub_of_le (le_of_lt hpq)]
    have hR1_h : R1.head? = some wb := by
      rw [List.head?_eq_some_head hR1_ne, List.head_append_of_ne_nil (by simp [not_le.mpr hq])]
      simp [R1, wb, List.head_drop]
    have hR1_l : R1.getLast? = some u := by
      rw [List.getLast?_eq_some_getLast hR1_ne]; simp [R1]
    have hR_cat : (R3 ++ R2.tail) ++ R1.tail = d'.drop k ++ [u] := by
      apply List.ext_getElem
      · simp [hR3_len, hR2_len, hR1_len]; omega
      · intro idx hi1 hi2
        have hlen_R3 : R3.length = p - k + 1 := hR3_len
        have hlen_R2t : R2.tail.length = q - p := by simp [hR2_len]
        have hlen_R1t : R1.tail.length = d'.length - q := by simp [hR1_len]
        by_cases h1 : idx < p - k + 1
        · rw [List.getElem_append_left (by simp [hlen_R3, hlen_R2t]; omega),
            List.getElem_append_left (by omega)]
          rw [List.getElem_append_left (by simp; omega)]
          simp [R3]
        · by_cases h2 : idx < q - k + 1
          · rw [List.getElem_append_left (by simp [hlen_R3, hlen_R2t]; omega),
              List.getElem_append_right (by omega)]
            rw [List.getElem_append_left (by simp; omega)]
            simp [R2, List.getElem_tail, hlen_R3]; congr 1; omega
          · rw [List.getElem_append_right (by simp [hlen_R3, hlen_R2t]; omega)]
            rw [List.getElem_tail]
            by_cases h3 : idx < d'.length - k
            · have hlt1 : idx - (R3 ++ R2.tail).length + 1 < (d'.drop q).length := by simp [hlen_R3, hlen_R2t]; omega
              have hlt2 : idx < (d'.drop k).length := by simp; omega
              rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2]
              simp [List.getElem_drop, hlen_R3, hlen_R2t]; congr 1; omega
            · have hidx_eq : idx = d'.length - k := by simp at hi2; omega
              rw [List.getElem_append_right (by simp; omega)]
              rw [List.getElem_append_right (by simp [hlen_R3, hlen_R2t]; omega)]
              simp
    have hR_pe : pathEdges (d'.drop k ++ [u]) = pathEdges R3 ++ pathEdges R2 ++ pathEdges R1 := by
      have hR32_ne : R3 ++ R2.tail ≠ [] := by simp [hR3_ne]
      have hR2t_ne : R2.tail ≠ [] := by
        intro h; have := congrArg List.length h; simp [hR2_len] at this; omega
      have hR3_last : R3.getLast hR3_ne = R2.head hR2_ne := by
        have h1 : some (R3.getLast hR3_ne) = some wa := by rw [← List.getLast?_eq_some_getLast hR3_ne, hR3_l]
        have h2 : some (R2.head hR2_ne) = some wa := by rw [← List.head?_eq_some_head hR2_ne, hR2_h]
        exact Option.some.inj (h1.trans h2.symm)
      have hR32_last : (R3 ++ R2.tail).getLast hR32_ne = R1.head hR1_ne := by
        rw [List.getLast_append_of_ne_nil _ hR2t_ne]
        have hR2_tl : R2.tail.getLast hR2t_ne = R2.getLast hR2_ne := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_tail]
          congr 1; simp [hR2_len]; omega
        rw [hR2_tl]
        have h1 : some (R2.getLast hR2_ne) = some wb := by rw [← List.getLast?_eq_some_getLast hR2_ne, hR2_l]
        have h2 : some (R1.head hR1_ne) = some wb := by rw [← List.head?_eq_some_head hR1_ne, hR1_h]
        exact Option.some.inj (h1.trans h2.symm)
      rw [← hR_cat, pathEdges_append_shared (R3 ++ R2.tail) R1 hR32_ne hR1_ne hR32_last,
        pathEdges_append_shared R3 R2 hR3_ne hR2_ne hR3_last]
    have hR_edges_in : ∀ e ∈ pathEdges (d'.drop k ++ [u]), e ∈ G.edgeSet := fun e he =>
      hB.2.2 e ((pathEdges_reverse_perm (d'.drop k ++ [u])).symm.subset he)
    have hR3_path : IsLPath G R3 := by
      refine ⟨by omega, hd'.2.1.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)), fun e he =>
        hR_edges_in e (by rw [hR_pe]; simp [he])⟩
    have hR2_path : IsLPath G R2 := by
      refine ⟨by omega, hd'.2.1.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)), fun e he =>
        hR_edges_in e (by rw [hR_pe]; simp [he])⟩
    have hR1_path : IsLPath G R1 := by
      refine ⟨by omega, ?_, fun e he => hR_edges_in e (by rw [hR_pe]; simp [he])⟩
      rw [List.nodup_append]
      refine ⟨hd'.2.1.sublist (List.drop_sublist _ _), List.nodup_singleton u, fun x hx y hy hxy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy; subst hxy
      rw [List.mem_iff_getElem] at hx
      obtain ⟨j, hj, hjeq⟩ := hx; simp only [List.getElem_drop] at hjeq
      have := hd'.2.1.getElem_inj_iff.mp hjeq; omega
    have hB13_disj : ∀ x, x ∈ R1.reverse → x ∉ R3.reverse := by
      intro x hx1 hx3
      rw [List.mem_reverse, hR1_mem] at hx1
      rw [List.mem_reverse, hR3_mem] at hx3
      obtain ⟨i, hi, hki, hip, rfl⟩ := hx3
      rcases hx1 with h0 | ⟨j, hj, hqj, heq⟩
      · have := hd'.2.1.getElem_inj_iff.mp h0; omega
      · have := hd'.2.1.getElem_inj_iff.mp heq; omega
    have hu_not_B2 : u ∉ R2.reverse := by
      rw [List.mem_reverse, hR2_mem]
      rintro ⟨i, hi, hpi, hiq, heq⟩
      have := hd'.2.1.getElem_inj_iff.mp heq; omega
    have hA_min_a : ∀ x, x ∈ A → x ∈ ca' → x = u := by
      intro x hxA hxca
      obtain ⟨i, hi, hik, rfl⟩ := (hAmem x).mp hxA
      by_cases hi0 : i = 0
      · subst hi0; rfl
      · by_cases hik_eq : i = k
        · subst hik_eq; exact absurd hkb (hdisj' _ hxca)
        · exact absurd hxca (hmin i hi (by omega) (by omega)).1
    have hA_min_b : ∀ x, x ∈ A → x ∈ cb' → x = v := by
      intro x hxA hxcb
      obtain ⟨i, hi, hik, rfl⟩ := (hAmem x).mp hxA
      by_cases hik_eq : i = k
      · subst hik_eq; rfl
      · by_cases hi0 : i = 0
        · subst hi0; exact absurd hxcb (hdisj' _ h0a)
        · exact absurd hxcb (hmin i hi (by omega) (by omega)).2
    have hce_4 : (cycleEdges c0 : Multiset (Sym2 V)) =
        (pathEdges A : Multiset (Sym2 V)) + (pathEdges R1.reverse : Multiset (Sym2 V)) +
          (pathEdges R2.reverse : Multiset (Sym2 V)) + (pathEdges R3.reverse : Multiset (Sym2 V)) := by
      rw [← Multiset.coe_eq_coe.mpr hd'_edge, hd'ce]
      have hBeq : (pathEdges B : Multiset (Sym2 V)) = (pathEdges (d'.drop k ++ [u]) : Multiset (Sym2 V)) :=
        Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm _)
      rw [hBeq, hR_pe, ← Multiset.coe_add, ← Multiset.coe_add,
        Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm R1),
        Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm R2),
        Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm R3)]
      dsimp only [A]; ac_rfl
    exact l6b_to_five_paths hca' hcb' hcc' hdisj' hA (isLPath_reverse hR1_path)
      (isLPath_reverse hR2_path) (isLPath_reverse hR3_path) hAh hAl
      (by rw [List.head?_reverse, hR1_l]) (by rw [List.getLast?_reverse, hR1_h])
      (by rw [List.head?_reverse, hR2_l]) (by rw [List.getLast?_reverse, hR2_h])
      (by rw [List.head?_reverse, hR3_l]) (by rw [List.getLast?_reverse, hR3_h])
      hB13_disj hu_not_B2 hA_min_a hA_min_b hce_4 hwa hwb
  let Ia : Finset ℕ := (Finset.range d.length).filter (fun i => ∃ hi : i < d.length, d[i]'hi ∈ ca)
  let Ib : Finset ℕ := (Finset.range d.length).filter (fun i => ∃ hi : i < d.length, d[i]'hi ∈ cb)
  have hIa_card : Ia.card = 3 := by
    have hbij : Ia.card = ca.toFinset.card := by
      refine Finset.card_bij (fun i hi => d[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
        (fun i hi => List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2.2)
        (fun i hi j hj heq => hd.2.1.getElem_inj_iff.mp heq)
        (fun x hx => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hd_sub_a x (List.mem_toFinset.mp hx))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, List.mem_toFinset.mp hx⟩, rfl⟩
    rw [hbij, List.toFinset_card_of_nodup hca.2.1, hca3]
  have hIb_card : Ib.card = 3 := by
    have hbij : Ib.card = cb.toFinset.card := by
      refine Finset.card_bij (fun i hi => d[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
        (fun i hi => List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2.2)
        (fun i hi j hj heq => hd.2.1.getElem_inj_iff.mp heq)
        (fun x hx => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hd_sub_b x (List.mem_toFinset.mp hx))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, List.mem_toFinset.mp hx⟩, rfl⟩
    rw [hbij, List.toFinset_card_of_nodup hcb.2.1, hcb3]
  have h0_Ia : 0 ∈ Ia := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hd.1; omega), by have := hd.1; omega, ?_⟩
    have : d[0]'(by have := hd.1; omega) = a0 := by
      cases d with | nil => exfalso; have := hd.1; simp at this | cons x t => simp at hd_head; exact hd_head
    rw [this]; exact List.mem_toFinset.mp (Finset.mem_inter.mp ha0).2
  have hIa_er : (Ia.erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0_Ia, hIa_card]
  obtain ⟨r1, r2, hr12, hIa_pair⟩ := Finset.card_eq_two.mp hIa_er
  have hr_ord : ∃ i1 i2 : ℕ, 0 < i1 ∧ i1 < i2 ∧ i2 < d.length ∧ Ia = {0, i1, i2} := by
    have hmem1 : r1 ∈ Ia.erase 0 := by rw [hIa_pair]; simp
    have hmem2 : r2 ∈ Ia.erase 0 := by rw [hIa_pair]; simp
    have hlt1 : r1 < d.length := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem1)).1
    have hlt2 : r2 < d.length := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem2)).1
    have hne1 : r1 ≠ 0 := (Finset.mem_erase.mp hmem1).1
    have hne2 : r2 ≠ 0 := (Finset.mem_erase.mp hmem2).1
    have hIa_eq : Ia = insert 0 {r1, r2} := by rw [← hIa_pair, Finset.insert_erase h0_Ia]
    rcases lt_or_gt_of_ne hr12 with hlt | hgt
    · exact ⟨r1, r2, by omega, hlt, hlt2, hIa_eq⟩
    · refine ⟨r2, r1, by omega, hgt, hlt1, ?_⟩
      rw [hIa_eq, Finset.pair_comm]
  obtain ⟨i1, i2, hi1_0, hi12, hi2_L, hIa_eq⟩ := hr_ord
  have hIa_mem_ca : ∀ i (hi : i < d.length), d[i]'hi ∈ ca ↔ i = 0 ∨ i = i1 ∨ i = i2 := by
    intro i hi
    have : i ∈ Ia ↔ i = 0 ∨ i = i1 ∨ i = i2 := by rw [hIa_eq]; simp
    rw [← this]; simp [Ia, hi]
  have hgap_win : ∀ (r g : ℕ) (_hr : r < d.length) (_hg0 : 0 < g) (hgL : g < d.length),
      (let d' := d.rotate r
       d'[0]'(by simp [d']; have := hd.1; omega) ∈ ca ∧
       d'[g]'(by simp [d']; omega) ∈ ca ∧
       (∀ t (ht : t < d'.length), 0 < t → t < g → d'[t]'ht ∉ ca) ∧
       (∃ j, ∃ hj : j < d'.length, 0 < j ∧ j < g ∧ d'[j]'hj ∈ cb) ∧
       (∃ q, ∃ hq : q < d'.length, g < q ∧ d'[q]'hq ∈ cb)) →
      ∃ P : List (List V), P.length = 5 ∧ (∀ r ∈ P, IsLPath G r) ∧
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
          (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges ca : Multiset (Sym2 V)) +
            (cycleEdges cb : Multiset (Sym2 V)) + (cycleEdges cc : Multiset (Sym2 V)) := by
    intro r g hr hg0 hgL hdata
    dsimp only at hdata
    rcases hdata with ⟨h0a', hga', hnoa, ⟨j0, hj0, hj0_0, hj0_g, hj0_b⟩, ⟨q, hq, hgq, hqb⟩⟩
    let d' := d.rotate r
    have hd'_cyc : IsLCycle G d' := isLCycle_rotate hd r
    have hd'_edge : (cycleEdges d').Perm (cycleEdges c0) := (cycleEdges_rotate_perm d hd.1 r).trans hd_edge
    have hex_k : ∃ k, k < d'.length ∧ 0 < k ∧ k < g ∧ ∃ hk : k < d'.length, d'[k]'hk ∈ cb :=
      ⟨j0, hj0, hj0_0, hj0_g, hj0, hj0_b⟩
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hk_lt : k < d'.length := hk_spec.1
    have hk_0 : 0 < k := hk_spec.2.1
    have hk_g : k < g := hk_spec.2.2.1
    have hk_b : d'[k]'hk_lt ∈ cb := hk_spec.2.2.2.2
    have hk_min : ∀ t (ht : t < d'.length), 0 < t → t < k → d'[t]'ht ∉ ca ∧ d'[t]'ht ∉ cb := by
      intro t ht ht0 htk
      refine ⟨hnoa t ht ht0 (by omega), fun htb =>
        Nat.find_min hex_k htk ⟨ht, ht0, by omega, ht, htb⟩⟩
    have hwa_ne : d'[g]'(by simp [d']; omega) ≠ d'[0]'(by simp [d']; omega) :=
      fun h => by have := hd'_cyc.2.1.getElem_inj_iff.mp h; omega
    have hwb_ne : d'[q]'hq ≠ d'[k]'hk_lt :=
      fun h => by have := hd'_cyc.2.1.getElem_inj_iff.mp h; omega
    exact hl6b_gen ca cb cc hca hcb hcc hvab d' hd'_cyc hd'_edge k g q hk_0 hk_g hgq hq
      (triangle_nbrs_eq_erase hca hca3 h0a' hga' hwa_ne)
      (triangle_nbrs_eq_erase hcb hcb3 hk_b hqb hwb_ne)
      hk_min h0a' hk_b
  have hIb_disj : ∀ j ∈ Ib, j ≠ 0 ∧ j ≠ i1 ∧ j ≠ i2 := by
    intro j hj
    have hj_lt : j < d.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj_b : d[j]'hj_lt ∈ cb := (Finset.mem_filter.mp hj).2.2
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;>
      exact hvab _ ((hIa_mem_ca _ hj_lt).mpr (by tauto)) hj_b
  -- Single-gap helper: if on some rotation d' of c0 we have 0 < p1 < p2 < q0 < q1 < q2 < d'.length
  -- with d'[0], d'[p1], d'[p2] ∈ ca and d'[q0], d'[q1], d'[q2] ∈ cb, then L=10 and L6b applies to (ca, cc)!
  have hsingle_gap : ∀ (r : ℕ) (p1 p2 q0 q1 q2 : ℕ)
      (hp1 : 0 < p1) (hp12 : p1 < p2) (hp2q0 : p2 < q0)
      (hq01 : q0 < q1) (hq12 : q1 < q2) (hq2L : q2 < (d.rotate r).length),
      (d.rotate r)[0]'(by omega) ∈ ca → (d.rotate r)[p1]'(by omega) ∈ ca → (d.rotate r)[p2]'(by omega) ∈ ca →
      (d.rotate r)[q0]'(by omega) ∈ cb → (d.rotate r)[q1]'(by omega) ∈ cb → (d.rotate r)[q2]'(by omega) ∈ cb →
      ∃ P : List (List V), P.length = 5 ∧ (∀ s ∈ P, IsLPath G s) ∧
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
          (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges ca : Multiset (Sym2 V)) +
            (cycleEdges cb : Multiset (Sym2 V)) + (cycleEdges cc : Multiset (Sym2 V)) := by
    intro r p1 p2 q0 q1 q2 hp1 hp12 hp2q0 hq01 hq12 hq2L ha0' ha1' ha2' hb0' hb1' hb2'
    let d' := d.rotate r
    have hq2L' : q2 < d'.length := hq2L
    have hd'_cyc : IsLCycle G d' := isLCycle_rotate hd r
    have hd'_edge : (cycleEdges d').Perm (cycleEdges c0) := (cycleEdges_rotate_perm d hd.1 r).trans hd_edge
    have hd'_len_le : d'.length ≤ 10 := by simpa [d'] using hd_le10
    have hd'_disj_a : ∀ e, e ∈ cycleEdges d' → e ∉ cycleEdges ca := fun e he => hd0a e (hd'_edge.subset he)
    have hd'_disj_b : ∀ e, e ∈ cycleEdges d' → e ∉ cycleEdges cb := fun e he => hd0b e (hd'_edge.subset he)
    -- Non-adjacency of ca at 0, p1, p2 and cb at q0, q1, q2 on d'!
    have hna1 := (not_adj_on_cycle_of_edge_disj hd'_cyc hd'_disj_a hca3 hca (by omega) (by omega) ha0' ha1').1
    have hna2 := (not_adj_on_cycle_of_edge_disj hd'_cyc hd'_disj_a hca3 hca (by omega) (by omega) ha1' ha2').1
    have hnb1 := (not_adj_on_cycle_of_edge_disj hd'_cyc hd'_disj_b hcb3 hcb (by omega) (by omega) hb0' hb1').1
    have hnb2 := (not_adj_on_cycle_of_edge_disj hd'_cyc hd'_disj_b hcb3 hcb (by omega) (by omega) hb1' hb2').1
    -- This forces d'.length = 10, p1 = 2, p2 = 4, q0 = 5, q1 = 7, q2 = 9!
    have hL10 : d'.length = 10 := by omega
    have hp1_eq : p1 = 2 := by omega
    have hp2_eq : p2 = 4 := by omega
    have hq0_eq : q0 = 5 := by omega
    have hq1_eq : q1 = 7 := by omega
    have hq2_eq : q2 = 9 := by omega
    subst hp1_eq; subst hp2_eq; subst hq0_eq; subst hq1_eq; subst hq2_eq
    -- Since d'.length = 10 and Fintype.card V ≤ 10, d'.toFinset = Finset.univ!
    have hd'_univ : d'.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup hd'_cyc.2.1, hL10]
      have hge : 10 ≤ Fintype.card V := by
        have := Finset.card_le_univ d'.toFinset
        rw [List.toFinset_card_of_nodup hd'_cyc.2.1, hL10] at this
        exact this
      omega
    -- Moreover ca.toFinset = {d'[0], d'[2], d'[4]} and cb.toFinset = {d'[5], d'[7], d'[9]}!
    have hca_eq : ca.toFinset = {d'[0]'(by omega), d'[2]'(by omega), d'[4]'(by omega)} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]; rcases hx with rfl | rfl | rfl <;> assumption
      · rw [List.toFinset_card_of_nodup hca.2.1, hca3]
        have h02 : d'[0]'(by omega) ≠ d'[2]'(by omega) := fun h => by have := hd'_cyc.2.1.getElem_inj_iff.mp h; omega
        have h04 : d'[0]'(by omega) ≠ d'[4]'(by omega) := fun h => by have := hd'_cyc.2.1.getElem_inj_iff.mp h; omega
        have h24 : d'[2]'(by omega) ≠ d'[4]'(by omega) := fun h => by have := hd'_cyc.2.1.getElem_inj_iff.mp h; omega
        rw [Finset.card_insert_of_notMem (by simp [h02, h04]), Finset.card_pair h24]
    have hcb_eq : cb.toFinset = {d'[5]'(by omega), d'[7]'(by omega), d'[9]'(by omega)} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]; rcases hx with rfl | rfl | rfl <;> assumption
      · rw [List.toFinset_card_of_nodup hcb.2.1, hcb3]
        have h57 : d'[5]'(by omega) ≠ d'[7]'(by omega) := fun h => by have := hd'_cyc.2.1.getElem_inj_iff.mp h; omega
        have h59 : d'[5]'(by omega) ≠ d'[9]'(by omega) := fun h => by have := hd'_cyc.2.1.getElem_inj_iff.mp h; omega
        have h79 : d'[7]'(by omega) ≠ d'[9]'(by omega) := fun h => by have := hd'_cyc.2.1.getElem_inj_iff.mp h; omega
        rw [Finset.card_insert_of_notMem (by simp [h57, h59]), Finset.card_pair h79]
    -- Every vertex of cc lies in {d'[1], d'[3], d'[6], d'[8]}!
    have hcc_sub : cc.toFinset ⊆ {d'[1]'(by omega), d'[3]'(by omega), d'[6]'(by omega), d'[8]'(by omega)} := by
      intro x hx
      have hxd : x ∈ d' := List.mem_toFinset.mp (hd'_univ ▸ Finset.mem_univ x)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxd
      have hxcc : d'[idx]'hidx ∈ cc := List.mem_toFinset.mp hx
      have hnot_a : d'[idx]'hidx ∉ ca := fun h => hvac _ h hxcc
      have hnot_b : d'[idx]'hidx ∉ cb := fun h => hvbc _ h hxcc
      have hidx_ne : idx ≠ 0 ∧ idx ≠ 2 ∧ idx ≠ 4 ∧ idx ≠ 5 ∧ idx ≠ 7 ∧ idx ≠ 9 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
        · exact hnot_a ha0'
        · exact hnot_a ha1'
        · exact hnot_a ha2'
        · exact hnot_b hb0'
        · exact hnot_b hb1'
        · exact hnot_b hb2'
      have hcases : idx = 1 ∨ idx = 3 ∨ idx = 6 ∨ idx = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> simp
    -- Note |cc| ≥ 3, so at least one of d'[1], d'[3] is in cc! Wait: even better, check whether d'[1] ∈ cc;
    -- Wait: what if cc.length = 3 and d'[1] ∉ cc, so cc = {d'[3], d'[6], d'[8]}?!
    -- WHOA!! THANK GOODNESS LEAN CAUGHT THAT!! Let's check:
    -- If cc = {d'[3], d'[6], d'[8]} (a triangle!):
    --   Look at d'[2] ∈ ca and d'[3] ∈ cc (minimal arc [d'[2], d'[3]]!):
    --   Rotate d' by 2: d'' = d'.rotate 2!
    --   Then d''[0] = d'[2] ∈ ca, d''[1] = d'[3] ∈ cc, d''[2] = d'[4] ∈ ca,
    --   and cc \ {d'[3]} = {d'[6], d'[8]} sit at d''[4] and d''[6] — BOTH > 2!!
    --   Wait: d''[0] ∈ ca, d''[1] ∈ cc, d''[2] ∈ ca, and d''[4] ∈ cc (0 < 1 < 2 < 4 < 10)!!
    --   AND if d'[1] ∈ cc: take d'[0] ∈ ca, d'[1] ∈ cc, d'[2] ∈ ca, and any w ∈ cycNbrs cc d'[1] ⊆ {d'[3], d'[6], d'[8]} (all > 2)!!
    --   BOTH cases give 0 < 1 < 2 < q < 10 in ONE unified shot!!
    have hcase_cc : ∃ (r' : ℕ),
        let d'' := d'.rotate r'
        d''[0]'(by simp [d'']; omega) ∈ ca ∧ d''[1]'(by simp [d'']; omega) ∈ cc ∧
        d''[2]'(by simp [d'']; omega) ∈ ca ∧
        ∃ q, ∃ hq : q < d''.length, 2 < q ∧ d''[q]'hq ∈ cycNbrs cc (d''[1]'(by simp [d'']; omega)) := by
      by_cases h1in : d'[1]'(by omega) ∈ cc
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [cycNbrs_card_eq_two hcc h1in]; omega)
        have hw_cc : w ∈ cc.toFinset := cycNbrs_subset_toFinset hcc hw
        have hw_ne : w ≠ d'[1]'(by omega) := fun h => not_mem_cycNbrs_self hcc _ (h ▸ hw)
        have hw_mem := hcc_sub hw_cc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
        rcases hw_mem with h | h | h | h
        · exact absurd h hw_ne
        · exact ⟨0, by simp only [List.rotate_zero]; exact ha0',
            by simp only [List.rotate_zero]; exact h1in,
            by simp only [List.rotate_zero]; exact ha1',
            3, by simp [hL10], by omega, by simp only [List.rotate_zero]; rw [← h]; exact hw⟩
        · exact ⟨0, by simp only [List.rotate_zero]; exact ha0',
            by simp only [List.rotate_zero]; exact h1in,
            by simp only [List.rotate_zero]; exact ha1',
            6, by simp [hL10], by omega, by simp only [List.rotate_zero]; rw [← h]; exact hw⟩
        · exact ⟨0, by simp only [List.rotate_zero]; exact ha0',
            by simp only [List.rotate_zero]; exact h1in,
            by simp only [List.rotate_zero]; exact ha1',
            8, by simp [hL10], by omega, by simp only [List.rotate_zero]; rw [← h]; exact hw⟩
      · -- d'[1] ∉ cc, so cc.toFinset ⊆ {d'[3], d'[6], d'[8]}; since cc.length ≥ 3, ALL THREE are in cc!
        have hsub3 : cc.toFinset ⊆ {d'[3]'(by omega), d'[6]'(by omega), d'[8]'(by omega)} := by
          intro x hx
          have := hcc_sub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | h'
          · exact absurd (List.mem_toFinset.mp hx) h1in
          · exact h'
        have hcard3 : ({d'[3]'(by omega), d'[6]'(by omega), d'[8]'(by omega)} : Finset V).card ≤ 3 := by
          exact Finset.card_le_three
        have heq3 : cc.toFinset = {d'[3]'(by omega), d'[6]'(by omega), d'[8]'(by omega)} :=
          Finset.eq_of_subset_of_card_le hsub3 (by
            rw [List.toFinset_card_of_nodup hcc.2.1]; have := hcc.1; omega)
        have h3in : d'[3]'(by omega) ∈ cc := List.mem_toFinset.mp (heq3 ▸ by simp)
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [cycNbrs_card_eq_two hcc h3in]; omega)
        have hw_ne : w ≠ d'[3]'(by omega) := fun h => not_mem_cycNbrs_self hcc _ (h ▸ hw)
        have hw_mem : w ∈ ({d'[3]'(by omega), d'[6]'(by omega), d'[8]'(by omega)} : Finset V) :=
          heq3 ▸ cycNbrs_subset_toFinset hcc hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
        -- Rotate d' by 2: d''[0]=d'[2], d''[1]=d'[3], d''[2]=d'[4], d''[4]=d'[6], d''[6]=d'[8]!
        have hrot_get : ∀ t (ht : t < (d'.rotate 2).length) (hlt : 2 + t < 10),
            (d'.rotate 2)[t]'ht = d'[2 + t]'(by omega) := by
          intro t ht hlt
          rw [List.getElem_rotate]
          congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rcases hw_mem with h | h | h
        · exact absurd h hw_ne
        · refine ⟨2, ?_, ?_, ?_, 4, by simp [hL10], by omega, ?_⟩
          · rw [hrot_get 0 (by simp [hL10]) (by omega)]; exact ha1'
          · rw [hrot_get 1 (by simp [hL10]) (by omega)]; exact h3in
          · rw [hrot_get 2 (by simp [hL10]) (by omega)]; exact ha2'
          · rw [hrot_get 4 (by simp [hL10]) (by omega), hrot_get 1 (by simp [hL10]) (by omega)]; simpa [h] using hw
        · refine ⟨2, ?_, ?_, ?_, 6, by simp [hL10], by omega, ?_⟩
          · rw [hrot_get 0 (by simp [hL10]) (by omega)]; exact ha1'
          · rw [hrot_get 1 (by simp [hL10]) (by omega)]; exact h3in
          · rw [hrot_get 2 (by simp [hL10]) (by omega)]; exact ha2'
          · rw [hrot_get 6 (by simp [hL10]) (by omega), hrot_get 1 (by simp [hL10]) (by omega)]; simpa [h] using hw
    obtain ⟨r', h0a'', h1c'', h2a'', q, hq, h2q, hw_nbr⟩ := hcase_cc
    let d'' := d'.rotate r'
    have hd''_cyc : IsLCycle G d'' := isLCycle_rotate hd'_cyc r'
    have hd''_edge : (cycleEdges d'').Perm (cycleEdges c0) :=
      (cycleEdges_rotate_perm d' hd'_cyc.1 r').trans hd'_edge
    have hwa_ne : d''[2]'(by simp [d'']; omega) ≠ d''[0]'(by simp [d'']; omega) :=
      fun h => by have := hd''_cyc.2.1.getElem_inj_iff.mp h; omega
    obtain ⟨P, hPl, hPv, hPe⟩ := hl6b_gen ca cc cb hca hcc hcb hvac d'' hd''_cyc hd''_edge
      1 2 q (by omega) (by omega) h2q hq
      (triangle_nbrs_eq_erase hca hca3 h0a'' h2a'' hwa_ne)
      hw_nbr (fun t _ ht0 ht1 => by omega) h0a'' h1c''
    exact ⟨P, hPl, hPv, by rw [hPe]; ac_rfl⟩
  -- Helper: extract 3 sorted elements of Ib
  have hIb_sorted : ∃ j0 j1 j2 : ℕ, j0 < j1 ∧ j1 < j2 ∧ j2 < d.length ∧ Ib = {j0, j1, j2} := by
    have hIb_ne : Ib.Nonempty := Finset.card_pos.mp (by omega)
    let j0 := Ib.min' hIb_ne
    have hj0_mem : j0 ∈ Ib := Finset.min'_mem Ib hIb_ne
    have h2 : (Ib.erase j0).card = 2 := by rw [Finset.card_erase_of_mem hj0_mem, hIb_card]
    obtain ⟨s1, s2, hs12, hpair⟩ := Finset.card_eq_two.mp h2
    have hs1_mem : s1 ∈ Ib.erase j0 := by rw [hpair]; simp
    have hs2_mem : s2 ∈ Ib.erase j0 := by rw [hpair]; simp
    have hj0_le1 : j0 ≤ s1 := Finset.min'_le Ib s1 (Finset.mem_of_mem_erase hs1_mem)
    have hj0_le2 : j0 ≤ s2 := Finset.min'_le Ib s2 (Finset.mem_of_mem_erase hs2_mem)
    have hs1_ne : s1 ≠ j0 := (Finset.mem_erase.mp hs1_mem).1
    have hs2_ne : s2 ≠ j0 := (Finset.mem_erase.mp hs2_mem).1
    have hs1_lt : s1 < d.length := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs1_mem)).1
    have hs2_lt : s2 < d.length := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs2_mem)).1
    have hIb_eq : Ib = insert j0 {s1, s2} := by rw [← hpair, Finset.insert_erase hj0_mem]
    rcases lt_or_gt_of_ne hs12 with hlt | hgt
    · exact ⟨j0, s1, s2, by omega, hlt, hs2_lt, hIb_eq⟩
    · refine ⟨j0, s2, s1, by omega, hgt, hs1_lt, ?_⟩
      rw [hIb_eq, Finset.pair_comm]
  obtain ⟨j0, j1, j2, hj01, hj12, hj2L, hIb_eq⟩ := hIb_sorted
  have hj0_Ib : j0 ∈ Ib := by rw [hIb_eq]; simp
  have hj1_Ib : j1 ∈ Ib := by rw [hIb_eq]; simp
  have hj2_Ib : j2 ∈ Ib := by rw [hIb_eq]; simp
  have hj0_cb : d[j0]'(by omega) ∈ cb := (Finset.mem_filter.mp hj0_Ib).2.2
  have hj1_cb : d[j1]'(by omega) ∈ cb := (Finset.mem_filter.mp hj1_Ib).2.2
  have hj2_cb : d[j2]'hj2L ∈ cb := (Finset.mem_filter.mp hj2_Ib).2.2
  have hrot_mod : ∀ (r t : ℕ) (ht : t < (d.rotate r).length),
      (d.rotate r)[t]'ht = d[(r + t) % d.length]'(Nat.mod_lt _ (by have := hd.1; omega)) := by
    intro r t ht; rw [List.getElem_rotate]; congr 1; rw [Nat.add_comm]
  by_cases hG0 : ∃ j ∈ Ib, 0 < j ∧ j < i1
  · by_cases hG0_out : ∃ q ∈ Ib, i1 < q
    · obtain ⟨j, hj, hj0, hji1⟩ := hG0
      obtain ⟨q, hq, hi1q⟩ := hG0_out
      have hj_lt : j < d.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hq_lt : q < d.length := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      exact hgap_win 0 i1 (by omega) hi1_0 (by omega)
        ⟨by simp; exact (hIa_mem_ca 0 (by omega)).mpr (Or.inl rfl),
         by simp; exact (hIa_mem_ca i1 (by omega)).mpr (Or.inr (Or.inl rfl)),
         fun t ht ht0 hti1 => by
           simp only [List.rotate_zero] at ht ⊢
           intro h; rcases (hIa_mem_ca t ht).mp h with h1 | h2 | h3 <;> omega,
         ⟨j, by simpa using hj_lt, hj0, hji1, by simpa using (Finset.mem_filter.mp hj).2.2⟩,
         ⟨q, by simpa using hq_lt, hi1q, by simpa using (Finset.mem_filter.mp hq).2.2⟩⟩
    · -- ALL of Ib lies in (0, i1): rotate by i1 so ca = {0, i2-i1, L-i1} and Ib = {L-i1+j0, L-i1+j1, L-i1+j2}!
      push Not at hG0_out
      have h0j0 : 0 < j0 := by have := hIb_disj j0 hj0_Ib; omega
      have hj2i1 : j2 < i1 := by have := hIb_disj j2 hj2_Ib; have := hG0_out j2 hj2_Ib; omega
      refine hsingle_gap i1 (i2 - i1) (d.length - i1) (d.length - i1 + j0) (d.length - i1 + j1)
        (d.length - i1 + j2) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp; omega)
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hrot_mod]; simp only [add_zero, Nat.mod_eq_of_lt (show i1 < d.length by omega)]
        exact (hIa_mem_ca i1 (by omega)).mpr (Or.inr (Or.inl rfl))
      · rw [hrot_mod]; have hm : (i1 + (i2 - i1)) % d.length = i2 := by
          rw [Nat.add_sub_of_le (le_of_lt hi12), Nat.mod_eq_of_lt hi2_L]
        simp only [hm]; exact (hIa_mem_ca i2 hi2_L).mpr (Or.inr (Or.inr rfl))
      · rw [hrot_mod]; have hm : (i1 + (d.length - i1)) % d.length = 0 := by
          rw [Nat.add_sub_of_le (by omega), Nat.mod_self]
        simp only [hm]; exact (hIa_mem_ca 0 (by omega)).mpr (Or.inl rfl)
      · rw [hrot_mod]; have hm : (i1 + (d.length - i1 + j0)) % d.length = j0 := by
          rw [show i1 + (d.length - i1 + j0) = d.length + j0 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hm]; exact hj0_cb
      · rw [hrot_mod]; have hm : (i1 + (d.length - i1 + j1)) % d.length = j1 := by
          rw [show i1 + (d.length - i1 + j1) = d.length + j1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hm]; exact hj1_cb
      · rw [hrot_mod]; have hm : (i1 + (d.length - i1 + j2)) % d.length = j2 := by
          rw [show i1 + (d.length - i1 + j2) = d.length + j2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hm]; exact hj2_cb
  · push Not at hG0
    by_cases hG1 : ∃ j ∈ Ib, i1 < j ∧ j < i2
    · by_cases hG1_out : ∃ q ∈ Ib, i2 < q
      · obtain ⟨j, hj, hi1j, hji2⟩ := hG1
        obtain ⟨q, hq, hi2q⟩ := hG1_out
        have hj_lt : j < d.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hq_lt : q < d.length := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
        refine hgap_win i1 (i2 - i1) (by omega) (by omega) (by omega) ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hrot_mod]; simp only [add_zero, Nat.mod_eq_of_lt (show i1 < d.length by omega)]
          exact (hIa_mem_ca i1 (by omega)).mpr (Or.inr (Or.inl rfl))
        · rw [hrot_mod]
          have hm : (i1 + (i2 - i1)) % d.length = i2 := by rw [Nat.add_sub_of_le (le_of_lt hi12), Nat.mod_eq_of_lt hi2_L]
          simp only [hm]; exact (hIa_mem_ca i2 hi2_L).mpr (Or.inr (Or.inr rfl))
        · intro t ht ht0 htg
          rw [hrot_mod]
          have hm : (i1 + t) % d.length = i1 + t := Nat.mod_eq_of_lt (by omega)
          simp only [hm]
          intro h; rcases (hIa_mem_ca (i1 + t) (by omega)).mp h with h1 | h2 | h3 <;> omega
        · refine ⟨j - i1, by simp; omega, by omega, by omega, ?_⟩
          rw [hrot_mod]
          have hm : (i1 + (j - i1)) % d.length = j := by rw [Nat.add_sub_of_le (le_of_lt hi1j), Nat.mod_eq_of_lt hj_lt]
          simp only [hm]; exact (Finset.mem_filter.mp hj).2.2
        · refine ⟨q - i1, by simp; omega, by omega, ?_⟩
          rw [hrot_mod]
          have hm : (i1 + (q - i1)) % d.length = q := by rw [Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt hq_lt]
          simp only [hm]; exact (Finset.mem_filter.mp hq).2.2
      · -- ALL of Ib lies in (i1, i2): rotate by i2 so ca = {0, L-i2, L-i2+i1} and Ib = {L-i2+j0, L-i2+j1, L-i2+j2}!
        push Not at hG1_out
        have hi1j0 : i1 < j0 := by have := hIb_disj j0 hj0_Ib; have := hG0 j0 hj0_Ib; omega
        have hj2i2 : j2 < i2 := by have := hIb_disj j2 hj2_Ib; have := hG1_out j2 hj2_Ib; omega
        refine hsingle_gap i2 (d.length - i2) (d.length - i2 + i1) (d.length - i2 + j0)
          (d.length - i2 + j1) (d.length - i2 + j2) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by simp; omega) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hrot_mod]; simp only [add_zero, Nat.mod_eq_of_lt hi2_L]
          exact (hIa_mem_ca i2 hi2_L).mpr (Or.inr (Or.inr rfl))
        · rw [hrot_mod]; have hm : (i2 + (d.length - i2)) % d.length = 0 := by
            rw [Nat.add_sub_of_le (by omega), Nat.mod_self]
          simp only [hm]; exact (hIa_mem_ca 0 (by omega)).mpr (Or.inl rfl)
        · rw [hrot_mod]; have hm : (i2 + (d.length - i2 + i1)) % d.length = i1 := by
            rw [show i2 + (d.length - i2 + i1) = d.length + i1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hm]; exact (hIa_mem_ca i1 (by omega)).mpr (Or.inr (Or.inl rfl))
        · rw [hrot_mod]; have hm : (i2 + (d.length - i2 + j0)) % d.length = j0 := by
            rw [show i2 + (d.length - i2 + j0) = d.length + j0 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hm]; exact hj0_cb
        · rw [hrot_mod]; have hm : (i2 + (d.length - i2 + j1)) % d.length = j1 := by
            rw [show i2 + (d.length - i2 + j1) = d.length + j1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hm]; exact hj1_cb
        · rw [hrot_mod]; have hm : (i2 + (d.length - i2 + j2)) % d.length = j2 := by
            rw [show i2 + (d.length - i2 + j2) = d.length + j2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hm]; exact hj2_cb
    · -- ALL of Ib lies in (i2, L): rotate by 0!
      push Not at hG1
      have hi2j0 : i2 < j0 := by
        have := hIb_disj j0 hj0_Ib; have := hG0 j0 hj0_Ib; have := hG1 j0 hj0_Ib; omega
      exact hsingle_gap 0 i1 i2 j0 j1 j2 hi1_0 hi12 hi2j0 hj01 hj12 (by simpa using hj2L)
        (by simpa using (hIa_mem_ca 0 (by omega)).mpr (Or.inl rfl))
        (by simpa using (hIa_mem_ca i1 (by omega)).mpr (Or.inr (Or.inl rfl)))
        (by simpa using (hIa_mem_ca i2 hi2_L).mpr (Or.inr (Or.inr rfl)))
        (by simpa using hj0_cb) (by simpa using hj1_cb) (by simpa using hj2_cb)

/-- Four connected edge-disjoint cycles on n <= 10 vertices decompose into 5 simple paths! -/
lemma four_cycles_connected_to_five_paths [Fintype V] {G : SimpleGraph V}
    (hn : Fintype.card V ≤ 10) (hconn : G.Connected)
    {c0 c1 c2 c3 : List V}
    (hD : IsDecomp G [] [c0, c1, c2, c3]) :
    ∃ P : List (List V), P.length = 5 ∧ IsDecomp G P [] := by
  have hc0 : IsLCycle G c0 := hD.2.1 c0 (by simp)
  have hc1 : IsLCycle G c1 := hD.2.1 c1 (by simp)
  have hc2 : IsLCycle G c2 := hD.2.1 c2 (by simp)
  have hc3 : IsLCycle G c3 := hD.2.1 c3 (by simp)
  have hedge_sum : (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges c1 : Multiset (Sym2 V)) +
      (cycleEdges c2 : Multiset (Sym2 V)) + (cycleEdges c3 : Multiset (Sym2 V)) =
      G.edgeSet.toFinite.toFinset.val := by
    have := hD.2.2
    unfold decompEdgeList at this
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_nil,
      ← Multiset.coe_add] at this
    simpa [add_assoc] using this
  -- Pairwise edge-disjointness of c0, c1, c2, c3 from Nodup of G.edgeSet.toFinite.toFinset.val
  have hnod_all : ((cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges c1 : Multiset (Sym2 V)) +
      (cycleEdges c2 : Multiset (Sym2 V)) + (cycleEdges c3 : Multiset (Sym2 V))).Nodup := by
    rw [hedge_sum]; exact G.edgeSet.toFinite.toFinset.nodup
  have hdisj_ms : ∀ {s t : Multiset (Sym2 V)}, (s + t).Nodup → ∀ e, e ∈ s → e ∉ t := by
    intro s t hnd e hes het
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd).2.2 hes het
  have hd01 : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c1 := fun e h1 h2 =>
    hdisj_ms (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnod_all).1).1 e h1 h2
  have hd02 : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c2 := fun e h1 h2 =>
    hdisj_ms (Multiset.nodup_add.mp hnod_all).1 e (Multiset.mem_add.mpr (Or.inl h1)) h2
  have hd03 : ∀ e, e ∈ cycleEdges c0 → e ∉ cycleEdges c3 := fun e h1 h2 =>
    hdisj_ms hnod_all e (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))) h2
  have hd12 : ∀ e, e ∈ cycleEdges c1 → e ∉ cycleEdges c2 := fun e h1 h2 =>
    hdisj_ms (Multiset.nodup_add.mp hnod_all).1 e (Multiset.mem_add.mpr (Or.inr h1)) h2
  have hd13 : ∀ e, e ∈ cycleEdges c1 → e ∉ cycleEdges c3 := fun e h1 h2 =>
    hdisj_ms hnod_all e (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr h1)))) h2
  have hd23 : ∀ e, e ∈ cycleEdges c2 → e ∉ cycleEdges c3 := fun e h1 h2 =>
    hdisj_ms hnod_all e (Multiset.mem_add.mpr (Or.inr h1)) h2
  -- Helper to lift a 5-path multiset decomposition to IsDecomp G P []
  have hfinish : ∀ (P : List (List V)), P.length = 5 → (∀ p ∈ P, IsLPath G p) →
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges c1 : Multiset (Sym2 V)) +
          (cycleEdges c2 : Multiset (Sym2 V)) + (cycleEdges c3 : Multiset (Sym2 V)) →
      ∃ P' : List (List V), P'.length = 5 ∧ IsDecomp G P' [] := by
    intro P hPl hPv hPe
    refine ⟨P, hPl, hPv, fun c hc => by simp at hc, ?_⟩
    unfold decompEdgeList
    simp only [List.flatMap_nil, List.append_nil]
    rw [hPe, hedge_sum]
  -- Connectivity helper: for any nonempty proper subset of {c0, c1, c2, c3}, some edge crosses,
  -- hence their vertex unions MUST intersect!
  have hcut : ∀ (A B : List (List V)),
      (A ++ B).Perm [c0, c1, c2, c3] → A ≠ [] → B ≠ [] →
      ∃ a ∈ A, ∃ b ∈ B, (a.toFinset ∩ b.toFinset).Nonempty := by
    intro A B hperm hA hB
    by_contra hdisj
    let VA : Finset V := A.foldr (fun c acc => c.toFinset ∪ acc) ∅
    let VB : Finset V := B.foldr (fun c acc => c.toFinset ∪ acc) ∅
    have hmem_fold : ∀ (L : List (List V)) (v : V),
        v ∈ L.foldr (fun c acc => c.toFinset ∪ acc) ∅ ↔ ∃ c ∈ L, v ∈ c := by
      intro L v; induction L with
      | nil => simp
      | cons c t ih => simp [ih]
    have hVA_ne : VA.Nonempty := by
      cases hAeq : A with
      | nil => exact absurd hAeq hA
      | cons a t =>
        have ha : IsLCycle G a := hD.2.1 a (hperm.subset (by rw [hAeq]; simp))
        have hane : a ≠ [] := by intro h; have := ha.1; rw [h] at this; simp at this
        exact ⟨a.head hane, (hmem_fold A _).mpr ⟨a, by rw [hAeq]; simp, List.head_mem hane⟩⟩
    have hVB_ne : VB.Nonempty := by
      cases hBeq : B with
      | nil => exact absurd hBeq hB
      | cons b t =>
        have hb : IsLCycle G b := hD.2.1 b (hperm.subset (by rw [hBeq]; simp))
        have hbne : b ≠ [] := by intro h; have := hb.1; rw [h] at this; simp at this
        exact ⟨b.head hbne, (hmem_fold B _).mpr ⟨b, by rw [hBeq]; simp, List.head_mem hbne⟩⟩
    obtain ⟨u, hu⟩ := hVA_ne
    obtain ⟨v, hv⟩ := hVB_ne
    obtain ⟨w⟩ := hconn u v
    have hv_not : v ∉ VA := by
      intro hvA
      obtain ⟨a, haA, hva⟩ := (hmem_fold A v).mp hvA
      obtain ⟨b, hbB, hvb⟩ := (hmem_fold B v).mp hv
      exact hdisj ⟨a, haA, b, hbB, ⟨v, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hva, List.mem_toFinset.mpr hvb⟩⟩⟩
    have hcross : ∃ x y : V, G.Adj x y ∧ x ∈ VA ∧ y ∉ VA := by
      clear * - hu hv_not w
      induction w with
      | nil => exact absurd hu hv_not
      | @cons p q r hpq rest ih =>
        by_cases hq : q ∈ VA
        · exact ih hq hv_not
        · exact ⟨p, q, hpq, hu, hq⟩
    obtain ⟨x, y, hxy, hxVA, hyVA⟩ := hcross
    have he_mem : s(x, y) ∈ G.edgeSet.toFinite.toFinset.val := (Set.Finite.mem_toFinset _).mpr hxy
    rw [← hedge_sum] at he_mem
    have he_in_4 : ∃ c ∈ [c0, c1, c2, c3], s(x, y) ∈ cycleEdges c := by
      simp only [Multiset.mem_add, Multiset.mem_coe] at he_mem
      rcases he_mem with ((h | h) | h) | h
      · exact ⟨c0, by simp, h⟩
      · exact ⟨c1, by simp, h⟩
      · exact ⟨c2, by simp, h⟩
      · exact ⟨c3, by simp, h⟩
    obtain ⟨c, hc4, hxy_c⟩ := he_in_4
    have hc_cyc : IsLCycle G c := hD.2.1 c hc4
    have hx_c : x ∈ c := List.mem_toFinset.mp (cycNbrs_subset_toFinset hc_cyc (mem_cycNbrs.mpr (by rwa [Sym2.eq_swap])))
    have hy_c : y ∈ c := List.mem_toFinset.mp (cycNbrs_subset_toFinset hc_cyc (mem_cycNbrs.mpr hxy_c))
    have hc_AB : c ∈ A ∨ c ∈ B := List.mem_append.mp (hperm.symm.subset hc4)
    rcases hc_AB with hcA | hcB
    · exact hyVA ((hmem_fold A y).mpr ⟨c, hcA, hy_c⟩)
    · obtain ⟨a, haA, hxa⟩ := (hmem_fold A x).mp hxVA
      exact hdisj ⟨a, haA, c, hcB, ⟨x, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxa, List.mem_toFinset.mpr hx_c⟩⟩⟩
  -- Matching case helper: if (a0, a1) intersect AND (a2, a3) intersect -> 5 paths!
  have hmatching : ∀ (a0 a1 a2 a3 : List V),
      [a0, a1, a2, a3].Perm [c0, c1, c2, c3] →
      IsLCycle G a0 → IsLCycle G a1 → IsLCycle G a2 → IsLCycle G a3 →
      (∀ e, e ∈ cycleEdges a0 → e ∉ cycleEdges a1) →
      (∀ e, e ∈ cycleEdges a0 → e ∉ cycleEdges a2) →
      (∀ e, e ∈ cycleEdges a0 → e ∉ cycleEdges a3) →
      (∀ e, e ∈ cycleEdges a1 → e ∉ cycleEdges a2) →
      (∀ e, e ∈ cycleEdges a1 → e ∉ cycleEdges a3) →
      (∀ e, e ∈ cycleEdges a2 → e ∉ cycleEdges a3) →
      (a0.toFinset ∩ a1.toFinset).Nonempty →
      (a2.toFinset ∩ a3.toFinset).Nonempty →
      ∃ P : List (List V), P.length = 5 ∧ IsDecomp G P [] := by
    intro a0 a1 a2 a3 hperm ha0 ha1 ha2 ha3 h01 h02 h03 h12 h13 h23 hm01 hm23
    have hperm_edges : (cycleEdges a0 : Multiset (Sym2 V)) + (cycleEdges a1 : Multiset (Sym2 V)) +
        (cycleEdges a2 : Multiset (Sym2 V)) + (cycleEdges a3 : Multiset (Sym2 V)) =
        (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges c1 : Multiset (Sym2 V)) +
          (cycleEdges c2 : Multiset (Sym2 V)) + (cycleEdges c3 : Multiset (Sym2 V)) := by
      have hms := (hperm.map (fun c => (cycleEdges c : Multiset (Sym2 V)))).sum_eq
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hms
      simpa [add_assoc] using hms
    -- Subcase 1: |V0 ∩ V1| ≤ 2 -> L3 + C2!
    by_cases hle01 : (a0.toFinset ∩ a1.toFinset).card ≤ 2
    · obtain ⟨P1, hP1l, hP1v, hP1e⟩ :=
        two_cycles_small_inter_to_two_paths ha0 ha1 h01 (Finset.card_pos.mpr hm01) hle01
      obtain ⟨x, hx⟩ := hm23
      obtain ⟨P2, hP2l, hP2v, hP2e⟩ :=
        two_cycles_inter_to_three_paths ha2 ha3 h23
          (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1)
          (List.mem_toFinset.mp (Finset.mem_inter.mp hx).2)
      refine hfinish (P1 ++ P2) (by simp [hP1l, hP2l])
        (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hP1v p h; exact hP2v p h) ?_
      rw [List.flatMap_append, ← Multiset.coe_add, hP1e, hP2e, ← hperm_edges]; ac_rfl
    -- Subcase 2: |V2 ∩ V3| ≤ 2 -> L3 + C2!
    by_cases hle23 : (a2.toFinset ∩ a3.toFinset).card ≤ 2
    · obtain ⟨P1, hP1l, hP1v, hP1e⟩ :=
        two_cycles_small_inter_to_two_paths ha2 ha3 h23 (Finset.card_pos.mpr hm23) hle23
      obtain ⟨x, hx⟩ := hm01
      obtain ⟨P2, hP2l, hP2v, hP2e⟩ :=
        two_cycles_inter_to_three_paths ha0 ha1 h01
          (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1)
          (List.mem_toFinset.mp (Finset.mem_inter.mp hx).2)
      refine hfinish (P1 ++ P2) (by simp [hP1l, hP2l])
        (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hP1v p h; exact hP2v p h) ?_
      rw [List.flatMap_append, ← Multiset.coe_add, hP1e, hP2e, ← hperm_edges]; ac_rfl
    -- Subcase 3: |X01| ≥ 3 and |X23| ≥ 3!
    have hX01_3 : 3 ≤ (a0.toFinset ∩ a1.toFinset).card := by omega
    have hX23_3 : 3 ≤ (a2.toFinset ∩ a3.toFinset).card := by omega
    let U01 := (a0.toFinset ∩ a1.toFinset).biUnion (fun x => cycNbrs a0 x ∪ cycNbrs a1 x)
    let U23 := (a2.toFinset ∩ a3.toFinset).biUnion (fun x => cycNbrs a2 x ∪ cycNbrs a3 x)
    by_cases hUinter : (U01 ∩ U23).Nonempty
    · -- 2-edge rainbow at w ∈ U01 ∩ U23 -> 5 paths!
      obtain ⟨w, hw⟩ := hUinter
      obtain ⟨x, hx01, hwx⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hw).1
      obtain ⟨y, hy23, hwy⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hw).2
      have hx0 : x ∈ a0 := List.mem_toFinset.mp (Finset.mem_inter.mp hx01).1
      have hx1 : x ∈ a1 := List.mem_toFinset.mp (Finset.mem_inter.mp hx01).2
      have hy2 : y ∈ a2 := List.mem_toFinset.mp (Finset.mem_inter.mp hy23).1
      have hy3 : y ∈ a3 := List.mem_toFinset.mp (Finset.mem_inter.mp hy23).2
      rw [Finset.mem_union] at hwx hwy
      rcases hwx with hwx0 | hwx1 <;> rcases hwy with hwy2 | hwy3
      · -- (a1, a0, a2, a3)
        rw [mem_cycNbrs] at hwx0 hwy2
        rw [Sym2.eq_swap] at hwy2
        obtain ⟨P, hPl, hPv, hPe⟩ := rainbow2_to_five_paths ha1 ha0 ha2 ha3
          (fun e h1 h2 => h01 e h2 h1) h12 h13 h02 h03 h23 hx1 hy3 hwx0 hwy2
        exact hfinish P hPl hPv (by rw [hPe, ← hperm_edges]; ac_rfl)
      · -- (a1, a0, a3, a2)
        rw [mem_cycNbrs] at hwx0 hwy3
        rw [Sym2.eq_swap] at hwy3
        obtain ⟨P, hPl, hPv, hPe⟩ := rainbow2_to_five_paths ha1 ha0 ha3 ha2
          (fun e h1 h2 => h01 e h2 h1) h13 h12 h03 h02 (fun e h1 h2 => h23 e h2 h1) hx1 hy2 hwx0 hwy3
        exact hfinish P hPl hPv (by rw [hPe, ← hperm_edges]; ac_rfl)
      · -- (a0, a1, a2, a3)
        rw [mem_cycNbrs] at hwx1 hwy2
        rw [Sym2.eq_swap] at hwy2
        obtain ⟨P, hPl, hPv, hPe⟩ := rainbow2_to_five_paths ha0 ha1 ha2 ha3
          h01 h02 h03 h12 h13 h23 hx0 hy3 hwx1 hwy2
        exact hfinish P hPl hPv (by rw [hPe, ← hperm_edges])
      · -- (a0, a1, a3, a2)
        rw [mem_cycNbrs] at hwx1 hwy3
        rw [Sym2.eq_swap] at hwy3
        obtain ⟨P, hPl, hPv, hPe⟩ := rainbow2_to_five_paths ha0 ha1 ha3 ha2
          h01 h03 h02 h13 h12 (fun e h1 h2 => h23 e h2 h1) hx0 hy2 hwx1 hwy3
        exact hfinish P hPl hPv (by rw [hPe, ← hperm_edges]; ac_rfl)
    · -- Disjoint U01 U23: apply card_U_ge_six to both pairs -> contradiction with hcut!
      exfalso
      have hdisjU : Disjoint U01 U23 := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hUinter)
      have hsumU : U01.card + U23.card ≤ 10 := by
        have := Finset.card_le_univ (U01 ∪ U23)
        rw [Finset.card_union_of_disjoint hdisjU] at this
        omega
      have hc01 := card_U_ge_six ha0 ha1 h01 hX01_3
      have hc23 := card_U_ge_six ha2 ha3 h23 hX23_3
      dsimp only at hc01 hc23
      change 6 ≤ U01.card ∨ (U01.card = 5 ∧ a0.toFinset ⊆ U01 ∧ a1.toFinset ⊆ U01) at hc01
      change 6 ≤ U23.card ∨ (U23.card = 5 ∧ a2.toFinset ⊆ U23 ∧ a3.toFinset ⊆ U23) at hc23
      rcases hc01 with h6 | ⟨h5a, hsub0, hsub1⟩
      · rcases hc23 with h6' | ⟨h5b, _, _⟩ <;> omega
      · rcases hc23 with h6' | ⟨h5b, hsub2, hsub3⟩
        · omega
        · -- a0, a1 ⊆ U01 and a2, a3 ⊆ U23 with Disjoint U01 U23 -> contradicts hcut [a0, a1] [a2, a3]!
          obtain ⟨a, haA, b, hbB, ⟨v, hv⟩⟩ := hcut [a0, a1] [a2, a3] hperm (by simp) (by simp)
          have hv01 : v ∈ U01 := by
            have hva := (Finset.mem_inter.mp hv).1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at haA
            rcases haA with rfl | rfl
            · exact hsub0 hva
            · exact hsub1 hva
          have hv23 : v ∈ U23 := by
            have hvb := (Finset.mem_inter.mp hv).2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hbB
            rcases hbB with rfl | rfl
            · exact hsub2 hvb
            · exact hsub3 hvb
          exact Finset.disjoint_left.mp hdisjU hv01 hv23
  -- Now dispatch: check the 3 possible perfect matchings of {0,1,2,3}!
  by_cases m1 : (c0.toFinset ∩ c1.toFinset).Nonempty ∧ (c2.toFinset ∩ c3.toFinset).Nonempty
  · exact hmatching c0 c1 c2 c3 (List.Perm.refl _) hc0 hc1 hc2 hc3 hd01 hd02 hd03 hd12 hd13 hd23 m1.1 m1.2
  by_cases m2 : (c0.toFinset ∩ c2.toFinset).Nonempty ∧ (c1.toFinset ∩ c3.toFinset).Nonempty
  · refine hmatching c0 c2 c1 c3 ?_ hc0 hc2 hc1 hc3 hd02 hd01 hd03
      (fun e h1 h2 => hd12 e h2 h1) hd23 hd13 m2.1 m2.2
    exact List.Perm.cons c0 (List.Perm.swap c1 c2 [c3])
  by_cases m3 : (c0.toFinset ∩ c3.toFinset).Nonempty ∧ (c1.toFinset ∩ c2.toFinset).Nonempty
  · refine hmatching c0 c3 c1 c2 ?_ hc0 hc3 hc1 hc2 hd03 hd01 hd02
      (fun e h1 h2 => hd13 e h2 h1) (fun e h1 h2 => hd23 e h2 h1) hd12 m3.1 m3.2
    exact List.Perm.cons c0 ((List.Perm.swap c1 c3 [c2]).trans (List.Perm.cons c1 (List.Perm.swap c2 c3 [])))
  -- No perfect matching -> Γ is a star K_{1,3}! Find which cycle is the center.
  -- Helper: check if a given center c_ctr meets all three leaves and leaves are pairwise disjoint!
  have hstar_dispatch : ∀ (r0 r1 r2 r3 : List V),
      [r0, r1, r2, r3].Perm [c0, c1, c2, c3] →
      IsLCycle G r0 → IsLCycle G r1 → IsLCycle G r2 → IsLCycle G r3 →
      (∀ e, e ∈ cycleEdges r0 → e ∉ cycleEdges r1) →
      (∀ e, e ∈ cycleEdges r0 → e ∉ cycleEdges r2) →
      (∀ e, e ∈ cycleEdges r0 → e ∉ cycleEdges r3) →
      ¬ (r1.toFinset ∩ r2.toFinset).Nonempty →
      ¬ (r1.toFinset ∩ r3.toFinset).Nonempty →
      ¬ (r2.toFinset ∩ r3.toFinset).Nonempty →
      ∃ P : List (List V), P.length = 5 ∧ IsDecomp G P [] := by
    intro r0 r1 r2 r3 hperm hr0 hr1 hr2 hr3 h01 h02 h03 hd12' hd13' hd23'
    have hv12 : ∀ x, x ∈ r1 → x ∉ r2 := fun x h1 h2 => hd12' ⟨x, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2⟩⟩
    have hv13 : ∀ x, x ∈ r1 → x ∉ r3 := fun x h1 h3 => hd13' ⟨x, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h3⟩⟩
    have hv23 : ∀ x, x ∈ r2 → x ∉ r3 := fun x h2 h3 => hd23' ⟨x, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h2, List.mem_toFinset.mpr h3⟩⟩
    have hm1 : (r0.toFinset ∩ r1.toFinset).Nonempty := by
      obtain ⟨a, ha, b, hb, hne⟩ := hcut [r1] [r0, r2, r3]
        ((List.Perm.swap r0 r1 [r2, r3]).trans hperm) (by simp) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      subst ha
      rcases hb with rfl | rfl | rfl
      · rwa [Finset.inter_comm]
      · exact absurd hne hd12'
      · exact absurd hne hd13'
    have hm2 : (r0.toFinset ∩ r2.toFinset).Nonempty := by
      obtain ⟨a, ha, b, hb, hne⟩ := hcut [r2] [r0, r1, r3]
        (((List.Perm.swap r0 r2 [r1, r3]).trans (List.Perm.cons r0 (List.Perm.swap r1 r2 [r3]))).trans hperm)
        (by simp) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      subst ha
      rcases hb with rfl | rfl | rfl
      · rwa [Finset.inter_comm]
      · exact absurd (by rwa [Finset.inter_comm]) hd12'
      · exact absurd hne hd23'
    have hm3 : (r0.toFinset ∩ r3.toFinset).Nonempty := by
      obtain ⟨a, ha, b, hb, hne⟩ := hcut [r3] [r0, r1, r2]
        (((List.Perm.swap r0 r3 [r1, r2]).trans
          (List.Perm.cons r0 ((List.Perm.swap r1 r3 [r2]).trans
            (List.Perm.cons r1 (List.Perm.swap r2 r3 []))))).trans hperm)
        (by simp) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      subst ha
      rcases hb with rfl | rfl | rfl
      · rwa [Finset.inter_comm]
      · exact absurd (by rwa [Finset.inter_comm]) hd13'
      · exact absurd (by rwa [Finset.inter_comm]) hd23'
    obtain ⟨P, hPl, hPv, hPe⟩ := star_K13_four_cycles hn hr0 hr1 hr2 hr3 h01 h02 h03 hv12 hv13 hv23 hm1 hm2 hm3
    have hperm_edges : (cycleEdges r0 : Multiset (Sym2 V)) + (cycleEdges r1 : Multiset (Sym2 V)) +
        (cycleEdges r2 : Multiset (Sym2 V)) + (cycleEdges r3 : Multiset (Sym2 V)) =
        (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges c1 : Multiset (Sym2 V)) +
          (cycleEdges c2 : Multiset (Sym2 V)) + (cycleEdges c3 : Multiset (Sym2 V)) := by
      have hms := (hperm.map (fun c => (cycleEdges c : Multiset (Sym2 V)))).sum_eq
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hms
      simpa [add_assoc] using hms
    exact hfinish P hPl hPv (hPe.trans hperm_edges)
  -- Check the 6 pairs on {0,1,2,3}: since m1, m2, m3 all fail and Γ is connected, one of 0,1,2,3 is a star center!
  by_cases e01 : (c0.toFinset ∩ c1.toFinset).Nonempty
  · have ne23 : ¬ (c2.toFinset ∩ c3.toFinset).Nonempty := fun h => m1 ⟨e01, h⟩
    by_cases e02 : (c0.toFinset ∩ c2.toFinset).Nonempty
    · have ne13 : ¬ (c1.toFinset ∩ c3.toFinset).Nonempty := fun h => m2 ⟨e02, h⟩
      by_cases e12 : (c1.toFinset ∩ c2.toFinset).Nonempty
      · -- c0, c1, c2 form a triangle; c3 must connect to one of them (contradicting ne13, ne23, m3!)
        have ne03 : ¬ (c0.toFinset ∩ c3.toFinset).Nonempty := fun h => m3 ⟨h, e12⟩
        exfalso
        obtain ⟨a, ha, b, hb, hne⟩ := hcut [c3] [c0, c1, c2]
          ((List.Perm.swap c0 c3 [c1, c2]).trans (List.Perm.cons c0
            ((List.Perm.swap c1 c3 [c2]).trans (List.Perm.cons c1 (List.Perm.swap c2 c3 [])))))
          (by simp) (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; subst ha
        rcases hb with rfl | rfl | rfl
        · exact ne03 (by rwa [Finset.inter_comm])
        · exact ne13 (by rwa [Finset.inter_comm])
        · exact ne23 (by rwa [Finset.inter_comm])
      · -- Star centered at c0!
        exact hstar_dispatch c0 c1 c2 c3 (List.Perm.refl _) hc0 hc1 hc2 hc3 hd01 hd02 hd03 e12 ne13 ne23
    · -- e01, ¬e23, ¬e02: c2 must meet c1 (by hcut [c2] [c0, c1, c3]) -> then ¬e03 -> star at c1!
      have e12 : (c1.toFinset ∩ c2.toFinset).Nonempty := by
        obtain ⟨a, ha, b, hb, hne⟩ := hcut [c2] [c0, c1, c3]
          ((List.Perm.swap c0 c2 [c1, c3]).trans (List.Perm.cons c0 (List.Perm.swap c1 c2 [c3])))
          (by simp) (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; subst ha
        rcases hb with rfl | rfl | rfl
        · exact absurd (by rwa [Finset.inter_comm]) e02
        · rwa [Finset.inter_comm]
        · exact absurd hne ne23
      have ne03 : ¬ (c0.toFinset ∩ c3.toFinset).Nonempty := fun h => m3 ⟨h, e12⟩
      exact hstar_dispatch c1 c0 c2 c3 (List.Perm.swap c0 c1 [c2, c3]) hc1 hc0 hc2 hc3
        (fun e h1 h2 => hd01 e h2 h1) hd12 hd13 e02 ne03 ne23
  · -- ¬e01: c0 must meet c2 or c3!
    by_cases e02 : (c0.toFinset ∩ c2.toFinset).Nonempty
    · have ne13 : ¬ (c1.toFinset ∩ c3.toFinset).Nonempty := fun h => m2 ⟨e02, h⟩
      by_cases e03 : (c0.toFinset ∩ c3.toFinset).Nonempty
      · have ne12 : ¬ (c1.toFinset ∩ c2.toFinset).Nonempty := fun h => m3 ⟨e03, h⟩
        -- c1 has NO edge to c0, c2, or c3 -> contradicts hcut [c1] [c0, c2, c3]!
        exfalso
        obtain ⟨a, ha, b, hb, hne⟩ := hcut [c1] [c0, c2, c3]
          (List.Perm.swap c0 c1 [c2, c3]) (by simp) (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; subst ha
        rcases hb with rfl | rfl | rfl
        · exact e01 (by rwa [Finset.inter_comm])
        · exact ne12 hne
        · exact ne13 hne
      · -- ¬e01, ¬e03, ¬e13 -> star centered at c2!
        exact hstar_dispatch c2 c0 c1 c3
          ((List.Perm.swap c0 c2 [c1, c3]).trans (List.Perm.cons c0 (List.Perm.swap c1 c2 [c3])))
          hc2 hc0 hc1 hc3 (fun e h1 h2 => hd02 e h2 h1) (fun e h1 h2 => hd12 e h2 h1) hd23
          e01 e03 ne13
    · -- ¬e01, ¬e02: c0 must meet c3 (by hcut [c0] [c1, c2, c3]) -> then ¬e12 -> star at c3!
      have e03 : (c0.toFinset ∩ c3.toFinset).Nonempty := by
        obtain ⟨a, ha, b, hb, hne⟩ := hcut [c0] [c1, c2, c3] (List.Perm.refl _) (by simp) (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; subst ha
        rcases hb with rfl | rfl | rfl
        · exact absurd hne e01
        · exact absurd hne e02
        · exact hne
      have ne12 : ¬ (c1.toFinset ∩ c2.toFinset).Nonempty := fun h => m3 ⟨e03, h⟩
      exact hstar_dispatch c3 c0 c1 c2
        ((List.Perm.swap c0 c3 [c1, c2]).trans (List.Perm.cons c0
          ((List.Perm.swap c1 c3 [c2]).trans (List.Perm.cons c1 (List.Perm.swap c2 c3 [])))))
        hc3 hc0 hc1 hc2 (fun e h1 h2 => hd03 e h2 h1) (fun e h1 h2 => hd13 e h2 h1)
        (fun e h1 h2 => hd23 e h2 h1) e01 e02 ne12

end GallaiR3H1R1H1



namespace GallaiR3H1R1H1

open GallaiLovaszR2H2R1H1
open scoped Sym2 Classical

variable {V : Type}

/-! ### Section 5: Unified Cycle-to-Path (c <= 4), Degree Dispatch, and OMA.solution -/

lemma edge_disj_of_cycle_decomp [Fintype V] {G : SimpleGraph V} {C : List (List V)}
    (hD : IsDecomp G [] C) {i j : Fin C.length} (hij : i ≠ j) :
    ∀ e, e ∈ cycleEdges (C[i.val]'i.isLt) → e ∉ cycleEdges (C[j.val]'j.isLt) := by
  have hflat : ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
      G.edgeSet.toFinite.toFinset.val := by
    have := hD.2.2; simpa [decompEdgeList] using this
  have hnod : (C.flatMap cycleEdges).Nodup := by
    rw [← Multiset.coe_nodup, hflat]
    exact G.edgeSet.toFinite.toFinset.nodup
  intro e hei hej
  have hcnt_le : (C.flatMap cycleEdges).count e ≤ 1 := List.nodup_iff_count_le_one.mp hnod e
  have hsum : (C.flatMap cycleEdges).count e =
      ∑ k : Fin C.length, (cycleEdges (C[k.val]'k.isLt)).count e := by
    clear * -
    induction C with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, List.count_append, ih]
      symm
      exact Fin.sum_univ_succ (fun k : Fin (t.length + 1) =>
        (cycleEdges ((a :: t)[k.val]'k.isLt)).count e)
  have h1 : 1 ≤ (cycleEdges (C[i.val]'i.isLt)).count e := List.count_pos_iff.mpr hei
  have h2 : 1 ≤ (cycleEdges (C[j.val]'j.isLt)).count e := List.count_pos_iff.mpr hej
  have hsub : ({i, j} : Finset (Fin C.length)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin C.length => (cycleEdges (C[k.val]'k.isLt)).count e) hsub
  rw [Finset.sum_pair hij] at hle
  omega

lemma cut_of_cycle_decomp [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {C A B : List (List V)} (hD : IsDecomp G [] C)
    (hperm : (A ++ B).Perm C) (hA : A ≠ []) (hB : B ≠ []) :
    ∃ a ∈ A, ∃ b ∈ B, (a.toFinset ∩ b.toFinset).Nonempty := by
  by_contra hdisj
  push Not at hdisj
  let VA : Finset V := A.foldr (fun c acc => c.toFinset ∪ acc) ∅
  let VB : Finset V := B.foldr (fun c acc => c.toFinset ∪ acc) ∅
  have hmem_fold : ∀ (L : List (List V)) (v : V),
      v ∈ L.foldr (fun c acc => c.toFinset ∪ acc) ∅ ↔ ∃ c ∈ L, v ∈ c := by
    intro L v; induction L with
    | nil => simp
    | cons c t ih => simp [ih]
  have hVA_ne : VA.Nonempty := by
    cases hAeq : A with
    | nil => exact absurd hAeq hA
    | cons a t =>
      have ha : IsLCycle G a := hD.2.1 a (hperm.subset (by rw [hAeq]; simp))
      have hane : a ≠ [] := by intro h; have := ha.1; rw [h] at this; simp at this
      exact ⟨a.head hane, (hmem_fold A _).mpr ⟨a, by rw [hAeq]; simp, List.head_mem hane⟩⟩
  have hVB_ne : VB.Nonempty := by
    cases hBeq : B with
    | nil => exact absurd hBeq hB
    | cons b t =>
      have hb : IsLCycle G b := hD.2.1 b (hperm.subset (by rw [hBeq]; simp))
      have hbne : b ≠ [] := by intro h; have := hb.1; rw [h] at this; simp at this
      exact ⟨b.head hbne, (hmem_fold B _).mpr ⟨b, by rw [hBeq]; simp, List.head_mem hbne⟩⟩
  obtain ⟨u, hu⟩ := hVA_ne
  obtain ⟨v, hv⟩ := hVB_ne
  obtain ⟨w⟩ := hconn u v
  have hv_not : v ∉ VA := by
    intro hvA
    obtain ⟨a, haA, hva⟩ := (hmem_fold A v).mp hvA
    obtain ⟨b, hbB, hvb⟩ := (hmem_fold B v).mp hv
    have hv_mem : v ∈ a.toFinset ∩ b.toFinset :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hva, List.mem_toFinset.mpr hvb⟩
    rw [hdisj a haA b hbB] at hv_mem
    exact Finset.notMem_empty v hv_mem
  have hcross : ∃ x y : V, G.Adj x y ∧ x ∈ VA ∧ y ∉ VA := by
    clear * - hu hv_not w
    induction w with
    | nil => exact absurd hu hv_not
    | @cons p q r hpq rest ih =>
      by_cases hq : q ∈ VA
      · exact ih hq hv_not
      · exact ⟨p, q, hpq, hu, hq⟩
  obtain ⟨x, y, hxy, hxVA, hyVA⟩ := hcross
  have hflat : ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
      G.edgeSet.toFinite.toFinset.val := by
    have := hD.2.2; simpa [decompEdgeList] using this
  have he_mem : s(x, y) ∈ C.flatMap cycleEdges := by
    have : s(x, y) ∈ ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) := by
      rw [hflat]; exact (Set.Finite.mem_toFinset _).mpr hxy
    exact Multiset.mem_coe.mp this
  rw [List.mem_flatMap] at he_mem
  obtain ⟨c, hcC, hxy_c⟩ := he_mem
  have hc_cyc : IsLCycle G c := hD.2.1 c hcC
  have hx_c : x ∈ c := List.mem_toFinset.mp (cycNbrs_subset_toFinset hc_cyc (mem_cycNbrs.mpr (by rwa [Sym2.eq_swap])))
  have hy_c : y ∈ c := List.mem_toFinset.mp (cycNbrs_subset_toFinset hc_cyc (mem_cycNbrs.mpr hxy_c))
  rcases List.mem_append.mp (hperm.symm.subset hcC) with hcA | hcB
  · exact hyVA ((hmem_fold A y).mpr ⟨c, hcA, hy_c⟩)
  · obtain ⟨a, haA, hxa⟩ := (hmem_fold A x).mp hxVA
    have hx_mem : x ∈ a.toFinset ∩ c.toFinset :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxa, List.mem_toFinset.mpr hx_c⟩
    rw [hdisj a haA c hcB] at hx_mem
    exact Finset.notMem_empty x hx_mem

/-- Unified Cycle-to-Path Theorem for 1 <= c <= 4 connected cycles on n <= 10 vertices. -/
lemma cycle_decomp_to_path_decomp [Fintype V] {G : SimpleGraph V}
    (hn : Fintype.card V ≤ 10) (hconn : G.Connected)
    {C : List (List V)} (hD : IsDecomp G [] C) (hpos : 1 ≤ C.length) (hle4 : C.length ≤ 4) :
    ∃ P : List (List V), P.length ≤ C.length + 1 ∧ IsDecomp G P [] := by
  have hflat : ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
      G.edgeSet.toFinite.toFinset.val := by
    have := hD.2.2; simpa [decompEdgeList] using this
  rcases C with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨_, _⟩⟩⟩⟩⟩
  · simp at hpos
  · -- c = 1
    obtain ⟨P, hPl, hPv, hPe⟩ := one_cycle_to_two_paths (hD.2.1 c0 (by simp))
    refine ⟨P, by simp [hPl], hPv, fun c hc => by simp at hc, ?_⟩
    unfold decompEdgeList; simp only [List.flatMap_nil, List.append_nil]
    rw [hPe, ← hflat]; simp
  · -- c = 2
    have hdisj := edge_disj_of_cycle_decomp hD (i := ⟨0, by simp⟩) (j := ⟨1, by simp⟩) (by simp [Fin.ext_iff])
    obtain ⟨a, ha, b, hb, ⟨x, hx⟩⟩ := cut_of_cycle_decomp hconn hD (A := [c0]) (B := [c1])
      (List.Perm.refl _) (by simp) (by simp)
    simp only [List.mem_singleton] at ha hb; subst a; subst b
    obtain ⟨P, hPl, hPv, hPe⟩ := two_cycles_inter_to_three_paths (hD.2.1 c0 (by simp))
      (hD.2.1 c1 (by simp)) hdisj
      (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1)
      (List.mem_toFinset.mp (Finset.mem_inter.mp hx).2)
    refine ⟨P, by simp [hPl], hPv, fun c hc => by simp at hc, ?_⟩
    unfold decompEdgeList; simp only [List.flatMap_nil, List.append_nil]
    rw [hPe, ← hflat]; simp [← Multiset.coe_add]
  · -- c = 3: one of c0, c1, c2 meets both of the others!
    have hd01 := edge_disj_of_cycle_decomp hD (i := ⟨0, by simp⟩) (j := ⟨1, by simp⟩) (by simp [Fin.ext_iff])
    have hd02 := edge_disj_of_cycle_decomp hD (i := ⟨0, by simp⟩) (j := ⟨2, by simp⟩) (by simp [Fin.ext_iff])
    have hd12 := edge_disj_of_cycle_decomp hD (i := ⟨1, by simp⟩) (j := ⟨2, by simp⟩) (by simp [Fin.ext_iff])
    have hc0 := hD.2.1 c0 (by simp)
    have hc1 := hD.2.1 c1 (by simp)
    have hc2 := hD.2.1 c2 (by simp)
    have hfin3 : ∀ (P : List (List V)), P.length = 4 → (∀ p ∈ P, IsLPath G p) →
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
          (cycleEdges c0 : Multiset (Sym2 V)) + (cycleEdges c1 : Multiset (Sym2 V)) +
            (cycleEdges c2 : Multiset (Sym2 V)) →
        ∃ P' : List (List V), P'.length ≤ 4 ∧ IsDecomp G P' [] := by
      intro P hPl hPv hPe
      refine ⟨P, by omega, hPv, fun c hc => by simp at hc, ?_⟩
      unfold decompEdgeList; simp only [List.flatMap_nil, List.append_nil]
      rw [hPe, ← hflat]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add]
      ac_rfl
    by_cases e01 : (c0.toFinset ∩ c1.toFinset).Nonempty
    · by_cases e12 : (c1.toFinset ∩ c2.toFinset).Nonempty
      · -- c1 meets c0 and c2
        obtain ⟨a0, ha0⟩ := e01; obtain ⟨a2, ha2⟩ := e12
        obtain ⟨P, hPl, hPv, hPe⟩ := three_cycles_star_to_four_paths hc0 hc1 hc2 hd01 hd02 hd12
          (List.mem_toFinset.mp (Finset.mem_inter.mp ha0).1)
          (List.mem_toFinset.mp (Finset.mem_inter.mp ha0).2)
          (List.mem_toFinset.mp (Finset.mem_inter.mp ha2).2)
          (List.mem_toFinset.mp (Finset.mem_inter.mp ha2).1)
        exact hfin3 P hPl hPv hPe
      · -- c2 must meet c0! So c0 meets c1 and c2
        have e02 : (c0.toFinset ∩ c2.toFinset).Nonempty := by
          obtain ⟨a, ha, b, hb, hne⟩ := cut_of_cycle_decomp hconn hD (A := [c0, c1]) (B := [c2])
            (List.Perm.refl _) (by simp) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; subst hb
          rcases ha with rfl | rfl
          · exact hne
          · exact absurd hne e12
        obtain ⟨a1, ha1⟩ := e01; obtain ⟨a2, ha2⟩ := e02
        obtain ⟨P, hPl, hPv, hPe⟩ := three_cycles_star_to_four_paths hc1 hc0 hc2
          (fun e h1 h2 => hd01 e h2 h1) hd12 hd02
          (List.mem_toFinset.mp (Finset.mem_inter.mp ha1).2)
          (List.mem_toFinset.mp (Finset.mem_inter.mp ha1).1)
          (List.mem_toFinset.mp (Finset.mem_inter.mp ha2).2)
          (List.mem_toFinset.mp (Finset.mem_inter.mp ha2).1)
        exact hfin3 P hPl hPv (by rw [hPe]; ac_rfl)
    · -- ¬e01 -> c2 must meet both c0 and c1!
      have e02 : (c0.toFinset ∩ c2.toFinset).Nonempty := by
        obtain ⟨a, ha, b, hb, hne⟩ := cut_of_cycle_decomp hconn hD (A := [c0]) (B := [c1, c2])
          (List.Perm.refl _) (by simp) (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; subst ha
        rcases hb with rfl | rfl
        · exact absurd hne e01
        · exact hne
      have e12 : (c1.toFinset ∩ c2.toFinset).Nonempty := by
        obtain ⟨a, ha, b, hb, hne⟩ := cut_of_cycle_decomp hconn hD (A := [c1]) (B := [c0, c2])
          (List.Perm.swap c0 c1 [c2]) (by simp) (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; subst ha
        rcases hb with rfl | rfl
        · exact absurd (by rwa [Finset.inter_comm]) e01
        · exact hne
      obtain ⟨a0, ha0⟩ := e02; obtain ⟨a1, ha1⟩ := e12
      obtain ⟨P, hPl, hPv, hPe⟩ := three_cycles_star_to_four_paths hc0 hc2 hc1
        hd02 hd01 (fun e h1 h2 => hd12 e h2 h1)
        (List.mem_toFinset.mp (Finset.mem_inter.mp ha0).1)
        (List.mem_toFinset.mp (Finset.mem_inter.mp ha0).2)
        (List.mem_toFinset.mp (Finset.mem_inter.mp ha1).1)
        (List.mem_toFinset.mp (Finset.mem_inter.mp ha1).2)
      exact hfin3 P hPl hPv (by rw [hPe]; ac_rfl)
  · -- c = 4
    obtain ⟨P, hPl, hPD⟩ := four_cycles_connected_to_five_paths hn hconn hD
    exact ⟨P, by simp [hPl], hPD⟩
  · simp only [List.length_cons] at hle4; omega

/-- Closing all paths of H = G - star(v) through v when every neighbor of v has endCount = 1. -/
lemma close_paths_through_vertex [Fintype V] {G : SimpleGraph V} {v : V}
    {P C : List (List V)}
    (H : SimpleGraph V)
    (hH_def : H = G.deleteEdges ((G.neighborFinset v).image (fun u => s(v, u)) : Set (Sym2 V)))
    (hD : IsDecomp H P C)
    (hv_not_P : ∀ p ∈ P, v ∉ p)
    (hend_S : ∀ x : V, endCount P x = if x ∈ G.neighborFinset v then 1 else 0) :
    IsDecomp G [] (P.map (fun p => v :: p) ++ C) := by
  have hH_le : H ≤ G := by rw [hH_def]; exact SimpleGraph.deleteEdges_le _
  have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hD.1 p hp).1
  -- For every p ∈ P, both head and getLast are in G.neighborFinset v!
  have hend_in_S : ∀ p ∈ P, ∀ (hp : p ≠ []), p.head hp ∈ G.neighborFinset v ∧ p.getLast hp ∈ G.neighborFinset v := by
    intro p hpP hpne
    have hpos : ∀ x, (x = p.head hpne ∨ x = p.getLast hpne) → 1 ≤ endCount P x := by
      intro x hx
      -- Induction on P to show p ∈ P contributes at least 1 to endCount P x
      clear * - hpP hpne hx
      induction P with
      | nil => simp at hpP
      | cons q qs ih =>
        simp only [List.mem_cons] at hpP
        rcases hpP with rfl | hmem
        · cases p with
          | nil => exact absurd rfl hpne
          | cons a t =>
            change 1 ≤ ((if x = a then 1 else 0) + (if x = (a :: t).getLast _ then 1 else 0)) + endCount qs x
            simp only [List.head_cons] at hx
            rcases hx with rfl | rfl <;> (simp; omega)
        · have h1 := ih hmem
          cases q with
          | nil => simpa [endCount] using h1
          | cons a t =>
            change 1 ≤ ((if x = a then 1 else 0) + (if x = (a :: t).getLast _ then 1 else 0)) + endCount qs x
            omega
    constructor
    · have := hpos (p.head hpne) (Or.inl rfl)
      rw [hend_S] at this; by_contra h; simp [h] at this
    · have := hpos (p.getLast hpne) (Or.inr rfl)
      rw [hend_S] at this; by_contra h; simp [h] at this
  -- Every v :: p is IsLCycle G
  have hcyc_G : ∀ c ∈ P.map (fun p => v :: p) ++ C, IsLCycle G c := by
    intro c hc
    rw [List.mem_append] at hc
    rcases hc with hPmap | hC
    · rw [List.mem_map] at hPmap
      obtain ⟨p, hpP, rfl⟩ := hPmap
      have hp := hD.1 p hpP
      have hpne : p ≠ [] := isLPath_ne_nil hp
      obtain ⟨hhS, hlS⟩ := hend_in_S p hpP hpne
      refine ⟨by have := hp.1; simp; omega, List.nodup_cons.mpr ⟨hv_not_P p hpP, hp.2.1⟩, fun e he => ?_⟩
      cases hp_eq : p with
      | nil => exact absurd hp_eq hpne
      | cons a t =>
        rw [hp_eq] at he
        rw [cycleEdges_cons_cons, pathEdges_cons_cons, List.mem_append, List.mem_cons, List.mem_singleton] at he
        rcases he with (rfl | hpe) | rfl
        · exact (G.mem_neighborFinset v a).mp (by simpa [hp_eq] using hhS)
        · exact SimpleGraph.edgeSet_mono hH_le (hp.2.2 e (by rw [hp_eq]; exact hpe))
        · rw [List.getLast_cons (by simp)]
          have hlast_adj : G.Adj v ((a :: t).getLast (by simp)) :=
            (G.mem_neighborFinset v _).mp (by simpa [hp_eq] using hlS)
          rw [Sym2.eq_swap]; exact hlast_adj
    · have hcH := hD.2.1 c hC
      exact ⟨hcH.1, hcH.2.1, fun e he => SimpleGraph.edgeSet_mono hH_le (hcH.2.2 e he)⟩
  -- Edge multiset equality: (P.map (v :: ·)).flatMap cycleEdges = P.flatMap pathEdges + starEdges
  have hstar_ms : (((P.map (fun p => v :: p)).flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
      ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
        ((G.neighborFinset v).image (fun u => s(v, u))).val := by
    -- Compute multiset of added edges = multiset of endpoints of P mapped by (s(v, ·))!
    have hsplit : ∀ (L : List (List V)), (∀ p ∈ L, 2 ≤ p.length) →
        (((L.map (fun p => v :: p)).flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        ((L.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
        ((L.flatMap (fun p => match p with
          | [] => []
          | a :: t => [s(v, a), s(v, (a :: t).getLast (List.cons_ne_nil _ _))]) : List (Sym2 V)) :
          Multiset (Sym2 V)) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons p ps ih =>
        intro hL
        have hp2 : 2 ≤ p.length := hL p List.mem_cons_self
        cases p with
        | nil => simp at hp2
        | cons a t =>
          simp only [List.map_cons, List.flatMap_cons, ← Multiset.coe_add]
          rw [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
          rw [cycleEdges_cons_cons, pathEdges_cons_cons, List.getLast_cons (List.cons_ne_nil _ _),
            Sym2.eq_swap (a := (a :: t).getLast _)]
          simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil,
            ← Multiset.singleton_add, add_zero]
          ac_rfl
    rw [hsplit P hP2]
    congr 1
    -- Show the endpoint-edge multiset equals ((G.neighborFinset v).image (s(v, ·))).val by Multiset.ext!
    ext e
    -- Count of e in LHS vs RHS!
    have hlhs_cnt : ∀ (L : List (List V)),
        Multiset.count e ((L.flatMap (fun p => match p with
          | [] => []
          | a :: t => [s(v, a), s(v, (a :: t).getLast (List.cons_ne_nil _ _))]) : List (Sym2 V)) :
          Multiset (Sym2 V)) =
        ∑ x : V, if s(v, x) = e then endCount L x else 0 := by
      intro L
      induction L with
      | nil => simp [endCount]
      | cons p ps ih =>
        cases p with
        | nil => simpa [endCount] using ih
        | cons a t =>
          simp only [List.flatMap_cons, ← Multiset.coe_add, Multiset.count_add, ih]
          have hpair_cnt : Multiset.count e (([s(v, a), s(v, (a :: t).getLast (List.cons_ne_nil _ _))] : List (Sym2 V)) :
              Multiset (Sym2 V)) =
              (if s(v, a) = e then 1 else 0) + (if s(v, (a :: t).getLast (List.cons_ne_nil _ _)) = e then 1 else 0) := by
            simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.count_cons, Multiset.count_zero]
            by_cases h1 : e = s(v, a) <;> by_cases h2 : e = s(v, (a :: t).getLast (List.cons_ne_nil _ _))
            · subst h1; simp [h2]
            · subst h1; simp [h2, Ne.symm h2]
            · subst h2; simp [h1, Ne.symm h1]
            · simp [h1, h2, Ne.symm h1, Ne.symm h2]
          rw [hpair_cnt]
          have hsum_split : (∑ x : V, if s(v, x) = e then endCount ((a :: t) :: ps) x else 0) =
              (∑ x : V, if s(v, x) = e then (if x = a then 1 else 0) else 0) +
              (∑ x : V, if s(v, x) = e then (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0) else 0) +
              (∑ x : V, if s(v, x) = e then endCount ps x else 0) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            change (if s(v, x) = e then ((if x = a then 1 else 0) +
              (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) + endCount ps x else 0) = _
            split_ifs <;> omega
          rw [hsum_split]
          have h1 : (∑ x : V, if s(v, x) = e then (if x = a then 1 else 0) else 0) =
              if s(v, a) = e then 1 else 0 := by
            trans ∑ x : V, if x = a then (if s(v, x) = e then 1 else 0) else 0
            · refine Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
            · simp
          have h2 : (∑ x : V, if s(v, x) = e then (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0) else 0) =
              if s(v, (a :: t).getLast (List.cons_ne_nil _ _)) = e then 1 else 0 := by
            trans ∑ x : V, if x = (a :: t).getLast (List.cons_ne_nil _ _) then (if s(v, x) = e then 1 else 0) else 0
            · refine Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
            · simp
          rw [h1, h2]
    rw [hlhs_cnt P]
    have hsum_eq : (∑ x : V, if s(v, x) = e then endCount P x else 0) =
        ((G.neighborFinset v).filter (fun x => s(v, x) = e)).card := by
      rw [Finset.card_filter]
      trans ∑ x ∈ Finset.univ, if x ∈ G.neighborFinset v then (if s(v, x) = e then 1 else 0) else 0
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [hend_S x]; split_ifs <;> rfl
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_eq]
    have hinj : Function.Injective (fun u : V => s(v, u)) := by
      intro u1 u2 h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    by_cases he_img : e ∈ (G.neighborFinset v).image (fun u => s(v, u))
    · rw [Finset.mem_image] at he_img
      obtain ⟨u, huS, rfl⟩ := he_img
      have hfilt : (G.neighborFinset v).filter (fun x => s(v, x) = s(v, u)) = {u} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact hinj h
        · rintro rfl; exact ⟨huS, rfl⟩
      rw [hfilt, Finset.card_singleton]
      symm
      exact Multiset.count_eq_one_of_mem ((G.neighborFinset v).image (fun u => s(v, u))).nodup
        (Finset.mem_image.mpr ⟨u, huS, rfl⟩)
    · have hfilt : (G.neighborFinset v).filter (fun x => s(v, x) = e) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hxS hxe; exact he_img (Finset.mem_image.mpr ⟨x, hxS, hxe⟩)
      rw [hfilt, Finset.card_empty]
      symm
      exact Multiset.count_eq_zero_of_notMem he_img
  -- Finish IsDecomp G [] (P.map (v :: ·) ++ C)
  refine ⟨fun p hp => by simp at hp, hcyc_G, ?_⟩
  unfold decompEdgeList
  simp only [List.flatMap_nil, List.nil_append, List.flatMap_append, ← Multiset.coe_add]
  rw [hstar_ms]
  have hD22 := hD.2.2
  unfold decompEdgeList at hD22
  simp only [← Multiset.coe_add] at hD22
  have hrearr : ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
      ((G.neighborFinset v).image (fun u => s(v, u))).val +
      ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
      (((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
        ((C.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V))) +
        ((G.neighborFinset v).image (fun u => s(v, u))).val := by ac_rfl
  rw [hrearr, hD22]
  -- H.edgeFinset + starEdges = G.edgeFinset!
  have hstar_sub : (G.neighborFinset v).image (fun u => s(v, u)) ⊆ G.edgeSet.toFinite.toFinset := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨u, hu, rfl⟩ := he
    exact (Set.Finite.mem_toFinset _).mpr ((G.mem_neighborFinset v u).mp hu)
  have hH_eq : H.edgeSet.toFinite.toFinset =
      G.edgeSet.toFinite.toFinset \ ((G.neighborFinset v).image (fun u => s(v, u))) := by
    ext e; simp [hH_def, SimpleGraph.edgeSet_deleteEdges]
  rw [hH_eq]
  have hdisj : Disjoint (G.edgeSet.toFinite.toFinset \ ((G.neighborFinset v).image (fun u => s(v, u))))
      ((G.neighborFinset v).image (fun u => s(v, u))) := disjoint_sdiff_self_left
  have hunion : (G.edgeSet.toFinite.toFinset \ ((G.neighborFinset v).image (fun u => s(v, u)))) ∪
      ((G.neighborFinset v).image (fun u => s(v, u))) = G.edgeSet.toFinite.toFinset :=
    Finset.sdiff_union_of_subset hstar_sub
  rw [← Finset.disjUnion_val _ _ hdisj, Finset.disjUnion_eq_union, hunion]

/-- Degree 6 or 8 case: delete star at v, apply Lovasz 1968, and either close into <= 4 cycles
    (applying Cycle-to-Path) or (for deg 6, P.length = 4, n >= 9) extend the 4 paths to v + 1 path. -/
lemma deg6_or_deg8_case [Fintype V] {G : SimpleGraph V}
    (hn : Fintype.card V ≤ 10) (hconn : G.Connected) (heven : ∀ x : V, Even (G.degree x))
    {v : V} (hvdeg : G.degree v = 6 ∨ G.degree v = 8) :
    ∃ P : List (List V), 2 * P.length ≤ Fintype.card V + 1 ∧ IsDecomp G P [] := by
  let S : Finset V := G.neighborFinset v
  let starE : Finset (Sym2 V) := S.image (fun u => s(v, u))
  let H : SimpleGraph V := G.deleteEdges (starE : Set (Sym2 V))
  have hS_card : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  -- Degrees in H: deg H v = 0; for u ∈ S, deg H u = deg G u - 1 (odd); for u ∉ S, u ≠ v, deg H u = deg G u (even)
  have hH_adj : ∀ x y : V, H.Adj x y ↔ G.Adj x y ∧ x ≠ v ∧ y ≠ v := by
    intro x y
    simp only [H, SimpleGraph.deleteEdges_adj, Finset.mem_coe, starE, Finset.mem_image, S,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hxy, hnot⟩
      refine ⟨hxy, fun hxv => hnot ⟨y, hxv ▸ hxy, hxv ▸ rfl⟩,
        fun hyv => hnot ⟨x, hyv ▸ hxy.symm, by rw [hyv, Sym2.eq_swap]⟩⟩
    · rintro ⟨hxy, hxv, hyv⟩
      refine ⟨hxy, ?_⟩
      rintro ⟨u, _, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hxv rfl
      · exact hyv rfl
  have hHv0 : deg H v = 0 := by
    unfold deg
    rw [Finset.card_eq_zero]
    ext y; simp [hH_adj]
  have hH_deg_S : ∀ u ∈ S, deg H u + 1 = G.degree u := by
    intro u hu
    have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
    rw [← deg_eq_degree G u]
    unfold deg
    rw [← Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩)]
    congr 2
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hH_adj]
    constructor
    · rintro ⟨huy, _, hyv⟩; exact ⟨hyv, huy⟩
    · rintro ⟨hyv, huy⟩; exact ⟨huy, huv.ne, hyv⟩
  have hH_deg_other : ∀ u : V, u ≠ v → u ∉ S → deg H u = G.degree u := by
    intro u huv huS
    rw [← deg_eq_degree G u]
    unfold deg
    congr 1
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hH_adj]
    constructor
    · rintro ⟨huy, _, _⟩; exact huy
    · intro huy; refine ⟨huy, huv, fun hyv => huS ((G.mem_neighborFinset v u).mpr (hyv ▸ huy.symm))⟩
  -- Active vertices of H exclude v, so (activeVerts H).card ≤ Fintype.card V - 1!
  have hact_le : (activeVerts H).card ≤ Fintype.card V - 1 := by
    have hv_not_act : v ∉ activeVerts H := by
      simp [activeVerts, hHv0]
    have hsub : activeVerts H ⊆ Finset.univ.erase v := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hv_not_act (h ▸ hx), Finset.mem_univ x⟩
    calc (activeVerts H).card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  obtain ⟨P, C, hD, hbound⟩ := lovasz_strong H
  have hPC_le : 2 * (P.length + C.length) ≤ Fintype.card V - 1 := hbound.trans hact_le
  have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hD.1 p hp).1
  have hsum_end : ∑ x : V, endCount P x = 2 * P.length := sum_endCount_eq_twice_length P hP2
  -- Parity of endCount P x: odd iff x ∈ S!
  have hend_odd_S : ∀ u ∈ S, Odd (endCount P u) := by
    intro u hu
    have hpar := degree_parity_endCount hD u
    rw [← deg_eq_degree H u] at hpar
    have hd := hH_deg_S u hu
    obtain ⟨k, hk⟩ := heven u
    rw [Nat.odd_iff]; omega
  have hend_even_notS : ∀ x : V, x ∉ S → Even (endCount P x) := by
    intro x hx
    have hpar := degree_parity_endCount hD x
    rw [← deg_eq_degree H x] at hpar
    rw [Nat.even_iff]
    by_cases hxv : x = v
    · subst hxv; rw [hHv0] at hpar; omega
    · rw [hH_deg_other x hxv hx] at hpar
      obtain ⟨k, hk⟩ := heven x; omega
  have hv_not_P : ∀ p ∈ P, v ∉ p := by
    intro p hpP hvp
    have hp := hD.1 p hpP
    -- Since p has length >= 2 and v ∈ p, v is incident to some edge in pathEdges p ⊆ H.edgeSet, impossible!
    obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hvp
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => have := hp.1; rw [heq] at this; simp at this
      | cons w r =>
        have hadj : H.Adj v w := hp.2.2 s(v, w) (by rw [heq]; simp [pathEdges])
        exact ((hH_adj v w).mp hadj).2.1 rfl
    | cons a t =>
      have hne : a :: t ≠ [] := List.cons_ne_nil _ _
      have hadj : H.Adj ((a :: t).getLast hne) v := hp.2.2 s((a :: t).getLast hne, v) (by
        rw [heq, pathEdges_append_ne_nil (a :: t) (v :: l₂) hne (List.cons_ne_nil _ _)]; simp)
      exact ((hH_adj _ v).mp hadj).2.2 rfl
  -- Sum over S is >= S.card!
  have hsum_S_ge : S.card ≤ ∑ u ∈ S, endCount P u := by
    calc S.card = ∑ _u ∈ S, 1 := by simp
      _ ≤ ∑ u ∈ S, endCount P u := Finset.sum_le_sum (fun u hu => by obtain ⟨k, hk⟩ := hend_odd_S u hu; omega)
  have hsum_S_le : ∑ u ∈ S, endCount P u ≤ 2 * P.length := by
    rw [← hsum_end]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  -- Check whether 2 * P.length = S.card (exact pairing -> close into cycles!) or deg v = 6 and P.length = 4!
  by_cases hexact : 2 * P.length = S.card
  · -- Every u ∈ S has endCount P u = 1, and every x ∉ S has endCount P x = 0!
    have hend_S : ∀ x : V, endCount P x = if x ∈ S then 1 else 0 := by
      have hsum_eq_S : ∑ u ∈ S, endCount P u = S.card := by omega
      have hsum_comp : ∑ x ∈ Finset.univ \ S, endCount P x = 0 := by
        have htot : (∑ u ∈ S, endCount P u) + (∑ x ∈ Finset.univ \ S, endCount P x) =
            ∑ x : V, endCount P x := by
          rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
        omega
      intro x
      by_cases hxS : x ∈ S
      · simp only [hxS, ite_true]
        have h1 : 1 ≤ endCount P x := by obtain ⟨k, hk⟩ := hend_odd_S x hxS; omega
        by_contra hne1
        have hge2 : 2 ≤ endCount P x := by omega
        have hlt : S.card < ∑ u ∈ S, endCount P u := by
          rw [← Finset.add_sum_erase _ _ hxS]
          have hrest : (S.erase x).card ≤ ∑ u ∈ S.erase x, endCount P u := by
            calc (S.erase x).card = ∑ _u ∈ S.erase x, 1 := by simp
              _ ≤ ∑ u ∈ S.erase x, endCount P u := Finset.sum_le_sum (fun u hu => by
                obtain ⟨k, hk⟩ := hend_odd_S u (Finset.mem_of_mem_erase hu); omega)
          have hcer := Finset.card_erase_of_mem hxS
          omega
        omega
      · simp only [hxS, ite_false]
        have hxcomp : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
        have hle := Finset.single_le_sum (f := fun y => endCount P y) (fun _ _ => Nat.zero_le _) hxcomp
        omega
    have hCG : IsDecomp G [] (P.map (fun p => v :: p) ++ C) :=
      close_paths_through_vertex H rfl hD hv_not_P hend_S
    have hCG_len : (P.map (fun p => v :: p) ++ C).length = P.length + C.length := by simp
    have hCG_pos : 1 ≤ (P.map (fun p => v :: p) ++ C).length := by rw [hCG_len]; omega
    have hCG_le4 : (P.map (fun p => v :: p) ++ C).length ≤ 4 := by rw [hCG_len]; omega
    obtain ⟨PG, hPG_len, hPG_D⟩ := cycle_decomp_to_path_decomp hn hconn hCG hCG_pos hCG_le4
    refine ⟨PG, ?_, hPG_D⟩
    rw [hCG_len] at hPG_len
    omega
  · -- Only remaining possibility: G.degree v = 6, P.length = 4, C = [], Fintype.card V ≥ 9!
    have hdeg6 : G.degree v = 6 := by omega
    have hP4 : P.length = 4 := by omega
    have hC0 : C = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hn9 : 9 ≤ Fintype.card V := by omega
    subst hC0
    -- Goal: build 5 paths covering G (so 2 * 5 = 10 ≤ Fintype.card V + 1)!
    -- Find an injective map f : Fin 4 -> V with f i ∈ S and f i an endpoint of P[i]!
    -- Since ∑ x, endCount P x = 8, ∑ u ∈ S, endCount P u ∈ {6, 8} (parity!).
    have hex_pick : ∃ (chooseEnd : Fin P.length → Bool),
        let uOf : Fin P.length → V := fun i =>
          let p := P[i.val]'i.isLt
          let hne := isLPath_ne_nil (hD.1 p (List.getElem_mem i.isLt))
          if chooseEnd i then p.head hne else p.getLast hne
        (∀ i, uOf i ∈ S) ∧ Function.Injective uOf := by
      -- Two cases: (A) all u ∈ S have endCount P u = 1; (B) some u* ∈ S has endCount P u* ≥ 3 (hence all other u ∈ S have endCount = 1 and all x ∉ S have endCount = 0)!
      have hpath_ends_ne : ∀ i : Fin P.length,
          let p := P[i.val]'i.isLt
          let hne := isLPath_ne_nil (hD.1 p (List.getElem_mem i.isLt))
          p.head hne ≠ p.getLast hne := by
        have haux : ∀ (p : List V) (hp : IsLPath H p),
            p.head (isLPath_ne_nil hp) ≠ p.getLast (isLPath_ne_nil hp) := by
          intro p hp
          rcases p with _ | ⟨a, _ | ⟨b, r⟩⟩
          · exfalso; have := hp.1; simp at this
          · exfalso; have := hp.1; simp at this
          · simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]
            intro h
            exact (List.nodup_cons.mp hp.2.1).1 (h ▸ List.getLast_mem (List.cons_ne_nil b r))
        intro i
        exact haux _ (hD.1 _ (List.getElem_mem i.isLt))
      -- Helper: if x appears as endpoints of two distinct paths i ≠ j, then 2 ≤ endCount P x!
      have hend_two : ∀ {i j : Fin P.length} (hij : i ≠ j) {bi bj : Bool} {x : V},
          (if bi then (P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt)))
            else (P[i.val]'i.isLt).getLast (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt)))) = x →
          (if bj then (P[j.val]'j.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem j.isLt)))
            else (P[j.val]'j.isLt).getLast (isLPath_ne_nil (hD.1 _ (List.getElem_mem j.isLt)))) = x →
          2 ≤ endCount P x := by
        intro i j hij bi bj x hi hj
        have hsum_end_x : endCount P x =
            ∑ k : Fin P.length,
              let p := P[k.val]'k.isLt
              let hne := isLPath_ne_nil (hD.1 p (List.getElem_mem k.isLt))
              (if x = p.head hne then 1 else 0) + (if x = p.getLast hne then 1 else 0) := by
          have haux : ∀ (L : List (List V)) (hL : ∀ p ∈ L, 2 ≤ p.length),
              endCount L x = ∑ k : Fin L.length,
                let p := L[k.val]'k.isLt
                let hne : p ≠ [] := by intro h; have := hL p (List.getElem_mem k.isLt); rw [h] at this; simp at this
                (if x = p.head hne then 1 else 0) + (if x = p.getLast hne then 1 else 0) := by
            intro L
            induction L with
            | nil => intro _; simp [endCount]
            | cons q qs ih =>
              intro hL
              have hq2 := hL q List.mem_cons_self
              cases q with
              | nil => simp at hq2
              | cons a t =>
                have htail := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
                change ((if x = a then 1 else 0) + (if x = (a :: t).getLast _ then 1 else 0)) + endCount qs x = _
                rw [htail]
                symm
                exact Fin.sum_univ_succ (fun k : Fin (qs.length + 1) =>
                  let p := ((a :: t) :: qs)[k.val]'k.isLt
                  let hne : p ≠ [] := by intro h; have := hL p (List.getElem_mem k.isLt); rw [h] at this; simp at this
                  (if x = p.head hne then 1 else 0) + (if x = p.getLast hne then 1 else 0))
          exact haux P hP2
        rw [hsum_end_x]
        have hsub : ({i, j} : Finset (Fin P.length)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset
          (f := fun k : Fin P.length =>
            let p := P[k.val]'k.isLt
            let hne := isLPath_ne_nil (hD.1 p (List.getElem_mem k.isLt))
            (if x = p.head hne then 1 else 0) + (if x = p.getLast hne then 1 else 0)) hsub
        rw [Finset.sum_pair hij] at hle
        have hci : 1 ≤ (if x = (P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) then 1 else 0) +
            (if x = (P[i.val]'i.isLt).getLast (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) then 1 else 0) := by
          cases bi <;> simp at hi <;> simp [hi]
        have hcj : 1 ≤ (if x = (P[j.val]'j.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem j.isLt))) then 1 else 0) +
            (if x = (P[j.val]'j.isLt).getLast (isLPath_ne_nil (hD.1 _ (List.getElem_mem j.isLt))) then 1 else 0) := by
          cases bj <;> simp at hj <;> simp [hj]
        have hle' : ((if x = (P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) then 1 else 0) +
            (if x = (P[i.val]'i.isLt).getLast (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) then 1 else 0)) +
            ((if x = (P[j.val]'j.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem j.isLt))) then 1 else 0) +
            (if x = (P[j.val]'j.isLt).getLast (isLPath_ne_nil (hD.1 _ (List.getElem_mem j.isLt))) then 1 else 0)) ≤
            ∑ k : Fin P.length,
              let p := P[k.val]'k.isLt
              let hne := isLPath_ne_nil (hD.1 p (List.getElem_mem k.isLt))
              (if x = p.head hne then 1 else 0) + (if x = p.getLast hne then 1 else 0) := hle
        omega
      -- Helper: any endpoint of P[i] has 1 ≤ endCount P x
      have hend_one : ∀ (i : Fin P.length) (b : Bool),
          1 ≤ endCount P (if b then (P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt)))
            else (P[i.val]'i.isLt).getLast (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt)))) := by
        have haux : ∀ (L : List (List V)) (p : List V) (hpL : p ∈ L) (hne : p ≠ []) (x : V),
            (x = p.head hne ∨ x = p.getLast hne) → 1 ≤ endCount L x := by
          intro L
          induction L with
          | nil => intro _ hpL; simp at hpL
          | cons q qs ih =>
            intro p hpL hne x hx
            simp only [List.mem_cons] at hpL
            rcases hpL with rfl | hmem
            · cases p with
              | nil => exact absurd rfl hne
              | cons a t =>
                change 1 ≤ ((if x = a then 1 else 0) + (if x = (a :: t).getLast _ then 1 else 0)) + endCount qs x
                simp only [List.head_cons] at hx
                rcases hx with rfl | rfl <;> (simp; omega)
            · have h1 := ih p hmem hne x hx
              cases q with
              | nil => simpa [endCount] using h1
              | cons a t =>
                change 1 ≤ ((if x = a then 1 else 0) + (if x = (a :: t).getLast _ then 1 else 0)) + endCount qs x
                omega
        intro i b
        exact haux P (P[i.val]'i.isLt) (List.getElem_mem i.isLt)
          (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) _ (by cases b <;> simp)
      by_cases hall1 : ∀ u ∈ S, endCount P u = 1
      · -- Case (A): every u ∈ S has endCount P u = 1!
        -- There is at most ONE vertex w ∉ S with endCount P w > 0 (since ∑_{x ∉ S} endCount P x = 2 and each is even!).
        have hsum_comp : ∑ x ∈ Finset.univ \ S, endCount P x = 2 := by
          have htot : (∑ u ∈ S, endCount P u) + (∑ x ∈ Finset.univ \ S, endCount P x) =
              ∑ x : V, endCount P x := by
            rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
          have hSsum : ∑ u ∈ S, endCount P u = 6 := by
            rw [Finset.sum_congr rfl (fun u hu => hall1 u hu)]; simp [hS_card, hdeg6]
          omega
        have hnotS_unique : ∀ x y : V, x ∉ S → y ∉ S → 1 ≤ endCount P x → 1 ≤ endCount P y → x = y := by
          intro x y hx hy hpx hpy
          by_contra hxy
          have hx2 : 2 ≤ endCount P x := by obtain ⟨k, hk⟩ := hend_even_notS x hx; omega
          have hy2 : 2 ≤ endCount P y := by obtain ⟨k, hk⟩ := hend_even_notS y hy; omega
          have hsub : ({x, y} : Finset V) ⊆ Finset.univ \ S := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
          have hle := Finset.sum_le_sum_of_subset (f := fun z => endCount P z) hsub
          rw [Finset.sum_pair hxy] at hle
          omega
        -- Choose head if head ∈ S, else getLast (which MUST be in S since head ≠ getLast!)
        refine ⟨fun i => decide ((P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) ∈ S), ?_, ?_⟩
        · intro i
          dsimp only
          by_cases h : (P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) ∈ S
          · simp [h]
          · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
            by_contra h2
            have heq := hnotS_unique _ _ h h2 (by simpa using hend_one i true) (by simpa using hend_one i false)
            exact hpath_ends_ne i heq
        · intro i j hij
          by_contra hne
          have hmemS : (if decide ((P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) ∈ S) then
              (P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt)))
            else (P[i.val]'i.isLt).getLast (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt)))) ∈ S := by
            by_cases h : (P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) ∈ S
            · simp [h]
            · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
              by_contra h2
              exact hpath_ends_ne i (hnotS_unique _ _ h h2 (by simpa using hend_one i true) (by simpa using hend_one i false))
          have h2 := hend_two hne rfl hij.symm
          dsimp only at h2
          have h1 := hall1 _ hmemS
          omega
      · -- Case (B): some u* ∈ S has endCount P u* ≥ 3!
        push Not at hall1
        obtain ⟨uStar, huStar_S, huStar_ne1⟩ := hall1
        have huStar_ge3 : 3 ≤ endCount P uStar := by obtain ⟨k, hk⟩ := hend_odd_S uStar huStar_S; omega
        -- Every OTHER u ∈ S \ {uStar} has endCount P u = 1, and every x ∉ S has endCount P x = 0!
        have hS_sum_ge : 8 ≤ ∑ u ∈ S, endCount P u := by
          rw [← Finset.add_sum_erase _ _ huStar_S]
          have hrest : 5 ≤ ∑ u ∈ S.erase uStar, endCount P u := by
            calc 5 = (S.erase uStar).card := by rw [Finset.card_erase_of_mem huStar_S, hS_card, hdeg6]
              _ = ∑ _u ∈ S.erase uStar, 1 := by simp
              _ ≤ ∑ u ∈ S.erase uStar, endCount P u := Finset.sum_le_sum (fun u hu => by
                obtain ⟨k, hk⟩ := hend_odd_S u (Finset.mem_of_mem_erase hu); omega)
          omega
        have hS_sum_eq : ∑ u ∈ S, endCount P u = 8 := by omega
        have hnotS_zero : ∀ x : V, x ∉ S → endCount P x = 0 := by
          have hcomp : ∑ x ∈ Finset.univ \ S, endCount P x = 0 := by
            have htot : (∑ u ∈ S, endCount P u) + (∑ x ∈ Finset.univ \ S, endCount P x) =
                ∑ x : V, endCount P x := by
              rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
            omega
          intro x hx
          have hle := Finset.single_le_sum (f := fun y => endCount P y) (fun _ _ => Nat.zero_le _)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
          omega
        have hother_one : ∀ u ∈ S, u ≠ uStar → endCount P u = 1 := by
          intro u huS hne
          have h1 : 1 ≤ endCount P u := by obtain ⟨k, hk⟩ := hend_odd_S u huS; omega
          by_contra hne1
          have h2 : 2 ≤ endCount P u := by omega
          have hlt : 8 < ∑ x ∈ S, endCount P x := by
            rw [← Finset.add_sum_erase _ _ huStar_S]
            have hu_er : u ∈ S.erase uStar := Finset.mem_erase.mpr ⟨hne, huS⟩
            rw [← Finset.add_sum_erase _ _ hu_er]
            have hrest : 4 ≤ ∑ x ∈ (S.erase uStar).erase u, endCount P x := by
              calc 4 = ((S.erase uStar).erase u).card := by
                    rw [Finset.card_erase_of_mem hu_er, Finset.card_erase_of_mem huStar_S, hS_card, hdeg6]
                _ = ∑ _x ∈ (S.erase uStar).erase u, 1 := by simp
                _ ≤ ∑ x ∈ (S.erase uStar).erase u, endCount P x := Finset.sum_le_sum (fun x hx => by
                  obtain ⟨k, hk⟩ := hend_odd_S x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)); omega)
            omega
          omega
        -- Choose head if head ≠ uStar, else getLast (which MUST be ≠ uStar and in S!)
        refine ⟨fun i => decide ((P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) ≠ uStar), ?_, ?_⟩
        · intro i
          dsimp only
          by_contra hnotS
          have h1 := hend_one i (decide ((P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) ≠ uStar))
          have h0 := hnotS_zero _ hnotS
          omega
        · intro i j hij
          by_contra hne
          set xi := if decide ((P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) ≠ uStar) then
              (P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt)))
            else (P[i.val]'i.isLt).getLast (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt)))
          have hxi_ne : xi ≠ uStar := by
            dsimp only [xi]
            by_cases h : (P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) ≠ uStar
            · simp [h]
            · push Not at h
              simp only [decide_eq_false (not_not.mpr h), Bool.false_eq_true, ↓reduceIte]
              intro h2; exact hpath_ends_ne i (h.trans h2.symm)
          have hxi_S : xi ∈ S := by
            by_contra hnotS
            have h1 := hend_one i (decide ((P[i.val]'i.isLt).head (isLPath_ne_nil (hD.1 _ (List.getElem_mem i.isLt))) ≠ uStar))
            have h0 := hnotS_zero xi hnotS
            dsimp only [xi] at h0
            omega
          have h2 := hend_two hne rfl hij.symm
          dsimp only at h2
          have h1 := hother_one xi hxi_S hxi_ne
          dsimp only [xi] at h1
          omega
    obtain ⟨chooseEnd, huOf_S, huOf_inj⟩ := hex_pick
    let uOf : Fin P.length → V := fun i =>
      let p := P[i.val]'i.isLt
      let hne := isLPath_ne_nil (hD.1 p (List.getElem_mem i.isLt))
      if chooseEnd i then p.head hne else p.getLast hne
    -- Image of uOf is a 4-element subset of S (card 6), so S \ img has 2 distinct elements u4 ≠ u5!
    let img : Finset V := Finset.univ.image uOf
    have himg_sub : img ⊆ S := by
      intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact huOf_S i
    have himg_card : img.card = 4 := by
      rw [Finset.card_image_of_injective _ huOf_inj, Finset.card_fin, hP4]
    have hrem_card : (S \ img).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, hS_card, hdeg6, himg_card]
    obtain ⟨u4, u5, hu45, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hu4_rem : u4 ∈ S \ img := by rw [hrem_eq]; simp
    have hu5_rem : u5 ∈ S \ img := by rw [hrem_eq]; simp
    have hu4_S : u4 ∈ S := (Finset.mem_sdiff.mp hu4_rem).1
    have hu5_S : u5 ∈ S := (Finset.mem_sdiff.mp hu5_rem).1
    have hu4v : u4 ≠ v := ((G.mem_neighborFinset v u4).mp hu4_S).ne.symm
    have hu5v : u5 ≠ v := ((G.mem_neighborFinset v u5).mp hu5_S).ne.symm
    -- Build the 4 extended paths + [u4, v, u5]!
    let extP : Fin P.length → List V := fun i =>
      let p := P[i.val]'i.isLt
      if chooseEnd i then v :: p else p ++ [v]
    have hH_le : H ≤ G := SimpleGraph.deleteEdges_le _
    have hext_path : ∀ i : Fin P.length, IsLPath G (extP i) ∧
        ((pathEdges (extP i) : List (Sym2 V)) : Multiset (Sym2 V)) =
          (pathEdges (P[i.val]'i.isLt) : Multiset (Sym2 V)) + {s(v, uOf i)} := by
      intro i
      have hpH := hD.1 _ (List.getElem_mem i.isLt)
      have hpG : IsLPath G (P[i.val]'i.isLt) := ⟨hpH.1, hpH.2.1, fun e he => SimpleGraph.edgeSet_mono hH_le (hpH.2.2 e he)⟩
      have hvnot : v ∉ P[i.val]'i.isLt := hv_not_P _ (List.getElem_mem i.isLt)
      have hne := isLPath_ne_nil hpH
      have huadj : s(v, uOf i) ∈ G.edgeSet := (G.mem_neighborFinset v (uOf i)).mp (huOf_S i)
      dsimp only [extP, uOf] at huadj ⊢
      cases hc : chooseEnd i
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at huadj ⊢
        refine ⟨isLPath_snoc_of_not_mem hpG hvnot (fun h => by rw [Sym2.eq_swap]; exact huadj), ?_⟩
        rw [pathEdges_snoc _ hne v, Sym2.eq_swap, ← Multiset.coe_add, Multiset.coe_singleton]
      · simp only [hc, ↓reduceIte] at huadj ⊢
        refine ⟨isLPath_cons_of_not_mem hpG hvnot (fun h => huadj), ?_⟩
        rw [pathEdges_cons_ne_nil v _ hne, ← Multiset.cons_coe, ← Multiset.singleton_add, add_comm]
    have hP5_path : IsLPath G [u4, v, u5] := by
      refine ⟨by simp, by simp [hu4v, hu45, hu5v.symm], fun e he => ?_⟩
      simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [Sym2.eq_swap]; exact (G.mem_neighborFinset v u4).mp hu4_S
      · exact (G.mem_neighborFinset v u5).mp hu5_S
    let PG : List (List V) := [u4, v, u5] :: (List.finRange P.length).map extP
    refine ⟨PG, by simp [PG, hP4]; omega, ?_, fun c hc => by simp at hc, ?_⟩
    · intro p hp
      simp only [PG, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨i, _, rfl⟩
      · exact hP5_path
      · exact (hext_path i).1
    · unfold decompEdgeList
      simp only [PG, List.flatMap_nil, List.append_nil, List.flatMap_cons, List.flatMap_map,
        pathEdges, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil]
      -- Sum of pathEdges (extP i) over finRange = P.flatMap pathEdges + img.image (s(v, ·))
      have hfin_sum : ((((List.finRange P.length).flatMap (fun i => pathEdges (extP i)) : List (Sym2 V)) :
          Multiset (Sym2 V))) =
          ∑ i : Fin P.length, ((pathEdges (extP i) : List (Sym2 V)) : Multiset (Sym2 V)) := by
        have haux : ∀ (L : List (Fin P.length)),
            ((L.flatMap (fun i => pathEdges (extP i)) : List (Sym2 V)) : Multiset (Sym2 V)) =
            (L.map (fun i => ((pathEdges (extP i) : List (Sym2 V)) : Multiset (Sym2 V)))).sum := by
          intro L; induction L with
          | nil => simp
          | cons a t ih => simp [List.flatMap_cons, ← Multiset.coe_add, ih]
        rw [haux, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sum]
        congr 1
      rw [hfin_sum]
      simp_rw [fun i => (hext_path i).2]
      rw [Finset.sum_add_distrib]
      have hP_sum : ∑ i : Fin P.length, ((pathEdges (P[i.val]'i.isLt) : List (Sym2 V)) : Multiset (Sym2 V)) =
          ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) := by
        clear * -
        induction P with
        | nil => simp
        | cons a t ih =>
          rw [List.flatMap_cons, ← Multiset.coe_add, ← ih]
          exact Fin.sum_univ_succ (fun k : Fin (t.length + 1) =>
            ((pathEdges ((a :: t)[k.val]'k.isLt) : List (Sym2 V)) : Multiset (Sym2 V)))
      rw [hP_sum]
      have hD22 := hD.2.2
      unfold decompEdgeList at hD22
      simp only [List.flatMap_nil, List.append_nil] at hD22
      rw [hD22]
      -- Combine {s(u4, v), s(v, u5)} + ∑ i, {s(v, uOf i)} = starE.val!
      have himg_sum : ∑ i : Fin P.length, ({s(v, uOf i)} : Multiset (Sym2 V)) =
          (img.image (fun u => s(v, u))).val := by
        have h1 : (img.image (fun u => s(v, u))) = Finset.univ.image (fun i : Fin P.length => s(v, uOf i)) := by
          ext e; simp [img]
        rw [h1]
        have hinj_e : Function.Injective (fun i : Fin P.length => s(v, uOf i)) := by
          intro i j h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h1', h2'⟩
          · exact huOf_inj h
          · exfalso; exact ((G.mem_neighborFinset v (uOf j)).mp (huOf_S j)).ne h1'
        have hval : (Finset.univ.image (fun i : Fin P.length => s(v, uOf i))).val =
            (Finset.univ : Finset (Fin P.length)).val.map (fun i => s(v, uOf i)) :=
          Finset.image_val_of_injOn (fun i _ j _ h => hinj_e h)
        rw [hval]
        have hsum_sing : ∀ (F : Finset (Fin P.length)),
            ∑ i ∈ F, ({s(v, uOf i)} : Multiset (Sym2 V)) = F.val.map (fun i => s(v, uOf i)) := by
          intro F; induction F using Finset.induction_on with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.sum_insert has, ih, Finset.insert_val_of_notMem has, Multiset.map_cons,
              ← Multiset.singleton_add]
        exact hsum_sing Finset.univ
      rw [himg_sum, Sym2.eq_swap (a := u4) (b := v)]
      have hpair_val : (s(v, u4) ::ₘ s(v, u5) ::ₘ (0 : Multiset (Sym2 V))) =
          ((S \ img).image (fun u => s(v, u))).val := by
        rw [hrem_eq, Finset.image_insert, Finset.image_singleton]
        have hne_e : s(v, u4) ≠ s(v, u5) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h1', _⟩
          · exact hu45 h
          · exact hu5v h1'.symm
        rw [Finset.insert_val_of_notMem (by simp [hne_e]), Finset.singleton_val]
        rfl
      rw [hpair_val]
      have hstar_union : (S \ img).image (fun u => s(v, u)) ∪ img.image (fun u => s(v, u)) = starE := by
        rw [← Finset.image_union, Finset.sdiff_union_of_subset himg_sub]
      have hstar_disj : Disjoint ((S \ img).image (fun u => s(v, u))) (img.image (fun u => s(v, u))) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        rw [Finset.mem_image] at h1 h2
        obtain ⟨x, hx, rfl⟩ := h1
        obtain ⟨y, hy, heq⟩ := h2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hxy⟩ | ⟨hvy, _⟩
        · exact (Finset.mem_sdiff.mp hx).2 (hxy ▸ hy)
        · exact ((G.mem_neighborFinset v x).mp (Finset.mem_sdiff.mp hx).1).ne hvy
      have hstar_add : ((S \ img).image (fun u => s(v, u))).val + (img.image (fun u => s(v, u))).val = starE.val := by
        rw [← Finset.disjUnion_val _ _ hstar_disj, Finset.disjUnion_eq_union, hstar_union]
      have hH_eq : H.edgeSet.toFinite.toFinset = G.edgeSet.toFinite.toFinset \ starE := by
        ext e; simp [H, SimpleGraph.edgeSet_deleteEdges]
      have hstar_sub : starE ⊆ G.edgeSet.toFinite.toFinset := by
        intro e he; rw [Finset.mem_image] at he; obtain ⟨u, hu, rfl⟩ := he
        exact (Set.Finite.mem_toFinset _).mpr ((G.mem_neighborFinset v u).mp hu)
      have htot : (G.edgeSet.toFinite.toFinset \ starE).val + starE.val = G.edgeSet.toFinite.toFinset.val := by
        have hd : Disjoint (G.edgeSet.toFinite.toFinset \ starE) starE := disjoint_sdiff_self_left
        have hu : (G.edgeSet.toFinite.toFinset \ starE) ∪ starE = G.edgeSet.toFinite.toFinset :=
          Finset.sdiff_union_of_subset hstar_sub
        rw [← Finset.disjUnion_val _ _ hd, Finset.disjUnion_eq_union, hu]
      rw [hH_eq]
      calc ((S \ img).image (fun u => s(v, u))).val +
            ((G.edgeSet.toFinite.toFinset \ starE).val + (img.image (fun u => s(v, u))).val)
          = (G.edgeSet.toFinite.toFinset \ starE).val +
            (((S \ img).image (fun u => s(v, u))).val + (img.image (fun u => s(v, u))).val) := by ac_rfl
        _ = (G.edgeSet.toFinite.toFinset \ starE).val + starE.val := by rw [hstar_add]
        _ = G.edgeSet.toFinite.toFinset.val := htot

/-- Main Theorem: Gallai's conjecture for all connected Eulerian simple graphs on 3 <= n <= 10 vertices! -/
theorem gallai_eulerian_le_ten (V : Type) [Fintype V] (G : SimpleGraph V)
    (hn_le : Fintype.card V ≤ 10) (hn_ge : 3 ≤ Fintype.card V)
    (hconn : G.Connected) (heven : ∀ v : V, Even (G.degree v)) :
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧
      OMA.S_opg_decomposing_a_connected_graph_into_paths.HasPathDecomposition G m := by
  by_cases hdeg4 : ∀ v : V, G.degree v ≤ 4
  · -- Case 1: Delta(G) <= 4 -> Granville-Moisiadis (HajosJ.claim_all) + Cycle-to-Path!
    set E := G.edgeFinset with hEdef
    have hnb : ∀ v, HajosJ.nbrs E v = G.neighborFinset v := by
      intro v; ext t; simp [HajosJ.mem_nbrs, hEdef]
    have hG : HajosJ.Good E := by
      refine ⟨fun e he => ?_, fun v => ?_⟩
      · rw [hEdef, SimpleGraph.mem_edgeFinset] at he
        exact G.not_isDiag_of_mem_edgeSet he
      · rw [hnb, SimpleGraph.card_neighborFinset_eq_degree]
        have hle := hdeg4 v
        obtain ⟨k, hk⟩ := heven v
        omega
    have hne : E.Nonempty := by
      have hV2 : 1 < Fintype.card V := by omega
      obtain ⟨v, w, hvw⟩ := Fintype.exists_pair_of_one_lt_card hV2
      obtain ⟨p⟩ := hconn v w
      cases p with
      | nil => exact absurd rfl hvw
      | @cons _ u _ hvu _ =>
        exact ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr hvu⟩
    obtain ⟨D, hD_hajos, hD_bound⟩ := HajosJ.claim_all E.card E rfl hG hne
    have hnv_le : HajosJ.nv E ≤ Fintype.card V := Finset.card_le_univ _
    have hD_pos : 1 ≤ D.card := by
      by_contra h0
      have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
      have hE0 : E = ∅ := by rw [← hD_hajos.2.2, hD0]; simp
      exact hne.ne_empty hE0
    obtain ⟨C, hClen, hCD⟩ := hajos_to_cycleDecomp G D hD_hajos
    obtain ⟨P, hPlen, hPD⟩ := cycle_decomp_to_path_decomp hn_le hconn hCD (by omega) (by omega)
    exact ⟨P.length, by omega, isDecomp_to_hasPathDecomposition G P hPD⟩
  · -- Case 2: some v has G.degree v >= 5 -> since even and < n <= 10, G.degree v ∈ {6, 8}!
    push Not at hdeg4
    obtain ⟨v, hvgt4⟩ := hdeg4
    have hvlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    obtain ⟨k, hk⟩ := heven v
    have hv68 : G.degree v = 6 ∨ G.degree v = 8 := by omega
    obtain ⟨P, hPlen, hPD⟩ := deg6_or_deg8_case hn_le hconn heven hv68
    exact ⟨P.length, hPlen, isDecomp_to_hasPathDecomposition G P hPD⟩

end GallaiR3H1R1H1

theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R3_H1_R1.H1 :=
  GallaiR3H1R1H1.gallai_eulerian_le_ten
