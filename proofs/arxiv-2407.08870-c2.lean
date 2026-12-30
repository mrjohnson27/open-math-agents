import OMAStatements.S_arxiv_2407_08870_c2
import Mathlib

/-
Proof of the corrected edition arxiv-2407.08870-c2, the tight lower bounds for the 1-nearly edge
independence number of a graph of order n with maximum degree d, 3 ≤ d ≤ n - 2, and their
extremal graphs, Question 1 of Shozi (arXiv 2407.08870). The argument follows a plan by a Codex
worker of this account; the Lean proof was written in this thread, with no earlier Lean proof
of the question found.
Route. Deleting one edge of the adjacent pair leaves a matching, and the pair covers three
vertices, so 2 |M| ≤ n + 1 and |M| ≤ matching number + 1. A matching of a connected graph that
leaves a vertex uncovered gains an edge at a boundary vertex. A tree grown inside a connected
graph gets a proper colouring by d colours, so some colour class is a matching with at least
⌈(n - 1)/d⌉ edges. The minimum is attained by t overlapping stars with centres d i + 1.
-/

namespace OMA.P_arxiv_2407_08870_c2

open OMA.S_arxiv_2407_08870_c2 SimpleGraph Classical

variable {n : ℕ}



def vs (e : Sym2 (Fin n)) : Finset (Fin n) := Finset.univ.filter (· ∈ e)

lemma mem_vs {e : Sym2 (Fin n)} {v : Fin n} : v ∈ vs e ↔ v ∈ e := by simp [vs]

lemma vs_mk (x y : Fin n) : vs s(x, y) = {x, y} := by ext v; simp [vs]

lemma card_vs {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} (he : e ∈ G.edgeSet) :
    (vs e).card = 2 := by
  induction e using Sym2.ind with
  | h x y => rw [vs_mk, Finset.card_pair (G.mem_edgeSet.1 he).ne]

lemma meet_mk (a b c d : Fin n) : meet s(a, b) s(c, d) ↔ a = c ∨ a = d ∨ b = c ∨ b = d := by
  simp only [meet, Sym2.mem_iff]
  constructor
  · rintro ⟨v, h1, h2⟩
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> tauto
  · rintro (h | h | h | h)
    · exact ⟨a, Or.inl rfl, Or.inl h⟩
    · exact ⟨a, Or.inl rfl, Or.inr h⟩
    · exact ⟨b, Or.inr rfl, Or.inl h⟩
    · exact ⟨b, Or.inr rfl, Or.inr h⟩

lemma card_biUnion_matching {G : SimpleGraph (Fin n)} {Q : Finset (Sym2 (Fin n))}
    (hQ : isMatching G Q) : (Q.biUnion vs).card = 2 * Q.card := by
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun e he => card_vs (hQ.1 e he)), Finset.sum_const, smul_eq_mul,
      mul_comm]
  · intro e he f hf hef
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    exact hQ.2 e he f hf hef ⟨v, mem_vs.1 hv, mem_vs.1 hv'⟩

lemma isMatching_mono {G : SimpleGraph (Fin n)} {P Q : Finset (Sym2 (Fin n))}
    (hQ : isMatching G Q) (h : P ⊆ Q) : isMatching G P :=
  ⟨fun e he => hQ.1 e (h he), fun e he f hf => hQ.2 e (h he) f (h hf)⟩

lemma alpha_ge {G : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))} (hM : onePair G M) :
    M.card ≤ alpha G :=
  Finset.le_sup (f := Finset.card) (by simp [hM])

lemma matchNum_ge {G : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))} (hM : isMatching G M) :
    M.card ≤ matchNum G :=
  Finset.le_sup (f := Finset.card) (by simp [hM])

lemma onePair_core {G : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))} (hM : onePair G M) :
    ∃ e ∈ M, ∃ f ∈ M, e ≠ f ∧ meet e f ∧ isMatching G ((M.erase e).erase f) ∧
      isMatching G (M.erase e) ∧ ∀ g ∈ (M.erase e).erase f, ¬ meet g e ∧ ¬ meet g f := by
  obtain ⟨hE, e, he, f, hf, hef, hm, hu⟩ := hM
  refine ⟨e, he, f, hf, hef, hm, ⟨fun g hg => hE g (by simp at hg; exact hg.2.2), ?_⟩,
    ⟨fun g hg => hE g (by simp at hg; exact hg.2), ?_⟩, ?_⟩
  · intro p hp q hq hpq hm'
    simp only [Finset.mem_erase] at hp hq
    rcases hu p hp.2.2 q hq.2.2 hpq hm' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hp.2.1 h1
    · exact hp.1 h1
  · intro p hp q hq hpq hm'
    simp only [Finset.mem_erase] at hp hq
    rcases hu p hp.2 q hq.2 hpq hm' with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hp.1 h1
    · exact hq.1 h2
  · intro g hg
    simp only [Finset.mem_erase] at hg
    constructor
    · intro hge
      rcases hu g hg.2.2 e he hg.2.1 hge with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hg.2.1 h1
      · exact hg.1 h1
    · intro hgf
      rcases hu g hg.2.2 f hf hg.1 hgf with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hg.2.1 h1
      · exact hg.1 h1

lemma vs_union_card {G : SimpleGraph (Fin n)} {e f : Sym2 (Fin n)} (he : e ∈ G.edgeSet)
    (hf : f ∈ G.edgeSet) (hef : e ≠ f) : 3 ≤ (vs e ∪ vs f).card := by
  by_contra h
  push Not at h
  have h1 : vs e = vs e ∪ vs f :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [card_vs he]; omega)
  have h2 : vs f = vs e ∪ vs f :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [card_vs hf]; omega)
  apply hef
  ext v
  rw [← mem_vs, ← mem_vs (e := f), h1, ← h2]

/-- Vertex count for a set with exactly one adjacent pair. -/
lemma onePair_card_le {G : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))} (hM : onePair G M)
    {W : Finset (Fin n)} (hW : M.biUnion vs ⊆ W) : 2 * M.card ≤ W.card + 1 := by
  obtain ⟨e, he, f, hf, hef, -, hQ, -, hg⟩ := onePair_core hM
  have hfe : f ∈ M.erase e := Finset.mem_erase.2 ⟨hef.symm, hf⟩
  have hc : M.card = ((M.erase e).erase f).card + 2 := by
    rw [Finset.card_erase_of_mem hfe, Finset.card_erase_of_mem he]
    have : 2 ≤ M.card := by
      have : ({e, f} : Finset _) ⊆ M := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card this
      rwa [Finset.card_pair hef] at h2
    omega
  have hdisj : Disjoint (((M.erase e).erase f).biUnion vs) (vs e ∪ vs f) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨g, hg', hvg⟩ := Finset.mem_biUnion.1 hv
    rcases Finset.mem_union.1 hv' with h | h
    · exact (hg g hg').1 ⟨v, mem_vs.1 hvg, mem_vs.1 h⟩
    · exact (hg g hg').2 ⟨v, mem_vs.1 hvg, mem_vs.1 h⟩
  have hsub : ((M.erase e).erase f).biUnion vs ∪ (vs e ∪ vs f) ⊆ W := by
    refine subset_trans ?_ hW
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · obtain ⟨g, hg', hvg⟩ := Finset.mem_biUnion.1 h
      exact Finset.mem_biUnion.2 ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg'), hvg⟩
    · rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_biUnion.2 ⟨e, he, h⟩
      · exact Finset.mem_biUnion.2 ⟨f, hf, h⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, card_biUnion_matching hQ] at this
  have h3 := vs_union_card (hM.1 e he) (hM.1 f hf) hef
  omega

lemma onePair_le_matchNum {G : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))}
    (hM : onePair G M) : M.card ≤ matchNum G + 1 := by
  obtain ⟨e, he, f, hf, hef, -, -, hP, -⟩ := onePair_core hM
  have := matchNum_ge hP
  rw [Finset.card_erase_of_mem he] at this
  omega




lemma boundary {G : SimpleGraph (Fin n)} (hc : G.Connected) {U : Finset (Fin n)} {w u : Fin n}
    (hw : w ∈ U) (hu : u ∉ U) : ∃ x ∈ U, ∃ y, y ∉ U ∧ G.Adj x y := by
  obtain ⟨p⟩ := hc.preconnected w u
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart (U : Set (Fin n)) hw hu
  exact ⟨d.fst, h1, d.snd, h2, d.adj⟩

lemma exists_mem_sym2 (e : Sym2 (Fin n)) : ∃ v, v ∈ e := by
  induction e using Sym2.ind with
  | h x y => exact ⟨x, Sym2.mem_mk_left x y⟩

/-- A matching that leaves a vertex uncovered extends to a set with one adjacent pair. -/
lemma extend {G : SimpleGraph (Fin n)} (hc : G.Connected) {P : Finset (Sym2 (Fin n))}
    (hP : isMatching G P) (h0 : 0 < P.card) (hlt : 2 * P.card < n) :
    P.card + 1 ≤ alpha G := by
  set U := P.biUnion vs with hU
  have hUc : U.card < (Finset.univ : Finset (Fin n)).card := by
    rw [hU, card_biUnion_matching hP, Finset.card_univ, Fintype.card_fin]; exact hlt
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hUc
  obtain ⟨e0, he0⟩ := Finset.card_pos.1 h0
  obtain ⟨w, hw⟩ := exists_mem_sym2 e0
  have hwU : w ∈ U := Finset.mem_biUnion.2 ⟨e0, he0, mem_vs.2 hw⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := boundary hc hwU hu
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 hx
  rw [mem_vs] at hxe
  have hyP : ∀ g ∈ P, y ∉ g := fun g hg hyg =>
    hy (Finset.mem_biUnion.2 ⟨g, hg, mem_vs.2 hyg⟩)
  have hnot : s(x, y) ∉ P := fun h => hyP _ h (Sym2.mem_mk_right x y)
  have hne : e ≠ s(x, y) := fun h => hnot (h ▸ he)
  have key : ∀ q ∈ P, meet s(x, y) q → q = e := by
    intro q hq ⟨z, hz1, hz2⟩
    rcases Sym2.mem_iff.1 hz1 with rfl | rfl
    · by_contra hqe
      exact hP.2 q hq e he hqe ⟨z, hz2, hxe⟩
    · exact absurd hz2 (hyP q hq)
  refine le_trans ?_ (alpha_ge (M := insert s(x, y) P) ?_)
  · rw [Finset.card_insert_of_notMem hnot]
  refine ⟨?_, e, Finset.mem_insert_of_mem he, s(x, y), Finset.mem_insert_self _ _, hne,
    ⟨x, hxe, Sym2.mem_mk_left x y⟩, ?_⟩
  · intro g hg
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact hxy
    · exact hP.1 g hg
  · intro p hp q hq hpq hm
    rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
    · exact absurd rfl hpq
    · exact Or.inr ⟨rfl, key q hq hm⟩
    · refine Or.inl ⟨key p hp ?_, rfl⟩
      obtain ⟨z, h1, h2⟩ := hm
      exact ⟨z, h2, h1⟩
    · exact absurd hm (hP.2 p hp q hq hpq)




/-- Growing a tree inside a connected graph, with its edges properly coloured by `d` colours. -/
lemma grow {G : SimpleGraph (Fin n)} (hc : G.Connected) {d : ℕ} (hd : 0 < d)
    (hmax : G.maxDegree ≤ d) :
    ∀ k, k + 1 ≤ n → ∃ U : Finset (Fin n), ∃ F : Finset (Sym2 (Fin n)), ∃ c : Sym2 (Fin n) → Fin d,
      U.card = k + 1 ∧ F.card = k ∧ (∀ e ∈ F, e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ U) ∧
      (∀ e ∈ F, ∀ f ∈ F, e ≠ f → meet e f → c e ≠ c f) := by
  intro k
  induction k with
  | zero =>
    intro h
    exact ⟨{⟨0, by omega⟩}, ∅, fun _ => ⟨0, hd⟩, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨U, F, c, hU, hF, hE, hcol⟩ := ih (by omega)
    have hUc : U.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hUc
    obtain ⟨w, hw⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx, y, hy, hxy⟩ := boundary hc hw hu
    have hyF : ∀ g ∈ F, y ∉ g := fun g hg hyg => hy ((hE g hg).2 y hyg)
    have hnot : s(x, y) ∉ F := fun h => hyF _ h (Sym2.mem_mk_right x y)
    set C := (F.filter (fun e => x ∈ e)).image c with hCdef
    have hCsub : F.filter (fun e => x ∈ e) ⊆ (G.incidenceFinset x).erase s(x, y) := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_erase, mem_incidenceFinset]
      exact ⟨fun h => hnot (h ▸ he.1), (hE e he.1).1, he.2⟩
    have hCc : C.card < (Finset.univ : Finset (Fin d)).card := by
      have h1 := Finset.card_le_card hCsub
      have hmem : s(x, y) ∈ G.incidenceFinset x := by
        rw [mem_incidenceFinset]; exact ⟨hxy, Sym2.mem_mk_left x y⟩
      rw [Finset.card_erase_of_mem hmem, card_incidenceFinset_eq_degree] at h1
      have h2 := G.degree_le_maxDegree x
      have h3 : 0 < G.degree x := G.degree_pos_iff_exists_adj x |>.2 ⟨y, hxy⟩
      have h4 := Finset.card_image_le (s := F.filter (fun e => x ∈ e)) (f := c)
      rw [Finset.card_univ, Fintype.card_fin, hCdef]
      omega
    obtain ⟨γ, -, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hCc
    refine ⟨insert y U, insert s(x, y) F, Function.update c s(x, y) γ, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hy, hU]
    · rw [Finset.card_insert_of_notMem hnot, hF]
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · refine ⟨hxy, fun v hv => ?_⟩
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact Finset.mem_insert_of_mem hx
        · exact Finset.mem_insert_self _ _
      · exact ⟨(hE e he).1, fun v hv => Finset.mem_insert_of_mem ((hE e he).2 v hv)⟩
    · have side : ∀ g ∈ F, meet s(x, y) g → c g ≠ γ := by
        intro g hg ⟨z, hz1, hz2⟩ hcg
        rcases Sym2.mem_iff.1 hz1 with rfl | rfl
        · exact hγ (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, hz2⟩, hcg⟩)
        · exact hyF g hg hz2
      intro e he f hf hef hm
      have upd : ∀ g ∈ F, Function.update c s(x, y) γ g = c g := fun g hg =>
        Function.update_of_ne (fun h : g = s(x, y) => hnot (h ▸ hg)) _ _
      rcases Finset.mem_insert.1 he with rfl | he <;> rcases Finset.mem_insert.1 hf with rfl | hf
      · exact absurd rfl hef
      · rw [Function.update_self, upd f hf]; exact (side f hf hm).symm
      · rw [Function.update_self, upd e he]
        obtain ⟨z, h1, h2⟩ := hm
        exact side e he ⟨z, h2, h1⟩
      · rw [upd e he, upd f hf]; exact hcol e he f hf hef hm

/-- A connected graph on `n` vertices with maximum degree at most `d` has a matching of every
size `t` with `(t - 1) d < n - 1`. -/
lemma large {G : SimpleGraph (Fin n)} (hc : G.Connected) {d t : ℕ} (hd : 0 < d)
    (hmax : G.maxDegree ≤ d) (hn : 1 ≤ n) (ht : d * (t - 1) < n - 1) :
    ∃ M, isMatching G M ∧ M.card = t := by
  obtain ⟨U, F, c, -, hF, hE, hcol⟩ := grow hc hd hmax (n - 1) (by omega)
  obtain ⟨γ, -, hγ⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := F) (t := (Finset.univ : Finset (Fin d))) (f := c) (n := t - 1)
    (fun _ _ => Finset.mem_univ _) (by rw [Finset.card_univ, Fintype.card_fin, hF]; exact ht)
  have hmatch : isMatching G (F.filter fun e => c e = γ) := by
    refine ⟨fun e he => (hE e (Finset.mem_filter.1 he).1).1, ?_⟩
    intro e he f hf hef hm
    rw [Finset.mem_filter] at he hf
    exact hcol e he.1 f hf.1 hef hm (he.2.trans hf.2.symm)
  obtain ⟨M, hM, hMc⟩ := Finset.exists_subset_card_eq (s := F.filter fun e => c e = γ)
    (n := t) (by omega)
  exact ⟨M, isMatching_mono hmatch hM, hMc⟩




lemma two_nbrs {G : SimpleGraph (Fin n)} {v : Fin n} (h : 2 ≤ G.degree v) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
  exact ⟨a, b, hab, (mem_neighborFinset _ _ _).1 ha, (mem_neighborFinset _ _ _).1 hb⟩

lemma onePair_pair {G : SimpleGraph (Fin n)} {v a b : Fin n} (hab : a ≠ b) (ha : G.Adj v a)
    (hb : G.Adj v b) : onePair G {s(v, a), s(v, b)} := by
  have hne : s(v, a) ≠ s(v, b) := fun h => hab (Sym2.congr_right.1 h)
  refine ⟨?_, s(v, a), by simp, s(v, b), by simp, hne,
    ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ha
    · exact hb
  · intro p hp q hq hpq _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hpq

lemma onePair_triple {G : SimpleGraph (Fin n)} {v a b x y : Fin n} (hab : a ≠ b)
    (ha : G.Adj v a) (hb : G.Adj v b) (hxy : G.Adj x y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
    onePair G {s(v, a), s(v, b), s(x, y)} ∧ ({s(v, a), s(v, b), s(x, y)} : Finset _).card = 3 := by
  have h1 : s(v, a) ≠ s(v, b) := fun h => hab (Sym2.congr_right.1 h)
  have n1 : ¬ meet s(v, a) s(x, y) := by rw [meet_mk]; tauto
  have n2 : ¬ meet s(v, b) s(x, y) := by rw [meet_mk]; tauto
  have h2 : s(v, a) ≠ s(x, y) := fun h => by
    rw [h] at n1; exact n1 ⟨x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have h3 : s(v, b) ≠ s(x, y) := fun h => by
    rw [h] at n2; exact n2 ⟨x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have symm' : ∀ e f : Sym2 (Fin n), meet e f → meet f e := fun e f ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩
  refine ⟨⟨?_, s(v, a), by simp, s(v, b), by simp, h1,
    ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, ?_⟩, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hxy
  · intro p hp q hq hpq hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hpq
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩
      | exact absurd hm n1
      | exact absurd hm n2
      | exact absurd (symm' _ _ hm) n1
      | exact absurd (symm' _ _ hm) n2
  · rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

/-- The unrestricted part: `α′₁ ≥ 2`, with equality exactly for the star forms. -/
lemma general {G : SimpleGraph (Fin n)} {d : ℕ} (hd : 3 ≤ d) (hn : 0 < n)
    (hmax : G.maxDegree = d) : 2 ≤ alpha G ∧ (alpha G = 2 ↔ starForm G d) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hmax] at hv
  have low : 2 ≤ alpha G := by
    obtain ⟨a, b, hab, ha, hb⟩ := two_nbrs (G := G) (v := v) (by omega)
    have := alpha_ge (onePair_pair hab ha hb)
    rwa [Finset.card_pair (fun h => hab (Sym2.congr_right.1 h))] at this
  refine ⟨low, ⟨fun h2 => ?_, fun hs => ?_⟩⟩
  · refine ⟨v, hv.symm, fun x y hxy => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hxv, hyv, h3⟩ := hcon
    have hN : (G.neighborFinset v).card = d := by rw [card_neighborFinset_eq_degree]; exact hv.symm
    have hR : 2 ≤ (((G.neighborFinset v).erase x).erase y).card := by
      have e1 := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := x)
      have e2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset v).erase x) (a := y)
      by_cases hd4 : 4 ≤ d
      · omega
      have hd3 : d = 3 := by omega
      by_cases hvx : G.Adj v x
      · have hvy := h3 hd3 hvx
        have : y ∉ (G.neighborFinset v).erase x := fun h =>
          hvy ((mem_neighborFinset _ _ _).1 (Finset.mem_of_mem_erase h))
        rw [Finset.erase_eq_of_notMem this,
          Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).2 hvx)]
        omega
      · have : x ∉ G.neighborFinset v := fun h => hvx ((mem_neighborFinset _ _ _).1 h)
        rw [Finset.erase_eq_of_notMem this] at e2 ⊢
        omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hR
    simp only [Finset.mem_erase, mem_neighborFinset] at ha hb
    obtain ⟨M3, M3c⟩ := onePair_triple hab ha.2.2 hb.2.2 hxy (Ne.symm hxv) (Ne.symm hyv)
      ha.2.1 ha.1 hb.2.1 hb.1
    have := alpha_ge M3
    omega
  · refine le_antisymm (Finset.sup_le fun M hM => ?_) low
    rw [Finset.mem_filter] at hM
    obtain ⟨w, hw, hall⟩ := hs
    by_cases hd3 : d = 3
    · have hW : M.biUnion vs ⊆ insert w (G.neighborFinset w) := by
        intro p hp
        obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.1 hp
        rw [mem_vs] at hpe
        have hE := hM.2.1 e he
        induction e using Sym2.ind with
        | h x y =>
          have hxy : G.Adj x y := hE
          simp only [Finset.mem_insert, mem_neighborFinset]
          rcases Sym2.mem_iff.1 hpe with rfl | rfl
          · rcases hall _ _ hxy with h | h | h
            · exact Or.inl h
            · exact Or.inr (h ▸ hxy.symm)
            · exact Or.inr h.2.1
          · rcases hall _ _ hxy with h | h | h
            · exact Or.inr (h ▸ hxy)
            · exact Or.inl h
            · exact Or.inr h.2.2
      have := onePair_card_le hM.2 hW
      rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hw] at this
      omega
    · have hvin : ∀ e ∈ M, w ∈ e := by
        intro e he
        have hE := hM.2.1 e he
        induction e using Sym2.ind with
        | h x y =>
          rcases hall _ _ hE with h | h | h
          · exact h ▸ Sym2.mem_mk_left _ _
          · exact h ▸ Sym2.mem_mk_right _ _
          · exact absurd h.1 hd3
      by_contra hlt
      push Not at hlt
      obtain ⟨e, he, f, hf, hef, -, -, -, hg⟩ := onePair_core hM.2
      have hQ : 0 < ((M.erase e).erase f).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hef.symm, hf⟩),
          Finset.card_erase_of_mem he]
        omega
      obtain ⟨g, hgQ⟩ := Finset.card_pos.1 hQ
      exact (hg g hgQ).1 ⟨w, hvin g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hgQ)),
        hvin e he⟩



lemma arith {n d : ℕ} (hd : 3 ≤ d) (hn : d + 2 ≤ n) :
    2 ≤ (n + d - 2) / d ∧ d * ((n + d - 2) / d - 1) < n - 1 ∧ n - 1 ≤ d * ((n + d - 2) / d) ∧
    2 * ((n + d - 2) / d) + 1 ≤ n := by
  have h1 := Nat.div_add_mod (n + d - 2) d
  have h2 := Nat.mod_lt (n + d - 2) (by omega : d > 0)
  generalize (n + d - 2) / d = q at h1 h2 ⊢
  generalize (n + d - 2) % d = r at h1 h2 ⊢
  have hq : 2 ≤ q := by
    by_contra h
    push Not at h
    have : d * q ≤ d * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h3 : d * (q - 1) = d * q - d := by rw [Nat.mul_sub_one]
  have h4 : 3 * (q - 1) ≤ d * (q - 1) := Nat.mul_le_mul_right _ hd
  refine ⟨hq, ?_, ?_, ?_⟩ <;> omega




/-- `u` is the centre `d i + 1` of block `i < t`, and `v` lies in `[d i, d i + d]`. -/
def blockRel (d t : ℕ) (u v : Fin n) : Prop :=
  ∃ i < t, u.val = d * i + 1 ∧ d * i ≤ v.val ∧ v.val ≤ d * i + d

/-- `t` overlapping stars with `d` edges each. -/
def blocks (n d t : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel (blockRel d t)

lemma blocks_adj {d t : ℕ} {u v : Fin n} :
    (blocks n d t).Adj u v ↔ u ≠ v ∧ (blockRel d t u v ∨ blockRel d t v u) :=
  SimpleGraph.fromRel_adj _ _ _

lemma centre_eq {d i j : ℕ} (hd : 0 < d) (h : d * i + 1 = d * j + 1) : i = j :=
  Nat.eq_of_mul_eq_mul_left hd (by omega)

/-- A centre lies in no other block. -/
lemma centre_block {d i j : ℕ} (hd : 2 ≤ d) (h1 : d * j ≤ d * i + 1) (h2 : d * i + 1 ≤ d * j + d) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have : d * (i + 1) ≤ d * j := Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at this
    omega
  · exact h
  · have : d * (j + 1) ≤ d * i := Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at this
    omega

lemma blocks_degree_le {d t : ℕ} (hd : 2 ≤ d) (u : Fin n) : (blocks n d t).degree u ≤ d := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hc : ∃ i < t, u.val = d * i + 1
  · obtain ⟨i, hi, hu⟩ := hc
    have hsub : (blocks n d t).neighborFinset u ⊆
        (Finset.univ.filter fun w : Fin n => d * i ≤ w.val ∧ w.val ≤ d * i + d).erase u := by
      intro w hw
      rw [mem_neighborFinset, blocks_adj] at hw
      obtain ⟨hne, ⟨j, hj, hu', h1, h2⟩ | ⟨j, hj, hw', h1, h2⟩⟩ := hw
      · have := centre_eq (by omega) (hu.symm.trans hu')
        subst this
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Ne.symm hne, h1, h2⟩
      · have := centre_block hd (hu ▸ h1) (hu ▸ h2)
        subst this
        exact absurd (Fin.ext (hu.trans hw'.symm)) hne
    refine le_trans (Finset.card_le_card hsub) ?_
    have hu_mem : u ∈ Finset.univ.filter fun w : Fin n => d * i ≤ w.val ∧ w.val ≤ d * i + d := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [Finset.card_erase_of_mem hu_mem]
    have : (Finset.univ.filter fun w : Fin n => d * i ≤ w.val ∧ w.val ≤ d * i + d).card ≤
        (Finset.Icc (d * i) (d * i + d)).card := by
      refine Finset.card_le_card_of_injOn (fun w => w.val) ?_ ?_
      · intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
        simp only [Finset.coe_Icc, Set.mem_Icc]
        exact hw
      · intro a _ b _ h; exact Fin.ext h
    rw [Nat.card_Icc] at this
    omega
  · push Not at hc
    have hsub : ((blocks n d t).neighborFinset u).card ≤ (Finset.Icc (u.val / d - 1) (u.val / d)).card := by
      refine Finset.card_le_card_of_injOn (fun w => (w.val - 1) / d) ?_ ?_
      · intro w hw
        simp only [Finset.coe_Icc, Set.mem_Icc]
        rw [Finset.mem_coe, mem_neighborFinset, blocks_adj] at hw
        obtain ⟨hne, ⟨j, hj, hu', h1, h2⟩ | ⟨j, hj, hw', h1, h2⟩⟩ := hw
        · exact absurd hu' (hc j hj)
        · have hj' : (w.val - 1) / d = j := by
            rw [hw', Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
          rw [hj']
          constructor
          · have : u.val / d ≤ j + 1 := by
              apply Nat.div_le_of_le_mul; rw [Nat.mul_succ]; omega
            omega
          · exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h1)
      · intro a ha b hb h
        rw [Finset.mem_coe, mem_neighborFinset, blocks_adj] at ha hb
        obtain ⟨-, ⟨j, hj, hu', -, -⟩ | ⟨j, hj, ha', -, -⟩⟩ := ha
        · exact absurd hu' (hc j hj)
        obtain ⟨-, ⟨k, hk, hu', -, -⟩ | ⟨k, hk, hb', -, -⟩⟩ := hb
        · exact absurd hu' (hc k hk)
        simp only at h
        rw [ha', hb', Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega),
          Nat.mul_div_cancel_left _ (by omega)] at h
        exact Fin.ext (by rw [ha', hb', h])
    rw [Nat.card_Icc] at hsub
    omega

lemma blocks_degree_one {d t : ℕ} (hd : 1 ≤ d) (ht : 0 < t) (hdn : d < n) :
    d ≤ (blocks n d t).degree ⟨1, by omega⟩ := by
  rw [← card_neighborFinset_eq_degree]
  have : ((Finset.range (d + 1)).erase 1).card ≤ ((blocks n d t).neighborFinset ⟨1, by omega⟩).card := by
    refine Finset.card_le_card_of_injOn (fun k => (⟨k % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) ?_ ?_
    · intro k hk
      simp only [Finset.coe_erase, Finset.coe_range, Set.mem_sdiff, Set.mem_Iio,
        Set.mem_singleton_iff] at hk
      rw [Finset.mem_coe, mem_neighborFinset, blocks_adj]
      have hk' : k % n = k := Nat.mod_eq_of_lt (by omega)
      refine ⟨fun h => hk.2 ?_, Or.inl ⟨0, ht, rfl, by simp, ?_⟩⟩
      · have := congrArg Fin.val h; simp only at this; omega
      · simp only; omega
    · intro a ha b hb h
      simp only [Finset.coe_erase, Finset.coe_range, Set.mem_sdiff, Set.mem_Iio] at ha hb
      have := congrArg Fin.val h
      simp only at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_range] at this
  omega

lemma blocks_maxDegree {d t : ℕ} (hd : 2 ≤ d) (ht : 0 < t) (hdn : d < n) :
    (blocks n d t).maxDegree = d :=
  le_antisymm ((blocks n d t).maxDegree_le_of_forall_degree_le d (blocks_degree_le hd))
    (le_trans (blocks_degree_one (by omega) ht hdn) ((blocks n d t).degree_le_maxDegree _))

lemma blocks_edge {d t : ℕ} {e : Sym2 (Fin n)} (he : e ∈ (blocks n d t).edgeSet) :
    ∃ i < t, ∃ v ∈ e, v.val = d * i + 1 := by
  induction e using Sym2.ind with
  | h x y =>
    have h := blocks_adj.1 he
    rcases h.2 with ⟨i, hi, hx, -, -⟩ | ⟨i, hi, hy, -, -⟩
    · exact ⟨i, hi, x, Sym2.mem_mk_left _ _, hx⟩
    · exact ⟨i, hi, y, Sym2.mem_mk_right _ _, hy⟩

lemma blocks_matchNum {d t : ℕ} (hd : 0 < d) : matchNum (blocks n d t) ≤ t := by
  refine Finset.sup_le fun M hM => ?_
  rw [Finset.mem_filter] at hM
  have hM := hM.2
  have hex : ∀ e ∈ M, ∃ i, i < t ∧ ∃ v ∈ e, v.val = d * i + 1 := fun e he => by
    obtain ⟨i, hi, h⟩ := blocks_edge (hM.1 e he); exact ⟨i, hi, h⟩
  have := Finset.card_le_card_of_injOn
    (fun e => if h : ∃ i, i < t ∧ ∃ v ∈ e, v.val = d * i + 1 then Classical.choose h else 0)
    (s := M) (t := Finset.range t) ?_ ?_
  · simpa using this
  · intro e he
    rw [Finset.mem_coe] at he
    simp only [dif_pos (hex e he), Finset.coe_range, Set.mem_Iio]
    exact (Classical.choose_spec (hex e he)).1
  · intro e he f hf h
    rw [Finset.mem_coe] at he hf
    simp only [dif_pos (hex e he), dif_pos (hex f hf)] at h
    obtain ⟨-, v, hv, hv'⟩ := Classical.choose_spec (hex e he)
    obtain ⟨-, w, hw, hw'⟩ := Classical.choose_spec (hex f hf)
    rw [h] at hv'
    have : v = w := Fin.ext (hv'.trans hw'.symm)
    subst this
    by_contra hef
    exact hM.2 e he f hf hef ⟨v, hv, hw⟩

lemma blocks_connected {d t : ℕ} (hd : 2 ≤ d) (hn : 0 < n) (hcov : n - 1 ≤ d * t) :
    (blocks n d t).Connected := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  suffices h : ∀ k (v : Fin n), v.val = k → (blocks n d t).Reachable ⟨0, hn⟩ v by
    refine ⟨fun u v => ?_⟩
    exact (h _ u rfl).symm.trans (h _ v rfl)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv
    by_cases h0 : k = 0
    · subst h0
      have : v = ⟨0, hn⟩ := Fin.ext hv
      rw [this]
    have hdm := Nat.div_add_mod (k - 1) d
    have hml := Nat.mod_lt (k - 1) (by omega : d > 0)
    generalize (k - 1) / d = i at hdm hml
    generalize (k - 1) % d = r at hdm hml
    have hk : k < n := hv ▸ v.isLt
    have hi : i < t := by
      by_contra h
      push Not at h
      have : d * t ≤ d * i := Nat.mul_le_mul_left _ h
      omega
    by_cases hr : r = 0
    · -- `v` is a centre; step down to `d i`
      have hw : d * i < n := by omega
      refine (ih (d * i) (by omega) ⟨d * i, hw⟩ rfl).trans (Adj.reachable ?_)
      rw [blocks_adj]
      refine ⟨fun h => ?_, Or.inr ⟨i, hi, by omega, le_refl _, Nat.le_add_right _ _⟩⟩
      have := congrArg Fin.val h; simp only at this; omega
    · have hw : d * i + 1 < n := by omega
      refine (ih (d * i + 1) (by omega) ⟨d * i + 1, hw⟩ rfl).trans (Adj.reachable ?_)
      rw [blocks_adj]
      refine ⟨fun h => ?_, Or.inl ⟨i, hi, rfl, by omega, by omega⟩⟩
      have := congrArg Fin.val h; simp only at this; omega




lemma connected_part {G : SimpleGraph (Fin n)} {d : ℕ} (hd : 3 ≤ d) (hn : d + 2 ≤ n)
    (hmax : G.maxDegree = d) (hc : G.Connected) :
    (n + d - 2) / d + 1 ≤ alpha G ∧
      (alpha G = (n + d - 2) / d + 1 ↔
        n ≤ 2 * ((n + d - 2) / d) + 2 ∨ matchNum G = (n + d - 2) / d) := by
  obtain ⟨ht2, ht1, -, ht3⟩ := arith hd hn
  generalize (n + d - 2) / d = t at ht2 ht1 ht3 ⊢
  obtain ⟨M, hM, hMc⟩ := large hc (d := d) (t := t) (by omega) hmax.le (by omega) ht1
  have low : t + 1 ≤ alpha G := by
    have := extend hc hM (by omega) (by omega)
    rwa [hMc] at this
  refine ⟨low, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases hsmall : n ≤ 2 * t + 2
    · exact Or.inl hsmall
    refine Or.inr (le_antisymm (Finset.sup_le fun P hP => ?_) (hMc ▸ matchNum_ge hM))
    rw [Finset.mem_filter] at hP
    by_contra hlt
    push Not at hlt
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq (s := P) (n := t + 1) (by omega)
    have := extend hc (isMatching_mono hP.2 hQ) (by omega) (by omega)
    omega
  · refine le_antisymm (Finset.sup_le fun P hP => ?_) low
    rw [Finset.mem_filter] at hP
    rcases h with h | h
    · have := onePair_card_le hP.2 (W := Finset.univ) (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    · have := onePair_le_matchNum hP.2
      omega

lemma star_example {d : ℕ} (hd : 3 ≤ d) (hn : d + 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.maxDegree = d ∧ alpha G = 2 := by
  refine ⟨blocks n d 1, blocks_maxDegree (by omega) one_pos (by omega), ?_⟩
  refine ((general hd (by omega) (blocks_maxDegree (by omega) one_pos (by omega))).2).2 ?_
  refine ⟨⟨1, by omega⟩, le_antisymm (blocks_degree_le (by omega) _)
    (blocks_degree_one (by omega) one_pos (by omega)), fun x y hxy => ?_⟩
  rcases (blocks_adj.1 hxy).2 with ⟨i, hi, hx, -, -⟩ | ⟨i, hi, hy, -, -⟩
  · have : i = 0 := by omega
    subst this
    exact Or.inl (Fin.ext hx)
  · have : i = 0 := by omega
    subst this
    exact Or.inr (Or.inl (Fin.ext hy))

lemma connected_example {d : ℕ} (hd : 3 ≤ d) (hn : d + 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.maxDegree = d ∧ G.Connected ∧
      alpha G = (n + d - 2) / d + 1 := by
  obtain ⟨ht2, -, hcov, -⟩ := arith hd hn
  have hmax := blocks_maxDegree (n := n) (d := d) (t := (n + d - 2) / d) (by omega) (by omega)
    (by omega)
  have hc := blocks_connected (n := n) (d := d) (t := (n + d - 2) / d) (by omega) (by omega) hcov
  refine ⟨_, hmax, hc, le_antisymm (Finset.sup_le fun P hP => ?_) (connected_part hd hn hmax hc).1⟩
  rw [Finset.mem_filter] at hP
  have h1 := onePair_le_matchNum hP.2
  have h2 := blocks_matchNum (n := n) (d := d) (t := (n + d - 2) / d) (by omega)
  omega



end OMA.P_arxiv_2407_08870_c2

open OMA.P_arxiv_2407_08870_c2 OMA.S_arxiv_2407_08870_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_08870_c2.main := by
  intro n d hd hn
  exact ⟨fun G hG => general hd (by omega) hG, star_example hd hn,
    fun G hG hc => connected_part hd hn hG hc, connected_example hd hn⟩
