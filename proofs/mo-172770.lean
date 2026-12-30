import OMAStatements.S_mo_172770
import Mathlib

namespace OMA.W217_172770

open OMA.S_mo_172770 SimpleGraph

lemma key {V : Type*} {G : SimpleGraph V} {s t : V} (p : G.Path s t) {a : V}
    (ha : a ∈ internalVertices p) (hna : ∀ c ∈ internalVertices p, ¬ G.Adj c a) :
    ∃ (h1 : G.Adj s a) (h2 : G.Adj a t), p.val = .cons h1 (.cons h2 .nil) := by
  obtain ⟨hs, has, hat⟩ := ha
  obtain ⟨i, rfl, hi⟩ := (Walk.mem_support_iff_exists_getVert).1 hs
  have inj := p.property.getVert_injOn
  have hi0 : i ≠ 0 := by rintro rfl; simp at has
  have hiL : i ≠ p.val.length := by rintro rfl; simp at hat
  have h1 : i = 1 := by
    by_contra hne
    apply hna (p.val.getVert (i-1))
    · refine ⟨p.val.getVert_mem_support _, ?_, ?_⟩
      · intro h
        have := inj (show i-1 ∈ {j | j ≤ p.val.length} by simp; omega)
          (show 0 ∈ {j | j ≤ p.val.length} by simp) (by simpa using h)
        omega
      · intro h
        have := inj (show i-1 ∈ {j | j ≤ p.val.length} by simp; omega)
          (show p.val.length ∈ {j | j ≤ p.val.length} by simp) (by simpa using h)
        omega
    · have := p.val.adj_getVert_succ (i := i-1) (by omega)
      rwa [show i-1+1 = i by omega] at this
  have hL : p.val.length = 2 := by
    by_contra hne
    apply hna (p.val.getVert (i+1))
    · refine ⟨p.val.getVert_mem_support _, ?_, ?_⟩
      · intro h
        have := inj (show i+1 ∈ {j | j ≤ p.val.length} by simp; omega)
          (show 0 ∈ {j | j ≤ p.val.length} by simp) (by simpa using h)
        omega
      · intro h
        have := inj (show i+1 ∈ {j | j ≤ p.val.length} by simp; omega)
          (show p.val.length ∈ {j | j ≤ p.val.length} by simp) (by simpa using h)
        omega
    · exact (p.val.adj_getVert_succ (i := i) (by omega)).symm
  subst h1
  obtain ⟨w, hw⟩ := p
  simp only at hL ⊢
  cases w with
  | nil => simp at hL
  | cons h1 w =>
    cases w with
    | nil => simp at hL
    | cons h2 w =>
      cases w with
      | nil => exact ⟨h1, h2, rfl⟩
      | cons h3 w => simp at hL

lemma disj {V : Type*} {G : SimpleGraph V} {s t : V} (p q : G.Path s t) (hpq : p ≠ q)
    (h : NonAdjacent internalVertices p q) :
    Disjoint (internalVertices p) (internalVertices q) := by
  rw [Set.disjoint_left]
  intro a hap haq
  obtain ⟨h1, h2, e1⟩ := key p hap (fun c hc hca => h hc haq hca)
  obtain ⟨h1', h2', e2⟩ := key q haq (fun c hc hca => h hap hc hca.symm)
  exact hpq (Subtype.ext (e1.trans e2.symm))

lemma first_step {V : Type*} {G : SimpleGraph V} {s t : V} (p : G.Path s t) (hst : s ≠ t) :
    ∃ x ∈ p.val.support, G.Adj s x := by
  obtain ⟨w, hw⟩ := p
  cases w with
  | nil => exact absurd rfl hst
  | cons h w' => exact ⟨_, by simp, h⟩

section part3
variable {V : Type*} (G : SimpleGraph V)

lemma hA (x : V) : (terminalExtension G).Adj (Sum.inr false) (Sum.inl x) := by
  simp [terminalExtension, SimpleGraph.fromRel_adj]

lemma hB (x : V) : (terminalExtension G).Adj (Sum.inl x) (Sum.inr true) := by
  simp [terminalExtension, SimpleGraph.fromRel_adj]

lemma hC (x y : V) : (terminalExtension G).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := by
  simp only [terminalExtension, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun e => G.ne_of_adj h (Sum.inl_injective e), Or.inl h⟩

lemma hD (b : Bool) : ¬ (terminalExtension G).Adj (Sum.inr false) (Sum.inr b) := by
  simp [terminalExtension, SimpleGraph.fromRel_adj]

def P (x : V) : (terminalExtension G).Path (Sum.inr false) (Sum.inr true) :=
  ⟨.cons (hA G x) (.cons (hB G x) .nil), by simp [SimpleGraph.Walk.cons_isPath_iff]⟩

lemma int_P (x : V) (a : V ⊕ Bool) : a ∈ internalVertices (P G x) ↔ a = Sum.inl x := by
  simp only [internalVertices, P, Set.mem_ofPred_eq, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h | h | h, h1, h2⟩
    · exact absurd h h1
    · exact h
    · exact absurd h h2
  · rintro rfl
    simp

end part3
end OMA.W217_172770

open OMA.W217_172770 OMA.S_mo_172770 SimpleGraph in
set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_mo_172770.main := by
  refine ⟨?_,fun V G s t => ⟨fun p q hpq h => disj p q hpq h,?_⟩,?_⟩
  · intro V G s t ι
    classical
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨⟨fun i j => ?_⟩, fun ⟨i⟩ => ⟨(f i).val⟩⟩
      by_contra hij
      by_cases hst : s = t
      · subst hst
        exact hij (f.injective ((Path.loop_eq _).trans (Path.loop_eq _).symm))
      · obtain ⟨x, hx, hsx⟩ := first_step (f i) hst
        exact hf hij (a := x) (b := s) hx (f j).val.start_mem_support hsx.symm
    · rintro ⟨hs, hr⟩
      by_cases hne : Nonempty ι
      · obtain ⟨w⟩ := hr hne
        let p : G.Path s t := w.toPath
        exact ⟨⟨fun _ => p, fun i j _ => Subsingleton.elim i j⟩,
          fun i j hij => absurd (Subsingleton.elim i j) hij⟩
      · exact ⟨⟨fun i => (hne ⟨i⟩).elim, fun i => (hne ⟨i⟩).elim⟩, fun i => (hne ⟨i⟩).elim⟩
  · intro ι
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      simp only [conflictGraph, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact h (hf hij)
      · exact h (hf hij.symm)
    · rintro ⟨f, hf⟩
      refine ⟨f, fun i j hij => ?_⟩
      have hne : f i ≠ f j := fun h => hij (f.injective h)
      by_contra hna
      exact hf ⟨i, rfl⟩ ⟨j, rfl⟩ hne (by
        simp only [conflictGraph, SimpleGraph.fromRel_adj]
        exact ⟨hne, Or.inl hna⟩)
  · intro V G ι
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨⟨fun i => P G (f i), fun i j h => f.injective ?_⟩, fun i j hij => ?_⟩
      · have := congrArg (fun p : (terminalExtension G).Path _ _ => p.val.getVert 1) h
        simpa [P] using this
      · intro a b ha hb hab
        have ha' := (int_P G (f i) a).1 ha
        have hb' := (int_P G (f j) b).1 hb
        subst ha' hb'
        rw [hC] at hab
        exact hf ⟨i, rfl⟩ ⟨j, rfl⟩ (fun e => hij (f.injective e)) hab
    · rintro ⟨g, hg⟩
      have h : ∀ i, ∃ v, Sum.inl v ∈ internalVertices (g i) := by
        intro i
        obtain ⟨x, hx, hsx⟩ := first_step (g i) (by simp)
        cases x with
        | inl v => exact ⟨v, hx, by simp, by simp⟩
        | inr b => exact absurd hsx (hD G b)
      choose f hfi using h
      refine ⟨⟨f, fun i j e => ?_⟩, ?_⟩
      · by_contra hij
        have hd := disj (g i) (g j) (g.injective.ne hij) (hg hij)
        have h1 := hfi i
        have h2 := hfi j
        rw [e] at h1
        exact Set.disjoint_left.1 hd h1 h2
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
        have hij : i ≠ j := fun e => hne (by simp [e])
        exact hg hij (hfi i) (hfi j) ((hC G _ _).2 hadj)
