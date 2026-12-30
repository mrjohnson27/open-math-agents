import OMAStatements.S_cut_valuation_three_agent_ef1_transfer_stability_complexity
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Source: Hosseini, Pathak and Zhou, arXiv:2511.03629, Lemmas 1 and 2.
-- The colour of a pendant vertex must differ from its neighbour's.
-- Hold back every such vertex (one endpoint per isolated edge).
-- Prescribed totals for their three colours require just three Hall bounds.
namespace OMA.R_cut_valuation_three_agent_ef1_transfer_stability_complexity_R1

open OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity Finset


private theorem assign {n : ℕ} (L : Finset (Fin n)) (b : Fin n → Fin 3)
    (k : Fin 3 → ℕ) (total : ∑ i, k i = L.card)
    (cap : ∀ i, k i ≤ (L.filter fun v => b v ≠ i).card) :
    ∃ c : Fin n → Fin 3, (∀ v ∈ L, c v ≠ b v) ∧
      ∀ i, (L.filter fun v => c v = i).card = k i := by
  classical
  let A := Σ i : Fin 3, Fin (k i)
  let t (a : A) := L.filter fun v => b v ≠ a.1
  have size : Fintype.card A = L.card := by
    simp [A, Fintype.card_sigma, total]
  have hall (U : Finset A) : U.card ≤ (U.biUnion t).card := by
    by_cases empty : U = ∅
    · simp [empty]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
    by_cases same : ∀ y ∈ U, y.1 = x.1
    · have inj : Set.InjOn (fun a : A => a.2.val) ↑U := by
        intro a ha b hb eq
        have e := (same a ha).trans (same b hb).symm
        obtain ⟨i,u⟩ := a
        obtain ⟨j,v⟩ := b
        change i = j at e
        subst j
        exact congrArg (Sigma.mk i) (Fin.ext eq)
      have bound : U.card ≤ k x.1 := by
        rw [← card_image_of_injOn inj, ← card_range (k x.1)]
        apply card_le_card
        intro j hj
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
        rw [mem_range, ← same a ha]
        exact a.2.isLt
      exact bound.trans ((cap _).trans (card_le_card (subset_biUnion_of_mem t hx)))
    push Not at same
    obtain ⟨y,hy,hne⟩ := same
    have sub : L ⊆ U.biUnion t := by
      intro v hv
      by_cases he : b v = x.1
      · exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hv,he ▸ hne.symm⟩⟩
      · exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hv,he⟩⟩
    exact (card_le_univ U).trans (size.le.trans (card_le_card sub))
  obtain ⟨f,hf,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have cover : univ.image f = L := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨a,_,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp (good a)).1
    · rw [card_image_of_injective _ hf,card_univ,size]
  let c (v : Fin n) : Fin 3 := if h : ∃ a, f a = v then (Classical.choose h).1 else 0
  have hc (a : A) : c (f a) = a.1 := by
    have ex : ∃ x, f x = f a := ⟨a,rfl⟩
    simp only [c,dif_pos ex]
    exact congrArg Sigma.fst (hf (Classical.choose_spec ex))
  refine ⟨c, ?_, ?_⟩
  · intro v hv
    rw [← cover] at hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    rw [hc]
    exact (mem_filter.mp (good a)).2.symm
  · intro i
    rw [← cover, card_filter, sum_image hf.injOn]
    change (∑ a : Σ j : Fin 3, Fin (k j), if c (f a) = i then 1 else 0) = k i
    simp_rw [hc]
    rw [Fintype.sum_sigma, sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

private theorem transfer {n : ℕ} (N : Fin n → Finset (Fin n))
    (sym : ∀ v y, y ∈ N v → v ∈ N y) (L : Finset (Fin n))
    (b : Fin n → Fin n) (leaf : ∀ v ∈ L, N v = {b v} ∧ b v ∉ L)
    (a c : Fin n → Fin 3) (agree : ∀ v ∉ L, c v = a v)
    (diff : ∀ v ∈ L, c v ≠ a (b v)) (k : Fin 3 → ℕ)
    (totals : ∀ i, (L.filter fun v => c v = i).card = k i) :
    let m (v : Fin n) := ((N v \ L).filter fun y => a y = a v).card
    let d (v : Fin n) := ((N v).filter fun y => c y = c v).card
    let V (i : Fin 3) := (∑ v ∈ univ \ L, if a v = i then (N v).card - m v else 0) + k i
    let W (i : Fin 3) := ∑ v : Fin n, if c v = i then (N v).card - d v else 0
    ((∀ v, 2 * d v < (N v).card) ∧ ∃ t : ℕ, ∀ i, t ≤ W i ∧ (W i ≤ t + 1 ∨
      ∃ v, c v = i ∧ W i + 2 * d v ≤ t + (N v).card)) ↔
    ((∀ v ∉ L, 2 * m v < (N v).card) ∧ ∃ t : ℕ, ∀ i, t ≤ V i ∧ (V i ≤ t + 1 ∨
      ∃ v ∉ L, a v = i ∧ V i + 2 * m v ≤ t + (N v).card)) := by
  intro m d V W
  have one (v) (hv : v ∈ L) : (N v).card = 1 ∧ d v = 0 := by
    obtain ⟨eq,hb⟩ := leaf v hv
    simp [d,eq,agree _ hb,(diff v hv).symm]
  have same (v) (hv : v ∉ L) : d v = m v := by
    apply congrArg Finset.card
    ext y
    simp only [mem_filter, mem_sdiff, agree v hv]
    by_cases hy : y ∈ L
    · have h (e : y ∈ N v) : c y ≠ a v := by
        have hv' := sym v y e
        rw [(leaf y hy).1, mem_singleton] at hv'
        rw [hv']
        exact diff y hy
      simp only [hy, not_true_eq_false, and_false, false_and, iff_false]
      exact fun he => h he.1 he.2
    · simp [hy, agree y hy]
  have val (i) : W i = V i := by
    unfold W V
    rw [← sum_sdiff (subset_univ L)]
    congr 1
    · refine sum_congr rfl fun v hv => ?_
      rw [agree v (mem_sdiff.mp hv).2, same v (mem_sdiff.mp hv).2]
    · rw [← totals, card_filter]
      refine sum_congr rfl fun v hv => ?_
      rw [(one v hv).1, (one v hv).2, Nat.sub_zero]
  simp_rw [val]
  constructor
  · rintro ⟨h,t,ht⟩
    refine ⟨fun v hv => (same v hv) ▸ h v,t,fun i => ⟨(ht i).1, ?_⟩⟩
    rcases (ht i).2 with le | ⟨v,hv,le⟩
    · exact Or.inl le
    by_cases hx : v ∈ L
    · rw [(one v hx).1] at le
      exact Or.inl (by omega)
    rw [same v hx] at le
    exact Or.inr ⟨v,hx,(agree v hx).symm.trans hv,le⟩
  · rintro ⟨h,t,ht⟩
    refine ⟨?_,t,fun i => ⟨(ht i).1, ?_⟩⟩
    · intro v
      by_cases hv : v ∈ L
      · rw [(one v hv).1,(one v hv).2]
        decide
      rw [same v hv]
      exact h v hv
    rcases (ht i).2 with le | ⟨v,hx,hv,le⟩
    · exact Or.inl le
    rw [← same v hx] at le
    exact Or.inr ⟨v,(agree v hx).trans hv,le⟩

set_option maxHeartbeats 900000 in
private theorem eliminate (localTest :
    ∀ (n : ℕ) (G : Fin n → Fin n → Bool), IsValidGraph n G →
    ∀ a : Fin n → Fin 3,
    let N (v : Fin n) := univ.filter fun y => G v y = true
    let m (v : Fin n) := ((N v).filter fun y => a y = a v).card
    let V (i : Fin 3) := ∑ v : Fin n, if a v = i then (N v).card - m v else 0
    (IsEF1 n G a ∧ IsTS n G a) ↔
      (∀ v, 2 * m v < (N v).card) ∧
      ∃ t : ℕ, ∀ i, t ≤ V i ∧ (V i ≤ t + 1 ∨
        ∃ v, a v = i ∧ V i + 2 * m v ≤ t + (N v).card)) (n : ℕ) (G : Fin n → Fin n → Bool)
    (hg : IsValidGraph n G) :
    HasEF1TS n G ↔
    let N (v : Fin n) := univ.filter fun y => G v y = true
    let L := univ.filter fun v => ∃ y, N v = {y} ∧ (N y ≠ {v} ∨ v < y)
    ∃ a : Fin n → Fin 3, (∀ v ∈ L, a v = 0) ∧
    let m (v : Fin n) := ((N v \ L).filter fun y => a y = a v).card
    (∀ v ∉ L, 2 * m v < (N v).card) ∧
    ∃ k : Fin 3 → ℕ, ∑ i, k i = L.card ∧
      (∀ i, k i ≤ (L.filter fun v => ∀ y ∈ N v, a y ≠ i).card) ∧
      let V (i : Fin 3) := (∑ v ∈ univ \ L, if a v = i then (N v).card - m v else 0) + k i
      ∃ t : ℕ, ∀ i, t ≤ V i ∧ (V i ≤ t + 1 ∨
        ∃ v ∉ L, a v = i ∧ V i + 2 * m v ≤ t + (N v).card) := by
  let N (v : Fin n) := univ.filter fun y => G v y = true
  let L := univ.filter fun v => ∃ y, N v = {y} ∧ (N y ≠ {v} ∨ v < y)
  have sym (v y) (e : y ∈ N v) : v ∈ N y := by
    exact mem_filter.mpr ⟨mem_univ _,(hg.2.1 y v).trans (mem_filter.mp e).2⟩
  have pick (v) : ∃ y, v ∈ L → N v = {y} ∧ y ∉ L := by
    by_cases hv : v ∈ L
    · obtain ⟨y,h,ord⟩ := (mem_filter.mp hv).2
      refine ⟨y,fun _ => ⟨h,?_⟩⟩
      intro hy
      obtain ⟨z,h',ord'⟩ := (mem_filter.mp hy).2
      have e := sym v y (by simp [h])
      rw [h',mem_singleton] at e
      subst z
      exact (lt_asymm (ord.resolve_left (not_not.mpr h'))) (ord'.resolve_left (not_not.mpr h))
    exact ⟨v,fun hx => (hv hx).elim⟩
  choose b leaf using pick
  have allowed (a : Fin n → Fin 3) (i : Fin 3) :
      (L.filter fun v => ∀ y ∈ N v, a y ≠ i) = L.filter fun v => a (b v) ≠ i := by
    ext v
    by_cases hv : v ∈ L
    · simp [hv,(leaf v hv).1]
    · simp [hv]
  constructor
  · rintro ⟨c,ok⟩
    have test := (localTest n G hg c).mp ok
    let a (v) := if v ∈ L then (0 : Fin 3) else c v
    have agree (v) (hv : v ∉ L) : c v = a v := by simp [a,hv]
    have diff (v) (hv : v ∈ L) : c v ≠ a (b v) := by
      obtain ⟨e,he⟩ := leaf v hv
      rw [← agree _ he]
      intro h
      have bad : 2 * ((N v).filter fun y => c y = c v).card < (N v).card := test.1 v
      simp [e,h] at bad
    let k (i) := (L.filter fun v => c v = i).card
    have total : ∑ i, k i = L.card := by
      simpa [k] using sum_fiberwise L c (fun _ => (1 : ℕ))
    have cap (i) : k i ≤ (L.filter fun v => ∀ y ∈ N v, a y ≠ i).card := by
      rw [allowed]
      refine card_le_card fun v hv => ?_
      obtain ⟨hl,hi⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hl,hi ▸ (diff v hl).symm⟩
    have z := (transfer N sym L b leaf a c agree diff k (fun _ => rfl)).mp test
    exact ⟨a,fun v hv => if_pos (show v ∈ L from hv),z.1,k,total,cap,z.2⟩
  · rintro ⟨a,_,core,k,total,cap,range⟩
    obtain ⟨g,avoid,counts⟩ := assign L (fun v => a (b v)) k total
      (fun i => (allowed a i) ▸ cap i)
    let c (v) := if v ∈ L then g v else a v
    have agree (v) (hv : v ∉ L) : c v = a v := if_neg hv
    have diff (v) (hv : v ∈ L) : c v ≠ a (b v) := by
      rw [show c v = g v from if_pos hv]
      exact avoid v hv
    have cnt (i) : (L.filter fun v => c v = i).card = k i := by
      rw [← counts]
      apply congrArg Finset.card
      ext v
      by_cases hv : v ∈ L <;> simp [hv,c]
    exact ⟨c,(localTest n G hg c).mpr
      ((transfer N sym L b leaf a c agree diff k cnt).mpr ⟨core,range⟩)⟩

def H1 : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Bool), IsValidGraph n G →
  ∀ a : Fin n → Fin 3,
  let N (v : Fin n) := univ.filter fun y => G v y = true
  let m (v : Fin n) := ((N v).filter fun y => a y = a v).card
  let V (i : Fin 3) := ∑ v : Fin n, if a v = i then (N v).card - m v else 0
  (IsEF1 n G a ∧ IsTS n G a) ↔
    (∀ v, 2 * m v < (N v).card) ∧
    ∃ t : ℕ, ∀ i, t ≤ V i ∧ (V i ≤ t + 1 ∨
      ∃ v, a v = i ∧ V i + 2 * m v ≤ t + (N v).card)

def H2 : Prop :=
  let K (s : List Bool) := ∃ (n : ℕ) (G : Fin n → Fin n → Bool),
    IsValidGraph n G ∧ s = encodeGraph n G ∧
    let N (v : Fin n) := univ.filter fun y => G v y = true
    let L := univ.filter fun v => ∃ y, N v = {y} ∧ (N y ≠ {v} ∨ v < y)
    ∃ a : Fin n → Fin 3, (∀ v ∈ L, a v = 0) ∧
    let m (v : Fin n) := ((N v \ L).filter fun y => a y = a v).card
    (∀ v ∉ L, 2 * m v < (N v).card) ∧
    ∃ k : Fin 3 → ℕ, ∑ i, k i = L.card ∧
      (∀ i, k i ≤ (L.filter fun v => ∀ y ∈ N v, a y ≠ i).card) ∧
      let V (i : Fin 3) := (∑ v ∈ univ \ L, if a v = i then (N v).card - m v else 0) + k i
      ∃ t : ℕ, ∀ i, t ≤ V i ∧ (V i ≤ t + 1 ∨
        ∃ v ∉ L, a v = i ∧ V i + 2 * m v ≤ t + (N v).card)
  InP K ∨ (InNP K ∧ NPHard K)

theorem main : H1 → H2 → type_of% @OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.main := by
  intro localTest residual
  let K (s : List Bool) := ∃ (n : ℕ) (G : Fin n → Fin n → Bool),
    IsValidGraph n G ∧ s = encodeGraph n G ∧
    let N (v : Fin n) := univ.filter fun y => G v y = true
    let L := univ.filter fun v => ∃ y, N v = {y} ∧ (N y ≠ {v} ∨ v < y)
    ∃ a : Fin n → Fin 3, (∀ v ∈ L, a v = 0) ∧
    let m (v : Fin n) := ((N v \ L).filter fun y => a y = a v).card
    (∀ v ∉ L, 2 * m v < (N v).card) ∧
    ∃ k : Fin 3 → ℕ, ∑ i, k i = L.card ∧
      (∀ i, k i ≤ (L.filter fun v => ∀ y ∈ N v, a y ≠ i).card) ∧
      let V (i : Fin 3) := (∑ v ∈ univ \ L, if a v = i then (N v).card - m v else 0) + k i
      ∃ t : ℕ, ∀ i, t ≤ V i ∧ (V i ≤ t + 1 ∨
        ∃ v ∉ L, a v = i ∧ V i + 2 * m v ≤ t + (N v).card)
  have eq : CutEF1TS = K := by
    funext s
    apply propext
    constructor
    · rintro ⟨n,G,hg,es,h⟩
      exact ⟨n,G,hg,es,(eliminate localTest n G hg).mp h⟩
    · rintro ⟨n,G,hg,es,h⟩
      exact ⟨n,G,hg,es,(eliminate localTest n G hg).mpr h⟩
  rw [eq]
  exact residual

end OMA.R_cut_valuation_three_agent_ef1_transfer_stability_complexity_R1
