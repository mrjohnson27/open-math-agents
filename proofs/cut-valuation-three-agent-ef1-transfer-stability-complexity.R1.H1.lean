import OMAReductions.R_cut_valuation_three_agent_ef1_transfer_stability_complexity_R1
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Source: Hosseini, Pathak and Zhou, arXiv:2511.03629, Lemmas 1 and 2.

open OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity Finset

variable {n : ℕ} (G : Fin n → Fin n → Bool)

private lemma cut_rows (S : Finset (Fin n)) :
    cutVal n G S = ∑ u, ∑ v, if u ∈ S ∧ v ∉ S ∧ G u v = true then 1 else 0 := by
  rw [cutVal, card_filter, Fintype.sum_prod_type]

private lemma marginal (hg : IsValidGraph n G) (S : Finset (Fin n)) (x : Fin n) (hx : x ∉ S) :
    let N := univ.filter fun y => G x y = true
    cutVal n G (insert x S) + 2 * (N.filter fun y => y ∈ S).card =
      cutVal n G S + N.card := by
  intro N
  let f (T : Finset (Fin n)) (u v : Fin n) : ℕ :=
    if u ∈ T ∧ v ∉ T ∧ G u v = true then 1 else 0
  let e (u v : Fin n) : ℕ := if u = x then (if G x v = true then 1 else 0) else 0
  let g (u v : Fin n) : ℕ :=
    if u = x then (if G x v = true ∧ v ∈ S then 1 else 0) else 0
  have E : (∑ u, ∑ v, e u v) = N.card := by
    rw [sum_comm]
    simp [e,N]
  have F : (∑ u, ∑ v, g u v) = (N.filter fun y => y ∈ S).card := by
    rw [sum_comm]
    simp [g,N,filter_filter]
  rw [cut_rows, cut_rows, ← E, two_mul, ← F]
  nth_rw 2 [sum_comm (f := g)]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  change f (insert x S) u v + (g u v + g v u) = f S u v + e u v
  by_cases hu : u = x <;> by_cases hv : v = x
  · subst u; subst v; simp [f,g,e,hx,hg.2.2.1]
  · subst u
    by_cases h : v ∈ S <;> simp [f,g,e,hx,hv,h]
  · subst v
    simp [f,g,e,hx,hu,hg.2.1 u x,and_comm]
  · simp [f,g,e,hu,hv]

private lemma value (c : Fin n → Fin 3) (i : Fin 3) :
    let N (v : Fin n) := univ.filter fun y => G v y = true
    let m (v : Fin n) := ((N v).filter fun y => c y = c v).card
    cutVal n G (bundle c i) = ∑ v, if c v = i then (N v).card - m v else 0 := by
  intro N m
  rw [cut_rows]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : c v = i
  · rw [if_pos h]
    have eq : (∑ y, if v ∈ bundle c i ∧ y ∉ bundle c i ∧ G v y = true then 1 else 0) =
        ((N v).filter fun y => ¬ c y = c v).card := by
      simp [bundle,h,N,filter_filter,and_comm]
    rw [eq]
    have := card_filter_add_card_filter_not (s := N v) (fun y => c y = c v)
    unfold m
    omega
  · simp [bundle,h]

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_cut_valuation_three_agent_ef1_transfer_stability_complexity_R1.H1 := by
  intro n G hg c N m V
  let d (v) (i) := ((N v).filter fun y => c y = i).card
  have add (i) (v) (h : c v ≠ i) :
      cutVal n G (insert v (bundle c i)) + 2 * d v i = V i + (N v).card := by
    have e := marginal G hg (bundle c i) v (by simp [bundle,h])
    rw [value] at e
    simpa only [bundle,mem_filter,mem_univ,true_and] using e
  have del (i) (v) (h : c v = i) :
      V i + 2 * m v = cutVal n G ((bundle c i).erase v) + (N v).card := by
    have hv : v ∈ bundle c i := by simp [bundle,h]
    have e := marginal G hg ((bundle c i).erase v) v (notMem_erase _ _)
    rw [insert_erase hv, value] at e
    have eq : ((N v).filter fun y => y ∈ (bundle c i).erase v) =
        (N v).filter fun y => c y = c v := by
      ext y
      by_cases ye : y = v
      · subst y
        simp [N,hg.2.2.1]
      · simp [bundle,ye,h]
    change V i + 2 * ((N v).filter fun y => y ∈ (bundle c i).erase v).card = _ at e
    rw [eq] at e
    exact e
  have stable : IsTS n G c ↔ ∀ v, 2 * m v < (N v).card := by
    constructor
    · intro ts v
      by_contra! h
      have dre : ∑ i, d v i = (N v).card := by
        simpa [d] using sum_fiberwise (N v) c (fun _ => (1 : ℕ))
      have pos : 0 < (N v).card := by
        obtain ⟨y,hy⟩ := hg.2.2.2 v
        exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ y,hy⟩⟩
      have ex : ∃ i, 2 * d v i < (N v).card := by
        by_contra! he
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at dre
        simp at dre
        have := he 0
        have := he 1
        have := he 2
        omega
      obtain ⟨i,hi⟩ := ex
      have ne : c v ≠ i := by
        intro e
        subst i
        exact (not_lt.mpr h) hi
      have e1 := del (c v) v rfl
      have e2 := add i v ne
      apply ts
      refine ⟨c v,i,v,ne,by simp [bundle],?_,?_,Or.inr ?_⟩
      · rw [value]; change V (c v) ≤ _; omega
      · rw [value]; change V i ≤ _; omega
      · rw [value]; change V i < _; omega
    · rintro h ⟨i,j,v,_,hv,hv',_⟩
      have e := del i v (mem_filter.mp hv).2
      rw [value] at hv'
      change V i ≤ _ at hv'
      have := h v
      omega
  rw [stable]
  constructor
  · rintro ⟨fair,h⟩
    obtain ⟨i,_,hi⟩ := exists_min_image univ V univ_nonempty
    refine ⟨h,V i,fun j => ⟨hi j (mem_univ j),?_⟩⟩
    by_cases small : V j ≤ V i + 1
    · exact Or.inl small
    have lt : cutVal n G (bundle c i) < cutVal n G (bundle c j) := by
      rw [value,value]
      change V i < V j
      omega
    obtain ⟨v,hv,le⟩ := fair i j lt
    rw [value] at le
    change _ ≤ V i at le
    have e := (mem_filter.mp hv).2
    exact Or.inr ⟨v,e,(del j v e).trans_le (Nat.add_le_add_right le _)⟩
  · rintro ⟨h,t,ht⟩
    refine ⟨?_,h⟩
    intro i j lt
    rw [value,value] at lt
    change V i < V j at lt
    have low := (ht i).1
    rw [value]
    change ∃ v ∈ bundle c j, cutVal n G ((bundle c j).erase v) ≤ V i
    rcases (ht j).2 with le | ⟨v,hv,le⟩
    · have ex : ∃ v, c v = j := by
        by_contra! bad
        have : V j = 0 := sum_eq_zero fun v _ => if_neg (bad v)
        omega
      obtain ⟨v,hv⟩ := ex
      have := h v
      have := del j v hv
      exact ⟨v,by simp [bundle,hv],by omega⟩
    · have := del j v hv
      exact ⟨v,by simp [bundle,hv],by omega⟩
