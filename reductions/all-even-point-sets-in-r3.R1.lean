import OMAStatements.S_all_even_point_sets_in_r3

-- Reduction all-even-point-sets-in-r3.R1 of Does every finite point set in R³ have a plane direction meeting it in an odd number of planes?
-- Credit: @minimumnz

/- A finite incidence criterion for Seoane-Sepúlveda's odd plane question.
   Source: Kalmanovich and Nivasch, arXiv 2610.38864, Conjecture 1.2.
   Compare arXiv 2612.11566, Proposition 5.5, on support by triangles.
   Credit: @adamtaheri suggested a weighted incidence approach and the
   split according to collinearity in a desk note of 29 December.

   Order the sites. Keep each direction to earlier sites just once per row.
   In a flat W let r be the number of kept directions of a row inside W.
   Its contribution is r minus one, truncated at zero. The sum is the exact
   correction between the first-occurrence count and the sum of losses
   for the individual directions. The criterion below proves both ways.
   Each active plane in an all-even set consumes at least two units of
   this correction. No pair of directions in a row is spent twice.

   The two remaining questions ask for odd weight in a finite table.
   H1 has no collinear triple. H2 allows the lost directions and charges
   only pairs left after collapsing repetitions. Neither case is assumed
   to follow just from the numerical bounds.
-/

open Finset Submodule
open scoped Classical RealInnerProductSpace

namespace OMA.R_all_even_point_sets_in_r3_R1

namespace OddShadow

/-- Count only first occurrences in any finite linear order. -/
theorem count_first {ι β : Type} [Fintype ι] [LinearOrder ι] [DecidableEq β] (f : ι → β) :
    (univ.image f).card =
      (univ.filter fun i => ∀ j : ι, j < i → f i ≠ f j).card := by
  let A := univ.filter fun i => ∀ j : ι, j < i → f i ≠ f j
  have he : univ.image f = A.image f := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      let B := univ.filter fun j => f j = f i
      have hb : B.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      let z := B.min' hb
      have hz : f z = f i := (mem_filter.mp (B.min'_mem hb)).2
      refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,hz⟩
      intro j h hij
      have hj : j ∈ B := mem_filter.mpr ⟨mem_univ _, hij.symm.trans hz⟩
      exact (not_lt_of_ge (B.min'_le j hj)) h
    · exact image_mono f (filter_subset _ _)
  rw [he]
  apply card_image_of_injOn
  intro i hi j hj hij
  rcases lt_trichotomy i j with h|h|h
  · exact ((mem_filter.mp hj).2 i h hij.symm).elim
  · exact h
  · exact ((mem_filter.mp hi).2 j h hij).elim

/-- A row with r positive incidences loses one first occurrence, leaving
    exactly r-1 excess incidences. The identity includes empty rows. -/
theorem count_excess {ι α : Type} [Fintype ι] [DecidableEq α]
    (A : ι → Finset α) (D : Finset α) (hD : ∀ i, A i ⊆ D)
    (Q : α → Prop) [DecidablePred Q] :
    (univ.filter (fun i => ((A i).filter Q).card = 0)).card +
      ∑ d ∈ D.filter Q, (univ.filter fun i => d ∈ A i).card =
    Fintype.card ι + ∑ i, (((A i).filter Q).card - 1) := by
  have hs : ∑ d ∈ D.filter Q, (univ.filter fun i => d ∈ A i).card =
      ∑ i, ((A i).filter Q).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have e : (D.filter Q).filter (fun d => d ∈ A i) = (A i).filter Q := by
      ext d
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hD i h.1, h.2⟩, h.1⟩⟩
    rw [← card_filter, e, card_filter]
  rw [hs, card_filter, ← sum_add_distrib]
  have hc : Fintype.card ι = ∑ _i : ι, (1 : ℕ) := by simp
  rw [hc]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> omega

end OddShadow

namespace OddShadow

/-- Realize the incidences of any proper flat on a finite family, with
    no extra coincidences, by a single nonzero real normal. -/
theorem separate {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (hW : W ≠ ⊤) (D : Finset V) :
    ∃ u : V, u ≠ 0 ∧ ∀ x ∈ D, inner ℝ x u = 0 ↔ x ∈ W := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : V, a ∉ W := by
    by_contra! h
    exact hW (eq_top_iff.mpr (fun x _ => h x))
  let E := (insert a D).filter fun x => x ∉ W
  let U := Wᗮ
  let B : (↥E) → Submodule ℝ U := fun x =>
    (LinearMap.ker (innerSL ℝ (x : V)).toLinearMap).comap U.subtype
  have hB : ∀ x, B x ≠ ⊤ := by
    intro x hx
    apply (mem_filter.mp x.property).2
    rw [← W.orthogonal_orthogonal, Submodule.mem_orthogonal']
    intro y hy
    have hy' : (⟨y,hy⟩ : U) ∈ B x := by rw [hx]; exact mem_top
    exact hy'
  obtain ⟨v,hv⟩ : ∃ v : U, ∀ x, v ∉ B x := by
    by_contra! h
    have hc : ⋃ x, (B x : Set U) = Set.univ :=
      Set.eq_univ_of_forall (fun y => Set.mem_iUnion.mpr (h y))
    obtain ⟨x,hx⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := B) hc
    exact hB x hx
  refine ⟨(v : V), ?_, ?_⟩
  · intro h
    have he : a ∈ E := mem_filter.mpr ⟨mem_insert_self _ _,ha⟩
    apply hv ⟨a,he⟩
    rw [show v = 0 from Subtype.ext h]
    exact zero_mem _
  · intro x hx
    constructor
    · intro hz
      by_contra hn
      have he : x ∈ E := mem_filter.mpr ⟨mem_insert_of_mem hx,hn⟩
      exact hv ⟨x,he⟩ hz
    · exact fun h => (Submodule.mem_orthogonal W _).mp v.property x h

end OddShadow

namespace OddShadow

variable {ι V : Type} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : ι → V} {A : ι → Finset (Submodule ℝ V)}

theorem edge_dim (hp : Function.Injective P)
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j)))
    (d : Submodule ℝ V) (hd : d ∈ univ.biUnion A) :
    Module.finrank ℝ d = 1 := by
  obtain ⟨i,-,h⟩ := mem_biUnion.mp hd
  rw [ha] at h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact finrank_span_singleton (sub_ne_zero.mpr
    (hp.ne (ne_of_gt (mem_filter.mp hj).2)))

theorem trace_count
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j)))
    (W : Submodule ℝ V) (u : V)
    (he : ∀ i j, inner ℝ (P i) u = inner ℝ (P j) u ↔ P i - P j ∈ W)
    [DecidablePred (fun d : Submodule ℝ V => d ≤ W)] :
    (univ.image fun i => inner ℝ (P i) u).card =
      (univ.filter fun i => ((A i).filter (· ≤ W)).card = 0).card := by
  classical
  rw [count_first]
  congr 1
  refine filter_congr fun i _ => ?_
  rw [ha,card_eq_zero,filter_eq_empty_iff]
  constructor
  · intro h d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    exact fun h' => h j (mem_filter.mp hj).2
      ((he _ _).mpr ((span_singleton_le_iff_mem _ _).mp h'))
  · intro h j hj heq
    exact h (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)
      ((span_singleton_le_iff_mem _ _).mpr ((he _ _).mp heq))

/-- The rank test is realized. A flat can have any codimension above zero. -/
theorem realize [FiniteDimensional ℝ V]
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j)))
    (W : Submodule ℝ V) (hw : W ≠ ⊤)
    [DecidablePred (fun d : Submodule ℝ V => d ≤ W)] :
    ∃ u : V, u ≠ 0 ∧ (univ.image fun i => inner ℝ (P i) u).card =
      (univ.filter fun i => ((A i).filter (· ≤ W)).card = 0).card := by
  classical
  obtain ⟨u,hu,he⟩ := separate W hw (univ.image fun p : ι × ι => P p.1 - P p.2)
  refine ⟨u,hu,trace_count ha W u ?_⟩
  intro i j
  rw [← sub_eq_zero, ← inner_sub_left]
  exact he _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)

end OddShadow

namespace OddShadow

/-- Exact identity, before reducing modulo two. -/
theorem flat_count {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : ι → Finset (Submodule ℝ V)) (W : Submodule ℝ V)
    [DecidableEq (Submodule ℝ V)] [DecidablePred (fun d : Submodule ℝ V => d ≤ W)] :
    (univ.filter fun i => ((A i).filter (· ≤ W)).card = 0).card +
      ∑ d ∈ (univ.biUnion A).filter (· ≤ W), (univ.filter fun i => d ∈ A i).card =
    Fintype.card ι + ∑ i, (((A i).filter (· ≤ W)).card - 1) := by
  exact count_excess A _ (fun i d hd => mem_biUnion.mpr ⟨i,mem_univ _,hd⟩) _

end OddShadow

namespace OddShadow

variable {ι V : Type} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : ι → V} {A : ι → Finset (Submodule ℝ V)}

theorem even_n (h : ∀ u : V, u ≠ 0 → Even (univ.image fun i => inner ℝ (P i) u).card)
    (hv : 0 < Module.finrank ℝ V) (hp : Function.Injective P) :
    Even (Fintype.card ι) := by
  let W : Submodule ℝ V := ⊥
  have hw : W ≠ ⊤ := by
    intro e
    have he := congrArg (fun U : Submodule ℝ V => Module.finrank ℝ U) e
    simp [W] at he
    omega
  obtain ⟨u,hu,he⟩ := separate W hw (univ.image fun p : ι × ι => P p.1 - P p.2)
  specialize h u hu
  have hi : Set.InjOn (fun i => inner ℝ (P i) u) (univ : Finset ι) := by
    intro i _ j _ heq
    have hz := (he _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)).mp
      (by rw [inner_sub_left, sub_eq_zero]; exact heq)
    exact hp (sub_eq_zero.mp (mem_bot ℝ |>.mp hz))
  rwa [card_image_of_injOn hi,card_univ] at h

theorem degree_even [LinearOrder ι] (hv : 1 < Module.finrank ℝ V) (hp : Function.Injective P)
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j)))
    (h : ∀ u : V, u ≠ 0 → Even (univ.image fun i => inner ℝ (P i) u).card)
    (d : Submodule ℝ V) (hd : d ∈ univ.biUnion A) :
    Even (univ.filter fun i => d ∈ A i).card := by
  have hdim := edge_dim hp ha d hd
  have hw : d ≠ ⊤ := by
    intro e
    rw [e,finrank_top] at hdim
    omega
  obtain ⟨u,hu,he⟩ := realize ha d hw
  have e : (univ.filter fun i => ((A i).filter (· ≤ d)).card = 0) =
      univ.filter (fun i => d ∉ A i) := by
    refine filter_congr fun i _ => ?_
    rw [card_eq_zero,filter_eq_empty_iff]
    refine ⟨fun f hd' => f hd' le_rfl, ?_⟩
    intro hn b hb hle
    have hdim' := edge_dim hp ha b (mem_biUnion.mpr ⟨i,mem_univ _,hb⟩)
    have hbd := Submodule.eq_of_le_of_finrank_le hle (by omega)
    exact hn (hbd ▸ hb)
  rw [e] at he
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => d ∈ A i)
  rw [← he,card_univ] at hc
  have hn := even_n h (by omega) hp
  have hu' := h u hu
  simp only [Nat.even_iff] at hn hu' ⊢
  omega

end OddShadow

namespace OddShadow

theorem parity_flat {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : ι → Finset (Submodule ℝ V))
    (hn : Even (Fintype.card ι))
    (hd : ∀ d ∈ univ.biUnion A, Even (univ.filter fun i => d ∈ A i).card)
    (W : Submodule ℝ V) :
    Even (univ.filter fun i => ((A i).filter (· ≤ W)).card = 0).card ↔
    Even (∑ i, (((A i).filter (· ≤ W)).card - 1)) := by
  have H := flat_count A W
  have he : Even (∑ d ∈ (univ.biUnion A).filter (· ≤ W),
      (univ.filter fun i => d ∈ A i).card) :=
    even_iff_two_dvd.mpr (dvd_sum fun d h =>
      even_iff_two_dvd.mp (hd d (mem_filter.mp h).1))
  simp only [Nat.even_iff] at hn he ⊢
  omega

variable {ι V : Type} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : ι → V} {A : ι → Finset (Submodule ℝ V)}

/-- The entire incidence table for each dimension below the ambient dimension. -/
theorem all_flats (hv : 1 < Module.finrank ℝ V) (hp : Function.Injective P)
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j)))
    (h : ∀ u : V, u ≠ 0 → Even (univ.image fun i => inner ℝ (P i) u).card) :
    Even (Fintype.card ι) ∧
    (∀ d ∈ univ.biUnion A, Even (univ.filter fun i => d ∈ A i).card) ∧
    ∀ W : Submodule ℝ V, W ≠ ⊤ → Even (∑ i, (((A i).filter (· ≤ W)).card - 1)) := by
  have hn := even_n h (by omega) hp
  have hd := degree_even hv hp ha h
  refine ⟨hn,hd,fun W hW => ?_⟩
  obtain ⟨u,hu,he⟩ := realize ha W hW
  apply (parity_flat A hn hd W).mp
  rw [← he]
  exact h u hu

theorem join_dim (hp : Function.Injective P)
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j)))
    {d e : Submodule ℝ V} (hd : d ∈ univ.biUnion A)
    (he : e ∈ univ.biUnion A) (hne : d ≠ e) :
    Module.finrank ℝ (↥(d ⊔ e)) = 2 := by
  have a := edge_dim hp ha d hd
  have b := edge_dim hp ha e he
  have ht : d < d ⊔ e := lt_of_le_of_ne le_sup_left (by
    intro h
    have h' : e ≤ d := by rw [h];exact le_sup_right
    exact hne (Submodule.eq_of_le_of_finrank_le h' (by omega)).symm)
  have f := Submodule.finrank_lt_finrank_of_lt ht
  have g := Submodule.finrank_sup_add_finrank_inf_eq d e
  omega

end OddShadow

namespace OddShadow
variable {ι V : Type} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : ι → V} {A : ι → Finset (Submodule ℝ V)}

/-- A plane outside the joins of two different directions of a single row
has zero excess. In dimension three these joins suffice for the full test. -/
theorem detect (hv : Module.finrank ℝ V = 3) (hp : Function.Injective P)
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j)))
    (W : Submodule ℝ V) (hw : W ≠ ⊤)
    (hz : (∑ i, (((A i).filter (· ≤ W)).card - 1)) ≠ 0) :
    ∃ i, ∃ d ∈ A i, ∃ e ∈ A i, d ≠ e ∧ W = d ⊔ e := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨d,hd,e,he,hne⟩ :=
    one_lt_card.mp (show 1 < ((A i).filter (· ≤ W)).card from by omega)
  obtain ⟨hda,hdw⟩ := mem_filter.mp hd
  obtain ⟨hea,hew⟩ := mem_filter.mp he
  have hD := join_dim hp ha (mem_biUnion.mpr ⟨i,mem_univ _,hda⟩)
    (mem_biUnion.mpr ⟨i,mem_univ _,hea⟩) hne
  have hlt := Submodule.finrank_lt hw
  exact ⟨i,d,hda,e,hea,hne,(Submodule.eq_of_le_of_finrank_le (sup_le hdw hew) (by omega)).symm⟩

theorem criterion (hv : Module.finrank ℝ V = 3) (hp : Function.Injective P)
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j))) :
    (∀ u : V, u ≠ 0 → Even (univ.image fun i => inner ℝ (P i) u).card) ↔
      Even (Fintype.card ι) ∧
      (∀ d ∈ univ.biUnion A, Even (univ.filter fun i => d ∈ A i).card) ∧
      ∀ i, ∀ d ∈ A i, ∀ e ∈ A i, d ≠ e →
        Even (∑ j, (((A j).filter (· ≤ d ⊔ e)).card - 1)) := by
  constructor
  · intro h
    obtain ⟨hn,hd,ht⟩ := all_flats (by omega) hp ha h
    refine ⟨hn,hd,fun i d hdi e hei he => ht (d ⊔ e) ?_⟩
    have dim := join_dim hp ha (mem_biUnion.mpr ⟨i,mem_univ _,hdi⟩)
      (mem_biUnion.mpr ⟨i,mem_univ _,hei⟩) he
    intro eq
    rw [eq,finrank_top] at dim
    omega
  · rintro ⟨hn,hd,ht⟩ u hu
    let W := (ℝ ∙ u)ᗮ
    have hw : W ≠ ⊤ := by
      intro e
      have h : u ∈ W := by rw [e]; exact mem_top
      have hh := (Submodule.mem_orthogonal _ _).mp h u (mem_span_singleton_self u)
      exact hu (inner_self_eq_zero.mp hh)
    have he : ∀ i j, inner ℝ (P i) u = inner ℝ (P j) u ↔ P i - P j ∈ W := by
      intro i j
      rw [← sub_eq_zero, ← inner_sub_left]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left).symm
    rw [trace_count ha W u he,parity_flat A hn hd]
    by_cases hz : (∑ i, (((A i).filter (· ≤ W)).card - 1)) = 0
    · rw [hz]
      exact ⟨0,rfl⟩
    obtain ⟨i,d,hdi,e,hei,hne,hW⟩ := detect hv hp ha W hw hz
    rw [hW]
    exact ht i d hdi e hei hne

end OddShadow

namespace OddShadow

/-- Charge each excess direction to a different pair in its row.
    Two distinct planes have at most one direction in common. -/
theorem charge {β τ : Type} [DecidableEq β] (F : Finset τ) (B : Finset β)
    (R : β → τ → Prop) [∀ b t, Decidable (R b t)]
    (hu : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ u ∈ F, ∀ v ∈ F, R x u → R y u →
      R x v → R y v → u = v) :
    ∑ t ∈ F, ((B.filter (fun b => R b t)).card - 1) ≤ B.card.choose 2 := by
  have he : ∀ t : τ, ((B.filter (fun b => R b t)).card - 1)
      ≤ ((B.filter (fun b => R b t)).powersetCard 2).card := by
    intro t
    rw [card_powersetCard, Nat.choose_two_right]
    generalize (B.filter (fun b => R b t)).card = n
    by_cases h : n ≤ 1
    · omega
    have h' := Nat.mul_le_mul_right (n-1) (show 2 ≤ n by omega)
    omega
  apply (sum_le_sum (fun t _ => he t)).trans
  have disj : (F : Set τ).PairwiseDisjoint
      (fun t => (B.filter (fun b => R b t)).powersetCard 2) := by
    intro t ht u hu' htu
    refine disjoint_left.mpr fun s hst hsu => ?_
    obtain ⟨st,cs⟩ := mem_powersetCard.mp hst
    have su := (mem_powersetCard.mp hsu).1
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < s.card by omega)
    exact htu (hu x (mem_filter.mp (st hx)).1 y (mem_filter.mp (st hy)).1 hne t ht u hu'
      (mem_filter.mp (st hx)).2 (mem_filter.mp (st hy)).2
      (mem_filter.mp (su hx)).2 (mem_filter.mp (su hy)).2)
  rw [← card_biUnion disj, ← card_powersetCard]
  refine card_le_card fun s hs => ?_
  obtain ⟨t,-,ht⟩ := mem_biUnion.mp hs
  obtain ⟨hs',cs⟩ := mem_powersetCard.mp ht
  exact mem_powersetCard.mpr ⟨hs'.trans (filter_subset _ _),cs⟩

end OddShadow

namespace OddShadow

theorem triple_cost {ι V : Type} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : ι → V} {A : ι → Finset (Submodule ℝ V)}
    (hv : Module.finrank ℝ V = 3)
    (hp : Function.Injective P)
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j)))
    (F : Finset (Submodule ℝ V))
    (hf : ∀ W ∈ F, W ≠ ⊤)
    (h : ∀ W ∈ F, 2 ≤ ∑ i, (((A i).filter (· ≤ W)).card - 1)) :
    2 * F.card ≤ ∑ i, (A i).card.choose 2 := by
  have H : ∑ W ∈ F, (2 : ℕ) ≤ ∑ W ∈ F, ∑ i, (((A i).filter (· ≤ W)).card - 1) :=
    sum_le_sum h
  rw [sum_const, smul_eq_mul, mul_comm, sum_comm] at H
  apply H.trans
  refine sum_le_sum fun i _ => charge F (A i) (fun d W => d ≤ W) ?_
  intro d hd e he hne U hU W hW a b c f
  have hi := join_dim hp ha (mem_biUnion.mpr ⟨i,mem_univ _,hd⟩)
    (mem_biUnion.mpr ⟨i,mem_univ _,he⟩) hne
  have hlt1 := Submodule.finrank_lt (hf U hU)
  have hlt2 := Submodule.finrank_lt (hf W hW)
  exact (Submodule.eq_of_le_of_finrank_le (sup_le a b) (by omega)).symm.trans
    (Submodule.eq_of_le_of_finrank_le (sup_le c f) (by omega))

theorem star_cost {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : Fin n → V} {A : Fin n → Finset (Submodule ℝ V)}
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j))) :
    (∀ i, (A i).card ≤ i.val) ∧ (∑ i, (A i).card.choose 2) ≤ n.choose 3 := by
  have b : ∀ i, (A i).card ≤ i.val := by
    intro i
    rw [ha]
    apply card_image_le.trans
    rw [show univ.filter (· < i) = Finset.Iio i by ext; simp, Fin.card_Iio]
  refine ⟨b,(sum_le_sum (s := univ) fun i _ => Nat.choose_le_choose 2 (b i)).trans ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => i.choose 2)]
  suffices h : ∀ m : ℕ, ∑ i ∈ range m, i.choose 2 = m.choose 3 from (h _).le
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih, Nat.choose_succ_succ,add_comm]

theorem pair_cost {n : ℕ} {β : Type} [DecidableEq β]
    (A : Fin n → Finset β) (hd : ∀ d ∈ univ.biUnion A, Even (univ.filter fun i => d ∈ A i).card)
    (hb : ∀ i, (A i).card ≤ i.val) :
    Even (∑ i, (A i).card) ∧
    2 * (univ.biUnion A).card ≤ ∑ i, (A i).card ∧
    (∑ i, (A i).card) ≤ n.choose 2 := by
  let D := univ.biUnion A
  have he : (∑ i, (A i).card) = ∑ d ∈ D, (univ.filter fun i => d ∈ A i).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have e : D.filter (· ∈ A i) = A i := by
      ext d
      exact mem_filter.trans ⟨And.right,fun h => ⟨mem_biUnion.mpr ⟨i,mem_univ _,h⟩,h⟩⟩
    rw [← card_filter,e]
  refine ⟨he.symm ▸ (even_iff_two_dvd.mpr (dvd_sum fun d h =>
    even_iff_two_dvd.mp (hd d h))), ?_, ?_⟩
  · rw [he]
    have ht : ∑ _d ∈ D, (2 : ℕ) = 2 * D.card := by simp [mul_comm]
    rw [← show 2 * D.card = 2 * (univ.biUnion A).card from rfl, ← ht]
    refine sum_le_sum fun d h => ?_
    have hv := hd d h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    have hm : 0 < (univ.filter fun j => d ∈ A j).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    rw [Nat.even_iff] at hv
    omega
  · apply (sum_le_sum (s := univ) fun i _ => hb i).trans
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,Nat.choose_two_right]

theorem count_mod_four {n : ℕ} (hn : Even n) (he : Even (n.choose 2)) : 4 ∣ n := by
  rw [Nat.choose_two_right] at he
  have p : 4 ∣ n * (n-1) := by
    have hm : Even (n * (n-1)) := Nat.even_mul.mpr (Or.inl hn)
    simp only [Nat.even_iff] at he hm
    omega
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  have hOdd : Odd (n - 1) := Nat.not_even_iff_odd.mp (by
    simp only [Nat.even_iff] at hn ⊢
    omega)
  have hc := Nat.coprime_two_left.mpr hOdd
  exact (hc.pow_left 2).dvd_of_dvd_mul_right p

end OddShadow

namespace OddShadow
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {P : Fin n → V} {A : Fin n → Finset (Submodule ℝ V)}

/-- For an all-even configuration, every plane generated at a single
    site consumes at least two units from the available pairs there
    and at the other sites combined. -/
theorem required (hv : Module.finrank ℝ V = 3) (hp : Function.Injective P)
    (ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j)))
    (h : ∀ u : V, u ≠ 0 → Even (univ.image fun i => inner ℝ (P i) u).card)
    (F : Finset (Submodule ℝ V))
    (hf : ∀ W, W ∈ F ↔ ∃ i, ∃ d ∈ A i, ∃ e ∈ A i, d ≠ e ∧ W = d ⊔ e) :
    Even n ∧
    (∀ d ∈ univ.biUnion A, Even (univ.filter fun i => d ∈ A i).card) ∧
    Even (∑ i, (A i).card) ∧
    2 * (univ.biUnion A).card ≤ ∑ i, (A i).card ∧ (∑ i, (A i).card) ≤ n.choose 2 ∧
    2 * F.card ≤ ∑ i, (A i).card.choose 2 ∧ (∑ i, (A i).card.choose 2) ≤ n.choose 3 ∧
    ∀ W ∈ F, Even (∑ i, (((A i).filter (· ≤ W)).card - 1)) := by
  obtain ⟨hn,hd,ht⟩ := (criterion hv hp ha).mp h
  rw [Fintype.card_fin] at hn
  obtain ⟨hb,hc⟩ := star_cost ha
  obtain ⟨hs,hd1,hd2⟩ := pair_cost A hd hb
  have fe : ∀ W ∈ F, Even (∑ i, (((A i).filter (· ≤ W)).card - 1)) := by
    intro W hW
    obtain ⟨i,d,hdi,e,hei,hne,rfl⟩ := (hf W).mp hW
    exact ht i d hdi e hei hne
  refine ⟨hn,hd,hs,hd1,hd2,triple_cost hv hp ha F ?_ ?_,hc,fe⟩
  · intro W hW
    obtain ⟨i,d,hdi,e,hei,hne,rfl⟩ := (hf W).mp hW
    have dim := join_dim hp ha (mem_biUnion.mpr ⟨i,mem_univ _,hdi⟩)
      (mem_biUnion.mpr ⟨i,mem_univ _,hei⟩) hne
    intro eq
    rw [eq,finrank_top] at dim
    omega
  · intro W hW
    have ev := fe W hW
    rw [Nat.even_iff] at ev
    obtain ⟨i,d,hdi,e,hei,hne,rfl⟩ := (hf W).mp hW
    have gt : 1 < ((A i).filter (· ≤ d ⊔ e)).card := one_lt_card.mpr
      ⟨d,mem_filter.mpr ⟨hdi,le_sup_left⟩,e,mem_filter.mpr ⟨hei,le_sup_right⟩,hne⟩
    have hh := single_le_sum (f := fun j => ((A j).filter (· ≤ d ⊔ e)).card - 1)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega

theorem finite_planes {ι α : Type} [Fintype ι] [SemilatticeSup α] [DecidableEq α]
    (A : ι → Finset α) :
    ∃ F : Finset α, ∀ W, W ∈ F ↔ ∃ i, ∃ d ∈ A i, ∃ e ∈ A i, d ≠ e ∧ W = d ⊔ e := by
  refine ⟨univ.biUnion fun i => (A i).offDiag.image (fun p => p.1 ⊔ p.2),?_⟩
  intro W
  constructor
  · intro h
    obtain ⟨i,-,hi⟩ := mem_biUnion.mp h
    obtain ⟨⟨d,e⟩,hde,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hde
    exact ⟨i,d,ha,e,hb,hne,rfl⟩
  · rintro ⟨i,d,hd,e,he,hne,rfl⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨(d,e),mem_offDiag.mpr ⟨hd,he,hne⟩,rfl⟩⟩

end OddShadow

/-- No repeated direction at a site. Every first occurrence contributes a
    separate chord, forcing a multiple of four points. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n →
  ∀ P : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective P →
  ∀ A : Fin n → Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
    (∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j))) →
    (∀ i, (A i).card = i.val) →
    2 * (univ.biUnion A).card ≤ n.choose 2 →
    (∀ d ∈ univ.biUnion A, Even (univ.filter fun i => d ∈ A i).card) →
  ∀ F : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
    (∀ W, W ∈ F ↔ ∃ i, ∃ d ∈ A i, ∃ e ∈ A i, d ≠ e ∧ W = d ⊔ e) →
    2 * F.card ≤ n.choose 3 →
    ∃ W ∈ F, Odd (∑ i, (((A i).filter (· ≤ W)).card - 1))

/-- A strict deficit in the direction count, caused by collinear sites.
    The budget for spans now uses distinct directions at each site. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
  ∀ P : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective P →
  ∀ A : Fin n → Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
    (∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j))) →
    (∑ i, (A i).card) < n.choose 2 →
    Even (∑ i, (A i).card) →
    2 * (univ.biUnion A).card ≤ ∑ i, (A i).card →
    (∀ d ∈ univ.biUnion A, Even (univ.filter fun i => d ∈ A i).card) →
  ∀ F : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
    (∀ W, W ∈ F ↔ ∃ i, ∃ d ∈ A i, ∃ e ∈ A i, d ≠ e ∧ W = d ⊔ e) →
    2 * F.card ≤ ∑ i, (A i).card.choose 2 →
    ∃ W ∈ F, Odd (∑ i, (((A i).filter (· ≤ W)).card - 1))

theorem main : H1 → H2 → type_of% @OMA.S_all_even_point_sets_in_r3.main := by
  intro h1 h2 S hs
  by_contra bad
  let P : Fin S.card → EuclideanSpace ℝ (Fin 3) := fun i => (S.equivFin.symm i).val
  have hp : Function.Injective P := Subtype.val_injective.comp S.equivFin.symm.injective
  have hS : univ.image P = S := by
    ext p
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (S.equivFin.symm i).property
    · intro h
      refine mem_image.mpr ⟨S.equivFin ⟨p,h⟩,mem_univ _,?_⟩
      simp [P]
  have evenP : ∀ u, u ≠ 0 → Even (univ.image fun i => inner ℝ (P i) u).card := by
    intro u hu
    have c : S.image (fun p => inner ℝ p u) = univ.image (fun i => inner ℝ (P i) u) := by
      calc
        _ = (univ.image P).image (fun p => inner ℝ p u) := congrArg _ hS.symm
        _ = _ := by rw [image_image]; rfl
    rw [← c]
    exact Nat.not_odd_iff_even.mp (fun ho => bad ⟨u,hu,ho⟩)
  let A := fun i => (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j))
  obtain ⟨F,hf⟩ := OddShadow.finite_planes A
  have ha : ∀ i, A i = (univ.filter (· < i)).image (fun j => ℝ ∙ (P i - P j)) := fun _ => rfl
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨hn,hd,he,hdc,hle,hfc,hfc',hw⟩ := OddShadow.required dim hp ha evenP F hf
  have stop : ¬ ∃ W ∈ F, Odd (∑ i, (((A i).filter (· ≤ W)).card - 1)) := by
    rintro ⟨W,hW,ho⟩
    exact (Nat.not_even_iff_odd.mpr ho) (hw W hW)
  rcases lt_or_eq_of_le hle with defic | eq
  · exact stop (h2 S.card (card_pos.mpr hs) hn P hp A ha defic he hdc hd F hf hfc)
  · have hfull : ∀ i, (A i).card = i.val := by
      have hlt := (OddShadow.star_cost ha).1
      intro i
      by_contra h
      have small := sum_lt_sum (s := univ) (fun j _ => hlt j)
        ⟨i, mem_univ _,lt_of_le_of_ne (hlt i) h⟩
      rw [eq,Fin.sum_univ_eq_sum_range (fun j => j),sum_range_id,Nat.choose_two_right] at small
      exact (lt_irrefl _) small
    rw [eq] at he
    exact stop (h1 S.card (card_pos.mpr hs) (OddShadow.count_mod_four hn he)
      P hp A ha hfull (hdc.trans hle) hd F hf (hfc.trans hfc'))

end OMA.R_all_even_point_sets_in_r3_R1
