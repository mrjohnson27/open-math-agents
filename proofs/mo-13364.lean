import OMAStatements.S_mo_13364

open OMA.S_mo_13364 Finset
open scoped BigOperators

namespace ConsensusApproximation

private def starAt {ρ L : Type*} [Fintype ρ] [DecidableEq L]
    (u : ρ → L) (r : ρ) : ℕ :=
  ∑ j, disagreement (u r) (u j)

private def starTotal {ρ L : Type*} [Fintype ρ] [DecidableEq L] (u : ρ → L) : ℕ :=
  ∑ r, starAt u r

private theorem label_card_le {ρ L : Type*} [Fintype ρ] [DecidableEq L] (u : ρ → L) (r : ρ) :
    (labels u).card ≤ 1 + starAt u r := by
  let other := univ.filter fun j => u r ≠ u j
  have hsub : labels u ⊆ insert (u r) (other.image u) := by
    intro a ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp ha
    by_cases h : u r = u j
    · exact mem_insert.mpr (Or.inl h.symm)
    · exact mem_insert.mpr (Or.inr (mem_image_of_mem u (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have heq : other.card = starAt u r := by
    calc
      _ = ∑ j : ρ, if u r ≠ u j then (1 : ℕ) else 0 := (sum_boole _ _).symm
      _ = _ := by
        apply sum_congr rfl
        intro j _
        by_cases h : u r = u j <;> simp [disagreement, h]
  calc
    _ ≤ (insert (u r) (other.image u)).card := card_le_card hsub
    _ ≤ (other.image u).card + 1 := card_insert_le _ _
    _ ≤ _ := by
      have h := card_image_le (s := other) (f := u)
      omega

private theorem anchor_comparison {ρ X L : Type*} [Fintype ρ] [Fintype X] [DecidableEq L]
    (P : Partitions ρ X L) (r : ρ) (σ τ : Alignment ρ L) (hσ : AnchorOptimal P r σ) :
    (∑ x, starAt (aligned P σ x) r) ≤ ∑ x, starAt (aligned P τ x) r := by
  simp only [starAt]
  rw [sum_comm, sum_comm (f := fun x j => disagreement (aligned P τ x r) (aligned P τ x j))]
  apply sum_le_sum
  intro j _
  let π := (τ j).trans (τ r).symm
  have htrans (x : X) :
      disagreement (P r x) (π (P j x)) =
        disagreement (τ r (P r x)) (τ j (P j x)) := by
    have hiff : (P r x = π (P j x)) ↔ (τ r (P r x) = τ j (P j x)) :=
      (τ r).eq_symm_apply
    simp only [disagreement, hiff]
  simpa [aligned, hσ.1, pairCost, htrans] using hσ.2 j π

private theorem summed_costs {ρ X L : Type*} [Fintype ρ] [Fintype X] [DecidableEq L]
    (P : Partitions ρ X L) (chosen : ρ → Alignment ρ L) (ref : Alignment ρ L)
    (hσ : ∀ r, AnchorOptimal P r (chosen r)) :
    (∑ r, unionCost P (chosen r)) ≤ ∑ x, (Fintype.card ρ + starTotal (aligned P ref x)) := by
  have h (r : ρ) : unionCost P (chosen r) ≤ ∑ x, (1 + starAt (aligned P ref x) r) := calc
    _ ≤ ∑ x, (1 + starAt (aligned P (chosen r) x) r) :=
      sum_le_sum fun x _ => label_card_le _ _
    _ = Fintype.card X + ∑ x, starAt (aligned P (chosen r) x) r := by simp [sum_add_distrib]
    _ ≤ Fintype.card X + ∑ x, starAt (aligned P ref x) r :=
      Nat.add_le_add_left (anchor_comparison P r (chosen r) ref (hσ r)) _
    _ = _ := by simp [sum_add_distrib]
  calc
    _ ≤ ∑ r, ∑ x, (1 + starAt (aligned P ref x) r) := sum_le_sum fun r _ => h r
    _ = ∑ x, ∑ r, (1 + starAt (aligned P ref x) r) := sum_comm
    _ = _ := by simp [starTotal, sum_add_distrib]

private theorem aggregate_bound {ρ X L : Type*} [Fintype ρ] [Fintype X] [DecidableEq L]
    (P : Partitions ρ X L) (chosen : ρ → Alignment ρ L) (ref : Alignment ρ L)
    (hσ : ∀ r, AnchorOptimal P r (chosen r)) (hne : (univ : Finset ρ).Nonempty) (a b : ℕ)
    (hpoint : ∀ u : ρ → L, a * (Fintype.card ρ + starTotal u) ≤
      (Fintype.card ρ * b) * (labels u).card) :
    ∃ r, a * unionCost P (chosen r) ≤ b * unionCost P ref := by
  have hsum : (∑ r, a * unionCost P (chosen r)) ≤ ∑ _r : ρ, b * unionCost P ref := calc
    _ = a * ∑ r, unionCost P (chosen r) := (mul_sum _ _ _).symm
    _ ≤ a * ∑ x, (Fintype.card ρ + starTotal (aligned P ref x)) :=
      Nat.mul_le_mul_left _ (summed_costs P chosen ref hσ)
    _ = ∑ x, a * (Fintype.card ρ + starTotal (aligned P ref x)) := mul_sum _ _ _
    _ ≤ ∑ x, (Fintype.card ρ * b) * (labels (aligned P ref x)).card :=
      sum_le_sum fun x _ => hpoint _
    _ = _ := by simp [← mul_sum, unionCost, mul_assoc]
  obtain ⟨r, _, hr⟩ := exists_le_of_sum_le hne hsum
  exact ⟨r, hr⟩

private theorem local_three {L : Type*} [DecidableEq L] (u : Fin 3 → L) :
    6 * (Fintype.card (Fin 3) + starTotal u) ≤
      (Fintype.card (Fin 3) * 7) * (labels u).card := by
  have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  simp only [starTotal, starAt, Fintype.card_fin, labels, hu, image_insert,
    image_singleton, disagreement]
  by_cases h01 : u 0 = u 1 <;>
    by_cases h02 : u 0 = u 2 <;>
    by_cases h12 : u 1 = u 2 <;>
    simp_all [eq_comm]

private def frequency {ρ L : Type*} [Fintype ρ] [DecidableEq L] (u : ρ → L) (a : L) : ℕ :=
  ((univ : Finset ρ).filter fun r => u r = a).card

private theorem count_frequencies {ρ L : Type*} [Fintype ρ] [DecidableEq L] (u : ρ → L) :
    (∑ a ∈ labels u, frequency u a) = Fintype.card ρ :=
  (card_eq_sum_card_fiberwise
    (f := u) (s := univ) (t := labels u) (fun _ h => mem_image_of_mem u h)).symm

private theorem label_pairs {ρ L : Type*} [Fintype ρ] [DecidableEq L] (u : ρ → L) :
    starTotal u + (∑ a ∈ labels u, frequency u a ^ 2) = Fintype.card ρ ^ 2 := by
  have freq (r : ρ) : frequency u (u r) =
      ∑ j : ρ, if u r = u j then (1 : ℕ) else 0 := by
    simp only [sum_boole, Nat.cast_id, frequency]
    exact congrArg card (by ext j; simp [eq_comm])
  have h_row (r : ρ) : starAt u r + frequency u (u r) = Fintype.card ρ := by
    rw [freq, starAt, ← sum_add_distrib]
    calc
      _ = ∑ _j : ρ, (1 : ℕ) := by
        apply sum_congr rfl
        intro j _
        by_cases h : u r = u j <;> simp [disagreement, h]
      _ = _ := by simp
  have h_sum : (∑ r, frequency u (u r)) = ∑ a ∈ labels u, frequency u a ^ 2 := by
    rw [← sum_fiberwise_of_maps_to' (fun _ h => mem_image_of_mem u h) (frequency u)]
    apply sum_congr rfl
    intro a _
    simp [frequency, pow_two]
  rw [← h_sum, starTotal, ← sum_add_distrib]
  simp [h_row, pow_two]

private theorem sum_square_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  have hrow (i : ι) : (∑ j ∈ s, (f i-f j)^2) =
      (s.card : ℝ)*(f i)^2 - 2*f i*(∑ j ∈ s, f j) + ∑ j ∈ s, (f j)^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
  have htotal : (∑ i ∈ s, ∑ j ∈ s, (f i-f j)^2) =
      2*((s.card : ℝ)*(∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i)^2) := by
    simp only [hrow, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [← sum_mul, ← mul_sum]
    ring
  have hn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i-f j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [htotal] at hn
  linarith

private theorem local_general {ρ L : Type*} [Fintype ρ] [DecidableEq L]
    (hcard : 2 ≤ Fintype.card ρ) (u : ρ → L) :
    4 * (Fintype.card ρ + starTotal u) ≤
      (Fintype.card ρ * (Fintype.card ρ+2)) * (labels u).card := by
  let k : ℝ := Fintype.card ρ
  let c : ℝ := (labels u).card
  let d : ℝ := starTotal u
  let q : ℝ := ∑ a ∈ labels u, frequency u a ^ 2
  have hk : 2 ≤ k := by dsimp [k]; exact_mod_cast hcard
  have hk0 : 0 ≤ k := by positivity
  have hlabel : 0 < (labels u).card := by
    have hnonempty : (univ : Finset ρ).Nonempty := card_pos.mp (by simpa using
      (show 0 < Fintype.card ρ by omega))
    exact card_pos.mpr (hnonempty.image u)
  have hc : 0 < c := by dsimp [c]; exact_mod_cast hlabel
  have hq : (∑ a ∈ labels u, (frequency u a : ℝ)^2) = q := by push_cast [q]; rfl
  have hoff : d+q=k^2 := by
    rw [← hq]
    dsimp only [k,d]
    exact_mod_cast label_pairs u
  have hcauchy : k^2 ≤ c*q := by
    have h := sum_square_bound (labels u) (fun a => (frequency u a : ℝ))
    have hf : (∑ a ∈ labels u, (frequency u a : ℝ)) = k := by
      dsimp only [k]
      exact_mod_cast count_frequencies u
    rwa [hf, hq] at h
  have hreal : 4*(k+d) ≤ (k*(k+2))*c := by
    by_cases hcase : 2 ≤ (labels u).card
    · have htwo : 2 ≤ c := by dsimp [c]; exact_mod_cast hcase
      have hsub : 0 ≤ c-2 := sub_nonneg.mpr htwo
      have hlinear : 0 ≤ (k+2)*c - 2*k := by
        nlinarith only [mul_nonneg hk0 hsub, htwo]
      have hprod := mul_nonneg hk0 (mul_nonneg hsub hlinear)
      have he := congrArg (fun x : ℝ => c*x) hoff
      apply le_of_mul_le_mul_left _ hc
      nlinarith only [hprod, he, hcauchy]
    · have honeN : (labels u).card = 1 := by omega
      have hone : c = 1 := by dsimp [c]; exact_mod_cast honeN
      rw [hone, one_mul] at hcauchy
      have hd : d ≤ 0 := by linarith only [hoff, hcauchy]
      rw [hone, mul_one]
      nlinarith only [hd, mul_nonneg (sub_nonneg.mpr hk) hk0]
  dsimp only [k,c,d] at hreal
  exact_mod_cast hreal

private theorem general {ρ X L : Type*} [Fintype ρ] [Fintype X] [DecidableEq L]
    (P : Partitions ρ X L) (chosen : ρ → Alignment ρ L)
    (ref : Alignment ρ L) (hcard : 2 ≤ Fintype.card ρ)
    (hσ : ∀ r, AnchorOptimal P r (chosen r)) :
    ∃ r, 4 * unionCost P (chosen r) ≤ (Fintype.card ρ + 2) * unionCost P ref :=
  aggregate_bound P chosen ref hσ
    (card_pos.mp (by simpa using (show 0 < Fintype.card ρ by omega))) 4
    (Fintype.card ρ+2) (local_general hcard)

private theorem three {X L : Type*} [Fintype X] [DecidableEq L]
    (P : Partitions (Fin 3) X L) (chosen : Fin 3 → Alignment (Fin 3) L)
    (ref : Alignment (Fin 3) L) (hσ : ∀ r, AnchorOptimal P r (chosen r)) :
    ∃ r, 6 * unionCost P (chosen r) ≤ 7 * unionCost P ref :=
  aggregate_bound P chosen ref hσ ⟨0, mem_univ _⟩ 6 7 local_three

end ConsensusApproximation

open ConsensusApproximation in
set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_mo_13364.main := by
  refine ⟨?_,?_,?_,?_,general,three,?_⟩
  · intro ρ X L _ _ _ _ P σ
    have h (x : X) : (labels (aligned P σ x)).card =
        ∑ a : L, if a ∈ labels (aligned P σ x) then (1 : ℕ) else 0 := by
      simp
    simp only [unionCost, h]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    exact sum_boole _ _
  · intro ρ X L _ _ _ P σ r
    let τ (j : ρ) := (σ j).trans (σ r).symm
    refine ⟨τ, ?_, ?_⟩
    · ext a
      exact (σ r).symm_apply_apply a
    · apply sum_congr rfl
      intro x _
      have h : labels (aligned P τ x) = (labels (aligned P σ x)).image (σ r).symm := by
        simp only [labels, image_image]
        rfl
      rw [h, card_image_of_injective _ (σ r).symm.injective]
  · intro ρ X L _ _ _ P r j σ
    have ho (b : L) : overlap P r j (σ b) b =
        ∑ x : X, if P r x = σ b ∧ P j x = b then (1 : ℕ) else 0 :=
      (sum_boole _ _).symm
    have hpoint (x : X) : (∑ b : L, if P r x = σ b ∧ P j x = b then (1 : ℕ) else 0) =
        (if P r x = σ (P j x) then 1 else 0) := by
      rw [sum_eq_single (P j x)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    simp only [ho]
    rw [sum_comm]
    simp only [pairCost, hpoint, ← sum_add_distrib]
    calc
      _ = ∑ _ : X, (1 : ℕ) := by
        apply sum_congr rfl
        intro x _
        by_cases h : P r x = σ (P j x) <;> simp [disagreement, h]
      _ = _ := by simp
  · intro ρ X L _ _ _ P r
    classical
    have opt (j : ρ) : ∃ σ : Equiv.Perm L, ∀ π, pairCost P r j σ ≤ pairCost P r j π := by
      obtain ⟨σ, _, hσ⟩ := exists_min_image univ (pairCost P r j)
        (show (univ : Finset (Equiv.Perm L)).Nonempty from ⟨Equiv.refl _, mem_univ _⟩)
      exact ⟨σ, fun π => hσ π (mem_univ _)⟩
    choose a ha using opt
    let σ (j : ρ) := if j = r then Equiv.refl L else a j
    refine ⟨σ, by simp [σ], ?_⟩
    intro j π
    by_cases hj : j = r
    · subst j
      simp [σ, pairCost, disagreement]
    · simpa only [σ, if_neg hj] using ha j π
  · intro X L τ _ _ _ P r budget
    constructor
    · rintro ⟨σ, hσ⟩
      let extσ : Alignment (Fin 3 ⊕ τ) L := Sum.elim σ (fun _ => σ r)
      have h (x : X) : labels (aligned (withCopies P r) extσ x) = labels (aligned P σ x) := by
        ext a
        simp only [labels, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          cases i with
          | inl i => exact ⟨i, hi⟩
          | inr i => exact ⟨r, hi⟩
        · rintro ⟨i, hi⟩
          exact ⟨Sum.inl i, hi⟩
      exact ⟨extσ, by simpa only [unionCost, h] using hσ⟩
    · rintro ⟨σ, hσ⟩
      let restrσ : Alignment (Fin 3) L := fun i => σ (Sum.inl i)
      refine ⟨restrσ, le_trans ?_ hσ⟩
      apply sum_le_sum
      intro x _
      apply card_le_card
      intro a ha
      obtain ⟨i, -, hi⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨Sum.inl i, mem_univ _, hi⟩
