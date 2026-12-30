import OMAReductions.R_opg_bases_of_many_weights_R1_H2_R2

-- Step opg-bases-of-many-weights.R1.H2.R2.H1: hypothesis H1 of reduction opg-bases-of-many-weights.R1.H2_R2
-- Credit: @mauricerobert2004-sys

namespace OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1

open Finset Pointwise
open scoped Classical

section BasicStab

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Translation stabilizer of a finite subset of `G`. -/
private def stab (S : Finset G) : AddSubgroup G :=
  AddAction.stabilizer G (S : Set G)

omit [Fintype G] in
private lemma mem_stab_iff {S : Finset G} {g : G} :
    g ∈ stab S ↔ ∀ s ∈ S, g + s ∈ S := by
  change g +ᵥ (S : Set G) = (S : Set G) ↔ _
  constructor
  · intro h s hs
    have hmem : g + s ∈ g +ᵥ (S : Set G) := ⟨s, hs, rfl⟩
    rw [h] at hmem
    exact hmem
  · intro h
    have hinj : Function.Injective (fun x : G => g + x) := add_right_injective g
    have hsub : S.image (g + ·) ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      exact h s hs
    have hcard : (S.image (g + ·)).card = S.card := Finset.card_image_of_injective S hinj
    have heq : S.image (g + ·) = S := Finset.eq_of_subset_of_card_le hsub hcard.ge
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact h s hs
    · intro hx
      have hx' : x ∈ S.image (g + ·) := heq.symm ▸ hx
      rcases Finset.mem_image.mp hx' with ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩

omit [Fintype G] in
private lemma stab_add_left (S : Finset G) (c : G) :
    stab (S.image (c + ·)) = stab S := by
  ext g
  simp only [mem_stab_iff, Finset.mem_image]
  constructor
  · intro h s hs
    obtain ⟨t, ht, hteq⟩ := h (c + s) ⟨s, hs, rfl⟩
    have : g + s = t := by
      have h1 : c + (g + s) = c + t := by
        calc c + (g + s) = g + (c + s) := by abel
          _ = c + t := hteq.symm
      exact add_left_cancel h1
    rwa [this]
  · rintro h _ ⟨s, hs, rfl⟩
    exact ⟨g + s, h s hs, by abel⟩

omit [Fintype G] in
private lemma stab_add_subgroup_le {S T : Finset G} :
    stab S ≤ stab (S + T) := by
  intro g hg
  rw [mem_stab_iff] at hg ⊢
  intro x hx
  rcases Finset.mem_add.mp hx with ⟨s, hs, t, ht, rfl⟩
  rw [← add_assoc]
  exact Finset.add_mem_add (hg s hs) ht

omit [Fintype G] in
private lemma stab_add_comm_le {S T : Finset G} :
    stab T ≤ stab (S + T) := by
  rw [add_comm]
  exact stab_add_subgroup_le

/-- The Finset of elements of an additive subgroup `H`. -/
private noncomputable def subFinset (H : AddSubgroup G) : Finset G :=
  Finset.univ.filter (· ∈ H)

omit [DecidableEq G] in
private lemma mem_subFinset {H : AddSubgroup G} {g : G} :
    g ∈ subFinset H ↔ g ∈ H := by
  simp [subFinset]

omit [DecidableEq G] in
private lemma card_subFinset (H : AddSubgroup G) :
    (subFinset H).card = Fintype.card H := by
  simpa [subFinset] using (Fintype.card_subtype (fun x : G => x ∈ H)).symm

private lemma add_subFinset_eq_self {S : Finset G} {H : AddSubgroup G} (hH : H ≤ stab S) :
    S + subFinset H = S := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_add.mp hx with ⟨s, hs, h, hh, rfl⟩
    rw [mem_subFinset] at hh
    rw [add_comm]
    exact (mem_stab_iff.mp (hH hh)) s hs
  · intro hx
    exact Finset.mem_add.mpr ⟨x, hx, 0, mem_subFinset.mpr H.zero_mem, add_zero x⟩

private lemma le_stab_add_subFinset (S : Finset G) (H : AddSubgroup G) :
    H ≤ stab (S + subFinset H) := by
  intro h hh
  rw [mem_stab_iff]
  intro x hx
  rcases Finset.mem_add.mp hx with ⟨s, hs, h', hh', rfl⟩
  rw [mem_subFinset] at hh'
  refine Finset.mem_add.mpr ⟨s, hs, h + h', mem_subFinset.mpr (H.add_mem hh hh'), ?_⟩
  abel

/-- Every `H`-periodic finite set has cardinality `|H| * |π_H(S)|`. -/
private lemma card_eq_card_mul_image_quot {S : Finset G} {H : AddSubgroup G} (hH : H ≤ stab S) :
    S.card = Fintype.card H * (S.image (QuotientAddGroup.mk' H)).card := by
  have hfib : ∀ q ∈ S.image (QuotientAddGroup.mk' H),
      (S.filter (fun x => QuotientAddGroup.mk' H x = q)).card = Fintype.card H := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    have heq : S.filter (fun x => QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H s) =
        (subFinset H).image (s + ·) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, mem_subFinset]
      constructor
      · rintro ⟨_, hqx⟩
        have hsub : -s + x ∈ H := (QuotientAddGroup.eq).mp hqx.symm
        refine ⟨-s + x, hsub, ?_⟩
        abel
      · rintro ⟨h, hh, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [add_comm]
          exact (mem_stab_iff.mp (hH hh)) s hs
        · change QuotientAddGroup.mk (s + h) = QuotientAddGroup.mk s
          rw [QuotientAddGroup.eq]
          simpa using H.neg_mem hh
    rw [heq, Finset.card_image_of_injective _ (add_right_injective s), card_subFinset]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := QuotientAddGroup.mk' H)
    (s := S) (t := S.image (QuotientAddGroup.mk' H)) (fun x hx => Finset.mem_image_of_mem _ hx)
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Cardinality of `S + H` equals `|H| * |π_H(S)|`. -/
private lemma card_add_subFinset (S : Finset G) (H : AddSubgroup G) :
    (S + subFinset H).card = Fintype.card H * (S.image (QuotientAddGroup.mk' H)).card := by
  rw [card_eq_card_mul_image_quot (le_stab_add_subFinset S H)]
  congr 2
  ext q
  simp only [Finset.mem_image, Finset.mem_add, mem_subFinset]
  constructor
  · rintro ⟨x, ⟨s, hs, h, hh, rfl⟩, rfl⟩
    refine ⟨s, hs, ?_⟩
    change QuotientAddGroup.mk s = QuotientAddGroup.mk (s + h)
    rw [QuotientAddGroup.eq]
    simpa using hh
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ⟨s, hs, 0, H.zero_mem, add_zero s⟩, rfl⟩

omit [Fintype G] in
/-- If `S` is nonempty and contained in a single `K`-coset `c + K`, then `stab S ≤ K`. -/
private lemma stab_le_of_subset_coset {S : Finset G} {K : AddSubgroup G} {c : G}
    (hS : S.Nonempty) (hsub : ∀ x ∈ S, x - c ∈ K) :
    stab S ≤ K := by
  intro g hg
  obtain ⟨s, hs⟩ := hS
  have hgs : g + s ∈ S := (mem_stab_iff.mp hg) s hs
  have h1 : g + s - c ∈ K := hsub (g + s) hgs
  have h2 : s - c ∈ K := hsub s hs
  have heq : g = (g + s - c) - (s - c) := by abel
  rw [heq]
  exact K.sub_mem h1 h2

omit [Fintype G] in
/-- If `C` is `H`-periodic, `D` is nonempty and contained in a single `H`-coset disjoint from `C`,
    and `stab D < H`, then `stab (C ∪ D) = stab D`. -/
private lemma stab_union_disjoint_coset {C D : Finset G} {H : AddSubgroup G} {c : G}
    (hC : H ≤ stab C) (hD : D.Nonempty)
    (hDsub : ∀ d ∈ D, d - c ∈ H)
    (hdisj : ∀ x ∈ C, x - c ∉ H)
    (hproper : stab D < H) :
    stab (C ∪ D) = stab D := by
  have hle : stab D ≤ H := hproper.le
  apply le_antisymm
  · intro g hg
    have hgH : g ∈ H := by
      by_contra hnotH
      obtain ⟨d₀, hd₀⟩ := hD
      have hgd₀ : g + d₀ ∈ C ∪ D := (mem_stab_iff.mp hg) d₀ (Finset.mem_union_right C hd₀)
      have hnotD : g + d₀ ∉ D := by
        intro hmem
        have h1 : g + d₀ - c ∈ H := hDsub (g + d₀) hmem
        have h2 : d₀ - c ∈ H := hDsub d₀ hd₀
        have heq : g = (g + d₀ - c) - (d₀ - c) := by abel
        exact hnotH (heq ▸ H.sub_mem h1 h2)
      have hgd₀C : g + d₀ ∈ C := (Finset.mem_union.mp hgd₀).resolve_right hnotD
      have hH_le_D : H ≤ stab D := by
        intro h hh
        rw [mem_stab_iff]
        intro d hd
        have hd_diff : (h + d) - d₀ ∈ H := by
          have h1 : d - c ∈ H := hDsub d hd
          have h2 : d₀ - c ∈ H := hDsub d₀ hd₀
          have heq : h + d - d₀ = h + ((d - c) - (d₀ - c)) := by abel
          rw [heq]
          exact H.add_mem hh (H.sub_mem h1 h2)
        have hmemC : g + (h + d) ∈ C := by
          have heq : g + (h + d) = ((h + d) - d₀) + (g + d₀) := by abel
          rw [heq]
          exact (mem_stab_iff.mp (hC hd_diff)) (g + d₀) hgd₀C
        have hng : -g ∈ stab (C ∪ D) := (stab (C ∪ D)).neg_mem hg
        have hmemCD : h + d ∈ C ∪ D := by
          have := (mem_stab_iff.mp hng) (g + (h + d)) (Finset.mem_union_left D hmemC)
          simpa [neg_add_cancel_left] using this
        have hnotC : h + d ∉ C := by
          intro hc
          have h1 : (h + d) - c ∈ H := by
            have heq : h + d - c = h + (d - c) := by abel
            rw [heq]
            exact H.add_mem hh (hDsub d hd)
          exact hdisj (h + d) hc h1
        exact (Finset.mem_union.mp hmemCD).resolve_left hnotC
      exact (not_le_of_gt hproper) hH_le_D
    rw [mem_stab_iff]
    intro d hd
    have hgd : g + d ∈ C ∪ D := (mem_stab_iff.mp hg) d (Finset.mem_union_right C hd)
    have hnotC : g + d ∉ C := by
      intro hc
      have h1 : g + d - c ∈ H := by
        have heq : g + d - c = g + (d - c) := by abel
        rw [heq]
        exact H.add_mem hgH (hDsub d hd)
      exact hdisj (g + d) hc h1
    exact (Finset.mem_union.mp hgd).resolve_left hnotC
  · intro g hg
    rw [mem_stab_iff]
    intro x hx
    rcases Finset.mem_union.mp hx with hxC | hxD
    · exact Finset.mem_union_left D ((mem_stab_iff.mp (hC (hle hg))) x hxC)
    · exact Finset.mem_union_right C ((mem_stab_iff.mp hg) x hxD)

/-- `K`-pattern feasible sums `Σ^μ(A)`. -/
private noncomputable def sigmaPat (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ)
    (A : List (Finset G)) : Finset G :=
  Finset.univ.filter (fun g =>
    ∃ (I : Finset (Fin A.length)) (b : Fin A.length → G),
      I.card = ∑ Q : G ⧸ K, μ Q ∧
      (∀ i ∈ I, b i ∈ A[i]) ∧
      (∀ Q : G ⧸ K, (I.filter (fun i => (b i : G ⧸ K) = Q)).card = μ Q) ∧
      ∑ i ∈ I, b i = g)

private lemma mem_sigmaPat {K : AddSubgroup G} {μ : (G ⧸ K) → ℕ} {A : List (Finset G)} {g : G} :
    g ∈ sigmaPat K μ A ↔
      ∃ (I : Finset (Fin A.length)) (b : Fin A.length → G),
        I.card = ∑ Q : G ⧸ K, μ Q ∧
        (∀ i ∈ I, b i ∈ A[i]) ∧
        (∀ Q : G ⧸ K, (I.filter (fun i => (b i : G ⧸ K) = Q)).card = μ Q) ∧
        ∑ i ∈ I, b i = g := by
  simp [sigmaPat]

/-- Number of sets in `A` that intersect coset `Q : G ⧸ H`. -/
private noncomputable def cosetCount (H : AddSubgroup G) (A : List (Finset G)) (Q : G ⧸ H) : ℕ :=
  A.countP (fun S : Finset G => decide (∃ x : G, x ∈ S ∧ (x : G ⧸ H) = Q))

/-- The coset-counting functional `Ξ_H^ℓ(A)`. -/
private noncomputable def Xi (H : AddSubgroup G) (ℓ : ℕ) (A : List (Finset G)) : ℕ :=
  ∑ Q : G ⧸ H, min ℓ (cosetCount H A Q)

omit [Fintype G] [DecidableEq G] in
private lemma cosetCount_cons (H : AddSubgroup G) (S : Finset G) (A : List (Finset G)) (Q : G ⧸ H) :
    cosetCount H (S :: A) Q = (if ∃ x : G, x ∈ S ∧ (x : G ⧸ H) = Q then 1 else 0) + cosetCount H A Q := by
  unfold cosetCount
  rw [List.countP_cons]
  by_cases h : ∃ x : G, x ∈ S ∧ (x : G ⧸ H) = Q <;> simp [h, add_comm]

omit [Fintype G] [DecidableEq G] in
private lemma cosetCount_perm {H : AddSubgroup G} {A B : List (Finset G)} (h : A.Perm B) (Q : G ⧸ H) :
    cosetCount H A Q = cosetCount H B Q :=
  h.countP_eq (fun S : Finset G => decide (∃ x : G, x ∈ S ∧ (x : G ⧸ H) = Q))

omit [DecidableEq G] in
private lemma Xi_perm {H : AddSubgroup G} {ℓ : ℕ} {A B : List (Finset G)} (h : A.Perm B) :
    Xi H ℓ A = Xi H ℓ B := by
  unfold Xi
  apply Finset.sum_congr rfl
  intro Q _
  rw [cosetCount_perm h Q]

/-- All elements of `Σ^μ(A)` lie in a single `K`-coset, so `stab(Σ^μ(A)) ≤ K`. -/
private lemma sigmaPat_subset_coset (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ)
    (A : List (Finset G)) :
    ∀ g ∈ sigmaPat K μ A, g - ∑ Q : G ⧸ K, μ Q • Quotient.out Q ∈ K := by
  intro g hg
  obtain ⟨I, b, _, _, hμ, rfl⟩ := mem_sigmaPat.mp hg
  have hquot : (QuotientAddGroup.mk' K) (∑ i ∈ I, b i) =
      (QuotientAddGroup.mk' K) (∑ Q : G ⧸ K, μ Q • Quotient.out Q) := by
    rw [map_sum, map_sum]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := I) (t := (Finset.univ : Finset (G ⧸ K)))
      (g := fun i => (b i : G ⧸ K)) (fun _ _ => Finset.mem_univ _)
      (f := fun i => QuotientAddGroup.mk' K (b i))
    rw [← hpart]
    apply Finset.sum_congr rfl
    intro Q _
    have hcongr : ∑ i ∈ I.filter (fun i => (b i : G ⧸ K) = Q), QuotientAddGroup.mk' K (b i) =
        ∑ _i ∈ I.filter (fun i => (b i : G ⧸ K) = Q), Q := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    rw [hcongr, Finset.sum_const, hμ Q, map_nsmul]
    congr 1
    exact (Quotient.out_eq Q).symm
  have hsub := (QuotientAddGroup.eq).mp hquot
  have heq : (∑ i ∈ I, b i) - ∑ Q : G ⧸ K, μ Q • Quotient.out Q =
      -((-(∑ i ∈ I, b i)) + ∑ Q : G ⧸ K, μ Q • Quotient.out Q) := by abel
  rw [heq]
  exact K.neg_mem hsub

private lemma stab_sigmaPat_le (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ)
    (A : List (Finset G)) (hne : (sigmaPat K μ A).Nonempty) :
    stab (sigmaPat K μ A) ≤ K :=
  stab_le_of_subset_coset hne (sigmaPat_subset_coset K μ A)

/-- Permuting the list `A` by an equivalence on `Fin` does not change `Σ^μ(A)`. -/
private lemma sigmaPat_equiv {K : AddSubgroup G} {μ : (G ⧸ K) → ℕ} {A B : List (Finset G)}
    (σ : Fin A.length ≃ Fin B.length) (hσ : ∀ i : Fin A.length, B[σ i] = A[i]) :
    sigmaPat K μ A = sigmaPat K μ B := by
  have hsub : ∀ {L₁ L₂ : List (Finset G)} (e : Fin L₁.length ≃ Fin L₂.length),
      (∀ i, L₂[e i] = L₁[i]) → sigmaPat K μ L₁ ⊆ sigmaPat K μ L₂ := by
    intro L₁ L₂ e he g hg
    obtain ⟨I, b, hcard, hmem, hμ, rfl⟩ := mem_sigmaPat.mp hg
    refine mem_sigmaPat.mpr ⟨I.map e.toEmbedding, fun j => b (e.symm j), ?_, ?_, ?_, ?_⟩
    · simpa using hcard
    · intro j hj
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
      rw [he i]
      exact hmem i hi
    · intro Q
      rw [Finset.filter_map, Finset.card_map]
      have : I.filter ((fun j => (b (e.symm j) : G ⧸ K) = Q) ∘ e.toEmbedding) =
          I.filter (fun i => (b i : G ⧸ K) = Q) := by
        ext i; simp
      rw [this, hμ Q]
    · rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _; simp
  exact Finset.Subset.antisymm (hsub σ hσ) (hsub σ.symm (fun j => by simpa using (hσ (σ.symm j)).symm))

/-- Permuting the list `A` does not change `Σ^μ(A)`. -/
private lemma sigmaPat_perm {K : AddSubgroup G} {μ : (G ⧸ K) → ℕ} {A B : List (Finset G)}
    (h : A.Perm B) : sigmaPat K μ A = sigmaPat K μ B := by
  revert μ
  induction h with
  | nil => intro _; rfl
  | @cons x l₁ l₂ _ ih =>
    have hstep : ∀ {L₁ L₂ : List (Finset G)},
        (∀ ν : (G ⧸ K) → ℕ, sigmaPat K ν L₁ = sigmaPat K ν L₂) →
        ∀ ν : (G ⧸ K) → ℕ, sigmaPat K ν (x :: L₁) ⊆ sigmaPat K ν (x :: L₂) := by
      intro L₁ L₂ hL ν y hy
      obtain ⟨I, b, hcard, hmem, hν, rfl⟩ := mem_sigmaPat.mp hy
      let i0 : Fin (x :: L₁).length := ⟨0, by simp⟩
      by_cases h0 : i0 ∈ I
      · let I' : Finset (Fin L₁.length) := (I.erase i0).preimage Fin.succ (Fin.succ_injective _).injOn
        let b' : Fin L₁.length → G := fun j => b j.succ
        let ν' : (G ⧸ K) → ℕ := fun Q => (I'.filter (fun j => (b' j : G ⧸ K) = Q)).card
        have hI'_map : I'.map ⟨Fin.succ, Fin.succ_injective _⟩ = I.erase i0 := by
          ext k
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase, I', Finset.mem_preimage]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · rintro ⟨hne, hk⟩
            refine ⟨k.pred hne, ?_, Fin.succ_pred k hne⟩
            rw [Fin.succ_pred k hne]
            exact ⟨hne, hk⟩
        have hI'_card : I'.card = ∑ Q : G ⧸ K, ν' Q :=
          Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
        have hsum' : ∑ j ∈ I', b' j ∈ sigmaPat K ν' L₁ :=
          mem_sigmaPat.mpr ⟨I', b', hI'_card, fun j hj => by
            have hj' : j.succ ∈ I := Finset.mem_of_mem_erase (Finset.mem_preimage.mp hj)
            exact hmem j.succ hj', fun _ => rfl, rfl⟩
        rw [hL ν'] at hsum'
        obtain ⟨J', c', hJcard, hJmem, hJν, hJsum⟩ := mem_sigmaPat.mp hsum'
        let j0 : Fin (x :: L₂).length := ⟨0, by simp⟩
        let J : Finset (Fin (x :: L₂).length) := insert j0 (J'.map ⟨Fin.succ, Fin.succ_injective _⟩)
        let c : Fin (x :: L₂).length → G := Fin.cons (b i0) c'
        have hj0_not : j0 ∉ J'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          simp [j0]
        have hc0 : c j0 = b i0 := rfl
        refine mem_sigmaPat.mpr ⟨J, c, ?_, ?_, ?_, ?_⟩
        · have hI'_eq : I'.card = I.card - 1 := by
            rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective _⟩, hI'_map, Finset.card_erase_of_mem h0]
          have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨i0, h0⟩
          rw [Finset.card_insert_of_notMem hj0_not, Finset.card_map, hJcard, ← hI'_card, hI'_eq, hcard]
          omega
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · simpa [c, j0, i0] using hmem i0 h0
          · rcases Finset.mem_map.mp hk' with ⟨j, hj, rfl⟩
            exact hJmem j hj
        · intro Q
          have hI_eq : I = insert i0 (I'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
            rw [hI'_map, Finset.insert_erase h0]
          have hi0_not : i0 ∉ I'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by simp [i0]
          have hI_flt : (I.filter (fun i => (b i : G ⧸ K) = Q)).card =
              (if (b i0 : G ⧸ K) = Q then 1 else 0) + ν' Q := by
            conv_lhs => rw [hI_eq]
            rw [Finset.filter_insert]
            have hmap : ((I'.map ⟨Fin.succ, Fin.succ_injective _⟩).filter (fun i => (b i : G ⧸ K) = Q)).card = ν' Q := by
              rw [Finset.filter_map, Finset.card_map]; rfl
            by_cases hq : (b i0 : G ⧸ K) = Q
            · simp only [hq, ↓reduceIte]
              rw [Finset.card_insert_of_notMem (fun hm => hi0_not (Finset.mem_filter.mp hm).1), hmap]; omega
            · simp only [hq, ↓reduceIte, hmap]; omega
          rw [← hν Q, hI_flt, Finset.filter_insert]
          have hmap2 : ((J'.map ⟨Fin.succ, Fin.succ_injective _⟩).filter (fun k => (c k : G ⧸ K) = Q)).card = ν' Q := by
            rw [Finset.filter_map, Finset.card_map]
            simpa [c] using hJν Q
          rw [hc0]
          by_cases hq : (b i0 : G ⧸ K) = Q
          · simp only [hq, ↓reduceIte]
            rw [Finset.card_insert_of_notMem (fun hm => hj0_not (Finset.mem_filter.mp hm).1), hmap2]; omega
          · simp only [hq, ↓reduceIte, hmap2]; omega
        · have hI_eq : I = insert i0 (I'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
            rw [hI'_map, Finset.insert_erase h0]
          have hi0_not : i0 ∉ I'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by simp [i0]
          rw [Finset.sum_insert hj0_not, Finset.sum_map]
          have h3 : ∑ i ∈ I, b i = b i0 + ∑ j ∈ I', b' j := by
            conv_lhs => rw [hI_eq]
            rw [Finset.sum_insert hi0_not, Finset.sum_map]
            rfl
          rw [h3, ← hJsum]
          rfl
      · let I' : Finset (Fin L₁.length) := I.preimage Fin.succ (Fin.succ_injective _).injOn
        let b' : Fin L₁.length → G := fun j => b j.succ
        have hmap_eq : I'.map ⟨Fin.succ, Fin.succ_injective _⟩ = I := by
          ext k; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, I', Finset.mem_preimage]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hk
            have hne : k ≠ i0 := fun h => h0 (h ▸ hk)
            refine ⟨k.pred hne, ?_, Fin.succ_pred k hne⟩
            rw [Fin.succ_pred k hne]
            exact hk
        have hsum' : ∑ j ∈ I', b' j ∈ sigmaPat K ν L₁ := by
          refine mem_sigmaPat.mpr ⟨I', b', ?_, ?_, ?_, rfl⟩
          · rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective _⟩, hmap_eq]; exact hcard
          · intro j hj; exact hmem j.succ (Finset.mem_preimage.mp hj)
          · intro Q
            rw [← hν Q, ← hmap_eq, Finset.filter_map, Finset.card_map]; rfl
        rw [hL ν] at hsum'
        obtain ⟨J', c', hJcard, hJmem, hJν, hJsum⟩ := mem_sigmaPat.mp hsum'
        refine mem_sigmaPat.mpr ⟨J'.map ⟨Fin.succ, Fin.succ_injective _⟩, Fin.cons 0 c', ?_, ?_, ?_, ?_⟩
        · simpa using hJcard
        · intro k hk
          rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
          exact hJmem j hj
        · intro Q
          rw [Finset.filter_map, Finset.card_map]
          simpa using hJν Q
        · rw [Finset.sum_map]
          have h3 : ∑ i ∈ I, b i = ∑ j ∈ I', b' j := by
            conv_lhs => rw [← hmap_eq]
            rw [Finset.sum_map]; rfl
          rw [h3, ← hJsum]; rfl
    intro μ
    exact Finset.Subset.antisymm (hstep (fun ν => @ih ν) μ) (hstep (fun ν => (@ih ν).symm) μ)
  | swap x y l =>
    intro μ
    let i0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
    let i1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      (Equiv.swap i0 i1).trans (finCongr (by simp))
    exact sigmaPat_equiv e (fun i => by
      rcases i with ⟨_ | _ | k, hidx⟩
      · simp [e, i0, i1]
      · simp [e, i0, i1]
      · have hne0 : (⟨k + 2, hidx⟩ : Fin _) ≠ i0 := by intro h; simp [i0] at h
        have hne1 : (⟨k + 2, hidx⟩ : Fin _) ≠ i1 := by intro h; simp [i1] at h
        simp [e, Equiv.swap_apply_of_ne_of_ne hne0 hne1])
  | trans _ _ ih₁ ih₂ => intro μ; exact (@ih₁ μ).trans (@ih₂ μ)

/-- Union-intersection replacement `A' = (A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A''` satisfies `Σ^μ(A') ⊆ Σ^μ(A)`. -/
private lemma sigmaPat_union_inter_subset (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ)
    (A₁ A₂ : Finset G) (A'' : List (Finset G)) :
    sigmaPat K μ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') ⊆ sigmaPat K μ (A₁ :: A₂ :: A'') := by
  intro g hg
  obtain ⟨I, b, hcard, hmem, hμ, rfl⟩ := mem_sigmaPat.mp hg
  let i0 : Fin ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'').length := ⟨0, by simp⟩
  let i1 : Fin ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'').length := ⟨1, by simp⟩
  let e : Fin ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'').length ≃ Fin (A₁ :: A₂ :: A'').length :=
    finCongr (by simp)
  by_cases h1 : i1 ∈ I
  · have hb1 : b i1 ∈ A₁ ∪ A₂ := by simpa [i1] using hmem i1 h1
    by_cases h1inA2 : b i1 ∈ A₂
    · refine mem_sigmaPat.mpr ⟨I.map e.toEmbedding, fun j => b (e.symm j), ?_, ?_, ?_, ?_⟩
      · simpa using hcard
      · intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        rcases i with ⟨_ | _ | k, hidx⟩
        · have h0 : b ⟨0, hidx⟩ ∈ A₁ ∩ A₂ := hmem ⟨0, hidx⟩ hi
          exact (Finset.mem_inter.mp h0).1
        · exact h1inA2
        · simpa [e] using hmem ⟨k + 2, hidx⟩ hi
      · intro Q
        rw [Finset.filter_map, Finset.card_map]
        have : I.filter ((fun j => (b (e.symm j) : G ⧸ K) = Q) ∘ e.toEmbedding) =
            I.filter (fun i => (b i : G ⧸ K) = Q) := by
          ext i; simp
        rw [this, hμ Q]
      · rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i _; simp
    · have h1inA1 : b i1 ∈ A₁ := (Finset.mem_union.mp hb1).resolve_right h1inA2
      let sw : Equiv.Perm (Fin ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'').length) := Equiv.swap i0 i1
      let f := sw.trans e
      refine mem_sigmaPat.mpr ⟨I.map f.toEmbedding, fun j => b (f.symm j), ?_, ?_, ?_, ?_⟩
      · simpa using hcard
      · intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        rcases i with ⟨_ | _ | k, hidx⟩
        · have h0 : b ⟨0, hidx⟩ ∈ A₁ ∩ A₂ := hmem ⟨0, hidx⟩ hi
          have hget : (A₁ :: A₂ :: A'')[f ⟨0, hidx⟩] = A₂ := by simp [f, sw, e, i0, i1]
          rw [hget]
          exact (Finset.mem_inter.mp h0).2
        · have hget : (A₁ :: A₂ :: A'')[f ⟨1, hidx⟩] = A₁ := by simp [f, sw, e, i0, i1]
          rw [hget]
          exact h1inA1
        · have hk : k < A''.length := by simp at hidx; omega
          have hne0 : (⟨k + 1 + 1, hidx⟩ : Fin _) ≠ i0 := by intro h; simp [i0] at h
          have hne1 : (⟨k + 1 + 1, hidx⟩ : Fin _) ≠ i1 := by intro h; simp [i1] at h
          have hget : (A₁ :: A₂ :: A'')[f ⟨k + 1 + 1, hidx⟩] = A''[k] := by
            simp [f, sw, e, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          exact hget.symm ▸ hmem ⟨k + 1 + 1, hidx⟩ hi
      · intro Q
        rw [Finset.filter_map, Finset.card_map]
        have : I.filter ((fun j => (b (f.symm j) : G ⧸ K) = Q) ∘ f.toEmbedding) =
            I.filter (fun i => (b i : G ⧸ K) = Q) := by
          ext i; simp
        rw [this, hμ Q]
      · rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i _; simp
  · refine mem_sigmaPat.mpr ⟨I.map e.toEmbedding, fun j => b (e.symm j), ?_, ?_, ?_, ?_⟩
    · simpa using hcard
    · intro j hj
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
      rcases i with ⟨_ | _ | k, hidx⟩
      · have h0 : b ⟨0, hidx⟩ ∈ A₁ ∩ A₂ := hmem ⟨0, hidx⟩ hi
        exact (Finset.mem_inter.mp h0).1
      · exact (h1 hi).elim
      · simpa [e] using hmem ⟨k + 2, hidx⟩ hi
    · intro Q
      rw [Finset.filter_map, Finset.card_map]
      have : I.filter ((fun j => (b (e.symm j) : G ⧸ K) = Q) ∘ e.toEmbedding) =
          I.filter (fun i => (b i : G ⧸ K) = Q) := by
        ext i; simp
      rw [this, hμ Q]
    · rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _; simp

/-- For any subgroup `H`, union-intersection cannot increase `Ξ_H^ℓ`. -/
private lemma Xi_union_inter_le (H : AddSubgroup G) (ℓ : ℕ)
    (A₁ A₂ : Finset G) (A'' : List (Finset G)) :
    Xi H ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') ≤ Xi H ℓ (A₁ :: A₂ :: A'') := by
  unfold Xi
  apply Finset.sum_le_sum
  intro Q _
  apply min_le_min_left ℓ
  rw [cosetCount_cons, cosetCount_cons, cosetCount_cons, cosetCount_cons]
  by_cases h1 : ∃ x ∈ A₁, (x : G ⧸ H) = Q <;> by_cases h2 : ∃ x ∈ A₂, (x : G ⧸ H) = Q
  · split_ifs <;> omega
  · have hinter : ¬ ∃ x ∈ A₁ ∩ A₂, (x : G ⧸ H) = Q := by
      rintro ⟨x, hx, hxq⟩; exact h2 ⟨x, (Finset.mem_inter.mp hx).2, hxq⟩
    simp only [h1, h2, hinter, ↓reduceIte]
    split_ifs <;> omega
  · have hinter : ¬ ∃ x ∈ A₁ ∩ A₂, (x : G ⧸ H) = Q := by
      rintro ⟨x, hx, hxq⟩; exact h1 ⟨x, (Finset.mem_inter.mp hx).1, hxq⟩
    simp only [h1, h2, hinter, ↓reduceIte]
    split_ifs <;> omega
  · have hinter : ¬ ∃ x ∈ A₁ ∩ A₂, (x : G ⧸ H) = Q := by
      rintro ⟨x, hx, hxq⟩; exact h1 ⟨x, (Finset.mem_inter.mp hx).1, hxq⟩
    have hunion : ¬ ∃ x ∈ A₁ ∪ A₂, (x : G ⧸ H) = Q := by
      rintro ⟨x, hx, hxq⟩
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact h1 ⟨x, hx1, hxq⟩
      · exact h2 ⟨x, hx2, hxq⟩
    simp only [h1, h2, hinter, hunion, ↓reduceIte]
    omega

/-- For `H = ⊥`, union-intersection preserves `Ξ_⊥^ℓ` exactly. -/
private lemma Xi_bot_union_inter_eq (ℓ : ℕ) (A₁ A₂ : Finset G) (A'' : List (Finset G)) :
    Xi ⊥ ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') = Xi ⊥ ℓ (A₁ :: A₂ :: A'') := by
  unfold Xi
  apply Finset.sum_congr rfl
  intro Q _
  obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk'_surjective (⊥ : AddSubgroup G) Q
  congr 1
  rw [cosetCount_cons, cosetCount_cons, cosetCount_cons, cosetCount_cons]
  have hP_iff : ∀ S : Finset G,
      (∃ x : G, x ∈ S ∧ (x : G ⧸ (⊥ : AddSubgroup G)) = QuotientAddGroup.mk' ⊥ g₀) ↔ g₀ ∈ S := by
    intro S
    constructor
    · rintro ⟨x, hx, hxq⟩
      have h2 : -x + g₀ ∈ (⊥ : AddSubgroup G) := (QuotientAddGroup.eq).mp hxq
      rw [AddSubgroup.mem_bot] at h2
      have h3 : g₀ = x := by
        have := congrArg (x + ·) h2
        simpa [add_neg_cancel_left] using this
      rwa [h3]
    · intro h
      exact ⟨g₀, h, rfl⟩
  simp_rw [hP_iff]
  simp only [Finset.mem_inter, Finset.mem_union]
  by_cases h1 : g₀ ∈ A₁ <;> by_cases h2 : g₀ ∈ A₂ <;> simp [h1, h2]

/-- The Coset-Counting Claim (DeVos-Goddyn-Mohar 2009, p. 12). -/
private lemma Xi_coset_claim {H H' : AddSubgroup G} (hH' : H' ≤ H)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (A₁ A₂ : Finset G) (A'' : List (Finset G))
    (b₁ b₂ : G)
    (h1_inter : ∀ x ∈ A₁ ∩ A₂, x - b₁ ∉ H)
    (h1_cnt : cosetCount H A'' (b₁ : G ⧸ H) ≤ ℓ - 2)
    (h1_union : ∃ x ∈ A₁ ∪ A₂, x - b₁ ∈ H)
    (h2_inter : ∀ x ∈ A₁ ∩ A₂, x - b₂ ∉ H)
    (h2_cnt : cosetCount H A'' (b₂ : G ⧸ H) ≤ ℓ - 2)
    (h2_union : ∃ x ∈ A₁ ∪ A₂, x - b₂ ∈ H) :
    let A' := (A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A''
    let A11 := A₁.filter (fun x => x - b₁ ∈ H)
    let A22 := A₂.filter (fun x => x - b₁ ∈ H)
    let A12 := A₁.filter (fun x => x - b₂ ∈ H)
    let A21 := A₂.filter (fun x => x - b₂ ∈ H)
    let X' := ((subFinset H).image (b₁ + ·)) \ ((A11 ∪ A22) + subFinset H')
    let Y' := ((subFinset H).image (b₂ + ·)) \ ((A12 ∪ A21) + subFinset H')
    (Fintype.card H : ℤ) * ((Xi H ℓ A' : ℤ) - (Xi H (ℓ - 2) A'' : ℤ)) -
      (Fintype.card H' : ℤ) * ((Xi H' ℓ A' : ℤ) - (Xi H' (ℓ - 2) A'' : ℤ)) ≥
      ((X' ∪ Y').card : ℤ) := by
  intro A' A11 A22 A12 A21 X' Y'
  let proj : (G ⧸ H') →+ (G ⧸ H) := QuotientAddGroup.map H' H (AddMonoidHom.id G) hH'
  have hproj_mk : ∀ x : G, proj (x : G ⧸ H') = (x : G ⧸ H) := fun _ => rfl
  -- Each H-coset R contains |H| / |H'| many H'-cosets, i.e. |H'| * |fiber R| = |H|
  have hfib_card : ∀ R : G ⧸ H,
      Fintype.card H' * (Finset.univ.filter (fun r : G ⧸ H' => proj r = R)).card = Fintype.card H := by
    intro R
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective H R
    have hcos : ((subFinset H).image (c + ·)).image (QuotientAddGroup.mk' H') =
        Finset.univ.filter (fun r : G ⧸ H' => proj r = (c : G ⧸ H)) := by
      ext r
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H' r
      simp only [Finset.mem_image, mem_subFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨h, hh, rfl⟩, hxy⟩
        have h1 : -(c + h) + y ∈ H' := (QuotientAddGroup.eq).mp hxy
        have h2 : -y + c ∈ H := by
          have heq : -y + c = -((-(c + h) + y) + h) := by abel
          rw [heq]
          exact H.neg_mem (H.add_mem (hH' h1) hh)
        exact (QuotientAddGroup.eq).mpr h2
      · intro hproj
        have h1 : -y + c ∈ H := (QuotientAddGroup.eq).mp hproj
        refine ⟨y, ⟨y - c, ?_, by abel⟩, rfl⟩
        have heq : y - c = -(-y + c) := by abel
        rw [heq]
        exact H.neg_mem h1
    have hH'_per : H' ≤ stab ((subFinset H).image (c + ·)) := by
      intro h hh
      rw [mem_stab_iff]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨h₁, hh₁, rfl⟩
      rw [mem_subFinset] at hh₁
      exact Finset.mem_image.mpr ⟨h + h₁, mem_subFinset.mpr (H.add_mem (hH' hh) hh₁), by abel⟩
    have hcard := card_eq_card_mul_image_quot hH'_per
    rw [Finset.card_image_of_injective _ (add_right_injective c), card_subFinset, hcos] at hcard
    exact hcard.symm
  -- Rewrite the LHS as a sum over R : G ⧸ H of per-coset gaps
  let fH (R : G ⧸ H) : ℤ := ((min ℓ (cosetCount H A' R) : ℕ) : ℤ) - ((min (ℓ - 2) (cosetCount H A'' R) : ℕ) : ℤ)
  let fH' (r : G ⧸ H') : ℤ := ((min ℓ (cosetCount H' A' r) : ℕ) : ℤ) - ((min (ℓ - 2) (cosetCount H' A'' r) : ℕ) : ℤ)
  let gap (R : G ⧸ H) : ℤ :=
    (Fintype.card H : ℤ) * fH R -
      (Fintype.card H' : ℤ) * ∑ r ∈ Finset.univ.filter (fun r => proj r = R), fH' r
  have hLHS : (Fintype.card H : ℤ) * ((Xi H ℓ A' : ℤ) - (Xi H (ℓ - 2) A'' : ℤ)) -
      (Fintype.card H' : ℤ) * ((Xi H' ℓ A' : ℤ) - (Xi H' (ℓ - 2) A'' : ℤ)) =
      ∑ R : G ⧸ H, gap R := by
    have h1 : (Xi H ℓ A' : ℤ) - (Xi H (ℓ - 2) A'' : ℤ) = ∑ R : G ⧸ H, fH R := by
      unfold Xi
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have h2 : (Xi H' ℓ A' : ℤ) - (Xi H' (ℓ - 2) A'' : ℤ) =
        ∑ R : G ⧸ H, ∑ r ∈ Finset.univ.filter (fun r => proj r = R), fH' r := by
      unfold Xi
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact (Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _) fH').symm
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Every coset R has gap R ≥ 0
  have hgap_nonneg : ∀ R : G ⧸ H, 0 ≤ gap R := by
    intro R
    have hpt : ∀ r ∈ Finset.univ.filter (fun r => proj r = R), fH' r ≤ fH R := by
      intro r hr
      have hpr : proj r = R := (Finset.mem_filter.mp hr).2
      have hle_cnt : ∀ L : List (Finset G), cosetCount H' L r ≤ cosetCount H L R := by
        intro L
        unfold cosetCount
        apply List.countP_mono_left
        intro S _ hS
        simp only [decide_eq_true_eq] at hS ⊢
        obtain ⟨x, hx, hxr⟩ := hS
        exact ⟨x, hx, by rw [← hpr, ← hxr]; rfl⟩
      have hdiff_le : cosetCount H' A' r - cosetCount H' A'' r ≤
          cosetCount H A' R - cosetCount H A'' R := by
        simp only [A', cosetCount_cons]
        have hmono : ∀ S : Finset G, (if ∃ x ∈ S, (x : G ⧸ H') = r then 1 else 0) ≤
            (if ∃ x ∈ S, (x : G ⧸ H) = R then 1 else 0) := by
          intro S
          split_ifs with h₁ h₂
          · exact le_rfl
          · exfalso; obtain ⟨x, hx, hxr⟩ := h₁; exact h₂ ⟨x, hx, by rw [← hpr, ← hxr]; rfl⟩
          · exact Nat.zero_le 1
          · exact le_rfl
        have := hmono (A₁ ∩ A₂)
        have := hmono (A₁ ∪ A₂)
        omega
      have ha1 : cosetCount H A'' R ≤ cosetCount H A' R := by
        simp only [A', cosetCount_cons]; omega
      have ha2 : cosetCount H A' R ≤ cosetCount H A'' R + 2 := by
        simp only [A', cosetCount_cons]; split_ifs <;> omega
      have hb1 : cosetCount H' A'' r ≤ cosetCount H' A' r := by
        simp only [A', cosetCount_cons]; omega
      have hb2 : cosetCount H' A' r ≤ cosetCount H' A'' r + 2 := by
        simp only [A', cosetCount_cons]; split_ifs <;> omega
      have hle2 := hle_cnt A''
      dsimp only [fH, fH']
      omega
    have hsum_le : ∑ r ∈ Finset.univ.filter (fun r => proj r = R), fH' r ≤
        ((Finset.univ.filter (fun r => proj r = R)).card : ℤ) * fH R := by
      calc ∑ r ∈ Finset.univ.filter (fun r => proj r = R), fH' r
          ≤ ∑ _r ∈ Finset.univ.filter (fun r => proj r = R), fH R := Finset.sum_le_sum hpt
        _ = ((Finset.univ.filter (fun r => proj r = R)).card : ℤ) * fH R := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg (Fintype.card H'))
    have hfc : (Fintype.card H' : ℤ) * ((Finset.univ.filter (fun r => proj r = R)).card : ℤ) =
        (Fintype.card H : ℤ) := by exact_mod_cast hfib_card R
    dsimp only [gap]
    linarith [show (Fintype.card H' : ℤ) * (((Finset.univ.filter (fun r => proj r = R)).card : ℤ) * fH R) =
      (Fintype.card H : ℤ) * fH R by rw [← mul_assoc, hfc]]
  -- Helper for coset b + H (used for both b₁ and b₂)
  have hcoset_gap : ∀ (c : G),
      (∀ x ∈ A₁ ∩ A₂, x - c ∉ H) →
      cosetCount H A'' (c : G ⧸ H) ≤ ℓ - 2 →
      (∃ x ∈ A₁ ∪ A₂, x - c ∈ H) →
      gap (c : G ⧸ H) =
        ((((subFinset H).image (c + ·)) \
          ((A₁.filter (fun x => x - c ∈ H) ∪ A₂.filter (fun x => x - c ∈ H)) + subFinset H')).card : ℤ) := by
    intro c hinter hcnt hunion
    have hmem_iff : ∀ (S : Finset G), (∃ x ∈ S, (x : G ⧸ H) = (c : G ⧸ H)) ↔ ∃ x ∈ S, x - c ∈ H := by
      intro S
      constructor
      · rintro ⟨x, hx, hxq⟩
        have h1 : -x + c ∈ H := (QuotientAddGroup.eq).mp hxq
        refine ⟨x, hx, ?_⟩
        have heq : x - c = -(-x + c) := by abel
        rw [heq]; exact H.neg_mem h1
      · rintro ⟨x, hx, hxc⟩
        refine ⟨x, hx, (QuotientAddGroup.eq).mpr ?_⟩
        have heq : -x + c = -(x - c) := by abel
        rw [heq]; exact H.neg_mem hxc
    have hno_inter : ¬ ∃ x ∈ A₁ ∩ A₂, (x : G ⧸ H) = (c : G ⧸ H) := by
      rw [hmem_iff]; rintro ⟨x, hx, hxc⟩; exact hinter x hx hxc
    have hyes_union : ∃ x ∈ A₁ ∪ A₂, (x : G ⧸ H) = (c : G ⧸ H) := (hmem_iff _).mpr hunion
    have hfH : fH (c : G ⧸ H) = 1 := by
      dsimp only [fH, A']
      rw [cosetCount_cons, cosetCount_cons]
      simp only [hno_inter, hyes_union, ↓reduceIte]
      omega
    have hfH' : ∀ r ∈ Finset.univ.filter (fun r : G ⧸ H' => proj r = (c : G ⧸ H)),
        fH' r = if ∃ x ∈ A₁.filter (fun x => x - c ∈ H) ∪ A₂.filter (fun x => x - c ∈ H),
          (x : G ⧸ H') = r then 1 else 0 := by
      intro r hr
      have hpr : proj r = (c : G ⧸ H) := (Finset.mem_filter.mp hr).2
      have hcnt_r : cosetCount H' A'' r ≤ ℓ - 2 := by
        refine le_trans ?_ hcnt
        unfold cosetCount
        apply List.countP_mono_left
        intro S _ hS
        simp only [decide_eq_true_eq] at hS ⊢
        obtain ⟨x, hx, hxr⟩ := hS
        exact ⟨x, hx, by rw [← hpr, ← hxr]; rfl⟩
      have hno_r : ¬ ∃ x ∈ A₁ ∩ A₂, (x : G ⧸ H') = r := by
        rintro ⟨x, hx, hxr⟩
        exact hno_inter ⟨x, hx, by rw [← hpr, ← hxr]; rfl⟩
      have hunion_iff : (∃ x ∈ A₁ ∪ A₂, (x : G ⧸ H') = r) ↔
          ∃ x ∈ A₁.filter (fun x => x - c ∈ H) ∪ A₂.filter (fun x => x - c ∈ H), (x : G ⧸ H') = r := by
        constructor
        · rintro ⟨x, hx, hxr⟩
          have hxc : x - c ∈ H := by
            have h1 : (x : G ⧸ H) = (c : G ⧸ H) := by rw [← hpr, ← hxr]; rfl
            have h2 : -x + c ∈ H := (QuotientAddGroup.eq).mp h1
            have heq : x - c = -(-x + c) := by abel
            rw [heq]; exact H.neg_mem h2
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact ⟨x, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx1, hxc⟩), hxr⟩
          · exact ⟨x, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx2, hxc⟩), hxr⟩
        · rintro ⟨x, hx, hxr⟩
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact ⟨x, Finset.mem_union_left _ (Finset.mem_filter.mp hx1).1, hxr⟩
          · exact ⟨x, Finset.mem_union_right _ (Finset.mem_filter.mp hx2).1, hxr⟩
      dsimp only [fH', A']
      rw [cosetCount_cons, cosetCount_cons]
      simp only [hno_r, hunion_iff, ↓reduceIte]
      split_ifs <;> omega
    let U := A₁.filter (fun x => x - c ∈ H) ∪ A₂.filter (fun x => x - c ∈ H)
    have hsum_r : ∑ r ∈ Finset.univ.filter (fun r : G ⧸ H' => proj r = (c : G ⧸ H)), fH' r =
        ((U.image (QuotientAddGroup.mk' H')).card : ℤ) := by
      rw [Finset.sum_congr rfl hfH']
      have hsub_img : U.image (QuotientAddGroup.mk' H') =
          (Finset.univ.filter (fun r : G ⧸ H' => proj r = (c : G ⧸ H))).filter
            (fun r => ∃ x ∈ U, (x : G ⧸ H') = r) := by
        ext r
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hxc : x - c ∈ H := by
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact (Finset.mem_filter.mp hx1).2
            · exact (Finset.mem_filter.mp hx2).2
          refine ⟨?_, x, hx, rfl⟩
          change (x : G ⧸ H) = (c : G ⧸ H)
          rw [QuotientAddGroup.eq]
          have heq : -x + c = -(x - c) := by abel
          rw [heq]; exact H.neg_mem hxc
        · rintro ⟨_, x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
      rw [hsub_img, Finset.card_filter]
      push_cast
      rfl
    have hU_sub : U + subFinset H' ⊆ (subFinset H).image (c + ·) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨x, hx, h', hh', rfl⟩
      rw [mem_subFinset] at hh'
      have hxc : x - c ∈ H := by
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact (Finset.mem_filter.mp hx1).2
        · exact (Finset.mem_filter.mp hx2).2
      refine Finset.mem_image.mpr ⟨(x - c) + h', mem_subFinset.mpr (H.add_mem hxc (hH' hh')), ?_⟩
      abel
    have hcard_sdiff : (((subFinset H).image (c + ·)) \ (U + subFinset H')).card =
        Fintype.card H - (U + subFinset H').card := by
      rw [Finset.card_sdiff_of_subset hU_sub, Finset.card_image_of_injective _ (add_right_injective c),
        card_subFinset]
    have hle_H : (U + subFinset H').card ≤ Fintype.card H := by
      have := Finset.card_le_card hU_sub
      rwa [Finset.card_image_of_injective _ (add_right_injective c), card_subFinset] at this
    dsimp only [gap]
    rw [hfH, mul_one, hsum_r, hcard_sdiff, Nat.cast_sub hle_H, card_add_subFinset]
    push_cast
    rfl
  rw [hLHS]
  by_cases hsame : (b₁ : G ⧸ H) = (b₂ : G ⧸ H)
  · have hXY : X' = Y' := by
      have hb12 : b₁ - b₂ ∈ H := by
        have h1 : -b₁ + b₂ ∈ H := (QuotientAddGroup.eq).mp hsame
        have heq : b₁ - b₂ = -(-b₁ + b₂) := by abel
        rw [heq]; exact H.neg_mem h1
      have hcos_eq : (subFinset H).image (b₁ + ·) = (subFinset H).image (b₂ + ·) := by
        ext z
        simp only [Finset.mem_image, mem_subFinset]
        constructor
        · rintro ⟨h, hh, rfl⟩
          exact ⟨(b₁ - b₂) + h, H.add_mem hb12 hh, by abel⟩
        · rintro ⟨h, hh, rfl⟩
          exact ⟨h - (b₁ - b₂), H.sub_mem hh hb12, by abel⟩
      have hfilt_eq : ∀ S : Finset G,
          S.filter (fun x => x - b₁ ∈ H) = S.filter (fun x => x - b₂ ∈ H) := by
        intro S; ext x; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx, h1⟩
          refine ⟨hx, ?_⟩
          have heq : x - b₂ = (x - b₁) + (b₁ - b₂) := by abel
          rw [heq]; exact H.add_mem h1 hb12
        · rintro ⟨hx, h2⟩
          refine ⟨hx, ?_⟩
          have heq : x - b₁ = (x - b₂) - (b₁ - b₂) := by abel
          rw [heq]; exact H.sub_mem h2 hb12
      simp only [X', Y', A11, A22, A12, A21, hcos_eq, hfilt_eq A₁, hfilt_eq A₂]
    rw [hXY, Finset.union_idempotent]
    have hg1 := hcoset_gap b₁ h1_inter h1_cnt h1_union
    rw [← hXY, ← hg1]
    exact Finset.single_le_sum (fun R _ => hgap_nonneg R) (Finset.mem_univ (b₁ : G ⧸ H))
  · have hg1 := hcoset_gap b₁ h1_inter h1_cnt h1_union
    have hg2 := hcoset_gap b₂ h2_inter h2_cnt h2_union
    have hsum2 : gap (b₁ : G ⧸ H) + gap (b₂ : G ⧸ H) ≤ ∑ R : G ⧸ H, gap R := by
      have hpair : ({(b₁ : G ⧸ H), (b₂ : G ⧸ H)} : Finset (G ⧸ H)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun R _ _ => hgap_nonneg R)
      rwa [Finset.sum_pair hsame] at this
    have hunion_le : ((X' ∪ Y').card : ℤ) ≤ (X'.card : ℤ) + (Y'.card : ℤ) := by
      exact_mod_cast Finset.card_union_le X' Y'
    linarith [hg1, hg2, hsum2, hunion_le]

/-- Quotient reduction for `sigmaPat` and `Xi` along `J ≤ K` with `J = stab (sigmaPat K μ A)`. -/
private lemma sigmaPat_quot {J K : AddSubgroup G} (hJK : J ≤ K)
    (μ : (G ⧸ K) → ℕ) (A : List (Finset G))
    (hJ : J = stab (sigmaPat K μ A)) :
    let φ := QuotientAddGroup.mk' J
    let Kφ : AddSubgroup (G ⧸ J) := K.map φ
    let Aφ : List (Finset (G ⧸ J)) := A.map (fun S => S.image φ)
    ∃ μφ : ((G ⧸ J) ⧸ Kφ) → ℕ,
      (∑ Q, μφ Q) = (∑ Q, μ Q) ∧
      sigmaPat Kφ μφ Aφ = (sigmaPat K μ A).image φ ∧
      (sigmaPat K μ A).card = Fintype.card J * (sigmaPat Kφ μφ Aφ).card ∧
      Fintype.card J * Fintype.card Kφ = Fintype.card K ∧
      stab (sigmaPat Kφ μφ Aφ) = ⊥ ∧
      Xi Kφ (∑ Q, μ Q) Aφ = Xi K (∑ Q, μ Q) A ∧
      Xi ⊥ (∑ Q, μ Q) Aφ = Xi J (∑ Q, μ Q) A := by
  intro φ Kφ Aφ
  let toK : (G ⧸ J) →+ (G ⧸ K) := QuotientAddGroup.map J K (AddMonoidHom.id G) hJK
  have hKφ_le_ker : Kφ ≤ toK.ker := by
    rintro y ⟨x, hxK, rfl⟩
    rw [AddMonoidHom.mem_ker]
    change (x : G ⧸ K) = 0
    exact (QuotientAddGroup.eq_zero_iff x).mpr hxK
  let toFun : (G ⧸ J) ⧸ Kφ →+ G ⧸ K := QuotientAddGroup.lift Kφ toK hKφ_le_ker
  have hK_le_ker : K ≤ ((QuotientAddGroup.mk' Kφ).comp φ).ker := by
    intro x hxK
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
    change (φ x : (G ⧸ J) ⧸ Kφ) = 0
    exact (QuotientAddGroup.eq_zero_iff (φ x)).mpr ⟨x, hxK, rfl⟩
  let invFun : G ⧸ K →+ (G ⧸ J) ⧸ Kφ := QuotientAddGroup.lift K ((QuotientAddGroup.mk' Kφ).comp φ) hK_le_ker
  let e : (G ⧸ J) ⧸ Kφ ≃ G ⧸ K := {
    toFun := toFun
    invFun := invFun
    left_inv := fun q => by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective Kφ q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective J y
      rfl
    right_inv := fun q => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
      rfl
  }
  have he_mk : ∀ x : G, e ((φ x : (G ⧸ J) ⧸ Kφ)) = (x : G ⧸ K) := fun _ => rfl
  let μφ : ((G ⧸ J) ⧸ Kφ) → ℕ := fun Q => μ (e Q)
  have hsum_μ : (∑ Q, μφ Q) = ∑ Q, μ Q := Equiv.sum_comp e μ
  have hsig : sigmaPat Kφ μφ Aφ = (sigmaPat K μ A).image φ := by
    ext y
    simp only [mem_sigmaPat, Finset.mem_image]
    constructor
    · rintro ⟨I, b, hcard, hmem, hμ, rfl⟩
      let idxEq : Fin Aφ.length ≃ Fin A.length := finCongr (by simp [Aφ])
      have hchoose : ∀ i : Fin Aφ.length, i ∈ I → ∃ a : G, a ∈ A[idxEq i] ∧ φ a = b i := by
        intro i hi
        have hm : b i ∈ Aφ[i] := hmem i hi
        have hget : Aφ[i] = (A[idxEq i]).image φ := by simp [Aφ, idxEq]
        rw [hget] at hm
        exact Finset.mem_image.mp hm
      let a : Fin A.length → G := fun j =>
        if hj : idxEq.symm j ∈ I then (hchoose (idxEq.symm j) hj).choose else 0
      refine ⟨∑ j ∈ I.map idxEq.toEmbedding, a j, ?_, ?_⟩
      · refine ⟨I.map idxEq.toEmbedding, a, ?_, ?_, ?_, rfl⟩
        · rw [Finset.card_map, hcard, hsum_μ]
        · intro j hj
          rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
          simp only [Equiv.toEmbedding_apply, a, Equiv.symm_apply_apply, hi, ↓reduceDIte]
          exact (hchoose i hi).choose_spec.1
        · intro Q
          rw [Finset.filter_map, Finset.card_map]
          have hflt : I.filter ((fun j => (a j : G ⧸ K) = Q) ∘ idxEq.toEmbedding) =
              I.filter (fun i => (b i : (G ⧸ J) ⧸ Kφ) = e.symm Q) := by
            ext i
            simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨hi, hq⟩
              refine ⟨hi, ?_⟩
              simp only [a, Equiv.symm_apply_apply, hi, ↓reduceDIte] at hq
              have hφa : φ (hchoose i hi).choose = b i := (hchoose i hi).choose_spec.2
              apply e.injective
              rw [Equiv.apply_symm_apply, ← hφa, he_mk]
              exact hq
            · rintro ⟨hi, hq⟩
              refine ⟨hi, ?_⟩
              simp only [a, Equiv.symm_apply_apply, hi, ↓reduceDIte]
              have hφa : φ (hchoose i hi).choose = b i := (hchoose i hi).choose_spec.2
              rw [← he_mk, hφa, hq, Equiv.apply_symm_apply]
          rw [hflt, hμ (e.symm Q)]
          simp [μφ]
      · rw [map_sum, Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Equiv.toEmbedding_apply, a, Equiv.symm_apply_apply, hi, ↓reduceDIte]
        exact (hchoose i hi).choose_spec.2
    · rintro ⟨g, ⟨I, b, hcard, hmem, hμ, rfl⟩, rfl⟩
      let idxEq : Fin A.length ≃ Fin Aφ.length := finCongr (by simp [Aφ])
      refine ⟨I.map idxEq.toEmbedding, fun j => φ (b (idxEq.symm j)), ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_map, hcard, hsum_μ]
      · intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        have hget : Aφ[idxEq i] = (A[i]).image φ := by simp [Aφ, idxEq]
        rw [hget]
        exact Finset.mem_image_of_mem φ (hmem i hi)
      · intro Q
        rw [Finset.filter_map, Finset.card_map]
        have hflt : I.filter ((fun j => ((φ (b (idxEq.symm j)) : (G ⧸ J) ⧸ Kφ) = Q)) ∘ idxEq.toEmbedding) =
            I.filter (fun i => (b i : G ⧸ K) = e Q) := by
          ext i
          simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
          constructor
          · rintro ⟨hi, hq⟩; exact ⟨hi, by rw [← he_mk, hq]⟩
          · rintro ⟨hi, hq⟩; exact ⟨hi, e.injective (by rw [he_mk]; exact hq)⟩
        rw [hflt, hμ (e Q)]
      · rw [Finset.sum_map, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp
  have hcard_sig : (sigmaPat K μ A).card = Fintype.card J * (sigmaPat Kφ μφ Aφ).card := by
    rw [hsig]
    exact card_eq_card_mul_image_quot hJ.le
  have hcard_K : Fintype.card J * Fintype.card Kφ = Fintype.card K := by
    have hJ_per : J ≤ stab (subFinset K) := by
      intro j hj
      rw [mem_stab_iff]
      intro x hx
      rw [mem_subFinset] at hx ⊢
      exact K.add_mem (hJK hj) hx
    have h1 := card_eq_card_mul_image_quot hJ_per
    rw [card_subFinset] at h1
    have himg : (subFinset K).image φ = subFinset Kφ := by
      ext y
      simp only [Finset.mem_image, mem_subFinset, Kφ, AddSubgroup.mem_map]
    rw [himg, card_subFinset] at h1
    exact h1.symm
  have hstab_bot : stab (sigmaPat Kφ μφ Aφ) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective J y
    rw [AddSubgroup.mem_bot]
    refine (QuotientAddGroup.eq_zero_iff g).mpr ?_
    rw [hJ, mem_stab_iff]
    intro s hs
    have hgs_img : φ (g + s) ∈ (sigmaPat K μ A).image φ := by
      rw [map_add, ← hsig]
      exact (mem_stab_iff.mp hy) (φ s) (hsig.symm ▸ Finset.mem_image_of_mem φ hs)
    rcases Finset.mem_image.mp hgs_img with ⟨t, ht, hqt⟩
    have hdiff : -t + (g + s) ∈ J := (QuotientAddGroup.eq).mp hqt
    have heq : g + s = (-t + (g + s)) + t := by abel
    rw [heq]
    exact (mem_stab_iff.mp (hJ.le hdiff)) t ht
  have hXiK : Xi Kφ (∑ Q, μ Q) Aφ = Xi K (∑ Q, μ Q) A := by
    unfold Xi
    refine Fintype.sum_equiv e _ _ (fun Q => ?_)
    congr 1
    unfold cosetCount
    rw [List.countP_map]
    congr 1
    ext S
    simp only [Function.comp_apply, decide_eq_decide]
    constructor
    · rintro ⟨y, hy, hyq⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [← he_mk, hyq]⟩
    · rintro ⟨x, hx, hxq⟩
      exact ⟨φ x, Finset.mem_image_of_mem φ hx, e.injective (by rw [he_mk]; exact hxq)⟩
  have hXiJ : Xi ⊥ (∑ Q, μ Q) Aφ = Xi J (∑ Q, μ Q) A := by
    let e0 : (G ⧸ J) ⧸ (⊥ : AddSubgroup (G ⧸ J)) ≃ G ⧸ J := {
      toFun := QuotientAddGroup.lift (⊥ : AddSubgroup (G ⧸ J)) (AddMonoidHom.id (G ⧸ J)) (by intro x hx; simpa using hx)
      invFun := QuotientAddGroup.mk' ⊥
      left_inv := fun q => by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (⊥ : AddSubgroup (G ⧸ J)) q
        rfl
      right_inv := fun _ => rfl
    }
    unfold Xi
    refine Fintype.sum_equiv e0 _ _ (fun Q => ?_)
    congr 1
    unfold cosetCount
    rw [List.countP_map]
    congr 1
    ext S
    simp only [Function.comp_apply, decide_eq_decide]
    obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk'_surjective (⊥ : AddSubgroup (G ⧸ J)) Q
    have he0 : e0 (QuotientAddGroup.mk' ⊥ y₀) = y₀ := rfl
    rw [he0]
    constructor
    · rintro ⟨y, hy, hyq⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have h1 : -(φ x) + y₀ = 0 := AddSubgroup.mem_bot.mp ((QuotientAddGroup.eq).mp hyq)
      have h2 : φ x = y₀ := by
        have := congrArg (φ x + ·) h1
        simpa [add_neg_cancel_left] using this.symm
      exact ⟨x, hx, h2⟩
    · rintro ⟨x, hx, hxq⟩
      exact ⟨φ x, Finset.mem_image_of_mem φ hx, congrArg (QuotientAddGroup.mk' ⊥) hxq⟩
  exact ⟨μφ, hsum_μ, hsig, hcard_sig, hcard_K, hstab_bot, hXiK, hXiJ⟩

/-- The DGM bound statement for a given `(G, K, μ, A)`. -/
private def DGMBound (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ) (A : List (Finset G)) : Prop :=
  let ℓ := ∑ Q : G ⧸ K, μ Q
  let S := sigmaPat K μ A
  let J := stab S
  S.Nonempty →
    (S.card : ℤ) ≥
      (Fintype.card J : ℤ) * ((Xi J ℓ A : ℤ) - (ℓ : ℤ) + 1) -
      (Fintype.card K : ℤ) * ((Xi K ℓ A : ℤ) - (ℓ : ℤ))

/-- Base case `ℓ = 0` of Theorem 3.1. -/
private lemma dgm_ell_zero (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ) (A : List (Finset G))
    (h0 : (∑ Q : G ⧸ K, μ Q) = 0) : DGMBound G K μ A := by
  intro hne
  have hμ0 : ∀ Q : G ⧸ K, μ Q = 0 := fun Q =>
    Nat.eq_zero_of_le_zero (h0 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q))
  have hXi0 : ∀ H : AddSubgroup G, Xi H 0 A = 0 := by
    intro H; unfold Xi; simp
  have hpos : 1 ≤ (sigmaPat K μ A).card := Finset.one_le_card.mpr hne
  have hS : sigmaPat K μ A = {0} := by
    ext g
    simp only [mem_sigmaPat, Finset.mem_singleton]
    constructor
    · rintro ⟨I, b, hcard, _, _, rfl⟩
      rw [h0, Finset.card_eq_zero] at hcard
      subst hcard
      simp
    · rintro rfl
      exact ⟨∅, fun _ => 0, by simp [h0], by simp, fun Q => by simp [hμ0 Q], by simp⟩
  have hJ : stab (sigmaPat K μ A) = ⊥ := by
    rw [hS, eq_bot_iff]
    intro g hg
    have hmem := (mem_stab_iff.mp hg) 0 (Finset.mem_singleton_self 0)
    rw [Finset.mem_singleton, add_zero] at hmem
    exact AddSubgroup.mem_bot.mpr hmem
  rw [h0, hXi0, hXi0, hJ, hS]
  simp

/-- Base case `ℓ = 1` of Theorem 3.1 (when `stab (sigmaPat K μ A) = ⊥`). -/
private lemma dgm_ell_one (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ) (A : List (Finset G))
    (h1 : (∑ Q : G ⧸ K, μ Q) = 1) (hJ : stab (sigmaPat K μ A) = ⊥) :
    DGMBound G K μ A := by
  intro hne
  obtain ⟨g₀, hg₀⟩ := hne
  obtain ⟨I₀, b₀, hI₀_card, hI₀_mem, hI₀_μ, rfl⟩ := mem_sigmaPat.mp hg₀
  rw [h1] at hI₀_card
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hI₀_card
  let Q₀ : G ⧸ K := (b₀ i₀ : G ⧸ K)
  have hμQ₀ : μ Q₀ = 1 := by
    have := hI₀_μ Q₀
    rw [hi₀, Finset.filter_singleton] at this
    simp [Q₀] at this
    exact this.symm
  have hμ_ne : ∀ Q : G ⧸ K, Q ≠ Q₀ → μ Q = 0 := by
    intro Q hneQ
    have hsum : μ Q + μ Q₀ ≤ ∑ R : G ⧸ K, μ R := by
      have hpair : ({Q, Q₀} : Finset (G ⧸ K)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := μ) hpair (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair hneQ] at this
    omega
  -- Union of all sets in A
  let U : Finset G := Finset.univ.filter (fun x : G => ∃ S ∈ A, x ∈ S)
  have hS_eq : sigmaPat K μ A = U.filter (fun x : G => (x : G ⧸ K) = Q₀) := by
    ext x
    simp only [mem_sigmaPat, Finset.mem_filter, Finset.mem_univ, true_and, U]
    constructor
    · rintro ⟨I, b, hIc, hIm, hIμ, rfl⟩
      rw [h1] at hIc
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hIc
      simp only [Finset.sum_singleton]
      have hmem : b i ∈ A[i] := hIm i (Finset.mem_singleton_self i)
      have hq : (b i : G ⧸ K) = Q₀ := by
        by_contra hneq
        have h0 := hμ_ne (b i : G ⧸ K) hneq
        have := hIμ (b i : G ⧸ K)
        simp [h0] at this
      exact ⟨⟨A[i], List.getElem_mem _, hmem⟩, hq⟩
    · rintro ⟨⟨S, hSA, hxS⟩, hxq⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hSA
      let idx : Fin A.length := ⟨i, hi⟩
      refine ⟨{idx}, fun _ => x, by simp [h1], ?_, ?_, by simp⟩
      · intro j hj; rw [Finset.mem_singleton.mp hj]; exact hxS
      · intro Q
        by_cases hQ : Q = Q₀
        · subst hQ; simp [hxq, hμQ₀]
        · have hneq : ¬ (x : G ⧸ K) = Q := by rw [hxq]; exact Ne.symm hQ
          simp [hneq, hμ_ne Q hQ]
  have hXi_bot : Xi ⊥ 1 A = U.card := by
    let e0 : G ⧸ (⊥ : AddSubgroup G) ≃ G := {
      toFun := QuotientAddGroup.lift (⊥ : AddSubgroup G) (AddMonoidHom.id G) (by intro x hx; simpa using hx)
      invFun := QuotientAddGroup.mk' ⊥
      left_inv := fun q => by obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective ⊥ q; rfl
      right_inv := fun _ => rfl
    }
    unfold Xi
    have hsum : ∑ Q : G ⧸ (⊥ : AddSubgroup G), min 1 (cosetCount ⊥ A Q) =
        ∑ x : G, if x ∈ U then 1 else 0 := by
      refine Fintype.sum_equiv e0 _ _ (fun Q => ?_)
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (⊥ : AddSubgroup G) Q
      have he0 : e0 (QuotientAddGroup.mk' ⊥ x) = x := rfl
      rw [he0]
      have hiff : 0 < cosetCount ⊥ A (QuotientAddGroup.mk' ⊥ x) ↔ x ∈ U := by
        unfold cosetCount
        rw [List.countP_pos_iff]
        simp only [decide_eq_true_eq, U, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨S, hSA, y, hyS, hyx⟩
          have h1 : -y + x = 0 := AddSubgroup.mem_bot.mp ((QuotientAddGroup.eq).mp hyx)
          have h2 : x = y := by have := congrArg (y + ·) h1; simpa [add_neg_cancel_left] using this
          exact ⟨S, hSA, h2 ▸ hyS⟩
        · rintro ⟨S, hSA, hxS⟩
          exact ⟨S, hSA, x, hxS, rfl⟩
      by_cases hxU : x ∈ U
      · have hpos := hiff.mpr hxU
        change min 1 (cosetCount ⊥ A (QuotientAddGroup.mk' ⊥ x)) = if x ∈ U then 1 else 0
        simp only [hxU, ↓reduceIte]; omega
      · have hzero : cosetCount ⊥ A (QuotientAddGroup.mk' ⊥ x) = 0 := by
          by_contra hne0; exact hxU (hiff.mp (Nat.pos_of_ne_zero hne0))
        change min 1 (cosetCount ⊥ A (QuotientAddGroup.mk' ⊥ x)) = if x ∈ U then 1 else 0
        simp only [hxU, ↓reduceIte, hzero]; rfl
    rw [hsum, ← Finset.card_filter]
    congr 1; ext x; simp
  have hXiK_ge : Fintype.card K * (Xi K 1 A - 1) ≥ (U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀)).card := by
    have hXiK_eq : Xi K 1 A = (U.image (QuotientAddGroup.mk' K)).card := by
      unfold Xi
      have hsum : ∑ Q : G ⧸ K, min 1 (cosetCount K A Q) =
          ∑ Q : G ⧸ K, if Q ∈ U.image (QuotientAddGroup.mk' K) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro Q _
        have hiff : 0 < cosetCount K A Q ↔ Q ∈ U.image (QuotientAddGroup.mk' K) := by
          unfold cosetCount
          rw [List.countP_pos_iff]
          simp only [decide_eq_true_eq, Finset.mem_image, U, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨S, hSA, x, hxS, hxq⟩; exact ⟨x, ⟨S, hSA, hxS⟩, hxq⟩
          · rintro ⟨x, ⟨S, hSA, hxS⟩, rfl⟩; exact ⟨S, hSA, x, hxS, rfl⟩
        by_cases hQ : Q ∈ U.image (QuotientAddGroup.mk' K)
        · have hpos := hiff.mpr hQ; simp only [hQ, ↓reduceIte]; omega
        · have h0 : cosetCount K A Q = 0 := by by_contra h; exact hQ (hiff.mp (Nat.pos_of_ne_zero h))
          simp only [hQ, ↓reduceIte, h0]; rfl
      rw [hsum, ← Finset.card_filter]
      congr 1; ext Q; simp
    have hQ₀_mem : Q₀ ∈ U.image (QuotientAddGroup.mk' K) := by
      have h0 : b₀ i₀ ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨A[i₀], List.getElem_mem _, hI₀_mem i₀ (hi₀.symm ▸ Finset.mem_singleton_self i₀)⟩
      exact Finset.mem_image_of_mem _ h0
    have hU_sub : U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀) ⊆
        (U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀)) + subFinset K := by
      intro x hx
      exact Finset.mem_add.mpr ⟨x, hx, 0, mem_subFinset.mpr K.zero_mem, add_zero x⟩
    have hle1 : (U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀)).card ≤
        Fintype.card K * ((U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀)).image (QuotientAddGroup.mk' K)).card := by
      rw [← card_add_subFinset]
      exact Finset.card_le_card hU_sub
    have himg_sub : (U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀)).image (QuotientAddGroup.mk' K) ⊆
        (U.image (QuotientAddGroup.mk' K)).erase Q₀ := by
      intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨x, hx, rfl⟩
      obtain ⟨hxU, hxne⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_image_of_mem _ hxU⟩
    have hcard_le : ((U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀)).image (QuotientAddGroup.mk' K)).card ≤
        Xi K 1 A - 1 := by
      rw [hXiK_eq, ← Finset.card_erase_of_mem hQ₀_mem]
      exact Finset.card_le_card himg_sub
    exact le_trans hle1 (Nat.mul_le_mul_left _ hcard_le)
  have hU_split : U.card = (U.filter (fun x : G => (x : G ⧸ K) = Q₀)).card +
      (U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext x; by_cases h : (x : G ⧸ K) = Q₀ <;> simp [h]
  have hXiK_pos : 1 ≤ Xi K 1 A := by
    have h0 : 0 < cosetCount K A Q₀ := by
      unfold cosetCount
      rw [List.countP_pos_iff]
      refine ⟨A[i₀], List.getElem_mem _, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨b₀ i₀, hI₀_mem i₀ (hi₀.symm ▸ Finset.mem_singleton_self i₀), rfl⟩
    have hle : min 1 (cosetCount K A Q₀) ≤ Xi K 1 A := by
      unfold Xi
      exact Finset.single_le_sum (f := fun Q => min 1 (cosetCount K A Q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q₀)
    omega
  rw [h1, hJ, hXi_bot, hS_eq]
  simp only [Fintype.card_unique, Nat.cast_one, one_mul]
  have hcast_ge : ((U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀)).card : ℤ) ≤
      (Fintype.card K : ℤ) * ((Xi K 1 A : ℤ) - 1) := by
    have h1' : ((U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀)).card : ℤ) ≤
        ((Fintype.card K * (Xi K 1 A - 1) : ℕ) : ℤ) := by exact_mod_cast hXiK_ge
    rw [Nat.cast_mul, Nat.cast_sub hXiK_pos] at h1'
    simpa using h1'
  have hU_z : (U.card : ℤ) = ((U.filter (fun x : G => (x : G ⧸ K) = Q₀)).card : ℤ) +
      ((U.filter (fun x : G => (x : G ⧸ K) ≠ Q₀)).card : ℤ) := by exact_mod_cast hU_split
  linarith

/-- Kneser's theorem for two nonempty sets, deduced directly from `DGMBound` for `[X, Y]`. -/
private lemma kneser_two_of_dgm {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hdgm : DGMBound G ⊤ (fun _ => 2) [X, Y]) :
    let L := stab (X + Y)
    ((X + Y).card : ℤ) ≥ ((X + subFinset L).card : ℤ) + ((Y + subFinset L).card : ℤ) -
      (Fintype.card L : ℤ) := by
  intro L
  have : Subsingleton (G ⧸ (⊤ : AddSubgroup G)) := QuotientAddGroup.subsingleton_quotient_top
  have : Unique (G ⧸ (⊤ : AddSubgroup G)) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  have hsum_top : (∑ _Q : G ⧸ (⊤ : AddSubgroup G), (2 : ℕ)) = 2 := by simp
  have hsig : sigmaPat ⊤ (fun _ => 2) [X, Y] = X + Y := by
    ext g
    simp only [mem_sigmaPat, Finset.mem_add]
    constructor
    · rintro ⟨I, b, hIc, hIm, _, rfl⟩
      rw [hsum_top] at hIc
      have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hIc)
      subst hIuniv
      refine ⟨b 0, hIm 0 (Finset.mem_univ 0), b 1, hIm 1 (Finset.mem_univ 1), ?_⟩
      change b 0 + b 1 = ∑ i : Fin 2, b i
      rw [Fin.sum_univ_two]
    · rintro ⟨x, hx, y, hy, rfl⟩
      let b : Fin ([X, Y].length) → G := fun i => if i.val = 0 then x else y
      refine ⟨Finset.univ, b, by simp, ?_, ?_, ?_⟩
      · intro i _; fin_cases i <;> simpa [b]
      · intro Q
        have hq : ∀ i : Fin ([X, Y].length), ((b i : G) : G ⧸ (⊤ : AddSubgroup G)) = Q :=
          fun _ => Subsingleton.elim _ _
        simp [hq]
      · change (∑ i : Fin 2, b i) = x + y
        rw [Fin.sum_univ_two]
        simp [b]
  have hXi_top : Xi ⊤ 2 [X, Y] = 2 := by
    unfold Xi
    rw [Fintype.sum_unique]
    have hc : ∀ q : G ⧸ (⊤ : AddSubgroup G), cosetCount ⊤ [X, Y] q = 2 := by
      intro q
      rw [cosetCount_cons, cosetCount_cons]
      obtain ⟨x, hx⟩ := hX
      obtain ⟨y, hy⟩ := hY
      have h1 : ∃ z : G, z ∈ X ∧ (z : G ⧸ (⊤ : AddSubgroup G)) = q := ⟨x, hx, Subsingleton.elim _ _⟩
      have h2 : ∃ z : G, z ∈ Y ∧ (z : G ⧸ (⊤ : AddSubgroup G)) = q := ⟨y, hy, Subsingleton.elim _ _⟩
      simp [h1, h2, cosetCount]
    rw [hc]; rfl
  have hXi_L : Xi L 2 [X, Y] = (X.image (QuotientAddGroup.mk' L)).card + (Y.image (QuotientAddGroup.mk' L)).card := by
    unfold Xi
    have hsum : ∑ Q : G ⧸ L, min 2 (cosetCount L [X, Y] Q) =
        (∑ Q : G ⧸ L, if Q ∈ X.image (QuotientAddGroup.mk' L) then 1 else 0) +
        (∑ Q : G ⧸ L, if Q ∈ Y.image (QuotientAddGroup.mk' L) then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro Q _
      rw [cosetCount_cons, cosetCount_cons]
      have h0 : cosetCount L [] Q = 0 := rfl
      rw [h0, add_zero]
      have hiff : ∀ S : Finset G, (∃ x : G, x ∈ S ∧ (x : G ⧸ L) = Q) ↔ Q ∈ S.image (QuotientAddGroup.mk' L) := by
        intro S; simp [Finset.mem_image]
      simp_rw [hiff]
      by_cases hx : Q ∈ X.image (QuotientAddGroup.mk' L) <;>
        by_cases hy : Q ∈ Y.image (QuotientAddGroup.mk' L) <;> simp only [hx, hy, ↓reduceIte] <;> omega
    rw [hsum, ← Finset.card_filter, ← Finset.card_filter]
    congr 1 <;> (congr 1; ext Q; simp)
  have hne : (sigmaPat ⊤ (fun _ => 2) [X, Y]).Nonempty := by
    rw [hsig]; exact hX.add hY
  have hbound := hdgm hne
  dsimp only at hbound
  rw [hsum_top, hsig, hXi_top, hXi_L] at hbound
  rw [card_add_subFinset X L, card_add_subFinset Y L]
  push_cast at hbound ⊢
  linarith

/-- Adding `H'` to every set in `A` adds `H'` to `Σ^ν(A)` when `ν` has positive weight and `H' ≤ H`. -/
private lemma sigmaPat_add_subFinset {H H' : AddSubgroup G} (hH' : H' ≤ H)
    (ν : (G ⧸ H) → ℕ) (A : List (Finset G)) (hpos : 1 ≤ ∑ Q : G ⧸ H, ν Q) :
    sigmaPat H ν (A.map (· + subFinset H')) = sigmaPat H ν A + subFinset H' := by
  let A' := A.map (· + subFinset H')
  let idxEq : Fin A'.length ≃ Fin A.length := finCongr (by simp [A'])
  ext g
  simp only [mem_sigmaPat, Finset.mem_add, mem_subFinset]
  constructor
  · rintro ⟨I, b, hcard, hmem, hν, rfl⟩
    have hsplit : ∀ i : Fin A'.length, i ∈ I → ∃ a h : G, a ∈ A[idxEq i] ∧ h ∈ H' ∧ b i = a + h := by
      intro i hi
      have hm : b i ∈ A'[i] := hmem i hi
      have hget : A'[i] = A[idxEq i] + subFinset H' := by simp [A', idxEq]
      rw [hget] at hm
      rcases Finset.mem_add.mp hm with ⟨a, ha, h, hh, heq⟩
      exact ⟨a, h, ha, mem_subFinset.mp hh, heq.symm⟩
    let a : Fin A.length → G := fun j =>
      if hj : idxEq.symm j ∈ I then (hsplit (idxEq.symm j) hj).choose else 0
    let h : Fin A'.length → G := fun i =>
      if hi : i ∈ I then (hsplit i hi).choose_spec.choose else 0
    have hsum_h : ∑ i ∈ I, h i ∈ H' := by
      apply H'.sum_mem
      intro i hi
      simp only [h, hi, ↓reduceDIte]
      exact (hsplit i hi).choose_spec.choose_spec.2.1
    refine ⟨∑ j ∈ I.map idxEq.toEmbedding, a j, ?_, ∑ i ∈ I, h i, hsum_h, ?_⟩
    · refine ⟨I.map idxEq.toEmbedding, a, by rw [Finset.card_map, hcard], ?_, ?_, rfl⟩
      · intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        simp only [Equiv.toEmbedding_apply, a, Equiv.symm_apply_apply, hi, ↓reduceDIte]
        exact (hsplit i hi).choose_spec.choose_spec.1
      · intro Q
        rw [Finset.filter_map, Finset.card_map]
        have hflt : I.filter ((fun j => (a j : G ⧸ H) = Q) ∘ idxEq.toEmbedding) =
            I.filter (fun i => (b i : G ⧸ H) = Q) := by
          ext i
          simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨hi, hq⟩
            refine ⟨hi, ?_⟩
            simp only [a, Equiv.symm_apply_apply, hi, ↓reduceDIte] at hq
            have hbi := (hsplit i hi).choose_spec.choose_spec.2.2
            have hhi := (hsplit i hi).choose_spec.choose_spec.2.1
            have hsame : (b i : G ⧸ H) = ((hsplit i hi).choose : G ⧸ H) := by
              rw [QuotientAddGroup.eq]
              have heq : -(b i) + (hsplit i hi).choose = -(hsplit i hi).choose_spec.choose := by
                have := congrArg (fun z => -z + (hsplit i hi).choose) hbi
                simpa [neg_add_rev] using this
              rw [heq]; exact H.neg_mem (hH' hhi)
            exact hsame.trans hq
          · rintro ⟨hi, hq⟩
            refine ⟨hi, ?_⟩
            simp only [a, Equiv.symm_apply_apply, hi, ↓reduceDIte]
            have hbi := (hsplit i hi).choose_spec.choose_spec.2.2
            have hhi := (hsplit i hi).choose_spec.choose_spec.2.1
            have hsame : ((hsplit i hi).choose : G ⧸ H) = (b i : G ⧸ H) := by
              rw [QuotientAddGroup.eq]
              have heq : -((hsplit i hi).choose) + b i = (hsplit i hi).choose_spec.choose := by
                have := congrArg (fun z => -((hsplit i hi).choose) + z) hbi
                simpa [neg_add_cancel_left] using this
              rw [heq]; exact hH' hhi
            exact hsame.trans hq
        rw [hflt, hν Q]
    · rw [Finset.sum_map, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Equiv.toEmbedding_apply, a, h, Equiv.symm_apply_apply, hi, ↓reduceDIte]
      exact ((hsplit i hi).choose_spec.choose_spec.2.2).symm
  · rintro ⟨s, ⟨I, a, hcard, hmem, hν, rfl⟩, h₀, hh₀, rfl⟩
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hIne
    let b : Fin A'.length → G := fun j =>
      if idxEq j = i₀ then a i₀ + h₀ else a (idxEq j)
    refine ⟨I.map idxEq.symm.toEmbedding, b, by rw [Finset.card_map, hcard], ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      simp only [Equiv.toEmbedding_apply, b, Equiv.apply_symm_apply]
      have hget : A'[idxEq.symm i] = A[i] + subFinset H' := by simp [A', idxEq]
      rw [hget]
      split_ifs with heq
      · subst heq; exact Finset.add_mem_add (hmem i hi) (mem_subFinset.mpr hh₀)
      · exact Finset.mem_add.mpr ⟨a i, hmem i hi, 0, mem_subFinset.mpr H'.zero_mem, add_zero (a i)⟩
    · intro Q
      rw [Finset.filter_map, Finset.card_map]
      have hflt : I.filter ((fun j => (b j : G ⧸ H) = Q) ∘ idxEq.symm.toEmbedding) =
          I.filter (fun i => (a i : G ⧸ H) = Q) := by
        ext i
        simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply, b, Equiv.apply_symm_apply]
        split_ifs with heq
        · subst heq
          have hsame : ((a i + h₀ : G) : G ⧸ H) = (a i : G ⧸ H) := by
            rw [QuotientAddGroup.eq]
            have : -(a i + h₀) + a i = -h₀ := by abel
            rw [this]; exact H.neg_mem (hH' hh₀)
          rw [hsame]
        · rfl
      rw [hflt, hν Q]
    · rw [Finset.sum_map]
      have hsum : ∑ i ∈ I, b (idxEq.symm i) = (∑ i ∈ I, a i) + h₀ := by
        have h1 : ∀ i ∈ I, b (idxEq.symm i) = a i + (if i = i₀ then h₀ else 0) := by
          intro i _; simp only [b, Equiv.apply_symm_apply]; split_ifs with h <;> simp [h]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' I i₀, if_pos hi₀]
      exact hsum

/-- Adding `subFinset H'` to every set in `A` preserves `Xi L k A` whenever `H' ≤ L`. -/
private lemma Xi_add_subFinset {H' L : AddSubgroup G} (hH' : H' ≤ L)
    (k : ℕ) (A : List (Finset G)) :
    Xi L k (A.map (· + subFinset H')) = Xi L k A := by
  unfold Xi
  apply Finset.sum_congr rfl
  intro Q _
  congr 1
  unfold cosetCount
  rw [List.countP_map]
  congr 1
  ext S
  simp only [Function.comp_apply, decide_eq_decide]
  constructor
  · rintro ⟨x, hx, hxq⟩
    rcases Finset.mem_add.mp hx with ⟨a, ha, h, hh, rfl⟩
    rw [mem_subFinset] at hh
    refine ⟨a, ha, ?_⟩
    have hsame : (a : G ⧸ L) = ((a + h : G) : G ⧸ L) := by
      rw [QuotientAddGroup.eq]
      have : -a + (a + h) = h := by abel
      rw [this]; exact hH' hh
    exact hsame.trans hxq
  · rintro ⟨a, ha, haq⟩
    exact ⟨a, Finset.mem_add.mpr ⟨a, ha, 0, mem_subFinset.mpr H'.zero_mem, add_zero a⟩, haq⟩

private lemma subFinset_add_self (H : AddSubgroup G) :
    subFinset H + subFinset H = subFinset H := by
  ext x; simp only [Finset.mem_add, mem_subFinset]
  exact ⟨by rintro ⟨a, ha, b, hb, rfl⟩; exact H.add_mem ha hb,
    fun hx => ⟨x, hx, 0, H.zero_mem, add_zero x⟩⟩

private lemma sigmaPat_top_two (X Y : Finset G) :
    sigmaPat (⊤ : AddSubgroup G) (fun _ => 2) [X, Y] = X + Y := by
  have : Subsingleton (G ⧸ (⊤ : AddSubgroup G)) := QuotientAddGroup.subsingleton_quotient_top
  have : Unique (G ⧸ (⊤ : AddSubgroup G)) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  ext g; simp only [mem_sigmaPat, Finset.mem_add]
  constructor
  · rintro ⟨I, b, hIc, hIm, _, rfl⟩
    have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hIc)
    subst hIuniv
    refine ⟨b 0, hIm 0 (Finset.mem_univ 0), b 1, hIm 1 (Finset.mem_univ 1), ?_⟩
    change b 0 + b 1 = ∑ i : Fin 2, b i; rw [Fin.sum_univ_two]
  · rintro ⟨x, hx, y, hy, rfl⟩
    let b : Fin ([X, Y].length) → G := fun i => if i.val = 0 then x else y
    refine ⟨Finset.univ, b, by simp, fun i _ => by fin_cases i <;> simpa [b], fun Q => ?_, ?_⟩
    · have hq : ∀ i : Fin ([X, Y].length), ((b i : G) : G ⧸ (⊤ : AddSubgroup G)) = Q :=
        fun _ => Subsingleton.elim _ _
      simp [hq]
    · change (∑ i : Fin 2, b i) = x + y; rw [Fin.sum_univ_two]; simp [b]

private lemma dgm_descent_Sν''_lb {H L : AddSubgroup G} {ν'' : (G ⧸ H) → ℕ}
    {A'' : List (Finset G)} {ℓ m : ℕ}
    (hℓ : 2 ≤ ℓ) (hν''_sum : ∑ R : G ⧸ H, ν'' R = ℓ - 2)
    (hSν''_ne : (sigmaPat H ν'' A'').Nonempty)
    (hIH_lt : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L' : List (Finset G)),
      (sigmaPat K' μ' L').card < m → DGMBound G K' μ' L')
    (hLH : L ≤ H) (hstabL : stab (sigmaPat H ν'' A'' + subFinset L) = L)
    (hlt : (sigmaPat H ν'' A'' + subFinset L).card < m) :
    ((sigmaPat H ν'' A'' + subFinset L).card : ℤ) ≥
      (Fintype.card L : ℤ) * ((Xi L (ℓ - 2) A'' : ℤ) - (ℓ : ℤ) + 3) -
      (Fintype.card H : ℤ) * ((Xi H (ℓ - 2) A'' : ℤ) - (ℓ : ℤ) + 2) := by
  by_cases hℓ2 : ℓ = 2
  · have h0 : ∑ Q : G ⧸ H, ν'' Q = 0 := by rw [hν''_sum, hℓ2]
    have hS0 : sigmaPat H ν'' A'' = {0} := by
      ext g; simp only [mem_sigmaPat, Finset.mem_singleton]
      constructor
      · rintro ⟨I, b, hIc, _, _, rfl⟩
        rw [h0, Finset.card_eq_zero] at hIc; subst hIc; simp
      · rintro rfl
        have hν0 : ∀ Q : G ⧸ H, ν'' Q = 0 := fun Q =>
          Nat.eq_zero_of_le_zero (h0 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q))
        exact ⟨∅, fun _ => 0, by simp [h0], by simp, fun Q => by simp [hν0 Q], by simp⟩
    have hXi0 : ∀ M : AddSubgroup G, Xi M 0 A'' = 0 := fun M => by unfold Xi; simp
    rw [hℓ2]
    simp only [Nat.sub_self, hXi0, hS0, singleton_add]
    have hcard0 : ((0 : G) +ᵥ subFinset L).card = Fintype.card L := by
      rw [Finset.card_vadd_finset, card_subFinset]
    rw [hcard0]
    push_cast; linarith
  · have hpos : 1 ≤ ∑ Q : G ⧸ H, ν'' Q := by rw [hν''_sum]; omega
    let A''' := A''.map (· + subFinset L)
    have hsig_eq : sigmaPat H ν'' A''' = sigmaPat H ν'' A'' + subFinset L :=
      sigmaPat_add_subFinset hLH ν'' A'' hpos
    have hne''' : (sigmaPat H ν'' A''').Nonempty := by
      rw [hsig_eq]; exact hSν''_ne.add ⟨0, mem_subFinset.mpr L.zero_mem⟩
    have hbd := hIH_lt H ν'' A''' (hsig_eq.symm ▸ hlt) hne'''
    rw [hsig_eq, hstabL, hν''_sum, Xi_add_subFinset (le_refl L), Xi_add_subFinset hLH] at hbd
    have hcast : ((ℓ - 2 : ℕ) : ℤ) = (ℓ : ℤ) - 2 := Nat.cast_sub hℓ
    rw [hcast] at hbd
    linarith

private lemma dgm_descent_eq3 {H H12 : AddSubgroup G} {ν'' : (G ⧸ H) → ℕ}
    {A₁ A₂ B S C : Finset G} {A'' : List (Finset G)} {b₁ b₂ s₀ : G} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hν''_sum : ∑ R : G ⧸ H, ν'' R = ℓ - 2)
    (hSν''_ne : (sigmaPat H ν'' A'').Nonempty)
    (hIH_lt : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L' : List (Finset G)),
      (sigmaPat K' μ' L').card < S.card → DGMBound G K' μ' L')
    (hH12_def : H12 = stab (B + sigmaPat H ν'' A''))
    (hD12_sub_S : B + sigmaPat H ν'' A'' ⊆ S)
    (hC_disj_s₀ : ∀ x ∈ C, x - s₀ ∉ H)
    (hnot_conv : ∀ (D : Finset G) (c : G), D.Nonempty → D ⊆ S → (∀ d ∈ D, d - c ∈ H) →
      (∀ x ∈ C, x - c ∉ H) → stab D < H →
      (D.card : ℤ) < (Fintype.card (stab D) : ℤ) * ((Xi (stab D) ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') : ℤ) - (ℓ : ℤ) + 1) -
        (Fintype.card H : ℤ) * ((Xi H ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') : ℤ) - (ℓ : ℤ) + 1))
    (hsub_D12_props : ∀ D : Finset G, D.Nonempty → D ⊆ B + sigmaPat H ν'' A'' →
      stab D < H ∧ D.card < S.card ∧ ∀ g ∈ D, g - s₀ ∈ H)
    (h1_inter : ∀ x ∈ A₁ ∩ A₂, x - b₁ ∉ H) (h1_cnt : cosetCount H A'' (b₁ : G ⧸ H) ≤ ℓ - 2)
    (h1_union : ∃ x ∈ A₁ ∪ A₂, x - b₁ ∈ H)
    (h2_inter : ∀ x ∈ A₁ ∩ A₂, x - b₂ ∉ H) (h2_cnt : cosetCount H A'' (b₂ : G ⧸ H) ≤ ℓ - 2)
    (h2_union : ∃ x ∈ A₁ ∪ A₂, x - b₂ ∈ H)
    (P₁ P₂ : Finset G) (hP₁ : P₁.Nonempty) (hP₂ : P₂.Nonempty) (hPsub : P₁ + P₂ ⊆ B) :
    let Sν'' := sigmaPat H ν'' A''
    let A11 := A₁.filter (fun x => x - b₁ ∈ H)
    let A21 := A₂.filter (fun x => x - b₂ ∈ H)
    let A12 := A₁.filter (fun x => x - b₂ ∈ H)
    let A22 := A₂.filter (fun x => x - b₁ ∈ H)
    let D := P₁ + P₂ + Sν'' + subFinset H12
    let Hi := stab D
    let Xi_set := ((subFinset H).image (b₁ + ·)) \ ((A11 ∪ A22) + subFinset Hi)
    let Yi_set := ((subFinset H).image (b₂ + ·)) \ ((A12 ∪ A21) + subFinset Hi)
    (Fintype.card H : ℤ) > ((P₁ + subFinset Hi).card : ℤ) + ((P₂ + subFinset Hi).card : ℤ) +
      ((Xi_set ∪ Yi_set).card : ℤ) ∧
    (Fintype.card H : ℤ) ≥ ((P₁ + subFinset H12).card : ℤ) + ((P₂ + subFinset H12).card : ℤ) +
      (Fintype.card Hi : ℤ) ∧
    H12 ≤ Hi ∧ Hi < H := by
  intro Sν'' A11 A21 A12 A22 D Hi Xi_set Yi_set
  let D12 := B + Sν''
  have hD_sub : D ⊆ D12 := by
    have h1 : P₁ + P₂ + Sν'' ⊆ D12 := Finset.add_subset_add_right hPsub
    calc D = (P₁ + P₂ + Sν'') + subFinset H12 := rfl
      _ ⊆ D12 + subFinset H12 := Finset.add_subset_add_right h1
      _ = D12 := add_subFinset_eq_self (hH12_def ▸ le_refl H12)
  have hD_ne : D.Nonempty := ((hP₁.add hP₂).add hSν''_ne).add ⟨0, mem_subFinset.mpr H12.zero_mem⟩
  have hH12_le_Hi : H12 ≤ Hi := le_stab_add_subFinset (P₁ + P₂ + Sν'') H12
  obtain ⟨hHi_lt, hD_lt_S, hD_cos⟩ := hsub_D12_props D hD_ne hD_sub
  have heq1 : (D.card : ℤ) < (Fintype.card Hi : ℤ) * ((Xi Hi ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') : ℤ) - (ℓ : ℤ) + 1) -
      (Fintype.card H : ℤ) * ((Xi H ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') : ℤ) - (ℓ : ℤ) + 1) :=
    hnot_conv D s₀ hD_ne (hD_sub.trans hD12_sub_S) hD_cos hC_disj_s₀ hHi_lt
  have hD_eq : D = (P₁ + subFinset Hi) + ((P₂ + subFinset Hi) + (Sν'' + subFinset Hi)) := by
    have h1 : D = D + subFinset Hi := (add_subFinset_eq_self (le_refl Hi)).symm
    have hH_add : subFinset H12 + subFinset Hi = subFinset Hi := by
      rw [add_comm]
      exact add_subFinset_eq_self (hH12_le_Hi.trans (by
        intro h hh; rw [mem_stab_iff]; intro x hx; rw [mem_subFinset] at hx ⊢; exact Hi.add_mem hh hx))
    calc D = P₁ + P₂ + Sν'' + subFinset H12 + subFinset Hi := h1
      _ = P₁ + P₂ + Sν'' + (subFinset H12 + subFinset Hi) := by ac_rfl
      _ = P₁ + P₂ + Sν'' + subFinset Hi := by rw [hH_add]
      _ = P₁ + P₂ + Sν'' + (subFinset Hi + (subFinset Hi + subFinset Hi)) := by rw [subFinset_add_self, subFinset_add_self]
      _ = (P₁ + subFinset Hi) + ((P₂ + subFinset Hi) + (Sν'' + subFinset Hi)) := by ac_rfl
  let T₁ := P₁ + subFinset Hi
  let T₂ := P₂ + subFinset Hi
  let T₃ := Sν'' + subFinset Hi
  have hT₁_ne : T₁.Nonempty := hP₁.add ⟨0, mem_subFinset.mpr Hi.zero_mem⟩
  have hT₂_ne : T₂.Nonempty := hP₂.add ⟨0, mem_subFinset.mpr Hi.zero_mem⟩
  have hT₃_ne : T₃.Nonempty := hSν''_ne.add ⟨0, mem_subFinset.mpr Hi.zero_mem⟩
  have hD_card_lt : (T₁ + (T₂ + T₃)).card < S.card := by rwa [← hD_eq]
  have hT23_le_D : (T₂ + T₃).card ≤ D.card := by
    obtain ⟨t₁, ht₁⟩ := hT₁_ne
    calc (T₂ + T₃).card = ((T₂ + T₃).image (t₁ + ·)).card := (Finset.card_image_of_injective _ (add_right_injective t₁)).symm
      _ ≤ D.card := Finset.card_le_card (by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rw [hD_eq]; exact Finset.add_mem_add ht₁ hy)
  have hT3_le_D : T₃.card ≤ D.card := by
    obtain ⟨t₂, ht₂⟩ := hT₂_ne
    calc T₃.card = (T₃.image (t₂ + ·)).card := (Finset.card_image_of_injective _ (add_right_injective t₂)).symm
      _ ≤ (T₂ + T₃).card := Finset.card_le_card (by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; exact Finset.add_mem_add ht₂ hy)
      _ ≤ D.card := hT23_le_D
  have hstab_T23 : stab (T₂ + T₃) = Hi := by
    apply le_antisymm
    · exact (stab_add_comm_le (S := T₁) (T := T₂ + T₃)).trans (by rw [← hD_eq])
    · exact (le_stab_add_subFinset P₂ Hi).trans stab_add_subgroup_le
  have hstab_T3 : stab T₃ = Hi := by
    apply le_antisymm
    · exact (stab_add_comm_le (S := T₂) (T := T₃)).trans hstab_T23.le
    · exact le_stab_add_subFinset Sν'' Hi
  have hkn1 := kneser_two_of_dgm hT₁_ne (hT₂_ne.add hT₃_ne)
    (hIH_lt ⊤ (fun _ => 2) [T₁, T₂ + T₃] (by rw [sigmaPat_top_two]; exact hD_card_lt))
  have hkn2 := kneser_two_of_dgm hT₂_ne hT₃_ne
    (hIH_lt ⊤ (fun _ => 2) [T₂, T₃] (by rw [sigmaPat_top_two]; exact lt_of_le_of_lt hT23_le_D hD_lt_S))
  dsimp only at hkn1 hkn2
  rw [← hD_eq] at hkn1
  rw [show stab D = Hi from rfl, add_subFinset_eq_self (le_stab_add_subFinset P₁ Hi),
    add_subFinset_eq_self hstab_T23.ge] at hkn1
  rw [hstab_T23, add_subFinset_eq_self (le_stab_add_subFinset P₂ Hi),
    add_subFinset_eq_self (le_stab_add_subFinset Sν'' Hi)] at hkn2
  have hT3_bd := dgm_descent_Sν''_lb hℓ hν''_sum hSν''_ne hIH_lt hHi_lt.le hstab_T3
    (lt_of_le_of_lt hT3_le_D hD_lt_S)
  have hclaim := Xi_coset_claim hHi_lt.le hℓ A₁ A₂ A'' b₁ b₂ h1_inter h1_cnt h1_union h2_inter h2_cnt h2_union
  have heq3 : (Fintype.card H : ℤ) > (T₁.card : ℤ) + (T₂.card : ℤ) + ((Xi_set ∪ Yi_set).card : ℤ) := by
    linarith
  have hdvd_H : (Fintype.card Hi : ℤ) ∣ (Fintype.card H : ℤ) := by
    have h1 : Hi ≤ stab (subFinset H) := by
      intro x hx; rw [mem_stab_iff]; intro y hy; rw [mem_subFinset] at hy ⊢; exact H.add_mem (hHi_lt.le hx) hy
    have h2 := card_eq_card_mul_image_quot h1
    rw [card_subFinset] at h2
    exact ⟨((subFinset H).image (QuotientAddGroup.mk' Hi)).card, by exact_mod_cast h2⟩
  have hdvd_T1 : (Fintype.card Hi : ℤ) ∣ (T₁.card : ℤ) :=
    ⟨(P₁.image (QuotientAddGroup.mk' Hi)).card, by exact_mod_cast card_add_subFinset P₁ Hi⟩
  have hdvd_T2 : (Fintype.card Hi : ℤ) ∣ (T₂.card : ℤ) :=
    ⟨(P₂.image (QuotientAddGroup.mk' Hi)).card, by exact_mod_cast card_add_subFinset P₂ Hi⟩
  have hdiv_sub : (Fintype.card Hi : ℤ) ∣ ((Fintype.card H : ℤ) - (T₁.card : ℤ) - (T₂.card : ℤ)) :=
    dvd_sub (dvd_sub hdvd_H hdvd_T1) hdvd_T2
  have hpos_sub : 0 < (Fintype.card H : ℤ) - (T₁.card : ℤ) - (T₂.card : ℤ) := by
    have : (0 : ℤ) ≤ ((Xi_set ∪ Yi_set).card : ℤ) := Nat.cast_nonneg _
    linarith
  have hge_Hi : (Fintype.card Hi : ℤ) ≤ (Fintype.card H : ℤ) - (T₁.card : ℤ) - (T₂.card : ℤ) :=
    Int.le_of_dvd hpos_sub hdiv_sub
  have hT1_ge : ((P₁ + subFinset H12).card : ℤ) ≤ (T₁.card : ℤ) := by
    exact_mod_cast Finset.card_le_card (Finset.add_subset_add_left (fun x hx => mem_subFinset.mpr (hH12_le_Hi (mem_subFinset.mp hx))))
  have hT2_ge : ((P₂ + subFinset H12).card : ℤ) ≤ (T₂.card : ℤ) := by
    exact_mod_cast Finset.card_le_card (Finset.add_subset_add_left (fun x hx => mem_subFinset.mpr (hH12_le_Hi (mem_subFinset.mp hx))))
  exact ⟨heq3, by linarith, hH12_le_Hi, hHi_lt⟩

private lemma dgm_descent_eq5 {H H12 : AddSubgroup G} {ν'' : (G ⧸ H) → ℕ}
    {A₁ A₂ B S X12 Y12 : Finset G} {A'' : List (Finset G)} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hν''_sum : ∑ R : G ⧸ H, ν'' R = ℓ - 2)
    (hSν''_ne : (sigmaPat H ν'' A'').Nonempty)
    (hIH_lt : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L' : List (Finset G)),
      (sigmaPat K' μ' L').card < S.card → DGMBound G K' μ' L')
    (hH12_def : H12 = stab (B + sigmaPat H ν'' A''))
    (hH12_lt : H12 < H) (hD12_lt_S : (B + sigmaPat H ν'' A'').card < S.card)
    (heq1_12 : ((B + sigmaPat H ν'' A'').card : ℤ) <
      (Fintype.card H12 : ℤ) * ((Xi H12 ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') : ℤ) - (ℓ : ℤ) + 1) -
      (Fintype.card H : ℤ) * ((Xi H ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') : ℤ) - (ℓ : ℤ) + 1))
    (hclaim12 : (Fintype.card H : ℤ) * ((Xi H ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') : ℤ) - (Xi H (ℓ - 2) A'' : ℤ)) -
      (Fintype.card H12 : ℤ) * ((Xi H12 ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') : ℤ) - (Xi H12 (ℓ - 2) A'' : ℤ)) ≥
      (X12.card : ℤ) + (Y12.card : ℤ))
    (P₁ P₂ : Finset G) (hP₁ : P₁.Nonempty) (hP₂ : P₂.Nonempty) (hPsub : P₁ + P₂ ⊆ B) :
    let Sν'' := sigmaPat H ν'' A''
    let Hi := stab (P₁ + P₂ + Sν'' + subFinset H12)
    (Fintype.card H : ℤ) > ((P₁ + subFinset H12).card : ℤ) + ((P₂ + subFinset H12).card : ℤ) -
      (Fintype.card Hi : ℤ) + (Fintype.card H12 : ℤ) + (X12.card : ℤ) + (Y12.card : ℤ) := by
  intro Sν'' Hi
  let D12 := B + Sν''
  have hD12_eq : D12 = (B + subFinset H12) + (Sν'' + subFinset H12) := by
    have h1 : D12 = D12 + subFinset H12 := (add_subFinset_eq_self (hH12_def ▸ le_refl H12)).symm
    calc D12 = B + Sν'' + subFinset H12 := h1
      _ = B + Sν'' + (subFinset H12 + subFinset H12) := by rw [subFinset_add_self]
      _ = (B + subFinset H12) + (Sν'' + subFinset H12) := by ac_rfl
  have hB_ne : (B + subFinset H12).Nonempty := ((hP₁.add hP₂).mono hPsub).add ⟨0, mem_subFinset.mpr H12.zero_mem⟩
  have hSν_ne : (Sν'' + subFinset H12).Nonempty := hSν''_ne.add ⟨0, mem_subFinset.mpr H12.zero_mem⟩
  have hkn1 := kneser_two_of_dgm hB_ne hSν_ne
    (hIH_lt ⊤ (fun _ => 2) [B + subFinset H12, Sν'' + subFinset H12] (by rw [sigmaPat_top_two, ← hD12_eq]; exact hD12_lt_S))
  dsimp only at hkn1
  rw [← hD12_eq, ← hH12_def,
    add_subFinset_eq_self (le_stab_add_subFinset B H12),
    add_subFinset_eq_self (le_stab_add_subFinset Sν'' H12)] at hkn1
  have hP12_sub : (P₁ + subFinset H12) + (P₂ + subFinset H12) ⊆ B + subFinset H12 := by
    have heq : (P₁ + subFinset H12) + (P₂ + subFinset H12) = (P₁ + P₂) + subFinset H12 := by
      calc (P₁ + subFinset H12) + (P₂ + subFinset H12)
          = (P₁ + P₂) + (subFinset H12 + subFinset H12) := by ac_rfl
        _ = (P₁ + P₂) + subFinset H12 := by rw [subFinset_add_self]
    rw [heq]; exact Finset.add_subset_add_right hPsub
  have hB_le_D12 : (B + subFinset H12).card ≤ D12.card := by
    obtain ⟨s, hs⟩ := hSν_ne
    calc (B + subFinset H12).card = ((B + subFinset H12).image (· + s)).card :=
          (Finset.card_image_of_injective _ (add_left_injective s)).symm
      _ ≤ D12.card := Finset.card_le_card (by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [hD12_eq]; exact Finset.add_mem_add hy hs)
  have hP12_lt_S : ((P₁ + subFinset H12) + (P₂ + subFinset H12)).card < S.card :=
    lt_of_le_of_lt (le_trans (Finset.card_le_card hP12_sub) hB_le_D12) hD12_lt_S
  have hkn2 := kneser_two_of_dgm (hP₁.add ⟨0, mem_subFinset.mpr H12.zero_mem⟩)
    (hP₂.add ⟨0, mem_subFinset.mpr H12.zero_mem⟩)
    (hIH_lt ⊤ (fun _ => 2) [P₁ + subFinset H12, P₂ + subFinset H12] (by rw [sigmaPat_top_two]; exact hP12_lt_S))
  let L := stab ((P₁ + subFinset H12) + (P₂ + subFinset H12))
  have hL_le_Hi : L ≤ Hi := by
    have heq : P₁ + P₂ + Sν'' + subFinset H12 = ((P₁ + subFinset H12) + (P₂ + subFinset H12)) + Sν'' := by
      calc P₁ + P₂ + Sν'' + subFinset H12
          = P₁ + P₂ + (subFinset H12 + subFinset H12) + Sν'' := by rw [subFinset_add_self]; ac_rfl
        _ = ((P₁ + subFinset H12) + (P₂ + subFinset H12)) + Sν'' := by ac_rfl
    dsimp only [Hi, L]; rw [heq]; exact stab_add_subgroup_le
  have hL_card_le : (Fintype.card L : ℤ) ≤ (Fintype.card Hi : ℤ) := by
    rw [← card_subFinset, ← card_subFinset]
    exact_mod_cast Finset.card_le_card (fun x hx => mem_subFinset.mpr (hL_le_Hi (mem_subFinset.mp hx)))
  have hP1_le_L : ((P₁ + subFinset H12).card : ℤ) ≤ (((P₁ + subFinset H12) + subFinset L).card : ℤ) := by
    exact_mod_cast Finset.card_le_card (fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, mem_subFinset.mpr L.zero_mem, add_zero x⟩)
  have hP2_le_L : ((P₂ + subFinset H12).card : ℤ) ≤ (((P₂ + subFinset H12) + subFinset L).card : ℤ) := by
    exact_mod_cast Finset.card_le_card (fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, mem_subFinset.mpr L.zero_mem, add_zero x⟩)
  have hB_ge : ((B + subFinset H12).card : ℤ) ≥ ((P₁ + subFinset H12).card : ℤ) + ((P₂ + subFinset H12).card : ℤ) - (Fintype.card Hi : ℤ) := by
    have h1 : (((P₁ + subFinset H12) + (P₂ + subFinset H12)).card : ℤ) ≤ ((B + subFinset H12).card : ℤ) := by
      exact_mod_cast Finset.card_le_card hP12_sub
    linarith
  have hstab_Sν12 : stab (Sν'' + subFinset H12) = H12 := by
    apply le_antisymm
    · exact (stab_add_comm_le (S := B + subFinset H12) (T := Sν'' + subFinset H12)).trans (by rw [← hD12_eq, ← hH12_def])
    · exact le_stab_add_subFinset Sν'' H12
  have hSν12_lt_S : (Sν'' + subFinset H12).card < S.card := by
    obtain ⟨b, hb⟩ := hB_ne
    have hle : (Sν'' + subFinset H12).card ≤ D12.card := by
      calc (Sν'' + subFinset H12).card = ((Sν'' + subFinset H12).image (b + ·)).card :=
            (Finset.card_image_of_injective _ (add_right_injective b)).symm
        _ ≤ D12.card := Finset.card_le_card (by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            rw [hD12_eq]; exact Finset.add_mem_add hb hy)
    exact lt_of_le_of_lt hle hD12_lt_S
  have hSν12_bd := dgm_descent_Sν''_lb hℓ hν''_sum hSν''_ne hIH_lt hH12_lt.le hstab_Sν12 hSν12_lt_S
  linarith

private lemma filter_insert_insert {α : Type} [DecidableEq α] (x y : α) (T : Finset α)
    (P : α → Prop) [DecidablePred P]
    (hxy : x ≠ y) (hxT : x ∉ T) (hyT : y ∉ T) :
    ((insert x (insert y T)).filter P).card =
      (if P x then 1 else 0) + (if P y then 1 else 0) + (T.filter P).card := by
  have hx_not : x ∉ insert y T := by simp [hxy, hxT]
  rw [Finset.filter_insert, Finset.filter_insert]
  by_cases hPx : P x <;> by_cases hPy : P y
  · simp only [hPx, hPy, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun hm => hx_not (by
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hm').1)),
        Finset.card_insert_of_notMem (fun hm => hyT (Finset.mem_filter.mp hm).1)]
    omega
  · simp only [hPx, hPy, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun hm => hxT (Finset.mem_filter.mp hm).1)]
    omega
  · simp only [hPx, hPy, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun hm => hyT (Finset.mem_filter.mp hm).1)]
    omega
  · simp only [hPx, hPy, ↓reduceIte]; omega

private lemma dgm_descent_coset_data {H : AddSubgroup G} {A₁ A₂ : Finset G} {A'' : List (Finset G)}
    {ℓ : ℕ}
    (I₀ : Finset (Fin (A₁ :: A₂ :: A'').length)) (b₀ : Fin (A₁ :: A₂ :: A'').length → G)
    (hI₀_card : I₀.card = ℓ)
    (hI₀_mem : ∀ i ∈ I₀, b₀ i ∈ (A₁ :: A₂ :: A'')[i])
    (h0in : (⟨0, by simp⟩ : Fin (A₁ :: A₂ :: A'').length) ∈ I₀)
    (h1in : (⟨1, by simp⟩ : Fin (A₁ :: A₂ :: A'').length) ∈ I₀)
    (ν : (G ⧸ H) → ℕ)
    (hν_def : ν = fun R => (I₀.filter (fun i => (b₀ i : G ⧸ H) = R)).card)
    (hν_sum : ∑ R : G ⧸ H, ν R = ℓ)
    (shift2 : Fin A''.length ↪ Fin (A₁ :: A₂ :: A'').length)
    (hshift2 : ∀ k : Fin A''.length, (shift2 k).val = k.val + 2)
    (I₀'' : Finset (Fin A''.length))
    (hI₀''_map : I₀''.map shift2 = (I₀.erase ⟨0, by simp⟩).erase ⟨1, by simp⟩)
    (hI₀''_card : I₀''.card = ℓ - 2)
    (ν'' : (G ⧸ H) → ℕ)
    (hν''_def : ν'' = fun R => (I₀''.filter (fun k => (b₀ (shift2 k) : G ⧸ H) = R)).card)
    (hν''_sum : ∑ R : G ⧸ H, ν'' R = ℓ - 2)
    (hSν_A'_empty : sigmaPat H ν ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') = ∅) :
    let b₁ := b₀ ⟨0, by simp⟩
    let b₂ := b₀ ⟨1, by simp⟩
    let A11 := A₁.filter (fun x => x - b₁ ∈ H)
    let A21 := A₂.filter (fun x => x - b₂ ∈ H)
    let A12 := A₁.filter (fun x => x - b₂ ∈ H)
    let A22 := A₂.filter (fun x => x - b₁ ∈ H)
    (∀ x ∈ A₁ ∩ A₂, x - b₁ ∉ H) ∧
    cosetCount H A'' (b₁ : G ⧸ H) ≤ ℓ - 2 ∧
    (∃ x ∈ A₁ ∪ A₂, x - b₁ ∈ H) ∧
    (∀ x ∈ A₁ ∩ A₂, x - b₂ ∉ H) ∧
    cosetCount H A'' (b₂ : G ⧸ H) ≤ ℓ - 2 ∧
    (∃ x ∈ A₁ ∪ A₂, x - b₂ ∈ H) ∧
    (((A11 + A21) ∪ (A12 + A22)) + sigmaPat H ν'' A'' ⊆ sigmaPat H ν (A₁ :: A₂ :: A'')) := by
  intro b₁ b₂ A11 A21 A12 A22
  let A := A₁ :: A₂ :: A''
  let A' := (A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A''
  let idx0 : Fin A.length := ⟨0, by simp [A]⟩
  let idx1 : Fin A.length := ⟨1, by simp [A]⟩
  let b₀'' : Fin A''.length → G := fun k => b₀ (shift2 k)
  have hb₁_mem : b₁ ∈ A₁ := hI₀_mem idx0 h0in
  have hb₂_mem : b₂ ∈ A₂ := hI₀_mem idx1 h1in
  have hsh0 : ∀ k : Fin A''.length, shift2 k ≠ idx0 := fun k h => by
    have h' : (shift2 k).val = 0 := congrArg Fin.val h
    have := hshift2 k; omega
  have hsh1 : ∀ k : Fin A''.length, shift2 k ≠ idx1 := fun k h => by
    have h' : (shift2 k).val = 1 := congrArg Fin.val h
    have := hshift2 k; omega
  have hmk_eq : ∀ {x c : G}, x - c ∈ H → (x : G ⧸ H) = (c : G ⧸ H) := by
    intro x c hxc
    rw [QuotientAddGroup.eq]
    have heq : -x + c = -(x - c) := by abel
    rw [heq]; exact H.neg_mem hxc
  have h01 : idx0 ≠ idx1 := by intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this
  have h2le : 2 ≤ ℓ := by
    have hpair : ({idx0, idx1} : Finset (Fin A.length)) ⊆ I₀ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact h0in; exact h1in
    have hle := Finset.card_le_card hpair
    rw [Finset.card_pair h01] at hle; omega
  have h0_not_map : idx0 ∉ I₀''.map shift2 := by
    simp only [Finset.mem_map]; rintro ⟨k, _, hk⟩; exact hsh0 k hk
  have h1_not_map : idx1 ∉ I₀''.map shift2 := by
    simp only [Finset.mem_map]; rintro ⟨k, _, hk⟩; exact hsh1 k hk
  have hI₀_split : I₀ = insert idx0 (insert idx1 (I₀''.map shift2)) := by
    rw [hI₀''_map, Finset.insert_erase (Finset.mem_erase.mpr ⟨h01.symm, h1in⟩), Finset.insert_erase h0in]
  have hν_eq : ∀ R : G ⧸ H, ν R = (if (b₁ : G ⧸ H) = R then 1 else 0) +
      (if (b₂ : G ⧸ H) = R then 1 else 0) + ν'' R := by
    intro R
    rw [hν_def, hν''_def, hI₀_split]
    dsimp only
    rw [filter_insert_insert idx0 idx1 (I₀''.map shift2) (fun i => (b₀ i : G ⧸ H) = R) h01 h0_not_map h1_not_map]
    congr 1
    rw [Finset.filter_map, Finset.card_map]; rfl
  let e' : Fin A.length ≃ Fin A'.length := finCongr (by simp [A, A'])
  have hA'_sh : ∀ k : Fin A''.length, A'[e' (shift2 k)] = A''[k] := by
    intro k
    have hval : (e' (shift2 k)).val = k.val + 2 := hshift2 k
    change A'[(e' (shift2 k)).val] = A''[k.val]
    simp only [hval, A', List.getElem_cons_succ]
  have hA_sh : ∀ k : Fin A''.length, A[shift2 k] = A''[k] := by
    intro k
    have hval : (shift2 k).val = k.val + 2 := hshift2 k
    change A[(shift2 k).val] = A''[k.val]
    simp only [hval, A, List.getElem_cons_succ]
  have hinter_empty : ∀ (c d : G), d ∈ A₁ ∪ A₂ →
      ((c : G ⧸ H) = (b₁ : G ⧸ H) ∧ (d : G ⧸ H) = (b₂ : G ⧸ H) ∨
       (c : G ⧸ H) = (b₂ : G ⧸ H) ∧ (d : G ⧸ H) = (b₁ : G ⧸ H)) →
      c ∉ A₁ ∩ A₂ := by
    intro c d hd hcd hc
    have hmemA' : c + d + ∑ k ∈ I₀'', b₀'' k ∈ sigmaPat H ν A' := by
      let b' : Fin A'.length → G := fun j =>
        if j.val = 0 then c else if j.val = 1 then d else b₀ (e'.symm j)
      refine mem_sigmaPat.mpr ⟨I₀.map e'.toEmbedding, b', by rw [Finset.card_map, hI₀_card, hν_sum], ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        rcases i with ⟨_ | _ | k, hidx⟩
        · simpa [b', e', A'] using hc
        · simpa [b', e', A'] using hd
        · have hk : k < A''.length := by simp [A] at hidx; omega
          have hget : A'[e' ⟨k + 1 + 1, hidx⟩] = A''[k] := by simp [A', e']
          have hb' : b' (e' ⟨k + 1 + 1, hidx⟩) = b₀ ⟨k + 1 + 1, hidx⟩ := by
            have hv0 : (e' ⟨k + 1 + 1, hidx⟩).val ≠ 0 := by simp [e']
            have hv1 : (e' ⟨k + 1 + 1, hidx⟩).val ≠ 1 := by simp [e']
            simp only [b', hv0, hv1, ↓reduceIte, Equiv.symm_apply_apply]
          exact hget.symm ▸ (hb'.symm ▸ hI₀_mem ⟨k + 1 + 1, hidx⟩ hi)
      · intro R
        rw [Finset.filter_map, Finset.card_map, hν_eq R, hI₀_split,
          filter_insert_insert idx0 idx1 (I₀''.map shift2) ((fun j => (b' j : G ⧸ H) = R) ∘ e'.toEmbedding) h01 h0_not_map h1_not_map]
        have hmap : ((I₀''.map shift2).filter ((fun j => (b' j : G ⧸ H) = R) ∘ e'.toEmbedding)).card = ν'' R := by
          rw [Finset.filter_map, Finset.card_map, hν''_def]
          congr 1; ext k
          have hv0 : (e' (shift2 k)).val ≠ 0 := by change (shift2 k).val ≠ 0; have := hshift2 k; omega
          have hv1 : (e' (shift2 k)).val ≠ 1 := by change (shift2 k).val ≠ 1; have := hshift2 k; omega
          simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply, b', hv0, hv1,
            ↓reduceIte, Equiv.symm_apply_apply]
        have hc0 : b' (e' idx0) = c := by simp only [b', e', idx0, finCongr_apply, Fin.val_cast, ↓reduceIte]
        have hd1 : b' (e' idx1) = d := by
          have hv1 : (e' idx1).val = 1 := rfl
          simp only [b', hv1]; rfl
        rw [hmap]
        simp only [Function.comp_apply, Equiv.toEmbedding_apply, hc0, hd1]
        rcases hcd with ⟨hcq, hdq⟩ | ⟨hcq, hdq⟩
        · rw [hcq, hdq]
        · rw [hcq, hdq]; omega
      · have h0not : idx0 ∉ insert idx1 (I₀''.map shift2) := by simp [h01, h0_not_map]
        rw [Finset.sum_map, hI₀_split, Finset.sum_insert h0not, Finset.sum_insert h1_not_map, Finset.sum_map]
        have hrest : ∑ k ∈ I₀'', b' (e'.toEmbedding (shift2 k)) = ∑ k ∈ I₀'', b₀'' k := by
          apply Finset.sum_congr rfl; intro k _
          have hv0 : (e' (shift2 k)).val ≠ 0 := by change (shift2 k).val ≠ 0; have := hshift2 k; omega
          have hv1 : (e' (shift2 k)).val ≠ 1 := by change (shift2 k).val ≠ 1; have := hshift2 k; omega
          simp only [Equiv.toEmbedding_apply, b', hv0, hv1, ↓reduceIte, Equiv.symm_apply_apply, b₀'']
        have hc0 : b' (e'.toEmbedding idx0) = c := by simp only [Equiv.toEmbedding_apply, b', e', idx0, finCongr_apply, Fin.val_cast, ↓reduceIte]
        have hd1 : b' (e'.toEmbedding idx1) = d := by
          have hv1 : (e' idx1).val = 1 := rfl
          simp only [Equiv.toEmbedding_apply, b', hv1]; rfl
        rw [hc0, hd1, hrest, add_assoc]
    rw [hSν_A'_empty] at hmemA'
    exact Finset.notMem_empty _ hmemA'
  have h1_inter : ∀ x ∈ A₁ ∩ A₂, x - b₁ ∉ H := fun x hx hxb =>
    hinter_empty x b₂ (Finset.mem_union_right _ hb₂_mem) (Or.inl ⟨hmk_eq hxb, rfl⟩) hx
  have h2_inter : ∀ x ∈ A₁ ∩ A₂, x - b₂ ∉ H := fun x hx hxb =>
    hinter_empty x b₁ (Finset.mem_union_left _ hb₁_mem) (Or.inr ⟨hmk_eq hxb, rfl⟩) hx
  have hcnt_le : ∀ (c d : G), d ∈ A₁ ∪ A₂ →
      ((c : G ⧸ H) = (b₁ : G ⧸ H) ∧ (d : G ⧸ H) = (b₂ : G ⧸ H) ∨
       (c : G ⧸ H) = (b₂ : G ⧸ H) ∧ (d : G ⧸ H) = (b₁ : G ⧸ H)) →
      cosetCount H A'' (c : G ⧸ H) ≤ ℓ - 2 := by
    intro c d hd hcd
    by_contra hgt
    push Not at hgt
    have hcard_flt : ∀ L : List (Finset G),
        (Finset.univ.filter (fun k : Fin L.length => ∃ x : G, x ∈ L[k] ∧ (x : G ⧸ H) = (c : G ⧸ H))).card =
        cosetCount H L (c : G ⧸ H) := by
      intro L
      induction L with
      | nil => simp [cosetCount]
      | cons X rest ih =>
        rw [cosetCount_cons, ← ih]
        simp only [Finset.card_filter]
        change (∑ k : Fin (rest.length + 1), if ∃ x : G, x ∈ (X :: rest)[k] ∧ (x : G ⧸ H) = (c : G ⧸ H) then 1 else 0) = _
        rw [Fin.sum_univ_succ]; rfl
    have hnot_sub : ¬ Finset.univ.filter (fun k : Fin A''.length => ∃ x : G, x ∈ A''[k] ∧ (x : G ⧸ H) = (c : G ⧸ H)) ⊆ I₀'' := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [hcard_flt A'', hI₀''_card] at this; omega
    obtain ⟨k₀, hk₀_flt, hk₀_not⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨x₀, hx₀_mem, hx₀_q⟩ := (Finset.mem_filter.mp hk₀_flt).2
    let I_new : Finset (Fin A.length) := insert idx1 (insert (shift2 k₀) (I₀''.map shift2))
    have h1_ne_k0 : idx1 ≠ shift2 k₀ := (hsh1 k₀).symm
    have hk₀_not_map : shift2 k₀ ∉ I₀''.map shift2 := by
      simp only [Finset.mem_map]; rintro ⟨k, hk, heq⟩; exact hk₀_not (shift2.injective heq ▸ hk)
    have h1not_new : idx1 ∉ insert (shift2 k₀) (I₀''.map shift2) := by
      simp [h1_ne_k0, h1_not_map]
    let b_new : Fin A'.length → G := fun j =>
      if j = e' idx1 then d else if j = e' (shift2 k₀) then x₀ else b₀ (e'.symm j)
    have hmemA' : ∑ j ∈ I_new.map e'.toEmbedding, b_new j ∈ sigmaPat H ν A' := by
      refine mem_sigmaPat.mpr ⟨I_new.map e'.toEmbedding, b_new, ?_, ?_, ?_, rfl⟩
      · rw [Finset.card_map]
        dsimp only [I_new]
        rw [Finset.card_insert_of_notMem h1not_new, Finset.card_insert_of_notMem hk₀_not_map,
          Finset.card_map, hI₀''_card, hν_sum]; omega
      · intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simp only [Equiv.toEmbedding_apply, b_new, ↓reduceIte]
          have hget : A'[e' idx1] = A₁ ∪ A₂ := by simp [A', e', idx1]
          exact hget.symm ▸ hd
        · rcases Finset.mem_insert.mp hi' with rfl | hi''
          · have hne : e' (shift2 k₀) ≠ e' idx1 := fun h => h1_ne_k0 (e'.injective h).symm
            simp only [Equiv.toEmbedding_apply, b_new, hne, ↓reduceIte]
            exact (hA'_sh k₀).symm ▸ hx₀_mem
          · rcases Finset.mem_map.mp hi'' with ⟨k, hk, rfl⟩
            have hne1 : e' (shift2 k) ≠ e' idx1 := fun h => hsh1 k (e'.injective h)
            have hne2 : e' (shift2 k) ≠ e' (shift2 k₀) := fun h => hk₀_not ((shift2.injective (e'.injective h)) ▸ hk)
            simp only [Equiv.toEmbedding_apply, b_new, hne1, hne2, ↓reduceIte, Equiv.symm_apply_apply]
            have hk' : shift2 k ∈ I₀ := by
              have h1 : shift2 k ∈ I₀''.map shift2 := Finset.mem_map.mpr ⟨k, hk, rfl⟩
              rw [hI₀''_map] at h1
              exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1)
            rw [hA'_sh k, ← hA_sh k]
            exact hI₀_mem (shift2 k) hk'
      · intro R
        rw [Finset.filter_map, Finset.card_map, hν_eq R]
        dsimp only [I_new]
        rw [filter_insert_insert idx1 (shift2 k₀) (I₀''.map shift2) ((fun j => (b_new j : G ⧸ H) = R) ∘ e'.toEmbedding) h1_ne_k0 h1_not_map hk₀_not_map]
        have hmap : ((I₀''.map shift2).filter ((fun j => (b_new j : G ⧸ H) = R) ∘ e'.toEmbedding)).card = ν'' R := by
          rw [Finset.filter_map, Finset.card_map, hν''_def]
          congr 1; ext k
          simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨hk, hq⟩
            have hne1 : e' (shift2 k) ≠ e' idx1 := fun h => hsh1 k (e'.injective h)
            have hne2 : e' (shift2 k) ≠ e' (shift2 k₀) := fun h => hk₀_not ((shift2.injective (e'.injective h)) ▸ hk)
            simp only [b_new, hne1, hne2, ↓reduceIte, Equiv.symm_apply_apply] at hq
            exact ⟨hk, hq⟩
          · rintro ⟨hk, hq⟩
            have hne1 : e' (shift2 k) ≠ e' idx1 := fun h => hsh1 k (e'.injective h)
            have hne2 : e' (shift2 k) ≠ e' (shift2 k₀) := fun h => hk₀_not ((shift2.injective (e'.injective h)) ▸ hk)
            simp only [b_new, hne1, hne2, ↓reduceIte, Equiv.symm_apply_apply]
            exact ⟨hk, hq⟩
        have hb1_val : b_new (e' idx1) = d := by simp [b_new]
        have hne_k0 : e' (shift2 k₀) ≠ e' idx1 := fun h => h1_ne_k0 (e'.injective h).symm
        have hbk0_val : b_new (e' (shift2 k₀)) = x₀ := by simp [b_new, hne_k0]
        rw [hmap]
        simp only [Function.comp_apply, Equiv.toEmbedding_apply, hb1_val, hbk0_val]
        rcases hcd with ⟨hcq, hdq⟩ | ⟨hcq, hdq⟩
        · rw [hdq, hx₀_q.trans hcq]; omega
        · rw [hdq, hx₀_q.trans hcq]
    rw [hSν_A'_empty] at hmemA'
    exact Finset.notMem_empty _ hmemA'
  have h1_cnt : cosetCount H A'' (b₁ : G ⧸ H) ≤ ℓ - 2 :=
    hcnt_le b₁ b₂ (Finset.mem_union_right _ hb₂_mem) (Or.inl ⟨rfl, rfl⟩)
  have h2_cnt : cosetCount H A'' (b₂ : G ⧸ H) ≤ ℓ - 2 :=
    hcnt_le b₂ b₁ (Finset.mem_union_left _ hb₁_mem) (Or.inr ⟨rfl, rfl⟩)
  have h1_union : ∃ x ∈ A₁ ∪ A₂, x - b₁ ∈ H := ⟨b₁, Finset.mem_union_left _ hb₁_mem, by simp [H.zero_mem]⟩
  have h2_union : ∃ x ∈ A₁ ∪ A₂, x - b₂ ∈ H := ⟨b₂, Finset.mem_union_right _ hb₂_mem, by simp [H.zero_mem]⟩
  have hD12_sub_ν : ((A11 + A21) ∪ (A12 + A22)) + sigmaPat H ν'' A'' ⊆ sigmaPat H ν A := by
    intro g hg
    rcases Finset.mem_add.mp hg with ⟨u, hu, v, hv, rfl⟩
    obtain ⟨I'', b'', hIc'', hIm'', hIν'', rfl⟩ := mem_sigmaPat.mp hv
    have hadd_elem : ∀ (x y : G), x ∈ A₁ → y ∈ A₂ →
        ((x : G ⧸ H) = (b₁ : G ⧸ H) ∧ (y : G ⧸ H) = (b₂ : G ⧸ H) ∨
         (x : G ⧸ H) = (b₂ : G ⧸ H) ∧ (y : G ⧸ H) = (b₁ : G ⧸ H)) →
        (x + y) + ∑ k ∈ I'', b'' k ∈ sigmaPat H ν A := by
      intro x y hx hy hxy
      let I_tot : Finset (Fin A.length) := insert idx0 (insert idx1 (I''.map shift2))
      have h0not_I'' : idx0 ∉ I''.map shift2 := by
        simp only [Finset.mem_map]; rintro ⟨k, _, hk⟩; exact hsh0 k hk
      have h1not_I'' : idx1 ∉ I''.map shift2 := by
        simp only [Finset.mem_map]; rintro ⟨k, _, hk⟩; exact hsh1 k hk
      have h0not : idx0 ∉ insert idx1 (I''.map shift2) := by simp [h01, h0not_I'']
      let b_tot : Fin A.length → G := fun i =>
        if i = idx0 then x else if i = idx1 then y else
          if hi : 2 ≤ i.val then b'' ⟨i.val - 2, by have := i.isLt; simp [A] at this; omega⟩ else 0
      have hbtot_sh : ∀ k : Fin A''.length, b_tot (shift2 k) = b'' k := by
        intro k
        have h2 : 2 ≤ (shift2 k).val := by have := hshift2 k; omega
        have hval : (⟨(shift2 k).val - 2, by have := (shift2 k).isLt; simp at this; omega⟩ : Fin A''.length) = k := by
          apply Fin.ext; dsimp only; have := hshift2 k; omega
        simp only [b_tot, hsh0 k, hsh1 k, ↓reduceIte, h2, ↓reduceDIte]
        exact congrArg b'' hval
      refine mem_sigmaPat.mpr ⟨I_tot, b_tot, ?_, ?_, ?_, ?_⟩
      · dsimp only [I_tot]
        rw [Finset.card_insert_of_notMem h0not, Finset.card_insert_of_notMem h1not_I'', Finset.card_map, hIc'', hν''_sum, hν_sum]; omega
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simpa [b_tot, idx0, A] using hx
        · rcases Finset.mem_insert.mp hi' with rfl | hi''
          · have h1val : b_tot idx1 = y := by simp [b_tot, h01.symm]
            rw [h1val]; exact hy
          · rcases Finset.mem_map.mp hi'' with ⟨k, hk, rfl⟩
            rw [hbtot_sh k, hA_sh k]
            exact hIm'' k hk
      · intro R
        rw [hν_eq R]
        dsimp only [I_tot]
        rw [filter_insert_insert idx0 idx1 (I''.map shift2) (fun i => (b_tot i : G ⧸ H) = R) h01 h0not_I'' h1not_I'']
        have hmap : ((I''.map shift2).filter (fun i => (b_tot i : G ⧸ H) = R)).card = ν'' R := by
          rw [Finset.filter_map, Finset.card_map, ← hIν'' R]
          congr 1; ext k
          simp [hbtot_sh k]
        have h0val : b_tot idx0 = x := by simp [b_tot]
        have h1val : b_tot idx1 = y := by simp [b_tot, h01.symm]
        rw [h0val, h1val, hmap]
        rcases hxy with ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩
        · rw [hxq, hyq]
        · rw [hxq, hyq]; omega
      · dsimp only [I_tot]
        rw [Finset.sum_insert h0not, Finset.sum_insert h1not_I'', Finset.sum_map]
        have h0val : b_tot idx0 = x := by simp [b_tot]
        have h1val : b_tot idx1 = y := by simp [b_tot, h01.symm]
        have hrest : ∑ k ∈ I'', b_tot (shift2 k) = ∑ k ∈ I'', b'' k := by
          apply Finset.sum_congr rfl; intro k _
          exact hbtot_sh k
        rw [h0val, h1val, hrest, add_assoc]
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · rcases Finset.mem_add.mp hu1 with ⟨x, hx, y, hy, rfl⟩
      obtain ⟨hxA, hxH⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, hyH⟩ := Finset.mem_filter.mp hy
      exact hadd_elem x y hxA hyA (Or.inl ⟨hmk_eq hxH, hmk_eq hyH⟩)
    · rcases Finset.mem_add.mp hu2 with ⟨x, hx, y, hy, rfl⟩
      obtain ⟨hxA, hxH⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, hyH⟩ := Finset.mem_filter.mp hy
      exact hadd_elem x y hxA hyA (Or.inr ⟨hmk_eq hxH, hmk_eq hyH⟩)
  exact ⟨h1_inter, h1_cnt, h1_union, h2_inter, h2_cnt, h2_union, hD12_sub_ν⟩

/-- In the convergent descent (pages 10-14 of DeVos-Goddyn-Mohar 2009), once `A = A₁ :: A₂ :: A''`
    has `Σ^μ(A') ≠ ∅` and `DGMBound` holds for `A'` and for all strictly smaller `|Σ|`,
    `DGMBound G K μ (A₁ :: A₂ :: A'')` holds (assuming `J = ⊥` and `2 ≤ ℓ`). -/
private lemma dgm_general_descent (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ)
    (A₁ A₂ : Finset G) (A'' : List (Finset G))
    (hℓ : 2 ≤ ∑ Q : G ⧸ K, μ Q)
    (hJ : stab (sigmaPat K μ (A₁ :: A₂ :: A'')) = ⊥)
    (hA'_ne : (sigmaPat K μ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'')).Nonempty)
    (hIH_A' : DGMBound G K μ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A''))
    (hIH_lt : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L : List (Finset G)),
      (sigmaPat K' μ' L).card < (sigmaPat K μ (A₁ :: A₂ :: A'')).card →
      DGMBound G K' μ' L) :
    DGMBound G K μ (A₁ :: A₂ :: A'') := by
  intro hSne
  let A := A₁ :: A₂ :: A''
  let A' := (A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A''
  let ℓ := ∑ Q : G ⧸ K, μ Q
  let S := sigmaPat K μ A
  let S' := sigmaPat K μ A'
  have hS'_sub : S' ⊆ S := sigmaPat_union_inter_subset K μ A₁ A₂ A''
  -- Define convergent sets C: S' ⊆ C ⊆ S with |C| ≥ |H|(Ξ_H^ℓ(A') - ℓ + 1) - |K|(Ξ_K^ℓ(A) - ℓ)
  let IsConv (C : Finset G) : Prop :=
    S' ⊆ C ∧ C ⊆ S ∧
      (C.card : ℤ) ≥ (Fintype.card (stab C) : ℤ) * ((Xi (stab C) ℓ A' : ℤ) - (ℓ : ℤ) + 1) -
        (Fintype.card K : ℤ) * ((Xi K ℓ A : ℤ) - (ℓ : ℤ))
  have hS'_conv : IsConv S' := by
    refine ⟨Finset.Subset.refl _, hS'_sub, ?_⟩
    have h1 := hIH_A' hA'_ne
    have hXi_le : Xi K ℓ A' ≤ Xi K ℓ A := Xi_union_inter_le K ℓ A₁ A₂ A''
    have hmul : (Fintype.card K : ℤ) * ((Xi K ℓ A' : ℤ) - (ℓ : ℤ)) ≤
        (Fintype.card K : ℤ) * ((Xi K ℓ A : ℤ) - (ℓ : ℤ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have : (Xi K ℓ A' : ℤ) ≤ (Xi K ℓ A : ℤ) := by exact_mod_cast hXi_le
      linarith
    dsimp only [S', ℓ] at h1 ⊢
    linarith
  -- Choose convergent C minimizing |stab C|
  have hconv_ne : (Finset.univ.filter IsConv).Nonempty := ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_conv⟩⟩
  obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image (Finset.univ.filter IsConv)
    (fun C => Fintype.card (stab C)) hconv_ne
  have hC_conv : IsConv C := (Finset.mem_filter.mp hC_mem).2
  let H := stab C
  -- If H = ⊥, we are done!
  by_cases hHbot : H = ⊥
  · have hC_le_S : (C.card : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast Finset.card_le_card hC_conv.2.1
    have hXi_eq : Xi ⊥ ℓ A' = Xi ⊥ ℓ A := Xi_bot_union_inter_eq ℓ A₁ A₂ A''
    have hbound := hC_conv.2.2
    rw [show stab C = ⊥ from hHbot, hXi_eq] at hbound
    change (S.card : ℤ) ≥ (Fintype.card (stab S) : ℤ) * ((Xi (stab S) ℓ A : ℤ) - (ℓ : ℤ) + 1) -
      (Fintype.card K : ℤ) * ((Xi K ℓ A : ℤ) - (ℓ : ℤ))
    rw [hJ]
    linarith
  -- Otherwise H ≠ ⊥: derive a contradiction!
  exfalso
  -- Helper: any D ⊆ S nonempty, in a single H-coset c + H disjoint from C, with stab D < H,
  -- cannot make C ∪ D a convergent.
  have hnot_conv : ∀ (D : Finset G) (c : G), D.Nonempty → D ⊆ S →
      (∀ d ∈ D, d - c ∈ H) → (∀ x ∈ C, x - c ∉ H) → stab D < H →
      (D.card : ℤ) < (Fintype.card (stab D) : ℤ) * ((Xi (stab D) ℓ A' : ℤ) - (ℓ : ℤ) + 1) -
        (Fintype.card H : ℤ) * ((Xi H ℓ A' : ℤ) - (ℓ : ℤ) + 1) := by
    intro D c hDne hDsub hDcos hCdisj hDlt
    have hdisjCD : Disjoint C D := by
      rw [Finset.disjoint_left]
      intro x hxC hxD
      exact hCdisj x hxC (hDcos x hxD)
    have hstabCD : stab (C ∪ D) = stab D :=
      stab_union_disjoint_coset (le_refl H) hDne hDcos hCdisj hDlt
    have hcard_lt : Fintype.card (stab D) < Fintype.card H := by
      rw [← card_subFinset, ← card_subFinset]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => mem_subFinset.mpr (hDlt.le (mem_subFinset.mp hx)), ?_⟩
      intro heq
      apply hDlt.ne
      ext x
      have := Finset.ext_iff.mp heq x
      simpa [mem_subFinset] using this
    have hCD_not_conv : ¬ IsConv (C ∪ D) := by
      intro hconv
      have hge := hC_min (C ∪ D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconv⟩)
      rw [hstabCD] at hge
      change Fintype.card H ≤ Fintype.card (stab D) at hge
      omega
    have h1 : S' ⊆ C ∪ D := hC_conv.1.trans Finset.subset_union_left
    have h2 : C ∪ D ⊆ S := Finset.union_subset hC_conv.2.1 hDsub
    have h3 : ¬ ((C ∪ D).card : ℤ) ≥
        (Fintype.card (stab (C ∪ D)) : ℤ) * ((Xi (stab (C ∪ D)) ℓ A' : ℤ) - (ℓ : ℤ) + 1) -
        (Fintype.card K : ℤ) * ((Xi K ℓ A : ℤ) - (ℓ : ℤ)) :=
      fun hge => hCD_not_conv ⟨h1, h2, hge⟩
    rw [Finset.card_union_of_disjoint hdisjCD, hstabCD] at h3
    push_cast at h3
    have hCbd := hC_conv.2.2
    change (C.card : ℤ) ≥ (Fintype.card H : ℤ) * ((Xi H ℓ A' : ℤ) - (ℓ : ℤ) + 1) -
      (Fintype.card K : ℤ) * ((Xi K ℓ A : ℤ) - (ℓ : ℤ)) at hCbd
    linarith
  -- Since stab S = ⊥ and H ≠ ⊥, pick s₀ ∈ S such that s₀ + H ⊈ S
  have hex_not_full : ∃ s₀ ∈ S, ∃ h ∈ H, h + s₀ ∉ S := by
    by_contra hall
    push Not at hall
    have hHleS : H ≤ stab S := by
      intro h hh
      rw [mem_stab_iff]
      intro s hs
      exact hall s hs h hh
    rw [hJ] at hHleS
    exact hHbot (le_bot_iff.mp hHleS)
  obtain ⟨s₀, hs₀S, h_out, hh_out, h_notS⟩ := hex_not_full
  -- s₀ + H is disjoint from C (since C is H-periodic and C ⊆ S)
  have hC_disj_s₀ : ∀ x ∈ C, x - s₀ ∉ H := by
    intro x hxC hdiff
    have hmemC : h_out + s₀ ∈ C := by
      have h1 : (h_out - (x - s₀)) ∈ H := H.sub_mem hh_out hdiff
      have heq : h_out + s₀ = (h_out - (x - s₀)) + x := by abel
      rw [heq]
      exact (mem_stab_iff.mp h1) x hxC
    exact h_notS (hC_conv.2.1 hmemC)
  -- Express s₀ ∈ S = sigmaPat K μ A via (I₀, b₀)
  obtain ⟨I₀, b₀, hI₀_card, hI₀_mem, hI₀_μ, hI₀_sum⟩ := mem_sigmaPat.mp hs₀S
  let idx0 : Fin A.length := ⟨0, by simp [A]⟩
  let idx1 : Fin A.length := ⟨1, by simp [A]⟩
  -- Both idx0 and idx1 must be in I₀, else s₀ ∈ S' ⊆ C!
  have h0in : idx0 ∈ I₀ := by
    by_contra h0not
    have hs₀S' : s₀ ∈ S' := by
      let e : Fin A.length ≃ Fin A'.length := finCongr (by simp [A, A'])
      refine mem_sigmaPat.mpr ⟨I₀.map e.toEmbedding, fun j => b₀ (e.symm j), by rw [Finset.card_map, hI₀_card], ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        rcases i with ⟨_ | _ | k, hidx⟩
        · exact (h0not hi).elim
        · exact Finset.mem_union_right A₁ (hI₀_mem ⟨1, hidx⟩ hi)
        · exact hI₀_mem ⟨k + 1 + 1, hidx⟩ hi
      · intro Q
        rw [Finset.filter_map, Finset.card_map]
        have : I₀.filter ((fun j => (b₀ (e.symm j) : G ⧸ K) = Q) ∘ e.toEmbedding) =
            I₀.filter (fun i => (b₀ i : G ⧸ K) = Q) := by ext i; simp
        rw [this, hI₀_μ Q]
      · rw [Finset.sum_map]
        simpa using hI₀_sum
    exact hC_disj_s₀ s₀ (hC_conv.1 hs₀S') (by simp [H.zero_mem])
  have h1in : idx1 ∈ I₀ := by
    by_contra h1not
    have hs₀S' : s₀ ∈ S' := by
      let sw : Equiv.Perm (Fin A.length) := Equiv.swap idx0 idx1
      let e : Fin A.length ≃ Fin A'.length := sw.trans (finCongr (by simp [A, A']))
      refine mem_sigmaPat.mpr ⟨I₀.map e.toEmbedding, fun j => b₀ (e.symm j), by rw [Finset.card_map, hI₀_card], ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        rcases i with ⟨_ | _ | k, hidx⟩
        · have hget : A'[e ⟨0, hidx⟩] = A₁ ∪ A₂ := by simp [A', e, sw, idx0, idx1]
          exact hget.symm ▸ Finset.mem_union_left A₂ (hI₀_mem ⟨0, hidx⟩ hi)
        · exact (h1not hi).elim
        · have hk : k < A''.length := by simp [A] at hidx; omega
          have hne0 : (⟨k + 1 + 1, hidx⟩ : Fin A.length) ≠ idx0 := by intro h; simp [idx0] at h
          have hne1 : (⟨k + 1 + 1, hidx⟩ : Fin A.length) ≠ idx1 := by intro h; simp [idx1] at h
          have hget : A'[e ⟨k + 1 + 1, hidx⟩] = A''[k] := by
            simp [A', e, sw, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          exact hget.symm ▸ hI₀_mem ⟨k + 1 + 1, hidx⟩ hi
      · intro Q
        rw [Finset.filter_map, Finset.card_map]
        have : I₀.filter ((fun j => (b₀ (e.symm j) : G ⧸ K) = Q) ∘ e.toEmbedding) =
            I₀.filter (fun i => (b₀ i : G ⧸ K) = Q) := by ext i; simp
        rw [this, hI₀_μ Q]
      · rw [Finset.sum_map]
        simpa using hI₀_sum
    exact hC_disj_s₀ s₀ (hC_conv.1 hs₀S') (by simp [H.zero_mem])
  -- Set b₁, b₂, ν, ν'', A11, A21, A12, A22, B, D12, D1, D2
  let b₁ : G := b₀ idx0
  let b₂ : G := b₀ idx1
  have hb₁_mem : b₁ ∈ A₁ := hI₀_mem idx0 h0in
  have hb₂_mem : b₂ ∈ A₂ := hI₀_mem idx1 h1in
  -- H ≤ K because S' ⊆ C ⊆ S and S is in a single K-coset
  have hHK : H ≤ K := by
    have hCne : C.Nonempty := hA'_ne.mono hC_conv.1
    exact stab_le_of_subset_coset hCne (fun x hx => sigmaPat_subset_coset K μ A x (hC_conv.2.1 hx))
  -- Define ν : G ⧸ H → ℕ and ν'' : G ⧸ H → ℕ
  let ν : (G ⧸ H) → ℕ := fun R => (I₀.filter (fun i => (b₀ i : G ⧸ H) = R)).card
  let shift2 : Fin A''.length ↪ Fin A.length :=
    ⟨fun k => ⟨k.val + 2, by simp [A]⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let I₀'' : Finset (Fin A''.length) :=
    ((I₀.erase idx0).erase idx1).preimage shift2 shift2.injective.injOn
  let b₀'' : Fin A''.length → G := fun k => b₀ (shift2 k)
  let ν'' : (G ⧸ H) → ℕ := fun R => (I₀''.filter (fun k => (b₀'' k : G ⧸ H) = R)).card
  have hν_sum : (∑ R : G ⧸ H, ν R) = ℓ := by
    have := (Finset.card_eq_sum_card_fiberwise (f := fun i => (b₀ i : G ⧸ H)) (s := I₀)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    exact this.trans hI₀_card
  have hI₀''_map : I₀''.map shift2 = (I₀.erase idx0).erase idx1 := by
    ext i
    simp only [Finset.mem_map, Finset.mem_erase, I₀'', Finset.mem_preimage]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · rintro ⟨hne1, hne0, hi⟩
      rcases i with ⟨_ | _ | k, hidx⟩
      · exact (hne0 rfl).elim
      · exact (hne1 rfl).elim
      · refine ⟨⟨k, by simp [A] at hidx; omega⟩, ?_, rfl⟩
        exact ⟨hne1, hne0, hi⟩
  have hI₀''_card : I₀''.card = ℓ - 2 := by
    have h01 : idx1 ≠ idx0 := by intro h; simp [idx0, idx1] at h
    rw [← Finset.card_map shift2, hI₀''_map,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01, h1in⟩), Finset.card_erase_of_mem h0in, hI₀_card]
    omega
  have hν''_sum : (∑ R : G ⧸ H, ν'' R) = ℓ - 2 := by
    have := (Finset.card_eq_sum_card_fiberwise (f := fun k => (b₀'' k : G ⧸ H)) (s := I₀'')
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    exact this.trans hI₀''_card
  have hSν''_ne : (sigmaPat H ν'' A'').Nonempty := by
    refine ⟨∑ k ∈ I₀'', b₀'' k, mem_sigmaPat.mpr ⟨I₀'', b₀'', ?_, ?_, fun _ => rfl, rfl⟩⟩
    · rw [hν''_sum, hI₀''_card]
    · intro k hk
      have hk' : shift2 k ∈ I₀ :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_preimage.mp hk))
      exact hI₀_mem (shift2 k) hk'
  -- Every element of Σ^ν(A) is in Σ^μ(A) = S and in s₀ + H (hence disjoint from C)
  have hSν_sub_S : sigmaPat H ν A ⊆ S := by
    intro g hg
    obtain ⟨I, b, hIc, hIm, hIν, rfl⟩ := mem_sigmaPat.mp hg
    refine mem_sigmaPat.mpr ⟨I, b, by rw [hIc, hν_sum], hIm, ?_, rfl⟩
    intro Q
    let proj : (G ⧸ H) →+ (G ⧸ K) := QuotientAddGroup.map H K (AddMonoidHom.id G) hHK
    have hfib_eq : ∀ (J : Finset (Fin A.length)) (f : Fin A.length → G),
        (J.filter (fun i => (f i : G ⧸ K) = Q)).card =
        ∑ R ∈ Finset.univ.filter (fun R : G ⧸ H => proj R = Q),
          (J.filter (fun i => (f i : G ⧸ H) = R)).card := by
      intro J f
      have h1 := Finset.card_eq_sum_card_fiberwise (f := fun i => (f i : G ⧸ H))
        (s := J.filter (fun i => (f i : G ⧸ K) = Q))
        (t := Finset.univ.filter (fun R : G ⧸ H => proj R = Q))
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      rw [h1]
      apply Finset.sum_congr rfl
      intro R hR
      congr 1; ext i
      simp only [Finset.mem_filter]
      have hpr : proj R = Q := (Finset.mem_filter.mp hR).2
      constructor
      · rintro ⟨⟨hi, _⟩, hR'⟩; exact ⟨hi, hR'⟩
      · rintro ⟨hi, hR'⟩; exact ⟨⟨hi, by rw [← hpr, ← hR']; rfl⟩, hR'⟩
    rw [hfib_eq I b, ← hI₀_μ Q, hfib_eq I₀ b₀]
    apply Finset.sum_congr rfl
    intro R _
    exact hIν R
  have hSν_coset : ∀ g ∈ sigmaPat H ν A, g - s₀ ∈ H := by
    intro g hg
    have h1 := sigmaPat_subset_coset H ν A g hg
    have hs₀_mem_ν : s₀ ∈ sigmaPat H ν A :=
      mem_sigmaPat.mpr ⟨I₀, b₀, by rw [hI₀_card, hν_sum], hI₀_mem, fun _ => rfl, hI₀_sum⟩
    have h2 := sigmaPat_subset_coset H ν A s₀ hs₀_mem_ν
    have heq : g - s₀ = (g - ∑ Q : G ⧸ H, ν Q • Quotient.out Q) -
        (s₀ - ∑ Q : G ⧸ H, ν Q • Quotient.out Q) := by abel
    rw [heq]; exact H.sub_mem h1 h2
  -- Also Σ^ν(A') = ∅ since Σ^ν(A') ⊆ Σ^μ(A') = S' ⊆ C and Σ^ν(A) is disjoint from C!
  have hSν_A'_empty : sigmaPat H ν A' = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro g hg
    have h1 : g ∈ sigmaPat H ν A := sigmaPat_union_inter_subset H ν A₁ A₂ A'' hg
    have h2 : g ∈ S' := by
      -- Since H ≤ K, Σ^ν(A') ⊆ Σ^μ(A') by the same fiberwise argument
      obtain ⟨I, b, hIc, hIm, hIν, rfl⟩ := mem_sigmaPat.mp hg
      refine mem_sigmaPat.mpr ⟨I, b, by rw [hIc, hν_sum], hIm, ?_, rfl⟩
      intro Q
      let proj : (G ⧸ H) →+ (G ⧸ K) := QuotientAddGroup.map H K (AddMonoidHom.id G) hHK
      have hfib_eq : ∀ {L : List (Finset G)} (J : Finset (Fin L.length)) (f : Fin L.length → G),
          (J.filter (fun i => (f i : G ⧸ K) = Q)).card =
          ∑ R ∈ Finset.univ.filter (fun R : G ⧸ H => proj R = Q),
            (J.filter (fun i => (f i : G ⧸ H) = R)).card := by
        intro L J f
        have h1' := Finset.card_eq_sum_card_fiberwise (f := fun i => (f i : G ⧸ H))
          (s := J.filter (fun i => (f i : G ⧸ K) = Q))
          (t := Finset.univ.filter (fun R : G ⧸ H => proj R = Q))
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        rw [h1']
        apply Finset.sum_congr rfl
        intro R hR
        congr 1; ext i; simp only [Finset.mem_filter]
        have hpr : proj R = Q := (Finset.mem_filter.mp hR).2
        constructor
        · rintro ⟨⟨hi, _⟩, hR'⟩; exact ⟨hi, hR'⟩
        · rintro ⟨hi, hR'⟩; exact ⟨⟨hi, by rw [← hpr, ← hR']; rfl⟩, hR'⟩
      rw [hfib_eq I b, ← hI₀_μ Q, hfib_eq I₀ b₀]
      apply Finset.sum_congr rfl
      intro R _; exact hIν R
    exact hC_disj_s₀ g (hC_conv.1 h2) (hSν_coset g h1)
  obtain ⟨h1_inter, h1_cnt, h1_union, h2_inter, h2_cnt, h2_union, hD12_sub_ν⟩ :=
    dgm_descent_coset_data I₀ b₀ hI₀_card hI₀_mem h0in h1in ν rfl hν_sum shift2
      (fun _ => rfl) I₀'' hI₀''_map hI₀''_card ν'' rfl hν''_sum hSν_A'_empty
  let A11 := A₁.filter (fun x => x - b₁ ∈ H)
  let A21 := A₂.filter (fun x => x - b₂ ∈ H)
  let A12 := A₁.filter (fun x => x - b₂ ∈ H)
  let A22 := A₂.filter (fun x => x - b₁ ∈ H)
  let Sν'' := sigmaPat H ν'' A''
  let B := (A11 + A21) ∪ (A12 + A22)
  let D12 := B + Sν''
  let H12 := stab D12
  let D1 := A11 + A21 + Sν'' + subFinset H12
  let H1 := stab D1
  let D2 := A12 + A22 + Sν'' + subFinset H12
  let H2 := stab D2
  have hA11_ne : A11.Nonempty := ⟨b₁, Finset.mem_filter.mpr ⟨hb₁_mem, by simp [H.zero_mem]⟩⟩
  have hA21_ne : A21.Nonempty := ⟨b₂, Finset.mem_filter.mpr ⟨hb₂_mem, by simp [H.zero_mem]⟩⟩
  have hD12_sub_S : D12 ⊆ S := hD12_sub_ν.trans hSν_sub_S
  have hD12_coset : ∀ d ∈ D12, d - s₀ ∈ H := fun d hd => hSν_coset d (hD12_sub_ν hd)
  have hD12_lt_S : D12.card < S.card := by
    have hdisj : Disjoint C D12 := Finset.disjoint_left.mpr (fun x hxC hxD => hC_disj_s₀ x hxC (hD12_coset x hxD))
    have hsub : C ∪ D12 ⊆ S := Finset.union_subset hC_conv.2.1 hD12_sub_S
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hCpos : 0 < C.card := Finset.card_pos.mpr (hA'_ne.mono hC_conv.1)
    omega
  have hD12_ne : D12.Nonempty := ((hA11_ne.add hA21_ne).mono Finset.subset_union_left).add hSν''_ne
  have hH12_lt : H12 < H := by
    apply lt_of_le_of_ne (stab_le_of_subset_coset hD12_ne hD12_coset)
    intro heq
    obtain ⟨d₀, hd₀⟩ := hD12_ne
    have h1 : (h_out + s₀) - d₀ ∈ H := by
      have hdH := hD12_coset d₀ hd₀
      have : h_out + s₀ - d₀ = h_out - (d₀ - s₀) := by abel
      rw [this]; exact H.sub_mem hh_out hdH
    rw [← heq] at h1
    have hmem := (mem_stab_iff.mp h1) d₀ hd₀
    have heq2 : (h_out + s₀ - d₀) + d₀ = h_out + s₀ := by abel
    rw [heq2] at hmem
    exact h_notS (hD12_sub_S hmem)
  -- Helper: any nonempty D ⊆ D12 with H12 ≤ stab D satisfies stab D < H and D.card < S.card
  have hsub_D12_props : ∀ (D : Finset G), D.Nonempty → D ⊆ D12 →
      stab D < H ∧ D.card < S.card ∧ (∀ d ∈ D, d - s₀ ∈ H) := by
    intro D hDne hDsub
    have hDcos : ∀ d ∈ D, d - s₀ ∈ H := fun d hd => hD12_coset d (hDsub hd)
    have hDlt : stab D < H := by
      apply lt_of_le_of_ne (stab_le_of_subset_coset hDne hDcos)
      intro heq
      obtain ⟨d₀, hd₀⟩ := hDne
      have h1 : (h_out + s₀) - d₀ ∈ H := by
        have hdH := hDcos d₀ hd₀
        have : h_out + s₀ - d₀ = h_out - (d₀ - s₀) := by abel
        rw [this]; exact H.sub_mem hh_out hdH
      rw [← heq] at h1
      have hmem := (mem_stab_iff.mp h1) d₀ hd₀
      have heq2 : (h_out + s₀ - d₀) + d₀ = h_out + s₀ := by abel
      rw [heq2] at hmem
      exact h_notS (hD12_sub_S (hDsub hmem))
    exact ⟨hDlt, lt_of_le_of_lt (Finset.card_le_card hDsub) hD12_lt_S, hDcos⟩
  -- Apply dgm_descent_eq3 to i = 1 (P₁ = A11, P₂ = A21)
  obtain ⟨heq3_1, heq4_1, hH12_le_H1, hH1_lt⟩ := dgm_descent_eq3 hℓ hν''_sum hSν''_ne hIH_lt
    rfl hD12_sub_S hC_disj_s₀ hnot_conv hsub_D12_props h1_inter h1_cnt h1_union h2_inter h2_cnt h2_union
    A11 A21 hA11_ne hA21_ne Finset.subset_union_left
  -- Deduce A22.Nonempty and A12.Nonempty
  have hA22_ne : A22.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let X1 := ((subFinset H).image (b₁ + ·)) \ ((A11 ∪ A22) + subFinset H1)
    let Y1 := ((subFinset H).image (b₂ + ·)) \ ((A12 ∪ A21) + subFinset H1)
    have hsub1 : A11 + subFinset H1 ⊆ (subFinset H).image (b₁ + ·) := by
      intro z hz; rcases Finset.mem_add.mp hz with ⟨x, hx, h, hh, rfl⟩
      exact Finset.mem_image.mpr ⟨(x - b₁) + h, mem_subFinset.mpr (H.add_mem (Finset.mem_filter.mp hx).2 (hH1_lt.le (mem_subFinset.mp hh))), by abel⟩
    have hX1_card : X1.card = Fintype.card H - (A11 + subFinset H1).card := by
      dsimp only [X1]; rw [hemp, Finset.union_empty, Finset.card_sdiff_of_subset hsub1,
        Finset.card_image_of_injective _ (add_right_injective b₁), card_subFinset]
    have hle1 : (A11 + subFinset H1).card ≤ Fintype.card H := by
      have := Finset.card_le_card hsub1
      rwa [Finset.card_image_of_injective _ (add_right_injective b₁), card_subFinset] at this
    have hX1_le : (X1.card : ℤ) ≤ ((X1 ∪ Y1).card : ℤ) := by exact_mod_cast Finset.card_le_card Finset.subset_union_left
    have hX1_z : (X1.card : ℤ) = (Fintype.card H : ℤ) - ((A11 + subFinset H1).card : ℤ) := by
      rw [hX1_card, Nat.cast_sub hle1]
    have hA21_pos : (0 : ℤ) ≤ ((A21 + subFinset H1).card : ℤ) := Nat.cast_nonneg _
    linarith
  have hA12_ne : A12.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let X1 := ((subFinset H).image (b₁ + ·)) \ ((A11 ∪ A22) + subFinset H1)
    let Y1 := ((subFinset H).image (b₂ + ·)) \ ((A12 ∪ A21) + subFinset H1)
    have hsub2 : A21 + subFinset H1 ⊆ (subFinset H).image (b₂ + ·) := by
      intro z hz; rcases Finset.mem_add.mp hz with ⟨x, hx, h, hh, rfl⟩
      exact Finset.mem_image.mpr ⟨(x - b₂) + h, mem_subFinset.mpr (H.add_mem (Finset.mem_filter.mp hx).2 (hH1_lt.le (mem_subFinset.mp hh))), by abel⟩
    have hY1_card : Y1.card = Fintype.card H - (A21 + subFinset H1).card := by
      dsimp only [Y1]; rw [hemp, Finset.empty_union, Finset.card_sdiff_of_subset hsub2,
        Finset.card_image_of_injective _ (add_right_injective b₂), card_subFinset]
    have hle2 : (A21 + subFinset H1).card ≤ Fintype.card H := by
      have := Finset.card_le_card hsub2
      rwa [Finset.card_image_of_injective _ (add_right_injective b₂), card_subFinset] at this
    have hY1_le : (Y1.card : ℤ) ≤ ((X1 ∪ Y1).card : ℤ) := by exact_mod_cast Finset.card_le_card Finset.subset_union_right
    have hY1_z : (Y1.card : ℤ) = (Fintype.card H : ℤ) - ((A21 + subFinset H1).card : ℤ) := by
      rw [hY1_card, Nat.cast_sub hle2]
    have hA11_pos : (0 : ℤ) ≤ ((A11 + subFinset H1).card : ℤ) := Nat.cast_nonneg _
    linarith
  -- Apply dgm_descent_eq3 to i = 2 (P₁ = A12, P₂ = A22)
  obtain ⟨_, heq4_2, hH12_le_H2, hH2_lt⟩ := dgm_descent_eq3 hℓ hν''_sum hSν''_ne hIH_lt
    rfl hD12_sub_S hC_disj_s₀ hnot_conv hsub_D12_props h1_inter h1_cnt h1_union h2_inter h2_cnt h2_union
    A12 A22 hA12_ne hA22_ne Finset.subset_union_right
  -- Deduce (b₁ : G ⧸ H) ≠ (b₂ : G ⧸ H)
  have hb12_ne : (b₁ : G ⧸ H) ≠ (b₂ : G ⧸ H) := by
    intro hsame
    have hb12 : b₁ - b₂ ∈ H := by
      have h1 : -b₁ + b₂ ∈ H := (QuotientAddGroup.eq).mp hsame
      have heq : b₁ - b₂ = -(-b₁ + b₂) := by abel
      rw [heq]; exact H.neg_mem h1
    have hA22_eq : A22 = A21 := by
      ext x; simp only [A22, A21, Finset.mem_filter]
      constructor
      · rintro ⟨hx, h1⟩
        refine ⟨hx, ?_⟩
        have : x - b₂ = (x - b₁) + (b₁ - b₂) := by abel
        rw [this]; exact H.add_mem h1 hb12
      · rintro ⟨hx, h2⟩
        refine ⟨hx, ?_⟩
        have : x - b₁ = (x - b₂) - (b₁ - b₂) := by abel
        rw [this]; exact H.sub_mem h2 hb12
    let X1 := ((subFinset H).image (b₁ + ·)) \ ((A11 ∪ A22) + subFinset H1)
    let Y1 := ((subFinset H).image (b₂ + ·)) \ ((A12 ∪ A21) + subFinset H1)
    have hcov : (subFinset H).image (b₁ + ·) ⊆ X1 ∪ ((A11 + subFinset H1) ∪ (A21 + subFinset H1)) := by
      intro z hz
      by_cases hzm : z ∈ (A11 ∪ A22) + subFinset H1
      · apply Finset.mem_union_right
        rw [hA22_eq] at hzm
        rcases Finset.mem_add.mp hzm with ⟨x, hx, h, hh, rfl⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_left _ (Finset.add_mem_add hx1 hh)
        · exact Finset.mem_union_right _ (Finset.add_mem_add hx2 hh)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzm⟩)
    have hcard_cov : (Fintype.card H : ℤ) ≤ (X1.card : ℤ) + ((A11 + subFinset H1).card : ℤ) + ((A21 + subFinset H1).card : ℤ) := by
      have h1 := Finset.card_le_card hcov
      rw [Finset.card_image_of_injective _ (add_right_injective b₁), card_subFinset] at h1
      have h2 := Finset.card_union_le X1 ((A11 + subFinset H1) ∪ (A21 + subFinset H1))
      have h3 := Finset.card_union_le (A11 + subFinset H1) (A21 + subFinset H1)
      omega
    have hX1_le : (X1.card : ℤ) ≤ ((X1 ∪ Y1).card : ℤ) := by exact_mod_cast Finset.card_le_card Finset.subset_union_left
    linarith
  -- Now prove Equation (5) for i = 1, 2 using D12!
  let X12 := ((subFinset H).image (b₁ + ·)) \ ((A11 ∪ A22) + subFinset H12)
  let Y12 := ((subFinset H).image (b₂ + ·)) \ ((A12 ∪ A21) + subFinset H12)
  have hXY12_disj : Disjoint X12 Y12 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (Finset.mem_sdiff.mp hz1).1
    have h2 := (Finset.mem_sdiff.mp hz2).1
    rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v, hv, heq⟩
    apply hb12_ne
    rw [QuotientAddGroup.eq]
    have hdiff : -b₁ + b₂ = u - v := by
      have h1 : b₁ + u = b₂ + v := heq.symm
      have h2 := congrArg (fun z => -b₁ + z - v) h1
      have hL : -b₁ + (b₁ + u) - v = u - v := by abel
      have hR : -b₁ + (b₂ + v) - v = -b₁ + b₂ := by abel
      rw [hL, hR] at h2
      exact h2.symm
    rw [hdiff]
    exact H.sub_mem (mem_subFinset.mp hu) (mem_subFinset.mp hv)
  have heq1_12 : (D12.card : ℤ) < (Fintype.card H12 : ℤ) * ((Xi H12 ℓ A' : ℤ) - (ℓ : ℤ) + 1) -
      (Fintype.card H : ℤ) * ((Xi H ℓ A' : ℤ) - (ℓ : ℤ) + 1) :=
    hnot_conv D12 s₀ hD12_ne hD12_sub_S hD12_coset hC_disj_s₀ hH12_lt
  have hclaim12 := Xi_coset_claim hH12_lt.le hℓ A₁ A₂ A'' b₁ b₂ h1_inter h1_cnt h1_union h2_inter h2_cnt h2_union
  dsimp only at hclaim12
  rw [Finset.card_union_of_disjoint hXY12_disj] at hclaim12
  have hclaim12' : (Fintype.card H : ℤ) * ((Xi H ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') : ℤ) - (Xi H (ℓ - 2) A'' : ℤ)) -
      (Fintype.card H12 : ℤ) * ((Xi H12 ℓ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') : ℤ) - (Xi H12 (ℓ - 2) A'' : ℤ)) ≥
      (X12.card : ℤ) + (Y12.card : ℤ) := by
    push_cast at hclaim12; exact hclaim12
  have heq5_1 := dgm_descent_eq5 hℓ hν''_sum hSν''_ne hIH_lt rfl hH12_lt hD12_lt_S heq1_12 hclaim12'
    A11 A21 hA11_ne hA21_ne Finset.subset_union_left
  have heq5_2 := dgm_descent_eq5 hℓ hν''_sum hSν''_ne hIH_lt rfl hH12_lt hD12_lt_S heq1_12 hclaim12'
    A12 A22 hA12_ne hA22_ne Finset.subset_union_right
  -- Final covering inequalities for b₁ + H and b₂ + H!
  have hcov1 : (Fintype.card H : ℤ) ≤ (X12.card : ℤ) + ((A11 + subFinset H12).card : ℤ) + ((A22 + subFinset H12).card : ℤ) := by
    have hcov : (subFinset H).image (b₁ + ·) ⊆ X12 ∪ ((A11 + subFinset H12) ∪ (A22 + subFinset H12)) := by
      intro z hz
      by_cases hzm : z ∈ (A11 ∪ A22) + subFinset H12
      · apply Finset.mem_union_right
        rcases Finset.mem_add.mp hzm with ⟨x, hx, h, hh, rfl⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_left _ (Finset.add_mem_add hx1 hh)
        · exact Finset.mem_union_right _ (Finset.add_mem_add hx2 hh)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzm⟩)
    have h1 := Finset.card_le_card hcov
    rw [Finset.card_image_of_injective _ (add_right_injective b₁), card_subFinset] at h1
    have h2 := Finset.card_union_le X12 ((A11 + subFinset H12) ∪ (A22 + subFinset H12))
    have h3 := Finset.card_union_le (A11 + subFinset H12) (A22 + subFinset H12)
    omega
  have hcov2 : (Fintype.card H : ℤ) ≤ (Y12.card : ℤ) + ((A12 + subFinset H12).card : ℤ) + ((A21 + subFinset H12).card : ℤ) := by
    have hcov : (subFinset H).image (b₂ + ·) ⊆ Y12 ∪ ((A12 + subFinset H12) ∪ (A21 + subFinset H12)) := by
      intro z hz
      by_cases hzm : z ∈ (A12 ∪ A21) + subFinset H12
      · apply Finset.mem_union_right
        rcases Finset.mem_add.mp hzm with ⟨x, hx, h, hh, rfl⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_left _ (Finset.add_mem_add hx1 hh)
        · exact Finset.mem_union_right _ (Finset.add_mem_add hx2 hh)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzm⟩)
    have h1 := Finset.card_le_card hcov
    rw [Finset.card_image_of_injective _ (add_right_injective b₂), card_subFinset] at h1
    have h2 := Finset.card_union_le Y12 ((A12 + subFinset H12) ∪ (A21 + subFinset H12))
    have h3 := Finset.card_union_le (A12 + subFinset H12) (A21 + subFinset H12)
    omega
  have hH12_pos : (0 : ℤ) < (Fintype.card H12 : ℤ) := Nat.cast_pos.mpr Fintype.card_pos
  linarith

omit [Fintype G] [DecidableEq G] in
private lemma cosetCount_le_length (L : AddSubgroup G) (A : List (Finset G)) (Q : G ⧸ L) :
    cosetCount L A Q ≤ A.length := by
  induction A with
  | nil => simp [cosetCount]
  | cons X rest ih =>
    rw [cosetCount_cons, List.length_cons]
    split_ifs <;> omega

omit [DecidableEq G] in
private lemma Xi_eq_sum_card_image (L : AddSubgroup G) (A : List (Finset G)) {ℓ : ℕ}
    (hℓ : A.length ≤ ℓ) :
    Xi L ℓ A = (A.map (fun X => (X.image (QuotientAddGroup.mk' L)).card)).sum := by
  unfold Xi
  have hmin : ∀ Q : G ⧸ L, min ℓ (cosetCount L A Q) = cosetCount L A Q := fun Q =>
    min_eq_right ((cosetCount_le_length L A Q).trans hℓ)
  simp_rw [hmin]
  clear hmin
  induction A with
  | nil => simp [cosetCount]
  | cons X rest ih =>
    simp_rw [cosetCount_cons]
    rw [Finset.sum_add_distrib, ih (by simp at hℓ; omega), List.map_cons, List.sum_cons]
    congr 1
    rw [← Finset.card_filter]
    congr 1; ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rfl

/-- Special case (pages 8-9 of DeVos-Goddyn-Mohar 2009): `ℓ = A.length` and some `A_j` meets
    at least two `K`-cosets. -/
private lemma dgm_special_case (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ)
    (A : List (Finset G))
    (hℓ_eq : ∑ Q : G ⧸ K, μ Q = A.length)
    (hJ : stab (sigmaPat K μ A) = ⊥)
    (hsplit : ∃ j : Fin A.length, ∃ x ∈ A[j], ∃ y ∈ A[j], x - y ∉ K)
    (hIH : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L : List (Finset G)),
      ((sigmaPat K' μ' L).card < (sigmaPat K μ A).card ∨
       ((sigmaPat K' μ' L).card = (sigmaPat K μ A).card ∧
        (L.map Finset.card).sum < (A.map Finset.card).sum)) →
      DGMBound G K' μ' L) :
    DGMBound G K μ A := by
  intro hSne
  let ℓ := ∑ Q : G ⧸ K, μ Q
  have hℓ_len : ℓ = A.length := hℓ_eq
  let S := sigmaPat K μ A
  have hS_sub_K : ∀ s ∈ S, ∀ t ∈ S, s - t ∈ K := by
    have hc := sigmaPat_subset_coset K μ A
    intro s hs t ht
    have h1 := hc s hs; have h2 := hc t ht
    have : s - t = (s - ∑ Q, μ Q • Quotient.out Q) - (t - ∑ Q, μ Q • Quotient.out Q) := by abel
    rw [this]; exact K.sub_mem h1 h2
  let IsConv : Finset G → Prop := fun C =>
    C.Nonempty ∧ C ⊆ S ∧
      (C.card : ℤ) ≥ (Fintype.card (stab C) : ℤ) * ((Xi (stab C) ℓ A : ℤ) - (ℓ : ℤ) + 1) -
        (Fintype.card K : ℤ) * ((Xi K ℓ A : ℤ) - (ℓ : ℤ))
  -- Construct initial convergent C₀ = sigmaPat K μ A'
  obtain ⟨s₁, hs₁⟩ := hSne
  obtain ⟨I₁, a₁, hI₁_card, hI₁_mem, hI₁_μ, hs₁_sum⟩ := mem_sigmaPat.mp hs₁
  have hI₁_univ : I₁ = Finset.univ := Finset.eq_univ_of_card I₁ (by rw [hI₁_card, hℓ_eq, Fintype.card_fin])
  subst hI₁_univ
  let A' : List (Finset G) := (List.finRange A.length).map (fun i => A[i].filter (fun x => x - a₁ i ∈ K))
  have hA'_len : A'.length = A.length := by simp [A']
  let eA : Fin A'.length ≃ Fin A.length := finCongr hA'_len
  have hA'_get : ∀ i : Fin A.length, A'[eA.symm i] = A[i].filter (fun x => x - a₁ i ∈ K) := by
    intro i; simp [A', eA]
  have hA'_sub : ∀ i : Fin A.length, A'[eA.symm i] ⊆ A[i] := fun i => by
    rw [hA'_get i]; exact Finset.filter_subset _ _
  let C₀ := sigmaPat K μ A'
  have hC₀_sub_S : C₀ ⊆ S := by
    intro g hg
    obtain ⟨I, b, hIc, hIm, hIμ, rfl⟩ := mem_sigmaPat.mp hg
    refine mem_sigmaPat.mpr ⟨I.map eA.toEmbedding, fun j => b (eA.symm j), by rw [Finset.card_map, hIc], ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      have h1 := hIm i hi
      have h2 := hA'_sub (eA i)
      simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at h1 ⊢
      exact h2 (by simpa using h1)
    · intro Q
      rw [Finset.filter_map, Finset.card_map, ← hIμ Q]
      exact congrArg Finset.card (Finset.filter_congr fun i _ => by simp [Function.comp_apply])
    · rw [Finset.sum_map]; apply Finset.sum_congr rfl; intro i _; simp
  have hC₀_ne : C₀.Nonempty := by
    refine ⟨s₁, mem_sigmaPat.mpr ⟨Finset.univ, fun i => a₁ (eA i), by simp [hℓ_eq, hA'_len], ?_, ?_, ?_⟩⟩
    · intro i _
      have := hA'_get (eA i)
      simp only [Equiv.symm_apply_apply] at this
      rw [this]
      exact Finset.mem_filter.mpr ⟨hI₁_mem (eA i) (Finset.mem_univ _), by simp [K.zero_mem]⟩
    · intro Q
      rw [← hI₁_μ Q]
      exact Finset.card_bij (fun i _ => eA i) (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
        (fun _ _ _ _ h => eA.injective h)
        (fun j hj => ⟨eA.symm j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj, by simp⟩)
    · rw [← hs₁_sum]; exact Equiv.sum_comp eA a₁
  have hA'_sum_lt : (A'.map Finset.card).sum < (A.map Finset.card).sum := by
    have hsum_eq : ∀ L : List (Finset G), (L.map Finset.card).sum = ∑ i : Fin L.length, (L[i]).card := by
      intro L; induction L with
      | nil => simp
      | cons X rest ih =>
        rw [List.map_cons, List.sum_cons, ih]
        change X.card + ∑ i : Fin rest.length, (rest[i]).card = ∑ i : Fin (rest.length + 1), ((X :: rest)[i]).card
        rw [Fin.sum_univ_succ]; rfl
    rw [hsum_eq A', hsum_eq A]
    have hreidx : ∑ i : Fin A'.length, (A'[i]).card = ∑ i : Fin A.length, (A'[eA.symm i]).card :=
      (Equiv.sum_comp eA.symm (fun i => (A'[i]).card)).symm
    rw [hreidx]
    apply Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hA'_sub i))
    obtain ⟨j₀, x₀, hx₀, y₀, hy₀, hxy₀⟩ := hsplit
    refine ⟨j₀, Finset.mem_univ j₀, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA'_sub j₀, ?_⟩)⟩
    intro heq
    have hxA' : x₀ ∈ A[j₀].filter (fun x => x - a₁ j₀ ∈ K) := by rw [← hA'_get j₀, heq]; exact hx₀
    have hyA' : y₀ ∈ A[j₀].filter (fun x => x - a₁ j₀ ∈ K) := by rw [← hA'_get j₀, heq]; exact hy₀
    have hxK : x₀ - a₁ j₀ ∈ K := (Finset.mem_filter.mp hxA').2
    have hyK : y₀ - a₁ j₀ ∈ K := (Finset.mem_filter.mp hyA').2
    have : x₀ - y₀ = (x₀ - a₁ j₀) - (y₀ - a₁ j₀) := by abel
    exact hxy₀ (this ▸ K.sub_mem hxK hyK)
  have hC₀_conv : IsConv C₀ := by
    refine ⟨hC₀_ne, hC₀_sub_S, ?_⟩
    have hIH_C₀ : DGMBound G K μ A' := by
      apply hIH K μ A'
      rcases lt_or_eq_of_le (Finset.card_le_card hC₀_sub_S) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hA'_sum_lt⟩
    have hbd := hIH_C₀ hC₀_ne
    let H₀ := stab C₀
    have hH₀_le_K : H₀ ≤ K := by
      obtain ⟨c₀, hc₀⟩ := hC₀_ne
      exact stab_le_of_subset_coset ⟨c₀, hc₀⟩ (fun x hx => hS_sub_K x (hC₀_sub_S hx) c₀ (hC₀_sub_S hc₀))
    -- Xi K ℓ A' = ℓ because every A'_i is nonempty and lies in a single K-coset
    have hXiK_A' : Xi K ℓ A' = ℓ := by
      rw [Xi_eq_sum_card_image K A' (by rw [hA'_len, hℓ_len])]
      have h1 : ∀ i : Fin A.length, ((A[i].filter (fun x => x - a₁ i ∈ K)).image (QuotientAddGroup.mk' K)).card = 1 := by
        intro i
        have hsub1 : (A[i].filter (fun x => x - a₁ i ∈ K)).image (QuotientAddGroup.mk' K) = {(a₁ i : G ⧸ K)} := by
          ext Q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨x, ⟨_, hxK⟩, rfl⟩
            change (x : G ⧸ K) = (a₁ i : G ⧸ K)
            rw [QuotientAddGroup.eq]; have : -x + a₁ i = -(x - a₁ i) := by abel
            rw [this]; exact K.neg_mem hxK
          · rintro rfl
            exact ⟨a₁ i, ⟨hI₁_mem i (Finset.mem_univ i), by simp [K.zero_mem]⟩, rfl⟩
        rw [hsub1, Finset.card_singleton]
      have hmap : A'.map (fun X => (X.image (QuotientAddGroup.mk' K)).card) =
          (List.finRange A.length).map (fun _ => 1) := by
        simp only [A', List.map_map]; apply List.map_congr_left; intro i _; exact h1 i
      rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_finRange, hℓ_len]
    -- Compare |K| * (Xi K ℓ A - ℓ) ≥ |H₀| * (Xi H₀ ℓ A - Xi H₀ ℓ A')
    have hXi_diff : (Fintype.card K : ℤ) * ((Xi K ℓ A : ℤ) - (ℓ : ℤ)) ≥
        (Fintype.card H₀ : ℤ) * ((Xi H₀ ℓ A : ℤ) - (Xi H₀ ℓ A' : ℤ)) := by
      rw [Xi_eq_sum_card_image K A hℓ_len.ge,
          Xi_eq_sum_card_image H₀ A hℓ_len.ge,
          Xi_eq_sum_card_image H₀ A' (by rw [hA'_len, hℓ_len])]
      have hsum_eq : ∀ (f : Finset G → ℕ) (L : List (Finset G)), (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
        intro f L; induction L with
        | nil => simp
        | cons X rest ih =>
          rw [List.map_cons, List.sum_cons, ih]
          change f X + ∑ i : Fin rest.length, f rest[i] = ∑ i : Fin (rest.length + 1), f (X :: rest)[i]
          rw [Fin.sum_univ_succ]; rfl
      rw [hsum_eq _ A, hsum_eq _ A, hsum_eq _ A', hℓ_len]
      have hreidx : ∑ i : Fin A'.length, (A'[i].image (QuotientAddGroup.mk' H₀)).card =
          ∑ i : Fin A.length, ((A[i].filter (fun x => x - a₁ i ∈ K)).image (QuotientAddGroup.mk' H₀)).card := by
        rw [(Equiv.sum_comp eA.symm (fun i => (A'[i].image (QuotientAddGroup.mk' H₀)).card)).symm]
        apply Finset.sum_congr rfl; intro i _; rw [hA'_get i]
      rw [hreidx]
      have hterm : ∀ i : Fin A.length,
          (Fintype.card K : ℤ) * (((A[i].image (QuotientAddGroup.mk' K)).card : ℤ) - 1) ≥
          (Fintype.card H₀ : ℤ) * (((A[i].image (QuotientAddGroup.mk' H₀)).card : ℤ) -
            (((A[i].filter (fun x => x - a₁ i ∈ K)).image (QuotientAddGroup.mk' H₀)).card : ℤ)) := by
        intro i
        let Ai := A[i]
        let Ai' := Ai.filter (fun x => x - a₁ i ∈ K)
        let Bi := Ai \ Ai'
        have hBi_add_K : (Bi + subFinset K).card = Fintype.card K * ((Ai.image (QuotientAddGroup.mk' K)).card - 1) := by
          rw [card_add_subFinset Bi K]
          congr 1
          have hmem_ai : (a₁ i : G ⧸ K) ∈ Ai.image (QuotientAddGroup.mk' K) :=
            Finset.mem_image.mpr ⟨a₁ i, hI₁_mem i (Finset.mem_univ i), rfl⟩
          have himg_eq : Bi.image (QuotientAddGroup.mk' K) = (Ai.image (QuotientAddGroup.mk' K)).erase (a₁ i : G ⧸ K) := by
            ext Q; simp only [Finset.mem_image, Finset.mem_erase, Bi, Ai', Finset.mem_sdiff, Finset.mem_filter]
            constructor
            · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
              refine ⟨?_, ⟨x, hx, rfl⟩⟩
              intro hq
              have h1 : -x + a₁ i ∈ K := QuotientAddGroup.eq.mp hq
              have : x - a₁ i = -(-x + a₁ i) := by abel
              exact hnot ⟨hx, this ▸ K.neg_mem h1⟩
            · rintro ⟨hne, x, hx, rfl⟩
              refine ⟨x, ⟨hx, fun ⟨_, hxK⟩ => hne ?_⟩, rfl⟩
              change (x : G ⧸ K) = (a₁ i : G ⧸ K)
              rw [QuotientAddGroup.eq]; have : -x + a₁ i = -(x - a₁ i) := by abel
              rw [this]; exact K.neg_mem hxK
          rw [himg_eq, Finset.card_erase_of_mem hmem_ai]
        have hBi_le : (Bi + subFinset H₀).card ≤ (Bi + subFinset K).card :=
          Finset.card_le_card (Finset.add_subset_add_left (fun x hx => mem_subFinset.mpr (hH₀_le_K (mem_subFinset.mp hx))))
        have hdisj_img : Disjoint (Bi.image (QuotientAddGroup.mk' H₀)) (Ai'.image (QuotientAddGroup.mk' H₀)) := by
          rw [Finset.disjoint_left]
          intro R hR1 hR2
          rcases Finset.mem_image.mp hR1 with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hR2 with ⟨y, hy, hxy⟩
          have hxK : x - y ∈ K := by
            have h1 : -y + x ∈ H₀ := QuotientAddGroup.eq.mp hxy
            have : x - y = -y + x := by abel
            rw [this]; exact hH₀_le_K h1
          have hyK : y - a₁ i ∈ K := (Finset.mem_filter.mp hy).2
          have : x - a₁ i = (x - y) + (y - a₁ i) := by abel
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, this ▸ K.add_mem hxK hyK⟩)
        have hunion_img : Bi.image (QuotientAddGroup.mk' H₀) ∪ Ai'.image (QuotientAddGroup.mk' H₀) =
            Ai.image (QuotientAddGroup.mk' H₀) := by
          rw [← Finset.image_union, Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
        have hcard_union : (Bi.image (QuotientAddGroup.mk' H₀)).card + (Ai'.image (QuotientAddGroup.mk' H₀)).card =
            (Ai.image (QuotientAddGroup.mk' H₀)).card := by
          rw [← Finset.card_union_of_disjoint hdisj_img, hunion_img]
        have hBi_H0 : (Bi + subFinset H₀).card = Fintype.card H₀ * (Bi.image (QuotientAddGroup.mk' H₀)).card :=
          card_add_subFinset Bi H₀
        have hpos_K : 1 ≤ (Ai.image (QuotientAddGroup.mk' K)).card :=
          Finset.card_pos.mpr ⟨(a₁ i : G ⧸ K), Finset.mem_image.mpr ⟨a₁ i, hI₁_mem i (Finset.mem_univ i), rfl⟩⟩
        have hle_Z : (Fintype.card H₀ : ℤ) * ((Bi.image (QuotientAddGroup.mk' H₀)).card : ℤ) ≤
            (Fintype.card K : ℤ) * (((Ai.image (QuotientAddGroup.mk' K)).card - 1 : ℕ) : ℤ) := by
          exact_mod_cast (hBi_H0 ▸ hBi_add_K ▸ hBi_le)
        rw [Nat.cast_sub hpos_K] at hle_Z
        have hcard_Z : ((Bi.image (QuotientAddGroup.mk' H₀)).card : ℤ) =
            ((Ai.image (QuotientAddGroup.mk' H₀)).card : ℤ) - ((Ai'.image (QuotientAddGroup.mk' H₀)).card : ℤ) := by
          omega
        rw [hcard_Z] at hle_Z
        simpa [Ai, Ai'] using hle_Z
      have hsum_ineq := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_ineq
      push_cast at hsum_ineq ⊢
      linarith
    have hbd' : (C₀.card : ℤ) ≥ (Fintype.card H₀ : ℤ) * ((Xi H₀ ℓ A' : ℤ) - (ℓ : ℤ) + 1) -
        (Fintype.card K : ℤ) * ((Xi K ℓ A' : ℤ) - (ℓ : ℤ)) := hbd
    rw [hXiK_A'] at hbd'
    linarith
  -- Choose convergent C minimizing |stab C|
  have hconv_ne : (Finset.univ.filter IsConv).Nonempty := ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀_conv⟩⟩
  obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image (Finset.univ.filter IsConv) (fun X => Fintype.card (stab X)) hconv_ne
  have hC_conv : IsConv C := (Finset.mem_filter.mp hC_mem).2
  let H := stab C
  by_cases hHbot : H = ⊥
  · have hC_le_S : (C.card : ℤ) ≤ (S.card : ℤ) := Nat.cast_le.mpr (Finset.card_le_card hC_conv.2.1)
    have hbd := hC_conv.2.2
    rw [show stab C = H from rfl, hHbot] at hbd
    rw [hJ]
    linarith
  · -- H ≠ ⊥, so pick s₀ ∈ S and h_out ∈ H with h_out + s₀ ∉ S
    have hex_out : ∃ s₀ ∈ S, ∃ h_out ∈ H, h_out + s₀ ∉ S := by
      by_contra hall; push Not at hall
      have hH_le_J : H ≤ stab S := by
        intro h hh; rw [mem_stab_iff]; intro s hs; exact hall s hs h hh
      rw [hJ, le_bot_iff] at hH_le_J; exact hHbot hH_le_J
    obtain ⟨s₀, hs₀S, h_out, hh_out, h_notS⟩ := hex_out
    have hC_disj_s₀ : ∀ x ∈ C, x - s₀ ∉ H := by
      intro x hxC hxs
      have h1 : h_out - (x - s₀) ∈ H := H.sub_mem hh_out hxs
      have h2 := (mem_stab_iff.mp h1) x hxC
      have heq : (h_out - (x - s₀)) + x = h_out + s₀ := by abel
      rw [heq] at h2
      exact h_notS (hC_conv.2.1 h2)
    have hHK : H ≤ K := by
      obtain ⟨c, hc⟩ := hC_conv.1
      exact stab_le_of_subset_coset hC_conv.1 (fun x hx => hS_sub_K x (hC_conv.2.1 hx) c (hC_conv.2.1 hc))
    obtain ⟨I₀, b₀, hI₀_card, hI₀_mem, hI₀_μ, hs₀_sum⟩ := mem_sigmaPat.mp hs₀S
    have hI₀_univ : I₀ = Finset.univ := Finset.eq_univ_of_card I₀ (by rw [hI₀_card, hℓ_eq, Fintype.card_fin])
    subst hI₀_univ
    let ν : (G ⧸ H) → ℕ := fun R => (Finset.univ.filter (fun i : Fin A.length => (b₀ i : G ⧸ H) = R)).card
    have hν_sum : ∑ R : G ⧸ H, ν R = ℓ := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun i : Fin A.length => (b₀ i : G ⧸ H))
        (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hℓ_len]
    let D := sigmaPat H ν A
    have hD_ne : D.Nonempty := ⟨s₀, mem_sigmaPat.mpr ⟨Finset.univ, b₀, by rw [hν_sum, hI₀_card], hI₀_mem, fun _ => rfl, hs₀_sum⟩⟩
    have hD_sub_S : D ⊆ S := by
      intro g hg
      obtain ⟨I, b, hIc, hIm, hIν, rfl⟩ := mem_sigmaPat.mp hg
      refine mem_sigmaPat.mpr ⟨I, b, by rw [hIc, hν_sum], hIm, ?_, rfl⟩
      intro Q
      let proj : (G ⧸ H) → (G ⧸ K) := QuotientAddGroup.map H K (AddMonoidHom.id G) (by simpa using hHK)
      have hfib : ∀ (T : Finset (Fin A.length)) (f : Fin A.length → G),
          (T.filter (fun i => (f i : G ⧸ K) = Q)).card =
          ∑ R ∈ Finset.univ.filter (fun R : G ⧸ H => proj R = Q), (T.filter (fun i => (f i : G ⧸ H) = R)).card := by
        intro T f
        have h1 := Finset.card_eq_sum_card_fiberwise (s := T.filter (fun i => (f i : G ⧸ K) = Q))
          (f := fun i => (f i : G ⧸ H))
          (t := Finset.univ.filter (fun R : G ⧸ H => proj R = Q)) (fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        rw [h1]
        apply Finset.sum_congr rfl; intro R hR; congr 1; ext i
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hi, _⟩, h⟩ => ⟨hi, h⟩, fun ⟨hi, h⟩ => ⟨⟨hi, by rw [← (Finset.mem_filter.mp hR).2, ← h]; rfl⟩, h⟩⟩
      rw [hfib I b, ← hI₀_μ Q, hfib Finset.univ b₀]
      apply Finset.sum_congr rfl; intro R _; exact hIν R
    have hD_coset : ∀ d ∈ D, d - s₀ ∈ H := by
      have hc := sigmaPat_subset_coset H ν A
      have hs₀D : s₀ ∈ D := mem_sigmaPat.mpr ⟨Finset.univ, b₀, by rw [hν_sum, hI₀_card], hI₀_mem, fun _ => rfl, hs₀_sum⟩
      intro d hd
      have h1 := hc d hd; have h2 := hc s₀ hs₀D
      have : d - s₀ = (d - ∑ Q, ν Q • Quotient.out Q) - (s₀ - ∑ Q, ν Q • Quotient.out Q) := by abel
      rw [this]; exact H.sub_mem h1 h2
    have hdisj : Disjoint C D := Finset.disjoint_left.mpr (fun x hxC hxD => hC_disj_s₀ x hxC (hD_coset x hxD))
    have hD_lt_S : D.card < S.card := by
      have hle := Finset.card_le_card (Finset.union_subset hC_conv.2.1 hD_sub_S)
      rw [Finset.card_union_of_disjoint hdisj] at hle
      have hCpos : 0 < C.card := Finset.card_pos.mpr hC_conv.1
      omega
    have hH'_lt : stab D < H := by
      apply lt_of_le_of_ne (stab_le_of_subset_coset hD_ne hD_coset)
      intro heq
      obtain ⟨d₀, hd₀⟩ := hD_ne
      have h1 : (h_out + s₀) - d₀ ∈ H := by
        have : h_out + s₀ - d₀ = h_out - (d₀ - s₀) := by abel
        rw [this]; exact H.sub_mem hh_out (hD_coset d₀ hd₀)
      rw [← heq] at h1
      have hmem := (mem_stab_iff.mp h1) d₀ hd₀
      have : (h_out + s₀ - d₀) + d₀ = h_out + s₀ := by abel
      rw [this] at hmem; exact h_notS (hD_sub_S hmem)
    have hstab_union : stab (C ∪ D) = stab D :=
      stab_union_disjoint_coset (le_refl H) hD_ne hD_coset hC_disj_s₀ hH'_lt
    have hD_bd := hIH H ν A (Or.inl hD_lt_S) hD_ne
    rw [hν_sum] at hD_bd
    have hCD_conv : IsConv (C ∪ D) := by
      refine ⟨hC_conv.1.mono Finset.subset_union_left, Finset.union_subset hC_conv.2.1 hD_sub_S, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hstab_union]
      have hC_bd := hC_conv.2.2
      have hH_pos : (0 : ℤ) ≤ (Fintype.card H : ℤ) := Nat.cast_nonneg _
      push_cast; linarith
    have hmin_le := hC_min (C ∪ D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCD_conv⟩)
    rw [hstab_union] at hmin_le
    have hlt_card : Fintype.card (stab D) < Fintype.card H := by
      rw [← card_subFinset, ← card_subFinset]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => mem_subFinset.mpr (hH'_lt.le (mem_subFinset.mp hx)), fun heq => hH'_lt.ne ?_⟩
      ext x; rw [← mem_subFinset, heq, mem_subFinset]
    have hCH : Fintype.card (stab C) = Fintype.card H := rfl
    omega

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private lemma perm_cons_eraseIdx {α : Type} (L : List α) (i : Fin L.length) :
    L.Perm (L[i] :: L.eraseIdx i.val) := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons X rest ih =>
    rcases i with ⟨_ | k, hk⟩
    · exact List.Perm.refl _
    · have hk' : k < rest.length := by simp at hk; omega
      have h1 : rest.Perm (rest[k]'hk' :: rest.eraseIdx k) := ih ⟨k, hk'⟩
      have h2 : (X :: rest).Perm (X :: rest[k]'hk' :: rest.eraseIdx k) := h1.cons X
      exact h2.trans (List.Perm.swap _ _ _)

private lemma sigmaPat_subset_cons_tail (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ)
    (X : Finset G) (L : List (Finset G)) :
    sigmaPat K μ L ⊆ sigmaPat K μ (X :: L) := by
  intro g hg
  obtain ⟨I, b, hIc, hIm, hIμ, rfl⟩ := mem_sigmaPat.mp hg
  let sh : Fin L.length ↪ Fin (X :: L).length :=
    ⟨fun k => ⟨k.val + 1, by simp⟩, fun a b h => by ext; have := congrArg Fin.val h; dsimp at this; omega⟩
  let b' : Fin (X :: L).length → G := fun j =>
    if h : 1 ≤ j.val then b ⟨j.val - 1, by have := j.isLt; simp at this; omega⟩ else 0
  have hsh_val : ∀ k : Fin L.length, (sh k).val = k.val + 1 := fun _ => rfl
  have hb' : ∀ k : Fin L.length, b' (sh k) = b k := by
    intro k
    have h1 : 1 ≤ (sh k).val := by rw [hsh_val k]; omega
    have hlt : (sh k).val - 1 < L.length := by rw [hsh_val k]; omega
    have hval : (⟨(sh k).val - 1, hlt⟩ : Fin L.length) = k := by
      apply Fin.ext; dsimp only; rw [hsh_val k]; omega
    simp only [b', h1, ↓reduceDIte]
    exact congrArg b hval
  refine mem_sigmaPat.mpr ⟨I.map sh, b', by rw [Finset.card_map, hIc], ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
    rw [hb' k]; exact hIm k hk
  · intro Q
    rw [Finset.filter_map, Finset.card_map, ← hIμ Q]
    exact congrArg Finset.card (Finset.filter_congr fun k _ => by simp [Function.comp_apply, hb' k])
  · rw [Finset.sum_map]; apply Finset.sum_congr rfl; intro k _; exact hb' k

private lemma sigmaPat_mono_head (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ)
    {X Y : Finset G} (hXY : X ⊆ Y) (L : List (Finset G)) :
    sigmaPat K μ (X :: L) ⊆ sigmaPat K μ (Y :: L) := by
  intro g hg
  obtain ⟨I, b, hIc, hIm, hIμ, rfl⟩ := mem_sigmaPat.mp hg
  refine mem_sigmaPat.mpr ⟨I, b, hIc, ?_, hIμ, rfl⟩
  intro i hi
  rcases i with ⟨_ | k, hk⟩
  · exact hXY (hIm ⟨0, hk⟩ hi)
  · exact hIm ⟨k + 1, hk⟩ hi

private lemma dgm_prep_lt (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ)
    (A : List (Finset G))
    (hℓ_ge2 : 2 ≤ ∑ Q : G ⧸ K, μ Q)
    (hℓ_lt : ∑ Q : G ⧸ K, μ Q < A.length)
    (hA_ne : ∀ X ∈ A, X.Nonempty)
    (hJ : stab (sigmaPat K μ A) = ⊥)
    (hIH_lt : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L : List (Finset G)),
      (sigmaPat K' μ' L).card < (sigmaPat K μ A).card → DGMBound G K' μ' L)
    (hIH_sum : ∀ (L : List (Finset G)),
      (sigmaPat K μ L).card = (sigmaPat K μ A).card →
      (L.map Finset.card).sum < (A.map Finset.card).sum → DGMBound G K μ L)
    (hIH_sq : ∀ (L : List (Finset G)),
      (sigmaPat K μ L).card = (sigmaPat K μ A).card →
      (L.map Finset.card).sum = (A.map Finset.card).sum →
      (A.map (fun X => X.card ^ 2)).sum < (L.map (fun X => X.card ^ 2)).sum →
      DGMBound G K μ L) :
    DGMBound G K μ A := by
  intro hSne
  let ℓ := ∑ Q : G ⧸ K, μ Q
  let del : Fin A.length → List (Finset G) := fun i => A.eraseIdx i.val
  have hdel_ne : (Finset.univ.filter (fun i : Fin A.length => (sigmaPat K μ (del i)).Nonempty)).Nonempty := by
    obtain ⟨s, hs⟩ := hSne
    obtain ⟨I, b, hIc, hIm, hIμ, rfl⟩ := mem_sigmaPat.mp hs
    have hnot_univ : I ≠ Finset.univ := by
      intro heq; rw [heq, Finset.card_univ, Fintype.card_fin] at hIc; omega
    obtain ⟨i₀, hi₀_not⟩ : ∃ i₀ : Fin A.length, i₀ ∉ I := by
      by_contra hall; push Not at hall
      exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
    refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hperm0 : A.Perm (A[i₀] :: del i₀) := perm_cons_eraseIdx A i₀
    -- Show ∑ i ∈ I, b i ∈ sigmaPat K μ (del i₀) via order-preserving embedding
    have hlen_del : (del i₀).length + 1 = A.length := by
      simp [del, List.length_eraseIdx_of_lt i₀.isLt]; omega
    let emb : Fin (del i₀).length ↪ Fin A.length :=
      ⟨fun k => if k.val < i₀.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩,
       fun a b hab => by
         have hval := congrArg Fin.val hab
         dsimp only at hval
         apply Fin.ext
         by_cases ha : a.val < i₀.val <;> by_cases hb : b.val < i₀.val <;> simp only [ha, hb, ↓reduceIte] at hval <;> omega⟩
    have hemb_val : ∀ k : Fin (del i₀).length, (emb k).val = if k.val < i₀.val then k.val else k.val + 1 := by
      intro k
      change (if k.val < i₀.val then (⟨k.val, by omega⟩ : Fin A.length) else ⟨k.val + 1, by omega⟩).val = _
      split_ifs <;> rfl
    have hemb_get : ∀ k : Fin (del i₀).length, (del i₀)[k] = A[emb k] := by
      intro k
      change (A.eraseIdx i₀.val)[k.val] = A[(emb k).val]
      by_cases hlt : k.val < i₀.val
      · simp only [List.getElem_eraseIdx, hlt, ↓reduceDIte]
        congr 1; rw [hemb_val k, if_pos hlt]
      · simp only [List.getElem_eraseIdx, hlt, ↓reduceDIte]
        congr 1; rw [hemb_val k, if_neg hlt]
    have hI_sub : ∀ i ∈ I, ∃ k : Fin (del i₀).length, emb k = i := by
      intro i hi
      have hne : i ≠ i₀ := fun heq => hi₀_not (heq ▸ hi)
      by_cases hlt : i.val < i₀.val
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        apply Fin.ext; rw [hemb_val]; dsimp only; rw [if_pos hlt]
      · have hgt : i₀.val < i.val := by
          have : i.val ≠ i₀.val := fun h => hne (Fin.ext h)
          omega
        refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        apply Fin.ext; rw [hemb_val]; dsimp only
        have hnot : ¬ i.val - 1 < i₀.val := by omega
        rw [if_neg hnot]; omega
    let I' : Finset (Fin (del i₀).length) := I.preimage emb (fun _ _ _ _ h => emb.injective h)
    have hmap : I'.map emb = I := by
      ext i; simp only [Finset.mem_map]
      exact ⟨by rintro ⟨k, hk, rfl⟩; exact Finset.mem_preimage.mp hk,
        fun hi => by obtain ⟨k, rfl⟩ := hI_sub i hi; exact ⟨k, Finset.mem_preimage.mpr hi, rfl⟩⟩
    refine ⟨∑ i ∈ I, b i, mem_sigmaPat.mpr ⟨I', fun k => b (emb k), ?_, ?_, ?_, ?_⟩⟩
    · have := congrArg Finset.card hmap; rw [Finset.card_map] at this; rw [this, hIc]
    · intro k hk; rw [hemb_get k]; exact hIm (emb k) (Finset.mem_preimage.mp hk)
    · intro Q
      rw [← hIμ Q, ← hmap, Finset.filter_map, Finset.card_map]; rfl
    · rw [← hmap, Finset.sum_map]
  obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := Finset.exists_min_image _ (fun i : Fin A.length => (A[i]).card) hdel_ne
  have hrest_ne : (sigmaPat K μ (del i₁)).Nonempty := (Finset.mem_filter.mp hi₁_mem).2
  let A₁ := A[i₁]
  let rest := del i₁
  have hperm1 : A.Perm (A₁ :: rest) := perm_cons_eraseIdx A i₁
  have hrest_len : rest.length + 1 = A.length := by
    simp [rest, del, List.length_eraseIdx_of_lt i₁.isLt]; omega
  by_cases hall_sub : ∀ j : Fin rest.length, A₁ ⊆ rest[j]
  · -- Case 1: A₁ ⊆ X for every X in rest -> drop A₁ and apply hIH_sum!
    have hsig_eq : sigmaPat K μ (A₁ :: rest) = sigmaPat K μ rest := by
      apply Finset.Subset.antisymm _ (sigmaPat_subset_cons_tail K μ A₁ rest)
      intro g hg
      obtain ⟨I, b, hIc, hIm, hIμ, rfl⟩ := mem_sigmaPat.mp hg
      let idx0 : Fin (A₁ :: rest).length := ⟨0, by simp⟩
      have hex_not : ∃ j : Fin (A₁ :: rest).length, j ∉ I := by
        by_contra hall; push Not at hall
        have h1 : I = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [h1, Finset.card_univ, Fintype.card_fin, List.length_cons] at hIc; omega
      let sh : Fin rest.length ↪ Fin (A₁ :: rest).length :=
        ⟨fun k => ⟨k.val + 1, by simp⟩, fun a b h => by ext; have := congrArg Fin.val h; dsimp at this; omega⟩
      have hsh_val : ∀ k : Fin rest.length, (sh k).val = k.val + 1 := fun _ => rfl
      by_cases h0 : idx0 ∈ I
      · obtain ⟨j₀, hj₀_not⟩ := hex_not
        have hj₀_ne0 : j₀ ≠ idx0 := fun heq => hj₀_not (heq ▸ h0)
        have hj₀_pos : 1 ≤ j₀.val := by
          have : j₀.val ≠ 0 := fun h => hj₀_ne0 (Fin.ext h)
          omega
        have hj₀_lt : j₀.val - 1 < rest.length := by have := j₀.isLt; simp at this; omega
        let k₀ : Fin rest.length := ⟨j₀.val - 1, hj₀_lt⟩
        have hsh_k0 : sh k₀ = j₀ := by apply Fin.ext; rw [hsh_val k₀]; dsimp only [k₀]; omega
        let I' : Finset (Fin (A₁ :: rest).length) := insert j₀ (I.erase idx0)
        let b' : Fin (A₁ :: rest).length → G := fun j => if j = j₀ then b idx0 else b j
        have hj₀_not_er : j₀ ∉ I.erase idx0 := fun hm => hj₀_not (Finset.mem_of_mem_erase hm)
        have h0_not_I' : idx0 ∉ I' := by simp [I', hj₀_ne0.symm]
        have hI'_pre : (I'.preimage sh (fun _ _ _ _ h => sh.injective h)).map sh = I' := by
          ext j; simp only [Finset.mem_map]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact Finset.mem_preimage.mp hk
          · intro hj
            have hne0 : j ≠ idx0 := fun heq => h0_not_I' (heq ▸ hj)
            have hpos : 1 ≤ j.val := by have : j.val ≠ 0 := fun h => hne0 (Fin.ext h); omega
            have hjlt : j.val - 1 < rest.length := by have := j.isLt; simp at this; omega
            have heq : sh ⟨j.val - 1, hjlt⟩ = j := by apply Fin.ext; rw [hsh_val]; dsimp only; omega
            exact ⟨⟨j.val - 1, hjlt⟩, Finset.mem_preimage.mpr (heq.symm ▸ hj), heq⟩
        refine mem_sigmaPat.mpr ⟨I'.preimage sh (fun _ _ _ _ h => sh.injective h), fun k => b' (sh k), ?_, ?_, ?_, ?_⟩
        · have h1 := congrArg Finset.card hI'_pre; rw [Finset.card_map] at h1
          rw [h1]; dsimp only [I']
          rw [Finset.card_insert_of_notMem hj₀_not_er, Finset.card_erase_of_mem h0, hIc]
          have : 1 ≤ ∑ Q : G ⧸ K, μ Q := by omega
          omega
        · intro k hk
          have hk' : sh k ∈ I' := Finset.mem_preimage.mp hk
          dsimp only
          rcases Finset.mem_insert.mp hk' with heq | hmem
          · rw [heq]; simp only [b', ↓reduceIte]
            have hkeq : k = k₀ := sh.injective (heq.trans hsh_k0.symm)
            rw [hkeq]
            exact hall_sub k₀ (hIm idx0 h0)
          · have hne : sh k ≠ j₀ := fun h => hj₀_not_er (h ▸ hmem)
            simp only [b', hne, ↓reduceIte]
            exact hIm (sh k) (Finset.mem_of_mem_erase hmem)
        · intro Q
          rw [← hIμ Q]
          have h1 : ((I'.preimage sh (fun _ _ _ _ h => sh.injective h)).filter (fun k => (b' (sh k) : G ⧸ K) = Q)).card =
              (I'.filter (fun j => (b' j : G ⧸ K) = Q)).card := by
            rw [← hI'_pre, Finset.filter_map, Finset.card_map]
            exact congrArg Finset.card (by ext k; simp [Function.comp_apply])
          rw [h1]
          have hbi : (I'.filter (fun j => (b' j : G ⧸ K) = Q)).card = (I.filter (fun j => (b j : G ⧸ K) = Q)).card := by
            apply Finset.card_bij (fun j _ => if j = j₀ then idx0 else j)
            · intro j hj
              obtain ⟨hjI', hjb'⟩ := Finset.mem_filter.mp hj
              split_ifs with heq
              · subst heq; simp only [b', ↓reduceIte] at hjb'; exact Finset.mem_filter.mpr ⟨h0, hjb'⟩
              · simp only [b', heq, ↓reduceIte] at hjb'
                have hjI := Finset.mem_of_mem_erase (by rcases Finset.mem_insert.mp hjI' with rfl | hm; exact absurd rfl heq; exact hm)
                exact Finset.mem_filter.mpr ⟨hjI, hjb'⟩
            · intro a ha b1 hb hab
              have haI' := (Finset.mem_filter.mp ha).1
              have hbI' := (Finset.mem_filter.mp hb).1
              split_ifs at hab with h1 h2 h2
              · exact h1.trans h2.symm
              · exfalso; exact h0_not_I' (hab ▸ hbI')
              · exfalso; exact h0_not_I' (hab.symm ▸ haI')
              · exact hab
            · intro j hj
              obtain ⟨hjI, hjb⟩ := Finset.mem_filter.mp hj
              by_cases hj0 : j = idx0
              · subst hj0
                refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by simpa [b'] using hjb⟩, by simp⟩
              · have hjne : j ≠ j₀ := fun h => hj₀_not (h ▸ hjI)
                refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj0, hjI⟩), by simpa [b', hjne] using hjb⟩, by simp [hjne]⟩
          exact hbi
        · rw [← Finset.sum_map _ sh b', hI'_pre]
          dsimp only [I']
          rw [Finset.sum_insert hj₀_not_er]
          have hrest_sum : ∑ j ∈ I.erase idx0, b' j = ∑ j ∈ I.erase idx0, b j := by
            apply Finset.sum_congr rfl; intro j hj
            have hne : j ≠ j₀ := fun h => hj₀_not_er (h ▸ hj)
            simp [b', hne]
          rw [hrest_sum, show b' j₀ = b idx0 by simp [b'], Finset.add_sum_erase I b h0]
      · -- 0 ∉ I: pull back directly
        have hI_pre : (I.preimage sh (fun _ _ _ _ h => sh.injective h)).map sh = I := by
          ext j; simp only [Finset.mem_map]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact Finset.mem_preimage.mp hk
          · intro hj
            have hne0 : j ≠ idx0 := fun heq => h0 (heq ▸ hj)
            have hpos : 1 ≤ j.val := by have : j.val ≠ 0 := fun h => hne0 (Fin.ext h); omega
            have hjlt : j.val - 1 < rest.length := by have := j.isLt; simp at this; omega
            have heq : sh ⟨j.val - 1, hjlt⟩ = j := by apply Fin.ext; rw [hsh_val]; dsimp only; omega
            exact ⟨⟨j.val - 1, hjlt⟩, Finset.mem_preimage.mpr (heq.symm ▸ hj), heq⟩
        refine mem_sigmaPat.mpr ⟨I.preimage sh (fun _ _ _ _ h => sh.injective h), fun k => b (sh k), ?_, ?_, ?_, ?_⟩
        · have h1 := congrArg Finset.card hI_pre; rw [Finset.card_map] at h1; rw [h1, hIc]
        · intro k hk; exact hIm (sh k) (Finset.mem_preimage.mp hk)
        · intro Q
          rw [← hIμ Q, ← hI_pre, Finset.filter_map, Finset.card_map]
          exact congrArg Finset.card (by ext k; simp [Function.comp_apply])
        · rw [← Finset.sum_map _ sh b, hI_pre]
    have hXi_eq : ∀ L : AddSubgroup G, Xi L ℓ (A₁ :: rest) = Xi L ℓ rest := by
      intro L; unfold Xi
      apply Finset.sum_congr rfl; intro Q _
      rw [cosetCount_cons]
      by_cases hQ : ∃ x ∈ A₁, (x : G ⧸ L) = Q
      · obtain ⟨x, hxA₁, hxQ⟩ := hQ
        have hfull : cosetCount L rest Q = rest.length := by
          have hallQ : ∀ X ∈ rest, ∃ y ∈ X, (y : G ⧸ L) = Q := by
            intro X hX
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hX
            exact ⟨x, hall_sub ⟨j, hj⟩ hxA₁, hxQ⟩
          have haux : ∀ R : List (Finset G), (∀ X ∈ R, ∃ y ∈ X, (y : G ⧸ L) = Q) → cosetCount L R Q = R.length := by
            intro R; induction R with
            | nil => intro _; simp [cosetCount]
            | cons Y tl ih =>
              intro hR
              rw [cosetCount_cons, List.length_cons,
                if_pos (hR Y (List.mem_cons_self ..)),
                ih (fun Z hZ => hR Z (List.mem_cons_of_mem _ hZ))]
              omega
          exact haux rest hallQ
        rw [if_pos ⟨x, hxA₁, hxQ⟩, hfull]
        have hle : ℓ ≤ rest.length := by omega
        rw [min_eq_left (by omega), min_eq_left hle]
      · rw [if_neg hQ, zero_add]
    have hsig_A : sigmaPat K μ A = sigmaPat K μ rest := (sigmaPat_perm hperm1).trans hsig_eq
    have hsum_lt : (rest.map Finset.card).sum < (A.map Finset.card).sum := by
      have h1 : (A.map Finset.card).sum = ((A₁ :: rest).map Finset.card).sum :=
        (hperm1.map Finset.card).sum_eq
      rw [h1, List.map_cons, List.sum_cons]
      have hA1_pos : 0 < A₁.card := Finset.card_pos.mpr (hA_ne A₁ (List.getElem_mem _))
      omega
    have hbd := hIH_sum rest (congrArg Finset.card hsig_A.symm) hsum_lt (hsig_A ▸ hSne)
    rw [← hsig_A] at hbd
    rw [Xi_perm hperm1, Xi_perm hperm1, hXi_eq _, hXi_eq _]
    exact hbd
  · -- Case 2: ∃ j₂, ¬(A₁ ⊆ rest[j₂]) -> apply dgm_general_descent!
    push Not at hall_sub
    obtain ⟨j₂, hj₂_not⟩ := hall_sub
    let A₂ := rest[j₂]
    let A'' := rest.eraseIdx j₂.val
    have hperm_rest : rest.Perm (A₂ :: A'') := perm_cons_eraseIdx rest j₂
    have hperm2 : A.Perm (A₁ :: A₂ :: A'') := hperm1.trans (hperm_rest.cons A₁)
    -- Show ¬(A₂ ⊆ A₁) by minimality of i₁
    have hnot_sub21 : ¬ (A₂ ⊆ A₁) := by
      intro h21
      have hne_A1A'' : (sigmaPat K μ (A₁ :: A'')).Nonempty := by
        have h1 : (sigmaPat K μ (A₂ :: A'')).Nonempty := by
          rwa [← sigmaPat_perm hperm_rest]
        exact h1.mono (sigmaPat_mono_head K μ h21 A'')
      have hA₂_mem : A₂ ∈ A := hperm2.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      obtain ⟨i₂, hi₂_lt, hi₂_eq⟩ := List.mem_iff_getElem.mp hA₂_mem
      let idx2 : Fin A.length := ⟨i₂, hi₂_lt⟩
      have hA_idx2 : A[idx2] = A₂ := hi₂_eq
      have hperm_del2 : (del idx2).Perm (A₁ :: A'') := by
        have h1 : (A₂ :: del idx2).Perm A := by rw [← hA_idx2]; exact (perm_cons_eraseIdx A idx2).symm
        have h2 : (A₂ :: del idx2).Perm (A₂ :: A₁ :: A'') := (h1.trans hperm2).trans (List.Perm.swap A₂ A₁ A'')
        exact h2.cons_inv
      have hne_del2 : (sigmaPat K μ (del idx2)).Nonempty := by
        rwa [sigmaPat_perm hperm_del2]
      have hcard_le : A₁.card ≤ A₂.card := by
        have := hi₁_min idx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_del2⟩)
        simpa [A₁, hA_idx2] using this
      exact hj₂_not (Finset.eq_of_subset_of_card_le h21 hcard_le).symm.subset
    -- Show Σ^μ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') is nonempty
    have hA'_ne : (sigmaPat K μ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'')).Nonempty := by
      have h1 : (sigmaPat K μ (A₂ :: A'')).Nonempty := by rwa [← sigmaPat_perm hperm_rest]
      have h2 : sigmaPat K μ (A₂ :: A'') ⊆ sigmaPat K μ ((A₁ ∪ A₂) :: A'') :=
        sigmaPat_mono_head K μ Finset.subset_union_right A''
      have h3 : sigmaPat K μ ((A₁ ∪ A₂) :: A'') ⊆ sigmaPat K μ ((A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A'') :=
        sigmaPat_subset_cons_tail K μ (A₁ ∩ A₂) ((A₁ ∪ A₂) :: A'')
      exact (h1.mono h2).mono h3
    -- Show DGMBound holds for A' = (A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A''
    let A' := (A₁ ∩ A₂) :: (A₁ ∪ A₂) :: A''
    have hS'_sub : sigmaPat K μ A' ⊆ sigmaPat K μ (A₁ :: A₂ :: A'') :=
      sigmaPat_union_inter_subset K μ A₁ A₂ A''
    have hS_eq : sigmaPat K μ A = sigmaPat K μ (A₁ :: A₂ :: A'') := sigmaPat_perm hperm2
    have hIH_A' : DGMBound G K μ A' := by
      rcases lt_or_eq_of_le (Finset.card_le_card hS'_sub) with hlt | heq
      · exact hIH_lt K μ A' (by rw [hS_eq]; exact hlt)
      · apply hIH_sq A' (by rw [hS_eq]; exact heq)
        · rw [(hperm2.map Finset.card).sum_eq]
          simp only [A', List.map_cons, List.sum_cons]
          have := Finset.card_union_add_card_inter A₁ A₂
          omega
        · rw [(hperm2.map (fun X => X.card ^ 2)).sum_eq]
          simp only [A', List.map_cons, List.sum_cons]
          have h1 : (A₁ \ A₂).Nonempty := Finset.sdiff_nonempty.mpr hj₂_not
          have h2 : (A₂ \ A₁).Nonempty := Finset.sdiff_nonempty.mpr hnot_sub21
          have ha : 1 ≤ (A₁ \ A₂).card := Finset.card_pos.mpr h1
          have hb : 1 ≤ (A₂ \ A₁).card := Finset.card_pos.mpr h2
          have hA1 : A₁.card = (A₁ \ A₂).card + (A₁ ∩ A₂).card := by
            have := Finset.card_sdiff_add_card_inter A₁ A₂; omega
          have hA2 : A₂.card = (A₂ \ A₁).card + (A₁ ∩ A₂).card := by
            have := Finset.card_sdiff_add_card_inter A₂ A₁
            rw [Finset.inter_comm] at this; omega
          have hU : (A₁ ∪ A₂).card = (A₁ \ A₂).card + (A₂ \ A₁).card + (A₁ ∩ A₂).card := by
            have := Finset.card_union_add_card_inter A₁ A₂; omega
          nlinarith
    have hdesc := dgm_general_descent K μ A₁ A₂ A'' hℓ_ge2 (by rw [← hS_eq]; exact hJ) hA'_ne hIH_A'
      (fun K' μ' L hlt => hIH_lt K' μ' L (by rw [hS_eq]; exact hlt))
      (by rw [← hS_eq]; exact hSne)
    rw [← hS_eq] at hdesc
    rw [Xi_perm hperm2, Xi_perm hperm2]
    exact hdesc

/-- Preparation for `ℓ = A.length` when every `A_i` lies in a single `K`-coset (pages 9-10). -/
private lemma dgm_prep_eq (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ)
    (A : List (Finset G))
    (hℓ_ge2 : 2 ≤ ∑ Q : G ⧸ K, μ Q)
    (hℓ_eq : ∑ Q : G ⧸ K, μ Q = A.length)
    (hA_ne : ∀ X ∈ A, X.Nonempty)
    (hJ : stab (sigmaPat K μ A) = ⊥)
    (hcos : ∀ j : Fin A.length, ∀ x ∈ A[j], ∀ y ∈ A[j], x - y ∈ K)
    (hIH_lt : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L : List (Finset G)),
      (sigmaPat K' μ' L).card < (sigmaPat K μ A).card → DGMBound G K' μ' L)
    (hIH_sum : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L : List (Finset G)),
      (sigmaPat K' μ' L).card = (sigmaPat K μ A).card →
      (L.map Finset.card).sum < (A.map Finset.card).sum → DGMBound G K' μ' L)
    (hIH_sq : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L : List (Finset G)),
      (sigmaPat K' μ' L).card = (sigmaPat K μ A).card →
      (L.map Finset.card).sum = (A.map Finset.card).sum →
      (A.map (fun X => X.card ^ 2)).sum < (L.map (fun X => X.card ^ 2)).sum →
      DGMBound G K' μ' L) :
    DGMBound G K μ A := by
  intro hSne
  let ℓ := ∑ Q : G ⧸ K, μ Q
  have hℓ_len : ℓ = A.length := hℓ_eq
  have : Subsingleton (G ⧸ (⊤ : AddSubgroup G)) := QuotientAddGroup.subsingleton_quotient_top
  have : Unique (G ⧸ (⊤ : AddSubgroup G)) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  have hμtop_sum : ∀ k : ℕ, (∑ _ : G ⧸ (⊤ : AddSubgroup G), k) = k := fun k => by simp
  -- Step 1: sigmaPat K μ A = sigmaPat ⊤ (fun _ => ℓ) A and Xi K ℓ A = ℓ
  have hsig_top : sigmaPat K μ A = sigmaPat ⊤ (fun _ => ℓ) A := by
    obtain ⟨s₀, hs₀⟩ := hSne
    obtain ⟨I₀, b₀, hI₀_card, hI₀_mem, hI₀_μ, _⟩ := mem_sigmaPat.mp hs₀
    have hI₀_univ : I₀ = Finset.univ := Finset.eq_univ_of_card I₀ (by rw [hI₀_card, hℓ_eq, Fintype.card_fin])
    subst hI₀_univ
    ext g; simp only [mem_sigmaPat]
    constructor
    · rintro ⟨I, b, hIc, hIm, _, rfl⟩
      refine ⟨I, b, by rw [hμtop_sum]; exact hIc, hIm, fun Q => ?_, rfl⟩
      have hq : ∀ i : Fin A.length, ((b i : G) : G ⧸ (⊤ : AddSubgroup G)) = Q := fun _ => Subsingleton.elim _ _
      simp [hq, hIc, ℓ]
    · rintro ⟨I, b, hIc, hIm, _, rfl⟩
      have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by rw [hIc, hμtop_sum, hℓ_len, Fintype.card_fin])
      subst hIu
      refine ⟨Finset.univ, b, by rw [Finset.card_univ, Fintype.card_fin, ← hℓ_eq], hIm, fun Q => ?_, rfl⟩
      rw [← hI₀_μ Q]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsame : (b i : G ⧸ K) = (b₀ i : G ⧸ K) := by
        rw [QuotientAddGroup.eq]
        have h1 : b₀ i - b i ∈ K := hcos i (b₀ i) (hI₀_mem i (Finset.mem_univ i)) (b i) (hIm i (Finset.mem_univ i))
        have : -b i + b₀ i = b₀ i - b i := by abel
        rw [this]; exact h1
      rw [hsame]
  have hXiK_eq : Xi K ℓ A = ℓ := by
    rw [Xi_eq_sum_card_image K A hℓ_len.ge]
    have h1 : ∀ j : Fin A.length, (A[j].image (QuotientAddGroup.mk' K)).card = 1 := by
      intro j
      obtain ⟨x₀, hx₀⟩ := hA_ne A[j] (List.getElem_mem _)
      have himg : A[j].image (QuotientAddGroup.mk' K) = {(x₀ : G ⧸ K)} := by
        ext Q; simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨x, hx, rfl⟩
          change (x : G ⧸ K) = (x₀ : G ⧸ K)
          rw [QuotientAddGroup.eq]
          have : -x + x₀ = x₀ - x := by abel
          rw [this]; exact hcos j x₀ hx₀ x hx
        · rintro rfl; exact ⟨x₀, hx₀, rfl⟩
      rw [himg, Finset.card_singleton]
    have hsum_eq : ∀ (f : Finset G → ℕ) (L : List (Finset G)), (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
      intro f L; induction L with
      | nil => simp
      | cons X rest ih =>
        rw [List.map_cons, List.sum_cons, ih]
        change f X + ∑ i : Fin rest.length, f rest[i] = ∑ i : Fin (rest.length + 1), f (X :: rest)[i]
        rw [Fin.sum_univ_succ]; rfl
    rw [hsum_eq _ A]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hℓ_len]
  -- Pick i₁ minimizing A[i].card, so A ~ A₁ :: A₂ :: A'' with A₁.card ≤ A₂.card
  have hfin_ne : (Finset.univ : Finset (Fin A.length)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hi₁_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin A.length => (A[i]).card) hfin_ne
  let A₁ := A[i₁]
  let rest := A.eraseIdx i₁.val
  have hperm1 : A.Perm (A₁ :: rest) := perm_cons_eraseIdx A i₁
  have hrest_ne_nil : rest ≠ [] := by
    intro hemp
    have := hperm1.length_eq
    rw [hemp] at this; simp at this; omega
  rcases List.exists_cons_of_ne_nil hrest_ne_nil with ⟨A₂, A'', hrest_eq⟩
  have hperm2 : A.Perm (A₁ :: A₂ :: A'') := hrest_eq ▸ hperm1
  have hA1_le_A2 : A₁.card ≤ A₂.card := by
    have hmem : A₂ ∈ A := hperm2.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨i₂, hi₂, heq⟩ := List.mem_iff_getElem.mp hmem
    have := hi₁_min ⟨i₂, hi₂⟩ (Finset.mem_univ _)
    simpa [A₁, heq] using this
  have hA1_ne : A₁.Nonempty := hA_ne A₁ (List.getElem_mem _)
  have hA2_ne : A₂.Nonempty := hA_ne A₂ (hperm2.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hA''_ne : ∀ X ∈ A'', X.Nonempty := fun X hX =>
    hA_ne X (hperm2.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX)))
  have hlen2 : (A₁ :: A₂ :: A'').length = ℓ := by rw [← hperm2.length_eq, hℓ_len]
  have hS_eq : sigmaPat K μ A = sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂ :: A'') :=
    hsig_top.trans (sigmaPat_perm hperm2)
  -- Helper: sigmaPat ⊤ (fun _ => L.length) L = sum of all sets in L
  have hsig_full_cons : ∀ (X : Finset G) (L : List (Finset G)),
      sigmaPat ⊤ (fun _ => L.length + 1) (X :: L) = X + sigmaPat ⊤ (fun _ => L.length) L := by
    intro X L
    ext g; simp only [mem_sigmaPat, Finset.mem_add]
    constructor
    · rintro ⟨I, b, hIc, hIm, _, rfl⟩
      have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simp [hIc])
      subst hIu
      refine ⟨b 0, hIm 0 (Finset.mem_univ _), ∑ k : Fin L.length, b k.succ, ?_, ?_⟩
      · refine ⟨Finset.univ, fun k => b k.succ, by simp, fun k _ => hIm k.succ (Finset.mem_univ _),
          fun Q => by have hq : ∀ k : Fin L.length, ((b k.succ : G) : G ⧸ (⊤ : AddSubgroup G)) = Q := fun _ => Subsingleton.elim _ _; simp [hq], rfl⟩
      · exact (Fin.sum_univ_succ b).symm
    · rintro ⟨x, hx, s, ⟨I, b, hIc, hIm, _, rfl⟩, rfl⟩
      have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simp [hIc])
      subst hIu
      let b' : Fin (X :: L).length → G := fun i =>
        Fin.cases x b (finCongr (List.length_cons) i)
      refine ⟨Finset.univ, b', by simp, fun i _ => ?_, fun Q => ?_, ?_⟩
      · rcases i with ⟨_ | k, hk⟩
        · simpa [b'] using hx
        · simpa [b'] using hIm ⟨k, by simp at hk; omega⟩ (Finset.mem_univ _)
      · have hq : ∀ i : Fin (X :: L).length, ((b' i : G) : G ⧸ (⊤ : AddSubgroup G)) = Q := fun _ => Subsingleton.elim _ _
        simp [hq]
      · change (∑ i : Fin (L.length + 1), Fin.cases x b i) = x + ∑ i : Fin L.length, b i
        rw [Fin.sum_univ_succ]; simp
  by_cases hA1_card1 : A₁.card = 1
  · -- A₁ = {a}: drop A₁ and apply hIH_sum to (⊤, fun _ => ℓ - 1, A₂ :: A'')!
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hA1_card1
    have hlen_tail : (A₂ :: A'').length = ℓ - 1 := by simp only [List.length_cons] at hlen2 ⊢; omega
    have hsig_shift : sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂ :: A'') =
        (sigmaPat ⊤ (fun _ => ℓ - 1) (A₂ :: A'')).image (a + ·) := by
      rw [ha_eq]
      have h1 := hsig_full_cons {a} (A₂ :: A'')
      rw [show (A₂ :: A'').length + 1 = ℓ by omega, hlen_tail] at h1
      rw [h1]
      ext g; simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
      exact ⟨by rintro ⟨_, rfl, y, hy, rfl⟩; exact ⟨y, hy, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨a, rfl, y, hy, rfl⟩⟩
    have hcard_eq : (sigmaPat ⊤ (fun _ => ℓ - 1) (A₂ :: A'')).card = (sigmaPat K μ A).card := by
      rw [hS_eq, hsig_shift, Finset.card_image_of_injective _ (add_right_injective a)]
    have hsum_lt : ((A₂ :: A'').map Finset.card).sum < (A.map Finset.card).sum := by
      rw [(hperm2.map Finset.card).sum_eq]; simp [ha_eq]
    have hne_tail : (sigmaPat ⊤ (fun _ => ℓ - 1) (A₂ :: A'')).Nonempty := by
      have hne1 : (sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂ :: A'')).Nonempty := hS_eq ▸ hSne
      rw [hsig_shift] at hne1
      exact hne1.of_image
    have hbd := hIH_sum ⊤ (fun _ => ℓ - 1) (A₂ :: A'') hcard_eq hsum_lt hne_tail
    have hstab_tail : stab (sigmaPat ⊤ (fun _ => ℓ - 1) (A₂ :: A'')) = ⊥ := by
      have h1 : stab ((sigmaPat ⊤ (fun _ => ℓ - 1) (A₂ :: A'')).image (a + ·)) =
          stab (sigmaPat ⊤ (fun _ => ℓ - 1) (A₂ :: A'')) := by
        ext g; simp only [mem_stab_iff, Finset.mem_image]
        constructor
        · intro h s hs
          obtain ⟨t, ht, heq⟩ := h (a + s) ⟨s, hs, rfl⟩
          have : g + s = t := add_left_cancel (show a + (g + s) = a + t by
            have h2 : g + (a + s) = a + t := heq.symm
            rw [← add_assoc, add_comm g a, add_assoc] at h2; exact h2)
          exact this ▸ ht
        · rintro h _ ⟨s, hs, rfl⟩
          exact ⟨g + s, h s hs, by abel⟩
      rw [← h1, ← hsig_shift, ← hS_eq, hJ]
    have hXi_top_tail : Xi ⊤ (ℓ - 1) (A₂ :: A'') = ℓ - 1 := by
      rw [Xi_eq_sum_card_image ⊤ (A₂ :: A'') (by omega)]
      have h1 : ∀ X ∈ A₂ :: A'', (X.image (QuotientAddGroup.mk' (⊤ : AddSubgroup G))).card = 1 := by
        intro X hX
        have hXne : X.Nonempty := by rcases List.mem_cons.mp hX with rfl | h; exact hA2_ne; exact hA''_ne X h
        obtain ⟨x, hx⟩ := hXne
        have : X.image (QuotientAddGroup.mk' (⊤ : AddSubgroup G)) = {0} := by
          ext Q; simp only [Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun _ => Subsingleton.elim _ _, fun h => ⟨x, hx, h ▸ Subsingleton.elim _ _⟩⟩
        rw [this, Finset.card_singleton]
      have hmap : (A₂ :: A'').map (fun X => (X.image (QuotientAddGroup.mk' (⊤ : AddSubgroup G))).card) =
          (A₂ :: A'').map (fun _ => 1) := List.map_congr_left h1
      rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, hlen_tail]
    have hXi_bot_eq : Xi ⊥ ℓ A = 1 + Xi ⊥ (ℓ - 1) (A₂ :: A'') := by
      rw [Xi_perm hperm2, Xi_eq_sum_card_image ⊥ (A₁ :: A₂ :: A'') (by omega),
        Xi_eq_sum_card_image ⊥ (A₂ :: A'') (by omega), List.map_cons, List.sum_cons, ha_eq]
      simp
    rw [hstab_tail, hμtop_sum, hXi_top_tail, hcard_eq] at hbd
    have hℓ_def : (∑ Q : G ⧸ K, μ Q) = ℓ := rfl
    rw [hJ, hℓ_def, hXiK_eq, hXi_bot_eq]
    have hcast : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [hcast] at hbd
    have hXi_cast : ((1 + Xi ⊥ (ℓ - 1) (A₂ :: A'') : ℕ) : ℤ) = 1 + (Xi ⊥ (ℓ - 1) (A₂ :: A'') : ℤ) := by
      push_cast; ring
    rw [hXi_cast]
    linarith
  · -- 2 ≤ A₁.card ≤ A₂.card: shift A₂ so A₁ ∩ A₂', A₁ \ A₂', A₂' \ A₁ are all nonempty!
    have hA1_ge2 : 2 ≤ A₁.card := by have := Finset.card_pos.mpr hA1_ne; omega
    obtain ⟨a, ha, a', ha', haa'⟩ := Finset.one_lt_card.mp (by omega : 1 < A₁.card)
    have hstab_A2 : stab A₂ = ⊥ := by
      rw [← le_bot_iff, ← hJ, hS_eq]
      have hperm_swap : (A₁ :: A₂ :: A'').Perm (A₂ :: A₁ :: A'') := List.Perm.swap _ _ _
      rw [sigmaPat_perm hperm_swap]
      have h1 := hsig_full_cons A₂ (A₁ :: A'')
      rw [show (A₁ :: A'').length + 1 = ℓ by simp at hlen2; omega] at h1
      rw [h1]
      exact stab_add_subgroup_le
    have hnot_stab : a' - a ∉ stab A₂ := by
      rw [hstab_A2, AddSubgroup.mem_bot]
      exact sub_ne_zero.mpr haa'.symm
    have hex_b : ∃ b ∈ A₂, (a' - a) + b ∉ A₂ := by
      by_contra hall; push Not at hall
      exact hnot_stab (mem_stab_iff.mpr hall)
    obtain ⟨b, hbA2, hb_out⟩ := hex_b
    let c := a - b
    let A₂' := A₂.image (· + c)
    have hA2'_card : A₂'.card = A₂.card := Finset.card_image_of_injective A₂ (add_left_injective c)
    have hsig_shift : sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂' :: A'') =
        (sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂ :: A'')).image (· + c) := by
      have h1 := sigmaPat_perm (K := (⊤ : AddSubgroup G)) (μ := fun _ => ℓ) (List.Perm.swap A₂' A₁ A'')
      have h2 := sigmaPat_perm (K := (⊤ : AddSubgroup G)) (μ := fun _ => ℓ) (List.Perm.swap A₂ A₁ A'')
      rw [h1, h2]
      have h3 := hsig_full_cons A₂' (A₁ :: A'')
      have h4 := hsig_full_cons A₂ (A₁ :: A'')
      rw [show (A₁ :: A'').length + 1 = ℓ by simp at hlen2; omega] at h3 h4
      rw [h3, h4]
      ext g; simp only [Finset.mem_add, Finset.mem_image, A₂']
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, s, hs, rfl⟩
        exact ⟨x + s, ⟨x, hx, s, hs, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨x, hx, s, hs, rfl⟩, rfl⟩
        exact ⟨x + c, ⟨x, hx, rfl⟩, s, hs, by abel⟩
    have hcard_shift : (sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂' :: A'')).card = (sigmaPat K μ A).card := by
      rw [hS_eq, hsig_shift, Finset.card_image_of_injective _ (add_left_injective c)]
    have hstab_shift : stab (sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂' :: A'')) = ⊥ := by
      have h1 : stab ((sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂ :: A'')).image (· + c)) =
          stab (sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂ :: A'')) := by
        ext g; simp only [mem_stab_iff, Finset.mem_image]
        constructor
        · intro h s hs
          obtain ⟨t, ht, heq⟩ := h (s + c) ⟨s, hs, rfl⟩
          have : g + s = t := add_right_cancel (show g + s + c = t + c by
            have h2 : g + (s + c) = t + c := heq.symm
            rw [← add_assoc] at h2; exact h2)
          exact this ▸ ht
        · rintro h _ ⟨s, hs, rfl⟩
          exact ⟨g + s, h s hs, by abel⟩
      rw [hsig_shift, h1, ← hS_eq, hJ]
    have ha_inter : a ∈ A₁ ∩ A₂' := Finset.mem_inter.mpr ⟨ha, Finset.mem_image.mpr ⟨b, hbA2, by dsimp [c]; abel⟩⟩
    have ha'_not : a' ∉ A₂' := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨x, hx, heq⟩
      have : x = (a' - a) + b := by
        have h1 : x + (a - b) = a' := heq
        have h2 := congrArg (fun z => z - a + b) h1
        have hL : x + (a - b) - a + b = x := by abel
        have hR : a' - a + b = (a' - a) + b := by abel
        rw [hL, hR] at h2; exact h2
      exact hb_out (this ▸ hx)
    have hnot12 : ¬ (A₁ ⊆ A₂') := fun h => ha'_not (h ha')
    have hnot21 : ¬ (A₂' ⊆ A₁) := fun h => hnot12 (Finset.eq_of_subset_of_card_le h (by omega)).symm.subset
    -- Show Σ^⊤((A₁ ∩ A₂') :: (A₁ ∪ A₂') :: A'') is nonempty
    have hA'_ne : (sigmaPat ⊤ (fun _ => ℓ) ((A₁ ∩ A₂') :: (A₁ ∪ A₂') :: A'')).Nonempty := by
      have hall_ne : ∀ X ∈ ((A₁ ∩ A₂') :: (A₁ ∪ A₂') :: A''), X.Nonempty := by
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hX1
        · exact ⟨a, ha_inter⟩
        · rcases List.mem_cons.mp hX1 with rfl | hX2
          · exact ⟨a, Finset.mem_union_left _ ha⟩
          · exact hA''_ne X hX2
      let L' := (A₁ ∩ A₂') :: (A₁ ∪ A₂') :: A''
      change (sigmaPat ⊤ (fun _ => ℓ) L').Nonempty
      have hlen' : L'.length = ℓ := by simp only [L', List.length_cons] at hlen2 ⊢; omega
      let b_wit : Fin L'.length → G := fun i =>
        (hall_ne L'[i] (List.getElem_mem _)).choose
      refine ⟨∑ i, b_wit i, mem_sigmaPat.mpr ⟨Finset.univ, b_wit, by simp [hlen'], fun i _ => (hall_ne L'[i] (List.getElem_mem _)).choose_spec, fun Q => ?_, rfl⟩⟩
      have hq : ∀ i : Fin L'.length, ((b_wit i : G) : G ⧸ (⊤ : AddSubgroup G)) = Q :=
        fun _ => Subsingleton.elim _ _
      simp [hq, hlen']
    -- Apply IH to A' = (A₁ ∩ A₂') :: (A₁ ∪ A₂') :: A''
    let A' := (A₁ ∩ A₂') :: (A₁ ∪ A₂') :: A''
    have hS'_sub : sigmaPat ⊤ (fun _ => ℓ) A' ⊆ sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂' :: A'') :=
      sigmaPat_union_inter_subset ⊤ (fun _ => ℓ) A₁ A₂' A''
    have hIH_A' : DGMBound G ⊤ (fun _ => ℓ) A' := by
      rcases lt_or_eq_of_le (Finset.card_le_card hS'_sub) with hlt | heq
      · exact hIH_lt ⊤ (fun _ => ℓ) A' (by rw [← hcard_shift]; exact hlt)
      · apply hIH_sq ⊤ (fun _ => ℓ) A' (by rw [← hcard_shift]; exact heq)
        · rw [(hperm2.map Finset.card).sum_eq]
          simp only [A', List.map_cons, List.sum_cons]
          have := Finset.card_union_add_card_inter A₁ A₂'
          omega
        · rw [(hperm2.map (fun X => X.card ^ 2)).sum_eq]
          simp only [A', List.map_cons, List.sum_cons]
          have h1 : (A₁ \ A₂').Nonempty := Finset.sdiff_nonempty.mpr hnot12
          have h2 : (A₂' \ A₁).Nonempty := Finset.sdiff_nonempty.mpr hnot21
          have ha1 : 1 ≤ (A₁ \ A₂').card := Finset.card_pos.mpr h1
          have hb1 : 1 ≤ (A₂' \ A₁).card := Finset.card_pos.mpr h2
          have hA1 : A₁.card = (A₁ \ A₂').card + (A₁ ∩ A₂').card := by
            have := Finset.card_sdiff_add_card_inter A₁ A₂'; omega
          have hA2 : A₂'.card = (A₂' \ A₁).card + (A₁ ∩ A₂').card := by
            have := Finset.card_sdiff_add_card_inter A₂' A₁
            rw [Finset.inter_comm] at this; omega
          have hU : (A₁ ∪ A₂').card = (A₁ \ A₂').card + (A₂' \ A₁).card + (A₁ ∩ A₂').card := by
            have := Finset.card_union_add_card_inter A₁ A₂'; omega
          nlinarith
    have hne_shift : (sigmaPat ⊤ (fun _ => ℓ) (A₁ :: A₂' :: A'')).Nonempty := by
      rw [hsig_shift]; exact (hS_eq ▸ hSne).image _
    have hdesc := dgm_general_descent ⊤ (fun _ => ℓ) A₁ A₂' A'' (by rw [hμtop_sum]; exact hℓ_ge2)
      hstab_shift hA'_ne hIH_A'
      (fun K' μ' L hlt => hIH_lt K' μ' L (by rw [← hcard_shift]; exact hlt))
      hne_shift
    -- Xi ⊤ ℓ (A₁ :: A₂' :: A'') = ℓ and Xi ⊥ ℓ (A₁ :: A₂' :: A'') = Xi ⊥ ℓ A
    have hXi_top_shift : Xi ⊤ ℓ (A₁ :: A₂' :: A'') = ℓ := by
      rw [Xi_eq_sum_card_image ⊤ (A₁ :: A₂' :: A'') (by simp at hlen2 ⊢; omega)]
      have h1 : ∀ X ∈ A₁ :: A₂' :: A'', (X.image (QuotientAddGroup.mk' (⊤ : AddSubgroup G))).card = 1 := by
        intro X hX
        have hXne : X.Nonempty := by
          rcases List.mem_cons.mp hX with rfl | h1
          · exact hA1_ne
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hA2_ne.image _
            · exact hA''_ne X h2
        obtain ⟨x, hx⟩ := hXne
        have : X.image (QuotientAddGroup.mk' (⊤ : AddSubgroup G)) = {0} := by
          ext Q; simp only [Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun _ => Subsingleton.elim _ _, fun h => ⟨x, hx, h ▸ Subsingleton.elim _ _⟩⟩
        rw [this, Finset.card_singleton]
      have hmap : (A₁ :: A₂' :: A'').map (fun X => (X.image (QuotientAddGroup.mk' (⊤ : AddSubgroup G))).card) =
          (A₁ :: A₂' :: A'').map (fun _ => 1) := List.map_congr_left h1
      rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]; simp at hlen2 ⊢; omega
    have hXi_bot_shift : Xi ⊥ ℓ (A₁ :: A₂' :: A'') = Xi ⊥ ℓ A := by
      rw [Xi_perm hperm2, Xi_eq_sum_card_image ⊥ (A₁ :: A₂' :: A'') (by simp at hlen2 ⊢; omega),
        Xi_eq_sum_card_image ⊥ (A₁ :: A₂ :: A'') (by simp at hlen2 ⊢; omega)]
      have hinj : Function.Injective (QuotientAddGroup.mk' (⊥ : AddSubgroup G)) := by
        intro x y h; exact sub_eq_zero.mp (by
          have h1 : -x + y ∈ (⊥ : AddSubgroup G) := QuotientAddGroup.eq.mp h
          rw [AddSubgroup.mem_bot] at h1
          have : x - y = -(-x + y) := by abel
          rw [this, h1, neg_zero])
      simp only [List.map_cons, List.sum_cons, Finset.card_image_of_injective _ hinj, hA2'_card]
    rw [hstab_shift, hμtop_sum, hXi_top_shift, hXi_bot_shift, hcard_shift] at hdesc
    rw [hJ, hXiK_eq]
    linarith

end BasicStab

/-- Lexicographic measure for well-founded induction in Theorem 3.1 of DeVos-Goddyn-Mohar (2009). -/
private noncomputable def dgmMeasure {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ) (A : List (Finset G)) :
    ℕ × ℕ × ℕ × ℕ :=
  let s := (A.map Finset.card).sum
  let sq := (A.map (fun X => X.card ^ 2)).sum
  ((sigmaPat K μ A).card, s, s ^ 2 - sq, A.length)

private lemma sum_sq_le_sq_sum (L : List ℕ) : (L.map (fun n => n ^ 2)).sum ≤ L.sum ^ 2 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsq : (a + rest.sum) ^ 2 = a ^ 2 + 2 * a * rest.sum + rest.sum ^ 2 := by ring
    omega

/-- Theorem 3.1 of DeVos-Goddyn-Mohar (2009), proved for all finite abelian groups `G` by
    well-founded lexicographic induction on `dgmMeasure`. -/
private theorem dgm_main :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ) (A : List (Finset G)),
      DGMBound G K μ A := by
  let R : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) → Prop :=
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
  have hwf : WellFounded R :=
    WellFounded.prod_lex Nat.lt_wfRel.wf
      (WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))
  suffices h : ∀ m : ℕ × ℕ × ℕ × ℕ,
      ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
        (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ) (A : List (Finset G)),
        dgmMeasure K μ A = m → DGMBound G K μ A by
    intro G _ _ _ K μ A
    exact h (dgmMeasure K μ A) G K μ A rfl
  intro m
  refine hwf.induction (C := fun m =>
      ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
        (K : AddSubgroup G) (μ : (G ⧸ K) → ℕ) (A : List (Finset G)),
        dgmMeasure K μ A = m → DGMBound G K μ A) m ?_
  intro m ih G _ _ _ K μ A hm hSne
  have hIH_lt : ∀ (G' : Type) [AddCommGroup G'] [Fintype G'] [DecidableEq G']
      (K' : AddSubgroup G') (μ' : (G' ⧸ K') → ℕ) (L : List (Finset G')),
      (sigmaPat K' μ' L).card < (sigmaPat K μ A).card → DGMBound G' K' μ' L := by
    intro G' _ _ _ K' μ' L hlt
    exact ih (dgmMeasure K' μ' L) (hm ▸ Prod.Lex.left _ _ hlt) G' K' μ' L rfl
  have hIH_sum : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L : List (Finset G)),
      (sigmaPat K' μ' L).card = (sigmaPat K μ A).card →
      (L.map Finset.card).sum < (A.map Finset.card).sum → DGMBound G K' μ' L := by
    intro K' μ' L hcard hsum
    exact ih (dgmMeasure K' μ' L) (hm ▸ by
      dsimp only [dgmMeasure]; rw [hcard]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ hsum)) G K' μ' L rfl
  have hIH_sq : ∀ (K' : AddSubgroup G) (μ' : (G ⧸ K') → ℕ) (L : List (Finset G)),
      (sigmaPat K' μ' L).card = (sigmaPat K μ A).card →
      (L.map Finset.card).sum = (A.map Finset.card).sum →
      (A.map (fun X => X.card ^ 2)).sum < (L.map (fun X => X.card ^ 2)).sum →
      DGMBound G K' μ' L := by
    intro K' μ' L hcard hsum hsq
    have hleL : (L.map (fun X => X.card ^ 2)).sum ≤ (A.map Finset.card).sum ^ 2 := by
      rw [← hsum]
      have := sum_sq_le_sq_sum (L.map Finset.card)
      simpa [List.map_map, Function.comp_def] using this
    have hleA : (A.map (fun X => X.card ^ 2)).sum ≤ (A.map Finset.card).sum ^ 2 := by
      have := sum_sq_le_sq_sum (A.map Finset.card)
      simpa [List.map_map, Function.comp_def] using this
    exact ih (dgmMeasure K' μ' L) (hm ▸ by
      dsimp only [dgmMeasure]; rw [hcard, hsum]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ (by omega)))) G K' μ' L rfl
  have hIH_len : ∀ (L : List (Finset G)),
      (sigmaPat K μ L).card = (sigmaPat K μ A).card →
      (L.map Finset.card).sum = (A.map Finset.card).sum →
      (L.map (fun X => X.card ^ 2)).sum = (A.map (fun X => X.card ^ 2)).sum →
      L.length < A.length → DGMBound G K μ L := by
    intro L hcard hsum hsq hlen
    exact ih (dgmMeasure K μ L) (hm ▸ by
      dsimp only [dgmMeasure]; rw [hcard, hsum, hsq]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ hlen))) G K μ L rfl
  -- Case 1: ℓ = 0
  by_cases hℓ0 : ∑ Q : G ⧸ K, μ Q = 0
  · exact dgm_ell_zero K μ A hℓ0 hSne
  -- Case 2: some X ∈ A is empty -> drop it (smaller length)
  by_cases hemp : ∃ X ∈ A, X = ∅
  · obtain ⟨_, hmem, rfl⟩ := hemp
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    let L := A.eraseIdx i
    have hperm : A.Perm (∅ :: L) := by
      have h1 := perm_cons_eraseIdx A ⟨i, hi_lt⟩
      simpa [hi_eq] using h1
    have hsig_eq : sigmaPat K μ A = sigmaPat K μ L := by
      rw [sigmaPat_perm hperm]
      apply Finset.Subset.antisymm _ (sigmaPat_subset_cons_tail K μ ∅ L)
      intro g hg
      obtain ⟨I, b, hIc, hIm, hIμ, rfl⟩ := mem_sigmaPat.mp hg
      let idx0 : Fin (∅ :: L).length := ⟨0, by simp⟩
      have h0_not : idx0 ∉ I := fun h0 => Finset.notMem_empty _ (hIm idx0 h0)
      let sh : Fin L.length ↪ Fin (∅ :: L).length :=
        ⟨fun k => ⟨k.val + 1, by simp⟩, fun a b h => by ext; have := congrArg Fin.val h; dsimp at this; omega⟩
      have hsh_val : ∀ k : Fin L.length, (sh k).val = k.val + 1 := fun _ => rfl
      have hpre : (I.preimage sh (fun _ _ _ _ h => sh.injective h)).map sh = I := by
        ext j; simp only [Finset.mem_map]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact Finset.mem_preimage.mp hk
        · intro hj
          have hne0 : j ≠ idx0 := fun h => h0_not (h ▸ hj)
          have hpos : 1 ≤ j.val := by have : j.val ≠ 0 := fun h => hne0 (Fin.ext h); omega
          have hjlt : j.val - 1 < L.length := by have := j.isLt; simp at this; omega
          have heq : sh ⟨j.val - 1, hjlt⟩ = j := by apply Fin.ext; rw [hsh_val]; dsimp only; omega
          exact ⟨⟨j.val - 1, hjlt⟩, Finset.mem_preimage.mpr (heq.symm ▸ hj), heq⟩
      refine mem_sigmaPat.mpr ⟨I.preimage sh (fun _ _ _ _ h => sh.injective h), fun k => b (sh k), ?_, ?_, ?_, ?_⟩
      · have := congrArg Finset.card hpre; rw [Finset.card_map] at this; rw [this, hIc]
      · intro k hk; exact hIm (sh k) (Finset.mem_preimage.mp hk)
      · intro Q
        rw [← hIμ Q, ← hpre, Finset.filter_map, Finset.card_map]
        exact congrArg Finset.card (by ext k; simp [Function.comp_apply])
      · rw [← Finset.sum_map _ sh b, hpre]
    have hXi_eq : ∀ H : AddSubgroup G, Xi H (∑ Q, μ Q) A = Xi H (∑ Q, μ Q) L := by
      intro H; rw [Xi_perm hperm]; unfold Xi
      apply Finset.sum_congr rfl; intro Q _; rw [cosetCount_cons]; simp
    have hbd := hIH_len L (congrArg Finset.card hsig_eq.symm)
      (by rw [(hperm.map Finset.card).sum_eq]; simp)
      (by rw [(hperm.map (fun X => X.card ^ 2)).sum_eq]; simp)
      (by rw [hperm.length_eq]; simp)
      (hsig_eq ▸ hSne)
    rw [← hsig_eq] at hbd
    rw [hXi_eq _, hXi_eq _]
    exact hbd
  -- Hence every X ∈ A is nonempty
  have hA_ne : ∀ X ∈ A, X.Nonempty := fun X hX =>
    Finset.nonempty_iff_ne_empty.mpr (fun h => hemp ⟨X, hX, h⟩)
  -- Case 3: J = stab (sigmaPat K μ A) ≠ ⊥ -> quotient by J!
  by_cases hJ : stab (sigmaPat K μ A) = ⊥
  · -- Case 4: ℓ = 1
    by_cases hℓ1 : ∑ Q : G ⧸ K, μ Q = 1
    · exact dgm_ell_one K μ A hℓ1 hJ hSne
    have hℓ_ge2 : 2 ≤ ∑ Q : G ⧸ K, μ Q := by omega
    have hℓ_le : ∑ Q : G ⧸ K, μ Q ≤ A.length := by
      obtain ⟨s, hs⟩ := hSne
      obtain ⟨I, _, hIc, _, _, _⟩ := mem_sigmaPat.mp hs
      have := Finset.card_le_univ I
      rw [hIc, Fintype.card_fin] at this; exact this
    -- Case 5: ℓ < A.length
    rcases lt_or_eq_of_le hℓ_le with hℓ_lt | hℓ_eq
    · exact dgm_prep_lt K μ A hℓ_ge2 hℓ_lt hA_ne hJ
        (fun K' μ' L hlt => hIH_lt G K' μ' L hlt)
        (fun L hc hs => hIH_sum K μ L hc hs)
        (fun L hc hs hsq => hIH_sq K μ L hc hs hsq) hSne
    -- Case 6: ℓ = A.length
    · by_cases hsplit : ∃ j : Fin A.length, ∃ x ∈ A[j], ∃ y ∈ A[j], x - y ∉ K
      · exact dgm_special_case K μ A hℓ_eq hJ hsplit
          (fun K' μ' L h => by
            rcases h with hlt | ⟨hc, hs⟩
            · exact hIH_lt G K' μ' L hlt
            · exact hIH_sum K' μ' L hc hs) hSne
      · push Not at hsplit
        exact dgm_prep_eq K μ A hℓ_ge2 hℓ_eq hA_ne hJ hsplit
          (fun K' μ' L hlt => hIH_lt G K' μ' L hlt)
          (fun K' μ' L hc hs => hIH_sum K' μ' L hc hs)
          (fun K' μ' L hc hs hsq => hIH_sq K' μ' L hc hs hsq) hSne
  · -- J ≠ ⊥: apply sigmaPat_quot + hIH_lt on G ⧸ J!
    let J := stab (sigmaPat K μ A)
    let φ := QuotientAddGroup.mk' J
    let K' : AddSubgroup (G ⧸ J) := K.map φ
    let Aφ := A.map (fun X => X.image φ)
    obtain ⟨μ', hℓ'_eq, _, hcard_eq, hK'_card, hJ'_bot, hXiK, hXiJ⟩ :=
      sigmaPat_quot (stab_sigmaPat_le K μ A hSne) μ A rfl
    have hJ_gt1 : 1 < Fintype.card J := by
      rw [← card_subFinset]
      have h0 : (0 : G) ∈ subFinset J := mem_subFinset.mpr J.zero_mem
      have hex : ∃ g ∈ J, g ≠ 0 := by
        by_contra hall; push Not at hall
        apply hJ; ext g; simp only [AddSubgroup.mem_bot]
        exact ⟨fun hg => hall g hg, fun h => h ▸ J.zero_mem⟩
      obtain ⟨g, hgJ, hg0⟩ := hex
      exact Finset.one_lt_card.mpr ⟨0, h0, g, mem_subFinset.mpr hgJ, hg0.symm⟩
    have hSne' : (sigmaPat K' μ' Aφ).Nonempty := by
      have hpos : 0 < (sigmaPat K μ A).card := Finset.card_pos.mpr hSne
      rw [hcard_eq] at hpos
      exact Finset.card_pos.mp (by nlinarith)
    have hlt' : (sigmaPat K' μ' Aφ).card < (sigmaPat K μ A).card := by
      have hpos : 0 < (sigmaPat K' μ' Aφ).card := Finset.card_pos.mpr hSne'
      rw [hcard_eq]; nlinarith
    have hbd' := hIH_lt (G ⧸ J) K' μ' Aφ hlt' hSne'
    rw [hJ'_bot, hℓ'_eq, hXiJ, hXiK] at hbd'
    have hbot1 : ∀ (inst : Fintype ↥(⊥ : AddSubgroup (G ⧸ J))), @Fintype.card ↥(⊥ : AddSubgroup (G ⧸ J)) inst = 1 := fun inst =>
      (@Fintype.card_eq_one_iff _ inst).mpr ⟨⟨0, AddSubgroup.zero_mem _⟩, fun ⟨x, hx⟩ => Subtype.ext (AddSubgroup.mem_bot.mp hx)⟩
    rw [hbot1] at hbd'
    have hJ_pos : (0 : ℤ) ≤ (Fintype.card J : ℤ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hbd' hJ_pos
    have hcard_Z : ((sigmaPat K μ A).card : ℤ) = (Fintype.card J : ℤ) * ((sigmaPat K' μ' Aφ).card : ℤ) := by
      exact_mod_cast hcard_eq
    have hK_Z : (Fintype.card K : ℤ) = (Fintype.card J : ℤ) * (Fintype.card K' : ℤ) := by
      exact_mod_cast hK'_card.symm
    have hJ_eq : (Fintype.card J : ℤ) = (Fintype.card (stab (sigmaPat K μ A)) : ℤ) := rfl
    have hJs : Fintype.card (stab (sigmaPat K μ A)) = Fintype.card J := rfl
    rw [hcard_Z, hK_Z, hJs]
    push_cast at hmul ⊢
    linarith

end OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1

open Pointwise in
theorem OMA.solution : OMA.R_opg_bases_of_many_weights_R1_H2_R2.H1 := by
  classical
  intro α G _ _ _ M w _ hindep hstab _ _ hunif
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let r := M.eRank.toNat
  let Efin : Finset α := M.E.toFinset
  let A : List (Finset G) := Efin.toList.map (fun a => ({w a} : Finset G))
  have hE_ncard : M.E.ncard = Efin.card := by
    rw [Set.ncard_eq_toFinset_card' M.E]
  have hA_len : A.length = Efin.card := by
    simp [A]
  let S_fin : Finset G := OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.sigmaPat (⊤ : AddSubgroup G) (fun _ => r) A
  have : Subsingleton (G ⧸ (⊤ : AddSubgroup G)) := QuotientAddGroup.subsingleton_quotient_top
  have : Unique (G ⧸ (⊤ : AddSubgroup G)) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  have hS_eq : (S_fin : Set G) = OMA.S_opg_bases_of_many_weights.baseWeights M w := by
    ext g
    simp only [Finset.mem_coe, S_fin, OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.mem_sigmaPat,
      OMA.S_opg_bases_of_many_weights.baseWeights, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨I, b, hIc, hIm, _, rfl⟩
      have hIc' : I.card = r := by simpa using hIc
      let Bfin : Finset α := I.image (fun i => Efin.toList[i.val]'(by simpa [A] using i.isLt))
      have hinj : Function.Injective (fun i : Fin A.length => Efin.toList[i.val]'(by simpa [A] using i.isLt)) := by
        intro i j hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff Efin.nodup_toList).mp hij)
      have hB_card : Bfin.card = r := by rw [Finset.card_image_of_injective _ hinj, hIc']
      have hB_sub : (Bfin : Set α) ⊆ M.E := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        exact Set.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem _))
      have hB_indep : M.Indep (Bfin : Set α) := hunif (Bfin : Set α) hB_sub (by rw [Set.ncard_coe_finset, hB_card])
      have hB_base : M.IsBase (Bfin : Set α) := by
        obtain ⟨B', hB', hsub'⟩ := Matroid.Indep.exists_isBase_superset hB_indep
        have hB'_fin : B'.Finite := Set.toFinite B'
        have hB'_ncard : B'.ncard = r := by rw [Set.ncard_def, hB'.encard_eq_eRank]
        have hEq : (Bfin : Set α) = B' :=
          Set.eq_of_subset_of_ncard_le hsub' (by rw [Set.ncard_coe_finset, hB_card, hB'_ncard]) hB'_fin
        exact hEq ▸ hB'
      refine ⟨(Bfin : Set α), hB_base, ?_⟩
      rw [finsum_mem_coe_finset, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      apply Finset.sum_congr rfl; intro i hi
      have h1 : b i ∈ ({w (Efin.toList[i.val]'(by simpa [A] using i.isLt))} : Finset G) := by
        have := hIm i hi
        change b i ∈ (Efin.toList.map (fun a => ({w a} : Finset G)))[i.val] at this
        rwa [List.getElem_map] at this
      exact Finset.mem_singleton.mp h1
    · rintro ⟨B, hB, rfl⟩
      have hB_sub : B ⊆ M.E := hB.subset_ground
      have hB_fin : B.Finite := Set.toFinite B
      have hB_card : hB_fin.toFinset.card = r := by
        have h1 : B.encard = M.eRank := hB.encard_eq_eRank
        have h2 : B.ncard = r := by rw [Set.ncard_def, h1]
        rwa [Set.ncard_eq_toFinset_card B hB_fin] at h2
      let I : Finset (Fin A.length) := Finset.univ.filter (fun i => Efin.toList[i.val]'(by simpa [A] using i.isLt) ∈ B)
      have hinj : Function.Injective (fun i : Fin A.length => Efin.toList[i.val]'(by simpa [A] using i.isLt)) := by
        intro i j hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff Efin.nodup_toList).mp hij)
      have himg_eq : I.image (fun i => Efin.toList[i.val]'(by simpa [A] using i.isLt)) = hB_fin.toFinset := by
        ext a; simp only [Finset.mem_image, I, Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro ha
          have haE : a ∈ Efin.toList := Finset.mem_toList.mpr (Set.mem_toFinset.mpr (hB_sub ha))
          obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp haE
          exact ⟨⟨k, by simpa [A] using hk⟩, by simpa [hka] using ha, hka⟩
      have hI_card : I.card = r := by
        rw [← Finset.card_image_of_injective I hinj, himg_eq, hB_card]
      let b : Fin A.length → G := fun i => w (Efin.toList[i.val]'(by simpa [A] using i.isLt))
      refine ⟨I, b, by simp [hI_card], ?_, ?_, ?_⟩
      · intro i _; simp [A, b]
      · intro Q
        have hq : ∀ i : Fin A.length, ((b i : G) : G ⧸ (⊤ : AddSubgroup G)) = Q := fun _ => Subsingleton.elim _ _
        simp [hq, hI_card]
      · rw [finsum_mem_eq_finite_toFinset_sum w hB_fin, ← himg_eq, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have hS_ne : S_fin.Nonempty := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    exact ⟨∑ᶠ b ∈ B, w b, Finset.mem_coe.mp (hS_eq.symm ▸ ⟨B, hB, rfl⟩)⟩
  have hbd := OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.dgm_main G (⊤ : AddSubgroup G) (fun _ => r) A hS_ne
  have hstab_eq : OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.stab S_fin = ⊥ := by
    change AddAction.stabilizer G (S_fin : Set G) = ⊥
    rw [hS_eq]; exact hstab
  have hXi_top : OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.Xi (⊤ : AddSubgroup G) r A = r := by
    unfold OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.Xi
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have hcnt : ∀ Q : G ⧸ (⊤ : AddSubgroup G),
        OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount (⊤ : AddSubgroup G) A Q = A.length := by
      intro Q
      have haux : ∀ L : List (Finset G), (∀ X ∈ L, X.Nonempty) →
          OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount (⊤ : AddSubgroup G) L Q = L.length := by
        intro L; induction L with
        | nil => intro _; simp [OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount]
        | cons X tl ih =>
          intro hL
          rw [OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount_cons, List.length_cons]
          obtain ⟨x, hx⟩ := hL X (List.mem_cons_self ..)
          rw [if_pos ⟨x, hx, Subsingleton.elim _ _⟩, ih (fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ))]
          omega
      exact haux A (fun X hX => by rcases List.mem_map.mp hX with ⟨a, _, rfl⟩; exact Finset.singleton_nonempty _)
    rw [hcnt]
    have hr_le : r ≤ A.length := by rw [hA_len, ← hE_ncard]; omega
    exact min_eq_left hr_le
  have hXi_bot : OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.Xi (⊥ : AddSubgroup G) r A = Efin.card := by
    unfold OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.Xi
    have hcnt_le : ∀ Q : G ⧸ (⊥ : AddSubgroup G),
        OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount (⊥ : AddSubgroup G) A Q ≤ r := by
      intro Q
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective Q
      have hcnt_eq : OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount (⊥ : AddSubgroup G) A (g : G ⧸ (⊥ : AddSubgroup G)) =
          (Efin.filter (fun a => w a = g)).card := by
        have haux : ∀ L : List α,
            OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount (⊥ : AddSubgroup G) (L.map (fun a => ({w a} : Finset G))) (g : G ⧸ (⊥ : AddSubgroup G)) =
            (L.filter (fun a => decide (w a = g))).length := by
          intro L; induction L with
          | nil => simp [OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount]
          | cons a tl ih =>
            rw [List.map_cons, OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount_cons, ih, List.filter_cons]
            have hiff : (∃ x ∈ ({w a} : Finset G), (x : G ⧸ (⊥ : AddSubgroup G)) = (g : G ⧸ (⊥ : AddSubgroup G))) ↔ w a = g := by
              simp only [Finset.mem_singleton, exists_eq_left, QuotientAddGroup.eq, AddSubgroup.mem_bot]
              constructor
              · intro h
                have heq : w a - g = -(-w a + g) := by abel
                exact sub_eq_zero.mp (by rw [heq, h, neg_zero])
              · intro h; rw [h, neg_add_cancel]
            by_cases hwg : w a = g
            · rw [if_pos (hiff.mpr hwg)]; simp [hwg]; omega
            · rw [if_neg (fun h => hwg (hiff.mp h))]; simp [hwg]
        rw [haux Efin.toList]
        have hnd := Efin.nodup_toList
        have hflt : (Efin.filter (fun a => w a = g)).card = (Efin.toList.filter (fun a => decide (w a = g))).length := by
          rw [← List.toFinset_card_of_nodup (hnd.filter _)]
          congr 1; ext a; simp
        exact hflt.symm
      rw [hcnt_eq]
      have hset : ((Efin.filter (fun a => w a = g) : Finset α) : Set α) = M.E ∩ {a | w a = g} := by
        ext a; simp [Efin]
      have hind : M.Indep ((Efin.filter (fun a => w a = g) : Finset α) : Set α) := hset.symm ▸ hindep g
      obtain ⟨B', hB', hsub'⟩ := Matroid.Indep.exists_isBase_superset hind
      have hle := Set.ncard_le_ncard hsub' (Set.toFinite B')
      rw [Set.ncard_coe_finset, Set.ncard_def, hB'.encard_eq_eRank] at hle
      exact hle
    have hmin : ∀ Q : G ⧸ (⊥ : AddSubgroup G),
        min r (OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount (⊥ : AddSubgroup G) A Q) =
        OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount (⊥ : AddSubgroup G) A Q :=
      fun Q => min_eq_right (hcnt_le Q)
    simp_rw [hmin]
    have hsum_all : ∀ L : List (Finset G), (∀ X ∈ L, X.card = 1) →
        ∑ Q : G ⧸ (⊥ : AddSubgroup G), OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount (⊥ : AddSubgroup G) L Q = L.length := by
      intro L; induction L with
      | nil => intro _; simp [OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount]
      | cons X tl ih =>
        intro hL
        simp_rw [OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.cosetCount_cons]
        rw [Finset.sum_add_distrib, ih (fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ)), List.length_cons]
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hL X (List.mem_cons_self ..))
        have h1 : (∑ Q : G ⧸ (⊥ : AddSubgroup G), if ∃ y ∈ ({x} : Finset G), (y : G ⧸ (⊥ : AddSubgroup G)) = Q then 1 else 0) = 1 := by
          rw [← Finset.card_filter]
          have hflt : (Finset.univ.filter (fun Q : G ⧸ (⊥ : AddSubgroup G) => ∃ y ∈ ({x} : Finset G), (y : G ⧸ (⊥ : AddSubgroup G)) = Q)) = {(x : G ⧸ (⊥ : AddSubgroup G))} := by
            ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left]; exact eq_comm
          rw [hflt, Finset.card_singleton]
        rw [h1]; omega
    rw [hsum_all A (fun X hX => by rcases List.mem_map.mp hX with ⟨a, _, rfl⟩; simp), hA_len]
  have hbot1 : ∀ (inst : Fintype ↥(⊥ : AddSubgroup G)), @Fintype.card ↥(⊥ : AddSubgroup G) inst = 1 := fun inst =>
    (@Fintype.card_eq_one_iff _ inst).mpr ⟨⟨0, AddSubgroup.zero_mem _⟩, fun ⟨x, hx⟩ => Subtype.ext (AddSubgroup.mem_bot.mp hx)⟩
  have hncard_S : (OMA.S_opg_bases_of_many_weights.baseWeights M w).ncard = S_fin.card := by
    rw [← hS_eq, Set.ncard_coe_finset]
  have hsum_top : (∑ _ : G ⧸ (⊤ : AddSubgroup G), r) = r := by simp
  have hbd' : (S_fin.card : ℤ) ≥
      (Fintype.card (OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.stab S_fin) : ℤ) *
        ((OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.Xi (OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.stab S_fin) (∑ _ : G ⧸ (⊤ : AddSubgroup G), r) A : ℤ) -
          ((∑ _ : G ⧸ (⊤ : AddSubgroup G), r : ℕ) : ℤ) + 1) -
      (Fintype.card (⊤ : AddSubgroup G) : ℤ) *
        ((OMA.P_opg_bases_of_many_weights_R1_H2_R2_H1.Xi (⊤ : AddSubgroup G) (∑ _ : G ⧸ (⊤ : AddSubgroup G), r) A : ℤ) -
          ((∑ _ : G ⧸ (⊤ : AddSubgroup G), r : ℕ) : ℤ)) := hbd
  rw [hstab_eq, hsum_top, hbot1, hXi_top, hXi_bot] at hbd'
  rw [hncard_S, hE_ncard]
  push_cast at hbd' ⊢
  linarith
