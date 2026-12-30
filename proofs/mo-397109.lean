import OMAStatements.S_mo_397109
import Mathlib

-- Problem: mo-397109
-- Upstream: https://mathoverflow.net/questions/397109
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open Finset
namespace OMA.Aux397109
open OMA.S_mo_397109 Module Submodule

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Convenient form of adaptedness. -/
def Ad {κ : Type} (b : Basis κ K V) (Y : Submodule K V) : Prop :=
  Y ≤ span K (b '' {k | b k ∈ Y})

lemma ad_iff {κ : Type} (b : Basis κ K V) (Y : Submodule K V) : AdaptedTo b Y ↔ Ad b Y := by
  constructor
  · rintro ⟨s, rfl⟩
    have : s ⊆ {k | b k ∈ span K (b '' s)} := fun k hk =>
      subset_span (Set.mem_image_of_mem _ hk)
    exact span_mono (Set.image_mono this)
  · intro h
    refine ⟨{k | b k ∈ Y}, le_antisymm h ?_⟩
    rw [span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact hk

lemma exists_proj {κ : Type} (b : Basis κ K V) (X : Submodule K V) (hX : Ad b X) :
    ∃ π : V →ₗ[K] V, (∀ x ∈ X, π x = 0) ∧ (∀ w, w - π w ∈ X) ∧
      (∀ Y, Ad b Y → ∀ y ∈ Y, π y ∈ Y) ∧ ∀ w, π w ∈ span K (b '' {k | b k ∉ X}) := by
  classical
  refine ⟨b.constr K (fun k => if b k ∈ X then 0 else b k), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : span K (b '' {k | b k ∈ X}) ≤
        LinearMap.ker (b.constr K (fun k => if b k ∈ X then 0 else b k)) := by
      rw [span_le]; rintro _ ⟨k, hk, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Basis.constr_basis]
      exact if_pos hk
    exact h1 (hX hx)
  · intro w
    have h1 : (⊤ : Submodule K V) ≤
        comap (LinearMap.id - b.constr K (fun k => if b k ∈ X then 0 else b k)) X := by
      rw [← b.span_eq, span_le]; rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, mem_comap, LinearMap.sub_apply, LinearMap.id_apply,
        Basis.constr_basis]
      split_ifs with h <;> simp [h]
    exact h1 mem_top
  · intro Y hY y hy
    have h1 : span K (b '' {k | b k ∈ Y}) ≤
        comap (b.constr K (fun k => if b k ∈ X then 0 else b k)) Y := by
      rw [span_le]; rintro _ ⟨k, hk, rfl⟩
      simp only [SetLike.mem_coe, mem_comap, Basis.constr_basis]
      split_ifs
      · exact zero_mem _
      · exact hk
    exact h1 (hY hy)
  · intro w
    have h1 : (⊤ : Submodule K V) ≤
        comap (b.constr K (fun k => if b k ∈ X then 0 else b k))
          (span K (b '' {k | b k ∉ X})) := by
      rw [← b.span_eq, span_le]; rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, mem_comap, Basis.constr_basis]
      split_ifs with h
      · exact zero_mem _
      · exact subset_span ⟨k, h, rfl⟩
    exact h1 mem_top

lemma lin_helly [FiniteDimensional K V] (X : Submodule K V) (U : Finset (Submodule K V)) :
    ∃ J ⊆ U, J.card ≤ finrank K X ∧ ∀ x ∈ X, (∀ Y ∈ J, x ∈ Y) → ∀ Y ∈ U, x ∈ Y := by
  classical
  suffices h : ∃ J ⊆ U, J.card + finrank K ↥(X ⊓ J.inf id) ≤ finrank K X ∧
      X ⊓ J.inf id ≤ U.inf id by
    obtain ⟨J, hJU, hc, hle⟩ := h
    refine ⟨J, hJU, by omega, fun x hx hJ Y hY => ?_⟩
    have h1 : x ∈ X ⊓ J.inf id := ⟨hx, (mem_finsetInf).2 hJ⟩
    exact (inf_le hY : U.inf id ≤ id Y) (hle h1)
  induction U using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simpa using Submodule.finrank_mono inf_le_left, by simp⟩
  | insert Y U hY ih =>
    obtain ⟨J, hJU, hc, hle⟩ := ih
    by_cases h : X ⊓ J.inf id ≤ Y
    · refine ⟨J, hJU.trans (subset_insert _ _), hc, ?_⟩
      rw [inf_insert]; exact le_inf h hle
    · refine ⟨insert Y J, insert_subset_insert _ hJU, ?_, ?_⟩
      · have hYJ : Y ∉ J := fun h' => hY (hJU h')
        rw [card_insert_of_notMem hYJ, inf_insert]
        have hlt : X ⊓ (id Y ⊓ J.inf id) < X ⊓ J.inf id := by
          refine lt_of_le_of_ne (inf_le_inf_left _ inf_le_right) fun heq => h ?_
          rw [← heq]; exact inf_le_right.trans inf_le_left
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      · rw [inf_insert, inf_insert]
        exact le_inf (inf_le_right.trans inf_le_left) ((inf_le_inf_left _ inf_le_right).trans hle)

lemma restrict_basis {κ : Type} (b : Basis κ K V) (X : Submodule K V) (hX : Ad b X) :
    ∃ (ι : Type) (c : Basis ι K X), ∀ Y, Ad b Y → Ad c (comap X.subtype Y) := by
  classical
  let v : {k // b k ∈ X} → X := fun k => ⟨b k, k.2⟩
  have hli : LinearIndependent K v := by
    apply LinearIndependent.of_comp X.subtype
    exact b.linearIndependent.comp Subtype.val Subtype.val_injective
  have himg : ∀ t : Set κ, X.subtype '' (v '' {k | (k : κ) ∈ t}) = b '' ({k | b k ∈ X} ∩ t) := by
    intro t; ext z; constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨k, ⟨k.2, hk⟩, rfl⟩
    · rintro ⟨k, ⟨hkX, hk⟩, rfl⟩; exact ⟨_, ⟨⟨k, hkX⟩, hk, rfl⟩, rfl⟩
  have hinter : ∀ Y, Ad b Y → X ⊓ Y ≤ span K (b '' ({k | b k ∈ X} ∩ {k | b k ∈ Y})) := by
    intro Y hY y hy
    rw [b.mem_span_image]
    have h1 := (b.mem_span_image).1 (hX hy.1)
    have h2 := (b.mem_span_image).1 (hY hy.2)
    exact Set.subset_inter h1 h2
  have hsp : ⊤ ≤ span K (Set.range v) := by
    have : map X.subtype (span K (Set.range v)) = map X.subtype ⊤ := by
      rw [map_span, map_subtype_top]
      have : X.subtype '' Set.range v = b '' {k | b k ∈ X} := by
        ext z; constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, k.2, rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
      rw [this]
      exact le_antisymm (span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact hk)) hX
    exact (map_injective_of_injective X.injective_subtype this).ge
  refine ⟨_, Basis.mk hli hsp, fun Y hY => ?_⟩
  intro y hy
  have hy' : (y : V) ∈ X ⊓ Y := ⟨y.2, hy⟩
  have h3 := hinter Y hY hy'
  rw [← himg {k | b k ∈ Y}, ← map_span] at h3
  obtain ⟨z, hz, hzy⟩ := h3
  have hzy' : z = y := Subtype.ext hzy
  subst hzy'
  refine span_mono ?_ hz
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨k, ?_, by simp [Basis.mk_apply]⟩
  show (Basis.mk hli hsp) k ∈ comap X.subtype Y
  rw [Basis.mk_apply]; exact hk

lemma quot_basis {κ : Type} (b : Basis κ K V) (X : Submodule K V) (hX : Ad b X) :
    ∃ (ι : Type) (c : Basis ι K (V ⧸ X)), ∀ Y, Ad b Y → Ad c (map X.mkQ Y) := by
  classical
  obtain ⟨π, hπ0, hπ1, hπ2, hπ3⟩ := exists_proj b X hX
  have hXeq : X = span K (b '' {k | b k ∈ X}) :=
    le_antisymm hX (span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact hk))
  have hcompl : IsCompl X (span K (b '' {k | b k ∉ X})) := by
    have := b.linearIndependent.isCompl_span_image b.span_eq
      (isCompl_compl (x := {k | b k ∈ X}))
    rw [← hXeq] at this
    exact this
  have hX' : Ad b (span K (b '' {k | b k ∉ X})) :=
    span_mono (Set.image_mono fun k hk => subset_span ⟨k, hk, rfl⟩)
  obtain ⟨ι, c', hc'⟩ := restrict_basis b _ hX'
  let e := (quotientEquivOfIsCompl X _ hcompl).symm
  have he : ∀ x : span K (b '' {k | b k ∉ X}), e x = X.mkQ x := fun x => rfl
  refine ⟨ι, c'.map e, fun Y hY => ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 : (⟨π y, hπ3 y⟩ : span K (b '' {k | b k ∉ X})) ∈
      comap (span K (b '' {k | b k ∉ X})).subtype Y := hπ2 Y hY y hy
  have h2 := hc' Y hY h1
  have h3 : X.mkQ y = e ⟨π y, hπ3 y⟩ := by
    rw [he]
    have := hπ1 y
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero X).2 this
  rw [h3]
  have h4 : e ⟨π y, hπ3 y⟩ ∈ map (e : _ →ₗ[K] _) (span K (c' '' {i | c' i ∈
      comap (span K (b '' {k | b k ∉ X})).subtype Y})) := ⟨_, h2, rfl⟩
  rw [map_span] at h4
  refine span_mono ?_ h4
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  refine ⟨i, ?_, by simp⟩
  show (c'.map e) i ∈ map X.mkQ Y
  rw [Basis.map_apply, he]
  exact ⟨_, hi, rfl⟩

lemma glue {ι κ : Type} (X : Submodule K V) (bX : Basis ι K X) (c : Basis κ K (V ⧸ X))
    (v : κ → V) (hv : ∀ j, X.mkQ (v j) = c j) :
    ∃ B : Basis (ι ⊕ κ) K V, (∀ i, B (Sum.inl i) = bX i) ∧ ∀ j, B (Sum.inr j) = v j := by
  have br : X.mkQ ∘ v = c := funext hv
  have hli : LinearIndependent K (Sum.elim (fun i => (bX i : V)) v) := by
    apply LinearIndependent.sumElim_of_quotient bX.linearIndependent
    have := c.linearIndependent
    rw [← br] at this
    exact this
  have hsp : ⊤ ≤ span K (Set.range (Sum.elim (fun i => (bX i : V)) v)) := by
    rw [Set.Sum.elim_range, span_union,
      show Set.range (fun i ↦ (bX i : V)) = X.subtype '' (Set.range (fun i ↦ bX i)) by aesop,
      ← map_span, bX.span_eq, Submodule.map_top, range_subtype, top_le_iff,
      ← map_mkQ_eq_top, map_span, ← Set.range_comp, ← c.span_eq]
    congr 2
  exact ⟨Basis.mk hli hsp, fun i => by simp, fun j => by simp⟩

theorem helly_aux (K : Type) [Field K] : ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V], finrank K V = n → ∀ T : Finset (Submodule K V),
    (∀ J : Finset (Submodule K V), J ⊆ T → J.card ≤ n + 1 →
      ∃ (κ : Type) (b : Basis κ K V), ∀ Y ∈ J, Ad b Y) →
    ∃ (κ : Type) (b : Basis κ K V), ∀ Y ∈ T, Ad b Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn T hT
  classical
  by_cases hex : ∃ X ∈ T, X ≠ ⊥ ∧ X ≠ ⊤
  swap
  · push Not at hex
    refine ⟨_, finBasis K V, fun Y hY => ?_⟩
    by_cases h0 : Y = ⊥
    · subst h0; exact bot_le
    · have h1 := hex Y hY h0
      subst h1
      have : {k | (finBasis K V) k ∈ (⊤ : Submodule K V)} = Set.univ := by ext; simp
      unfold Ad
      rw [this, Set.image_univ, Basis.span_eq]
  obtain ⟨X, hXT, hX0, hX1⟩ := hex
  have hd1 : 0 < finrank K X := by
    rw [Nat.pos_iff_ne_zero]; intro h; exact hX0 (Submodule.finrank_eq_zero.1 h)
  have hd2 : finrank K X < n := hn ▸ Submodule.finrank_lt hX1
  have hq : finrank K (V ⧸ X) + finrank K X = n := hn ▸ Submodule.finrank_quotient_add_finrank X
  -- Step A: the trace on `X`
  obtain ⟨ι, bX, hbX⟩ : ∃ (ι : Type) (bX : Basis ι K X), ∀ Y ∈ T, Ad bX (comap X.subtype Y) := by
    have := ih (finrank K X) hd2 X rfl (T.image (comap X.subtype)) ?_
    · obtain ⟨ι, bX, h⟩ := this
      exact ⟨ι, bX, fun Y hY => h _ (mem_image_of_mem _ hY)⟩
    · intro J1 hJ1 hc
      have hch : ∀ Y1 ∈ J1, ∃ Y ∈ T, comap X.subtype Y = Y1 :=
        fun Y1 h => mem_image.1 (hJ1 h)
      choose! g hgT hg using hch
      obtain ⟨κ, b, hb⟩ := hT (insert X (J1.image g)) (by
          intro Z hZ; rcases mem_insert.1 hZ with rfl | hZ
          · exact hXT
          · obtain ⟨Y1, hY1, rfl⟩ := mem_image.1 hZ; exact hgT _ hY1)
        (by
          have := card_insert_le X (J1.image g)
          have := card_image_le (s := J1) (f := g)
          omega)
      obtain ⟨ι, c, hc'⟩ := restrict_basis b X (hb X (mem_insert_self _ _))
      refine ⟨ι, c, fun Y1 hY1 => ?_⟩
      have := hc' (g Y1) (hb _ (mem_insert_of_mem (mem_image_of_mem _ hY1)))
      rwa [hg Y1 hY1] at this
  -- Step B: the image in `V ⧸ X`
  obtain ⟨κ, c, hc⟩ : ∃ (κ : Type) (c : Basis κ K (V ⧸ X)), ∀ Y ∈ T, Ad c (map X.mkQ Y) := by
    have := ih (finrank K (V ⧸ X)) (by omega) (V ⧸ X) rfl (T.image (map X.mkQ)) ?_
    · obtain ⟨ι, bX, h⟩ := this
      exact ⟨ι, bX, fun Y hY => h _ (mem_image_of_mem _ hY)⟩
    · intro J1 hJ1 hc
      have hch : ∀ Y1 ∈ J1, ∃ Y ∈ T, map X.mkQ Y = Y1 :=
        fun Y1 h => mem_image.1 (hJ1 h)
      choose! g hgT hg using hch
      obtain ⟨κ, b, hb⟩ := hT (insert X (J1.image g)) (by
          intro Z hZ; rcases mem_insert.1 hZ with rfl | hZ
          · exact hXT
          · obtain ⟨Y1, hY1, rfl⟩ := mem_image.1 hZ; exact hgT _ hY1)
        (by
          have := card_insert_le X (J1.image g)
          have := card_image_le (s := J1) (f := g)
          omega)
      obtain ⟨ι, c, hc'⟩ := quot_basis b X (hb X (mem_insert_self _ _))
      refine ⟨ι, c, fun Y1 hY1 => ?_⟩
      have := hc' (g Y1) (hb _ (mem_insert_of_mem (mem_image_of_mem _ hY1)))
      rwa [hg Y1 hY1] at this
  -- Step C: lifts
  have hlift : ∀ j : κ, ∃ v : V, X.mkQ v = c j ∧ ∀ Y ∈ T, c j ∈ map X.mkQ Y → v ∈ Y := by
    intro j
    obtain ⟨J, hJU, hJc, hJ⟩ := lin_helly X (T.filter (fun Y => c j ∈ map X.mkQ Y))
    obtain ⟨w, hw⟩ := X.mkQ_surjective (c j)
    have key : ∀ J' : Finset (Submodule K V), J' ⊆ T.filter (fun Y => c j ∈ map X.mkQ Y) →
        J'.card ≤ finrank K X + 1 → ∃ p, X.mkQ p = c j ∧ ∀ Y ∈ J', p ∈ Y := by
      intro J' hJ' hcard
      obtain ⟨κ', b, hb⟩ := hT (insert X J') (by
          intro Z hZ; rcases mem_insert.1 hZ with rfl | hZ
          · exact hXT
          · exact (mem_filter.1 (hJ' hZ)).1)
        (by have := card_insert_le X J'; omega)
      obtain ⟨π, hπ0, hπ1, hπ2, -⟩ := exists_proj b X (hb X (mem_insert_self _ _))
      refine ⟨π w, ?_, fun Y hY => ?_⟩
      · rw [← hw]; symm
        rw [← sub_eq_zero, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero X).2 (hπ1 w)
      · have hYc := (mem_filter.1 (hJ' hY)).2
        rw [← hw] at hYc
        obtain ⟨y, hy, hyw⟩ := hYc
        have hx : w - y ∈ X := by
          rw [← Submodule.Quotient.mk_eq_zero X]
          have : X.mkQ (w - y) = 0 := by rw [map_sub, hyw, sub_self]
          exact this
        have hπ : π w = π y := by
          have := hπ0 _ hx
          rwa [map_sub, sub_eq_zero] at this
        rw [hπ]; exact hπ2 Y (hb Y (mem_insert_of_mem hY)) y hy
    obtain ⟨p0, hp0, hp0J⟩ := key J hJU (by omega)
    refine ⟨p0, hp0, fun Y hY hYc => ?_⟩
    have hYU : Y ∈ T.filter (fun Y => c j ∈ map X.mkQ Y) := mem_filter.2 ⟨hY, hYc⟩
    obtain ⟨p, hp, hpJ⟩ := key (insert Y J) (insert_subset hYU hJU)
      (by have := card_insert_le Y J; omega)
    have hx : p0 - p ∈ X := by
      rw [← Submodule.Quotient.mk_eq_zero X]
      have : X.mkQ (p0 - p) = 0 := by rw [map_sub, hp0, hp, sub_self]
      exact this
    have h1 := hJ (p0 - p) hx
      (fun Z hZ => sub_mem (hp0J Z hZ) (hpJ Z (mem_insert_of_mem hZ))) Y hYU
    have h2 := add_mem h1 (hpJ Y (mem_insert_self _ _))
    simpa using h2
  choose v hv1 hv2 using hlift
  obtain ⟨B, hBl, hBr⟩ := glue X bX c v hv1
  refine ⟨_, B, fun Y hY => ?_⟩
  intro y hy
  have h1 : X.mkQ y ∈ span K (c '' {j | c j ∈ map X.mkQ Y}) := hc Y hY ⟨y, hy, rfl⟩
  have h2 : span K (c '' {j | c j ∈ map X.mkQ Y}) ≤
      map X.mkQ (span K (B '' {k | B k ∈ Y}) ⊓ Y) := by
    rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hvY : v j ∈ Y := hv2 j Y hY hj
    refine ⟨v j, ⟨subset_span ⟨Sum.inr j, ?_, hBr j⟩, hvY⟩, hv1 j⟩
    show B (Sum.inr j) ∈ Y
    rw [hBr]; exact hvY
  obtain ⟨z, ⟨hzZ, hzY⟩, hz⟩ := h2 h1
  have hx : y - z ∈ X := by
    rw [← Submodule.Quotient.mk_eq_zero X]
    have : X.mkQ (y - z) = 0 := by rw [map_sub, hz, sub_self]
    exact this
  have h3 : (⟨y - z, hx⟩ : X) ∈ comap X.subtype Y := sub_mem hy hzY
  have h4 := hbX Y hY h3
  have h5 : y - z ∈ map X.subtype (span K (bX '' {i | bX i ∈ comap X.subtype Y})) :=
    ⟨_, h4, rfl⟩
  rw [map_span] at h5
  have h6 : span K (X.subtype '' (bX '' {i | bX i ∈ comap X.subtype Y})) ≤
      span K (B '' {k | B k ∈ Y}) := by
    rw [span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    refine subset_span ⟨Sum.inl i, ?_, hBl i⟩
    show B (Sum.inl i) ∈ Y
    rw [hBl]; exact hi
  have h7 := add_mem hzZ (h6 h5)
  simpa using h7

end OMA.Aux397109

open OMA.S_mo_397109 OMA.Aux397109 Module Submodule in
set_option maxHeartbeats 3400000 in
theorem OMA.solution : type_of% @OMA.S_mo_397109.main := by
  intro K _ V _ _ _
  classical
  constructor
  · intro ι _ F _ h
    have key : ∀ J : Finset (Submodule K V), J ⊆ univ.biUnion F →
        J.card ≤ finrank K V + 1 →
        ∃ (κ : Type) (b : Basis κ K V), ∀ Y ∈ J, Ad b Y := by
      intro J hJ hc
      have hch : ∀ Y ∈ J, ∃ i, Y ∈ F i := fun Y hY => by
        simpa using mem_biUnion.1 (hJ hY)
      rcases J.eq_empty_or_nonempty with rfl | ⟨Y0, hY0⟩
      · obtain ⟨κ, b, -⟩ := h ∅ (by simp)
        exact ⟨κ, b, by simp⟩
      obtain ⟨i0, -⟩ := hch Y0 hY0
      have : Nonempty ι := ⟨i0⟩
      choose! g hg using hch
      obtain ⟨κ, b, hb⟩ := h (J.image g) (card_image_le.trans hc)
      exact ⟨κ, b, fun Y hY => (ad_iff b Y).1 (hb _ (mem_image_of_mem _ hY) Y (hg Y hY))⟩
    obtain ⟨κ, b, hb⟩ := helly_aux K _ V rfl (univ.biUnion F) key
    exact ⟨κ, b, fun i X hX =>
      (ad_iff b X).2 (hb X (mem_biUnion.2 ⟨i, mem_univ _, hX⟩))⟩

  · intro h2
    let b := finBasis K V
    let u : Fin (finrank K V + 1) → V := Fin.lastCases (∑ k, b k) (fun j => b j)
    have hul : u (Fin.last _) = ∑ k, b k := by simp [u]
    have huc : ∀ j, u (Fin.castSucc j) = b j := by simp [u]
    have : Nontrivial (Fin (finrank K V)) := Fin.nontrivial_iff_two_le.2 h2
    have : Nontrivial (Fin (finrank K V + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    have hrs : ∀ m, b.repr (∑ k, b k) m = 1 := by
      intro m; simp [map_sum, Finsupp.single_apply]
    have hrb : ∀ j m, b.repr (b j) m = if j = m then 1 else 0 := by
      intro j m; simp [Finsupp.single_apply]
    have hnp : ∀ i j, i ≠ j → u i ∉ span K {u j} := by
      intro i j hij hmem
      obtain ⟨a, ha⟩ := mem_span_singleton.1 hmem
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact hij rfl
        | cast j =>
          rw [hul, huc] at ha
          obtain ⟨m, hm⟩ := exists_ne j
          have h1 := congrArg (fun x => b.repr x m) ha
          simp only [map_smul, Finsupp.smul_apply, hrs, hrb, smul_eq_mul] at h1
          rw [if_neg (Ne.symm hm)] at h1
          simp at h1
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [hul, huc] at ha
          obtain ⟨m, hm⟩ := exists_ne i
          have h1 := congrArg (fun x => b.repr x m) ha
          have h3 := congrArg (fun x => b.repr x i) ha
          simp only [map_smul, Finsupp.smul_apply, hrs, hrb, smul_eq_mul] at h1 h3
          rw [if_neg (Ne.symm hm)] at h1
          simp at h1 h3
          rw [h1] at h3
          exact zero_ne_one h3
        | cast j =>
          rw [huc, huc] at ha
          have h1 := congrArg (fun x => b.repr x i) ha
          simp only [map_smul, Finsupp.smul_apply, hrb, smul_eq_mul] at h1
          have hji : j ≠ i := fun h => hij (by rw [h])
          rw [if_neg hji] at h1
          simp at h1
    have hne0 : ∀ i, u i ≠ 0 := by
      intro i h0
      obtain ⟨j, hj⟩ := exists_ne i
      exact hnp i j hj.symm (h0 ▸ zero_mem _)
    refine ⟨fun i => {span K {u i}}, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [coe_singleton]; exact Set.subsingleton_singleton.isChain
    · intro X hX
      rw [mem_singleton] at hX
      subst hX
      refine ⟨fun h => hne0 i (span_singleton_eq_bot.1 h), fun h => ?_⟩
      obtain ⟨j, hj⟩ := exists_ne i
      exact hnp j i hj (h ▸ mem_top)
    · intro J hJ
      by_cases hlast : Fin.last _ ∈ J
      · have hk : ∃ k : Fin (finrank K V), Fin.castSucc k ∉ J := by
          by_contra hcon
          push Not at hcon
          have : J = univ := by
            ext i; simp only [mem_univ, iff_true]
            induction i using Fin.lastCases with
            | last => exact hlast
            | cast i => exact hcon i
          rw [this, card_univ, Fintype.card_fin] at hJ
          omega
        obtain ⟨k, hk⟩ := hk
        let w : Fin (finrank K V) → V := Function.update b k (∑ m, b m)
        have hwk : w k = ∑ m, b m := Function.update_self ..
        have hwj : ∀ j, j ≠ k → w j = b j := fun j hj => Function.update_of_ne hj ..
        have hspan : ⊤ ≤ span K (Set.range w) := by
          rw [← b.span_eq, span_le]
          rintro _ ⟨j, rfl⟩
          by_cases hjk : j = k
          · subst hjk
            have : b j = w j - ∑ m ∈ univ.erase j, w m := by
              rw [sum_congr rfl (fun m hm => hwj m (ne_of_mem_erase hm)), hwk,
                ← add_sum_erase _ _ (mem_univ j)]
              simp
            rw [this]
            exact sub_mem (subset_span ⟨j, rfl⟩) (sum_mem fun m _ => subset_span ⟨m, rfl⟩)
          · rw [← hwj j hjk]; exact subset_span ⟨j, rfl⟩
        refine ⟨_, basisOfTopLeSpanOfCardEqFinrank w hspan (by simp), fun i hi X hX => ?_⟩
        rw [mem_singleton] at hX
        subst hX
        induction i using Fin.lastCases with
        | last =>
          refine ⟨{k}, ?_⟩
          rw [Set.image_singleton, coe_basisOfTopLeSpanOfCardEqFinrank, hwk, hul]
        | cast j =>
          have hjk : j ≠ k := fun h => hk (h ▸ hi)
          refine ⟨{j}, ?_⟩
          rw [Set.image_singleton, coe_basisOfTopLeSpanOfCardEqFinrank, hwj j hjk, huc]
      · refine ⟨_, b, fun i hi X hX => ?_⟩
        rw [mem_singleton] at hX
        subst hX
        induction i using Fin.lastCases with
        | last => exact absurd hi hlast
        | cast j =>
          refine ⟨{j}, ?_⟩
          rw [Set.image_singleton, huc]
    · rintro ⟨κ, b', hb'⟩
      have hs : ∀ i, ∃ s : Set κ, span K {u i} = span K (b' '' s) := fun i =>
        hb' i _ (mem_singleton_self _)
      choose s hs using hs
      have hsne : ∀ i, ∃ k, k ∈ s i := by
        intro i
        by_contra hcon
        push Not at hcon
        have : s i = ∅ := Set.eq_empty_of_forall_notMem hcon
        have h1 := hs i
        rw [this, Set.image_empty, span_empty] at h1
        exact hne0 i (span_singleton_eq_bot.1 h1)
      choose k hk using hsne
      have hkmem : ∀ i, b' (k i) ∈ span K {u i} := fun i => by
        rw [hs i]; exact subset_span ⟨k i, hk i, rfl⟩
      have hrev : ∀ i, u i ∈ span K {b' (k i)} := by
        intro i
        obtain ⟨a, ha⟩ := mem_span_singleton.1 (hkmem i)
        have ha0 : a ≠ 0 := by
          rintro rfl
          rw [zero_smul] at ha
          exact b'.ne_zero (k i) ha.symm
        rw [mem_span_singleton]
        refine ⟨a⁻¹, ?_⟩
        rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      have hinj : Function.Injective k := by
        intro i j hij
        by_contra hne
        have h1 : span K {b' (k i)} ≤ span K {u j} := by
          rw [span_le, Set.singleton_subset_iff, hij]; exact hkmem j
        exact hnp i j hne (h1 (hrev i))
      have : Finite κ := Module.Finite.finite_basis b'
      let _ : Fintype κ := Fintype.ofFinite κ
      have h1 := Fintype.card_le_of_injective k hinj
      rw [Fintype.card_fin, ← finrank_eq_card_basis b'] at h1
      omega

