import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-! Two-star absorption for saturated triple packings. -/

open private E19NineStar.cover_inter E19NineStar.pick E19NineStar.steer E19NineStar.insert_inj
  E19NineStar.Packing E19NineStar.Packing.size E19NineStar.Packing.linear
  E19NineStar.Packing.paired E19NineStar.complete E19NineStar.SaturatedRecovery
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

open private E19NineStar.Pairs E19NineStar.Point E19NineStar.Space from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
open private E19H4H3.Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

open Finset E19NineStar
open scoped Classical

namespace E19TwoStars

private abbrev V := Fin 12
private abbrev Bl := Finset V
private abbrev Sp := Finset Bl
private abbrev I := Fin 8
private abbrev deg (T : Sp) (x : V) := (T.filter (fun a => x ∈ a)).card
private abbrev Color (T : Sp) := T → I

private def fiber {T : Sp} (c : Color T) (i : I) := T.attach.filter (fun a => c a = i)
private def cover {T : Sp} (c : Color T) (i : I) := (fiber c i).biUnion Subtype.val

private theorem mem_cover {T : Sp} {c : Color T} {i : I} {v : V} :
    v ∈ cover c i ↔ ∃ a : T, c a = i ∧ v ∈ a.1 := by
  simp [cover, fiber]

private lemma grouped {α : Type*} (K : Finset α) (F : Finset I)
    (c : α → I) (f : α → ℕ) :
    (∑ i ∈ F, ∑ a ∈ K.filter (fun a => c a = i), f a) =
      ∑ a ∈ K.filter (fun a => c a ∈ F), f a := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [eq_comm (a := c a)]
  rw [sum_ite_eq']

private theorem color_cost {T : Sp} {c : Color T}
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (hpair : ∀ i, (fiber c i).card ≤ 2)
    (X : Bl) (hX : X.card = 6) (B : Finset I)
    (hfill : ∀ i ∈ B, 5 ≤ (X ∩ cover c i).card) :
    B.card ≤ 3 := by
  let cost (a : T) := ((a.1 ∩ X).card).choose 2
  have hsum (i : I) (hi : i ∈ B) : 4 ≤ ∑ a ∈ fiber c i, cost a := by
    have hsub : X ∩ cover c i ⊆ (fiber c i).biUnion (fun a => a.1 ∩ X) := by
      intro v hv
      obtain ⟨a, ha, hva⟩ := mem_biUnion.mp (mem_inter.mp hv).2
      exact mem_biUnion.mpr ⟨a, ha, mem_inter.mpr ⟨hva, (mem_inter.mp hv).1⟩⟩
    have hcnt := (hfill i hi).trans ((card_le_card hsub).trans card_biUnion_le)
    have hug (a : T) : (a.1 ∩ X).card ≤ 3 :=
      (card_le_card inter_subset_left).trans_eq (hsize a.1 a.2)
    have hhas : ∃ a ∈ fiber c i, (a.1 ∩ X).card = 3 := by
      by_contra! h
      have hsum := sum_le_sum (g := fun _ => 2) (s := fiber c i) (fun a ha =>
        show (a.1 ∩ X).card ≤ 2 from by have := h a ha; have := hug a; omega)
      rw [sum_const, smul_eq_mul] at hsum
      have := hpair i
      omega
    obtain ⟨a, ha, ha3⟩ := hhas
    rw [← insert_erase ha, sum_insert (notMem_erase _ _)] at hcnt ⊢
    rw [ha3] at hcnt
    have hcard : (erase (fiber c i) a).card ≤ 1 := by
      rw [card_erase_of_mem ha]
      have := hpair i
      omega
    have hen : (erase (fiber c i) a).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hcnt
      omega
    obtain ⟨b, hb⟩ := hen
    have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
      (by simpa using hcard)
    rw [← he, sum_singleton] at hcnt ⊢
    have hc := hug b
    dsimp [cost]
    rw [ha3]
    interval_cases (b.1 ∩ X).card <;> first | decide | omega
  have h := sum_le_sum hsum
  rw [sum_const, smul_eq_mul] at h
  change B.card * 4 ≤ ∑ i ∈ B, ∑ a ∈ T.attach.filter (fun a => c a = i), cost a at h
  rw [grouped] at h
  have hall := E19H4R1Analytic.sum_choose_two_inter_le hlin X
  rw [hX] at hall
  change ∑ a ∈ T, (a ∩ X).card.choose 2 ≤ 15 at hall
  have hcap := sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun a => c a ∈ B) T.attach) (fun a _ _ => Nat.zero_le (cost a))
  have heq : ∑ a ∈ T.attach, cost a = ∑ a ∈ T, (a ∩ X).card.choose 2 := by
    exact sum_attach T (fun a : Bl => (a ∩ X).card.choose 2)
  omega

private theorem partial_hall {F : Finset I} {A : F → Bl}
    (hHall : ∀ B : Finset F, B.card ≤ (B.biUnion A).card + 2) :
    ∃ (G : Finset F) (g : G → V), F.card ≤ G.card + 2 ∧
      Function.Injective g ∧ ∀ i, g i ∈ A i.1 := by
  let A' (i : F) : Finset (V ⊕ Fin 2) :=
    (A i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hh (B : Finset F) : B.card ≤ (B.biUnion A').card := by
    by_cases hB : B.Nonempty
    · obtain ⟨i, hi⟩ := hB
      let L : Finset (V ⊕ Fin 2) := (B.biUnion A).map ⟨Sum.inl, Sum.inl_injective⟩
      let R : Finset (V ⊕ Fin 2) := univ.map ⟨Sum.inr, Sum.inr_injective⟩
      have hdis : Disjoint L R := by simp [L, R, disjoint_left]
      have hs : L ∪ R ⊆ B.biUnion A' := by
        intro p hp
        rcases mem_union.mp hp with h | h
        · obtain ⟨v, hv, rfl⟩ := mem_map.mp h
          obtain ⟨j, hj, hva⟩ := mem_biUnion.mp hv
          exact mem_biUnion.mpr ⟨j, hj, mem_union_left _ (mem_map.mpr ⟨v, hva, rfl⟩)⟩
        · exact mem_biUnion.mpr ⟨i, hi, mem_union_right _ h⟩
      refine (hHall B).trans ?_
      simpa [card_union_of_disjoint hdis, L, R] using card_le_card hs
    · simp [not_nonempty_iff_eq_empty.mp hB]
  obtain ⟨f, hf, ha⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A').mp hh
  let G : Finset F := univ.filter fun i => ∃ v, f i = Sum.inl v
  let J : Finset F := univ \ G
  have hJ : J.card ≤ 2 := by
    have hj (i : J) : ∃ j, f i.1 = Sum.inr j := by
      have hn := (mem_sdiff.mp i.2).2
      cases h : f i.1 with
      | inl v => exact (hn (mem_filter.mpr ⟨mem_univ _, v, h⟩)).elim
      | inr j => exact ⟨j, rfl⟩
    choose g hg using hj
    have hi : Function.Injective g := by
      intro a b h
      exact Subtype.ext (hf ((hg a).trans (h ▸ (hg b).symm)))
    simpa using Fintype.card_le_of_injective g hi
  have hcard := card_sdiff_add_card_eq_card (subset_univ G)
  have hcnt : F.card ≤ G.card + 2 := by
    change J.card + G.card = (univ : Finset F).card at hcard
    simp only [card_univ, Fintype.card_coe] at hcard
    omega
  have hg (i : G) : ∃ v, f i.1 = Sum.inl v := (mem_filter.mp i.2).2
  choose g hg' using hg
  refine ⟨G, g, hcnt, fun a b h => Subtype.ext (hf ((hg' a).trans (h ▸ (hg' b).symm))), ?_⟩
  intro i
  have hm := ha i.1
  rw [hg' i] at hm
  simpa [A'] using hm

private theorem second_star {T : Sp} {c : Color T}
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (hpair : ∀ i, (fiber c i).card ≤ 2)
    {W : Bl} (hW : 8 ≤ W.card) {F : Finset I} (hF : 7 ≤ F.card)
    (D : I → Bl) (hD : ∀ i, (D i).card ≤ 1)
    (hfreq : ∀ v ∈ W, (univ.filter fun i => v ∈ cover c i ∪ D i).card ≤ 5) :
    ∃ (G : Finset F) (g : G → V), 5 ≤ G.card ∧ Function.Injective g ∧
      ∀ i, g i ∈ W \ (cover c i.1.1 ∪ D i.1.1) := by
  let A (i : F) := W \ (cover c i.1 ∪ D i.1)
  have hHall (B : Finset F) : B.card ≤ (B.biUnion A).card + 2 := by
    let Y := W \ B.biUnion A
    have hsplit := card_sdiff_add_card_eq_card
      (show B.biUnion A ⊆ W from fun v hv => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
        exact (mem_sdiff.mp hi).1)
    change Y.card + (B.biUnion A).card = W.card at hsplit
    have hY (v : V) (hv : v ∈ Y) (i : F) (hi : i ∈ B) :
        v ∈ cover c i.1 ∪ D i.1 := by
      by_contra hn
      exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr
        ⟨i, hi, mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hn⟩⟩)
    have hbi : Set.InjOn (fun j : F => j.1) B := fun _ _ _ _ he => Subtype.ext he
    have hcard : (B.image (fun j => j.1)).card = B.card :=
      card_image_of_injOn hbi
    have hB8 : B.card ≤ 8 := by
      rw [← hcard]
      simpa using card_le_univ (B.image (fun j => j.1))
    by_cases hsmall : B.card ≤ 2
    · omega
    by_cases h5 : B.card ≤ 4
    · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < B.card from by omega)
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (B.erase i).card from by
        rw [card_erase_of_mem hi]; omega)
      obtain ⟨hne, hjB⟩ := mem_erase.mp hj
      have hbound : (cover c i.1 ∩ cover c j.1).card ≤ 4 := by
        apply E19NineStar.cover_inter Subtype.val (hpair i.1) (hpair j.1)
        intro a ha b hb
        have ha' := (mem_filter.mp ha).2
        have hb' := (mem_filter.mp hb).2
        exact hlin a.1 a.2 b.1 b.2 (fun he => hne (Subtype.ext
          (hb'.symm.trans ((congrArg c (Subtype.ext he)).symm.trans ha'))))
      have hsub : Y ⊆ (cover c i.1 ∩ cover c j.1) ∪ (D i.1 ∪ D j.1) := by
        intro v hv
        rcases mem_union.mp (hY v hv i hi) with h | h
        · rcases mem_union.mp (hY v hv j hjB) with h' | h'
          · exact mem_union_left _ (mem_inter.mpr ⟨h,h'⟩)
          · exact mem_union_right _ (mem_union_right _ h')
        · exact mem_union_right _ (mem_union_left _ h)
      have ht := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add hbound ((card_union_le _ _).trans (Nat.add_le_add (hD _) (hD _)))))
      omega
    by_cases h6 : B.card = 5
    · by_contra! ha
      obtain ⟨X, hXY, hX⟩ := exists_subset_card_eq (s := Y) (n := 6) (by omega)
      have hm (i : I) (hi : i ∈ B.image (fun j => j.1)) : 5 ≤ (X ∩ cover c i).card := by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        have hs : X ⊆ (X ∩ cover c j.1) ∪ D j.1 := by
          intro v hv
          rcases mem_union.mp (hY v (hXY hv) j hj) with h | h
          · exact mem_union_left _ (mem_inter.mpr ⟨hv,h⟩)
          · exact mem_union_right _ h
        have hh := (card_le_card hs).trans (card_union_le _ _)
        have hd := hD j.1
        omega
      have := color_cost hsize hlin hpair X hX (B.image (fun j => j.1)) hm
      omega
    · have he : Y = ∅ := by
        by_contra hn
        obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hn
        have hs : B.image (fun j => j.1) ⊆ univ.filter (fun i => v ∈ cover c i ∪ D i) := by
          intro j hj
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
          exact mem_filter.mpr ⟨mem_univ _, hY v hv i hi⟩
        have hh := (card_le_card hs).trans (hfreq v (mem_sdiff.mp hv).1)
        omega
      rw [he, card_empty, zero_add] at hsplit
      omega
  obtain ⟨G, g, hG, hg, hga⟩ := partial_hall hHall
  exact ⟨G, g, by omega, hg, hga⟩

end E19TwoStars


namespace E19TwoStars

private def neighbors (T : Sp) (x : V) : Bl :=
  (T.filter fun a => x ∈ a).biUnion (fun a => a.erase x)

private theorem mem_neighbors {T : Sp} {x y : V} :
    y ∈ neighbors T x ↔ y ≠ x ∧ ∃ a ∈ T, x ∈ a ∧ y ∈ a := by
  simp only [neighbors, mem_biUnion, mem_filter, mem_erase]
  constructor
  · rintro ⟨a, ⟨ha,hax⟩, hne,hya⟩
    exact ⟨hne,a,ha,hax,hya⟩
  · rintro ⟨hne,a,ha,hax,hya⟩
    exact ⟨a,⟨ha,hax⟩,hne,hya⟩

private theorem card_neighbors {T : Sp} (h : E19NineStar.Packing T) (x : V) :
    (neighbors T x).card = 2 * deg T x := by
  have hdis : (↑(T.filter (fun a => x ∈ a)) : Set Bl).PairwiseDisjoint (fun a => a.erase x) := by
    intro a ha b hb hne
    rw [Function.onFun, disjoint_left]
    obtain ⟨haT,hxa⟩ := mem_filter.mp ha
    obtain ⟨hbT,hxb⟩ := mem_filter.mp hb
    intro y hy hz
    have hyx := (mem_erase.mp hy).1
    have hsub : ({x,y} : Bl) ⊆ a ∩ b := by
      apply insert_subset_iff.mpr
      exact ⟨mem_inter.mpr ⟨hxa,hxb⟩,
        singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hy).2,(mem_erase.mp hz).2⟩)⟩
    have ht := (card_le_card hsub).trans (E19NineStar.Packing.linear h a haT b hbT hne)
    rw [card_pair hyx.symm] at ht
    omega
  rw [neighbors, card_biUnion hdis]
  calc
    _ = ∑ a ∈ T.filter (fun a => x ∈ a), 2 := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨haT,hxa⟩ := mem_filter.mp ha
      rw [card_erase_of_mem hxa, E19NineStar.Packing.size h _ haT]
    _ = _ := by simp [Nat.mul_comm]

private def mates (T : Sp) (x : V) : Bl := univ.erase x \ neighbors T x

private theorem mem_mates {T : Sp} {x y : V} :
    y ∈ mates T x ↔ y ≠ x ∧ ∀ a ∈ T, x ∈ a → y ∉ a := by
  simp only [mates, mem_sdiff, mem_erase, mem_univ, and_true, mem_neighbors]
  constructor
  · rintro ⟨hne, hn⟩
    exact ⟨hne, fun a ha hx hy => hn ⟨hne,a,ha,hx,hy⟩⟩
  · rintro ⟨hne, hn⟩
    exact ⟨hne, fun ⟨_,a,ha,hx,hy⟩ => hn a ha hx hy⟩

private theorem card_mates {T : Sp} (h : E19NineStar.Packing T) (x : V) :
    (mates T x).card + 2 * deg T x = 11 := by
  have hm : neighbors T x ⊆ univ.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨(mem_neighbors.mp hy).1,mem_univ _⟩
  have hh := card_sdiff_add_card_eq_card hm
  rw [card_neighbors h,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at hh
  exact hh

private theorem freq_cover {T : Sp} (c : Color T) (x : V) :
    (univ.filter (fun i => x ∈ cover c i)).card ≤ deg T x := by
  let A := T.attach.filter fun a => x ∈ a.1
  have hA : A.card = deg T x := by
    refine card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      exact mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩
    · intro a _ b _ he
      exact Subtype.ext he
    · intro b hb
      obtain ⟨hb,hx⟩ := mem_filter.mp hb
      exact ⟨⟨b,hb⟩, mem_filter.mpr ⟨mem_attach _ _,hx⟩, rfl⟩
  rw [← hA]
  refine (card_le_card (t := A.image c) ?_).trans card_image_le
  intro i hi
  obtain ⟨a,rfl,hx⟩ := mem_cover.mp (mem_filter.mp hi).2
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_attach _ _,hx⟩,rfl⟩

private theorem mates_symm {T : Sp} {x y : V} (h : y ∈ mates T x) :
    x ∈ mates T y := by
  obtain ⟨hxy,h⟩ := mem_mates.mp h
  exact mem_mates.mpr ⟨hxy.symm,fun a ha hy hx => h a ha hx hy⟩

private theorem bound_mate_degree {T : Sp} (h : E19NineStar.Packing T) {x y v : V} (hxy : x ≠ y)
    (hvx : v ∈ mates T x) (hvy : v ∈ mates T y) : deg T v ≤ 4 := by
  have hsub : ({x,y} : Bl) ⊆ mates T v :=
    insert_subset_iff.mpr ⟨mates_symm hvx,singleton_subset_iff.mpr (mates_symm hvy)⟩
  have hc := card_le_card hsub
  rw [card_pair hxy] at hc
  have := card_mates h v
  omega

private theorem cardinal_fresh {T : Sp} (c : Color T) {x : V} (hx : deg T x = 1) :
    7 ≤ (univ.filter (fun i => x ∉ cover c i)).card := by
  have h := freq_cover c x
  have hs := card_filter_add_card_filter_not (s := (univ : Finset I))
    (p := fun i => x ∈ cover c i)
  rw [card_univ,Fintype.card_fin] at hs
  omega

/-- After assigning one E19NineStar.complete star, a second degree-one point has five compatible spokes. -/
theorem two_stars {T : Sp} (h : E19NineStar.Packing T) (c : Color T)
    (hc : ∀ i, (fiber c i).card ≤ 2) (x y : V) (hxy : x ≠ y)
    (hx : deg T x = 1) (hy : deg T y = 1) :
    ∃ (F G : Finset I) (f : F → V) (g : G → V),
      6 ≤ F.card ∧ 5 ≤ G.card ∧ Function.Injective f ∧ Function.Injective g ∧
      (∀ i : F, f i ∈ (mates T x).erase y ∧ x ∉ cover c i.1 ∧ f i ∉ cover c i.1) ∧
      (∀ i : G, g i ∈ (mates T y).erase x ∧ y ∉ cover c i.1 ∧ g i ∉ cover c i.1) ∧
      ∀ (i : F) (j : G), i.1 = j.1 → f i ≠ g j := by
  let X := univ.filter fun i => x ∉ cover c i
  let Y := univ.filter fun i => y ∉ cover c i
  have hX : 7 ≤ X.card := cardinal_fresh c hx
  have hY : 7 ≤ Y.card := cardinal_fresh c hy
  have hMx : (mates T x).card = 9 := by have := card_mates h x; omega
  have hMy : (mates T y).card = 9 := by have := card_mates h y; omega
  have hcover (i : I) : (cover c i).card ≤ 6 := by
    refine card_biUnion_le.trans ?_
    calc
      _ = ∑ _a ∈ fiber c i, 3 := sum_congr rfl (fun a _ => E19NineStar.Packing.size h _ a.2)
      _ ≤ 6 := by simp only [sum_const, smul_eq_mul]; have := hc i; omega
  have hI (i j : I) (hne : i ≠ j) : (cover c i ∩ cover c j).card ≤ 4 := by
    apply E19NineStar.cover_inter Subtype.val (hc i) (hc j)
    intro a ha b hb
    exact E19NineStar.Packing.linear h _ a.2 _ b.2 (fun he => hne
      (((mem_filter.mp ha).2.symm.trans (congrArg c (Subtype.ext he))).trans (mem_filter.mp hb).2))
  obtain ⟨f,hf,hfm⟩ := E19NineStar.pick hMx (cover c) X hcover hI
    (fun v _ => (freq_cover c v).trans (by have := card_mates h v; omega))
  let X' := X.filter fun i => ∃ hi : i ∈ X, f ⟨i,hi⟩ ≠ y
  let fx (i : X') : X := ⟨i.1,filter_subset _ _ i.2⟩
  let D (i : I) : Bl := if hi : i ∈ X' then {f (fx ⟨i,hi⟩)} else ∅
  have hDm (i : I) (v : V) : v ∈ D i ↔ ∃ hi : i ∈ X', v = f (fx ⟨i,hi⟩) := by
    by_cases hi : i ∈ X' <;> simp [D,hi]
  have hpart : 6 ≤ X'.card := by
    have hx' (i : I) : i ∈ X \ X' ↔ ∃ hi : i ∈ X, f ⟨i,hi⟩ = y := by
      constructor
      · intro hm
        obtain ⟨hi,hn⟩ := mem_sdiff.mp hm
        exact ⟨hi,not_ne_iff.mp (fun he => hn (mem_filter.mpr ⟨hi,hi,he⟩))⟩
      · rintro ⟨hi,he⟩
        exact mem_sdiff.mpr ⟨hi,fun h => by obtain ⟨hi',hn⟩ := (mem_filter.mp h).2; exact hn he⟩
    have hb : (X \ X').card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨hip,hi'⟩ := (hx' i).mp hi
      obtain ⟨hjp,hj'⟩ := (hx' j).mp hj
      exact congrArg Subtype.val (hf (hi'.trans hj'.symm))
    have hs := card_sdiff_add_card_eq_card (show X' ⊆ X from filter_subset _ _)
    omega
  let W := (mates T y).erase x
  have hW : 8 ≤ W.card := by
    by_cases he : x ∈ mates T y
    · dsimp [W]; rw [card_erase_of_mem he,hMy]
    · dsimp [W]; rw [erase_eq_of_notMem he,hMy]; decide
  have hD (i : I) : (D i).card ≤ 1 := by
    by_cases hi : i ∈ X' <;> simp [D,hi]
  have hfreq (v : V) (hv : v ∈ W) : (univ.filter fun i => v ∈ cover c i ∪ D i).card ≤ 5 := by
    by_cases hvx : v ∈ mates T x
    · have hcard : (univ.filter fun i => v ∈ D i).card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨hi',he⟩ := (hDm i v).mp (mem_filter.mp hi).2
        obtain ⟨hj',he'⟩ := (hDm j v).mp (mem_filter.mp hj).2
        exact congrArg Subtype.val (hf (he.symm.trans he'))
      have hs : (univ.filter fun i => v ∈ cover c i ∪ D i) =
          (univ.filter fun i => v ∈ cover c i) ∪ (univ.filter fun i => v ∈ D i) := by
        ext i
        simp
      rw [hs]
      exact (card_union_le _ _).trans (Nat.add_le_add ((freq_cover c v).trans
        (bound_mate_degree h hxy hvx (mem_erase.mp hv).2)) hcard)
    · have hs (i : I) : v ∉ D i := by
        intro hi
        obtain ⟨hm,rfl⟩ := (hDm i v).mp hi
        exact hvx (hfm (fx ⟨i,hm⟩)).1
      exact (card_le_card (t := univ.filter fun i => v ∈ cover c i)
        (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_union.mp (mem_filter.mp hi).2).resolve_right (hs i)⟩)).trans
        ((freq_cover c v).trans (by have := card_mates h v; omega))
  obtain ⟨G0,g,hG,hg,hgm⟩ := second_star (E19NineStar.Packing.size h) (E19NineStar.Packing.linear h) hc hW hY D hD hfreq
  let G := G0.image Subtype.val
  have hi : Set.InjOn (fun j : Y => j.1) G0 := fun _ _ _ _ h => Subtype.ext h
  have hGeq : G.card = G0.card := card_image_of_injOn hi
  let hGY : G ⊆ Y := by
    intro i hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact i.2
  let gy (j : G) : G0 := ⟨⟨j.1,hGY j.2⟩, by
    obtain ⟨k,hk,he⟩ := mem_image.mp j.2
    exact (Subtype.ext he : k = ⟨j.1,hGY j.2⟩) ▸ hk⟩
  refine ⟨X',G,f ∘ fx,g ∘ gy,hpart,hGeq.symm ▸ hG,?_,?_,?_,?_,?_⟩
  · intro i j he
    exact Subtype.ext (congrArg (fun z : X => z.1) (hf he))
  · intro i j he
    exact Subtype.ext (congrArg (fun z : G0 => z.1.1) (hg he))
  · intro i
    have hn : f (fx i) ≠ y := by
      obtain ⟨hi,hn⟩ := (mem_filter.mp i.2).2
      exact hn
    exact ⟨mem_erase.mpr ⟨hn,(hfm (fx i)).1⟩,
      (mem_filter.mp (fx i).2).2,(hfm (fx i)).2⟩
  · intro j
    have ⟨hm,hn⟩ := mem_sdiff.mp (hgm (gy j))
    exact ⟨hm,(mem_filter.mp (hGY j.2)).2,fun hp => hn (mem_union_left _ hp)⟩
  · intro i j heq he
    have hd : f (fx i) ∈ D j.1 := heq ▸ (hDm i.1 (f (fx i))).mpr ⟨i.2,rfl⟩
    change f (fx i) = g (gy j) at he
    exact (mem_sdiff.mp (hgm (gy j))).2 (mem_union_right _ (he ▸ hd))

end E19TwoStars


namespace E19TwoStars

private theorem triples_complete {T : Sp} (h : E19NineStar.Packing T) : E19H4H3.Triples (E19NineStar.complete T) = T := by
  ext a
  simp only [E19H4H3.Triples, E19NineStar.complete, mem_filter, mem_union, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨ha | ⟨hc,_⟩,hg⟩
    · exact ha
    · omega
  · intro ha
    exact ⟨Or.inl ha, (E19NineStar.Packing.size h a ha).ge⟩

private theorem pair_mates {T : Sp} (h : E19NineStar.Packing T) (x y : V) :
    ({x,y} : Bl) ∈ E19NineStar.Pairs (E19NineStar.complete T) ↔ y ∈ mates T x := by
  simp only [E19NineStar.Pairs, E19NineStar.complete, mem_filter, mem_union, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨ha | ⟨hc,hn⟩,he⟩
    · have hc := E19NineStar.Packing.size h _ ha
      omega
    · have hne : y ≠ x := by
        intro h
        subst y
        simp at he
      exact mem_mates.mpr ⟨hne, fun a ha hx hy =>
        hn a ha (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)⟩
  · intro hb
    obtain ⟨hne,hb⟩ := mem_mates.mp hb
    refine ⟨Or.inr ⟨card_pair hne.symm,fun a ha hs => ?_⟩,card_pair hne.symm⟩
    exact hb a ha (hs (by simp)) (hs (by simp))

private theorem card_pairs {T : Sp} (h : E19NineStar.Packing T) (x : V) :
    deg (E19NineStar.Pairs (E19NineStar.complete T)) x = (mates T x).card := by
  symm
  refine card_bij (fun y _ => ({x,y} : Bl)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨(pair_mates h x y).mpr hy,by simp⟩
  · intro y hy z hz he
    exact E19NineStar.insert_inj (mem_mates.mp hy).1 (mem_mates.mp hz).1 he
  · intro e he
    obtain ⟨he,hxe⟩ := mem_filter.mp he
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_filter.mp he).2
    rcases (show x = a ∨ x = b by simpa using hxe) with ha | hb
    · subst a
      exact ⟨b,(pair_mates h x b).mp he,rfl⟩
    · subst b
      have hcomm : ({x,a} : Bl) = {a,x} := by ext v; simp [or_comm]
      exact ⟨a,(pair_mates h x a).mp (hcomm.symm ▸ he),hcomm⟩

theorem absorption_at_two {T : Sp} (h : E19NineStar.Packing T) (x y : V) (hxy : x ≠ y)
    (hx : deg T x = 1) (hy : deg T y = 1) :
    ∃ (c : E19H4H3.Triples (E19NineStar.complete T) → I) (N : I → Sp),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      (∀ i, N i ⊆ E19NineStar.Pairs (E19NineStar.complete T)) ∧
      (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b) ∧
      (∀ A e, e ∈ N (c A) → Disjoint A.1 e) ∧
      (∀ i j, i ≠ j → Disjoint (N i) (N j)) ∧
      let E := E19NineStar.Pairs (E19NineStar.complete T) \ univ.biUnion N
      deg E x ≤ 3 ∧ deg E y ≤ 4 := by
  rw [triples_complete h]
  obtain ⟨c,hproper,hc⟩ := E19NineStar.Packing.paired h
  obtain ⟨F,G,f,g,hF,hG,hf,hg,hfm,hgm,hsep⟩ := two_stars h c hc x y hxy hx hy
  let sub (z : V) (K : Finset I) (p : K → V) (i : I) : Sp :=
    if hi : i ∈ K then {{z,p ⟨i,hi⟩}} else ∅
  let N (i : I) : Sp := sub x F f i ∪ sub y G g i
  have hm (z : V) (K : Finset I) (p : K → V) (i : I) (a : Bl) :
      a ∈ sub z K p i ↔ ∃ hi : i ∈ K, a = {z,p ⟨i,hi⟩} := by
    by_cases hi : i ∈ K <;> simp [sub,hi]
  have hfne (i : F) : f i ≠ x ∧ f i ≠ y :=
    ⟨(mem_mates.mp (mem_erase.mp (hfm i).1).2).1,(mem_erase.mp (hfm i).1).1⟩
  have hgne (i : G) : g i ≠ y ∧ g i ≠ x :=
    ⟨(mem_mates.mp (mem_erase.mp (hgm i).1).2).1,(mem_erase.mp (hgm i).1).1⟩
  have cross (i : F) (j : G) (hij : i.1 = j.1) : Disjoint ({x,f i} : Bl) {y,g j} := by
    apply disjoint_left.mpr
    intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz hz'
    rcases hz with rfl | he <;> rcases hz' with he' | he'
    · exact hxy he'
    · exact (hgne j).2 he'.symm
    · exact (hfne i).2 (he.symm.trans he')
    · exact hsep i j hij (he.symm.trans he')
  have cross_ne (i : F) (j : G) : ({x,f i} : Bl) ≠ {y,g j} := by
    intro he
    have hx' : x ∈ ({y,g j} : Bl) := he ▸ (by simp : x ∈ ({x,f i} : Bl))
    exact (show x = y ∨ x = g j by simpa using hx').elim hxy (fun h => (hgne j).2 h.symm)
  have hp : ∀ i, N i ⊆ E19NineStar.Pairs (E19NineStar.complete T) := by
    intro i a ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨hi,rfl⟩ := (hm x F f i a).mp h
      exact (pair_mates ‹E19NineStar.Packing T› _ _).mpr (mem_erase.mp (hfm ⟨i,hi⟩).1).2
    · obtain ⟨hi,rfl⟩ := (hm y G g i a).mp h
      exact (pair_mates ‹E19NineStar.Packing T› _ _).mpr (mem_erase.mp (hgm ⟨i,hi⟩).1).2
  have avoid (A : T) (z w : V) (hz : z ∉ cover c (c A)) (hw : w ∉ cover c (c A)) :
      Disjoint A.1 ({z,w} : Bl) := by
    apply disjoint_left.mpr
    intro v hv hm
    have hcv : v ∈ cover c (c A) := mem_cover.mpr ⟨A,rfl,hv⟩
    rcases (show v = z ∨ v = w by simpa using hm) with rfl | rfl
    · exact hz hcv
    · exact hw hcv
  refine ⟨c,N,hproper,hp,?_,?_,?_,?_⟩
  · intro i a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · obtain ⟨hi,rfl⟩ := (hm x F f i a).mp ha
      obtain ⟨_,rfl⟩ := (hm x F f i b).mp hb
      exact (hab rfl).elim
    · obtain ⟨hi,rfl⟩ := (hm x F f i a).mp ha
      obtain ⟨hj,rfl⟩ := (hm y G g i b).mp hb
      exact cross ⟨i,hi⟩ ⟨i,hj⟩ rfl
    · obtain ⟨hi,rfl⟩ := (hm y G g i a).mp ha
      obtain ⟨hj,rfl⟩ := (hm x F f i b).mp hb
      exact (cross ⟨i,hj⟩ ⟨i,hi⟩ rfl).symm
    · obtain ⟨hi,rfl⟩ := (hm y G g i a).mp ha
      obtain ⟨_,rfl⟩ := (hm y G g i b).mp hb
      exact (hab rfl).elim
  · intro A a ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨hi,rfl⟩ := (hm x F f (c A) a).mp h
      exact avoid A _ _ (hfm ⟨c A,hi⟩).2.1 (hfm ⟨c A,hi⟩).2.2
    · obtain ⟨hi,rfl⟩ := (hm y G g (c A) a).mp h
      exact avoid A _ _ (hgm ⟨c A,hi⟩).2.1 (hgm ⟨c A,hi⟩).2.2
  · intro i j hij
    apply disjoint_left.mpr
    intro a hai haj
    rcases mem_union.mp hai with hai | hai <;> rcases mem_union.mp haj with haj | haj
    · obtain ⟨hi,rfl⟩ := (hm x F f i a).mp hai
      obtain ⟨hj,he⟩ := (hm x F f j _).mp haj
      exact hij (congrArg Subtype.val (hf (E19NineStar.insert_inj (hfne ⟨i,hi⟩).1 (hfne ⟨j,hj⟩).1 he)))
    · obtain ⟨hi,rfl⟩ := (hm x F f i a).mp hai
      obtain ⟨hj,he⟩ := (hm y G g j _).mp haj
      exact cross_ne ⟨i,hi⟩ ⟨j,hj⟩ he
    · obtain ⟨hi,rfl⟩ := (hm y G g i a).mp hai
      obtain ⟨hj,he⟩ := (hm x F f j _).mp haj
      exact cross_ne ⟨j,hj⟩ ⟨i,hi⟩ he.symm
    · obtain ⟨hi,rfl⟩ := (hm y G g i a).mp hai
      obtain ⟨hj,he⟩ := (hm y G g j _).mp haj
      exact hij (congrArg Subtype.val (hg (E19NineStar.insert_inj (hgne ⟨i,hi⟩).1 (hgne ⟨j,hj⟩).1 he)))
  · let U := (univ : Finset I).biUnion N
    let P := E19NineStar.Pairs (E19NineStar.complete T)
    let E := P \ U
    have hU : U ⊆ P := fun a ha => by
      obtain ⟨i,_,hai⟩ := mem_biUnion.mp ha
      exact hp _ hai
    have split (z : V) : deg E z + deg U z = deg P z := by
      have hh := card_sdiff_add_card_eq_card (filter_subset_filter (fun a => z ∈ a) hU)
      have he : (P.filter fun a => z ∈ a) \ (U.filter fun a => z ∈ a) =
          E.filter (fun a => z ∈ a) := by
        ext a
        simp only [E, mem_sdiff, mem_filter]
        tauto
      rwa [he] at hh
    have bound (z : V) (K : Finset I) (p : K → V) (hn : ∀ i, p i ≠ z)
        (hi : Function.Injective p) (hsub : ∀ i, sub z K p i ⊆ N i) : K.card ≤ deg U z := by
      let edge (i : K) : Bl := {z,p i}
      have hEdge : Function.Injective edge := fun i j he => hi (E19NineStar.insert_inj (hn i) (hn j) he)
      have hsmall : (univ : Finset K).image edge ⊆ U.filter (fun a => z ∈ a) := by
        intro a ha
        obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        exact mem_filter.mpr ⟨mem_biUnion.mpr
          ⟨i.1,mem_univ _,hsub _ ((hm z K p i.1 _).mpr ⟨i.2,rfl⟩)⟩,by simp [edge]⟩
      simpa [card_image_of_injective _ hEdge] using card_le_card hsmall
    have hxF := bound x F f (fun i => (hfne i).1) hf (fun i => subset_union_left)
    have hyG := bound y G g (fun i => (hgne i).1) hg (fun i => subset_union_right)
    have hxP : deg P x = 9 := by
      have := card_mates h x
      rw [card_pairs h]
      omega
    have hyP : deg P y = 9 := by
      have := card_mates h y
      rw [card_pairs h]
      omega
    change deg E x ≤ 3 ∧ deg E y ≤ 4
    have := split x
    have := split y
    omega

theorem recovery_of_other_degrees_ge_four {T : Sp} (h : E19NineStar.Packing T) (x y : V) (hxy : x ≠ y)
    (hx : deg T x = 1) (hy : deg T y = 1)
    (hother : ∀ z, z ≠ x → z ≠ y → 4 ≤ deg T z) : E19NineStar.SaturatedRecovery T := by
  obtain ⟨c,N,hc,hp,hm,ha,hu,hxE,hyE⟩ := absorption_at_two h x y hxy hx hy
  let P := E19NineStar.Pairs (E19NineStar.complete T)
  let E := P \ univ.biUnion N
  have hbound (z : V) (hzx : z ≠ x) (hzy : z ≠ y) : deg E z ≤ 3 := by
    have hle := card_le_card (filter_subset_filter (fun a => z ∈ a) (sdiff_subset : E ⊆ P))
    have hh := card_mates h z
    have hd := hother z hzx hzy
    change deg E z ≤ deg (E19NineStar.Pairs (E19NineStar.complete T)) z at hle
    rw [card_pairs h] at hle
    omega
  refine ⟨8, le_rfl, c, N, hc, hp, hm, ha, hu, ?_, ?_⟩
  · intro z
    change deg E z ≤ 4
    by_cases hzx : z = x
    · subst z; exact hxE.trans (by decide)
    by_cases hzy : z = y
    · subst z; exact hyE
    exact (hbound z hzx hzy).trans (by decide)
  · intro B hB hBn
    obtain ⟨v,hv⟩ := hBn
    have only_y (z : V) (hz : z ∈ B) : z = y := by
      have he : deg E z = 4 := (mem_filter.mp (hB hz)).2
      by_contra hzy
      by_cases hzx : z = x
      · have hl : deg E z ≤ 3 := hzx.symm ▸ hxE
        omega
      · have := hbound z hzx hzy
        omega
    refine ⟨v,hv,(card_le_card (t := ∅) ?_).trans (by simp)⟩
    intro a ha
    obtain ⟨he,_,has,_⟩ := mem_filter.mp ha
    have htwo : a.card = 2 := (mem_filter.mp (mem_sdiff.mp he).1).2
    have hs : a ⊆ {y} := fun z hz => mem_singleton.mpr (only_y z (has hz))
    have hh := card_le_card hs
    simp [htwo] at hh

end E19TwoStars


namespace E19TwoStars

/-- Steered two-star absorption: covers a target set R ⊆ (mates T x).erase y of size ≤ 2 with the x-star. -/
theorem two_stars_steered {T : Sp} (h : E19NineStar.Packing T) (c : Color T)
    (hc : ∀ i, (fiber c i).card ≤ 2) (x y : V) (hxy : x ≠ y)
    (hx : deg T x = 1) (hy : deg T y = 1)
    (R : Bl) (hRM : R ⊆ (mates T x).erase y) (hR2 : R.card ≤ 2) :
    ∃ (F G : Finset I) (f : F → V) (g : G → V),
      6 ≤ F.card ∧ 5 ≤ G.card ∧ Function.Injective f ∧ Function.Injective g ∧
      (∀ i : F, f i ∈ (mates T x).erase y ∧ x ∉ cover c i.1 ∧ f i ∉ cover c i.1) ∧
      (∀ i : G, g i ∈ (mates T y).erase x ∧ y ∉ cover c i.1 ∧ g i ∉ cover c i.1) ∧
      (∀ (i : F) (j : G), i.1 = j.1 → f i ≠ g j) ∧
      (∀ z ∈ R, ∃ i : F, f i = z) := by
  let X := univ.filter fun i => x ∉ cover c i
  let Y := univ.filter fun i => y ∉ cover c i
  have hX : 7 ≤ X.card := cardinal_fresh c hx
  have hY : 7 ≤ Y.card := cardinal_fresh c hy
  have hMx : (mates T x).card = 9 := by have := card_mates h x; omega
  have hMy : (mates T y).card = 9 := by have := card_mates h y; omega
  have hcover (i : I) : (cover c i).card ≤ 6 := by
    refine card_biUnion_le.trans ?_
    calc
      _ = ∑ _a ∈ fiber c i, 3 := sum_congr rfl (fun a _ => E19NineStar.Packing.size h _ a.2)
      _ ≤ 6 := by simp only [sum_const, smul_eq_mul]; have := hc i; omega
  have hI (i j : I) (hne : i ≠ j) : (cover c i ∩ cover c j).card ≤ 4 := by
    apply E19NineStar.cover_inter Subtype.val (hc i) (hc j)
    intro a ha b hb
    exact E19NineStar.Packing.linear h _ a.2 _ b.2 (fun he => hne
      (((mem_filter.mp ha).2.symm.trans (congrArg c (Subtype.ext he))).trans (mem_filter.mp hb).2))
  have hfr : ∀ v ∈ mates T x, (univ.filter fun i => v ∈ cover c i).card ≤ 5 :=
    fun v _ => (freq_cover c v).trans (by have := card_mates h v; omega)
  have hRsub : R ⊆ mates T x := fun z hz => (mem_erase.mp (hRM hz)).2
  obtain ⟨f, hf, hfm, hcovR⟩ := E19NineStar.steer hRsub hR2 (cover c) X hX hfr
    (E19NineStar.pick hMx (cover c) X hcover hI hfr)
  let X' := X.filter fun i => ∃ hi : i ∈ X, f ⟨i, hi⟩ ≠ y
  let fx (i : X') : X := ⟨i.1, filter_subset _ _ i.2⟩
  let D (i : I) : Bl := if hi : i ∈ X' then {f (fx ⟨i, hi⟩)} else ∅
  have hDm (i : I) (v : V) : v ∈ D i ↔ ∃ hi : i ∈ X', v = f (fx ⟨i, hi⟩) := by
    by_cases hi : i ∈ X' <;> simp [D, hi]
  have hpart : 6 ≤ X'.card := by
    have hx' (i : I) : i ∈ X \ X' ↔ ∃ hi : i ∈ X, f ⟨i, hi⟩ = y := by
      constructor
      · intro hm
        obtain ⟨hi, hn⟩ := mem_sdiff.mp hm
        exact ⟨hi, not_ne_iff.mp (fun he => hn (mem_filter.mpr ⟨hi, hi, he⟩))⟩
      · rintro ⟨hi, he⟩
        exact mem_sdiff.mpr ⟨hi, fun h => by obtain ⟨hi', hn⟩ := (mem_filter.mp h).2; exact hn he⟩
    have hb : (X \ X').card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨hip, hi'⟩ := (hx' i).mp hi
      obtain ⟨hjp, hj'⟩ := (hx' j).mp hj
      exact congrArg Subtype.val (hf (hi'.trans hj'.symm))
    have hs := card_sdiff_add_card_eq_card (show X' ⊆ X from filter_subset _ _)
    omega
  let W := (mates T y).erase x
  have hW : 8 ≤ W.card := by
    by_cases he : x ∈ mates T y
    · dsimp [W]; rw [card_erase_of_mem he, hMy]
    · dsimp [W]; rw [erase_eq_of_notMem he, hMy]; decide
  have hD (i : I) : (D i).card ≤ 1 := by
    by_cases hi : i ∈ X' <;> simp [D, hi]
  have hfreq (v : V) (hv : v ∈ W) : (univ.filter fun i => v ∈ cover c i ∪ D i).card ≤ 5 := by
    by_cases hvx : v ∈ mates T x
    · have hcard : (univ.filter fun i => v ∈ D i).card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨hi', he⟩ := (hDm i v).mp (mem_filter.mp hi).2
        obtain ⟨hj', he'⟩ := (hDm j v).mp (mem_filter.mp hj).2
        exact congrArg Subtype.val (hf (he.symm.trans he'))
      have hs : (univ.filter fun i => v ∈ cover c i ∪ D i) =
          (univ.filter fun i => v ∈ cover c i) ∪ (univ.filter fun i => v ∈ D i) := by
        ext i; simp
      rw [hs]
      exact (card_union_le _ _).trans (Nat.add_le_add ((freq_cover c v).trans
        (bound_mate_degree h hxy hvx (mem_erase.mp hv).2)) hcard)
    · have hs (i : I) : v ∉ D i := by
        intro hi
        obtain ⟨hm, rfl⟩ := (hDm i v).mp hi
        exact hvx (hfm (fx ⟨i, hm⟩)).1
      exact (card_le_card (t := univ.filter fun i => v ∈ cover c i)
        (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_union.mp (mem_filter.mp hi).2).resolve_right (hs i)⟩)).trans
        ((freq_cover c v).trans (by have := card_mates h v; omega))
  obtain ⟨G0, g, hG, hg, hgm⟩ := second_star (E19NineStar.Packing.size h) (E19NineStar.Packing.linear h) hc hW hY D hD hfreq
  let G := G0.image Subtype.val
  have hi : Set.InjOn (fun j : Y => j.1) G0 := fun _ _ _ _ h => Subtype.ext h
  have hGeq : G.card = G0.card := card_image_of_injOn hi
  let hGY : G ⊆ Y := by
    intro i hi
    obtain ⟨i, _, rfl⟩ := mem_image.mp hi
    exact i.2
  let gy (j : G) : G0 := ⟨⟨j.1, hGY j.2⟩, by
    obtain ⟨k, hk, he⟩ := mem_image.mp j.2
    exact (Subtype.ext he : k = ⟨j.1, hGY j.2⟩) ▸ hk⟩
  refine ⟨X', G, f ∘ fx, g ∘ gy, hpart, hGeq.symm ▸ hG, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    exact Subtype.ext (congrArg (fun z : X => z.1) (hf he))
  · intro i j he
    exact Subtype.ext (congrArg (fun z : G0 => z.1.1) (hg he))
  · intro i
    have hn : f (fx i) ≠ y := by
      obtain ⟨hi, hn⟩ := (mem_filter.mp i.2).2; exact hn
    exact ⟨mem_erase.mpr ⟨hn, (hfm (fx i)).1⟩,
      (mem_filter.mp (fx i).2).2, (hfm (fx i)).2⟩
  · intro j
    have ⟨hm, hn⟩ := mem_sdiff.mp (hgm (gy j))
    exact ⟨hm, (mem_filter.mp (hGY j.2)).2, fun hp => hn (mem_union_left _ hp)⟩
  · intro i j heq he
    have hd : f (fx i) ∈ D j.1 := heq ▸ (hDm i.1 (f (fx i))).mpr ⟨i.2, rfl⟩
    change f (fx i) = g (gy j) at he
    exact (mem_sdiff.mp (hgm (gy j))).2 (mem_union_right _ (he ▸ hd))
  · intro z hz
    obtain ⟨i, hi⟩ := hcovR z hz
    have hzy : z ≠ y := (mem_erase.mp (hRM hz)).1
    have hiX' : i.1 ∈ X' := mem_filter.mpr ⟨i.2, i.2, hi.symm ▸ hzy⟩
    exact ⟨⟨i.1, hiX'⟩, hi⟩

/-- SaturatedRecovery whenever at most one vertex z0 ≠ x, y has deg T z0 = 3 (with z0 ∈ mates T x) and all others have deg ≥ 4. -/
theorem recovery_of_at_most_one_deg3 {T : Sp} (h : E19NineStar.Packing T) (x y : V) (hxy : x ≠ y)
    (hx : deg T x = 1) (hy : deg T y = 1)
    (hge3 : ∀ z, z ≠ x → z ≠ y → 3 ≤ deg T z)
    (hR1 : (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ deg T z = 3).card ≤ 1)
    (hRmx : ∀ z, z ≠ x → z ≠ y → deg T z = 3 → z ∈ mates T x) :
    E19NineStar.SaturatedRecovery T := by
  set R := univ.filter fun z => z ≠ x ∧ z ≠ y ∧ deg T z = 3
  have hRM : R ⊆ (mates T x).erase y := fun z hz => by
    obtain ⟨hzx, hzy, hz3⟩ := (mem_filter.mp hz).2
    exact mem_erase.mpr ⟨hzy, hRmx z hzx hzy hz3⟩
  rw [show E19NineStar.SaturatedRecovery T ↔
    ∃ (k : ℕ) (_ : k ≤ 8) (c : E19H4H3.Triples (E19NineStar.complete T) → Fin k) (N : Fin k → Sp),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      (∀ i, N i ⊆ E19NineStar.Pairs (E19NineStar.complete T)) ∧
      (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b) ∧
      (∀ A e, e ∈ N (c A) → Disjoint A.1 e) ∧
      (∀ i j, i ≠ j → Disjoint (N i) (N j)) ∧
      let E := E19NineStar.Pairs (E19NineStar.complete T) \ (univ : Finset (Fin k)).biUnion N
      (∀ v, deg E v ≤ 12 - k) ∧
      ∀ B ⊆ (univ.filter fun v => deg E v = 12 - k), B.Nonempty →
        ∃ v ∈ B, (E.filter fun e => v ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, deg T w) ≤ k).card ≤ 1 from Iff.rfl]
  refine ⟨8, le_rfl, ?_⟩
  rw [triples_complete h]
  obtain ⟨c, hproper, hc⟩ := E19NineStar.Packing.paired h
  obtain ⟨F, G, f, g, hF, hG, hf, hg, hfm, hgm, hsep, hcovR⟩ :=
    two_stars_steered h c hc x y hxy hx hy R hRM (by omega)
  let sub (z : V) (K : Finset I) (p : K → V) (i : I) : Sp :=
    if hi : i ∈ K then {{z, p ⟨i, hi⟩}} else ∅
  let N (i : I) : Sp := sub x F f i ∪ sub y G g i
  have hm (z : V) (K : Finset I) (p : K → V) (i : I) (a : Bl) :
      a ∈ sub z K p i ↔ ∃ hi : i ∈ K, a = {z, p ⟨i, hi⟩} := by
    by_cases hi : i ∈ K <;> simp [sub, hi]
  have hfne (i : F) : f i ≠ x ∧ f i ≠ y :=
    ⟨(mem_mates.mp (mem_erase.mp (hfm i).1).2).1, (mem_erase.mp (hfm i).1).1⟩
  have hgne (i : G) : g i ≠ y ∧ g i ≠ x :=
    ⟨(mem_mates.mp (mem_erase.mp (hgm i).1).2).1, (mem_erase.mp (hgm i).1).1⟩
  have cross (i : F) (j : G) (hij : i.1 = j.1) : Disjoint ({x, f i} : Bl) {y, g j} := by
    apply disjoint_left.mpr
    intro z hz hz'
    simp only [mem_insert, mem_singleton] at hz hz'
    rcases hz with rfl | he <;> rcases hz' with he' | he'
    · exact hxy he'
    · exact (hgne j).2 he'.symm
    · exact (hfne i).2 (he.symm.trans he')
    · exact hsep i j hij (he.symm.trans he')
  have cross_ne (i : F) (j : G) : ({x, f i} : Bl) ≠ {y, g j} := by
    intro he
    have hx' : x ∈ ({y, g j} : Bl) := he ▸ (by simp : x ∈ ({x, f i} : Bl))
    exact (show x = y ∨ x = g j by simpa using hx').elim hxy (fun h => (hgne j).2 h.symm)
  have hp : ∀ i, N i ⊆ E19NineStar.Pairs (E19NineStar.complete T) := by
    intro i a ha
    rcases mem_union.mp ha with h' | h'
    · obtain ⟨hi, rfl⟩ := (hm x F f i a).mp h'
      exact (pair_mates h _ _).mpr (mem_erase.mp (hfm ⟨i, hi⟩).1).2
    · obtain ⟨hi, rfl⟩ := (hm y G g i a).mp h'
      exact (pair_mates h _ _).mpr (mem_erase.mp (hgm ⟨i, hi⟩).1).2
  have avoid (A : T) (z w : V) (hz : z ∉ cover c (c A)) (hw : w ∉ cover c (c A)) :
      Disjoint A.1 ({z, w} : Bl) := by
    apply disjoint_left.mpr
    intro v hv hm'
    have hcv : v ∈ cover c (c A) := mem_cover.mpr ⟨A, rfl, hv⟩
    rcases (show v = z ∨ v = w by simpa using hm') with rfl | rfl
    · exact hz hcv
    · exact hw hcv
  let U := (univ : Finset I).biUnion N
  let P := E19NineStar.Pairs (E19NineStar.complete T)
  let E := P \ U
  have hU : U ⊆ P := fun a ha => by
    obtain ⟨i, _, hai⟩ := mem_biUnion.mp ha
    exact hp _ hai
  have split (z : V) : deg E z + deg U z = deg P z := by
    have hh := card_sdiff_add_card_eq_card (filter_subset_filter (fun a => z ∈ a) hU)
    have he : (P.filter fun a => z ∈ a) \ (U.filter fun a => z ∈ a) =
        E.filter (fun a => z ∈ a) := by
      ext a; simp only [E, mem_sdiff, mem_filter]; tauto
    rwa [he] at hh
  have bound (z : V) (K : Finset I) (p : K → V) (hn : ∀ i, p i ≠ z)
      (hi : Function.Injective p) (hsub : ∀ i, sub z K p i ⊆ N i) : K.card ≤ deg U z := by
    let edge (i : K) : Bl := {z, p i}
    have hEdge : Function.Injective edge := fun i j he => hi (E19NineStar.insert_inj (hn i) (hn j) he)
    have hsmall : (univ : Finset K).image edge ⊆ U.filter (fun a => z ∈ a) := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_biUnion.mpr
        ⟨i.1, mem_univ _, hsub _ ((hm z K p i.1 _).mpr ⟨i.2, rfl⟩)⟩, by simp [edge]⟩
    simpa [card_image_of_injective _ hEdge] using card_le_card hsmall
  have hxF := bound x F f (fun i => (hfne i).1) hf (fun i => subset_union_left)
  have hyG := bound y G g (fun i => (hgne i).1) hg (fun i => subset_union_right)
  have hxE : deg E x ≤ 3 := by
    have := card_mates h x; have hpx := card_pairs h x; change deg P x = (mates T x).card at hpx; have := split x; omega
  have hyE : deg E y ≤ 4 := by
    have := card_mates h y; have hpy := card_pairs h y; change deg P y = (mates T y).card at hpy; have := split y; omega
  have hR_deg : ∀ z ∈ R, deg E z ≤ 4 := fun z hz => by
    obtain ⟨i, hi⟩ := hcovR z hz
    have hmemU : ({x, z} : Bl) ∈ U := mem_biUnion.mpr
      ⟨i.1, mem_univ _, subset_union_left ((hm x F f i.1 _).mpr ⟨i.2, by rw [hi]⟩)⟩
    have hge1 : 1 ≤ deg U z := card_pos.mpr ⟨{x, z}, mem_filter.mpr ⟨hmemU, by simp⟩⟩
    have := card_mates h z; have hpz := card_pairs h z; change deg P z = (mates T z).card at hpz; have := split z
    have := (mem_filter.mp hz).2.2.2; omega
  have hge4_deg : ∀ z, z ≠ x → z ≠ y → z ∉ R → deg E z ≤ 3 := fun z hzx hzy hzR => by
    have h3 := hge3 z hzx hzy
    have hne3 : deg T z ≠ 3 := fun h3' => hzR (mem_filter.mpr ⟨mem_univ _, hzx, hzy, h3'⟩)
    have := card_mates h z; have hpz := card_pairs h z; change deg P z = (mates T z).card at hpz; have := split z; omega
  refine ⟨c, N, hproper, hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · obtain ⟨_, rfl⟩ := (hm x F f i a).mp ha; obtain ⟨_, rfl⟩ := (hm x F f i b).mp hb; exact (hab rfl).elim
    · obtain ⟨hi, rfl⟩ := (hm x F f i a).mp ha; obtain ⟨hj, rfl⟩ := (hm y G g i b).mp hb; exact cross ⟨i, hi⟩ ⟨i, hj⟩ rfl
    · obtain ⟨hi, rfl⟩ := (hm y G g i a).mp ha; obtain ⟨hj, rfl⟩ := (hm x F f i b).mp hb; exact (cross ⟨i, hj⟩ ⟨i, hi⟩ rfl).symm
    · obtain ⟨_, rfl⟩ := (hm y G g i a).mp ha; obtain ⟨_, rfl⟩ := (hm y G g i b).mp hb; exact (hab rfl).elim
  · intro A a ha
    rcases mem_union.mp ha with h' | h'
    · obtain ⟨hi, rfl⟩ := (hm x F f (c A) a).mp h'
      exact avoid A _ _ (hfm ⟨c A, hi⟩).2.1 (hfm ⟨c A, hi⟩).2.2
    · obtain ⟨hi, rfl⟩ := (hm y G g (c A) a).mp h'
      exact avoid A _ _ (hgm ⟨c A, hi⟩).2.1 (hgm ⟨c A, hi⟩).2.2
  · intro i j hij
    apply disjoint_left.mpr
    intro a hai haj
    rcases mem_union.mp hai with hai | hai <;> rcases mem_union.mp haj with haj | haj
    · obtain ⟨hi, rfl⟩ := (hm x F f i a).mp hai; obtain ⟨hj, he⟩ := (hm x F f j _).mp haj
      exact hij (congrArg Subtype.val (hf (E19NineStar.insert_inj (hfne ⟨i, hi⟩).1 (hfne ⟨j, hj⟩).1 he)))
    · obtain ⟨hi, rfl⟩ := (hm x F f i a).mp hai; obtain ⟨hj, he⟩ := (hm y G g j _).mp haj
      exact cross_ne ⟨i, hi⟩ ⟨j, hj⟩ he
    · obtain ⟨hi, rfl⟩ := (hm y G g i a).mp hai; obtain ⟨hj, he⟩ := (hm x F f j _).mp haj
      exact cross_ne ⟨j, hj⟩ ⟨i, hi⟩ he.symm
    · obtain ⟨hi, rfl⟩ := (hm y G g i a).mp hai; obtain ⟨hj, he⟩ := (hm y G g j _).mp haj
      exact hij (congrArg Subtype.val (hg (E19NineStar.insert_inj (hgne ⟨i, hi⟩).1 (hgne ⟨j, hj⟩).1 he)))
  · intro z
    change deg E z ≤ 4
    by_cases hzx : z = x; exact hzx ▸ hxE.trans (by decide)
    by_cases hzy : z = y; exact hzy ▸ hyE
    by_cases hzR : z ∈ R; exact hR_deg z hzR
    exact (hge4_deg z hzx hzy hzR).trans (by decide)
  · intro B hB hBn
    obtain ⟨v, hv⟩ := hBn
    have hBsub : B ⊆ insert y R := fun z hz => by
      have he : deg E z = 4 := (mem_filter.mp (hB hz)).2
      by_cases hzy : z = y; exact mem_insert.mpr (Or.inl hzy)
      by_cases hzx : z = x
      · have : deg E z ≤ 3 := hzx ▸ hxE; omega
      · by_cases hzR : z ∈ R
        · exact mem_insert.mpr (Or.inr hzR)
        · have := hge4_deg z hzx hzy hzR; omega
    have hBcard : B.card ≤ 2 := (card_le_card hBsub).trans ((card_insert_le y R).trans (by omega))
    refine ⟨v, hv, ?_⟩
    have hsub_sing : (E.filter fun e => v ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, deg T w) ≤ 8) ⊆ {B} := by
      intro e he
      obtain ⟨heE, _, heB, _⟩ := mem_filter.mp he
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
      exact mem_singleton.mpr (eq_of_subset_of_card_le heB (he2 ▸ hBcard))
    exact (card_le_card hsub_sing).trans (by simp)

/-- Complete proof whenever H = T.filter (x ∉ · ∧ y ∉ ·) has card 13 (covers all |T| = 15 and |T| = 14 with tx = ty). -/
theorem recovery_of_H13 {T : Sp} (h : E19NineStar.Packing T) (x y : V) (hxy : x ≠ y)
    (hx : deg T x = 1) (hy : deg T y = 1)
    (hH13 : (T.filter fun t => x ∉ t ∧ y ∉ t).card = 13) :
    E19NineStar.SaturatedRecovery T := by
  let H := T.filter fun t => x ∉ t ∧ y ∉ t
  let V10 : Bl := (univ.erase x).erase y
  have hV10 : V10.card = 10 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩), card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  have hH_le4 : ∀ z ∈ V10, deg H z ≤ 4 := fun z hz => by
    have hdisj : (↑(H.filter fun t => z ∈ t) : Set Bl).PairwiseDisjoint (fun t => t.erase z) := by
      intro a ha b hb hne
      rw [Function.onFun, disjoint_left]
      intro w hwa hwb
      have hwz := (mem_erase.mp hwa).1
      have hsub : ({z, w} : Bl) ⊆ a ∩ b := insert_subset_iff.mpr
        ⟨mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩,
         singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩)⟩
      have hc := (card_le_card hsub).trans (E19NineStar.Packing.linear h a (mem_filter.mp (mem_filter.mp ha).1).1
        b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
      rw [card_pair hwz.symm] at hc; omega
    have hbi_sub : (H.filter fun t => z ∈ t).biUnion (fun t => t.erase z) ⊆ V10.erase z := fun w hw => by
      obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
      have htH := (mem_filter.mp ht).1
      have htxy := (mem_filter.mp htH).2
      have hwt' := (mem_erase.mp hwt).2
      exact mem_erase.mpr ⟨(mem_erase.mp hwt).1, mem_erase.mpr ⟨fun hwy => htxy.2 (hwy ▸ hwt'),
        mem_erase.mpr ⟨fun hwx => htxy.1 (hwx ▸ hwt'), mem_univ w⟩⟩⟩
    have hc := card_le_card hbi_sub
    rw [card_biUnion hdisj, card_erase_of_mem hz, hV10] at hc
    have hsum2 : ∑ t ∈ H.filter fun t => z ∈ t, (t.erase z).card = 2 * deg H z := by
      calc ∑ t ∈ H.filter fun t => z ∈ t, (t.erase z).card
          = ∑ _t ∈ H.filter fun t => z ∈ t, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2,
                E19NineStar.Packing.size h t (mem_filter.mp (mem_filter.mp ht).1).1]
        _ = 2 * deg H z := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsumH : ∑ z ∈ V10, deg H z = 39 := by
    calc ∑ z ∈ V10, deg H z
        = ∑ z ∈ V10, ∑ t ∈ H, if z ∈ t then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
      _ = ∑ t ∈ H, ∑ z ∈ V10, if z ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ H, t.card := sum_congr rfl fun t ht => by
            have hsub : t ⊆ V10 := fun w hw => mem_erase.mpr ⟨fun hwy => (mem_filter.mp ht).2.2 (hwy ▸ hw),
              mem_erase.mpr ⟨fun hwx => (mem_filter.mp ht).2.1 (hwx ▸ hw), mem_univ w⟩⟩
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
      _ = ∑ _t ∈ H, 3 := sum_congr rfl fun t ht => E19NineStar.Packing.size h t (mem_filter.mp ht).1
      _ = 39 := by rw [sum_const, smul_eq_mul, hH13]
  have hdef : ∑ z ∈ V10, (4 - deg H z) = 1 := by
    have hadd : ∑ z ∈ V10, (4 - deg H z) + ∑ z ∈ V10, deg H z = ∑ _z ∈ V10, 4 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun z hz => Nat.sub_add_cancel (hH_le4 z hz)
    rw [sum_const, smul_eq_mul, hV10, hsumH] at hadd; omega
  have hH_ge3 : ∀ z ∈ V10, 3 ≤ deg H z := fun z hz => by
    have hle := single_le_sum (fun w _ => Nat.zero_le (4 - deg H w)) hz
    have := hH_le4 z hz; omega
  have hH_leT : ∀ z, deg H z ≤ deg T z := fun z =>
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hR_sub : (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ deg T z = 3) ⊆ V10.filter (fun z => deg H z = 3) := fun z hz => by
    obtain ⟨hzx, hzy, hz3⟩ := (mem_filter.mp hz).2
    have hzV : z ∈ V10 := mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩
    have := hH_ge3 z hzV; have := hH_leT z
    exact mem_filter.mpr ⟨hzV, by omega⟩
  have hH3_le1 : (V10.filter fun z => deg H z = 3).card ≤ 1 := by
    have hsum1 : (V10.filter fun z => deg H z = 3).card ≤ ∑ z ∈ V10, (4 - deg H z) := by
      calc (V10.filter fun z => deg H z = 3).card
          = ∑ _z ∈ V10.filter (fun z => deg H z = 3), 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ = ∑ z ∈ V10.filter (fun z => deg H z = 3), (4 - deg H z) := sum_congr rfl fun z hz => by
              have := (mem_filter.mp hz).2; omega
        _ ≤ ∑ z ∈ V10, (4 - deg H z) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    omega
  refine recovery_of_at_most_one_deg3 h x y hxy hx hy ?_ ((card_le_card hR_sub).trans hH3_le1) ?_
  · intro z hzx hzy
    have hzV : z ∈ V10 := mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩
    exact (hH_ge3 z hzV).trans (hH_leT z)
  · intro z hzx hzy hz3
    have hzV : z ∈ V10 := mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩
    have hHz3 : deg H z = 3 := by have := hH_ge3 z hzV; have := hH_leT z; omega
    have heq_f : H.filter (fun t => z ∈ t) = T.filter (fun t => z ∈ t) :=
      eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _)) (by change deg T z ≤ deg H z; omega)
    refine mem_mates.mpr ⟨hzx, fun t ht hxt hzt => ?_⟩
    have htH : t ∈ H := (mem_filter.mp (heq_f.symm ▸ mem_filter.mpr ⟨ht, hzt⟩)).1
    exact (mem_filter.mp htH).2.1 hxt

/-- Complete proof for |T| = 15 with two degree-1 vertices x ≠ y. -/
theorem recovery_of_card15 {T : Sp} (h : E19NineStar.Packing T) (x y : V) (hxy : x ≠ y)
    (hx : deg T x = 1) (hy : deg T y = 1) (h15 : T.card = 15) :
    E19NineStar.SaturatedRecovery T := by
  set H := T.filter fun t => x ∉ t ∧ y ∉ t
  have hT_sub : T \ H ⊆ (T.filter fun t => x ∈ t) ∪ (T.filter fun t => y ∈ t) := fun t ht => by
    obtain ⟨htT, htH⟩ := mem_sdiff.mp ht
    by_cases hxt : x ∈ t
    · exact mem_union_left _ (mem_filter.mpr ⟨htT, hxt⟩)
    · have hyt : y ∈ t := by by_contra hny; exact htH (mem_filter.mpr ⟨htT, hxt, hny⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨htT, hyt⟩)
  have hdiff_le2 : (T \ H).card ≤ 2 := (card_le_card hT_sub).trans ((card_union_le _ _).trans (by change deg T x + deg T y ≤ 2; omega))
  have hH_ge13 : 13 ≤ H.card := by
    have hs := card_sdiff_add_card_eq_card (show H ⊆ T from filter_subset _ _); omega
  let V10 : Bl := (univ.erase x).erase y
  have hV10 : V10.card = 10 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩), card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  have hH_le4 : ∀ z ∈ V10, deg H z ≤ 4 := fun z hz => by
    have hdisj : (↑(H.filter fun t => z ∈ t) : Set Bl).PairwiseDisjoint (fun t => t.erase z) := by
      intro a ha b hb hne
      rw [Function.onFun, disjoint_left]
      intro w hwa hwb
      have hwz := (mem_erase.mp hwa).1
      have hsub : ({z, w} : Bl) ⊆ a ∩ b := insert_subset_iff.mpr
        ⟨mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩,
         singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩)⟩
      have hc := (card_le_card hsub).trans (E19NineStar.Packing.linear h a (mem_filter.mp (mem_filter.mp ha).1).1
        b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
      rw [card_pair hwz.symm] at hc; omega
    have hbi_sub : (H.filter fun t => z ∈ t).biUnion (fun t => t.erase z) ⊆ V10.erase z := fun w hw => by
      obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
      have htxy := (mem_filter.mp (mem_filter.mp ht).1).2
      exact mem_erase.mpr ⟨(mem_erase.mp hwt).1, mem_erase.mpr ⟨fun hwy => htxy.2 (hwy ▸ (mem_erase.mp hwt).2),
        mem_erase.mpr ⟨fun hwx => htxy.1 (hwx ▸ (mem_erase.mp hwt).2), mem_univ w⟩⟩⟩
    have hc := card_le_card hbi_sub
    rw [card_biUnion hdisj, card_erase_of_mem hz, hV10] at hc
    have hsum2 : ∑ t ∈ H.filter fun t => z ∈ t, (t.erase z).card = 2 * deg H z := by
      calc ∑ t ∈ H.filter fun t => z ∈ t, (t.erase z).card
          = ∑ _t ∈ H.filter fun t => z ∈ t, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2,
                E19NineStar.Packing.size h t (mem_filter.mp (mem_filter.mp ht).1).1]
        _ = 2 * deg H z := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have h3H_le40 : 3 * H.card ≤ 40 := by
    calc 3 * H.card = ∑ _t ∈ H, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ t ∈ H, t.card := sum_congr rfl fun t ht => (E19NineStar.Packing.size h t (mem_filter.mp ht).1).symm
      _ = ∑ t ∈ H, ∑ z ∈ V10, if z ∈ t then 1 else 0 := sum_congr rfl fun t ht => by
            have hsub : t ⊆ V10 := fun w hw => mem_erase.mpr ⟨fun hwy => (mem_filter.mp ht).2.2 (hwy ▸ hw),
              mem_erase.mpr ⟨fun hwx => (mem_filter.mp ht).2.1 (hwx ▸ hw), mem_univ w⟩⟩
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
      _ = ∑ z ∈ V10, deg H z := by rw [sum_comm]; exact sum_congr rfl fun _ _ => (card_filter ..).symm
      _ ≤ ∑ _z ∈ V10, 4 := sum_le_sum hH_le4
      _ = 40 := by rw [sum_const, smul_eq_mul, hV10]
  exact recovery_of_H13 h x y hxy hx hy (show H.card = 13 by omega)

end E19TwoStars

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro T hT x y hyx hx hy hcase
  rcases hcase with h15 | ⟨_, hH13⟩
  · exact E19TwoStars.recovery_of_card15 hT x y hyx.symm hx hy h15
  · exact E19TwoStars.recovery_of_H13 hT x y hyx.symm hx hy hH13
